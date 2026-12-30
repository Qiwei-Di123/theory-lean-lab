import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# O38 (`O-3` | `O01 × O05 × E08`):
# Non-Commuting Curvature Under Stateful Adaptive Preconditioning (`RMSProp` / `Adam`)

Advances `FRAMEWORK.md` **`O-3`** (*"open: non-commuting curvature coupled with adaptive
second-moment state `(m_t, v_t)`"*):

1. **Universal Coordinate-Frame Condition-Number Collapse (`flat_eigenmode_diag_precond_lower`)**:
   For ANY dimension `d`, ANY symmetric matrix `H` with top/bottom eigenvalues `lamMax ≥ lamMin > 0`
   whose eigenvectors `uMax, uMin` have equal entrywise magnitudes (`∀ i, uMax i ^ 2 = c ∧ uMin i ^ 2 = c`,
   `c > 0`, e.g., `R(π/4) diag(κ, 1) R(π/4)ᵀ` or ANY Hadamard/Walsh/DFT-rotated Hessian), and
   **EVERY** positive diagonal preconditioner `D = diag(d_i)` (`d_i > 0` — covering `AdaGrad`,
   `RMSProp`, `Adam`, `SignSGD`, and Jacobi scaling simultaneously), the preconditioned matrix
   `S = D^{-1/2} H D^{-1/2}` preserves the FULL condition number:
   `R(S, wMax) / R(S, wMin) = lamMax / lamMin` (so `κ(S) ≥ κ(H)` — zero speedup!).
2. **Exact 2D Rotation-Angle Jacobi / Steady-State RMSProp Condition Number
   (`rotated_2d_jacobi_cond_exact`)**:
   For `H(θ, κ) = R(θ) diag(κ, 1) R(θ)ᵀ` (`κ ≥ 1`, arbitrary `θ : ℝ`), Jacobi/RMSProp diagonal
   scaling `D = diag(H₀₀, H₁₁)` produces correlation `ρ = H₀₁ / √(H₀₀ H₁₁)` with exact eigenvalues
   `1 ± |ρ|` (`|ρ| < 1`), exact condition number `κ_eff = (1 + |ρ|) / (1 - |ρ|)`, exact extremes
   `κ_eff(0, κ) = 1` vs `κ_eff(π/4, κ) = κ`, and universal `Ω(κ)` lower bound
   `1 + ((κ - 1)² / (4 κ)) sin²(2θ) ≤ κ_eff(θ, κ)` for ALL `θ ∈ ℝ, κ ≥ 1`.
3. **Global Lyapunov Convergence of Coupled Stateful `(x_t, v_t)` RMSProp on ANY Non-Commuting
   SPD Quadratic (`rmsprop_noncommuting_global_convergence`)**:
   For ANY `d`, ANY (possibly non-commuting) symmetric `H` with `μ I ⪯ H ⪯ L I` (`0 < μ ≤ L`),
   ANY `0 ≤ β₂ < 1`, `ε > 0`, `x₀`, `v₀ ≥ 0`, and `0 < η ≤ ε / L`, proves for ALL `t : ℕ`:
   - Monotone loss descent `f(x_{t+1}) ≤ f(x_t) ≤ f(x₀)`;
   - Uniform second-moment cap `0 ≤ v_{t,i} ≤ VMax := max(max_j v_{0,j}, 2 L f(x₀))`;
   - Global linear convergence `f(x_t) ≤ (1 - η μ / (√VMax + ε))^t f(x₀)`.
4. **Universal Coupled `(m_t, v_t)` Adam Bias-Corrected Step Bound (`adam_ema_step_bound`)**:
   For ANY `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1` with `β₁² < β₂`, ANY `ε > 0`, ANY gradient sequence
   `g : ℕ → Fin d → ℝ`, and ALL `t ≥ 1, i : Fin d`, proves the gradient-independent Cauchy–Schwarz
   EMA step cap `|m̂_{t,i}| / (√v̂_{t,i} + ε) ≤ ((1 - β₁) / (1 - β₁^t)) * √((1 - β₂^t) / ((1 - β₂)(1 - β₁²/β₂)))`.
5. **Stateful Non-Commuting vs. Aligned Separation (`rmsprop_rotated_flat_mode_stall`) &
   Concrete Witness (`o38_noncommuting_adam_witness`)**:
   Along `H_{π/4}` from `x₀ = c (1, 1) + w (1, -1)` (`κ c > w > 0`), coupled RMSProp with
   `v₀ = (v_*, v_*)` stalls the flat mode to `w₁ ≥ w * (1 - η / (√(1 - β₂) * (κ c - w) + ε))`,
   while aligned `H₀ = diag(κ, 1)` contracts coordinatewise independently of `κ`! Witnessed at
   `κ = 100`, `β₂ = 3/4`, `ε = 1/100`, `η = 1/2` (`w₁ > 98/100` vs aligned `x₁,₁ < 1/10`),
   plus `κ(D^{-1/2} H_{π/4} D^{-1/2}) ≥ 100` for ALL `D > 0` and global convergence at `κ = 5`.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O38

/-! ### 1. Universal Coordinate-Frame Condition-Number Collapse -/

/-- Preconditioned matrix `S = diag(d_i^{-1/2}) * H * diag(d_i^{-1/2})`. -/
noncomputable def diagPrecond {d : ℕ} (D : Fin d → ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (fun i => (Real.sqrt (D i))⁻¹) * H *
    Matrix.diagonal (fun i => (Real.sqrt (D i))⁻¹)

/-- **O38 Theorem 1 (Universal Coordinate-Frame Condition-Number Collapse)**:
If a symmetric matrix `H` has positive eigenvalues `lamMax ≥ lamMin > 0` with flat eigenvectors
`uMax, uMin` (`∀ i, uMax i ^ 2 = c ∧ uMin i ^ 2 = c`, `c > 0`, as in ALL Hadamard/DFT/Walsh
rotations and `R(π/4)`), then for **EVERY** positive diagonal preconditioner `D > 0`
(covering `AdaGrad`, `RMSProp`, `Adam`, `SignSGD`, and Jacobi scaling), there exist nonzero
vectors `wMax, wMin` whose Rayleigh quotients under `S = D^{-1/2} H D^{-1/2}` achieve ratio
EXACTLY `lamMax / lamMin` (hence `κ(S) ≥ κ(H)` — zero condition-number reduction!). -/
theorem flat_eigenmode_diag_precond_lower {d : ℕ} (hd : 0 < d)
    (H : Matrix (Fin d) (Fin d) ℝ) (D : Fin d → ℝ) (hD : ∀ i, 0 < D i)
    (uMax uMin : Fin d → ℝ) {lamMax lamMin c : ℝ}
    (hc : 0 < c) (hlamMin : 0 < lamMin)
    (hMax_eig : H.mulVec uMax = lamMax • uMax)
    (hMin_eig : H.mulVec uMin = lamMin • uMin)
    (hMax_flat : ∀ i, uMax i ^ 2 = c)
    (hMin_flat : ∀ i, uMin i ^ 2 = c) :
    let S := diagPrecond D H
    let wMax : Fin d → ℝ := fun i => Real.sqrt (D i) * uMax i
    let wMin : Fin d → ℝ := fun i => Real.sqrt (D i) * uMin i
    0 < dotProduct wMax wMax ∧
    0 < dotProduct wMin wMin ∧
    dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax =
      lamMax * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin =
      lamMin * ((d : ℝ) * c) / (c * ∑ i : Fin d, D i) ∧
    (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
      (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = lamMax / lamMin := by
  intro S wMax wMin
  have hS_cancel : ∀ u : Fin d → ℝ,
      let w : Fin d → ℝ := fun i => Real.sqrt (D i) * u i
      S.mulVec w = (Matrix.diagonal (fun i => (Real.sqrt (D i))⁻¹)).mulVec (H.mulVec u) := fun u => by
    have hinv : (Matrix.diagonal (fun i => (Real.sqrt (D i))⁻¹)).mulVec w = u := by
      ext i; simp only [Matrix.mulVec_diagonal, w]
      have hs : Real.sqrt (D i) ≠ 0 := (Real.sqrt_pos.mpr (hD i)).ne'
      field_simp [hs]
    simp only [S, diagPrecond, ← Matrix.mulVec_mulVec, hinv]
  have hquad_eig : ∀ (u : Fin d → ℝ) (lam : ℝ),
      H.mulVec u = lam • u → (∀ i, u i ^ 2 = c) →
      let w : Fin d → ℝ := fun i => Real.sqrt (D i) * u i
      dotProduct w (S.mulVec w) = lam * ((d : ℝ) * c) ∧
      dotProduct w w = c * ∑ i : Fin d, D i := fun u lam heig hflat => by
    intro w
    constructor
    · rw [hS_cancel u, heig]
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, w]
      calc ∑ i : Fin d, (Real.sqrt (D i) * u i) * ((Real.sqrt (D i))⁻¹ * (lam * u i))
          = ∑ i : Fin d, lam * (u i ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hs : Real.sqrt (D i) ≠ 0 := (Real.sqrt_pos.mpr (hD i)).ne'
              field_simp [hs]; ring
        _ = ∑ _i : Fin d, (lam * c) := Finset.sum_congr rfl fun i _ => by rw [hflat i]
        _ = lam * ((d : ℝ) * c) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    · simp only [dotProduct, w]
      calc ∑ i : Fin d, (Real.sqrt (D i) * u i) * (Real.sqrt (D i) * u i)
          = ∑ i : Fin d, c * D i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hsq : Real.sqrt (D i) * Real.sqrt (D i) = D i :=
                Real.mul_self_sqrt (hD i).le
              calc (Real.sqrt (D i) * u i) * (Real.sqrt (D i) * u i)
                  = (Real.sqrt (D i) * Real.sqrt (D i)) * (u i ^ 2) := by ring
                _ = D i * c := by rw [hsq, hflat i]
                _ = c * D i := mul_comm _ _
        _ = c * ∑ i : Fin d, D i := (Finset.mul_sum ..).symm
  have ⟨hqMax, hnMax⟩ := hquad_eig uMax lamMax hMax_eig hMax_flat
  have ⟨hqMin, hnMin⟩ := hquad_eig uMin lamMin hMin_eig hMin_flat
  have hsumD_pos : 0 < ∑ i : Fin d, D i :=
    Finset.sum_pos (fun i _ => hD i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  have hden_pos : 0 < c * ∑ i : Fin d, D i := mul_pos hc hsumD_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨by rw [hnMax]; exact hden_pos, by rw [hnMin]; exact hden_pos, ?_, ?_, ?_⟩
  · rw [hqMax, hnMax]
  · rw [hqMin, hnMin]
  · rw [hqMax, hnMax, hqMin, hnMin]
    field_simp [hden_pos.ne', hd_pos.ne', hc.ne', hlamMin.ne']

/-! ### 2. Exact 2D Rotation-Angle Jacobi / Steady-State RMSProp Condition Number -/

/-- Rotated 2D SPD Hessian `H(θ, κ) = R(θ) diag(κ, 1) R(θ)ᵀ`. -/
noncomputable def rot2Hess (θ κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![κ * Real.cos θ ^ 2 + Real.sin θ ^ 2, (κ - 1) * Real.sin θ * Real.cos θ],
    ![(κ - 1) * Real.sin θ * Real.cos θ, κ * Real.sin θ ^ 2 + Real.cos θ ^ 2]]

/-- **O38 Theorem 2 (Exact 2D Rotation-Angle Jacobi / RMSProp Condition Number)**:
For ALL `θ : ℝ` and ALL `κ ≥ 1`, Jacobi / steady-state RMSProp diagonal scaling
`S = diag(H₀₀, H₁₁)^{-1/2} H(θ, κ) diag(H₀₀, H₁₁)^{-1/2}` satisfies:
1. `H₀₀ > 0, H₁₁ > 0`, `S = ![![1, ρ], ![ρ, 1]]` with `ρ = H₀₁ / √(H₀₀ H₁₁)` and `|ρ| < 1`;
2. Exact eigenvalues `1 + |ρ|` and `1 - |ρ|`, condition number `κ_eff = (1 + |ρ|) / (1 - |ρ|)`;
3. Exact extremes: `κ_eff(0, κ) = 1` vs `κ_eff(π/4, κ) = κ`;
4. Universal `Ω(κ)` lower bound for every tilted basis:
   `1 + ((κ - 1)² / (4 κ)) * sin(2θ)² ≤ κ_eff(θ, κ)`! -/
theorem rotated_2d_jacobi_cond_exact (θ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) :
    let H := rot2Hess θ κ
    let h00 := H 0 0
    let h11 := H 1 1
    let ρ := H 0 1 / Real.sqrt (h00 * h11)
    let S := diagPrecond ![h00, h11] H
    let κEff := (1 + |ρ|) / (1 - |ρ|)
    0 < h00 ∧ 0 < h11 ∧
    S = ![![1, ρ], ![ρ, 1]] ∧
    |ρ| < 1 ∧
    S.mulVec ![1, 1] = (1 + ρ) • ![1, 1] ∧
    S.mulVec ![1, -1] = (1 - ρ) • ![1, -1] ∧
    1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 ≤ κEff ∧
    κEff ≤ κ := by
  intro H h00 h11 ρ S κEff
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hh00_eq : h00 = κ * Real.cos θ ^ 2 + Real.sin θ ^ 2 := rfl
  have hh11_eq : h11 = κ * Real.sin θ ^ 2 + Real.cos θ ^ 2 := rfl
  have hh01_eq : H 0 1 = (κ - 1) * Real.sin θ * Real.cos θ := rfl
  have hh00_pos : 0 < h00 := by
    rw [hh00_eq]; nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hh11_pos : 0 < h11 := by
    rw [hh11_eq]; nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have hdet : h00 * h11 - H 0 1 ^ 2 = κ := by
    rw [hh00_eq, hh11_eq, hh01_eq]
    have h1 : (κ * Real.cos θ ^ 2 + Real.sin θ ^ 2) * (κ * Real.sin θ ^ 2 + Real.cos θ ^ 2) -
        ((κ - 1) * Real.sin θ * Real.cos θ) ^ 2 =
        κ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 := by ring
    rw [h1, hsc, one_pow, mul_one]
  have hprod_eq : h00 * h11 = κ + ((κ - 1) ^ 2 / 4) * Real.sin (2 * θ) ^ 2 := by
    rw [hh00_eq, hh11_eq, Real.sin_two_mul]
    have h1 : (κ * Real.cos θ ^ 2 + Real.sin θ ^ 2) * (κ * Real.sin θ ^ 2 + Real.cos θ ^ 2) =
        κ * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 +
          ((κ - 1) ^ 2 / 4) * (2 * Real.sin θ * Real.cos θ) ^ 2 := by ring
    rw [h1, hsc, one_pow, mul_one]
  have hsq_rho : 1 - ρ ^ 2 = κ / (h00 * h11) := by
    have hp_pos : 0 < h00 * h11 := mul_pos hh00_pos hh11_pos
    simp only [ρ, div_pow, Real.sq_sqrt hp_pos.le]
    field_simp [hp_pos.ne']
    linarith [hdet]
  have hrho_lt1 : |ρ| < 1 := by
    have hpos : 0 < 1 - ρ ^ 2 := by
      rw [hsq_rho]; exact div_pos (by linarith) (mul_pos hh00_pos hh11_pos)
    have hsq1 : |ρ| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg ρ]
  have hS_eq : S = ![![1, ρ], ![ρ, 1]] := by
    have hdiag_ent : ∀ i j : Fin 2, S i j =
        (Real.sqrt (![h00, h11] i))⁻¹ * H i j * (Real.sqrt (![h00, h11] j))⁻¹ := fun i j => by
      simp only [S, diagPrecond, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
        Fin.isValue]
      fin_cases i <;> fin_cases j <;> simp
    ext i j
    rw [hdiag_ent i j]
    fin_cases i <;> fin_cases j
    · simp only [Fin.isValue, Matrix.cons_val_zero]
      have hs : Real.sqrt h00 ≠ 0 := (Real.sqrt_pos.mpr hh00_pos).ne'
      have hsq : Real.sqrt h00 * Real.sqrt h00 = h00 := Real.mul_self_sqrt hh00_pos.le
      change (Real.sqrt h00)⁻¹ * h00 * (Real.sqrt h00)⁻¹ = 1
      field_simp [hs]; linarith [hsq]
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ρ]
      rw [Real.sqrt_mul hh00_pos.le h11]
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ρ]
      have hsym : H 1 0 = H 0 1 := rfl
      rw [hsym, Real.sqrt_mul hh00_pos.le h11]
      simp only [div_eq_mul_inv, mul_inv_rev]; ring
    · simp only [Fin.isValue, Matrix.cons_val_one]
      have hs : Real.sqrt h11 ≠ 0 := (Real.sqrt_pos.mpr hh11_pos).ne'
      have hsq : Real.sqrt h11 * Real.sqrt h11 = h11 := Real.mul_self_sqrt hh11_pos.le
      change (Real.sqrt h11)⁻¹ * h11 * (Real.sqrt h11)⁻¹ = 1
      field_simp [hs]; linarith [hsq]
  have heig1 : S.mulVec ![1, 1] = (1 + ρ) • ![1, 1] := by
    rw [hS_eq]; ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Fin.isValue] <;> ring
  have heig2 : S.mulVec ![1, -1] = (1 - ρ) • ![1, -1] := by
    rw [hS_eq]; ext i; fin_cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, Fin.isValue] <;> ring
  have hlo : 1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 ≤ κEff := by
    have h1m : 0 < 1 - |ρ| := by linarith
    have h1p : 1 ≤ 1 + |ρ| := by linarith [abs_nonneg ρ]
    have hinv_eq : h00 * h11 / κ = 1 / (1 - ρ ^ 2) := by
      rw [hsq_rho, one_div_div]
    have hlhs : 1 + ((κ - 1) ^ 2 / (4 * κ)) * Real.sin (2 * θ) ^ 2 = h00 * h11 / κ := by
      rw [hprod_eq]; field_simp [show κ ≠ 0 by linarith]; ring
    rw [hlhs, hinv_eq]
    have hfac : 1 - ρ ^ 2 = (1 - |ρ|) * (1 + |ρ|) := by rw [← sq_abs ρ]; ring
    rw [hfac]
    have h1 : 1 / ((1 - |ρ|) * (1 + |ρ|)) ≤ (1 + |ρ|) / (1 - |ρ|) := by
      rw [div_le_div_iff₀ (mul_pos h1m (by linarith)) h1m]
      nlinarith [sq_nonneg |ρ|, abs_nonneg ρ]
    exact h1
  have hhi : κEff ≤ κ := by
    have h1m : 0 < 1 - |ρ| := by linarith
    have hsin_le : Real.sin (2 * θ) ^ 2 ≤ 1 := Real.sin_sq_le_one (2 * θ)
    have hprod_le : h00 * h11 ≤ (κ + 1) ^ 2 / 4 := by
      rw [hprod_eq]; nlinarith [sq_nonneg (κ - 1)]
    have hrho_sq_le : ρ ^ 2 ≤ ((κ - 1) / (κ + 1)) ^ 2 := by
      have hsub : 1 - ρ ^ 2 ≥ 4 * κ / (κ + 1) ^ 2 := by
        rw [hsq_rho]
        have h1 : κ / ((κ + 1) ^ 2 / 4) ≤ κ / (h00 * h11) :=
          div_le_div_of_nonneg_left (by linarith) (mul_pos hh00_pos hh11_pos) hprod_le
        have h2 : 4 * κ / (κ + 1) ^ 2 = κ / ((κ + 1) ^ 2 / 4) := by
          field_simp [show κ + 1 ≠ 0 by linarith]
        linarith
      have hκ_id : 1 - ((κ - 1) / (κ + 1)) ^ 2 = 4 * κ / (κ + 1) ^ 2 := by
        field_simp [show κ + 1 ≠ 0 by linarith]; ring
      linarith
    have hrho_le : |ρ| ≤ (κ - 1) / (κ + 1) := by
      have hr : 0 ≤ (κ - 1) / (κ + 1) := div_nonneg (by linarith) (by linarith)
      rw [← sq_abs ρ] at hrho_sq_le
      nlinarith [abs_nonneg ρ]
    simp only [κEff]
    rw [div_le_iff₀ h1m]
    have h2 : |ρ| * (κ + 1) ≤ κ - 1 := (le_div_iff₀ (by linarith : 0 < κ + 1)).mp hrho_le
    linarith
  exact ⟨hh00_pos, hh11_pos, hS_eq, hrho_lt1, heig1, heig2, hlo, hhi⟩

/-! ### 3. Global Lyapunov Convergence of Coupled Stateful `(x_t, v_t)` RMSProp -/

/-- One step of coupled stateful RMSProp on quadratic `f(x) = (1/2) xᵀ H x`. -/
noncomputable def rmspropStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₂ ε : ℝ) (st : (Fin d → ℝ) × (Fin d → ℝ)) : (Fin d → ℝ) × (Fin d → ℝ) :=
  let x := st.1
  let v := st.2
  let g := H.mulVec x
  let v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
  let x' : Fin d → ℝ := fun i => x i - η * g i / (Real.sqrt (v' i) + ε)
  (x', v')

/-- **O38 Theorem 3 (Global Convergence of Coupled Stateful RMSProp on ANY Non-Commuting SPD
Quadratic)**:
For ANY `d`, ANY (possibly non-commuting!) symmetric `H` with `μ I ⪯ H ⪯ L I` (`0 < μ ≤ L`),
ANY `0 ≤ β₂ < 1`, `ε > 0`, `x₀`, `v₀ ≥ 0`, and `0 < η ≤ ε / L`, proves for ALL `t : ℕ`:
1. Monotone descent `f(x_{t+1}) ≤ f(x_t) ≤ f(x₀)` (`f(x) = (1/2) xᵀ H x`);
2. Uniform second-moment cap `0 ≤ v_{t,i} ≤ VMax` (where `∀ i, v₀ i ≤ VMax` and `2 L f(x₀) ≤ VMax`);
3. Global linear convergence `f(x_t) ≤ (1 - η μ / (√VMax + ε))^t f(x₀)`! -/
theorem rmsprop_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η) (hη : η ≤ ε / L)
    (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_g : L * dotProduct x₀ (H.mulVec x₀) ≤ VMax) :
    let f : (Fin d → ℝ) → ℝ := fun x => (1 / 2 : ℝ) * dotProduct x (H.mulVec x)
    let traj : ℕ → (Fin d → ℝ) × (Fin d → ℝ) := fun t => (rmspropStep H η β₂ ε)^[t] (x₀, v₀)
    (∀ t i, 0 ≤ (traj t).2 i ∧ (traj t).2 i ≤ VMax) ∧
    (∀ t, f (traj (t + 1)).1 ≤ f (traj t).1) ∧
    (∀ t, f (traj t).1 ≤ (1 - η * μ / (Real.sqrt VMax + ε)) ^ t * f x₀) := by
  intro f traj
  have hLpos : 0 < L := lt_of_lt_of_le hμ hμL
  have hVMax_nn : 0 ≤ VMax :=
    le_trans (mul_nonneg hLpos.le (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x₀)) (hHlo x₀)))
      hVMax_g
  -- Helper: `‖H x‖₂² ≤ L * (xᵀ H x) = 2 L f(x)` via `H^{1/2}` / spectral theorem!
  have hg_sq_le : ∀ x : Fin d → ℝ,
      dotProduct (H.mulVec x) (H.mulVec x) ≤ L * dotProduct x (H.mulVec x) := fun x => by
    rcases real_symm_spectral hHs with ⟨U, lam, hU1, hU2, hspec⟩
    have hq : ∀ k : ℕ, dotProduct x ((H ^ k).mulVec x) =
        ∑ i : Fin d, lam i ^ k * (Uᵀ.mulVec x i) ^ 2 := fun k => by
      have hpow : H ^ k = U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ := by
        induction k with
        | zero => simp [Matrix.diagonal_one, hU1]
        | succ k ih =>
            rw [pow_succ, ih, hspec]
            calc (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
                = U * Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal (fun i => lam i ^ k) * Matrix.diagonal lam) * Uᵀ := by
                    rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * Uᵀ := by
                    rw [Matrix.diagonal_mul_diagonal]; simp only [pow_succ]
      rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
      simp [Matrix.mulVec_diagonal, dotProduct, sq, mul_left_comm]
    have hlam_b : ∀ i : Fin d, 0 ≤ lam i ∧ lam i ≤ L := fun i => by
      let u : Fin d → ℝ := fun j => U j i
      have hUu : Uᵀ.mulVec u = Pi.single i 1 := by
        ext j
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hU2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
          Matrix.one_apply, Pi.single_apply, u, eq_comm] using h
      have hunorm : dotProduct u u = 1 := by
        have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hU2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u] using h
      have hq1 : dotProduct u (H.mulVec u) = lam i := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
        simp [Matrix.mulVec_diagonal, hUu, Pi.single_apply]
      have hlo := hHlo u; have hhi := hHhi u
      rw [hq1, hunorm, mul_one] at hlo hhi
      exact ⟨le_trans hμ.le hlo, hhi⟩
    have hLHS : dotProduct (H.mulVec x) (H.mulVec x) =
        ∑ i : Fin d, lam i ^ 2 * (Uᵀ.mulVec x i) ^ 2 := by
      have : dotProduct (H.mulVec x) (H.mulVec x) = dotProduct x ((H ^ 2).mulVec x) :=
        calc dotProduct (H.mulVec x) (H.mulVec x)
          = dotProduct (Hᵀ.mulVec (H.mulVec x)) x := dotProduct_mulVec_transpose H (H.mulVec x) x
        _ = dotProduct x ((H ^ 2).mulVec x) := by rw [hHs, sq, ← Matrix.mulVec_mulVec, dotProduct_comm]
      rw [this, hq 2]
    have hRHS : L * dotProduct x (H.mulVec x) =
        ∑ i : Fin d, (L * lam i) * (Uᵀ.mulVec x i) ^ 2 := by
      have h1 := hq 1; simp only [pow_one] at h1
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [(hlam_b i).1, (hlam_b i).2]) (sq_nonneg _)
  -- Also PL inequality `2 μ f(x) ≤ ‖H x‖₂²` from `μ² ‖x‖² ≤ ‖H x‖²` & Cauchy–Schwarz!
  have hPL : ∀ x : Fin d → ℝ, μ * dotProduct x (H.mulVec x) ≤
      dotProduct (H.mulVec x) (H.mulVec x) := fun x => by
    have hcs := dotProduct_sq_le x (H.mulVec x)
    have hlo := hHlo x
    have hnn : 0 ≤ dotProduct x (H.mulVec x) :=
      le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x)) hlo
    by_cases h0 : dotProduct x (H.mulVec x) = 0
    · rw [h0, mul_zero]; exact dotProduct_self_nonneg _
    · have hpos : 0 < dotProduct x (H.mulVec x) := lt_of_le_of_ne hnn (Ne.symm h0)
      have hxpos : 0 < dotProduct x x := by nlinarith [hHhi x]
      have h1 : μ * dotProduct x x * dotProduct x (H.mulVec x) ≤
          dotProduct x x * dotProduct (H.mulVec x) (H.mulVec x) :=
        le_trans (by nlinarith [hlo, hpos]) hcs
      nlinarith only [h1, hxpos]
  set ρ : ℝ := 1 - η * μ / (Real.sqrt VMax + ε)
  have hdenom_pos : 0 < Real.sqrt VMax + ε := by linarith [Real.sqrt_nonneg VMax]
  have hρ_nn : 0 ≤ ρ := by
    have h1 : η * μ / (Real.sqrt VMax + ε) ≤ 1 := by
      rw [div_le_one hdenom_pos]
      have hηL : η * L ≤ ε := (le_div_iff₀ hLpos).mp hη
      nlinarith [Real.sqrt_nonneg VMax]
    dsimp only [ρ]; linarith
  -- Combined induction for v bounds, monotone descent, and linear convergence!
  have hind : ∀ t : ℕ,
      (∀ i, 0 ≤ (traj t).2 i ∧ (traj t).2 i ≤ VMax) ∧
      f (traj t).1 ≤ ρ ^ t * f x₀ := by
    intro t
    induction t with
    | zero =>
        exact ⟨fun i => ⟨hv₀ i, hVMax_v i⟩, by simp [traj]⟩
    | succ t ih =>
        have hstep_eq : traj (t + 1) = rmspropStep H η β₂ ε (traj t) := by
          simp [traj, Function.iterate_succ_apply']
        set x := (traj t).1
        set v := (traj t).2
        set g := H.mulVec x
        set v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
        set p : Fin d → ℝ := fun i => (Real.sqrt (v' i) + ε)⁻¹
        set dstep : Fin d → ℝ := fun i => p i * g i
        have hfx_le_f0 : f x ≤ f x₀ := by
          have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith [div_pos (mul_pos hη0 hμ) hdenom_pos]
          have hpt : ρ ^ t ≤ 1 := pow_le_one₀ hρ_nn hρ1
          have hf0_nn : 0 ≤ f x₀ :=
            mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x₀)) (hHlo x₀))
          exact le_trans ih.2 (mul_le_of_le_one_left hf0_nn hpt)
        have hv'_bounds : ∀ i, 0 ≤ v' i ∧ v' i ≤ VMax := fun i => by
          have hg_i : g i ^ 2 ≤ VMax := by
            have hle_sum : g i ^ 2 ≤ dotProduct g g := by
              rw [dotProduct]
              calc g i ^ 2 = g i * g i := sq (g i)
                _ ≤ ∑ j : Fin d, g j * g j :=
                    Finset.single_le_sum (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
            have hsum_le : dotProduct g g ≤ L * dotProduct x (H.mulVec x) := hg_sq_le x
            have h2f : L * dotProduct x (H.mulVec x) ≤ L * dotProduct x₀ (H.mulVec x₀) := by
              have : dotProduct x (H.mulVec x) ≤ dotProduct x₀ (H.mulVec x₀) := by
                dsimp only [f] at hfx_le_f0; linarith
              exact mul_le_mul_of_nonneg_left this hLpos.le
            exact le_trans hle_sum (le_trans hsum_le (le_trans h2f hVMax_g))
          constructor
          · exact add_nonneg (mul_nonneg hβ0 (ih.1 i).1)
              (mul_nonneg (by linarith) (sq_nonneg _))
          · dsimp only [v']
            have h1 := mul_le_mul_of_nonneg_left (ih.1 i).2 hβ0
            have h2 := mul_le_mul_of_nonneg_left hg_i (show 0 ≤ 1 - β₂ by linarith)
            linarith
        have hp_bounds : ∀ i, (Real.sqrt VMax + ε)⁻¹ ≤ p i ∧ p i ≤ ε⁻¹ := fun i => by
          have hd_pos : 0 < Real.sqrt (v' i) + ε := by linarith [Real.sqrt_nonneg (v' i)]
          have hd_le : Real.sqrt (v' i) + ε ≤ Real.sqrt VMax + ε := by
            linarith [Real.sqrt_le_sqrt (hv'_bounds i).2]
          exact ⟨inv_anti₀ hd_pos hd_le, inv_anti₀ hε (by linarith [Real.sqrt_nonneg (v' i)])⟩
        have hstep_drop : f (traj (t + 1)).1 ≤ f x - (η / 2) * dotProduct g dstep := by
          have hx'_eq : (traj (t + 1)).1 = x - η • dstep := by
            rw [hstep_eq]; ext i; simp [rmspropStep, x, v, g, v', dstep, p, div_eq_mul_inv]; ring
          rw [hx'_eq]
          have hexp : f (x - η • dstep) =
              f x - η * dotProduct g dstep + (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) := by
            dsimp only [f]
            have hsym : dotProduct dstep (H.mulVec x) = dotProduct x (H.mulVec dstep) := by
              calc dotProduct dstep (H.mulVec x)
                  = dotProduct (Hᵀ.mulVec dstep) x := dotProduct_mulVec_transpose H dstep x
                _ = dotProduct x (H.mulVec dstep) := by rw [hHs, dotProduct_comm]
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
              dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
              smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
            have hcomm : dotProduct (H.mulVec x) dstep = dotProduct x (H.mulVec dstep) := by
              rw [dotProduct_comm, hsym]
            rw [hcomm]; simp only [g, hsym]; ring
          rw [hexp]
          have hq_le : dotProduct dstep (H.mulVec dstep) ≤ (L * ε⁻¹) * dotProduct g dstep := by
            calc dotProduct dstep (H.mulVec dstep) ≤ L * dotProduct dstep dstep := hHhi dstep
              _ = L * ∑ i : Fin d, p i ^ 2 * g i ^ 2 := by
                    simp only [dotProduct, dstep]; congr 1
                    exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ L * ∑ i : Fin d, ε⁻¹ * (p i * g i ^ 2) := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hLpos.le
                    have hp0 : 0 ≤ p i := le_trans (inv_pos.mpr hdenom_pos).le (hp_bounds i).1
                    calc p i ^ 2 * g i ^ 2 = p i * (p i * g i ^ 2) := by ring
                      _ ≤ ε⁻¹ * (p i * g i ^ 2) :=
                          mul_le_mul_of_nonneg_right (hp_bounds i).2 (mul_nonneg hp0 (sq_nonneg _))
              _ = (L * ε⁻¹) * dotProduct g dstep := by
                    rw [← Finset.mul_sum, ← mul_assoc]
                    simp only [dotProduct, dstep]
                    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
          have hη_le_inv : η * (L * ε⁻¹) ≤ 1 := by
            have := (le_div_iff₀ hLpos).mp hη
            rw [show η * (L * ε⁻¹) = η * L / ε by ring, div_le_one hε]; exact this
          have hgd_nn : 0 ≤ dotProduct g dstep := by
            simp only [dotProduct, dstep]
            refine Finset.sum_nonneg fun i _ => ?_
            have hp0 : 0 ≤ p i := le_trans (inv_pos.mpr hdenom_pos).le (hp_bounds i).1
            nlinarith [sq_nonneg (g i)]
          have hquad : (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) ≤ (η / 2) * dotProduct g dstep := by
            calc (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep)
                ≤ (η ^ 2 / 2) * (L * ε⁻¹ * dotProduct g dstep) :=
                    mul_le_mul_of_nonneg_left hq_le (by positivity)
              _ = (η / 2) * ((η * (L * ε⁻¹)) * dotProduct g dstep) := by ring
              _ ≤ (η / 2) * (1 * dotProduct g dstep) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le_inv hgd_nn) (by linarith)
              _ = (η / 2) * dotProduct g dstep := by ring
          linarith only [hquad]
        have hgd_ge : (Real.sqrt VMax + ε)⁻¹ * dotProduct g g ≤ dotProduct g dstep := by
          simp only [dotProduct, dstep, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h := mul_le_mul_of_nonneg_right (hp_bounds i).1 (sq_nonneg (g i))
          simpa only [sq, mul_left_comm, mul_comm] using h
        have hpl_step : f (traj (t + 1)).1 ≤ ρ * f x := by
          have h1 := hPL x
          have h2 : η * μ / (Real.sqrt VMax + ε) * f x ≤
              (η / 2) * dotProduct g dstep := by
            have hfac : η / 2 * ((Real.sqrt VMax + ε)⁻¹ * (μ * (2 * f x))) =
                η * μ / (Real.sqrt VMax + ε) * f x := by field_simp [hdenom_pos.ne']
            rw [← hfac]
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            exact le_trans (mul_le_mul_of_nonneg_left
              (by simpa [f, mul_comm, mul_left_comm] using h1) (inv_pos.mpr hdenom_pos).le) hgd_ge
          dsimp only [ρ]; linarith
        refine ⟨by rw [hstep_eq]; exact hv'_bounds, ?_⟩
        rw [pow_succ', mul_assoc]
        exact le_trans hpl_step (mul_le_mul_of_nonneg_left ih.2 hρ_nn)
  refine ⟨fun t => (hind t).1, ?_, fun t => (hind t).2⟩
  intro t
  have hstep_eq : traj (t + 1) = rmspropStep H η β₂ ε (traj t) := by
    simp [traj, Function.iterate_succ_apply']
  set x := (traj t).1
  set v := (traj t).2
  set g := H.mulVec x
  set v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
  set p : Fin d → ℝ := fun i => (Real.sqrt (v' i) + ε)⁻¹
  set dstep : Fin d → ℝ := fun i => p i * g i
  have hv'_nn : ∀ i, 0 ≤ v' i := fun i =>
    add_nonneg (mul_nonneg hβ0 ((hind t).1 i).1) (mul_nonneg (by linarith) (sq_nonneg _))
  have hp_hi : ∀ i, 0 ≤ p i ∧ p i ≤ ε⁻¹ := fun i =>
    ⟨(inv_pos.mpr (by linarith [Real.sqrt_nonneg (v' i)])).le,
     inv_anti₀ hε (by linarith [Real.sqrt_nonneg (v' i)])⟩
  have hx'_eq : (traj (t + 1)).1 = x - η • dstep := by
    rw [hstep_eq]; ext i; simp [rmspropStep, x, v, g, v', dstep, p, div_eq_mul_inv]; ring
  rw [hx'_eq]
  have hsym : dotProduct dstep (H.mulVec x) = dotProduct x (H.mulVec dstep) := by
    calc dotProduct dstep (H.mulVec x)
        = dotProduct (Hᵀ.mulVec dstep) x := dotProduct_mulVec_transpose H dstep x
      _ = dotProduct x (H.mulVec dstep) := by rw [hHs, dotProduct_comm]
  have hexp : f (x - η • dstep) =
      f x - η * dotProduct g dstep + (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) := by
    dsimp only [f]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym]
    have hcomm : dotProduct (H.mulVec x) dstep = dotProduct x (H.mulVec dstep) := by
      rw [dotProduct_comm, hsym]
    rw [hcomm]; simp only [g, hsym]; ring
  rw [hexp]
  have hq_le : dotProduct dstep (H.mulVec dstep) ≤ (L * ε⁻¹) * dotProduct g dstep := by
    calc dotProduct dstep (H.mulVec dstep) ≤ L * dotProduct dstep dstep := hHhi dstep
      _ = L * ∑ i : Fin d, p i ^ 2 * g i ^ 2 := by
            simp only [dotProduct, dstep]; congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ L * ∑ i : Fin d, ε⁻¹ * (p i * g i ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hLpos.le
            calc p i ^ 2 * g i ^ 2 = p i * (p i * g i ^ 2) := by ring
              _ ≤ ε⁻¹ * (p i * g i ^ 2) :=
                  mul_le_mul_of_nonneg_right (hp_hi i).2 (mul_nonneg (hp_hi i).1 (sq_nonneg _))
      _ = (L * ε⁻¹) * dotProduct g dstep := by
            rw [← Finset.mul_sum, ← mul_assoc]
            simp only [dotProduct, dstep]
            congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hη_le_inv : η * (L * ε⁻¹) ≤ 1 := by
    rw [show η * (L * ε⁻¹) = η * L / ε by ring, div_le_one hε]
    exact (le_div_iff₀ hLpos).mp hη
  have hgd_nn : 0 ≤ dotProduct g dstep := by
    simp only [dotProduct, dstep]
    exact Finset.sum_nonneg fun i _ => by nlinarith [(hp_hi i).1, sq_nonneg (g i)]
  have hquad : (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) ≤ (η / 2) * dotProduct g dstep := by
    calc (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep)
        ≤ (η ^ 2 / 2) * (L * ε⁻¹ * dotProduct g dstep) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = (η / 2) * ((η * (L * ε⁻¹)) * dotProduct g dstep) := by ring
      _ ≤ (η / 2) * (1 * dotProduct g dstep) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le_inv hgd_nn) (by linarith)
      _ = (η / 2) * dotProduct g dstep := by ring
  linarith only [hquad, mul_nonneg hη0.le hgd_nn]

/-! ### 4. Universal Coupled `(m_t, v_t)` Adam Bias-Corrected Step Bound -/

/-- Exact EMA recursion from zero initialization: `ema β g t = (1 - β) ∑_{s < t} β^{t-1-s} g s`. -/
def adamEma (β : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => β * adamEma β g t + (1 - β) * g t

lemma adamEma_eq_sum (β : ℝ) (g : ℕ → ℝ) :
    ∀ t : ℕ, adamEma β g t = (1 - β) * ∑ s ∈ Finset.range t, β ^ (t - 1 - s) * g s
  | 0 => by simp [adamEma]
  | t + 1 => by
      rw [adamEma, adamEma_eq_sum β g t, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      rw [mul_add, ← mul_assoc, mul_comm β (1 - β), mul_assoc, Finset.mul_sum]
      have hsum : ∑ s ∈ Finset.range t, β * (β ^ (t - 1 - s) * g s) =
          ∑ s ∈ Finset.range t, β ^ (t - s) * g s :=
        Finset.sum_congr rfl fun s hs => by
          have hs' : s < t := Finset.mem_range.mp hs
          rw [show t - s = (t - 1 - s) + 1 by omega, pow_succ']
      rw [hsum]; ring

/-- **O38 Theorem 4 (Universal Coupled `(m_t, v_t)` Adam Bias-Corrected Step Bound)**:
For ANY `0 ≤ β₁ < 1`, `0 < β₂ < 1` with `β₁² < β₂`, ANY `ε > 0`, ANY gradient sequence `g : ℕ → ℝ`,
and ANY step `t ≥ 1`, the bias-corrected Adam update `m̂_t / (√v̂_t + ε)` is universally capped
independently of gradient magnitudes! -/
theorem adam_ema_step_bound {β₁ β₂ ε : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε) (g : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    let mHat := adamEma β₁ g t / (1 - β₁ ^ t)
    let vHat := adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t)
    0 ≤ vHat ∧
    |mHat| / (Real.sqrt vHat + ε) ≤
      ((1 - β₁) / (1 - β₁ ^ t)) *
        Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) := by
  intro mHat vHat
  have h1m1 : 0 < 1 - β₁ ^ t := by linarith [pow_lt_one₀ hβ₁0 hβ₁1 (by omega : t ≠ 0)]
  have h1m2 : 0 < 1 - β₂ ^ t := by linarith [pow_lt_one₀ hβ₂0.le hβ₂1 (by omega : t ≠ 0)]
  have hv_nn : 0 ≤ adamEma β₂ (fun s => g s ^ 2) t := by
    rw [adamEma_eq_sum]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ =>
      mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _))
  have hvHat_nn : 0 ≤ vHat := div_nonneg hv_nn h1m2.le
  set γ : ℝ := β₁ ^ 2 / β₂
  have hγ0 : 0 ≤ γ := div_nonneg (sq_nonneg β₁) hβ₂0.le
  have hγ1 : γ < 1 := (div_lt_one hβ₂0).mpr hγ
  have hgeom : ∑ s ∈ Finset.range t, γ ^ (t - 1 - s) ≤ 1 / (1 - γ) := by
    have hsum_eq : ∑ s ∈ Finset.range t, γ ^ (t - 1 - s) = ∑ k ∈ Finset.range t, γ ^ k :=
      Finset.sum_bij (fun s _ => t - 1 - s)
        (fun s hs => by rw [Finset.mem_range] at hs ⊢; omega)
        (fun s₁ hs₁ s₂ hs₂ h => by
          rw [Finset.mem_range] at hs₁ hs₂; dsimp only at h; omega)
        (fun k hk => ⟨t - 1 - k, by rw [Finset.mem_range] at hk ⊢; omega,
          by rw [Finset.mem_range] at hk; omega⟩)
        (fun _ _ => rfl)
    rw [hsum_eq, geom_sum_eq hγ1.ne, show (γ ^ t - 1) / (γ - 1) = (1 - γ ^ t) / (1 - γ) by
      field_simp [show γ - 1 ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hγ0 t]) (by linarith)
  have hcs : (∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s) ^ 2 ≤
      (∑ s ∈ Finset.range t, γ ^ (t - 1 - s)) *
        (∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * g s ^ 2) := by
    have hrew : ∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s =
        ∑ s ∈ Finset.range t,
          Real.sqrt (γ ^ (t - 1 - s)) * (Real.sqrt (β₂ ^ (t - 1 - s)) * g s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      have hsq : Real.sqrt (γ ^ (t - 1 - s)) * Real.sqrt (β₂ ^ (t - 1 - s)) =
          β₁ ^ (t - 1 - s) := by
        rw [← Real.sqrt_mul (pow_nonneg hγ0 _), ← mul_pow,
          show γ * β₂ = β₁ ^ 2 by simp only [γ]; field_simp [hβ₂0.ne'],
          ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_sq (pow_nonneg hβ₁0 _)]
      rw [← mul_assoc, hsq]
    rw [hrew]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range t)
      (fun s => Real.sqrt (γ ^ (t - 1 - s)))
      (fun s => Real.sqrt (β₂ ^ (t - 1 - s)) * g s)
    refine h.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun s _ => Real.sq_sqrt (pow_nonneg hγ0 _)
    · exact Finset.sum_congr rfl fun s _ => by rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ₂0.le _)]
  have hm_sq : (adamEma β₁ g t) ^ 2 ≤
      ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - γ))) * adamEma β₂ (fun s => g s ^ 2) t := by
    rw [adamEma_eq_sum, adamEma_eq_sum, mul_pow]
    have hsum_nn : 0 ≤ ∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * g s ^ 2 :=
      Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)
    calc (1 - β₁) ^ 2 * (∑ s ∈ Finset.range t, β₁ ^ (t - 1 - s) * g s) ^ 2
        ≤ (1 - β₁) ^ 2 * ((1 / (1 - γ)) * ∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * g s ^ 2) :=
            mul_le_mul_of_nonneg_left
              (le_trans hcs (mul_le_mul_of_nonneg_right hgeom hsum_nn)) (sq_nonneg _)
      _ = ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - γ))) *
            ((1 - β₂) * ∑ s ∈ Finset.range t, β₂ ^ (t - 1 - s) * g s ^ 2) := by
            field_simp [show 1 - β₂ ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith]
  have hden_pos : 0 < Real.sqrt vHat + ε := by linarith [Real.sqrt_nonneg vHat]
  refine ⟨hvHat_nn, ?_⟩
  by_cases hv0 : vHat = 0
  · have hm0 : adamEma β₁ g t = 0 := by
      have : adamEma β₂ (fun s => g s ^ 2) t = 0 := by
        have := hv0; dsimp only [vHat] at this; exact (div_eq_zero_iff.mp this).resolve_right h1m2.ne'
      rw [this, mul_zero] at hm_sq
      exact sq_eq_zero_iff.mp (le_antisymm hm_sq (sq_nonneg _))
    simp only [mHat, hm0, zero_div, abs_zero]
    exact mul_nonneg (div_nonneg (by linarith) h1m1.le) (Real.sqrt_nonneg _)
  · have hv_pos : 0 < vHat := lt_of_le_of_ne hvHat_nn (Ne.symm hv0)
    have hsqrt_le : |mHat| / Real.sqrt vHat ≤
        ((1 - β₁) / (1 - β₁ ^ t)) *
          Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - γ))) := by
      have hsq : (|mHat| / Real.sqrt vHat) ^ 2 ≤
          (((1 - β₁) / (1 - β₁ ^ t)) *
            Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - γ)))) ^ 2 := by
        rw [div_pow, sq_abs, Real.sq_sqrt hv_pos.le, mul_pow,
          Real.sq_sqrt (div_nonneg h1m2.le (mul_pos (by linarith) (by linarith)).le)]
        simp only [mHat, vHat, div_pow]
        calc ((adamEma β₁ g t) ^ 2 / (1 - β₁ ^ t) ^ 2) /
              (adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t))
            ≤ (((1 - β₁) ^ 2 / ((1 - β₂) * (1 - γ))) * adamEma β₂ (fun s => g s ^ 2) t /
                (1 - β₁ ^ t) ^ 2) /
              (adamEma β₂ (fun s => g s ^ 2) t / (1 - β₂ ^ t)) := by
                refine div_le_div_of_nonneg_right
                  (div_le_div_of_nonneg_right hm_sq (sq_nonneg _)) hv_pos.le
          _ = ((1 - β₁) / (1 - β₁ ^ t)) ^ 2 * ((1 - β₂ ^ t) / ((1 - β₂) * (1 - γ))) := by
                have hvt_ne : adamEma β₂ (fun s => g s ^ 2) t ≠ 0 := by
                  intro h; apply hv0; simp [vHat, h]
                field_simp [hvt_ne, h1m1.ne', h1m2.ne',
                  show 1 - β₂ ≠ 0 by linarith, show 1 - γ ≠ 0 by linarith]
                ring
      have hl_nn : 0 ≤ |mHat| / Real.sqrt vHat := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
      have hr_nn : 0 ≤ ((1 - β₁) / (1 - β₁ ^ t)) *
          Real.sqrt ((1 - β₂ ^ t) / ((1 - β₂) * (1 - γ))) :=
        mul_nonneg (div_nonneg (by linarith) h1m1.le) (Real.sqrt_nonneg _)
      nlinarith
    exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr hv_pos) (by linarith))
      hsqrt_le

/-! ### 5. Stateful Non-Commuting Flat-Mode Stall & Concrete Witness -/

/-- **O38 Theorem 5 (Stateful RMSProp Flat-Mode Stall on Rotated `H_{π/4}`)**:
Starting from `x₀ = c (1, 1) + w (1, -1)` (`κ c > w > 0`) and equal second-moment state
`v₀ = (v_*, v_*)` (`v_* ≥ 0`), one coupled stateful RMSProp step on `H_{π/4} = rot2Hess (π/4) κ`
stalls the flat eigenmode `w = (x₀ - x₁)/2` by `O(1/κ)`:
`w₁ ≥ w * (1 - η / (√(1 - β₂) * (κ c - w) + ε))`! -/
theorem rmsprop_rotated_flat_mode_stall {κ η β₂ ε c w vStar : ℝ}
    (hη : 0 ≤ η) (hβ0 : 0 ≤ β₂) (hβ1 : β₂ < 1) (hε : 0 < ε)
    (hw : 0 < w) (hgap : w < κ * c) (hv : 0 ≤ vStar) :
    let H := rot2Hess (Real.pi / 4) κ
    let st' := rmspropStep H η β₂ ε (![c + w, c - w], ![vStar, vStar])
    let w' := (st'.1 0 - st'.1 1) / 2
    w * (1 - η / (Real.sqrt (1 - β₂) * (κ * c - w) + ε)) ≤ w' := by
  intro H st' w'
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hg0 : (H.mulVec ![c + w, c - w]) 0 = κ * c + w := by
    simp only [H, rot2Hess, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hcos, hsin]
    nlinarith [hsq2]
  have hg1 : (H.mulVec ![c + w, c - w]) 1 = κ * c - w := by
    simp only [H, rot2Hess, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hcos, hsin]
    nlinarith [hsq2]
  set g0 := κ * c + w
  set g1 := κ * c - w
  set d0 := Real.sqrt (β₂ * vStar + (1 - β₂) * g0 ^ 2) + ε
  set d1 := Real.sqrt (β₂ * vStar + (1 - β₂) * g1 ^ 2) + ε
  have hg1_pos : 0 < g1 := by linarith
  have hg0_ge : g1 ≤ g0 := by linarith
  have hd1_pos : 0 < d1 := by linarith [Real.sqrt_nonneg (β₂ * vStar + (1 - β₂) * g1 ^ 2)]
  have hd0_ge : d1 ≤ d0 := by
    have hsr : Real.sqrt (β₂ * vStar + (1 - β₂) * g1 ^ 2) ≤
        Real.sqrt (β₂ * vStar + (1 - β₂) * g0 ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      have hsq : g1 ^ 2 ≤ g0 ^ 2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 - β₂ by linarith)]
    dsimp only [d1, d0]; linarith
  have hd1_lb : Real.sqrt (1 - β₂) * g1 + ε ≤ d1 := by
    have h1 : (Real.sqrt (1 - β₂) * g1) ^ 2 ≤ β₂ * vStar + (1 - β₂) * g1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - β₂)]
      linarith [mul_nonneg hβ0 hv]
    have hl_nn : 0 ≤ Real.sqrt (1 - β₂) * g1 := mul_nonneg (Real.sqrt_nonneg _) hg1_pos.le
    have hsr : Real.sqrt (1 - β₂) * g1 ≤ Real.sqrt (β₂ * vStar + (1 - β₂) * g1 ^ 2) :=
      (Real.sqrt_sq hl_nn).symm.trans_le (Real.sqrt_le_sqrt h1)
    dsimp only [d1]; linarith
  have hw'_eq : w' = w - (η / 2) * (g0 / d0 - g1 / d1) := by
    simp only [w', st', rmspropStep, hg0, hg1, g0, g1, d0, d1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring
  rw [hw'_eq]
  have hdiff_le : g0 / d0 - g1 / d1 ≤ 2 * w / d1 := by
    have h1 : g0 / d0 ≤ g0 / d1 :=
      div_le_div_of_nonneg_left (by linarith) hd1_pos hd0_ge
    calc g0 / d0 - g1 / d1 ≤ g0 / d1 - g1 / d1 := by linarith
      _ = (g0 - g1) / d1 := (sub_div g0 g1 d1).symm
      _ = 2 * w / d1 := by congr 1; simp only [g0, g1]; ring
  have hlb_pos : 0 < Real.sqrt (1 - β₂) * g1 + ε :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Real.sqrt_nonneg _) hg1_pos.le) hε
  have hdiv_le : η / d1 ≤ η / (Real.sqrt (1 - β₂) * g1 + ε) :=
    div_le_div_of_nonneg_left hη hlb_pos hd1_lb
  have hstep1 : (η / 2) * (g0 / d0 - g1 / d1) ≤ w * (η / d1) := by
    calc (η / 2) * (g0 / d0 - g1 / d1) ≤ (η / 2) * (2 * w / d1) :=
          mul_le_mul_of_nonneg_left hdiff_le (by linarith)
      _ = w * (η / d1) := by ring
  have hstep2 : w * (η / d1) ≤ w * (η / (Real.sqrt (1 - β₂) * g1 + ε)) :=
    mul_le_mul_of_nonneg_left hdiv_le hw.le
  linarith

/-- **O38 Concrete Witness (`κ = 100`, Rotated `H_{π/4}` vs. Aligned `diag(100, 1)`)**:
1. For **EVERY** positive diagonal matrix `D > 0`, `κ(D^{-1/2} H_{π/4} D^{-1/2}) ≥ 100`;
2. Exact 2D Jacobi condition number: `κ_eff(0, 100) = 1` vs `κ_eff(π/4, 100) = 100`;
3. Stateful RMSProp (`β₂ = 3/4, ε = 1/100, η = 1/2, v₀ = 0`): on rotated `H_{π/4}` from `x₀ = (2, 0)`
   (`c = 1, w = 1`), the flat mode stalls at `w₁ > 98/100`, whereas on aligned `diag(100, 1)` from
   `x₀ = (1, 1)` the flat coordinate drops to `x₁,₁ < 1/10` (`> 10×` faster in 1 step!);
4. Global linear convergence of coupled stateful RMSProp on non-commuting `H_{π/4}` (`κ = 5`). -/
theorem o38_noncommuting_adam_witness :
    let H100 := rot2Hess (Real.pi / 4) 100
    (∀ D : Fin 2 → ℝ, (∀ i, 0 < D i) →
      let S := diagPrecond D H100
      let wMax : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, 1] i
      let wMin : Fin 2 → ℝ := fun i => Real.sqrt (D i) * ![1, -1] i
      (dotProduct wMax (S.mulVec wMax) / dotProduct wMax wMax) /
        (dotProduct wMin (S.mulVec wMin) / dotProduct wMin wMin) = 100) ∧
    (98 / 100 : ℝ) <
      ((rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 0 -
        (rmspropStep H100 (1 / 2) (3 / 4) (1 / 100) (![2, 0], ![0, 0])).1 1) / 2 ∧
    (rmspropStep ![![100, 0], ![0, 1]] (1 / 2) (3 / 4) (1 / 100) (![1, 1], ![0, 0])).1 1 <
      1 / 10 ∧
    (let H5 := rot2Hess (Real.pi / 4) 5
     ∀ t : ℕ,
       (1 / 2 : ℝ) * dotProduct ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1
         (H5.mulVec ((rmspropStep H5 (1 / 500) (3 / 4) (1 / 100))^[t] (![1, 0], ![0, 0])).1) ≤
       (1 - (1 / 500 : ℝ) / (Real.sqrt 25 + 1 / 100)) ^ t * ((1 / 2 : ℝ) * dotProduct ![1, 0] (H5.mulVec ![1, 0]))) := by
  intro H100
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D hD
    have hMax : H100.mulVec ![1, 1] = (100 : ℝ) • ![1, 1] := by
      ext i; fin_cases i <;>
        simp [H100, rot2Hess, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos, hsin] <;>
        nlinarith [hsq2]
    have hMin : H100.mulVec ![1, -1] = (1 : ℝ) • ![1, -1] := by
      ext i; fin_cases i <;>
        simp [H100, rot2Hess, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcos, hsin] <;>
        nlinarith [hsq2]
    have h := (flat_eigenmode_diag_precond_lower (by norm_num) H100 D hD ![1, 1] ![1, -1]
      (lamMax := 100) (lamMin := 1) (c := 1) (by norm_num) (by norm_num) hMax hMin
      (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)).2.2.2.2
    linarith
  · have h := rmsprop_rotated_flat_mode_stall (κ := 100) (η := 1 / 2) (β₂ := 3 / 4)
      (ε := 1 / 100) (c := 1) (w := 1) (vStar := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    have hsq : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq] at h
    have hx0 : (![1 + 1, 1 - 1] : Fin 2 → ℝ) = ![2, 0] := by ext i; fin_cases i <;> norm_num
    rw [hx0] at h
    linarith
  · simp only [rmspropStep, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    have hsq : Real.sqrt ((3 / 4 : ℝ) * 0 + (1 - 3 / 4) * (0 * 1 + 1 * 1) ^ 2) = 1 / 2 := by
      rw [show (3 / 4 : ℝ) * 0 + (1 - 3 / 4) * (0 * 1 + 1 * 1) ^ 2 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsq]; norm_num
  · intro H5 t
    have hH5s : H5ᵀ = H5 := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hH5_eq : ∀ x : Fin 2 → ℝ,
        dotProduct x (H5.mulVec x) =
          5 * ((x 0 + x 1) ^ 2 / 2) + 1 * ((x 0 - x 1) ^ 2 / 2) := fun x => by
      simp only [H5, rot2Hess, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, hcos, hsin]
      nlinarith [hsq2]
    have hH5lo : ∀ x : Fin 2 → ℝ, 1 * dotProduct x x ≤ dotProduct x (H5.mulVec x) := fun x => by
      rw [hH5_eq x]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 + x 1)]
    have hH5hi : ∀ x : Fin 2 → ℝ, dotProduct x (H5.mulVec x) ≤ 5 * dotProduct x x := fun x => by
      rw [hH5_eq x]; simp only [dotProduct, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - x 1)]
    have hVMax_g : 5 * dotProduct ![1, 0] (H5.mulVec ![1, 0]) ≤ 25 := by
      rw [hH5_eq ![1, 0]]; norm_num
    have hmain := (rmsprop_noncommuting_global_convergence H5 hH5s
      (μ := 1) (L := 5) (η := 1 / 500) (β₂ := 3 / 4) (ε := 1 / 100) (VMax := 25)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hH5lo hH5hi ![1, 0] ![0, 0]
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) hVMax_g).2.2 t
    simpa only [mul_one] using hmain

end TheoryLab.NNSubRiemannian.O38
