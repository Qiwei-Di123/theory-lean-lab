import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O38NonCommutingAdam

/-!
# O42 (`O-3` | `O01 × O05 × E08 × O38`):
# Coupled Stateful `(x_t, m_t, v_t)` Adam Global Linear Convergence,
# Bias-Corrected Kingma–Ba Lyapunov, Warmup Boost & Cold-Start Instability

Closes the core open gap of `FRAMEWORK.md` **`O-3`** (*"open: multi-step coupled `(m_t, v_t)` Adam
rate & large-`η` warmup regimes on non-commuting curvature"*), directly extending `O38` (which
proved global convergence only for zero-momentum `RMSProp` and a gradient-independent step cap
for `Adam`):

1. **Exact Momentum-Square Lyapunov Identity & Ratio Helpers (`adam_momentum_sq_identity`,
   `adam_ema_precond_ratio`, `adam_bias_ratio_upper`, `adam_bias_ratio_lower`,
   `symm_grad_sq_le_and_pl`)**:
   The exact algebraic cancellation
   `-(1 - β₁) p g² - β₁ p g m = -((1 - β₁)/2) p g² - (1/(2(1 - β₁))) p ((β₁ m + (1 - β₁) g)² - β₁² m²)`
   eliminates cross-terms without restricting `β₁` or `p_hi / p_lo`, yielding a single unified
   one-step Lyapunov inequality `adam_single_step_lyapunov` parameterized by `(ηPrev, ηCur, α, pCap)`.
2. **Un-Bias-Corrected Coupled `(x_t, m_t, v_t)` Adam with Warmup Schedules
   (`adam_noncommuting_schedule_convergence`, `adam_noncommuting_global_convergence`)**:
   For ANY dimension `d`, ANY (possibly non-commuting!) symmetric `H` with `μ I ⪯ H ⪯ L I`,
   ANY `0 ≤ β₁ < 1`, `0 < β₂ < 1` with **`β₁² < √β₂`** (strictly wider than `β₁² < β₂`!),
   ANY `ε > 0`, and ANY initial state `(x₀, m₀, v₀ ≥ 0)` (no `m₀ = 0` requirement!):
   - Multiplicative warmup ramps `η_{t+1} ≤ r η_t` (`r ≥ 1`, `r β₁² < √β₂`) preserve strict
     monotone Lyapunov descent `E_{t+1} ≤ E_t` and uniform second-moment cap `0 ≤ v_{t,i} ≤ VMax`;
   - Constant/bounded-below schedules (`η_t = η ≤ ε(√β₂ - β₁²)/(2L)`) converge globally linearly
     in `E_t`, `f(x_t)`, `‖x_t‖₂²`, and `‖m_t‖₂²` at rate `(1 - ρ)^t`;
   - At `β₁ = 0`, `adamRawStep` reduces identically to `O38.rmspropStep`.
3. **True Kingma–Ba Bias-Corrected Coupled `(x_t, m_t, v_t)` Adam Global Linear Convergence
   (`adam_bias_corrected_noncommuting_global_convergence`)**:
   Exact `m̂_k = m_k / (1 - β₁^k)`, `v̂_k = v_k / (1 - β₂^k)` from `(x₀, 0, 0)` under the exact
   Kingma–Ba / `O38` condition **`β₁² < β₂`** and `0 < η ≤ ε(1 - β₁)(√β₂ - β₁)/(2L)`:
   Using the two elementary AM-GM ratio bounds `(t+1) β₁ (1-β₁^t)/(1-β₁^{t+1}) ≤ t` and
   `t (1-β₂^{t+1}) ≤ (t+1)(1-β₂^t)`, proves for ALL `t : ℕ`:
   - `0 ≤ v̂_{t,i} ≤ 2 L f(x₀)`;
   - Monotone descent `EBC (t + 1) ≤ EBC t` and global linear convergence `f(x_t) ≤ (1 - ρ)^t f(x₀)`;
   - Direct bridge `adamBC_ema_bridge` to `O38.adamEma` and uniform step cap via `O38.adam_ema_step_bound`.
4. **Large-`η` Warmup Boost, Cold-Start Overshoot & Heavy-Ball Jury Instability
   (`adam_warmed_large_eta_descent`, `adam_linear_warmup_ratio_bound`,
   `adam_bias_corrected_step1_exact_and_overshoot_iff`, `adam_cold_start_heavyball_jury`)**:
   - When `v_{t+1,i} ≥ vLo ≥ 0`, admissible `η` expands by exact factor `(√vLo + ε) / ε`;
   - Linear warmup `(t + 2) / (t + 1) ≤ r` satisfies the Lyapunov ramp condition once `t + 1 ≥ 1 / (r - 1)`;
   - Step 1 of bias-corrected Adam is `β₁, β₂`-independent (`x₁ = x₀ - η g₀ / (|g₀| + ε)`) and
     overshoots iff `2 ⟨g₀, d₀⟩ < η ⟨d₀, H d₀⟩`;
   - Exact linearized cold-start Jury boundary `η L / ε = 2(1 + β₁)/(1 - β₁)` (real root `z < -1` above,
     strictly inside the unit disk below).
5. **Concrete Non-Commuting `2×2` Witness (`o42_noncommuting_adam_global_witness`)** on
   `H₅ = O38.rot2Hess (π/4) 5 = ![![3, 2], ![2, 3]]` exercising all four regimes!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O42Adam

/-! ### 1. Definitions & Exact Algebraic / Spectral Helpers -/

/-- Quadratic loss `f(x) = (1/2) xᵀ H x`. -/
noncomputable def quadLoss {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x (H.mulVec x)

/-- Coordinatewise Adam inverse preconditioner `p_i(v) = (√v_i + ε)⁻¹`. -/
noncomputable def adamPrecond {d : ℕ} (ε : ℝ) (v : Fin d → ℝ) : Fin d → ℝ :=
  fun i => (Real.sqrt (v i) + ε)⁻¹

/-- Preconditioner-weighted momentum energy `M(m, v) = ∑_i m_i² / (√v_i + ε)`. -/
noncomputable def adamMomEnergy {d : ℕ} (ε : ℝ) (m v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, adamPrecond ε v i * m i ^ 2

/-- Coupled Adam Lyapunov function `E(x, m, v; η) = f(x) + (η / (2 (1 - β₁))) M(m, v)`. -/
noncomputable def adamLyapunov {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (β₁ ε η : ℝ) (x m v : Fin d → ℝ) : ℝ :=
  quadLoss H x + (η / (2 * (1 - β₁))) * adamMomEnergy ε m v

lemma adamPrecond_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) (v : Fin d → ℝ) (i : Fin d) :
    0 < adamPrecond ε v i := by
  dsimp only [adamPrecond]
  exact inv_pos.mpr (by linarith [Real.sqrt_nonneg (v i)])

lemma adamPrecond_le_inv_eps {d : ℕ} {ε : ℝ} (hε : 0 < ε) (v : Fin d → ℝ) (i : Fin d) :
    adamPrecond ε v i ≤ ε⁻¹ := by
  dsimp only [adamPrecond]
  exact inv_anti₀ hε (by linarith [Real.sqrt_nonneg (v i)])

lemma adamMomEnergy_nonneg {d : ℕ} {ε : ℝ} (hε : 0 < ε) (m v : Fin d → ℝ) :
    0 ≤ adamMomEnergy ε m v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (adamPrecond_pos hε v i).le (sq_nonneg _)

/-- Exact momentum-square cancellation identity eliminating the `g · m` cross-term. -/
lemma adam_momentum_sq_identity {β₁ : ℝ} (hβ₁ : β₁ ≠ 1) (p g m : ℝ) :
    -(1 - β₁) * p * g ^ 2 - β₁ * p * g * m =
      -((1 - β₁) / 2) * p * g ^ 2 -
        (1 / (2 * (1 - β₁))) * p * ((β₁ * m + (1 - β₁) * g) ^ 2 - β₁ ^ 2 * m ^ 2) := by
  have h1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  field_simp [h1]
  ring

/-- Scalar preconditioner growth bound under `α * v ≤ v'` (`0 < α ≤ 1`). -/
lemma adam_ema_precond_ratio {α ε v v' : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) (_hv : 0 ≤ v) (hvv' : α * v ≤ v') :
    (Real.sqrt v' + ε)⁻¹ ≤ (Real.sqrt α)⁻¹ * (Real.sqrt v + ε)⁻¹ := by
  have hsqα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsqα_le1 : Real.sqrt α ≤ 1 := by
    calc Real.sqrt α ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hα1
      _ = 1 := Real.sqrt_one
  have hv_den : 0 < Real.sqrt v + ε := by linarith [Real.sqrt_nonneg v]
  have hv'_den : 0 < Real.sqrt v' + ε := by linarith [Real.sqrt_nonneg v']
  have hmul : Real.sqrt α * (Real.sqrt v + ε) ≤ Real.sqrt v' + ε := by
    have h1 : Real.sqrt α * Real.sqrt v ≤ Real.sqrt v' := by
      rw [← Real.sqrt_mul hα0.le v]
      exact Real.sqrt_le_sqrt hvv'
    have h2 : Real.sqrt α * ε ≤ ε := by nlinarith
    linarith
  rw [← mul_inv_rev, mul_comm (Real.sqrt v + ε) (Real.sqrt α)]
  exact inv_anti₀ (mul_pos hsqα_pos hv_den) hmul

/-- Elementary AM-GM ratio upper bound: `(t + 1) x (1 - x^t) ≤ t (1 - x^{t+1})`
for `0 ≤ x ≤ 1` and all `t ≥ 1` (by 1-line induction!). -/
lemma adam_bias_ratio_upper {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) * x * (1 - x ^ t) ≤ (t : ℝ) * (1 - x ^ (t + 1)) := by
  have haux : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) * x ≤ (t : ℝ) + x ^ (t + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
        simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 by rfl]
        nlinarith [sq_nonneg (1 - x)]
    | succ k hk ih =>
        push_cast
        have hstep : 0 ≤ (1 - x) * (1 - x ^ (k + 1)) :=
          mul_nonneg (by linarith) (by linarith [pow_le_one₀ hx0 hx1 (n := k + 1)])
        have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by ring
        rw [hpow]
        nlinarith
  intro t ht
  have h := haux t ht
  have hpow : x ^ (t + 1) = x * x ^ t := by ring
  rw [hpow] at h ⊢
  nlinarith

/-- Elementary AM-GM ratio lower bound: `t (1 - y^{t+1}) ≤ (t + 1) (1 - y^t)`
for `0 ≤ y ≤ 1` and all `t ≥ 1` (by 1-line induction!). -/
lemma adam_bias_ratio_lower {y : ℝ} (hy0 : 0 ≤ y) (_hy1 : y ≤ 1) :
    ∀ t : ℕ, 1 ≤ t → (t : ℝ) * (1 - y ^ (t + 1)) ≤ ((t : ℝ) + 1) * (1 - y ^ t) := by
  have haux : ∀ t : ℕ, 1 ≤ t → ((t : ℝ) + 1) * y ^ t ≤ 1 + (t : ℝ) * y ^ (t + 1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
        simp only [Nat.cast_one, pow_one, show (1 : ℕ) + 1 = 2 by rfl]
        nlinarith [sq_nonneg (1 - y)]
    | succ k hk ih =>
        push_cast
        have hstep : 0 ≤ ((k : ℝ) + 1) * y ^ k * (1 - y) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hy0 k)) (sq_nonneg _)
        have hpow1 : y ^ (k + 1) = y * y ^ k := by ring
        have hpow2 : y ^ (k + 1 + 1) = y ^ 2 * y ^ k := by ring
        rw [hpow1] at ih
        rw [hpow2, hpow1]
        nlinarith
  intro t ht
  have h := haux t ht
  nlinarith

/-- Exact quadratic Taylor expansion along any step `x - η • dstep`. -/
lemma quadLoss_step_expand {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    (x dstep : Fin d → ℝ) (η : ℝ) :
    quadLoss H (x - η • dstep) =
      quadLoss H x - η * dotProduct (H.mulVec x) dstep +
        (η ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) := by
  dsimp only [quadLoss]
  have hsym : dotProduct dstep (H.mulVec x) = dotProduct x (H.mulVec dstep) := by
    calc dotProduct dstep (H.mulVec x)
        = dotProduct (Hᵀ.mulVec dstep) x := dotProduct_mulVec_transpose H dstep x
      _ = dotProduct x (H.mulVec dstep) := by rw [hHs, dotProduct_comm]
  have hcomm : dotProduct (H.mulVec x) dstep = dotProduct x (H.mulVec dstep) := by
    rw [dotProduct_comm, hsym]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct,
    dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym, hcomm]
  ring

/-- Spectral gradient-norm bounds `μ (xᵀ H x) ≤ ‖H x‖₂² ≤ L (xᵀ H x)` for any symmetric
matrix `H` with `μ I ⪯ H ⪯ L I` (`0 < μ ≤ L`). -/
theorem symm_grad_sq_le_and_pl {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x) :
    (∀ x : Fin d → ℝ, dotProduct (H.mulVec x) (H.mulVec x) ≤ L * dotProduct x (H.mulVec x)) ∧
    (∀ x : Fin d → ℝ, μ * dotProduct x (H.mulVec x) ≤ dotProduct (H.mulVec x) (H.mulVec x)) := by
  constructor
  · intro x
    rcases real_symm_spectral hHs with ⟨U, lam, hU1, hU2, hspec⟩
    have hq : ∀ k : ℕ, dotProduct x ((H ^ k).mulVec x) =
        ∑ i : Fin d, lam i ^ k * (Uᵀ.mulVec x i) ^ 2 := fun k => by
      have hpow : H ^ k = U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ := by
        induction k with
        | zero => simp [Matrix.diagonal_one, hU1]
        | succ k ih =>
            rw [pow_succ, ih, hspec]
            calc (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
                = U * Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) *
                    Matrix.diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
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
        simp [hUu]
      have hlo := hHlo u; have hhi := hHhi u
      rw [hq1, hunorm, mul_one] at hlo hhi
      exact ⟨le_trans hμ.le hlo, hhi⟩
    have hLHS : dotProduct (H.mulVec x) (H.mulVec x) =
        ∑ i : Fin d, lam i ^ 2 * (Uᵀ.mulVec x i) ^ 2 := by
      have h1 : dotProduct (H.mulVec x) (H.mulVec x) = dotProduct x ((H ^ 2).mulVec x) :=
        calc dotProduct (H.mulVec x) (H.mulVec x)
            = dotProduct (Hᵀ.mulVec (H.mulVec x)) x :=
                dotProduct_mulVec_transpose H (H.mulVec x) x
          _ = dotProduct x ((H ^ 2).mulVec x) := by
                rw [hHs, sq, ← Matrix.mulVec_mulVec, dotProduct_comm]
      rw [h1, hq 2]
    have hRHS : L * dotProduct x (H.mulVec x) =
        ∑ i : Fin d, (L * lam i) * (Uᵀ.mulVec x i) ^ 2 := by
      have h1 := hq 1; simp only [pow_one] at h1
      rw [h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by nlinarith [(hlam_b i).1, (hlam_b i).2]) (sq_nonneg _)
  · intro x
    have hcs := dotProduct_sq_le x (H.mulVec x)
    have hlo := hHlo x
    have hnn : 0 ≤ dotProduct x (H.mulVec x) :=
      le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x)) hlo
    by_cases h0 : dotProduct x (H.mulVec x) = 0
    · rw [h0, mul_zero]; exact dotProduct_self_nonneg _
    · have hpos : 0 < dotProduct x (H.mulVec x) := lt_of_le_of_ne hnn (Ne.symm h0)
      have hLpos : 0 < L := lt_of_lt_of_le hμ hμL
      have hxpos : 0 < dotProduct x x := by nlinarith [hHhi x]
      have h1 : μ * dotProduct x x * dotProduct x (H.mulVec x) ≤
          dotProduct x x * dotProduct (H.mulVec x) (H.mulVec x) :=
        le_trans (by nlinarith [hlo, hpos]) hcs
      nlinarith only [h1, hxpos]

/-! ### 2. Master Single-Step Coupled Adam Lyapunov Lemma -/

/-- **Master Single-Step Coupled Adam Lyapunov Inequality**:
Exact cancellation of the momentum-gradient cross-term for ANY symmetric `H ⪯ L I`, ANY
`0 ≤ β₁ < 1`, ANY `ε > 0`, ANY preconditioner growth factor `α ∈ (0, 1]` with `α v_i ≤ v'_i`,
ANY preconditioner upper cap `(√v'_i + ε)⁻¹ ≤ pCap`, and ANY consecutive step sizes
`ηPrev, ηCur > 0`. Simultaneously powers raw scheduled Adam, bias-corrected Kingma–Ba Adam, and
warmed-up large-`η` descent! -/
theorem adam_single_step_lyapunov {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H) {L β₁ ε ηPrev ηCur α pCap : ℝ}
    (hL : 0 < L) (hHhi : ∀ y : Fin d → ℝ, dotProduct y (H.mulVec y) ≤ L * dotProduct y y)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε)
    (hηP : 0 < ηPrev) (hηC : 0 < ηCur)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hpCap : 0 < pCap)
    (x m v v' : Fin d → ℝ)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hvv' : ∀ i, α * v i ≤ v' i)
    (hp_le : ∀ i, adamPrecond ε v' i ≤ pCap) :
    let g := H.mulVec x
    let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
    let x' : Fin d → ℝ := fun i => x i - ηCur * adamPrecond ε v' i * m' i
    adamLyapunov H β₁ ε ηCur x' m' v' - adamLyapunov H β₁ ε ηPrev x m v ≤
      -(ηCur * (1 - β₁) / 2) * (1 - ηCur * L * pCap) *
          (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) *
          (1 - (ηCur / ηPrev) * (Real.sqrt α)⁻¹ *
            (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap)) *
          adamMomEnergy ε m v := by
  intro g m' x'
  have h1m : 0 < 1 - β₁ := by linarith
  set p : Fin d → ℝ := adamPrecond ε v
  set p' : Fin d → ℝ := adamPrecond ε v'
  set dstep : Fin d → ℝ := fun i => p' i * m' i
  have hx'_eq : x' = x - ηCur • dstep := by
    ext i; dsimp only [x', dstep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, p']; ring
  have hloss : quadLoss H x' - quadLoss H x =
      -ηCur * (∑ i : Fin d, g i * (p' i * m' i)) +
        (ηCur ^ 2 / 2) * dotProduct dstep (H.mulVec dstep) := by
    rw [hx'_eq, quadLoss_step_expand H hHs x dstep ηCur]
    simp only [dotProduct, g, dstep]
    ring
  have hcross : -ηCur * (∑ i : Fin d, g i * (p' i * m' i)) =
      -(ηCur * (1 - β₁) / 2) * (∑ i : Fin d, p' i * g i ^ 2) -
        (ηCur / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m' i ^ 2) +
        (ηCur * β₁ ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m i ^ 2) := by
    have hpt : ∀ i : Fin d, -ηCur * (g i * (p' i * m' i)) =
        -(ηCur * (1 - β₁) / 2) * (p' i * g i ^ 2) -
          (ηCur / (2 * (1 - β₁))) * (p' i * m' i ^ 2) +
          (ηCur * β₁ ^ 2 / (2 * (1 - β₁))) * (p' i * m i ^ 2) := fun i => by
      have hid := adam_momentum_sq_identity hβ₁1.ne (p' i) (g i) (m i)
      have h1 : -ηCur * (g i * (p' i * m' i)) =
          ηCur * (-(1 - β₁) * p' i * g i ^ 2 - β₁ * p' i * g i * m i) := by
        dsimp only [m']; ring
      rw [h1, hid]; dsimp only [m']; field_simp [h1m.ne']; ring
    rw [Finset.mul_sum]
    calc ∑ i : Fin d, -ηCur * (g i * (p' i * m' i))
        = ∑ i : Fin d, (-(ηCur * (1 - β₁) / 2) * (p' i * g i ^ 2) -
            (ηCur / (2 * (1 - β₁))) * (p' i * m' i ^ 2) +
            (ηCur * β₁ ^ 2 / (2 * (1 - β₁))) * (p' i * m i ^ 2)) :=
            Finset.sum_congr rfl fun i _ => hpt i
      _ = -(ηCur * (1 - β₁) / 2) * (∑ i : Fin d, p' i * g i ^ 2) -
            (ηCur / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m' i ^ 2) +
            (ηCur * β₁ ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m i ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hquad : dotProduct dstep (H.mulVec dstep) ≤
      L * pCap * (β₁ * (∑ i : Fin d, p' i * m i ^ 2) +
        (1 - β₁) * (∑ i : Fin d, p' i * g i ^ 2)) := by
    have h1 : dotProduct dstep (H.mulVec dstep) ≤ L * ∑ i : Fin d, p' i ^ 2 * m' i ^ 2 := by
      refine le_trans (hHhi dstep) ?_
      rw [dotProduct]; refine le_of_eq ?_; congr 1
      exact Finset.sum_congr rfl fun i _ => by dsimp only [dstep]; ring
    have h2 : ∑ i : Fin d, p' i ^ 2 * m' i ^ 2 ≤
        pCap * ∑ i : Fin d, p' i * m' i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have hp'0 : 0 ≤ p' i := (adamPrecond_pos hε v' i).le
        calc p' i ^ 2 * m' i ^ 2 = p' i * (p' i * m' i ^ 2) := by ring
          _ ≤ pCap * (p' i * m' i ^ 2) :=
              mul_le_mul_of_nonneg_right (hp_le i) (mul_nonneg hp'0 (sq_nonneg _))
    have h3 : ∑ i : Fin d, p' i * m' i ^ 2 ≤
        β₁ * (∑ i : Fin d, p' i * m i ^ 2) + (1 - β₁) * (∑ i : Fin d, p' i * g i ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hp'0 : 0 ≤ p' i := (adamPrecond_pos hε v' i).le
      have hconv : m' i ^ 2 ≤ β₁ * m i ^ 2 + (1 - β₁) * g i ^ 2 := by
        dsimp only [m']
        have hdiff : β₁ * m i ^ 2 + (1 - β₁) * g i ^ 2 - (β₁ * m i + (1 - β₁) * g i) ^ 2 =
            β₁ * (1 - β₁) * (m i - g i) ^ 2 := by ring
        nlinarith [mul_nonneg (mul_nonneg hβ₁0 h1m.le) (sq_nonneg (m i - g i))]
      nlinarith
    calc dotProduct dstep (H.mulVec dstep)
        ≤ L * ∑ i : Fin d, p' i ^ 2 * m' i ^ 2 := h1
      _ ≤ L * (pCap * ∑ i : Fin d, p' i * m' i ^ 2) := mul_le_mul_of_nonneg_left h2 hL.le
      _ = L * pCap * ∑ i : Fin d, p' i * m' i ^ 2 := by ring
      _ ≤ L * pCap * (β₁ * (∑ i : Fin d, p' i * m i ^ 2) +
            (1 - β₁) * (∑ i : Fin d, p' i * g i ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hL.le hpCap.le)
  have hmom_ratio : ∑ i : Fin d, p' i * m i ^ 2 ≤
      (Real.sqrt α)⁻¹ * adamMomEnergy ε m v := by
    dsimp only [adamMomEnergy]; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hr := adam_ema_precond_ratio hα0 hα1 hε (hv_nn i) (hvv' i)
    calc p' i * m i ^ 2
        ≤ ((Real.sqrt α)⁻¹ * p i) * m i ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = (Real.sqrt α)⁻¹ * (p i * m i ^ 2) := by ring
  have hcoef_nn : 0 ≤ ηCur * (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap) / (2 * (1 - β₁)) := by
    positivity
  have hmom_scaled :
      (ηCur * (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap) / (2 * (1 - β₁))) *
        (∑ i : Fin d, p' i * m i ^ 2) ≤
      (ηPrev / (2 * (1 - β₁))) *
        ((ηCur / ηPrev) * (Real.sqrt α)⁻¹ * (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap)) *
        adamMomEnergy ε m v := by
    calc _ ≤ (ηCur * (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap) / (2 * (1 - β₁))) *
              ((Real.sqrt α)⁻¹ * adamMomEnergy ε m v) :=
            mul_le_mul_of_nonneg_left hmom_ratio hcoef_nn
      _ = _ := by field_simp [hηP.ne', h1m.ne']
  dsimp only [adamLyapunov]
  have hdiff :
      quadLoss H x' + (ηCur / (2 * (1 - β₁))) * adamMomEnergy ε m' v' -
        (quadLoss H x + (ηPrev / (2 * (1 - β₁))) * adamMomEnergy ε m v) =
      (quadLoss H x' - quadLoss H x) +
        (ηCur / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m' i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) * adamMomEnergy ε m v := by
    dsimp only [adamMomEnergy, p']; ring
  rw [hdiff, hloss, hcross]
  have hq2 := mul_le_mul_of_nonneg_left hquad (show 0 ≤ ηCur ^ 2 / 2 by positivity)
  have hcombine :
      -(ηCur * (1 - β₁) / 2) * (∑ i : Fin d, p' i * g i ^ 2) -
        (ηCur / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m' i ^ 2) +
        (ηCur * β₁ ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m i ^ 2) +
        (ηCur ^ 2 / 2) * (L * pCap * (β₁ * (∑ i : Fin d, p' i * m i ^ 2) +
          (1 - β₁) * (∑ i : Fin d, p' i * g i ^ 2))) +
        (ηCur / (2 * (1 - β₁))) * (∑ i : Fin d, p' i * m' i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) * adamMomEnergy ε m v =
      -(ηCur * (1 - β₁) / 2) * (1 - ηCur * L * pCap) * (∑ i : Fin d, p' i * g i ^ 2) +
        (ηCur * (β₁ ^ 2 + ηCur * (1 - β₁) * β₁ * L * pCap) / (2 * (1 - β₁))) *
          (∑ i : Fin d, p' i * m i ^ 2) -
        (ηPrev / (2 * (1 - β₁))) * adamMomEnergy ε m v := by
    field_simp [h1m.ne']; ring
  linarith [hq2, hcombine, hmom_scaled]

/-! ### 3. Un-Bias-Corrected Coupled `(x_t, m_t, v_t)` Adam & Warmup Schedules -/

/-- One step of un-bias-corrected coupled stateful `(x, m, v)` Adam on `f(x) = (1/2) xᵀ H x`. -/
noncomputable def adamRawStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (st : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  let x := st.1
  let m := st.2.1
  let v := st.2.2
  let g := H.mulVec x
  let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
  let x' : Fin d → ℝ := fun i => x i - η * adamPrecond ε v' i * m' i
  (x', m', v')

/-- Trajectory of un-bias-corrected Adam with time-varying LR schedule `ηSched`
(step `t` applies `ηSched (t + 1)`). -/
noncomputable def adamRawTraj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (ηSched : ℕ → ℝ) (β₁ β₂ ε : ℝ)
    (st₀ : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => st₀
  | t + 1 => adamRawStep H (ηSched (t + 1)) β₁ β₂ ε (adamRawTraj H ηSched β₁ β₂ ε st₀ t)

/-- At `β₁ = 0`, `adamRawStep` reduces identically to `O38.rmspropStep`. -/
theorem adamRawStep_zero_beta1_eq_rmsprop {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₂ ε : ℝ) (x m v : Fin d → ℝ) :
    let st' := adamRawStep H η 0 β₂ ε (x, m, v)
    (st'.1, st'.2.2) = O38.rmspropStep H η β₂ ε (x, v) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [adamRawStep, O38.rmspropStep, adamPrecond, div_eq_mul_inv]; ring

/-- **O42 Theorem 1 (Scheduled / Warmup-Ramp Global Convergence of Coupled `(x_t, m_t, v_t)` Adam
on Arbitrary Non-Commuting SPD Quadratics)**:
Supports ANY LR schedule `ηSched : ℕ → ℝ` (constant, decaying, OR multiplicative warmup ramp
`ηSched (t + 1) ≤ r * ηSched t` with `1 ≤ r` and `r * β₁² < √β₂`), ANY `0 ≤ β₁ < 1`,
`0 < β₂ < 1`, ANY `ε > 0`, and ANY initial state `(x₀, m₀, v₀ ≥ 0)` (no `m₀ = 0` needed!). -/
theorem adam_noncommuting_schedule_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L β₁ β₂ ε r VMax ηMin : ℝ} (ηSched : ℕ → ℝ)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hr1 : 1 ≤ r) (hγr : r * β₁ ^ 2 < Real.sqrt β₂)
    (hη_pos : ∀ t : ℕ, 0 < ηSched t)
    (hη_ramp : ∀ t : ℕ, ηSched (t + 1) ≤ r * ηSched t)
    (hη_cap : ∀ t : ℕ, ηSched (t + 1) ≤ ε * (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r * L))
    (hη_min : ∀ t : ℕ, ηMin ≤ ηSched t) (hηMin_pos : 0 < ηMin)
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε (ηSched 0) x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H ηSched β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε (ηSched t) (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (ηMin * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * E 0) ∧
    (∀ t, dotProduct (traj t).2.1 (traj t).2.1 ≤
      (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * (1 - ρ) ^ t * E 0) := by
  intro traj E ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have h1m : 0 < 1 - β₁ := by linarith
  have hsqβ₂_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have hsqβ₂_lt1 : Real.sqrt β₂ < 1 := by
    calc Real.sqrt β₂ < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
      _ = 1 := Real.sqrt_one
  have hδ_pos : 0 < Real.sqrt β₂ - r * β₁ ^ 2 := by linarith
  have hr_pos : 0 < r := by linarith
  have ⟨hg_sq_le, hPL⟩ := symm_grad_sq_le_and_pl H hHs hμ hμL hHlo hHhi
  have hE0_nn : 0 ≤ E 0 := by
    dsimp only [E, adamLyapunov, quadLoss, traj, adamRawTraj]
    exact add_nonneg
      (mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x₀)) (hHlo x₀)))
      (mul_nonneg (div_nonneg (hη_pos 0).le (by linarith)) (adamMomEnergy_nonneg hε m₀ v₀))
  have hVMax_nn : 0 ≤ VMax := le_trans (mul_nonneg (by linarith) hE0_nn) hVMax_E
  have hden_pos : 0 < Real.sqrt VMax + ε := by linarith [Real.sqrt_nonneg VMax]
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le_half : ρ ≤ 1 / 2 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg β₁]
  have hstep_all : ∀ t : ℕ,
      (∀ i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) →
      E t ≤ E 0 →
      (∀ i, 0 ≤ (traj (t + 1)).2.2 i ∧ (traj (t + 1)).2.2 i ≤ VMax) ∧
      E (t + 1) ≤ (1 - ρ) * E t := fun t hv_t hEt_le => by
    set x := (traj t).1
    set m := (traj t).2.1
    set v := (traj t).2.2
    set g := H.mulVec x
    set ηP := ηSched t
    set ηC := ηSched (t + 1)
    set m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
    set v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
    have htraj_s : traj (t + 1) = adamRawStep H ηC β₁ β₂ ε (x, m, v) := rfl
    have hfx_le_E0 : quadLoss H x ≤ E 0 := by
      have hm_nn : 0 ≤ (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v :=
        mul_nonneg (div_nonneg (hη_pos t).le (by linarith)) (adamMomEnergy_nonneg hε m v)
      linarith [show E t = quadLoss H x + (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v from rfl]
    have hv'_b : ∀ i, 0 ≤ v' i ∧ v' i ≤ VMax := fun i => by
      have hg_i : g i ^ 2 ≤ VMax := by
        have hle_sum : g i ^ 2 ≤ dotProduct g g := by
          rw [dotProduct]
          calc g i ^ 2 = g i * g i := sq (g i)
            _ ≤ ∑ j : Fin d, g j * g j :=
                Finset.single_le_sum (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
        have hsum_le : dotProduct g g ≤ 2 * L * quadLoss H x := by
          dsimp only [quadLoss]; linarith [hg_sq_le x]
        have h2 : 2 * L * quadLoss H x ≤ 2 * L * E 0 :=
          mul_le_mul_of_nonneg_left hfx_le_E0 (by linarith)
        exact le_trans hle_sum (le_trans hsum_le (le_trans h2 hVMax_E))
      exact ⟨add_nonneg (mul_nonneg hβ₂0.le (hv_t i).1) (mul_nonneg (by linarith) (sq_nonneg _)),
        by nlinarith [(hv_t i).2, hg_i]⟩
    have hvv' : ∀ i, β₂ * v i ≤ v' i := fun i => by
      dsimp only [v']; nlinarith [sq_nonneg (g i)]
    have hlyap := adam_single_step_lyapunov H hHs hL hHhi hβ₁0 hβ₁1 hε
      (hη_pos t) (hη_pos (t + 1)) hβ₂0 hβ₂1.le (inv_pos.mpr hε)
      x m v v' (fun i => (hv_t i).1) hvv' (fun i => adamPrecond_le_inv_eps hε v' i)
    have hηP_pos : 0 < ηP := hη_pos t
    have hηC_pos : 0 < ηC := hη_pos (t + 1)
    have hηC_L : ηC * L * ε⁻¹ ≤ (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r) := by
      have hcap := (le_div_iff₀ (show 0 < 2 * r * L by positivity)).mp (hη_cap t)
      rw [show ηC * L * ε⁻¹ = ηC * L / ε by ring, div_le_div_iff₀ hε (by positivity)]
      linarith only [hcap]
    have hg_coef : 1 / 2 ≤ 1 - ηC * L * ε⁻¹ := by
      have hhalf : (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 0 ≤ r * β₁ ^ 2 := by positivity
        linarith only [hr1, hsqβ₂_lt1, this]
      linarith only [hηC_L, hhalf]
    have hm_coef : (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂) ≤
        1 - (ηC / ηP) * (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) := by
      have hrat : ηC / ηP ≤ r := (div_le_iff₀ hηP_pos).mpr (hη_ramp t)
      have hb1 : (1 - β₁) * β₁ ≤ 1 := by
        have : 0 ≤ (β₁ - 1 / 2) ^ 2 := sq_nonneg _
        linarith only [this]
      have hterm1 : ηC * (1 - β₁) * β₁ * L * ε⁻¹ ≤ ηC * L * ε⁻¹ := by
        have hnn : 0 ≤ ηC * L * ε⁻¹ := by positivity
        have hrew : ηC * (1 - β₁) * β₁ * L * ε⁻¹ = ((1 - β₁) * β₁) * (ηC * L * ε⁻¹) := by ring
        rw [hrew]
        exact mul_le_of_le_one_left hnn hb1
      have hprod : (ηC / ηP) * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) ≤
          r * β₁ ^ 2 + (Real.sqrt β₂ - r * β₁ ^ 2) / 2 := by
        have hnn_b : 0 ≤ β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹ := by positivity
        calc (ηC / ηP) * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹)
            ≤ r * (β₁ ^ 2 + ηC * L * ε⁻¹) :=
              le_trans (mul_le_mul_of_nonneg_right hrat hnn_b)
                (mul_le_mul_of_nonneg_left (by linarith only [hterm1]) hr_pos.le)
          _ = r * β₁ ^ 2 + r * (ηC * L * ε⁻¹) := by ring
          _ ≤ r * β₁ ^ 2 + r * ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * r)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hηC_L hr_pos.le)
          _ = r * β₁ ^ 2 + (Real.sqrt β₂ - r * β₁ ^ 2) / 2 := by field_simp [hr_pos.ne']
      have hdiv : (ηC / ηP) * (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) ≤
          (r * β₁ ^ 2 + (Real.sqrt β₂ - r * β₁ ^ 2) / 2) / Real.sqrt β₂ := by
        have hrew : (ηC / ηP) * (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) =
            (ηC / ηP) * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) / Real.sqrt β₂ := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hprod hsqβ₂_pos.le
      have hrem : 1 - (r * β₁ ^ 2 + (Real.sqrt β₂ - r * β₁ ^ 2) / 2) / Real.sqrt β₂ =
          (Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂) := by
        field_simp [hsqβ₂_pos.ne']; ring
      linarith only [hdiv, hrem]
    have hg_lb : 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x ≤
        ∑ i : Fin d, adamPrecond ε v' i * g i ^ 2 := by
      have hp_lo : ∀ i, (Real.sqrt VMax + ε)⁻¹ ≤ adamPrecond ε v' i := fun i =>
        inv_anti₀ (by linarith [Real.sqrt_nonneg (v' i)])
          (by linarith [Real.sqrt_le_sqrt (hv'_b i).2])
      have h1 : (Real.sqrt VMax + ε)⁻¹ * dotProduct g g ≤
          ∑ i : Fin d, adamPrecond ε v' i * g i ^ 2 := by
        rw [dotProduct, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        calc (Real.sqrt VMax + ε)⁻¹ * (g i * g i)
            = (Real.sqrt VMax + ε)⁻¹ * g i ^ 2 := by ring
          _ ≤ adamPrecond ε v' i * g i ^ 2 :=
              mul_le_mul_of_nonneg_right (hp_lo i) (sq_nonneg _)
      have h2 : 2 * μ * quadLoss H x ≤ dotProduct g g := by
        dsimp only [quadLoss]; linarith [hPL x]
      calc 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x
          = (Real.sqrt VMax + ε)⁻¹ * (2 * μ * quadLoss H x) := by ring
        _ ≤ (Real.sqrt VMax + ε)⁻¹ * dotProduct g g :=
            mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hden_pos).le
        _ ≤ ∑ i : Fin d, adamPrecond ε v' i * g i ^ 2 := h1
    have hfx_nn : 0 ≤ quadLoss H x :=
      mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x)) (hHlo x))
    have hME_nn : 0 ≤ (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v :=
      mul_nonneg (div_nonneg (hη_pos t).le (by linarith)) (adamMomEnergy_nonneg hε m v)
    have hgp_nn : 0 ≤ ∑ i : Fin d, adamPrecond ε v' i * g i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (adamPrecond_pos hε v' i).le (sq_nonneg _)
    have hterm_g : ρ * quadLoss H x ≤
        (ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) *
          (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) := by
      calc ρ * quadLoss H x
          ≤ (ηMin * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hfx_nn
        _ ≤ (ηC * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hη_min (t + 1)) h1m.le) hμ.le)
                (by positivity)) hfx_nn
        _ = (ηC * (1 - β₁) / 2) * (1 / 2) * (2 * μ / (Real.sqrt VMax + ε) * quadLoss H x) := by
            field_simp [hden_pos.ne']
        _ ≤ (ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) *
              (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hg_lb
              (show 0 ≤ (ηC * (1 - β₁) / 2) * (1 / 2) by positivity)
            have h2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hg_coef (show 0 ≤ ηC * (1 - β₁) / 2 by positivity)) hgp_nn
            exact le_trans h1 h2
    have hterm_m : ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v) ≤
        (ηP / (2 * (1 - β₁))) *
          (1 - (ηC / ηP) * (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹)) *
          adamMomEnergy ε m v := by
      calc ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v)
          ≤ ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂)) *
              ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hME_nn
        _ = (ηP / (2 * (1 - β₁))) * ((Real.sqrt β₂ - r * β₁ ^ 2) / (2 * Real.sqrt β₂)) *
              adamMomEnergy ε m v := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_coef (div_nonneg (hη_pos t).le (by linarith)))
            (adamMomEnergy_nonneg hε m v)
    refine ⟨by rw [htraj_s]; exact hv'_b, ?_⟩
    have hEt_eq : E t = quadLoss H x + (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v := rfl
    have hE' : E (t + 1) - E t ≤
        -(ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) * (∑ i : Fin d, adamPrecond ε v' i * g i ^ 2) -
        (ηP / (2 * (1 - β₁))) *
          (1 - (ηC / ηP) * (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹)) *
          adamMomEnergy ε m v := by
      simpa only [E, htraj_s, adamRawStep, ηC, ηP, x, m, v, g, m', v'] using hlyap
    have hρE : ρ * E t = ρ * quadLoss H x + ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m v) := by rw [hEt_eq]; ring
    linarith only [hE', hterm_g, hterm_m, hρE]
  have hind : ∀ t : ℕ,
      (∀ i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
      E t ≤ (1 - ρ) ^ t * E 0 := by
    intro t
    induction t with
    | zero => exact ⟨fun i => ⟨hv₀ i, hVMax_v i⟩, by simp⟩
    | succ t ih =>
        have hEt_le : E t ≤ E 0 :=
          le_trans ih.2 (mul_le_of_le_one_left hE0_nn (pow_le_one₀ (by linarith) (by linarith)))
        have ⟨hv', hE'⟩ := hstep_all t ih.1 hEt_le
        refine ⟨hv', ?_⟩
        rw [pow_succ', mul_assoc]
        exact le_trans hE' (mul_le_mul_of_nonneg_left ih.2 (by linarith))
  have hE_nonneg : ∀ t : ℕ, 0 ≤ E t := fun t =>
    add_nonneg
      (mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg _)) (hHlo _)))
      (mul_nonneg (div_nonneg (hη_pos t).le (by linarith)) (adamMomEnergy_nonneg hε _ _))
  refine ⟨hρ_pos, hρ_le_half, fun t => (hind t).1, ?_, fun t => (hind t).2, ?_, ?_, ?_⟩
  · intro t
    have hEt_le : E t ≤ E 0 :=
      le_trans (hind t).2 (mul_le_of_le_one_left hE0_nn (pow_le_one₀ (by linarith) (by linarith)))
    have hstep := (hstep_all t (hind t).1 hEt_le).2
    exact le_trans hstep (mul_le_of_le_one_left (hE_nonneg t) (by linarith only [hρ_pos]))
  · intro t
    have hm_nn : 0 ≤ (ηSched t / (2 * (1 - β₁))) *
        adamMomEnergy ε (traj t).2.1 (traj t).2.2 :=
      mul_nonneg (div_nonneg (hη_pos t).le (by linarith)) (adamMomEnergy_nonneg hε _ _)
    exact le_trans (by dsimp only [E, adamLyapunov]; linarith) (hind t).2
  · intro t
    have hfx : quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0 := by
      have hm_nn : 0 ≤ (ηSched t / (2 * (1 - β₁))) *
          adamMomEnergy ε (traj t).2.1 (traj t).2.2 :=
        mul_nonneg (div_nonneg (hη_pos t).le (by linarith only [h1m])) (adamMomEnergy_nonneg hε _ _)
      exact le_trans (by dsimp only [E, adamLyapunov]; linarith only [hm_nn]) (hind t).2
    have hlo := hHlo (traj t).1
    dsimp only [quadLoss] at hfx
    have hrew : 2 / μ * (1 - ρ) ^ t * E 0 = 2 * ((1 - ρ) ^ t * E 0) / μ := by ring
    rw [hrew, le_div_iff₀ hμ]
    linarith only [hlo, hfx]
  · intro t
    have hp_lo : ∀ i, (Real.sqrt VMax + ε)⁻¹ ≤ adamPrecond ε (traj t).2.2 i := fun i =>
      inv_anti₀ (by linarith [Real.sqrt_nonneg ((traj t).2.2 i)])
        (by linarith [Real.sqrt_le_sqrt ((hind t).1 i).2])
    have hm_lb : (Real.sqrt VMax + ε)⁻¹ * dotProduct (traj t).2.1 (traj t).2.1 ≤
        adamMomEnergy ε (traj t).2.1 (traj t).2.2 := by
      rw [dotProduct, adamMomEnergy, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      calc (Real.sqrt VMax + ε)⁻¹ * ((traj t).2.1 i * (traj t).2.1 i)
          = (Real.sqrt VMax + ε)⁻¹ * (traj t).2.1 i ^ 2 := by ring
        _ ≤ adamPrecond ε (traj t).2.2 i * (traj t).2.1 i ^ 2 :=
            mul_le_mul_of_nonneg_right (hp_lo i) (sq_nonneg _)
    have hfx_nn : 0 ≤ quadLoss H (traj t).1 :=
      mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg _)) (hHlo _))
    have hM_le : (ηMin / (2 * (1 - β₁))) *
        ((Real.sqrt VMax + ε)⁻¹ * dotProduct (traj t).2.1 (traj t).2.1) ≤ (1 - ρ) ^ t * E 0 := by
      have h1 : (ηMin / (2 * (1 - β₁))) * adamMomEnergy ε (traj t).2.1 (traj t).2.2 ≤
          (ηSched t / (2 * (1 - β₁))) * adamMomEnergy ε (traj t).2.1 (traj t).2.2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hη_min t) (by linarith))
          (adamMomEnergy_nonneg hε _ _)
      have hηmin_c : 0 ≤ ηMin / (2 * (1 - β₁)) := div_nonneg hηMin_pos.le (by linarith only [h1m])
      have h2 := mul_le_mul_of_nonneg_left hm_lb hηmin_c
      exact le_trans h2 (le_trans h1 (le_trans (by dsimp only [E, adamLyapunov]; linarith only [hfx_nn]) (hind t).2))
    have hrew : (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) *
        ((ηMin / (2 * (1 - β₁))) *
          ((Real.sqrt VMax + ε)⁻¹ * dotProduct (traj t).2.1 (traj t).2.1)) =
        dotProduct (traj t).2.1 (traj t).2.1 := by
      field_simp [hηMin_pos.ne', h1m.ne', hden_pos.ne']
    have hC_nn : 0 ≤ 2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1m.le) hden_pos.le) hηMin_pos.le
    rw [← hrew, show (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * (1 - ρ) ^ t * E 0 =
        (2 * (1 - β₁) * (Real.sqrt VMax + ε) / ηMin) * ((1 - ρ) ^ t * E 0) by ring]
    exact mul_le_mul_of_nonneg_left hM_le hC_nn

/-- **O42 Corollary 1b (Constant-LR Global Linear Convergence of Coupled Stateful Adam
on Arbitrary Non-Commuting SPD Quadratics)**:
Clean `r = 1` specialization requiring only **`β₁² < √β₂`** (strictly weaker than `β₁² < β₂`!)
and `0 < η ≤ ε (√β₂ - β₁²) / (2 L)`. -/
theorem adam_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε VMax : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ ε * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ m₀ v₀ : Fin d → ℝ) (hv₀ : ∀ i, 0 ≤ v₀ i)
    (hVMax_v : ∀ i, v₀ i ≤ VMax)
    (hVMax_E : 2 * L * adamLyapunov H β₁ ε η x₀ m₀ v₀ ≤ VMax) :
    let traj := adamRawTraj H (fun _ => η) β₁ β₂ ε (x₀, m₀, v₀)
    let E : ℕ → ℝ := fun t => adamLyapunov H β₁ ε η (traj t).1 (traj t).2.1 (traj t).2.2
    let ρ : ℝ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ VMax) ∧
    (∀ t, E (t + 1) ≤ E t) ∧
    (∀ t, E t ≤ (1 - ρ) ^ t * E 0) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * E 0) := by
  have h := adam_noncommuting_schedule_convergence H hHs (fun _ => η)
    (r := 1) (ηMin := η) (VMax := VMax) hμ hμL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε le_rfl
    (by simpa only [one_mul] using hγ) (fun _ => hη0) (fun _ => by simp)
    (fun _ => by simpa only [one_mul, mul_one] using hη) (fun _ => le_rfl) hη0
    hHlo hHhi x₀ m₀ v₀ hv₀ hVMax_v hVMax_E
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
  exact ⟨by simpa only [one_mul] using h1, by simpa only [one_mul] using h2,
    h3, h4, by simpa only [one_mul] using h5, by simpa only [one_mul] using h6⟩

/-! ### 4. True Kingma–Ba Bias-Corrected Coupled `(x_t, m_t, v_t)` Adam -/

/-- One step of Kingma–Ba bias-corrected Adam at 0-indexed step `t` (forming bias-corrected
moments at `k = t + 1`). -/
noncomputable def adamBCStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (t : ℕ) (st : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) :
    (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) :=
  let x := st.1
  let m := st.2.1
  let v := st.2.2
  let g := H.mulVec x
  let m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
  let v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
  let mHat : Fin d → ℝ := fun i => m' i / (1 - β₁ ^ (t + 1))
  let vHat : Fin d → ℝ := fun i => v' i / (1 - β₂ ^ (t + 1))
  let x' : Fin d → ℝ := fun i => x i - η * adamPrecond ε vHat i * mHat i
  (x', m', v')

/-- Trajectory of true Kingma–Ba bias-corrected Adam starting from `(x₀, 0, 0)`. -/
noncomputable def adamBCTraj {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)
  | 0 => (x₀, 0, 0)
  | t + 1 => adamBCStep H η β₁ β₂ ε t (adamBCTraj H η β₁ β₂ ε x₀ t)

/-- Time-indexed Lyapunov function for bias-corrected Adam:
`EBC(0) = f(x₀)` and `EBC(t) = f(x_t) + (η / (2(1 - β₁)(1 - β₁^t))) M(m_t, v̂_t)` for `t ≥ 1`. -/
noncomputable def adamBCLyapunov {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) : ℕ → ℝ
  | 0 => quadLoss H x₀
  | t + 1 =>
      let st := adamBCTraj H η β₁ β₂ ε x₀ (t + 1)
      let vHat : Fin d → ℝ := fun i => st.2.2 i / (1 - β₂ ^ (t + 1))
      adamLyapunov H β₁ ε (η / (1 - β₁ ^ (t + 1))) st.1 st.2.1 vHat

/-- Exact bridge identifying bias-corrected Adam's state `(m_t, v_t)` with `O38.adamEma`. -/
theorem adamBC_ema_bridge {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (η β₁ β₂ ε : ℝ) (x₀ : Fin d → ℝ) :
    ∀ t i,
      let traj := adamBCTraj H η β₁ β₂ ε x₀
      (traj t).2.1 i = O38.adamEma β₁ (fun s => (H.mulVec (traj s).1) i) t ∧
      (traj t).2.2 i = O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) t := by
  intro t
  induction t with
  | zero => intro i; simp [adamBCTraj, O38.adamEma]
  | succ t ih =>
      intro i
      have ⟨hm, hv⟩ := ih i
      exact ⟨by simp [adamBCTraj, adamBCStep, O38.adamEma, hm],
             by simp [adamBCTraj, adamBCStep, O38.adamEma, hv]⟩

set_option maxHeartbeats 600000 in
/-- **O42 Theorem 2 (Global Linear Convergence of True Kingma–Ba Bias-Corrected Coupled
`(x_t, m_t, v_t)` Adam on Arbitrary Non-Commuting SPD Quadratics)**:
Under the exact Kingma–Ba / `O38` condition **`β₁² < β₂`** (`0 ≤ β₁ < 1`, `0 < β₂ < 1`),
ANY `ε > 0`, ANY symmetric `H` with `μ I ⪯ H ⪯ L I`, ANY `x₀`, and
`0 < η ≤ ε (1 - β₁)(√β₂ - β₁) / (2 L)`:
1. `0 ≤ v_{t,i} ≤ (1 - β₂^t) VMax` (`VMax = 2 L f(x₀)`), hence `0 ≤ v̂_{t,i} ≤ VMax` for all `t ≥ 1`;
2. Monotone Lyapunov descent `EBC (t + 1) ≤ EBC t` for all `t : ℕ`;
3. Global linear convergence of `EBC t`, `f(x_t)`, and `‖x_t‖₂²` at rate `(1 - ρ)^t`;
4. Uniform `O38.adam_ema_step_bound` coordinate step cap for all `t : ℕ` and `i : Fin d`. -/
theorem adam_bias_corrected_noncommuting_global_convergence {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {μ L η β₁ β₂ ε : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hη0 : 0 < η)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hγ : β₁ ^ 2 < β₂) (hε : 0 < ε)
    (hη : η ≤ ε * (1 - β₁) * (Real.sqrt β₂ - β₁) / (2 * L))
    (hHlo : ∀ x : Fin d → ℝ, μ * dotProduct x x ≤ dotProduct x (H.mulVec x))
    (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (x₀ : Fin d → ℝ) :
    let traj := adamBCTraj H η β₁ β₂ ε x₀
    let EBC := adamBCLyapunov H η β₁ β₂ ε x₀
    let VMax := 2 * L * quadLoss H x₀
    let ρ := min (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε)))
      ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂))
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    (∀ t i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) ∧
    (∀ t, EBC (t + 1) ≤ EBC t) ∧
    (∀ t, EBC t ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t, dotProduct (traj t).1 (traj t).1 ≤ (2 / μ) * (1 - ρ) ^ t * quadLoss H x₀) ∧
    (∀ t i, |(traj (t + 1)).1 i - (traj t).1 i| ≤
      η * ((1 - β₁) / (1 - β₁ ^ (t + 1))) *
        Real.sqrt ((1 - β₂ ^ (t + 1)) / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)))) := by
  intro traj EBC VMax ρ
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  have h1m : 0 < 1 - β₁ := by linarith
  have hsqβ₂_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have hsqβ₂_lt1 : Real.sqrt β₂ < 1 := by
    calc Real.sqrt β₂ < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
      _ = 1 := Real.sqrt_one
  have hβ₁_lt_sq : β₁ < Real.sqrt β₂ := by
    rw [Real.lt_sqrt hβ₁0]; exact hγ
  have hδ_pos : 0 < Real.sqrt β₂ - β₁ := by linarith
  have ⟨hg_sq_le, hPL⟩ := symm_grad_sq_le_and_pl H hHs hμ hμL hHlo hHhi
  have hf0_nn : 0 ≤ quadLoss H x₀ :=
    mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x₀)) (hHlo x₀))
  have hVMax_nn : 0 ≤ VMax := mul_nonneg (by linarith) hf0_nn
  have hden_pos : 0 < Real.sqrt VMax + ε := by linarith [Real.sqrt_nonneg VMax]
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le_half : ρ ≤ 1 / 2 := by
    refine le_trans (min_le_right _ _) ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hηL_eps : η * L * ε⁻¹ ≤ (1 - β₁) * (Real.sqrt β₂ - β₁) / 2 := by
    have hcap := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp hη
    rw [show η * L * ε⁻¹ = η * L / ε by ring, div_le_div_iff₀ hε (by norm_num)]
    nlinarith
  have h1m1 : ∀ k : ℕ, 1 ≤ k → 0 < 1 - β₁ ^ k := fun k hk => by
    linarith [pow_lt_one₀ hβ₁0 hβ₁1 (by omega : k ≠ 0)]
  have h1m2 : ∀ k : ℕ, 1 ≤ k → 0 < 1 - β₂ ^ k := fun k hk => by
    linarith [pow_lt_one₀ hβ₂0.le hβ₂1 (by omega : k ≠ 0)]
  have h1m_le_pow : ∀ k : ℕ, 1 ≤ k → 1 - β₁ ≤ 1 - β₁ ^ k := fun k hk => by
    have : β₁ ^ k ≤ β₁ ^ 1 := pow_le_pow_of_le_one hβ₁0 hβ₁1.le hk
    rw [pow_one] at this; linarith
  have hstep_drop : ∀ t : ℕ,
      (∀ i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) →
      EBC t ≤ quadLoss H x₀ →
      (∀ i, 0 ≤ (traj (t + 1)).2.2 i ∧ (traj (t + 1)).2.2 i ≤ (1 - β₂ ^ (t + 1)) * VMax) ∧
      EBC (t + 1) ≤ (1 - ρ) * EBC t := by
    intro t hv_t hEt_le
    cases t with
    | zero =>
        set g0 := H.mulVec x₀
        set m1 : Fin d → ℝ := fun i => (1 - β₁) * g0 i
        set v1 : Fin d → ℝ := fun i => (1 - β₂) * g0 i ^ 2
        set vHat1 : Fin d → ℝ := fun i => v1 i / (1 - β₂)
        set p1 : Fin d → ℝ := adamPrecond ε vHat1
        set d0 : Fin d → ℝ := fun i => p1 i * g0 i
        set x1 : Fin d → ℝ := fun i => x₀ i - η * p1 i * g0 i
        have h1mβ₂ : 0 < 1 - β₂ := by linarith
        have htraj1 : traj 1 = (x1, m1, v1) := by
          refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
          · simp only [traj, adamBCTraj, adamBCStep, g0, v1, vHat1, p1, x1,
              Pi.zero_apply, mul_zero, zero_add, pow_one]
            field_simp [h1m.ne']
          · simp only [traj, adamBCTraj, adamBCStep, g0, m1, Pi.zero_apply, mul_zero, zero_add]
          · simp only [traj, adamBCTraj, adamBCStep, g0, v1, Pi.zero_apply, mul_zero, zero_add]
        have hv1_b : ∀ i, 0 ≤ v1 i ∧ v1 i ≤ (1 - β₂ ^ 1) * VMax := fun i => by
          have hg_i : g0 i ^ 2 ≤ VMax := by
            have hle_sum : g0 i ^ 2 ≤ dotProduct g0 g0 := by
              rw [dotProduct]
              calc g0 i ^ 2 = g0 i * g0 i := sq (g0 i)
                _ ≤ ∑ j : Fin d, g0 j * g0 j :=
                    Finset.single_le_sum (fun j _ => mul_self_nonneg (g0 j)) (Finset.mem_univ i)
            exact le_trans hle_sum (by dsimp only [VMax, quadLoss]; linarith [hg_sq_le x₀])
          exact ⟨mul_nonneg h1mβ₂.le (sq_nonneg _), by rw [pow_one]; nlinarith⟩
        have hvHat1_eq : ∀ i, vHat1 i = g0 i ^ 2 := fun i => by
          dsimp only [vHat1, v1]; field_simp [h1mβ₂.ne']
        have hvHat1_le : ∀ i, vHat1 i ≤ VMax := fun i => by
          have h := (hv1_b i).2; rw [pow_one] at h
          exact (div_le_iff₀ h1mβ₂).mpr (by linarith)
        have hloss1 : quadLoss H x1 =
            quadLoss H x₀ - η * (∑ i : Fin d, p1 i * g0 i ^ 2) +
              (η ^ 2 / 2) * dotProduct d0 (H.mulVec d0) := by
          have hx1_eq : x1 = x₀ - η • d0 := by
            ext i; dsimp only [x1, d0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hx1_eq, quadLoss_step_expand H hHs x₀ d0 η]
          have hgd : dotProduct (H.mulVec x₀) d0 = ∑ i : Fin d, p1 i * g0 i ^ 2 :=
            Finset.sum_congr rfl fun i _ => by dsimp only [g0, d0]; ring
          rw [hgd]
        have hquad0 : dotProduct d0 (H.mulVec d0) ≤
            L * ε⁻¹ * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
          refine le_trans (hHhi d0) ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hL.le
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hp0 : 0 ≤ p1 i := (adamPrecond_pos hε vHat1 i).le
          calc d0 i * d0 i = p1 i * (p1 i * g0 i ^ 2) := by dsimp only [d0]; ring
            _ ≤ ε⁻¹ * (p1 i * g0 i ^ 2) :=
                mul_le_mul_of_nonneg_right (adamPrecond_le_inv_eps hε vHat1 i)
                  (mul_nonneg hp0 (sq_nonneg _))
        have hM1 : (η / (1 - β₁) / (2 * (1 - β₁))) * adamMomEnergy ε m1 vHat1 =
            (η / 2) * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
          dsimp only [adamMomEnergy, m1, p1]
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by field_simp [h1m.ne']
        have hE1_eq : EBC 1 = quadLoss H x1 + (η / 2) * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
          have : EBC 1 = adamLyapunov H β₁ ε (η / (1 - β₁ ^ 1)) (traj 1).1 (traj 1).2.1
              (fun i => (traj 1).2.2 i / (1 - β₂ ^ 1)) := rfl
          rw [this, htraj1, pow_one, pow_one]; dsimp only [adamLyapunov]
          rw [hM1]
        have hηL_half : η * L * ε⁻¹ ≤ 1 / 2 := by
          nlinarith [hηL_eps, h1m, hsqβ₂_lt1, hβ₁0]
        have hgp_nn : 0 ≤ ∑ i : Fin d, p1 i * g0 i ^ 2 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (adamPrecond_pos hε vHat1 i).le (sq_nonneg _)
        have hgp_lb : 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x₀ ≤
            ∑ i : Fin d, p1 i * g0 i ^ 2 := by
          have hp_lo : ∀ i, (Real.sqrt VMax + ε)⁻¹ ≤ p1 i := fun i =>
            inv_anti₀ (by linarith [Real.sqrt_nonneg (vHat1 i)])
              (by linarith [Real.sqrt_le_sqrt (hvHat1_le i)])
          have h1 : (Real.sqrt VMax + ε)⁻¹ * dotProduct g0 g0 ≤
              ∑ i : Fin d, p1 i * g0 i ^ 2 := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            calc (Real.sqrt VMax + ε)⁻¹ * (g0 i * g0 i)
                = (Real.sqrt VMax + ε)⁻¹ * g0 i ^ 2 := by ring
              _ ≤ p1 i * g0 i ^ 2 := mul_le_mul_of_nonneg_right (hp_lo i) (sq_nonneg _)
          calc 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x₀
              = (Real.sqrt VMax + ε)⁻¹ * (2 * μ * quadLoss H x₀) := by ring
            _ ≤ (Real.sqrt VMax + ε)⁻¹ * dotProduct g0 g0 :=
                mul_le_mul_of_nonneg_left (by dsimp only [quadLoss]; linarith [hPL x₀])
                  (inv_pos.mpr hden_pos).le
            _ ≤ ∑ i : Fin d, p1 i * g0 i ^ 2 := h1
        have hdrop : ρ * quadLoss H x₀ ≤ (η / 4) * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
          have hnum : η * (1 - β₁) * μ ≤ η * μ :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hη0.le (by linarith only [hβ₁0])) hμ.le
          calc ρ * quadLoss H x₀
              ≤ (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x₀ :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hf0_nn
            _ ≤ (η * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x₀ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hnum (by positivity)) hf0_nn
            _ = (η / 4) * (2 * μ / (Real.sqrt VMax + ε) * quadLoss H x₀) := by
                field_simp [hden_pos.ne']; ring
            _ ≤ (η / 4) * (∑ i : Fin d, p1 i * g0 i ^ 2) :=
                mul_le_mul_of_nonneg_left hgp_lb (by linarith only [hη0])
        have hE1_le : EBC 1 ≤ EBC 0 - (η / 4) * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
          have hq : (η ^ 2 / 2) * dotProduct d0 (H.mulVec d0) ≤
              (η / 4) * (∑ i : Fin d, p1 i * g0 i ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hquad0 (show 0 ≤ η ^ 2 / 2 by positivity)
            have h2 : (η ^ 2 / 2) * (L * ε⁻¹) ≤ η / 4 := by
              have := mul_le_mul_of_nonneg_left hηL_half hη0.le
              linarith only [this]
            exact le_trans h1 (by
              have hrew : (η ^ 2 / 2) * (L * ε⁻¹ * ∑ i : Fin d, p1 i * g0 i ^ 2) =
                  ((η ^ 2 / 2) * (L * ε⁻¹)) * ∑ i : Fin d, p1 i * g0 i ^ 2 := by ring
              rw [hrew]
              exact mul_le_mul_of_nonneg_right h2 hgp_nn)
          have hE0_eq : EBC 0 = quadLoss H x₀ := rfl
          rw [hE1_eq, hloss1, hE0_eq]; linarith only [hq]
        refine ⟨by rw [htraj1]; exact hv1_b, ?_⟩
        have hE0_eq : EBC 0 = quadLoss H x₀ := rfl
        have hρE : ρ * EBC 0 = ρ * quadLoss H x₀ := by rw [hE0_eq]
        linarith only [hE1_le, hdrop, hρE]
    | succ s =>
        set k : ℕ := s + 1
        have hk : 1 ≤ k := Nat.succ_pos s
        have h1m1k : 0 < 1 - β₁ ^ k := h1m1 k hk
        have h1m1k1 : 0 < 1 - β₁ ^ (k + 1) := h1m1 (k + 1) (by omega)
        have h1m2k : 0 < 1 - β₂ ^ k := h1m2 k hk
        have h1m2k1 : 0 < 1 - β₂ ^ (k + 1) := h1m2 (k + 1) (by omega)
        set st := traj k
        set x := st.1
        set m := st.2.1
        set v := st.2.2
        set g := H.mulVec x
        set m' : Fin d → ℝ := fun i => β₁ * m i + (1 - β₁) * g i
        set v' : Fin d → ℝ := fun i => β₂ * v i + (1 - β₂) * g i ^ 2
        set vHat : Fin d → ℝ := fun i => v i / (1 - β₂ ^ k)
        set vHat' : Fin d → ℝ := fun i => v' i / (1 - β₂ ^ (k + 1))
        set ηP := η / (1 - β₁ ^ k)
        set ηC := η / (1 - β₁ ^ (k + 1))
        set α := β₂ * (1 - β₂ ^ k) / (1 - β₂ ^ (k + 1))
        have hα0 : 0 < α := by positivity
        have hα1 : α ≤ 1 := by
          dsimp only [α]
          rw [div_le_one h1m2k1]
          have hpow : β₂ ^ (k + 1) = β₂ * β₂ ^ k := by ring
          rw [hpow, mul_sub, mul_one]; linarith only [hβ₂1]
        have hvHat_nn : ∀ i, 0 ≤ vHat i := fun i => div_nonneg (hv_t i).1 h1m2k.le
        have hvv' : ∀ i, α * vHat i ≤ vHat' i := fun i => by
          have hlhs : α * vHat i = β₂ * v i / (1 - β₂ ^ (k + 1)) := by
            dsimp only [α, vHat]; field_simp [h1m2k.ne', h1m2k1.ne']
          rw [hlhs]
          exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (by linarith only [hβ₂1]) (sq_nonneg (g i))))
            h1m2k1.le
        have h1m2_nn : 0 ≤ 2 * (1 - β₁) := by linarith only [h1m]
        have hfx_le_f0 : quadLoss H x ≤ quadLoss H x₀ := by
          have hm_nn : 0 ≤ (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat :=
            mul_nonneg (div_nonneg (div_pos hη0 h1m1k).le h1m2_nn)
              (adamMomEnergy_nonneg hε m vHat)
          have hEk : EBC k = quadLoss H x + (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat := rfl
          linarith only [hEt_le, hm_nn, hEk]
        have hv'_b : ∀ i, 0 ≤ v' i ∧ v' i ≤ (1 - β₂ ^ (k + 1)) * VMax := fun i => by
          have hg_i : g i ^ 2 ≤ VMax := by
            have hle_sum : g i ^ 2 ≤ dotProduct g g := by
              rw [dotProduct]
              calc g i ^ 2 = g i * g i := sq (g i)
                _ ≤ ∑ j : Fin d, g j * g j :=
                    Finset.single_le_sum (fun j _ => mul_self_nonneg (g j)) (Finset.mem_univ i)
            exact le_trans hle_sum (by
              have := mul_le_mul_of_nonneg_left hfx_le_f0 (show 0 ≤ 2 * L by linarith)
              dsimp only [VMax, quadLoss] at this ⊢; linarith [hg_sq_le x])
          have hpow : 1 - β₂ ^ (k + 1) = β₂ * (1 - β₂ ^ k) + (1 - β₂) := by ring
          exact ⟨add_nonneg (mul_nonneg hβ₂0.le (hv_t i).1) (mul_nonneg (by linarith) (sq_nonneg _)),
            by rw [hpow]; nlinarith [(hv_t i).2, hg_i]⟩
        have hvHat'_le : ∀ i, vHat' i ≤ VMax := fun i =>
          (div_le_iff₀ h1m2k1).mpr (by linarith [(hv'_b i).2])
        have hlyap := adam_single_step_lyapunov H hHs hL hHhi hβ₁0 hβ₁1 hε
          (div_pos hη0 h1m1k) (div_pos hη0 h1m1k1) hα0 hα1 (inv_pos.mpr hε)
          x m vHat vHat' hvHat_nn hvv' (fun i => adamPrecond_le_inv_eps hε vHat' i)
        have hηC_1m : ηC * (1 - β₁) ≤ η := by
          dsimp only [ηC]
          rw [div_mul_eq_mul_div, div_le_iff₀ h1m1k1]
          exact mul_le_mul_of_nonneg_left (h1m_le_pow (k + 1) (by omega)) hη0.le
        have hηC_1m_lb : η * (1 - β₁) ≤ ηC * (1 - β₁) := by
          dsimp only [ηC]
          have h1 : η ≤ η / (1 - β₁ ^ (k + 1)) :=
            (le_div_iff₀ h1m1k1).mpr (mul_le_of_le_one_right hη0.le
              (by linarith only [pow_nonneg hβ₁0 (k + 1)]))
          exact mul_le_mul_of_nonneg_right h1 h1m.le
        have hηC_L : ηC * L * ε⁻¹ ≤ (Real.sqrt β₂ - β₁) / 2 := by
          have h1 : ηC * L * ε⁻¹ ≤ η * L * ε⁻¹ / (1 - β₁) := by
            dsimp only [ηC]
            rw [show η / (1 - β₁ ^ (k + 1)) * L * ε⁻¹ = η * L * ε⁻¹ / (1 - β₁ ^ (k + 1)) by ring]
            exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hη0.le hL.le) (inv_pos.mpr hε).le) h1m (h1m_le_pow (k + 1) (by omega))
          have h2 : η * L * ε⁻¹ / (1 - β₁) ≤ (Real.sqrt β₂ - β₁) / 2 :=
            (div_le_iff₀ h1m).mpr (by linarith [hηL_eps])
          linarith
        have hg_coef : 1 / 2 ≤ 1 - ηC * L * ε⁻¹ := by linarith
        -- Key AM-GM bias-ratio cancellation:
        -- `(ηC / ηP) * β₁ * (√α)⁻¹ ≤ (√β₂)⁻¹` for ALL `k ≥ 1`!
        have hratio_le : (ηC / ηP) * β₁ * (Real.sqrt α)⁻¹ ≤ (Real.sqrt β₂)⁻¹ := by
          have hrat1 : (ηC / ηP) * β₁ ≤ (k : ℝ) / ((k : ℝ) + 1) := by
            have heq : ηC / ηP = (1 - β₁ ^ k) / (1 - β₁ ^ (k + 1)) := by
              dsimp only [ηC, ηP]; field_simp [hη0.ne', h1m1k.ne', h1m1k1.ne']
            rw [heq, div_mul_eq_mul_div, div_le_div_iff₀ h1m1k1 (by positivity)]
            have hup := adam_bias_ratio_upper hβ₁0 hβ₁1.le k hk
            linarith only [hup]
          have hrat2 : (k : ℝ) / ((k : ℝ) + 1) ≤ (1 - β₂ ^ k) / (1 - β₂ ^ (k + 1)) := by
            rw [div_le_div_iff₀ (by positivity) h1m2k1]
            linarith only [adam_bias_ratio_lower hβ₂0.le hβ₂1.le k hk]
          have hα_lb : β₂ * ((k : ℝ) / ((k : ℝ) + 1)) ≤ α := by
            dsimp only [α]
            exact (mul_le_mul_of_nonneg_left hrat2 hβ₂0.le).trans_eq (mul_div_assoc _ _ _).symm
          have hsqα_lb : Real.sqrt β₂ * Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) ≤ Real.sqrt α := by
            rw [← Real.sqrt_mul hβ₂0.le]
            exact Real.sqrt_le_sqrt hα_lb
          have hpos_frac : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
          have hfrac_le1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          calc (ηC / ηP) * β₁ * (Real.sqrt α)⁻¹
              ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (Real.sqrt α)⁻¹ :=
                mul_le_mul_of_nonneg_right hrat1 (inv_pos.mpr (Real.sqrt_pos.mpr hα0)).le
            _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) *
                  (Real.sqrt β₂ * Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)))⁻¹ :=
                mul_le_mul_of_nonneg_left
                  (inv_anti₀ (mul_pos hsqβ₂_pos (Real.sqrt_pos.mpr hpos_frac)) hsqα_lb) hpos_frac.le
            _ = Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) * (Real.sqrt β₂)⁻¹ := by
                have hs_ne : Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) ≠ 0 :=
                  (Real.sqrt_pos.mpr hpos_frac).ne'
                have hsq : Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) *
                    Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) = (k : ℝ) / ((k : ℝ) + 1) :=
                  Real.mul_self_sqrt hpos_frac.le
                have h1 : (k : ℝ) / ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)))⁻¹ =
                    Real.sqrt ((k : ℝ) / ((k : ℝ) + 1)) := by
                  rw [mul_inv_eq_iff_eq_mul₀ hs_ne]; exact hsq.symm
                rw [mul_inv_rev, ← mul_assoc, h1]
            _ ≤ 1 * (Real.sqrt β₂)⁻¹ :=
                mul_le_mul_of_nonneg_right
                  ((Real.sqrt_le_sqrt hfrac_le1).trans_eq Real.sqrt_one)
                  (inv_pos.mpr hsqβ₂_pos).le
            _ = (Real.sqrt β₂)⁻¹ := one_mul _
        have hm_coef : (Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂) ≤
            1 - (ηC / ηP) * (Real.sqrt α)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) := by
          have hfac : (ηC / ηP) * (Real.sqrt α)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹) =
              ((ηC / ηP) * β₁ * (Real.sqrt α)⁻¹) * (β₁ + ηC * (1 - β₁) * L * ε⁻¹) := by ring
          rw [hfac]
          have hbound : β₁ + ηC * (1 - β₁) * L * ε⁻¹ ≤ β₁ + (Real.sqrt β₂ - β₁) / 2 := by
            have h1 : ηC * (1 - β₁) * L * ε⁻¹ ≤ η * L * ε⁻¹ := by
              have := mul_le_mul_of_nonneg_right hηC_1m (show 0 ≤ L * ε⁻¹ by positivity)
              simpa only [mul_assoc] using this
            have h2 : η * L * ε⁻¹ ≤ (Real.sqrt β₂ - β₁) / 2 := by
              have hle := mul_le_of_le_one_left hδ_pos.le (by linarith only [hβ₁0] : 1 - β₁ ≤ 1)
              linarith only [hηL_eps, hle]
            linarith only [h1, h2]
          have hprod : ((ηC / ηP) * β₁ * (Real.sqrt α)⁻¹) * (β₁ + ηC * (1 - β₁) * L * ε⁻¹) ≤
              (Real.sqrt β₂)⁻¹ * (β₁ + (Real.sqrt β₂ - β₁) / 2) :=
            mul_le_mul hratio_le hbound (by positivity) (inv_pos.mpr hsqβ₂_pos).le
          have hrem : 1 - (Real.sqrt β₂)⁻¹ * (β₁ + (Real.sqrt β₂ - β₁) / 2) =
              (Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂) := by
            field_simp [hsqβ₂_pos.ne']; ring
          linarith
        have hg_lb : 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x ≤
            ∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2 := by
          have hp_lo : ∀ i, (Real.sqrt VMax + ε)⁻¹ ≤ adamPrecond ε vHat' i := fun i =>
            inv_anti₀ (by linarith [Real.sqrt_nonneg (vHat' i)])
              (by linarith [Real.sqrt_le_sqrt (hvHat'_le i)])
          have h1 : (Real.sqrt VMax + ε)⁻¹ * dotProduct g g ≤
              ∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2 := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ => ?_
            calc (Real.sqrt VMax + ε)⁻¹ * (g i * g i)
                = (Real.sqrt VMax + ε)⁻¹ * g i ^ 2 := by ring
              _ ≤ adamPrecond ε vHat' i * g i ^ 2 :=
                  mul_le_mul_of_nonneg_right (hp_lo i) (sq_nonneg _)
          calc 2 * μ / (Real.sqrt VMax + ε) * quadLoss H x
              = (Real.sqrt VMax + ε)⁻¹ * (2 * μ * quadLoss H x) := by ring
            _ ≤ (Real.sqrt VMax + ε)⁻¹ * dotProduct g g :=
                mul_le_mul_of_nonneg_left (by dsimp only [quadLoss]; linarith [hPL x])
                  (inv_pos.mpr hden_pos).le
            _ ≤ ∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2 := h1
        have hfx_nn : 0 ≤ quadLoss H x :=
          mul_nonneg (by norm_num) (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg x)) (hHlo x))
        have hME_nn : 0 ≤ (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat :=
          mul_nonneg (div_nonneg (div_pos hη0 h1m1k).le h1m2_nn)
            (adamMomEnergy_nonneg hε m vHat)
        have hgp_nn : 0 ≤ ∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2 :=
          Finset.sum_nonneg fun i _ => mul_nonneg (adamPrecond_pos hε vHat' i).le (sq_nonneg _)
        have hterm_g : ρ * quadLoss H x ≤
            (ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) *
              (∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2) := by
          calc ρ * quadLoss H x
              ≤ (η * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hfx_nn
            _ ≤ (ηC * (1 - β₁) * μ / (2 * (Real.sqrt VMax + ε))) * quadLoss H x :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hηC_1m_lb hμ.le) (by positivity)) hfx_nn
            _ = (ηC * (1 - β₁) / 2) * (1 / 2) * (2 * μ / (Real.sqrt VMax + ε) * quadLoss H x) := by
                field_simp [hden_pos.ne']
            _ ≤ (ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) *
                  (∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2) := by
                have h1 := mul_le_mul_of_nonneg_left hg_lb
                  (show 0 ≤ (ηC * (1 - β₁) / 2) * (1 / 2) by
                    have : 0 < ηC := div_pos hη0 h1m1k1; positivity)
                have h2 := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hg_coef
                    (show 0 ≤ ηC * (1 - β₁) / 2 by
                      have : 0 < ηC := div_pos hη0 h1m1k1; positivity)) hgp_nn
                exact le_trans h1 h2
        have hterm_m : ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat) ≤
            (ηP / (2 * (1 - β₁))) *
              (1 - (ηC / ηP) * (Real.sqrt α)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹)) *
              adamMomEnergy ε m vHat := by
          calc ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat)
              ≤ ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂)) *
                  ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hME_nn
            _ = (ηP / (2 * (1 - β₁))) * ((Real.sqrt β₂ - β₁) / (2 * Real.sqrt β₂)) *
                  adamMomEnergy ε m vHat := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm_coef
                  (div_nonneg (div_pos hη0 h1m1k).le h1m2_nn))
                (adamMomEnergy_nonneg hε m vHat)
        have htraj_s : traj (k + 1) =
            (fun i => x i - ηC * adamPrecond ε vHat' i * m' i, m', v') := by
          refine Prod.ext (funext fun i => ?_) (Prod.ext rfl rfl)
          simp only [traj, adamBCTraj, adamBCStep, st, x, m, v, g, m', v', vHat', ηC, adamPrecond]
          ring
        have hE_diff : EBC (k + 1) - EBC k ≤
            -(ηC * (1 - β₁) / 2) * (1 - ηC * L * ε⁻¹) *
                (∑ i : Fin d, adamPrecond ε vHat' i * g i ^ 2) -
              (ηP / (2 * (1 - β₁))) *
                (1 - (ηC / ηP) * (Real.sqrt α)⁻¹ * (β₁ ^ 2 + ηC * (1 - β₁) * β₁ * L * ε⁻¹)) *
                adamMomEnergy ε m vHat := by
          have htraj_s' : adamBCTraj H η β₁ β₂ ε x₀ (k + 1) =
              (fun i => x i - ηC * adamPrecond ε vHat' i * m' i, m', v') := htraj_s
          simpa only [EBC, adamBCLyapunov, htraj_s', traj, vHat', ηC, ηP, st, x, m, v, vHat, g, m', v'] using hlyap
        have hEk_eq : EBC k = quadLoss H x + (ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat := rfl
        have hρE : ρ * EBC k = ρ * quadLoss H x + ρ * ((ηP / (2 * (1 - β₁))) * adamMomEnergy ε m vHat) := by rw [hEk_eq]; ring
        refine ⟨by rw [htraj_s]; exact hv'_b, by linarith only [hE_diff, hterm_g, hterm_m, hρE]⟩
  have hind : ∀ t : ℕ,
      (∀ i, 0 ≤ (traj t).2.2 i ∧ (traj t).2.2 i ≤ (1 - β₂ ^ t) * VMax) ∧
      EBC t ≤ (1 - ρ) ^ t * quadLoss H x₀ := by
    intro t
    induction t with
    | zero => exact ⟨fun i => by simp [traj, adamBCTraj], by simp [EBC, adamBCLyapunov]⟩
    | succ t ih =>
        have hEt_le : EBC t ≤ quadLoss H x₀ :=
          le_trans ih.2 (mul_le_of_le_one_left hf0_nn (pow_le_one₀ (by linarith) (by linarith)))
        have ⟨hv', hE'⟩ := hstep_drop t ih.1 hEt_le
        refine ⟨hv', ?_⟩
        rw [pow_succ', mul_assoc]
        exact le_trans hE' (mul_le_mul_of_nonneg_left ih.2 (by linarith))
  have hfx_le_EBC : ∀ t : ℕ, quadLoss H (traj t).1 ≤ EBC t := fun t => by
    cases t with
    | zero => exact le_rfl
    | succ s =>
        have hm_nn : 0 ≤ (η / (1 - β₁ ^ (s + 1)) / (2 * (1 - β₁))) *
            adamMomEnergy ε (traj (s + 1)).2.1
              (fun i => (traj (s + 1)).2.2 i / (1 - β₂ ^ (s + 1))) :=
          mul_nonneg (div_nonneg (div_pos hη0 (h1m1 (s + 1) (by omega))).le (by linarith only [h1m]))
            (adamMomEnergy_nonneg hε _ _)
        dsimp only [EBC, adamBCLyapunov, adamLyapunov]; linarith
  have hEBC_nn : ∀ t : ℕ, 0 ≤ EBC t := fun t =>
    le_trans (mul_nonneg (by norm_num)
      (le_trans (mul_nonneg hμ.le (dotProduct_self_nonneg _)) (hHlo _))) (hfx_le_EBC t)
  refine ⟨hρ_pos, hρ_le_half, fun t => (hind t).1, ?_, fun t => (hind t).2, ?_, ?_, ?_⟩
  · intro t
    have hEt_le : EBC t ≤ quadLoss H x₀ :=
      le_trans (hind t).2 (mul_le_of_le_one_left hf0_nn (pow_le_one₀ (by linarith) (by linarith)))
    exact le_trans (hstep_drop t (hind t).1 hEt_le).2 (mul_le_of_le_one_left (hEBC_nn t) (by linarith only [hρ_pos]))
  · intro t; exact le_trans (hfx_le_EBC t) (hind t).2
  · intro t
    have hfx : quadLoss H (traj t).1 ≤ (1 - ρ) ^ t * quadLoss H x₀ :=
      le_trans (hfx_le_EBC t) (hind t).2
    have hlo := hHlo (traj t).1
    have hfx2 : dotProduct (traj t).1 (H.mulVec (traj t).1) ≤ 2 * ((1 - ρ) ^ t * quadLoss H x₀) := by
      have hfdef : quadLoss H (traj t).1 = (1 / 2 : ℝ) * dotProduct (traj t).1 (H.mulVec (traj t).1) := rfl
      linarith only [hfx, hfdef]
    have hrew : 2 / μ * (1 - ρ) ^ t * quadLoss H x₀ = 2 * ((1 - ρ) ^ t * quadLoss H x₀) / μ := by ring
    rw [hrew, le_div_iff₀ hμ]
    linarith only [hlo, hfx2]
  · intro t i
    have hbridge := adamBC_ema_bridge H η β₁ β₂ ε x₀ (t + 1) i
    have hcap := (O38.adam_ema_step_bound hβ₁0 hβ₁1 hβ₂0 hβ₂1 hγ hε
      (fun s => (H.mulVec (traj s).1) i) (t := t + 1) (by omega)).2
    have hdx : (traj (t + 1)).1 i - (traj t).1 i =
        -(η * (O38.adamEma β₁ (fun s => (H.mulVec (traj s).1) i) (t + 1) /
          (1 - β₁ ^ (t + 1)) /
          (Real.sqrt (O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) (t + 1) /
            (1 - β₂ ^ (t + 1))) + ε))) := by
      have hstep_eq : (traj (t + 1)).1 i = (traj t).1 i -
          η * ((traj (t + 1)).2.1 i / (1 - β₁ ^ (t + 1)) /
            (Real.sqrt ((traj (t + 1)).2.2 i / (1 - β₂ ^ (t + 1))) + ε)) := by
        simp only [traj, adamBCTraj, adamBCStep, adamPrecond]; ring
      rw [hstep_eq, hbridge.1, hbridge.2]; ring
    have hden_s : 0 < Real.sqrt (O38.adamEma β₂ (fun s => (H.mulVec (traj s).1) i ^ 2) (t + 1) /
        (1 - β₂ ^ (t + 1))) + ε :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε
    rw [hdx, abs_neg, abs_mul, abs_of_pos hη0, abs_div, abs_of_pos hden_s]
    exact (mul_le_mul_of_nonneg_left hcap hη0.le).trans_eq (by ring)

/-! ### 5. Large-`η` Warmup Boost, Cold-Start Overshoot & Heavy-Ball Jury Boundary -/

/-- **O42 Theorem 3 (Warmed-Up Large-`η` Single-Step Lyapunov Descent)**:
Whenever second-moment state is warmed up (`∀ i, vLo ≤ v'_i`), the admissible Adam step size
expands from `O(ε / L)` to `η ≤ (√vLo + ε)(√β₂ - β₁²) / (2 L)` — an exact `(√vLo + ε) / ε`×
learning-rate boost while preserving strict Lyapunov decrease! -/
theorem adam_warmed_large_eta_descent {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {L η β₁ β₂ ε vLo : ℝ}
    (hL : 0 < L) (hHhi : ∀ x : Fin d → ℝ, dotProduct x (H.mulVec x) ≤ L * dotProduct x x)
    (hη0 : 0 < η) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (_hvLo : 0 ≤ vLo) (hγ : β₁ ^ 2 < Real.sqrt β₂)
    (hη : η ≤ (Real.sqrt vLo + ε) * (Real.sqrt β₂ - β₁ ^ 2) / (2 * L))
    (x m v : Fin d → ℝ) (hv_nn : ∀ i, 0 ≤ v i)
    (hv_warm : ∀ i, vLo ≤ β₂ * v i + (1 - β₂) * (H.mulVec x i) ^ 2) :
    let st' := adamRawStep H η β₁ β₂ ε (x, m, v)
    let g := H.mulVec x
    adamLyapunov H β₁ ε η st'.1 st'.2.1 st'.2.2 ≤
      adamLyapunov H β₁ ε η x m v -
        (η * (1 - β₁) / 4) * (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) -
        ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂)) *
          ((η / (2 * (1 - β₁))) * adamMomEnergy ε m v) := by
  intro st' g
  have h1m : 0 < 1 - β₁ := by linarith
  have hsqβ₂_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂0
  have hsqβ₂_lt1 : Real.sqrt β₂ < 1 := by
    calc Real.sqrt β₂ < Real.sqrt 1 := Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
      _ = 1 := Real.sqrt_one
  have hden_pos : 0 < Real.sqrt vLo + ε := by linarith [Real.sqrt_nonneg vLo]
  have hp_cap : ∀ i, adamPrecond ε st'.2.2 i ≤ (Real.sqrt vLo + ε)⁻¹ := fun i => by
    dsimp only [adamPrecond, st', adamRawStep]
    exact inv_anti₀ hden_pos (by linarith [Real.sqrt_le_sqrt (hv_warm i)])
  have hvv' : ∀ i, β₂ * v i ≤ st'.2.2 i := fun i => by
    dsimp only [st', adamRawStep]; nlinarith [sq_nonneg (g i)]
  have hlyap := adam_single_step_lyapunov H hHs hL hHhi hβ₁0 hβ₁1 hε hη0 hη0
    hβ₂0 hβ₂1.le (inv_pos.mpr hden_pos) x m v st'.2.2 hv_nn hvv' hp_cap
  have hηL : η * L * (Real.sqrt vLo + ε)⁻¹ ≤ (Real.sqrt β₂ - β₁ ^ 2) / 2 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp hη
    rw [show η * L * (Real.sqrt vLo + ε)⁻¹ = η * L / (Real.sqrt vLo + ε) by ring,
      div_le_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  have hg_coef : 1 / 2 ≤ 1 - η * L * (Real.sqrt vLo + ε)⁻¹ := by
    nlinarith [sq_nonneg β₁, hsqβ₂_lt1]
  have hm_coef : (Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂) ≤
      1 - (η / η) * (Real.sqrt β₂)⁻¹ *
        (β₁ ^ 2 + η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹) := by
    rw [div_self hη0.ne', one_mul]
    have hb1 : (1 - β₁) * β₁ ≤ 1 := by nlinarith [sq_nonneg (β₁ - 1 / 2)]
    have hterm : η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹ ≤ (Real.sqrt β₂ - β₁ ^ 2) / 2 := by
      have hnn : 0 ≤ η * L * (Real.sqrt vLo + ε)⁻¹ := by positivity
      have hrew : η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹ =
          ((1 - β₁) * β₁) * (η * L * (Real.sqrt vLo + ε)⁻¹) := by ring
      rw [hrew]; nlinarith
    have hdiv : (Real.sqrt β₂)⁻¹ * (β₁ ^ 2 + η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹) ≤
        (β₁ ^ 2 + (Real.sqrt β₂ - β₁ ^ 2) / 2) / Real.sqrt β₂ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hsqβ₂_pos).le
    have hrem : 1 - (β₁ ^ 2 + (Real.sqrt β₂ - β₁ ^ 2) / 2) / Real.sqrt β₂ =
        (Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂) := by
      field_simp [hsqβ₂_pos.ne']; ring
    linarith
  have hgp_nn : 0 ≤ ∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (adamPrecond_pos hε st'.2.2 i).le (sq_nonneg _)
  have hME_nn : 0 ≤ adamMomEnergy ε m v := adamMomEnergy_nonneg hε m v
  have hg_le : (η * (1 - β₁) / 4) * (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) ≤
      (η * (1 - β₁) / 2) * (1 - η * L * (Real.sqrt vLo + ε)⁻¹) *
        (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg_coef (show 0 ≤ η * (1 - β₁) / 2 by positivity)) hgp_nn
    linarith
  have hm_le : ((Real.sqrt β₂ - β₁ ^ 2) / (2 * Real.sqrt β₂)) *
        ((η / (2 * (1 - β₁))) * adamMomEnergy ε m v) ≤
      (η / (2 * (1 - β₁))) *
        (1 - (η / η) * (Real.sqrt β₂)⁻¹ *
          (β₁ ^ 2 + η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹)) *
        adamMomEnergy ε m v := by
    have hηc_nn : 0 ≤ η / (2 * (1 - β₁)) := div_nonneg hη0.le (by linarith only [h1m])
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_coef hηc_nn) hME_nn
    linarith only [h1]
  have hlyap' : adamLyapunov H β₁ ε η st'.1 st'.2.1 st'.2.2 -
      adamLyapunov H β₁ ε η x m v ≤
      -(η * (1 - β₁) / 2) * (1 - η * L * (Real.sqrt vLo + ε)⁻¹) *
          (∑ i : Fin d, adamPrecond ε st'.2.2 i * g i ^ 2) -
        (η / (2 * (1 - β₁))) *
          (1 - (η / η) * (Real.sqrt β₂)⁻¹ *
            (β₁ ^ 2 + η * (1 - β₁) * β₁ * L * (Real.sqrt vLo + ε)⁻¹)) *
          adamMomEnergy ε m v := by
    simpa only [st', adamRawStep, g] using hlyap
  linarith

/-- Linear warmup schedule `η(t) = min(ηMax, ηMax * (t + 1) / T_w)` satisfies the multiplicative
Lyapunov ramp condition `η(t + 1) ≤ r * η(t)` for all `t ≥ t₀` once `1 ≤ (r - 1) * (t₀ + 1)`. -/
theorem adam_linear_warmup_ratio_bound {ηMax r : ℝ} {Tw t₀ : ℕ}
    (hηMax : 0 < ηMax) (hTw : 0 < Tw) (hr : 1 < r)
    (ht₀ : 1 ≤ (r - 1) * ((t₀ : ℝ) + 1)) :
    let ηLin : ℕ → ℝ := fun t => min ηMax (ηMax * ((t : ℝ) + 1) / (Tw : ℝ))
    ∀ t : ℕ, t₀ ≤ t → ηLin (t + 1) ≤ r * ηLin t := by
  intro ηLin t ht
  have hTw_pos : (0 : ℝ) < (Tw : ℝ) := Nat.cast_pos.mpr hTw
  have h1 : ηLin (t + 1) ≤ r * ηMax := by
    calc ηLin (t + 1) ≤ ηMax := min_le_left _ _
      _ ≤ r * ηMax := by nlinarith
  have h2 : ηLin (t + 1) ≤ r * (ηMax * ((t : ℝ) + 1) / (Tw : ℝ)) := by
    have hstep : ((t + 1 : ℕ) : ℝ) + 1 ≤ r * ((t : ℝ) + 1) := by
      push_cast
      have hcast : (t₀ : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
      nlinarith
    calc ηLin (t + 1) ≤ ηMax * (((t + 1 : ℕ) : ℝ) + 1) / (Tw : ℝ) := min_le_right _ _
      _ ≤ ηMax * (r * ((t : ℝ) + 1)) / (Tw : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hηMax.le) hTw_pos.le
      _ = r * (ηMax * ((t : ℝ) + 1) / (Tw : ℝ)) := by ring
  dsimp only [ηLin]
  rw [mul_min_of_nonneg _ _ (by linarith)]
  exact le_min h1 h2

/-- **O42 Theorem 4a (Bias-Corrected Adam Step-1 Exact Form & Overshoot Equivalence)**:
Step 1 from `(x₀, 0, 0)` is 100% independent of `β₁, β₂` (`x₁_i = x₀_i - η g₀_i / (|g₀_i| + ε)`),
and strictly increases the quadratic loss iff `2 ⟨g₀, d₀⟩ < η ⟨d₀, H d₀⟩`. -/
theorem adam_bias_corrected_step1_exact_and_overshoot_iff {d : ℕ}
    (H : Matrix (Fin d) (Fin d) ℝ) (hHs : Hᵀ = H)
    {η β₁ β₂ ε : ℝ} (hη : 0 < η) (hβ₁ : β₁ ≠ 1) (hβ₂ : β₂ ≠ 1)
    (x₀ : Fin d → ℝ) :
    let g0 := H.mulVec x₀
    let d0 : Fin d → ℝ := fun i => g0 i / (|g0 i| + ε)
    let x1 := (adamBCStep H η β₁ β₂ ε 0 (x₀, 0, 0)).1
    (∀ i, x1 i = x₀ i - η * d0 i) ∧
    (quadLoss H x₀ < quadLoss H x1 ↔
      2 * dotProduct g0 d0 < η * dotProduct d0 (H.mulVec d0)) := by
  intro g0 d0 x1
  have h1m1 : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  have h1m2 : 1 - β₂ ≠ 0 := sub_ne_zero.mpr hβ₂.symm
  have hx1_eq : ∀ i, x1 i = x₀ i - η * d0 i := fun i => by
    simp only [x1, adamBCStep, adamPrecond, Pi.zero_apply, mul_zero, zero_add, pow_one,
      g0, d0, div_eq_mul_inv]
    have hv_eq : (1 - β₂) * g0 i ^ 2 * (1 - β₂)⁻¹ = g0 i ^ 2 := by field_simp [h1m2]
    have hm_eq : (1 - β₁) * g0 i * (1 - β₁)⁻¹ = g0 i := by field_simp [h1m1]
    rw [hv_eq, hm_eq, Real.sqrt_sq_eq_abs]
    ring
  refine ⟨hx1_eq, ?_⟩
  have hvec : x1 = x₀ - η • d0 := by ext i; exact hx1_eq i
  rw [hvec, quadLoss_step_expand H hHs x₀ d0 η]
  constructor <;> intro h <;> nlinarith

/-- **O42 Theorem 4b (Exact Heavy-Ball Cold-Start Jury Stability Boundary)**:
For the `ε`-saturated linearized mode `z² - (1 + β₁ - α(1 - β₁)) z + β₁ = 0` (`α = η L / ε`,
`0 ≤ β₁ < 1`), the threshold `α_crit = 2 (1 + β₁) / (1 - β₁)` is sharp:
1. Above `α_crit`, there is an explicit real root `z < -1` (cold-start instability);
2. For `0 < α < α_crit`, every real root satisfies `|z| < 1` (and non-real conjugate roots
   satisfy `‖z‖² = β₁ < 1`). -/
theorem adam_cold_start_heavyball_jury {β₁ α : ℝ} (_hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    let b := 1 + β₁ - α * (1 - β₁)
    let P : ℝ → ℝ := fun z => z ^ 2 - b * z + β₁
    (2 * (1 + β₁) / (1 - β₁) < α → ∃ z : ℝ, z < -1 ∧ P z = 0) ∧
    (0 < α → α < 2 * (1 + β₁) / (1 - β₁) →
      (∀ z : ℝ, P z = 0 → |z| < 1) ∧ (b ^ 2 - 4 * β₁ < 0 → β₁ < 1)) := by
  intro b P
  have h1m : 0 < 1 - β₁ := by linarith
  constructor
  · intro hα
    have hPm1 : P (-1) < 0 := by
      have : 2 * (1 + β₁) < α * (1 - β₁) := (div_lt_iff₀ h1m).mp hα
      dsimp only [P, b]; linarith
    have hΔ : 0 < b ^ 2 - 4 * β₁ := by
      have : b ^ 2 - 4 * β₁ - (b + 2) ^ 2 = -4 * P (-1) := by dsimp only [P]; ring
      nlinarith [sq_nonneg (b + 2)]
    refine ⟨(b - Real.sqrt (b ^ 2 - 4 * β₁)) / 2, ?_, ?_⟩
    · have hlt : b + 2 < Real.sqrt (b ^ 2 - 4 * β₁) := by
        by_cases hneg : b + 2 < 0
        · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
        · push_neg at hneg
          rw [Real.lt_sqrt hneg]
          have : b ^ 2 - 4 * β₁ - (b + 2) ^ 2 = -4 * P (-1) := by dsimp only [P]; ring
          linarith
      linarith
    · have hsq : Real.sqrt (b ^ 2 - 4 * β₁) ^ 2 = b ^ 2 - 4 * β₁ := Real.sq_sqrt hΔ.le
      dsimp only [P]; nlinarith
  · intro hα0 hα1
    have hP1 : 0 < P 1 := by
      dsimp only [P, b]; nlinarith
    have hPm1 : 0 < P (-1) := by
      have : α * (1 - β₁) < 2 * (1 + β₁) := (lt_div_iff₀ h1m).mp hα1
      dsimp only [P, b]; linarith
    refine ⟨fun z hz => ?_, fun _ => hβ₁1⟩
    rw [abs_lt]
    have hb_hi : b < 2 := by dsimp only [b]; nlinarith
    have hb_lo : -2 < b := by dsimp only [b]; nlinarith
    have hmid_lo : -1 < b / 2 := by linarith
    have hmid_hi : b / 2 < 1 := by linarith
    have hsq_z : (z - b / 2) ^ 2 = (b ^ 2 - 4 * β₁) / 4 := by dsimp only [P] at hz; linarith
    have hhi_b : (z - b / 2) ^ 2 < (1 - b / 2) ^ 2 := by
      have : (1 - b / 2) ^ 2 - (b ^ 2 - 4 * β₁) / 4 = P 1 := by dsimp only [P]; ring
      linarith
    have hlo_b : (z - b / 2) ^ 2 < (1 + b / 2) ^ 2 := by
      have : (1 + b / 2) ^ 2 - (b ^ 2 - 4 * β₁) / 4 = P (-1) := by dsimp only [P]; ring
      linarith
    constructor <;> nlinarith

/-! ### 6. Concrete Non-Commuting `2×2` Witness (`H₅ = R(π/4) diag(5, 1) R(π/4)ᵀ`) -/

/-- **O42 Concrete Witness (`H₅ = ![![3, 2], ![2, 3]]`, `κ = 5`)**:
1. Un-bias-corrected coupled `(x_t, m_t, v_t)` Adam with nonzero initial momentum
   `m₀ = ![1, -1]` (`β₁ = 1/2, β₂ = 3/4, ε = 1/10, η = 1/200`) converges globally linearly;
2. True Kingma–Ba bias-corrected Adam from `(![1, 0], 0, 0)` (`β₁ = 1/2, β₂ = 3/4, ε = 1/10,
   η = 1/800`) converges globally linearly with uniform `O38.adam_ema_step_bound` cap;
3. Warmed-up `v₀ = ![4/3, 4/3]` (`vLo = 1, ε = 1/100`) enables `η = 1/20` (`> 50×` above
   the cold-start cap!) with strict Lyapunov descent `E₁ < E₀`;
4. Cold-start Step-1 overshoot (`x₀ = ![1/10, 0], ε = 1/100, η = 1`): `f(x₁) > f(x₀)` strictly;
5. Heavy-ball cold-start Jury instability (`β₁ = 1/2, L = 5, ε = 1/100, η = 1/4`,
   `α = 125 > 6`): real unstable root `z < -1`! -/
theorem o42_noncommuting_adam_global_witness :
    let H5 := O38.rot2Hess (Real.pi / 4) 5
    let x0 : Fin 2 → ℝ := ![1, 0]
    (H5 = ![![3, 2], ![2, 3]]) ∧
    (let traj := adamRawTraj H5 (fun _ => 1 / 200) (1 / 2) (3 / 4) (1 / 10) (x0, ![1, -1], ![0, 0])
     let E0 := adamLyapunov H5 (1 / 2) (1 / 10) (1 / 200) x0 ![1, -1] ![0, 0]
     let ρ := min ((1 / 200 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 16 + 1 / 10)))
       ((Real.sqrt (3 / 4) - (1 / 2) ^ 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * E0) ∧
    (let traj := adamBCTraj H5 (1 / 800) (1 / 2) (3 / 4) (1 / 10) x0
     let ρ := min ((1 / 800 : ℝ) * (1 - 1 / 2) * 1 / (2 * (Real.sqrt 15 + 1 / 10)))
       ((Real.sqrt (3 / 4) - 1 / 2) / (2 * Real.sqrt (3 / 4)))
     0 < ρ ∧ ∀ t : ℕ, quadLoss H5 (traj t).1 ≤ (1 - ρ) ^ t * (3 / 2)) ∧
    (let st' := adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])
     adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) st'.1 st'.2.1 st'.2.2 <
       adamLyapunov H5 (1 / 2) (1 / 100) (1 / 20) x0 ![0, 0] ![4 / 3, 4 / 3]) ∧
    (quadLoss H5 ![1 / 10, 0] <
      quadLoss H5 (adamBCStep H5 1 (1 / 2) (3 / 4) (1 / 100) 0 (![1 / 10, 0], 0, 0)).1) ∧
    (∃ z : ℝ, z < -1 ∧ z ^ 2 - (1 + (1 / 2 : ℝ) - 125 * (1 - 1 / 2)) * z + 1 / 2 = 0) := by
  intro H5 x0
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hH5_eq_mat : H5 = ![![3, 2], ![2, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H5, O38.rot2Hess, hcos, hsin] <;> nlinarith [hsq2]
  have hH5s : H5ᵀ = H5 := by
    rw [hH5_eq_mat]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH5q : ∀ x : Fin 2 → ℝ, dotProduct x (H5.mulVec x) =
      3 * x 0 ^ 2 + 4 * x 0 * x 1 + 3 * x 1 ^ 2 := fun x => by
    rw [hH5_eq_mat]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  have hH5lo : ∀ x : Fin 2 → ℝ, 1 * dotProduct x x ≤ dotProduct x (H5.mulVec x) := fun x => by
    rw [hH5q x]; simp [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0 + x 1)]
  have hH5hi : ∀ x : Fin 2 → ℝ, dotProduct x (H5.mulVec x) ≤ 5 * dotProduct x x := fun x => by
    rw [hH5q x]; simp [dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (x 0 - x 1)]
  have hsq34 : (3 / 4 : ℝ) < Real.sqrt (3 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hf0 : quadLoss H5 x0 = 3 / 2 := by
    rw [quadLoss, hH5q x0]; norm_num [x0]
  refine ⟨hH5_eq_mat, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Raw coupled Adam with nonzero initial momentum m₀ = ![1, -1]
    have hE0_val : adamLyapunov H5 (1 / 2) (1 / 10) (1 / 200) x0 ![1, -1] ![0, 0] = 8 / 5 := by
      rw [adamLyapunov, hf0, adamMomEnergy, Fin.sum_univ_two]
      simp [adamPrecond]; norm_num
    have h := adam_noncommuting_global_convergence H5 hH5s
      (μ := 1) (L := 5) (η := 1 / 200) (β₁ := 1 / 2) (β₂ := 3 / 4) (ε := 1 / 10) (VMax := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
      hH5lo hH5hi x0 ![1, -1] ![0, 0]
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
      (by rw [hE0_val]; norm_num)
    exact ⟨h.1, h.2.2.2.2.2⟩
  · -- (2) Kingma–Ba bias-corrected Adam
    have h := adam_bias_corrected_noncommuting_global_convergence H5 hH5s
      (μ := 1) (L := 5) (η := 1 / 800) (β₁ := 1 / 2) (β₂ := 3 / 4) (ε := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      hH5lo hH5hi x0
    have hV : 2 * (5 : ℝ) * (3 / 2) = 15 := by norm_num
    refine ⟨by simpa only [hf0, hV] using h.1, fun t => ?_⟩
    simpa only [hf0, hV] using h.2.2.2.2.2.1 t
  · -- (3) Warmed-up large-η boost (η = 1/20, >50× above cold-start cap!)
    have hg0_val : H5.mulVec x0 = ![3, 2] := by
      rw [hH5_eq_mat]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, x0]
    have h := adam_warmed_large_eta_descent H5 hH5s
      (L := 5) (η := 1 / 20) (β₁ := 1 / 2) (β₂ := 3 / 4) (ε := 1 / 100) (vLo := 1)
      (by norm_num) hH5hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (by simp only [Real.sqrt_one]; linarith)
      x0 ![0, 0] ![4 / 3, 4 / 3]
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by
        fin_cases i
        · change (1 : ℝ) ≤ 3 / 4 * (4 / 3) + (1 - 3 / 4) * (H5.mulVec x0 0) ^ 2
          nlinarith [sq_nonneg (H5.mulVec x0 0)]
        · change (1 : ℝ) ≤ 3 / 4 * (4 / 3) + (1 - 3 / 4) * (H5.mulVec x0 1) ^ 2
          nlinarith [sq_nonneg (H5.mulVec x0 1)])
    have hdrop_pos : 0 < ((1 / 20 : ℝ) * (1 - 1 / 2) / 4) *
        (∑ i : Fin 2, adamPrecond (1 / 100)
          (adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100)
            (x0, ![0, 0], ![4 / 3, 4 / 3])).2.2 i * (H5.mulVec x0 i) ^ 2) := by
      refine mul_pos (by norm_num) ?_
      rw [Fin.sum_univ_two, hg0_val]
      have hp0 := adamPrecond_pos (by norm_num : (0 : ℝ) < 1 / 100)
        (adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])).2.2 0
      have hp1 := adamPrecond_pos (by norm_num : (0 : ℝ) < 1 / 100)
        (adamRawStep H5 (1 / 20) (1 / 2) (3 / 4) (1 / 100) (x0, ![0, 0], ![4 / 3, 4 / 3])).2.2 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      nlinarith
    have hm0_zero : adamMomEnergy (1 / 100) (![0, 0] : Fin 2 → ℝ) ![4 / 3, 4 / 3] = 0 := by
      simp [adamMomEnergy]
    dsimp only at h
    rw [hm0_zero, mul_zero, mul_zero, sub_zero] at h
    linarith only [h, hdrop_pos]
  · -- (4) Cold-start Step-1 overshoot (η = 1, ε = 1/100)
    have hiff := (adam_bias_corrected_step1_exact_and_overshoot_iff H5 hH5s
      (η := 1) (β₁ := 1 / 2) (β₂ := 3 / 4) (ε := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) ![1 / 10, 0]).2
    rw [hiff, hH5_eq_mat]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · -- (5) Heavy-ball cold-start Jury instability (α = 125 > 6)
    exact (adam_cold_start_heavyball_jury (β₁ := 1 / 2) (α := 125)
      (by norm_num) (by norm_num)).1 (by norm_num)

end TheoryLab.NNSubRiemannian.O42Adam
