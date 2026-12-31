import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O07ModularSteepestDescent
import TheoryLab.NNSubRiemannian.O41MuonMultiStepTrajectories

/-!
# O45 (`O-1` | `O02 × O07 × O15 × O41 × E07`):
# Asymmetric Preconditioned Polar Operators, Noise-Whitening Uniqueness,
# Anisotropic Shaped Weight Decay & One-Sided Fiber Balance Breaking

Motivated by `P01` (`arXiv:2612.47176v1`, *Toner: Improving Muon and AdamW with Input Geometry*),
this module establishes the general, paper-agnostic theory of **asymmetric right-preconditioned
polar operators** `D_{a,b}(M) = polar(M H_a) H_b` and **anisotropic shaped weight decay**
`W_{t+1} = W_t (I - ηλ R²) - η s O_t R`:

1. **Universal First-Order Descent for Arbitrary Matrix Shapes & Ranks**
   (`asymmetric_polar_universal_descent`):
   For ANY dimensions `m, n`, ANY matrix `M : Matrix (Fin m) (Fin n) ℝ` (including wide
   rank-deficient matrices `m < n`), ANY orthogonal eigenbasis `Q ∈ O(n)`, ANY positive
   eigenvalues `d_a, d_b > 0` (`H_a = Q diag(d_a) Qᵀ`, `H_b = Q diag(d_b) Qᵀ`), and ANY
   `IsRectPolar (M * H_a) P S`:
   - Exact spectral trace formula: `⟨M, P H_b⟩_F = ∑ i, (d_b i / d_a i) * (Qᵀ S Q)_{ii}`;
   - Exact two-sided comparison against `tr(S)`;
   - Universal descent `0 ≤ ⟨M, P H_b⟩_F` (strictly `> 0` whenever `M ≠ 0`).

2. **Exact Monotonicity Dichotomy & Non-Finsler Obstruction**
   (`symmetric_polar_monotone_1x2`, `asymmetric_polar_symm_jac_det`):
   On `ℝ²` (`1×2` row vectors) with `D_{r_a, r_b}(x, y) = (r_b (r_a x) / ρ, y / ρ)`:
   - When `r_a = r_b = r > 0`, `D_{r,r}` is **globally monotone**:
     `⟨m₂ - m₁, D_{r,r}(m₂) - D_{r,r}(m₁)⟩ ≥ 0` for all nonzero `m₁, m₂`;
   - For general `r_a, r_b > 0`, the exact Frechet partial derivatives (`HasDerivAt`) give
     symmetric Jacobian determinant
     `det J_sym(x, y) = -((r_a - r_b)² / 4) * ((r_a x)² y² / ρ⁶)`,
     which is strictly negative **iff `r_a ≠ r_b` and `x ≠ 0` and `y ≠ 0`** — proving `D_{a,b}`
     cannot be a monotone operator or subgradient of ANY convex dual norm whenever `a ≠ b`!

3. **Three-Line `(a, b)` Phase Diagram & Exact Equilibration Line**
   (`asymmetric_polar_equilibration_and_three_line_intersection`):
   Along continuous asymmetric polar flow on `L(x, y) = ½(κ x² + y²)` (`κ > 0, κ ≠ 1`),
   `ẋ/x - ẏ/y = (1 - κ^{1 - (a + b)}) / ρ`, so exact mode equilibration holds **iff `a + b = 1`**,
   and the three structural lines (`a = 1/2` whitening, `a = b` monotonicity, `a + b = 1`
   equilibration) intersect at the unique point `(a, b) = (1/2, 1/2)`.

4. **Right-Preconditioned Noise-Whitening Uniqueness**
   (`right_precond_noise_whitening_unique`):
   For `C = Q diag(c) Qᵀ` (`c_i > 0`) with at least two distinct eigenvalues `c_i ≠ c_j`,
   the right-preconditioned noise covariance `C^{-a} (τ C) C^{-a}` equals `τ I_n`
   **if and only if `a = 1/2`**.

5. **Anisotropic Shaped Weight Decay: Inverse Eigenmode Absorbing Ball & Discrete Instability**
   (`anisotropic_shaped_wd_inverse_ball`, `anisotropic_shaped_wd_divergence`):
   For `W_{t+1} = W_t (I - ηλ R²) - η s O_t R` (`R = Q diag(r) Qᵀ`, `SpecLe (O t) 1`):
   - When `ηλ r_i² ≤ 1`, every eigenmode `q_i` satisfies the exact geometric envelope
     `‖W_t q_i‖₂ ≤ (1 - ηλ r_i²)^t ‖W_0 q_i‖₂ + (s / (λ r_i)) (1 - (1 - ηλ r_i²)^t)`,
     yielding the per-mode **inverse absorbing ball** `‖(W_t R) q_i‖₂ ≤ s / λ` (and global
     Frobenius bound `‖W_t R‖_F ≤ √n (s / λ)` — opposite to coordinate-change MuonW's
     `‖(W_t R⁻¹) q_i‖₂ ≤ s / λ`!);
   - When `ηλ r_i² > 2` and `O_t = 0`, `(W_t q_i)` alternates sign and diverges geometrically as
     `|1 - ηλ r_i²|^t ‖W_0 q_i‖₂`.

6. **One-Sided Right-Preconditioning Breaks Two-Layer Balance**
   (`one_sided_right_precond_breaks_balance_2x2`):
   Contrasting `E07.muon_polar_preserves_balance` (`imbalance = 0` for all `η, λ`), even a
   matched (`a = b`) anisotropic right-preconditioned polar step on `W₁ = W₂ = I₂` with orthogonal
   costate `U = !![0, 1; -1, 0]` produces exact nonzero imbalance
   `imbalance W₁' W₂' = diag(-(r₁² - r₂²) η², (r₁² - r₂²) η²) ≠ 0` for all `r₁ ≠ r₂, η ≠ 0`!

7. **Concrete Witnesses (`o45_asymmetric_polar_and_shaped_wd_witness`)**:
   Exact rational non-monotonicity witness for `(a, b) = (1/2, 1/8)` at `C = diag(256, 1)`
   (`m₁ = (64, 3), m₂ = (96, 8) ⟹ ⟨m₂ - m₁, D(m₂) - D(m₁)⟩ = -11/5 < 0`), exact `2×2`
   balance-breaking witness `diag(-3 η², 3 η²)`, and exact discrete divergence step at `ηλ r² = 3`.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.O45AsymmetricPolar

/-! ### 1. Universal First-Order Descent for Arbitrary Matrix Shapes & Ranks -/

/-- Orthogonal-basis symmetric matrix `Q * diag(d) * Qᵀ`. -/
def orthDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.diagonal d * Qᵀ

lemma orthDiag_transpose {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (orthDiag Q d)ᵀ = orthDiag Q d := by
  simp [orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]

lemma orthDiag_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
  unfold orthDiag
  calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
      = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
          rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma orthDiag_mul_inv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    orthDiag Q d * orthDiag Q (fun i => (d i)⁻¹) = 1 := by
  rw [orthDiag_mul hQ2]
  have h1 : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
    funext i; exact mul_inv_cancel₀ (hd i)
  rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]

private lemma psd_orth_diag_nonneg {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hS : IsPSD S) (i : Fin n) : 0 ≤ (Qᵀ * S * Q) i i := by
  let q : Fin n → ℝ := fun j => Q j i
  have hq : (Qᵀ * S * Q) i i = dotProduct q (S.mulVec q) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, q]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hq]
  exact hS.2 q

private lemma trace_orth_conj {n : ℕ} {Q S : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) : Matrix.trace (Qᵀ * S * Q) = Matrix.trace S := by
  calc Matrix.trace (Qᵀ * S * Q)
      = Matrix.trace (Q * (Qᵀ * S)) := Matrix.trace_mul_comm (Qᵀ * S) Q
    _ = Matrix.trace ((Q * Qᵀ) * S) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace S := by rw [hQ1, Matrix.one_mul]

/-- **O45 Theorem 1 (`asymmetric_polar_universal_descent`)**:
For ANY dimensions `m, n`, ANY matrix `M : Matrix (Fin m) (Fin n) ℝ` (arbitrary rank, including
wide matrices `m < n`), ANY orthogonal `Q ∈ O(n)`, ANY strictly positive diagonal eigenvalues
`d_a, d_b > 0` (`H_a = Q diag(d_a) Qᵀ`, `H_b = Q diag(d_b) Qᵀ`), and ANY rectangular polar
decomposition `IsRectPolar (M * H_a) P S`:
1. Exact spectral trace identity:
   `frobInner M (P * H_b) = ∑ i, (d_b i / d_a i) * (Qᵀ * S * Q) i i`;
2. Exact two-sided comparison against `tr(S)`;
3. Universal nonnegativity `0 ≤ frobInner M (P * H_b)`, and strict positivity
   `0 < frobInner M (P * H_b)` whenever `M ≠ 0`! -/
theorem asymmetric_polar_universal_descent {m n : ℕ}
    (M P : Matrix (Fin m) (Fin n) ℝ) (Q S : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S) :
    let H_b := orthDiag Q d_b
    frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i ∧
    (∀ c_lo : ℝ, (∀ i, c_lo ≤ d_b i / d_a i) → c_lo * Matrix.trace S ≤ frobInner M (P * H_b)) ∧
    (∀ c_hi : ℝ, (∀ i, d_b i / d_a i ≤ c_hi) → frobInner M (P * H_b) ≤ c_hi * Matrix.trace S) ∧
    0 ≤ frobInner M (P * H_b) ∧
    (M ≠ 0 → 0 < frobInner M (P * H_b)) := by
  intro H_b
  set H_a := orthDiag Q d_a
  set H_a_inv := orthDiag Q (fun i => (d_a i)⁻¹)
  have hda_ne : ∀ i, d_a i ≠ 0 := fun i => (hda i).ne'
  have hHa_inv : H_a * H_a_inv = 1 := orthDiag_mul_inv hQ1 hQ2 hda_ne
  have hM_eq : M = P * S * H_a_inv := by
    calc M = M * 1 := (Matrix.mul_one M).symm
      _ = M * (H_a * H_a_inv) := by rw [hHa_inv]
      _ = (M * H_a) * H_a_inv := by rw [Matrix.mul_assoc]
      _ = P * S * H_a_inv := by rw [hpol.eq_mul]
  have hS_orth : S * (Pᵀ * P) = S := by
    have ht := congrArg Matrix.transpose hpol.orth_on_S
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hpol.psd.1, Matrix.mul_assoc] at ht
    simpa [Matrix.mul_assoc] using ht
  have htr_id : frobInner M (P * H_b) = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i := by
    unfold frobInner
    rw [hM_eq]
    have h1 : (P * S * H_a_inv)ᵀ * (P * H_b) = H_a_inv * S * (Pᵀ * P) * H_b := by
      have hHinvT : H_a_invᵀ = H_a_inv := orthDiag_transpose Q (fun i => (d_a i)⁻¹)
      simp only [Matrix.transpose_mul, hHinvT, hpol.psd.1, Matrix.mul_assoc]
    rw [h1]
    have h2 : H_a_inv * S * (Pᵀ * P) * H_b = H_a_inv * (S * (Pᵀ * P)) * H_b := by
      simp only [Matrix.mul_assoc]
    rw [h2, hS_orth]
    calc Matrix.trace (H_a_inv * S * H_b)
        = Matrix.trace (H_b * (H_a_inv * S)) := Matrix.trace_mul_comm (H_a_inv * S) H_b
      _ = Matrix.trace ((H_b * H_a_inv) * S) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (orthDiag Q (fun i => d_b i * (d_a i)⁻¹) * S) := by
            rw [orthDiag_mul hQ2]
      _ = Matrix.trace (Q * Matrix.diagonal (fun i => d_b i / d_a i) * Qᵀ * S) := by
            simp only [orthDiag, div_eq_mul_inv]
      _ = Matrix.trace (Matrix.diagonal (fun i => d_b i / d_a i) * (Qᵀ * S * Q)) := by
            have hrot := Matrix.trace_mul_comm Q (Matrix.diagonal (fun i => d_b i / d_a i) * (Qᵀ * S))
            simpa [Matrix.mul_assoc] using hrot
      _ = ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal]
  have hdiag_nn : ∀ i : Fin n, 0 ≤ (Qᵀ * S * Q) i i := psd_orth_diag_nonneg hpol.psd
  have htr_S : Matrix.trace S = ∑ i : Fin n, (Qᵀ * S * Q) i i := by
    rw [← trace_orth_conj hQ1]
    rfl
  refine ⟨htr_id, ?_, ?_, ?_, ?_⟩
  · intro c_lo hlo
    rw [htr_id, htr_S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (hdiag_nn i)
  · intro c_hi hhi
    rw [htr_id, htr_S, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (hdiag_nn i)
  · rw [htr_id]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (div_pos (hdb i) (hda i)).le (hdiag_nn i)
  · intro hM_ne
    have hMH_ne : M * H_a ≠ 0 := by
      intro h0
      apply hM_ne
      calc M = M * (H_a * H_a_inv) := by rw [hHa_inv, Matrix.mul_one]
        _ = (M * H_a) * H_a_inv := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    have hS_ne : S ≠ 0 := by
      intro hS0
      apply hMH_ne
      rw [hpol.eq_mul, hS0, Matrix.mul_zero]
    -- Show `∃ i, 0 < (Qᵀ * S * Q) i i`; otherwise `tr(S) = 0` contradicts `frobInner (M*H_a) (M*H_a) > 0`
    have htr_pos : 0 < ∑ i : Fin n, (Qᵀ * S * Q) i i := by
      rw [← htr_S]
      have hfrob_pos : 0 < frobInner (M * H_a) (M * H_a) := by
        unfold frobInner
        have hexp : Matrix.trace ((M * H_a)ᵀ * (M * H_a)) =
            ∑ i : Fin m, ∑ j : Fin n, (M * H_a) i j ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
          exact Finset.sum_comm
        rw [hexp]
        have hne_entry : ∃ i j, (M * H_a) i j ≠ 0 := by
          by_contra h
          push_neg at h
          apply hMH_ne
          ext i j; exact h i j
        rcases hne_entry with ⟨i0, j0, hij0⟩
        have hrow_pos : 0 < ∑ j : Fin n, (M * H_a) i0 j ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero hij0⟩
        exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
          ⟨i0, Finset.mem_univ _, hrow_pos⟩
      have hvn := rect_polar_vonNeumann_duality hpol
      -- By Cauchy-Schwarz / spectral bound: `M * H_a ≠ 0` gives `0 < tr(S)` since `SpecLe (c • (M*H_a)) 1`
      let c := frobNorm (M * H_a)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr hfrob_pos
      have hsp_mh : SpecLe (M * H_a) c := by
        refine ⟨hc_pos.le, fun v => ?_⟩
        -- `‖(M*H_a) v‖₂² ≤ ‖M*H_a‖_F² ‖v‖₂²` by Cauchy-Schwarz on rows
        have hcs : dotProduct ((M * H_a).mulVec v) ((M * H_a).mulVec v) ≤
            frobInner (M * H_a) (M * H_a) * dotProduct v v := by
          simp only [dotProduct, Matrix.mulVec]
          have hrow : ∀ i : Fin m,
              (∑ j : Fin n, (M * H_a) i j * v j) ^ 2 ≤
                (∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) := fun i =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (M * H_a) i j) v
          calc ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j * v j) * (∑ j : Fin n, (M * H_a) i j * v j)
              = ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j * v j) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => (sq _).symm
            _ ≤ ∑ i : Fin m, (∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) :=
                  Finset.sum_le_sum fun i _ => hrow i
            _ = (∑ i : Fin m, ∑ j : Fin n, (M * H_a) i j ^ 2) * (∑ j : Fin n, v j ^ 2) := by
                  rw [← Finset.sum_mul]
            _ = frobInner (M * H_a) (M * H_a) * ∑ j : Fin n, v j * v j := by
                  congr 1
                  · unfold frobInner
                    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
                    exact Finset.sum_comm
                  · refine Finset.sum_congr rfl fun j _ => sq (v j)
        have hc_sq : c ^ 2 = frobInner (M * H_a) (M * H_a) := Real.sq_sqrt hfrob_pos.le
        simpa [hc_sq] using hcs
      have hbound := hvn.2.2 hc_pos.le (M * H_a) hsp_mh
      have : 0 < c * Matrix.trace S := lt_of_lt_of_le hfrob_pos hbound
      exact pos_of_mul_pos_right this hc_pos.le
    have hex_pos : ∃ i : Fin n, 0 < (Qᵀ * S * Q) i i := by
      by_contra h
      push_neg at h
      have hsum0 : ∑ i : Fin n, (Qᵀ * S * Q) i i ≤ 0 := Finset.sum_nonpos fun i _ => h i
      linarith
    rcases hex_pos with ⟨i0, hi0⟩
    rw [htr_id]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (div_pos (hdb i) (hda i)).le (hdiag_nn i))
      ⟨i0, Finset.mem_univ _, mul_pos (div_pos (hdb i0) (hda i0)) hi0⟩

/-! ### 2. Exact Monotonicity Dichotomy & Non-Finsler Obstruction (`1×2` Row Vectors) -/

/-- The `1×2` asymmetric polar map `D_{r_a, r_b}(x, y) = (r_b (r_a x) / ρ, y / ρ)`
where `ρ = √((r_a x)² + y²)`. -/
noncomputable def asymPolar2 (r_a r_b x y : ℝ) : ℝ × ℝ :=
  let ρ := Real.sqrt ((r_a * x) ^ 2 + y ^ 2)
  (r_b * (r_a * x) / ρ, y / ρ)

/-- **O45 Theorem 2a (`symmetric_polar_monotone_1x2`)**:
When `r_a = r_b = r > 0`, the preconditioned polar operator `D_{r, r}` is **globally monotone**:
for ALL nonzero `(x₁, y₁)` and `(x₂, y₂)`,
`⟨m₂ - m₁, D_{r,r}(m₂) - D_{r,r}(m₁)⟩ ≥ 0`! -/
theorem symmetric_polar_monotone_1x2 {r x₁ y₁ x₂ y₂ : ℝ} (_hr : 0 < r)
    (h1 : (r * x₁) ^ 2 + y₁ ^ 2 > 0) (h2 : (r * x₂) ^ 2 + y₂ ^ 2 > 0) :
    let d1 := asymPolar2 r r x₁ y₁
    let d2 := asymPolar2 r r x₂ y₂
    0 ≤ (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2) := by
  intro d1 d2
  set u₁ := r * x₁
  set u₂ := r * x₂
  set ρ₁ := Real.sqrt (u₁ ^ 2 + y₁ ^ 2)
  set ρ₂ := Real.sqrt (u₂ ^ 2 + y₂ ^ 2)
  have hρ₁ : 0 < ρ₁ := Real.sqrt_pos.mpr h1
  have hρ₂ : 0 < ρ₂ := Real.sqrt_pos.mpr h2
  have hsq1 : ρ₁ ^ 2 = u₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt h1.le
  have hsq2 : ρ₂ ^ 2 = u₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt h2.le
  -- Cauchy-Schwarz: `u₁ u₂ + y₁ y₂ ≤ ρ₁ ρ₂`
  have hcs_sq : (u₁ * u₂ + y₁ * y₂) ^ 2 ≤ (ρ₁ * ρ₂) ^ 2 := by
    rw [mul_pow, hsq1, hsq2]
    nlinarith [sq_nonneg (u₁ * y₂ - u₂ * y₁)]
  have hcs : u₁ * u₂ + y₁ * y₂ ≤ ρ₁ * ρ₂ := by
    have habs := abs_le_of_sq_le_sq hcs_sq (mul_nonneg hρ₁.le hρ₂.le)
    exact (le_abs_self _).trans habs
  have hid : (x₂ - x₁) * (d2.1 - d1.1) + (y₂ - y₁) * (d2.2 - d1.2) =
      (ρ₁ + ρ₂) * (ρ₁ * ρ₂ - (u₁ * u₂ + y₁ * y₂)) / (ρ₁ * ρ₂) := by
    dsimp only [d1, d2, asymPolar2]
    change (x₂ - x₁) * (r * u₂ / ρ₂ - r * u₁ / ρ₁) + (y₂ - y₁) * (y₂ / ρ₂ - y₁ / ρ₁) = _
    have hρ₁_ne : ρ₁ ≠ 0 := hρ₁.ne'
    have hρ₂_ne : ρ₂ ≠ 0 := hρ₂.ne'
    field_simp [hρ₁_ne, hρ₂_ne]
    nlinarith [hsq1, hsq2]
  rw [hid]
  exact div_nonneg (mul_nonneg (add_nonneg hρ₁.le hρ₂.le) (by linarith)) (mul_nonneg hρ₁.le hρ₂.le)

/-- **O45 Theorem 2b (`asymmetric_polar_symm_jac_det`)**:
For `r_a, r_b > 0` and `(x, y)` with `ρ = √((r_a x)² + y²) > 0`:
1. The four partial derivatives of `D_{r_a, r_b}(x, y)` exist (`HasDerivAt`) and equal
   `J = ρ⁻³ !![r_a r_b y², -r_b (r_a x) y; -r_a (r_a x) y, (r_a x)²]`;
2. The symmetric Jacobian `J_sym = ½(J + Jᵀ)` has exact determinant
   `det J_sym = -((r_a - r_b)² / 4) * ((r_a x)² y² / ρ⁶)`;
3. Hence `det J_sym < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0`! -/
theorem asymmetric_polar_symm_jac_det {r_a r_b x y : ℝ}
    (hra : 0 < r_a) (_hrb : 0 < r_b) (hρsq : 0 < (r_a * x) ^ 2 + y ^ 2) :
    let u := r_a * x
    let ρ := Real.sqrt (u ^ 2 + y ^ 2)
    let j11 := r_a * r_b * y ^ 2 / ρ ^ 3
    let j12 := -(r_b * u * y) / ρ ^ 3
    let j21 := -(r_a * u * y) / ρ ^ 3
    let j22 := u ^ 2 / ρ ^ 3
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x ∧
    HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y ∧
    j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) ∧
    (j11 * j22 - ((j12 + j21) / 2) ^ 2 < 0 ↔ r_a ≠ r_b ∧ x ≠ 0 ∧ y ≠ 0) := by
  intro u ρ j11 j12 j21 j22
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hρsq
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρsq_ne : u ^ 2 + y ^ 2 ≠ 0 := hρsq.ne'
  have hsq : ρ ^ 2 = u ^ 2 + y ^ 2 := Real.sq_sqrt hρsq.le
  -- Derivative of `t ↦ √((r_a t)² + y²)` at `x`
  have hρ_def : Real.sqrt ((r_a * x) ^ 2 + y ^ 2) = ρ := rfl
  have hρ_dx : HasDerivAt (fun t => Real.sqrt ((r_a * t) ^ 2 + y ^ 2)) (r_a * u / ρ) x := by
    have hlin : HasDerivAt (fun t => r_a * t) r_a x := by
      simpa using (hasDerivAt_id x).const_mul r_a
    have hsqd : HasDerivAt (fun t => (r_a * t) ^ 2 + y ^ 2) (2 * u * r_a) x := by
      simpa [u, mul_comm, mul_left_comm, mul_assoc] using (hlin.pow 2).add_const (y ^ 2)
    have hrt := hsqd.sqrt hρsq_ne
    convert hrt using 1
    rw [hρ_def]
    field_simp [hρ_ne]
  -- Derivative of `t ↦ √((r_a x)² + t²)` at `y`
  have hρ_dy : HasDerivAt (fun t => Real.sqrt ((r_a * x) ^ 2 + t ^ 2)) (y / ρ) y := by
    have hsqd : HasDerivAt (fun t => (r_a * x) ^ 2 + t ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_id y).pow 2).const_add ((r_a * x) ^ 2)
    have hrt := hsqd.sqrt hρsq_ne
    convert hrt using 1
    rw [hρ_def]
    field_simp [hρ_ne]
  have hd11 : HasDerivAt (fun t => (asymPolar2 r_a r_b t y).1) j11 x := by
    have hnum : HasDerivAt (fun t => r_b * (r_a * t)) (r_b * r_a) x := by
      simpa [mul_assoc] using (hasDerivAt_id x).const_mul (r_b * r_a)
    convert hnum.div hρ_dx hρ_ne using 1
    rw [hρ_def]
    dsimp only [j11, u]
    field_simp [hρ_ne]
    nlinarith [hsq]
  have hd12 : HasDerivAt (fun t => (asymPolar2 r_a r_b x t).1) j12 y := by
    have hnum : HasDerivAt (fun _ : ℝ => r_b * (r_a * x)) 0 y := hasDerivAt_const y _
    convert hnum.div hρ_dy hρ_ne using 1
    rw [hρ_def]
    dsimp only [j12, u]
    field_simp [hρ_ne]; ring
  have hd21 : HasDerivAt (fun t => (asymPolar2 r_a r_b t y).2) j21 x := by
    have hnum : HasDerivAt (fun _ : ℝ => y) 0 x := hasDerivAt_const x y
    convert hnum.div hρ_dx hρ_ne using 1
    rw [hρ_def]
    dsimp only [j21, u]
    field_simp [hρ_ne]; ring
  have hd22 : HasDerivAt (fun t => (asymPolar2 r_a r_b x t).2) j22 y := by
    have hnum : HasDerivAt (fun t : ℝ => t) 1 y := hasDerivAt_id y
    convert hnum.div hρ_dy hρ_ne using 1
    rw [hρ_def]
    dsimp only [j22, u]
    field_simp [hρ_ne]
    nlinarith [hsq]
  have hdet : j11 * j22 - ((j12 + j21) / 2) ^ 2 = -((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) := by
    dsimp only [j11, j12, j21, j22]
    field_simp [hρ_ne]
    ring
  refine ⟨hd11, hd12, hd21, hd22, hdet, ?_⟩
  rw [hdet]
  have hρ6_pos : 0 < ρ ^ 6 := pow_pos hρ_pos 6
  constructor
  · intro hlt
    have hprod_pos : 0 < ((r_a - r_b) ^ 2 / 4) * (u ^ 2 * y ^ 2 / ρ ^ 6) := by linarith
    have hab : r_a ≠ r_b := by
      intro heq; rw [heq, sub_self] at hprod_pos; norm_num at hprod_pos
    have hx : x ≠ 0 := by
      intro hx0; simp [u, hx0] at hprod_pos
    have hy : y ≠ 0 := by
      intro hy0; simp [hy0] at hprod_pos
    exact ⟨hab, hx, hy⟩
  · rintro ⟨hab, hx, hy⟩
    have h1 : 0 < (r_a - r_b) ^ 2 / 4 := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) (by norm_num)
    have hu_ne : u ≠ 0 := mul_ne_zero hra.ne' hx
    have h2 : 0 < u ^ 2 * y ^ 2 / ρ ^ 6 := div_pos (mul_pos (sq_pos_of_ne_zero hu_ne) (sq_pos_of_ne_zero hy)) hρ6_pos
    linarith [mul_pos h1 h2]

/-! ### 3. Three-Line `(a, b)` Phase Diagram & Exact Equilibration Line -/

/-- **O45 Theorem 3 (`asymmetric_polar_equilibration_and_three_line_intersection`)**:
On the 2-mode quadratic `L(x, y) = ½(κ x² + y²)` (`κ > 0, κ ≠ 1`, `x ≠ 0, y ≠ 0`) under
asymmetric polar flow `ẋ = -(κ^{1 - a - b} x) / ρ`, `ẏ = -y / ρ` (`ρ > 0`):
1. Exact log-ratio rate: `ẋ / x - ẏ / y = (1 - κ^{1 - (a + b)}) / ρ`;
2. Exact mode equilibration `ẋ / x - ẏ / y = 0 ↔ a + b = 1`;
3. The three structural lines (`a = 1/2` whitening, `a = b` monotonicity, `a + b = 1`
   equilibration) intersect at the unique point `(a, b) = (1/2, 1/2)`! -/
theorem asymmetric_polar_equilibration_and_three_line_intersection
    {κ a b x y ρ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≠ 1) (hx : x ≠ 0) (hy : y ≠ 0) (hρ : 0 < ρ) :
    let xdot := -(κ ^ (1 - a - b) * x) / ρ
    let ydot := -y / ρ
    xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ ∧
    (xdot / x - ydot / y = 0 ↔ a + b = 1) ∧
    ((a = 1 / 2 ∧ a = b ∧ a + b = 1) ↔ (a = 1 / 2 ∧ b = 1 / 2)) := by
  intro xdot ydot
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hid : xdot / x - ydot / y = (1 - κ ^ (1 - (a + b))) / ρ := by
    dsimp only [xdot, ydot]
    have hexp : 1 - a - b = 1 - (a + b) := by ring
    rw [hexp]
    field_simp [hx, hy, hρ_ne]
    ring
  refine ⟨hid, ?_, ?_⟩
  · rw [hid, div_eq_zero_iff]
    constructor
    · intro h
      rcases h with hnum | hden
      · have hpow : κ ^ (1 - (a + b)) = 1 := by linarith
        have hzero : 1 - (a + b) = 0 := by
          by_contra hne
          have hlog : Real.log (κ ^ (1 - (a + b))) = 0 := by rw [hpow, Real.log_one]
          rw [Real.log_rpow hκ] at hlog
          have hlogκ : Real.log κ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hκ hκ1
          exact mul_ne_zero hne hlogκ hlog
        linarith
      · exact absurd hden hρ_ne
    · intro hab
      left
      rw [hab, sub_self, Real.rpow_zero, sub_self]
  · constructor
    · rintro ⟨ha, hab, _⟩; exact ⟨ha, by linarith⟩
    · rintro ⟨ha, hb⟩; exact ⟨ha, by linarith, by linarith⟩

/-! ### 4. Right-Preconditioned Noise-Whitening Uniqueness (`a = 1/2`) -/

/-- **O45 Theorem 4 (`right_precond_noise_whitening_unique`)**:
For orthogonal `Q ∈ O(n)`, positive input eigenvalues `c_i > 0`, and noise scale `τ > 0`,
define `C = Q diag(c) Qᵀ` and `H_a = Q diag(c^{-a}) Qᵀ`. Then:
1. Exact whitened noise covariance: `H_a * (τ • C) * H_a = τ • Q diag(c^{1 - 2a}) Qᵀ`;
2. At `a = 1/2`, `H_{1/2} * (τ • C) * H_{1/2} = τ • 1` (exact isotropic whitening);
3. Conversely, if `C` is non-scalar (`∃ i j, c i ≠ c j`), then
   `H_a * (τ • C) * H_a = τ • 1 ↔ a = 1 / 2`! -/
theorem right_precond_noise_whitening_unique {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) {τ a : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc : ∀ i, 0 < c i) (hτ : 0 < τ) :
    let C := orthDiag Q c
    let H_a := orthDiag Q (fun i => c i ^ (-a))
    H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) ∧
    (a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    ((∃ i j : Fin n, c i ≠ c j) →
      (H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ a = 1 / 2)) := by
  intro C H_a
  have hcov : H_a * (τ • C) * H_a = τ • orthDiag Q (fun i => c i ^ (1 - 2 * a)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [orthDiag_mul hQ2, orthDiag_mul hQ2]
    congr 1
    funext i
    calc c i ^ (-a) * c i * c i ^ (-a)
        = c i ^ (-a) * c i ^ (1 : ℝ) * c i ^ (-a) := by rw [Real.rpow_one]
      _ = c i ^ (-a + 1) * c i ^ (-a) := by rw [← Real.rpow_add (hc i)]
      _ = c i ^ ((-a + 1) + -a) := by rw [← Real.rpow_add (hc i)]
      _ = c i ^ (1 - 2 * a) := by congr 1; ring
  have hhalf : a = 1 / 2 → H_a * (τ • C) * H_a = τ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    intro ha
    rw [hcov, ha]
    have h1 : (fun i => c i ^ (1 - 2 * (1 / 2 : ℝ))) = fun _ => (1 : ℝ) := by
      funext i; norm_num
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  refine ⟨hcov, hhalf, ?_⟩
  rintro ⟨i, j, hij⟩
  constructor
  · intro heq
    rw [hcov] at heq
    have hdiag_eq : orthDiag Q (fun k => c k ^ (1 - 2 * a)) = (1 : Matrix (Fin n) (Fin n) ℝ) :=
      smul_right_injective _ hτ.ne' heq
    have hconj : Matrix.diagonal (fun k => c k ^ (1 - 2 * a)) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      calc Matrix.diagonal (fun k => c k ^ (1 - 2 * a))
          = (Qᵀ * Q) * Matrix.diagonal (fun k => c k ^ (1 - 2 * a)) * (Qᵀ * Q) := by
              rw [hQ2, Matrix.one_mul, Matrix.mul_one]
        _ = Qᵀ * orthDiag Q (fun k => c k ^ (1 - 2 * a)) * Q := by
              unfold orthDiag; simp only [Matrix.mul_assoc]
        _ = Qᵀ * 1 * Q := by rw [hdiag_eq]
        _ = 1 := by rw [Matrix.mul_one, hQ2]
    have hci : c i ^ (1 - 2 * a) = 1 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hconj
      simpa using this
    have hcj : c j ^ (1 - 2 * a) = 1 := by
      have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hconj
      simpa using this
    by_contra ha_ne
    have hexp_ne : 1 - 2 * a ≠ 0 := by intro h0; apply ha_ne; linarith
    have hli : Real.log (c i) = 0 := by
      have h0 : Real.log (c i ^ (1 - 2 * a)) = 0 := by rw [hci, Real.log_one]
      rw [Real.log_rpow (hc i)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hexp_ne
    have hlj : Real.log (c j) = 0 := by
      have h0 : Real.log (c j ^ (1 - 2 * a)) = 0 := by rw [hcj, Real.log_one]
      rw [Real.log_rpow (hc j)] at h0
      exact (mul_eq_zero.mp h0).resolve_left hexp_ne
    have hci1 : c i = 1 := by
      rw [← Real.exp_log (hc i), hli, Real.exp_zero]
    have hcj1 : c j = 1 := by
      rw [← Real.exp_log (hc j), hlj, Real.exp_zero]
    exact hij (hci1.trans hcj1.symm)
  · exact hhalf

/-! ### 5. Anisotropic Shaped Weight Decay: Inverse Eigenmode Ball & Discrete Instability -/

/-- Euclidean 2-norm of a finite real vector `‖v‖₂ = √(v · v)`. -/
noncomputable def vecNorm2 {m : ℕ} (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v)

lemma vecNorm2_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ vecNorm2 v := Real.sqrt_nonneg _

lemma vecNorm2_smul {m : ℕ} (c : ℝ) (v : Fin m → ℝ) :
    vecNorm2 (c • v) = |c| * vecNorm2 v := by
  unfold vecNorm2
  have h : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vecNorm2_add_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm2 (u + v) ≤ vecNorm2 u + vecNorm2 v := by
  unfold vecNorm2
  have hu : 0 ≤ dotProduct u u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hv : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hcs_sq : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hcs : dotProduct u v ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
    have hrt := Real.sqrt_le_sqrt hcs_sq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hu] at hrt
    exact (le_abs_self _).trans hrt
  have hexp : dotProduct (u + v) (u + v) =
      dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
    simp only [dotProduct, Pi.add_apply]
    have h : ∀ i : Fin m, (u i + v i) * (u i + v i) = u i * u i + 2 * (u i * v i) + v i * v i :=
      fun i => by ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : dotProduct (u + v) (u + v) ≤
      (Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    linarith
  have hnn : 0 ≤ Real.sqrt (dotProduct u u) + Real.sqrt (dotProduct v v) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩

lemma vecNorm2_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    vecNorm2 (u - v) ≤ vecNorm2 u + vecNorm2 v := by
  have hneg : vecNorm2 (-v) = vecNorm2 v := by
    simpa using vecNorm2_smul (-1 : ℝ) v
  rw [sub_eq_add_neg, ← hneg]
  exact vecNorm2_add_le u (-v)

private lemma orthDiag_mulVec_col {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d : Fin n → ℝ) (i : Fin n) :
    (orthDiag Q d).mulVec (fun j => Q j i) = d i • (fun j => Q j i) := by
  let q : Fin n → ℝ := fun j => Q j i
  have hQtq : Qᵀ.mulVec q = Pi.single i (1 : ℝ) := by
    ext k
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i) hQ2
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hDq : (Matrix.diagonal d).mulVec (Pi.single i (1 : ℝ)) = Pi.single i (d i) := by
    ext k
    by_cases hk : k = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
  have hQq : Q.mulVec (Pi.single i (d i)) = d i • q := by
    ext k
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, q, mul_comm]
  change (Q * Matrix.diagonal d * Qᵀ).mulVec q = d i • q
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtq, hDq, hQq]

private lemma col_vecNorm2_eq_one {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (i : Fin n) :
    vecNorm2 (fun j => Q j i) = 1 := by
  unfold vecNorm2
  have h : dotProduct (fun j => Q j i) (fun j => Q j i) = 1 := by
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h0
  rw [h, Real.sqrt_one]

/-- **O45 Theorem 5a (`anisotropic_shaped_wd_inverse_ball`)**:
For ANY `m, n`, orthogonal `Q ∈ O(n)` with columns `q_i`, positive weights `r_i > 0`,
`R = Q diag(r) Qᵀ`, `η > 0, lam > 0, s ≥ 0`, and shaped-WD iteration
`W (t + 1) = W t * (1 - (η * lam) • (R * R)) - (η * s) • (O t * R)` with `SpecLe (O t) 1`:
1. Exact per-eigenmode geometric envelope for every `i` with `η * lam * r_i² ≤ 1`:
   `‖(W t) q_i‖₂ ≤ (1 - ηλ r_i²)^t ‖(W 0) q_i‖₂ + (s / (λ r_i)) (1 - (1 - ηλ r_i²)^t)`;
2. Exact forward-invariant **inverse absorbing ball** per eigenmode:
   `‖(W 0 * R) q_i‖₂ ≤ s / λ → ∀ t, ‖(W t * R) q_i‖₂ ≤ s / λ`
   (i.e. `‖(W t) q_i‖₂ ≤ s / (λ r_i) ∝ c_i^{+b}`, exact inverse of coordinate-change MuonW's
   `‖(W t) q_i‖₂ ≤ (s / λ) r_i ∝ c_i^{-b}`!);
3. Global Frobenius bound: if `∀ i, ηλ r_i² ≤ 1` and `∀ i, ‖(W 0 * R) q_i‖₂ ≤ s / λ`, then
   `∀ t, frobInner (W t * R) (W t * R) ≤ n * (s / λ)²`. -/
theorem anisotropic_shaped_wd_inverse_ball {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W O : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam s : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hr : ∀ i, 0 < r i) (hη : 0 < η) (hlam : 0 < lam) (hs : 0 ≤ s)
    (hO : ∀ t, SpecLe (O t) 1)
    (hstep : ∀ t, W (t + 1) =
      W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)) - (η * s) • (O t * orthDiag Q r)) :
    let R := orthDiag Q r
    let q : Fin n → (Fin n → ℝ) := fun i j => Q j i
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) ∧
    (∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam) ∧
    ((∀ i : Fin n, η * lam * r i ^ 2 ≤ 1) →
      (∀ i : Fin n, vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam) →
      ∀ t : ℕ, frobInner (W t * R) (W t * R) ≤ (n : ℝ) * (s / lam) ^ 2) := by
  intro R q
  have hRq : ∀ i : Fin n, R.mulVec (q i) = r i • q i := fun i => orthDiag_mulVec_col hQ2 r i
  have hR2 : R * R = orthDiag Q (fun i => r i ^ 2) := by
    dsimp only [R]
    rw [orthDiag_mul hQ2]
    congr 1; funext i; exact (sq (r i)).symm
  have hWR_norm : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin n),
      vecNorm2 ((A * R).mulVec (q i)) = r i * vecNorm2 (A.mulVec (q i)) := fun A i => by
    rw [← Matrix.mulVec_mulVec, hRq i, Matrix.mulVec_smul, vecNorm2_smul, abs_of_pos (hr i)]
  have hO_bound : ∀ t i, vecNorm2 ((O t).mulVec (q i)) ≤ 1 := fun t i => by
    have hsp := (hO t).2 (q i)
    have hq1 : dotProduct (q i) (q i) = 1 := by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hQ2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using h0
    rw [hq1, one_pow, mul_one] at hsp
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using hsp⟩
  have hstep_vec : ∀ t i,
      (W (t + 1)).mulVec (q i) =
        (1 - η * lam * r i ^ 2) • ((W t).mulVec (q i)) -
        (η * s * r i) • ((O t).mulVec (q i)) := fun t i => by
    rw [hstep t, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hR2,
      orthDiag_mulVec_col hQ2 (fun j => r j ^ 2) i, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hRq i,
      Matrix.mulVec_smul, smul_smul, smul_smul]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have henv : ∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 → ∀ t : ℕ,
      vecNorm2 ((W t).mulVec (q i)) ≤
        (1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
        (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t) := by
    intro i hstab t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [hstep_vec t i]
        have htri := vecNorm2_sub_le
          ((1 - η * lam * r i ^ 2) • ((W t).mulVec (q i)))
          ((η * s * r i) • ((O t).mulVec (q i)))
        have hηsr_nn : 0 ≤ η * s * r i := mul_nonneg (mul_nonneg hη.le hs) (hr i).le
        rw [vecNorm2_smul, vecNorm2_smul,
          abs_of_nonneg (by linarith : 0 ≤ 1 - η * lam * r i ^ 2),
          abs_of_nonneg hηsr_nn] at htri
        have h1 : (1 - η * lam * r i ^ 2) * vecNorm2 ((W t).mulVec (q i)) ≤
            (1 - η * lam * r i ^ 2) *
              ((1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
              (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
        have h2 : η * s * r i * vecNorm2 ((O t).mulVec (q i)) ≤ η * s * r i := by
          simpa using mul_le_mul_of_nonneg_left (hO_bound t i) hηsr_nn
        have halg : (1 - η * lam * r i ^ 2) *
              ((1 - η * lam * r i ^ 2) ^ t * vecNorm2 ((W 0).mulVec (q i)) +
              (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ t)) + η * s * r i =
            (1 - η * lam * r i ^ 2) ^ (t + 1) * vecNorm2 ((W 0).mulVec (q i)) +
            (s / (lam * r i)) * (1 - (1 - η * lam * r i ^ 2) ^ (t + 1)) := by
          have hr_ne : r i ≠ 0 := (hr i).ne'
          have hlam_ne : lam ≠ 0 := hlam.ne'
          field_simp [hlam_ne, hr_ne]; ring
        linarith
  have hinv : ∀ i : Fin n, η * lam * r i ^ 2 ≤ 1 →
      vecNorm2 ((W 0 * R).mulVec (q i)) ≤ s / lam →
      ∀ t : ℕ, vecNorm2 ((W t * R).mulVec (q i)) ≤ s / lam := by
    intro i hstab h0 t
    rw [hWR_norm] at h0 ⊢
    have h0' : vecNorm2 ((W 0).mulVec (q i)) ≤ s / (lam * r i) := by
      have hrp := hr i
      rw [le_div_iff₀ (mul_pos hlam hrp)]
      have h0'' : r i * vecNorm2 ((W 0).mulVec (q i)) * lam ≤ s := (le_div_iff₀ hlam).mp h0
      linarith
    have ht := henv i hstab t
    have hpow_nn : 0 ≤ (1 - η * lam * r i ^ 2) ^ t := pow_nonneg (by linarith) t
    have hbound : vecNorm2 ((W t).mulVec (q i)) ≤ s / (lam * r i) := by
      have hmul := mul_le_mul_of_nonneg_left h0' hpow_nn
      linarith
    have hrp := hr i
    have hmul' := mul_le_mul_of_nonneg_left hbound hrp.le
    calc r i * vecNorm2 ((W t).mulVec (q i))
        ≤ r i * (s / (lam * r i)) := hmul'
      _ = s / lam := by field_simp [hlam.ne', hrp.ne']
  refine ⟨henv, hinv, ?_⟩
  intro hstab_all h0_all t
  -- Frobenius norm squared equals sum over orthonormal columns `q i`
  have hfrob_eq : frobInner (W t * R) (W t * R) =
      ∑ i : Fin n, vecNorm2 ((W t * R).mulVec (q i)) ^ 2 := by
    set A : Matrix (Fin m) (Fin n) ℝ := W t * R
    unfold frobInner
    have htr : Matrix.trace (Aᵀ * A) = Matrix.trace (Qᵀ * (Aᵀ * A) * Q) :=
      (trace_orth_conj hQ1).symm
    rw [htr]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnn : 0 ≤ dotProduct (A.mulVec (q i)) (A.mulVec (q i)) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    rw [vecNorm2, Real.sq_sqrt hnn]
    have hcol : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        (Qᵀ * M * Q) i i = dotProduct (q i) (M.mulVec (q i)) := fun M => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, q]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcol (Aᵀ * A), ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose]
  rw [hfrob_eq]
  have hle : ∑ i : Fin n, vecNorm2 ((W t * R).mulVec (q i)) ^ 2 ≤
      ∑ _i : Fin n, (s / lam) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbi := hinv i (hstab_all i) (h0_all i) t
    exact pow_le_pow_left₀ (vecNorm2_nonneg _) hbi 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle

/-- **O45 Theorem 5b (`anisotropic_shaped_wd_divergence`)**:
When `O t = 0` and an eigenmode satisfies `η * lam * r_i² > 2`, shaped weight decay
`W (t + 1) = W t * (1 - (η * lam) • (R * R))` flips sign every step and diverges geometrically:
`‖(W t) q_i‖₂ = |1 - ηλ r_i²|^t ‖(W 0) q_i‖₂` with `1 < |1 - ηλ r_i²|`! -/
theorem anisotropic_shaped_wd_divergence {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2) :
    let q : Fin n → ℝ := fun j => Q j i
    1 < |1 - η * lam * r i ^ 2| ∧
    ∀ t : ℕ,
      (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) ∧
      vecNorm2 ((W t).mulVec q) = |1 - η * lam * r i ^ 2| ^ t * vecNorm2 ((W 0).mulVec q) := by
  intro q
  have hgt : 1 < |1 - η * lam * r i ^ 2| := by
    rw [abs_of_neg (by linarith)]; linarith
  have hR2 : orthDiag Q r * orthDiag Q r = orthDiag Q (fun j => r j ^ 2) := by
    rw [orthDiag_mul hQ2]; congr 1; funext j; exact (sq (r j)).symm
  have hvec : ∀ t : ℕ, (W t).mulVec q = (1 - η * lam * r i ^ 2) ^ t • ((W 0).mulVec q) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        rw [hstep t, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
          Matrix.smul_mulVec, hR2, orthDiag_mulVec_col hQ2 (fun j => r j ^ 2) i,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, ih]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
        ring
  refine ⟨hgt, fun t => ⟨hvec t, ?_⟩⟩
  rw [hvec t, vecNorm2_smul, abs_pow]

/-- **O45 Theorem 5c (`anisotropic_shaped_wd_tendsto_atTop`)**:
Whenever the initial eigenmode projection is nonzero (`(W 0).mulVec q ≠ 0`) and
`2 < η * lam * r i ^ 2`, the homogeneous shaped-WD norm literally diverges to `+∞` (`Tendsto atTop`). -/
theorem anisotropic_shaped_wd_tendsto_atTop {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (W : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {η lam : ℝ} (hQ2 : Qᵀ * Q = 1)
    (hstep : ∀ t, W (t + 1) = W t * (1 - (η * lam) • (orthDiag Q r * orthDiag Q r)))
    (i : Fin n) (hdiv : 2 < η * lam * r i ^ 2)
    (hinit : (W 0).mulVec (fun j => Q j i) ≠ 0) :
    Filter.Tendsto (fun t : ℕ => vecNorm2 ((W t).mulVec (fun j => Q j i)))
      Filter.atTop Filter.atTop := by
  have hmain := anisotropic_shaped_wd_divergence Q r W hQ2 hstep i hdiv
  have hnorm_pos : 0 < vecNorm2 ((W 0).mulVec (fun j => Q j i)) := by
    unfold vecNorm2
    apply Real.sqrt_pos.mpr
    have hex : ∃ k : Fin m, (W 0).mulVec (fun j => Q j i) k ≠ 0 := by
      by_contra h; push_neg at h; apply hinit; ext k; exact h k
    rcases hex with ⟨k0, hk0⟩
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
      ⟨k0, Finset.mem_univ _, mul_self_pos.mpr hk0⟩
  have hpow : Filter.Tendsto (fun t : ℕ => |1 - η * lam * r i ^ 2| ^ t)
      Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hmain.1
  have hmul := Filter.Tendsto.atTop_mul_const hnorm_pos hpow
  refine Filter.Tendsto.congr (fun t => (hmain.2 t).2.symm) hmul

/-- **O45 Theorem 5d (`shaped_wd_operator_norm_exceeds_one_witness`)**:
Explicit `1×2` counterexample showing that shaped weight decay `X_{t+1} = X_t (I - A) - O_t A`
does NOT preserve the inverse operator-norm unit ball `‖X_t‖_op ≤ 1`:
for `A = diag(1, 1/2)`, `X₀ = (0, 0)`, unit-norm compact-polar rows `O₀ = (0, -1)` and
`O₁ = (-1, 0)`, we get `X₂ = (1, 1/4)` with `‖X₂‖₂² = 17/16 > 1`! -/
theorem shaped_wd_operator_norm_exceeds_one_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, -1]
    let O₁ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := 0
    let X₁ := X₀ * (1 - A) - O₀ * A
    let X₂ := X₁ * (1 - A) - O₁ * A
    SpecLe O₀ 1 ∧ SpecLe O₁ 1 ∧
    X₂ = !![1, (1 / 4 : ℝ)] ∧
    frobInner X₂ X₂ = 17 / 16 ∧ (1 : ℝ) < frobInner X₂ X₂ := by
  intro A O₀ O₁ X₀ X₁ X₂
  have hO0 : SpecLe O₀ 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    simp only [O₀, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    nlinarith [sq_nonneg (v 0)]
  have hO1 : SpecLe O₁ 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    simp only [O₁, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
    nlinarith [sq_nonneg (v 1)]
  have hX1 : X₁ = !![0, (1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [X₁, X₀, O₀, A, Matrix.vecMul_diagonal]
  have hX2 : X₂ = !![1, (1 / 4 : ℝ)] := by
    have h1A : (1 : Matrix (Fin 2) (Fin 2) ℝ) - A = Matrix.diagonal ![0, (1 / 2 : ℝ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [A]; try norm_num)
    dsimp only [X₂]; rw [hX1, h1A]
    ext i j; fin_cases i; fin_cases j <;>
      (simp [O₁, A, Matrix.vecMul_diagonal]; try norm_num)
  have hfrob : frobInner X₂ X₂ = 17 / 16 := by
    rw [hX2]
    unfold frobInner
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  exact ⟨hO0, hO1, hX2, hfrob, by rw [hfrob]; norm_num⟩

/-- **O45 Theorem 5e (`shaped_wd_stationary_variance_cancellation`)**:
For centered i.i.d. forcing with second moment `v ≥ 0` and `0 < η * lam * r² < 2`, the stationary
variance of shaped weight decay `w_{t+1} = (1 - ηλ r²) w_t - η s r o_t` satisfies exact `r²`
cancellation: `η² s² r² v / (1 - (1 - ηλ r²)²) = η s² v / (lam * (2 - ηλ r²))`! -/
theorem shaped_wd_stationary_variance_cancellation {η lam r s v : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r) (hstab : η * lam * r ^ 2 < 2) :
    (η ^ 2 * s ^ 2 * r ^ 2 * v) / (1 - (1 - η * lam * r ^ 2) ^ 2) =
      (η * s ^ 2 * v) / (lam * (2 - η * lam * r ^ 2)) := by
  have hfac : 1 - (1 - η * lam * r ^ 2) ^ 2 = (η * lam * r ^ 2) * (2 - η * lam * r ^ 2) := by ring
  rw [hfac]
  have h2 : 2 - η * lam * r ^ 2 ≠ 0 := by linarith
  field_simp [hη.ne', hlam.ne', hr.ne', h2]

/-! ### 5b. Referee-Upgraded Arbitrary-Dimensional Flagship Theorems -/

/-- **O45 Theorem 5f (`asymmetric_polar_weighted_monotonicity`)**:
For ANY dimensions `m, n`, ANY orthogonal `Q ∈ O(n)`, ANY positive `d_a, d_b > 0`
(`H = Q diag(d_a) Qᵀ`, `R = Q diag(d_b) Qᵀ`, `T⁻¹ = H R⁻¹ = Q diag(d_a / d_b) Qᵀ`), and ANY
`IsRectPolar (M₁ * H) P₁ S₁`, `IsRectPolar (M₂ * H) P₂ S₂`:
the asymmetric polar operator `M ↦ P_M R` IS **globally monotone in the weighted Hilbert inner
product `⟨·, ·⟩_{T⁻¹}`**:
`0 ≤ frobInner (M₁ - M₂) ((P₁ * R - P₂ * R) * T⁻¹)`! -/
theorem asymmetric_polar_weighted_monotonicity {m n : ℕ}
    (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (Q S₁ S₂ : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hdb : ∀ i, 0 < d_b i)
    (hpol₁ : IsRectPolar (M₁ * orthDiag Q d_a) P₁ S₁)
    (hpol₂ : IsRectPolar (M₂ * orthDiag Q d_a) P₂ S₂) :
    let R := orthDiag Q d_b
    let Tinv := orthDiag Q (fun i => d_a i / d_b i)
    0 ≤ frobInner (M₁ - M₂) ((P₁ * R - P₂ * R) * Tinv) := by
  intro R Tinv
  set H := orthDiag Q d_a
  have hRT : R * Tinv = H := by
    dsimp only [R, Tinv, H]
    rw [orthDiag_mul hQ2]
    congr 1; funext i
    exact mul_div_cancel₀ (d_a i) (hdb i).ne'
  have hsimp : (P₁ * R - P₂ * R) * Tinv = (P₁ - P₂) * H := by
    calc (P₁ * R - P₂ * R) * Tinv
        = ((P₁ - P₂) * R) * Tinv := by rw [← Matrix.sub_mul]
      _ = (P₁ - P₂) * (R * Tinv) := by rw [Matrix.mul_assoc]
      _ = (P₁ - P₂) * H := by rw [hRT]
  rw [hsimp]
  have hshift : frobInner (M₁ - M₂) ((P₁ - P₂) * H) =
      frobInner ((M₁ - M₂) * H) (P₁ - P₂) := by
    unfold frobInner
    have hHT : Hᵀ = H := orthDiag_transpose Q d_a
    calc Matrix.trace ((M₁ - M₂)ᵀ * ((P₁ - P₂) * H))
        = Matrix.trace (((M₁ - M₂)ᵀ * (P₁ - P₂)) * H) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (H * ((M₁ - M₂)ᵀ * (P₁ - P₂))) := Matrix.trace_mul_comm _ H
      _ = Matrix.trace ((Hᵀ * (M₁ - M₂)ᵀ) * (P₁ - P₂)) := by rw [hHT, Matrix.mul_assoc]
      _ = Matrix.trace (((M₁ - M₂) * H)ᵀ * (P₁ - P₂)) := by rw [Matrix.transpose_mul]
  rw [hshift, Matrix.sub_mul]
  have hexp : frobInner (M₁ * H - M₂ * H) (P₁ - P₂) =
      (frobInner (M₁ * H) P₁ - frobInner (M₁ * H) P₂) +
      (frobInner (M₂ * H) P₂ - frobInner (M₂ * H) P₁) := by
    unfold frobInner
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
    ring
  rw [hexp]
  have h1 := rect_polar_vonNeumann_duality hpol₁
  have h2 := rect_polar_vonNeumann_duality hpol₂
  have hle1 : frobInner (M₁ * H) P₂ ≤ frobInner (M₁ * H) P₁ := by
    rw [h1.1]; exact h1.2.1 P₂ hpol₂.spec_le_one
  have hle2 : frobInner (M₂ * H) P₁ ≤ frobInner (M₂ * H) P₂ := by
    rw [h2.1]; exact h2.2.1 P₁ hpol₁.spec_le_one
  linarith

private lemma specLe_outer_unit {m n : ℕ} (w : Fin m → ℝ) (z : Fin n → ℝ)
    (hw : dotProduct w w = 1) (hz : dotProduct z z = 1) :
    SpecLe (Matrix.of fun i j => w i * z j) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have hmul : (Matrix.of fun i j => w i * z j).mulVec v = (dotProduct z v) • w := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, hw, mul_one, one_pow, one_mul]
  have hcs : (dotProduct z v) ^ 2 ≤ dotProduct z z * dotProduct v v := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z v
  rw [hz, one_mul] at hcs
  nlinarith

private lemma isRectPolar_outer_rank1 {m n : ℕ} (w : Fin m → ℝ) (z : Fin n → ℝ) {t : ℝ}
    (hw : dotProduct w w = 1) (hz : dotProduct z z = 1) (ht : 0 ≤ t) :
    let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => w i * z j
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => t * (z i * z j)
    IsRectPolar (Matrix.of fun i j => t * (w i * z j)) P S := by
  intro P S
  refine ⟨specLe_outer_unit w z hw hz, ?_, ?_, ?_⟩
  · refine ⟨by ext i j; simp only [S, Matrix.transpose_apply, Matrix.of_apply]; ring, fun v => ?_⟩
    have hmul : S.mulVec v = (t * dotProduct z v) • z := by
      ext i
      simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hsq : 0 ≤ dotProduct z v * dotProduct v z := by
      rw [dotProduct_comm v z]; exact mul_self_nonneg _
    nlinarith
  · ext i j
    simp only [Matrix.mul_apply, P, S, Matrix.of_apply]
    calc t * (w i * z j) = t * (w i * z j) * dotProduct z z := by rw [hz, mul_one]
      _ = ∑ k : Fin n, w i * z k * (t * (z k * z j)) := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, S, Matrix.of_apply]
    have hptp : ∀ a b : Fin n, (∑ k : Fin m, w k * z a * (w k * z b)) = z a * z b := fun a b => by
      calc ∑ k : Fin m, w k * z a * (w k * z b)
          = dotProduct w w * (z a * z b) := by
              simp only [dotProduct, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = z a * z b := by rw [hw, one_mul]
    simp_rw [hptp]
    calc ∑ x : Fin n, z i * z x * (t * (z x * z j))
        = t * (z i * z j) * dotProduct z z := by
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = t * (z i * z j) := by rw [hz, mul_one]

/-- **O45 Theorem 5g (`asymmetric_polar_frob_monotone_iff`)**:
**Arbitrary-Dimensional Frobenius Monotonicity Dichotomy (No Jacobians!)**:
For ANY dimensions `m ≥ 1, n ≥ 1`, ANY orthogonal `Q ∈ O(n)`, and ANY positive eigenvalues
`d_a, d_b > 0` (`H = Q diag(d_a) Qᵀ`, `R = Q diag(d_b) Qᵀ`, ratio `t_i = d_b i / d_a i`):
1. **Sufficiency (`T = α I`)**: If `∃ α > 0, ∀ i, d_b i / d_a i = α`, then for ALL
   `IsRectPolar (M₁ * H) P₁ S₁` and `IsRectPolar (M₂ * H) P₂ S₂`,
   `0 ≤ frobInner (M₁ - M₂) (P₁ * R - P₂ * R)`;
2. **Necessity (non-scalar `T`)**: If `∃ i₀ j₀, d_b i₀ / d_a i₀ ≠ d_b j₀ / d_a j₀`, then there
   exist rank-1 matrices `M₁, M₂ : Matrix (Fin m) (Fin n) ℝ` and exact polar decompositions
   `IsRectPolar (M₁ * H) P₁ S₁`, `IsRectPolar (M₂ * H) P₂ S₂` such that
   **`frobInner (M₁ - M₂) (P₁ * R - P₂ * R) < 0`**! -/
theorem asymmetric_polar_frob_monotone_iff {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let R := orthDiag Q d_b
    ((∃ α : ℝ, 0 < α ∧ ∀ i, d_b i / d_a i = α) →
      ∀ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ → IsRectPolar (M₂ * H) P₂ S₂ →
        0 ≤ frobInner (M₁ - M₂) (P₁ * R - P₂ * R)) ∧
    ((∃ i₀ j₀ : Fin n, d_b i₀ / d_a i₀ ≠ d_b j₀ / d_a j₀) →
      ∃ (M₁ M₂ P₁ P₂ : Matrix (Fin m) (Fin n) ℝ) (S₁ S₂ : Matrix (Fin n) (Fin n) ℝ),
        IsRectPolar (M₁ * H) P₁ S₁ ∧ IsRectPolar (M₂ * H) P₂ S₂ ∧
        frobInner (M₁ - M₂) (P₁ * R - P₂ * R) < 0) := by
  intro H R
  constructor
  · rintro ⟨α, hα, hratio⟩ M₁ M₂ P₁ P₂ S₁ S₂ hpol₁ hpol₂
    have hwm := asymmetric_polar_weighted_monotonicity M₁ M₂ P₁ P₂ Q S₁ S₂ d_a d_b hQ2 hdb hpol₁ hpol₂
    have hTinv : orthDiag Q (fun i => d_a i / d_b i) = α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have hfun : (fun i => d_a i / d_b i) = fun _ => α⁻¹ := by
        funext i
        have h := hratio i
        rw [← h, inv_div]
      rw [hfun, orthDiag]
      have hd : Matrix.diagonal (fun _ : Fin n => α⁻¹) = α⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ1]
    dsimp only at hwm
    rw [hTinv, Matrix.mul_smul, Matrix.mul_one] at hwm
    have hsc : frobInner (M₁ - M₂) (α⁻¹ • (P₁ * R - P₂ * R)) =
        α⁻¹ * frobInner (M₁ - M₂) (P₁ * R - P₂ * R) := by
      unfold frobInner; simp [Matrix.mul_smul, Matrix.trace_smul]
    rw [hsc] at hwm
    exact nonneg_of_mul_nonneg_right hwm (inv_pos.mpr hα)
  · rintro ⟨i₀, j₀, hne⟩
    have hij_ne : i₀ ≠ j₀ := by intro h; exact hne (by rw [h])
    set t_ratio : Fin n → ℝ := fun i => d_b i / d_a i
    set T := orthDiag Q t_ratio
    set Hinv := orthDiag Q (fun i => (d_a i)⁻¹)
    have hHHinv : Hinv * H = 1 := by
      dsimp only [Hinv, H]
      rw [orthDiag_mul hQ2]
      have h1 : (fun i => (d_a i)⁻¹ * d_a i) = fun _ => (1 : ℝ) := by
        funext i; exact inv_mul_cancel₀ (hda i).ne'
      rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
    have hT_symm : Tᵀ = T := orthDiag_transpose Q t_ratio
    let q : Fin n → (Fin n → ℝ) := fun i k => Q k i
    have hq_dot : ∀ a b : Fin n, dotProduct (q a) (q b) = if a = b then 1 else 0 := fun a b => by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) hQ2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct, q] using h
    have hq_dot_self : ∀ a : Fin n, dotProduct (q a) (q a) = 1 := fun a => by
      rw [hq_dot a a, if_pos rfl]
    have hq_dot_ne : dotProduct (q i₀) (q j₀) = 0 := by
      rw [hq_dot i₀ j₀, if_neg hij_ne]
    have hTq : ∀ i : Fin n, T.mulVec (q i) = t_ratio i • q i := fun i => orthDiag_mulVec_col hQ2 t_ratio i
    set α₀ := t_ratio i₀
    set β₀ := t_ratio j₀
    have hα₀ : 0 < α₀ := div_pos (hdb i₀) (hda i₀)
    have hβ₀ : 0 < β₀ := div_pos (hdb j₀) (hda j₀)
    let c := (Real.sqrt 2)⁻¹
    let z : Fin n → ℝ := fun k => c * (q i₀ k + q j₀ k)
    have hc2 : c ^ 2 = 1 / 2 := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hz_norm : dotProduct z z = 1 := by
      have hexp : dotProduct z z = c ^ 2 * (dotProduct (q i₀) (q i₀) + 2 * dotProduct (q i₀) (q j₀) + dotProduct (q j₀) (q j₀)) := by
        simp only [dotProduct, z]
        have h : ∀ k : Fin n, c * (q i₀ k + q j₀ k) * (c * (q i₀ k + q j₀ k)) =
            c ^ 2 * (q i₀ k * q i₀ k + 2 * (q i₀ k * q j₀ k) + q j₀ k * q j₀ k) := fun k => by ring
        simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hq_dot i₀ i₀, hq_dot i₀ j₀, hq_dot j₀ j₀, if_pos rfl, if_neg hij_ne, if_pos rfl, hc2]
      ring
    have hTz_eq : T.mulVec z = fun k => c * (α₀ * q i₀ k + β₀ * q j₀ k) := by
      have hz_lin : z = c • q i₀ + c • q j₀ := by
        ext k; simp [z]; ring
      rw [hz_lin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hTq i₀, hTq j₀]
      ext k; simp [α₀, β₀]; ring
    have hTz_sq : dotProduct (T.mulVec z) (T.mulVec z) = (α₀ ^ 2 + β₀ ^ 2) / 2 := by
      rw [hTz_eq]
      have hexp : dotProduct (fun k => c * (α₀ * q i₀ k + β₀ * q j₀ k)) (fun k => c * (α₀ * q i₀ k + β₀ * q j₀ k)) =
          c ^ 2 * (α₀ ^ 2 * dotProduct (q i₀) (q i₀) + 2 * α₀ * β₀ * dotProduct (q i₀) (q j₀) +
            β₀ ^ 2 * dotProduct (q j₀) (q j₀)) := by
        simp only [dotProduct]
        have h : ∀ k : Fin n, c * (α₀ * q i₀ k + β₀ * q j₀ k) * (c * (α₀ * q i₀ k + β₀ * q j₀ k)) =
            c ^ 2 * (α₀ ^ 2 * (q i₀ k * q i₀ k) + 2 * α₀ * β₀ * (q i₀ k * q j₀ k) +
              β₀ ^ 2 * (q j₀ k * q j₀ k)) := fun k => by ring
        simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hq_dot i₀ i₀, hq_dot i₀ j₀, hq_dot j₀ j₀, if_pos rfl, if_neg hij_ne, if_pos rfl, hc2]
      ring
    have hzTz : dotProduct z (T.mulVec z) = (α₀ + β₀) / 2 := by
      rw [hTz_eq]
      have hexp : dotProduct z (fun k => c * (α₀ * q i₀ k + β₀ * q j₀ k)) =
          c ^ 2 * (α₀ * dotProduct (q i₀) (q i₀) + (α₀ + β₀) * dotProduct (q i₀) (q j₀) +
            β₀ * dotProduct (q j₀) (q j₀)) := by
        simp only [dotProduct, z]
        have h : ∀ k : Fin n, c * (q i₀ k + q j₀ k) * (c * (α₀ * q i₀ k + β₀ * q j₀ k)) =
            c ^ 2 * (α₀ * (q i₀ k * q i₀ k) + (α₀ + β₀) * (q i₀ k * q j₀ k) +
              β₀ * (q j₀ k * q j₀ k)) := fun k => by ring
        simp_rw [h, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hexp, hq_dot i₀ i₀, hq_dot i₀ j₀, hq_dot j₀ j₀, if_pos rfl, if_neg hij_ne, if_pos rfl, hc2]
      ring
    set nTz := Real.sqrt ((α₀ ^ 2 + β₀ ^ 2) / 2)
    have hnTz_pos : 0 < nTz := Real.sqrt_pos.mpr (by positivity)
    have hnTz_sq : nTz ^ 2 = (α₀ ^ 2 + β₀ ^ 2) / 2 := Real.sq_sqrt (by positivity)
    have hgap_pos : 0 < nTz - (α₀ + β₀) / 2 := by
      have hsq_lt : ((α₀ + β₀) / 2) ^ 2 < nTz ^ 2 := by
        rw [hnTz_sq]
        have hdiff : (α₀ - β₀) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        nlinarith
      nlinarith [hnTz_pos]
    let v : Fin n → ℝ := fun k => nTz⁻¹ * (T.mulVec z k)
    have hv_norm : dotProduct v v = 1 := by
      have h : dotProduct v v = nTz⁻¹ ^ 2 * dotProduct (T.mulVec z) (T.mulVec z) := by
        simp only [dotProduct, v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h, hTz_sq, inv_pow, hnTz_sq]
      exact inv_mul_cancel₀ (by positivity)
    have hvTz : dotProduct v (T.mulVec z) = nTz := by
      have h : dotProduct v (T.mulVec z) = nTz⁻¹ * dotProduct (T.mulVec z) (T.mulVec z) := by
        simp only [dotProduct, v, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h, hTz_sq, ← hnTz_sq]
      field_simp [hnTz_pos.ne']
    have hzTv : dotProduct z (T.mulVec v) = nTz := by
      calc dotProduct z (T.mulVec v)
          = dotProduct (Tᵀ.mulVec z) v := dotProduct_mulVec_transpose T z v
        _ = dotProduct v (T.mulVec z) := by rw [hT_symm, dotProduct_comm]
        _ = nTz := hvTz
    let w : Fin m → ℝ := Pi.single ⟨0, hm⟩ 1
    have hw_norm : dotProduct w w = 1 := by
      simp [dotProduct, w, Pi.single_apply]
    set B_val := nTz - dotProduct v (T.mulVec v)
    set t_param : ℝ := (|B_val| + 1) / (nTz - (α₀ + β₀) / 2)
    have ht_pos : 0 < t_param := div_pos (by positivity) hgap_pos
    let A₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => t_param * (w i * z j)
    let A₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) * (w i * v j)
    let M₁ := A₁ * Hinv
    let M₂ := A₂ * Hinv
    let P₁ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => w i * z j
    let P₂ : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => w i * v j
    let S₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => t_param * (z i * z j)
    let S₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (1 : ℝ) * (v i * v j)
    have hM1H : M₁ * H = A₁ := by
      dsimp only [M₁]; rw [Matrix.mul_assoc, hHHinv, Matrix.mul_one]
    have hM2H : M₂ * H = A₂ := by
      dsimp only [M₂]; rw [Matrix.mul_assoc, hHHinv, Matrix.mul_one]
    have hpol₁ : IsRectPolar (M₁ * H) P₁ S₁ := by
      rw [hM1H]; exact isRectPolar_outer_rank1 w z hw_norm hz_norm ht_pos.le
    have hpol₂ : IsRectPolar (M₂ * H) P₂ S₂ := by
      rw [hM2H]; exact isRectPolar_outer_rank1 w v hw_norm hv_norm (by norm_num)
    refine ⟨M₁, M₂, P₁, P₂, S₁, S₂, hpol₁, hpol₂, ?_⟩
    have hpair : frobInner (M₁ - M₂) (P₁ * R - P₂ * R) =
        frobInner (A₁ - A₂) ((P₁ - P₂) * T) := by
      have hMsub : M₁ - M₂ = (A₁ - A₂) * Hinv := by rw [Matrix.sub_mul]
      have hPsub : P₁ * R - P₂ * R = (P₁ - P₂) * R := by rw [Matrix.sub_mul]
      rw [hMsub, hPsub]
      unfold frobInner
      have hHinvT : Hinvᵀ = Hinv := orthDiag_transpose Q (fun i => (d_a i)⁻¹)
      calc Matrix.trace (((A₁ - A₂) * Hinv)ᵀ * ((P₁ - P₂) * R))
          = Matrix.trace ((Hinv * (A₁ - A₂)ᵀ) * ((P₁ - P₂) * R)) := by
              rw [Matrix.transpose_mul, hHinvT]
        _ = Matrix.trace (((A₁ - A₂)ᵀ * ((P₁ - P₂) * R)) * Hinv) := by
              rw [Matrix.mul_assoc]; exact Matrix.trace_mul_comm Hinv _
        _ = Matrix.trace ((A₁ - A₂)ᵀ * ((P₁ - P₂) * T)) := by
              have hRH : R * Hinv = T := by
                dsimp only [R, Hinv, T, t_ratio]
                rw [orthDiag_mul hQ2]
                simp only [div_eq_mul_inv]
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hRH]
    rw [hpair]
    have houter : ∀ (a b : Fin n → ℝ),
        frobInner (Matrix.of fun i j => w i * a j) ((Matrix.of fun i j => w i * b j) * T) =
          dotProduct a (T.mulVec b) := fun a b => by
      unfold frobInner
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, dotProduct, Matrix.mulVec]
      have h1 : ∀ j : Fin n,
          ∑ k : Fin m, w k * a j * ∑ l : Fin n, w k * b l * T l j =
            dotProduct w w * (a j * ∑ l : Fin n, b l * T l j) := fun j => by
        simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      simp_rw [h1, hw_norm, one_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hTlj : T l j = T j l := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j l) hT_symm
        simpa [Matrix.transpose_apply] using this
      rw [hTlj]; ring
    have hAsub : A₁ - A₂ = Matrix.of fun i j => w i * (t_param * z j - v j) := by
      ext i j; simp [A₁, A₂]; ring
    have hPsub : P₁ - P₂ = Matrix.of fun i j => w i * (z j - v j) := by
      ext i j; simp [P₁, P₂]; ring
    rw [hAsub, hPsub, houter]
    have hexp_dot : dotProduct (fun j => t_param * z j - v j) (T.mulVec (fun j => z j - v j)) =
        t_param * (dotProduct z (T.mulVec z) - dotProduct z (T.mulVec v)) +
        (dotProduct v (T.mulVec v) - dotProduct v (T.mulVec z)) := by
      have hlin : (fun j => z j - v j) = z - v := rfl
      have hlin2 : (fun j => t_param * z j - v j) = t_param • z - v := by ext j; simp
      rw [hlin, hlin2, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hexp_dot, hzTz, hzTv, hvTz]
    have hterm1 : t_param * ((α₀ + β₀) / 2 - nTz) = -(|B_val| + 1) := by
      dsimp only [t_param]
      have hneg : (α₀ + β₀) / 2 - nTz = -(nTz - (α₀ + β₀) / 2) := by ring
      have hne0 : nTz - (α₀ + β₀) / 2 ≠ 0 := hgap_pos.ne'
      rw [hneg, mul_neg, div_mul_cancel₀ _ hne0]
    have hterm2 : dotProduct v (T.mulVec v) - nTz = -B_val := by dsimp only [B_val]; ring
    rw [hterm1, hterm2]
    linarith [neg_le_abs B_val]

/-- **O45 Theorem 5h (`asymmetric_polar_kantorovich_alignment`)**:
**Sharp Kantorovich Alignment Sandwich (Arbitrary Dimensions & Ranks)**:
For ANY `m, n`, orthogonal `Q ∈ O(n)`, positive `d_a, d_b > 0` with `0 < ℓ ≤ d_b i / d_a i ≤ u`,
`H = Q diag(d_a) Qᵀ`, `R = Q diag(d_b) Qᵀ`, `IsRectPolar (M * H) P S`, and
`IsRectPolar (M * R) P_R S_R`:
`(2 * √(ℓ * u) / (ℓ + u)) * tr(S_R) ≤ ⟨M, P * R⟩_F ≤ tr(S_R)`! -/
theorem asymmetric_polar_kantorovich_alignment {m n : ℕ}
    (M P P_R : Matrix (Fin m) (Fin n) ℝ) (Q S S_R : Matrix (Fin n) (Fin n) ℝ)
    (d_a d_b : Fin n → ℝ) {ℓ u : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i)
    (hℓ : 0 < ℓ) (hbound : ∀ i, ℓ ≤ d_b i / d_a i ∧ d_b i / d_a i ≤ u)
    (hpol : IsRectPolar (M * orthDiag Q d_a) P S)
    (hpolR : IsRectPolar (M * orthDiag Q d_b) P_R S_R) :
    let R := orthDiag Q d_b
    (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R ≤ frobInner M (P * R) ∧
    frobInner M (P * R) ≤ Matrix.trace S_R := by
  intro R
  set H := orthDiag Q d_a
  set t_ratio : Fin n → ℝ := fun i => d_b i / d_a i
  set T := orthDiag Q t_ratio
  have hRT : H * T = R := by
    dsimp only [H, T, R, t_ratio]
    rw [orthDiag_mul hQ2]
    congr 1; funext i; exact mul_div_cancel₀ (d_b i) (hda i).ne'
  have hub : frobInner M (P * R) ≤ Matrix.trace S_R := by
    have hshift : frobInner M (P * R) = frobInner (M * R) P := by
      unfold frobInner
      have hRTs : Rᵀ = R := orthDiag_transpose Q d_b
      calc Matrix.trace (Mᵀ * (P * R))
          = Matrix.trace (R * (Mᵀ * P)) := by rw [← Matrix.mul_assoc]; exact Matrix.trace_mul_comm _ R
        _ = Matrix.trace ((Rᵀ * Mᵀ) * P) := by rw [hRTs, Matrix.mul_assoc]
        _ = Matrix.trace ((M * R)ᵀ * P) := by rw [Matrix.transpose_mul]
    rw [hshift]
    exact (rect_polar_vonNeumann_duality hpolR).2.1 P hpol.spec_le_one
  refine ⟨?_, hub⟩
  by_cases hn : n = 0
  · subst hn
    have htr0 : Matrix.trace S_R = 0 := by simp [Matrix.trace]
    have hf0 : frobInner M (P * R) = 0 := by unfold frobInner; simp [Matrix.trace]
    rw [htr0, hf0, mul_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hu_ge : ℓ ≤ u := (hbound ⟨0, hn_pos⟩).1.trans (hbound ⟨0, hn_pos⟩).2
  have hlu_pos : 0 < ℓ + u := by linarith
  rcases real_symm_spectral hpol.psd.1 with ⟨V, σ, _hV1, hV2, hSspec⟩
  have hσ_nn : ∀ k : Fin n, 0 ≤ σ k := fun k => by
    let vk : Fin n → ℝ := fun j => V j k
    have hvk_eig : S.mulVec vk = σ k • vk := by
      have hSV : S * V = V * Matrix.diagonal σ := by
        calc S * V = (V * Matrix.diagonal σ * Vᵀ) * V := by rw [hSspec]
          _ = V * Matrix.diagonal σ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal σ := by rw [hV2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j k) hSV
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, vk, Matrix.diagonal, mul_comm] using h
    have hvk_norm : dotProduct vk vk = 1 := by
      have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k k) hV2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, vk] using h
    have hpsd := hpol.psd.2 vk
    rw [hvk_eig, dotProduct_smul, smul_eq_mul, hvk_norm, mul_one] at hpsd
    exact hpsd
  have hMR_eq : M * R = P * S * T := by
    calc M * R = M * (H * T) := by rw [hRT]
      _ = (M * H) * T := by rw [Matrix.mul_assoc]
      _ = P * S * T := by rw [hpol.eq_mul]
  let v : Fin n → (Fin n → ℝ) := fun k j => V j k
  have hv_norm : ∀ k : Fin n, dotProduct (v k) (v k) = 1 := fun k => by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k k) hV2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
  have htr_TS : frobInner M (P * R) = ∑ k : Fin n, σ k * dotProduct (v k) (T.mulVec (v k)) := by
    have h1 := (asymmetric_polar_universal_descent M P Q S d_a d_b hQ1 hQ2 hda hdb hpol).1
    have h2 : ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i = Matrix.trace (T * S) := by
      calc ∑ i : Fin n, (d_b i / d_a i) * (Qᵀ * S * Q) i i
          = Matrix.trace (Matrix.diagonal t_ratio * (Qᵀ * S * Q)) := by
              simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, t_ratio]
        _ = Matrix.trace (Q * (Matrix.diagonal t_ratio * (Qᵀ * S))) := by
              have hrot := Matrix.trace_mul_comm Q (Matrix.diagonal t_ratio * (Qᵀ * S))
              simpa [Matrix.mul_assoc] using hrot.symm
        _ = Matrix.trace (T * S) := by
              unfold T orthDiag; simp only [Matrix.mul_assoc]
    rw [h1, h2, hSspec]
    have h3 : Matrix.trace (T * (V * Matrix.diagonal σ * Vᵀ)) =
        Matrix.trace (Matrix.diagonal σ * (Vᵀ * T * V)) := by
      calc Matrix.trace (T * (V * Matrix.diagonal σ * Vᵀ))
          = Matrix.trace ((T * V * Matrix.diagonal σ) * Vᵀ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Vᵀ * (T * V * Matrix.diagonal σ)) := Matrix.trace_mul_comm _ Vᵀ
        _ = Matrix.trace ((Vᵀ * T * V) * Matrix.diagonal σ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal σ * (Vᵀ * T * V)) := Matrix.trace_mul_comm _ _
    rw [h3]
    have hdiag_tr : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
        Matrix.trace (Matrix.diagonal σ * M) = ∑ k : Fin n, σ k * M k k := fun M => by
      simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [hdiag_tr]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have htr_SR_le : Matrix.trace S_R ≤ ∑ k : Fin n, σ k * vecNorm2 (T.mulVec (v k)) := by
    rw [← (rect_polar_vonNeumann_duality hpolR).1, hMR_eq, hSspec]
    have hdecomp : frobInner (P * (V * Matrix.diagonal σ * Vᵀ) * T) P_R =
        ∑ k : Fin n, σ k * dotProduct (P.mulVec (v k)) (P_R.mulVec (T.mulVec (v k))) := by
      unfold frobInner
      have hT_symm : Tᵀ = T := orthDiag_transpose Q t_ratio
      have htr_eq : Matrix.trace ((P * (V * Matrix.diagonal σ * Vᵀ) * T)ᵀ * P_R) =
          Matrix.trace (Matrix.diagonal σ * (Vᵀ * (Pᵀ * P_R * T) * V)) := by
        have h1 : (P * (V * Matrix.diagonal σ * Vᵀ) * T)ᵀ * P_R =
            T * V * Matrix.diagonal σ * Vᵀ * Pᵀ * P_R := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            hT_symm, Matrix.mul_assoc]
        rw [h1]
        calc Matrix.trace (T * V * Matrix.diagonal σ * Vᵀ * Pᵀ * P_R)
            = Matrix.trace ((T * V) * (Matrix.diagonal σ * (Vᵀ * Pᵀ * P_R))) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((Matrix.diagonal σ * (Vᵀ * Pᵀ * P_R)) * (T * V)) :=
                Matrix.trace_mul_comm _ _
          _ = Matrix.trace (Matrix.diagonal σ * (Vᵀ * (Pᵀ * P_R * T) * V)) := by
                simp only [Matrix.mul_assoc]
      rw [htr_eq]
      have hdiag_tr : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
          Matrix.trace (Matrix.diagonal σ * M) = ∑ k : Fin n, σ k * M k k := fun M => by
        simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      rw [hdiag_tr]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hstep : ∀ (B : Matrix (Fin n) (Fin n) ℝ),
          (Vᵀ * B * V) k k = dotProduct (v k) (B.mulVec (v k)) := fun B => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hstep (Pᵀ * P_R * T), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_transpose, Matrix.transpose_transpose]
    rw [hdecomp]
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hσ_nn k)
    set a := P.mulVec (v k)
    set b := P_R.mulVec (T.mulVec (v k))
    have hcs_sq : (dotProduct a b) ^ 2 ≤ dotProduct a a * dotProduct b b := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have ha_le : dotProduct a a ≤ 1 := by
      have h := hpol.spec_le_one.2 (v k)
      rw [hv_norm k, one_pow, mul_one] at h; exact h
    have hb_le : dotProduct b b ≤ dotProduct (T.mulVec (v k)) (T.mulVec (v k)) := by
      have h := hpolR.spec_le_one.2 (T.mulVec (v k))
      rw [one_pow, one_mul] at h; exact h
    have hprod_le : (dotProduct a b) ^ 2 ≤ vecNorm2 (T.mulVec (v k)) ^ 2 := by
      have hnn_b : 0 ≤ dotProduct b b := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hnn_t : 0 ≤ dotProduct (T.mulVec (v k)) (T.mulVec (v k)) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      rw [vecNorm2, Real.sq_sqrt hnn_t]
      nlinarith
    have habs := abs_le_of_sq_le_sq hprod_le (vecNorm2_nonneg _)
    exact (le_abs_self _).trans habs
  have hkant : ∀ k : Fin n,
      (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * vecNorm2 (T.mulVec (v k)) ≤
        dotProduct (v k) (T.mulVec (v k)) := fun k => by
    let w := Qᵀ.mulVec (v k)
    have hw_norm : dotProduct w w = 1 := by
      have h : dotProduct w w = dotProduct (v k) ((Q * Qᵀ).mulVec (v k)) := by
        dsimp only [w]
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose, Matrix.transpose_transpose,
          dotProduct_comm]
      rw [h, hQ1, Matrix.one_mulVec, hv_norm k]
    have hT_quad : dotProduct (v k) (T.mulVec (v k)) = ∑ i : Fin n, t_ratio i * w i ^ 2 := by
      have h : dotProduct (v k) (T.mulVec (v k)) = dotProduct w ((Matrix.diagonal t_ratio).mulVec w) := by
        dsimp only [T, orthDiag, w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← dotProduct_mulVec_transpose]
      rw [h]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hT_sq : dotProduct (T.mulVec (v k)) (T.mulVec (v k)) = ∑ i : Fin n, t_ratio i ^ 2 * w i ^ 2 := by
      have hT2 : Tᵀ * T = orthDiag Q (fun i => t_ratio i ^ 2) := by
        rw [orthDiag_transpose]
        dsimp only [T]
        rw [orthDiag_mul hQ2]
        congr 1; funext i; exact (sq (t_ratio i)).symm
      have h : dotProduct (T.mulVec (v k)) (T.mulVec (v k)) =
          dotProduct (v k) ((Tᵀ * T).mulVec (v k)) := by
        calc dotProduct (T.mulVec (v k)) (T.mulVec (v k))
            = dotProduct (Tᵀ.mulVec (T.mulVec (v k))) (v k) :=
                dotProduct_mulVec_transpose T (T.mulVec (v k)) (v k)
          _ = dotProduct (v k) ((Tᵀ * T).mulVec (v k)) := by
                rw [dotProduct_comm, Matrix.mulVec_mulVec]
      rw [h, hT2]
      have h2 : dotProduct (v k) ((orthDiag Q (fun i => t_ratio i ^ 2)).mulVec (v k)) =
          dotProduct w ((Matrix.diagonal (fun i => t_ratio i ^ 2)).mulVec w) := by
        dsimp only [orthDiag, w]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← dotProduct_mulVec_transpose]
      rw [h2]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hquad_ineq : dotProduct (T.mulVec (v k)) (T.mulVec (v k)) + ℓ * u ≤
        (ℓ + u) * dotProduct (v k) (T.mulVec (v k)) := by
      rw [hT_sq, hT_quad]
      have h1 : ℓ * u = ∑ i : Fin n, (ℓ * u) * w i ^ 2 := by
        have hws : ∑ i : Fin n, w i ^ 2 = 1 := by
          simpa [dotProduct, sq] using hw_norm
        rw [← Finset.mul_sum, hws, mul_one]
      rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hb := hbound i
      have hfac : (t_ratio i - ℓ) * (u - t_ratio i) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg (w i)]
    have hamgm : 2 * Real.sqrt (ℓ * u) * vecNorm2 (T.mulVec (v k)) ≤
        ℓ * u + dotProduct (T.mulVec (v k)) (T.mulVec (v k)) := by
      have hnn : 0 ≤ dotProduct (T.mulVec (v k)) (T.mulVec (v k)) :=
        Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hsq : 0 ≤ (Real.sqrt (ℓ * u) - vecNorm2 (T.mulVec (v k))) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt (ℓ * u) ^ 2 = ℓ * u := Real.sq_sqrt (mul_nonneg hℓ.le (hℓ.le.trans hu_ge))
      have h2 : vecNorm2 (T.mulVec (v k)) ^ 2 = dotProduct (T.mulVec (v k)) (T.mulVec (v k)) :=
        Real.sq_sqrt hnn
      nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hlu_pos]
    linarith
  have hcoeff_nn : 0 ≤ 2 * Real.sqrt (ℓ * u) / (ℓ + u) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hlu_pos.le
  calc (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R
      ≤ (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * ∑ k : Fin n, σ k * vecNorm2 (T.mulVec (v k)) :=
          mul_le_mul_of_nonneg_left htr_SR_le hcoeff_nn
    _ = ∑ k : Fin n, σ k * ((2 * Real.sqrt (ℓ * u) / (ℓ + u)) * vecNorm2 (T.mulVec (v k))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k : Fin n, σ k * dotProduct (v k) (T.mulVec (v k)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hkant k) (hσ_nn k)
    _ = frobInner M (P * R) := htr_TS.symm

/-- **O45 Theorem 5i (`deterministic_asymmetric_polar_conjugacy`)**:
On the deterministic quadratic `G = E C` (`C = Q diag(c) Qᵀ`), setting `Y_t = E_t C^b` conjugates
asymmetric polar descent `E_{t+1} = E_t - η P_t C^{-b}` (`IsRectPolar (E_t C^{1-a}) P_t S_t`)
EXACTLY to ordinary polar descent `Y_{t+1} = Y_t - η P_t` on `Y_t C^{1-a-b}` for ALL `m, n`! -/
theorem deterministic_asymmetric_polar_conjugacy {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (E P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {η a b : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : ∀ t, IsRectPolar (E t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, E (t + 1) = E t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Y : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => E t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Y (t + 1) = Y t - η • P t) ∧
    (∀ t, IsRectPolar (Y t * orthDiag Q (fun i => c i ^ (1 - a - b))) (P t) (S t)) := by
  intro Y
  have hcb_inv : orthDiag Q (fun i => c i ^ (-b)) * orthDiag Q (fun i => c i ^ b) = 1 := by
    rw [orthDiag_mul hQ2]
    have h1 : (fun i => c i ^ (-b) * c i ^ b) = fun _ => (1 : ℝ) := by
      funext i; rw [← Real.rpow_add (hc i), neg_add_cancel, Real.rpow_zero]
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hcexp : orthDiag Q (fun i => c i ^ b) * orthDiag Q (fun i => c i ^ (1 - a - b)) =
      orthDiag Q (fun i => c i ^ (1 - a)) := by
    rw [orthDiag_mul hQ2]
    congr 1; funext i
    rw [← Real.rpow_add (hc i)]
    congr 1; ring
  constructor
  · intro t
    dsimp only [Y]
    rw [hstep t, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hcb_inv, Matrix.mul_one]
  · intro t
    dsimp only [Y]
    rw [Matrix.mul_assoc, hcexp]
    exact hpol t

/-- **O45 Theorem 6b (`ordinary_muon_breaks_general_balance_2x2`)**:
Honest scope contrast with `E07.muon_polar_preserves_balance`: ordinary, unpreconditioned Muon
already breaks general two-layer balance at **first order** `O(η)` away from scalar-orthogonal
factors! At balanced `W₁ = W₂ = S = diag(2, 1)` and `U = !![0, 1; -1, 0]`, both polar factors
equal `U`, yet `imbalance (S + η U) (S + η U) = !![0, -2η; -2η, 0] ≠ 0` for all `η ≠ 0`! -/
theorem ordinary_muon_breaks_general_balance_2x2 {η : ℝ} :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, (1 : ℝ)]
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let W₁' := S + η • U
    let W₂' := S + η • U
    imbalance S S = 0 ∧
    IsPolarDecomp (horizStep1 S U) U (Matrix.diagonal ![1, (2 : ℝ)]) ∧
    IsPolarDecomp (horizStep2 S U) U S ∧
    imbalance W₁' W₂' = !![0, -(2 * η); -(2 * η), 0] ∧
    (η ≠ 0 → imbalance W₁' W₂' ≠ 0) := by
  intro S U W₁' W₂'
  have hU1 : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hspd : ∀ a b : ℝ, 0 < a → 0 < b → IsSPD (Matrix.diagonal ![a, b]) := fun a b ha hb => by
    refine ⟨Matrix.diagonal_transpose _, fun v hv => ?_⟩
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push_neg at h; apply hv; ext k; fin_cases k <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have himb0 : imbalance S S = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [imbalance, S]
  have hpol1 : IsPolarDecomp (horizStep1 S U) U (Matrix.diagonal ![1, (2 : ℝ)]) := by
    refine ⟨hU1, hU2, hspd 1 2 (by norm_num) (by norm_num), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [horizStep1, S, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hpol2 : IsPolarDecomp (horizStep2 S U) U S := by
    refine ⟨hU1, hU2, hspd 2 1 (by norm_num) (by norm_num), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [horizStep2, S, U, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : W₁' = !![2, η; -η, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W₁', S, U]
  have himb1 : imbalance W₁' W₂' = !![0, -(2 * η); -(2 * η), 0] := by
    have hW2 : W₂' = W₁' := rfl
    rw [hW2, hW]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [imbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one]; ring)
  refine ⟨himb0, hpol1, hpol2, himb1, ?_⟩
  intro hη heq
  rw [himb1] at heq
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
  simp at h01
  exact hη h01

/-! ### 6. One-Sided Right-Preconditioning Breaks Two-Layer Balance (Contrasting `E07`) -/

/-- **O45 Theorem 6 (`one_sided_right_precond_breaks_balance_2x2`)**:
Contrasting `E07.muon_polar_preserves_balance` (where standard Muon preserves `imbalance = 0` to
ALL orders in `η, λ`), even a **matched (`a = b`)** one-sided right-preconditioned polar step on
balanced `W₁ = W₂ = I₂` with orthogonal costate `U = !![0, 1; -1, 0]` and `R = diag(r₁, r₂)`
(`r₁ > 0, r₂ > 0`) yields exact nonzero imbalance
`imbalance W₁' W₂' = diag(-(r₁² - r₂²) η², (r₁² - r₂²) η²)` (`≠ 0` iff `r₁ ≠ r₂ ∧ η ≠ 0`)! -/
theorem one_sided_right_precond_breaks_balance_2x2 {r₁ r₂ η : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r₁, r₂]
    let W₁' := W₁ + η • (U * R)
    let W₂' := W₂ + η • (U * R)
    IsPolarDecomp (horizStep1 W₂ U * R) U R ∧
    IsPolarDecomp (horizStep2 W₁ U * R) U R ∧
    imbalance W₁ W₂ = 0 ∧
    imbalance W₁' W₂' = Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] ∧
    (r₁ ≠ r₂ → η ≠ 0 → imbalance W₁' W₂' ≠ 0) := by
  intro W₁ W₂ U R W₁' W₂'
  have hU1 : U * Uᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hU2 : Uᵀ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_spd : IsSPD R := by
    refine ⟨Matrix.diagonal_transpose _, fun v hv => ?_⟩
    simp only [dotProduct, R, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push_neg at h
      apply hv; ext k; fin_cases k <;> [exact h.1; exact h.2]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1)]
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (v 0)]
  have hpol1 : IsPolarDecomp (horizStep1 W₂ U * R) U R := by
    refine ⟨hU1, hU2, hR_spd, ?_⟩
    simp [horizStep1, W₂]
  have hpol2 : IsPolarDecomp (horizStep2 W₁ U * R) U R := by
    refine ⟨hU1, hU2, hR_spd, ?_⟩
    simp [horizStep2, W₁]
  have himb0 : imbalance W₁ W₂ = 0 := by
    simp [imbalance, W₁, W₂]
  have hUR : U * R = !![0, r₂; -r₁, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, R, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_mat : W₁' = !![1, η * r₂; -(η * r₁), 1] := by
    dsimp only [W₁']
    rw [hUR]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W₁]
  have hW2_eq : W₂' = W₁' := rfl
  have himb1 : imbalance W₁' W₂' =
      Matrix.diagonal ![-(r₁ ^ 2 - r₂ ^ 2) * η ^ 2, (r₁ ^ 2 - r₂ ^ 2) * η ^ 2] := by
    rw [hW2_eq, hW_mat]
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [imbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        ite_true, ite_false, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       ring)
  refine ⟨hpol1, hpol2, himb0, himb1, ?_⟩
  intro hne hη heq
  rw [himb1] at heq
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply, Matrix.cons_val_zero] at h00
  have hdiff : r₁ ^ 2 - r₂ ^ 2 ≠ 0 := by
    intro h0
    have : (r₁ - r₂) * (r₁ + r₂) = 0 := by linarith
    rcases mul_eq_zero.mp this with hsub | hadd
    · exact hne (sub_eq_zero.mp hsub)
    · linarith
  exact mul_ne_zero (neg_ne_zero.mpr hdiff) (pow_ne_zero 2 hη) h00

/-- **O45 Theorem 5d (`asymmetric_polar_kantorovich_sharp_witness`)**:
**Exact Sharpness Attainment of the Kantorovich Alignment Factor for ALL `m ≥ 1, n ≥ 2`**:
For any orthogonal `Q ∈ O(n)`, `d_a, d_b > 0`, and distinct modes `i_lo ≠ i_hi` with
`t_lo = d_b i_lo / d_a i_lo = ℓ`, `t_hi = d_b i_hi / d_a i_hi = u` (`0 < ℓ ≤ u`), the rank-1
extremizer `M = (w zᵀ) H⁻¹` where `w = e_0 ∈ ℝ^m` and
`z = √(u / (ℓ + u)) Q e_{i_lo} + √(ℓ / (ℓ + u)) Q e_{i_hi}` satisfies:
1. `IsRectPolar (M * H) P S` with `P = w zᵀ`, `S = z zᵀ`;
2. `IsRectPolar (M * R) P_R S_R` with `S_R.trace = √(ℓ * u)`;
3. **Exact equality**: `frobInner M (P * R) = (2 * √(ℓ * u) / (ℓ + u)) * S_R.trace`! -/
theorem asymmetric_polar_kantorovich_sharp_witness {m n : ℕ} (hm : 0 < m)
    (Q : Matrix (Fin n) (Fin n) ℝ) (d_a d_b : Fin n → ℝ)
    {i_lo i_hi : Fin n} (hne : i_lo ≠ i_hi)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hda : ∀ i, 0 < d_a i) (hdb : ∀ i, 0 < d_b i) :
    let H := orthDiag Q d_a
    let Hinv := orthDiag Q (fun i => (d_a i)⁻¹)
    let R := orthDiag Q d_b
    let ℓ := d_b i_lo / d_a i_lo
    let u := d_b i_hi / d_a i_hi
    let c_lo := Real.sqrt (u / (ℓ + u))
    let c_hi := Real.sqrt (ℓ / (ℓ + u))
    let z : Fin n → ℝ := fun k => c_lo * Q k i_lo + c_hi * Q k i_hi
    let w : Fin m → ℝ := fun i => if i = ⟨0, hm⟩ then 1 else 0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j) * Hinv
    let P : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * z j)
    let S : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => z i * z j)
    let Tz : Fin n → ℝ := fun k => (c_lo * ℓ) * Q k i_lo + (c_hi * u) * Q k i_hi
    let ρ := Real.sqrt (ℓ * u)
    let P_R : Matrix (Fin m) (Fin n) ℝ := Matrix.of (fun i j => w i * (Tz j / ρ))
    let S_R : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i j => Tz i * Tz j / ρ)
    IsRectPolar (M * H) P S ∧
    IsRectPolar (M * R) P_R S_R ∧
    Matrix.trace S_R = ρ ∧
    frobInner M (P * R) = (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R := by
  intro H Hinv R ℓ u c_lo c_hi z w M P S Tz ρ P_R S_R
  have hℓ : 0 < ℓ := div_pos (hdb i_lo) (hda i_lo)
  have hu : 0 < u := div_pos (hdb i_hi) (hda i_hi)
  have hℓu_pos : 0 < ℓ + u := by linarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (mul_pos hℓ hu)
  have hρ_sq : ρ ^ 2 = ℓ * u := Real.sq_sqrt (mul_pos hℓ hu).le
  have hq_dot : ∀ a b : Fin n, dotProduct (fun k => Q k a) (fun k => Q k b) = if a = b then 1 else 0 := by
    intro a b
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X a b) hQ2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h
  have hq_lo_lo : dotProduct (fun k => Q k i_lo) (fun k => Q k i_lo) = 1 := by simp [hq_dot]
  have hq_hi_hi : dotProduct (fun k => Q k i_hi) (fun k => Q k i_hi) = 1 := by simp [hq_dot]
  have hq_lo_hi : dotProduct (fun k => Q k i_lo) (fun k => Q k i_hi) = 0 := by simp [hq_dot, hne]
  have hq_hi_lo : dotProduct (fun k => Q k i_hi) (fun k => Q k i_lo) = 0 := by simp [hq_dot, hne.symm]
  have hc_lo2 : c_lo ^ 2 = u / (ℓ + u) := Real.sq_sqrt (div_pos hu hℓu_pos).le
  have hc_hi2 : c_hi ^ 2 = ℓ / (ℓ + u) := Real.sq_sqrt (div_pos hℓ hℓu_pos).le
  have hz_norm : dotProduct z z = 1 := by
    have h1 : dotProduct z z = c_lo ^ 2 * dotProduct (fun k => Q k i_lo) (fun k => Q k i_lo) +
        2 * c_lo * c_hi * dotProduct (fun k => Q k i_lo) (fun k => Q k i_hi) +
        c_hi ^ 2 * dotProduct (fun k => Q k i_hi) (fun k => Q k i_hi) := by
      simp only [dotProduct, z, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hq_lo_lo, hq_lo_hi, hq_hi_hi, hc_lo2, hc_hi2]
    field_simp [hℓu_pos.ne']; ring
  have hTz_norm : dotProduct Tz Tz = ℓ * u := by
    have h1 : dotProduct Tz Tz = (c_lo * ℓ) ^ 2 * dotProduct (fun k => Q k i_lo) (fun k => Q k i_lo) +
        2 * (c_lo * ℓ) * (c_hi * u) * dotProduct (fun k => Q k i_lo) (fun k => Q k i_hi) +
        (c_hi * u) ^ 2 * dotProduct (fun k => Q k i_hi) (fun k => Q k i_hi) := by
      simp only [dotProduct, Tz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hq_lo_lo, hq_lo_hi, hq_hi_hi, mul_pow, mul_pow, hc_lo2, hc_hi2]
    field_simp [hℓu_pos.ne']; ring
  have hz_Tz : dotProduct z Tz = 2 * ℓ * u / (ℓ + u) := by
    have h1 : dotProduct z Tz = c_lo ^ 2 * ℓ * dotProduct (fun k => Q k i_lo) (fun k => Q k i_lo) +
        (c_lo * c_hi * u + c_hi * c_lo * ℓ) * dotProduct (fun k => Q k i_lo) (fun k => Q k i_hi) +
        c_hi ^ 2 * u * dotProduct (fun k => Q k i_hi) (fun k => Q k i_hi) := by
      simp only [dotProduct, z, Tz, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hq_lo_lo, hq_lo_hi, hq_hi_hi, hc_lo2, hc_hi2]
    field_simp [hℓu_pos.ne']; ring
  have hw_norm : dotProduct w w = 1 := by
    simp only [dotProduct, w]
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hHinvH : Hinv * H = 1 := by
    dsimp only [Hinv, H]; rw [orthDiag_mul hQ2]
    have h1 : (fun i => (d_a i)⁻¹ * d_a i) = fun _ => (1 : ℝ) := by
      funext i; exact inv_mul_cancel₀ (hda i).ne'
    rw [h1, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hQ1]
  have hHinvR : Hinv * R = orthDiag Q (fun i => d_b i / d_a i) := by
    dsimp only [Hinv, R]; rw [orthDiag_mul hQ2]
    congr 1; funext i; rw [div_eq_mul_inv, mul_comm]
  have hTmul_z : ∀ j : Fin n, (P * (Hinv * R)) ⟨0, hm⟩ j = Tz j := by
    intro j
    rw [hHinvR]
    have hDentry : ∀ k : Fin n, (orthDiag Q (fun i => d_b i / d_a i)) k j =
        ∑ r : Fin n, Q k r * (d_b r / d_a r) * Q j r := fun k => by
      dsimp only [orthDiag]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [Matrix.mul_apply, P, Matrix.of_apply, w, ite_true, one_mul]
    simp_rw [hDentry, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcol_z : ∀ r : Fin n, ∑ k : Fin n, z k * (Q k r * (d_b r / d_a r) * Q j r) =
        (c_lo * (if r = i_lo then 1 else 0) + c_hi * (if r = i_hi then 1 else 0)) *
          ((d_b r / d_a r) * Q j r) := fun r => by
      have hsplit : ∑ k : Fin n, z k * (Q k r * (d_b r / d_a r) * Q j r) =
          (c_lo * dotProduct (fun k => Q k r) (fun k => Q k i_lo) +
           c_hi * dotProduct (fun k => Q k r) (fun k => Q k i_hi)) * ((d_b r / d_a r) * Q j r) := by
        simp only [dotProduct, z, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hq_dot r i_lo, hq_dot r i_hi]
    simp_rw [hcol_z]
    rw [show (∑ r : Fin n, (c_lo * (if r = i_lo then 1 else 0) + c_hi * (if r = i_hi then 1 else 0)) *
        ((d_b r / d_a r) * Q j r)) =
        (∑ r : Fin n, if r = i_lo then c_lo * (d_b r / d_a r) * Q j r else 0) +
        (∑ r : Fin n, if r = i_hi then c_hi * (d_b r / d_a r) * Q j r else 0) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Tz, ℓ, u]
  have hMR_eq : M * R = Matrix.of (fun i j => w i * Tz j) := by
    ext i j
    dsimp only [M]
    rw [Matrix.mul_assoc]
    by_cases hi : i = ⟨0, hm⟩
    · subst hi
      have h := hTmul_z j
      simpa [P, w] using h
    · simp only [Matrix.mul_apply, Matrix.of_apply, w, hi, ite_false, zero_mul, Finset.sum_const_zero]
  have hrank1_pol : ∀ (uvec : Fin n → ℝ) (r : ℝ), 0 < r → dotProduct uvec uvec = r ^ 2 →
      IsRectPolar (Matrix.of (fun i j => w i * uvec j))
        (Matrix.of (fun i j => w i * (uvec j / r)))
        (Matrix.of (fun i j => uvec i * uvec j / r)) := by
    intro uvec r hr hu2
    refine ⟨⟨by norm_num, fun v => ?_⟩, ⟨?_, fun v => ?_⟩, ?_, ?_⟩
    · have hmv : (Matrix.of (fun i j => w i * (uvec j / r))).mulVec v =
          (dotProduct uvec v / r) • w := by
        ext i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmv, show dotProduct ((dotProduct uvec v / r) • w) ((dotProduct uvec v / r) • w) =
          (dotProduct uvec v / r) ^ 2 * dotProduct w w by
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring, hw_norm, mul_one, one_pow, one_mul]
      have hcs : (dotProduct uvec v) ^ 2 ≤ dotProduct uvec uvec * dotProduct v v := by
        simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ uvec v
      rw [hu2] at hcs
      rw [div_pow, div_le_iff₀ (pow_pos hr 2)]
      nlinarith
    · ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; ring
    · have hq : dotProduct v ((Matrix.of (fun i j => uvec i * uvec j / r)).mulVec v) =
          (dotProduct uvec v) ^ 2 / r := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq, Finset.mul_sum, Finset.sum_mul,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hq]; positivity
    · ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      have h1 : ∑ k : Fin n, w i * (uvec k / r) * (uvec k * uvec j / r) =
          w i * uvec j * (dotProduct uvec uvec / r ^ 2) := by
        simp only [dotProduct, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hu2, div_self (pow_ne_zero 2 hr.ne'), mul_one]
    · ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      have h1 : ∑ k : Fin n, (∑ a : Fin m, w a * (uvec i / r) * (w a * (uvec k / r))) *
            (uvec k * uvec j / r) =
          (dotProduct w w) * (dotProduct uvec uvec / r ^ 2) * (uvec i * uvec j / r) := by
        have hinner : ∀ k : Fin n, ∑ a : Fin m, w a * (uvec i / r) * (w a * (uvec k / r)) =
            dotProduct w w * (uvec i / r) * (uvec k / r) := fun k => by
          simp only [dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        simp_rw [hinner, hw_norm, one_mul]
        have hrhs : (dotProduct uvec uvec / r ^ 2) * (uvec i * uvec j / r) =
            ∑ k : Fin n, (uvec i / r) * (uvec k / r) * (uvec k * uvec j / r) := by
          simp only [dotProduct, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
        exact hrhs.symm
      rw [h1, hw_norm, hu2, div_self (pow_ne_zero 2 hr.ne'), one_mul, one_mul]
  have hpol_MH : IsRectPolar (M * H) P S := by
    have hMH : M * H = P := by dsimp only [M, P]; rw [Matrix.mul_assoc, hHinvH, Matrix.mul_one]
    rw [hMH]
    have h := hrank1_pol z 1 one_pos (by rw [one_pow]; exact hz_norm)
    have hP1 : Matrix.of (fun i j => w i * (z j / 1)) = P := by
      ext i j; dsimp only [P]; simp only [Matrix.of_apply, div_one]
    have hS1 : Matrix.of (fun i j => z i * z j / 1) = S := by
      ext i j; dsimp only [S]; simp only [Matrix.of_apply, div_one]
    rwa [hP1, hS1] at h
  have hpol_MR : IsRectPolar (M * R) P_R S_R := by
    rw [hMR_eq]
    exact hrank1_pol Tz ρ hρ_pos (by rw [hρ_sq, hTz_norm])
  have htr_SR : Matrix.trace S_R = ρ := by
    simp only [Matrix.trace, Matrix.diag, S_R, Matrix.of_apply, ← Finset.sum_div]
    change dotProduct Tz Tz / ρ = ρ
    rw [hTz_norm, ← hρ_sq, sq, mul_div_cancel_right₀ _ hρ_pos.ne']
  have halign : frobInner M (P * R) = (2 * Real.sqrt (ℓ * u) / (ℓ + u)) * Matrix.trace S_R := by
    have hinner : frobInner M (P * R) = frobInner (M * R) P := by
      unfold frobInner
      have hRT : Rᵀ = R := orthDiag_transpose Q _
      calc Matrix.trace (Mᵀ * (P * R)) = Matrix.trace ((Mᵀ * P) * R) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (R * (Mᵀ * P)) := Matrix.trace_mul_comm _ R
        _ = Matrix.trace ((Rᵀ * Mᵀ) * P) := by rw [hRT, Matrix.mul_assoc]
        _ = Matrix.trace ((M * R)ᵀ * P) := by rw [← Matrix.transpose_mul]
    rw [hinner, hMR_eq]
    have hval : frobInner (Matrix.of (fun i j => w i * Tz j)) P = dotProduct z Tz := by
      unfold frobInner
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, P,
        Matrix.of_apply]
      have h1 : ∑ j : Fin n, ∑ i : Fin m, w i * Tz j * (w i * z j) =
          dotProduct w w * dotProduct z Tz := by
        calc ∑ j : Fin n, ∑ i : Fin m, w i * Tz j * (w i * z j)
            = ∑ j : Fin n, (∑ i : Fin m, w i * w i) * (z j * Tz j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (∑ i : Fin m, w i * w i) * ∑ j : Fin n, z j * Tz j := (Finset.mul_sum _ _ _).symm
          _ = dotProduct w w * dotProduct z Tz := rfl
      rw [h1, hw_norm, one_mul]
    rw [hval, hz_Tz, htr_SR]
    dsimp only [ρ]
    field_simp [hℓu_pos.ne']
    nlinarith [hρ_sq]
  exact ⟨hpol_MH, hpol_MR, htr_SR, halign⟩

/-- **O45 Theorem 4e (`shaped_wd_frob_ball_not_invariant_witness`)**:
**Refutation of Unconditional Frobenius-Ball Invariance Under Shaped Weight Decay**:
Even when initialization satisfies `‖X₀‖_F² ≤ n = 2` (without per-eigenmode initialization),
a single unit-operator-norm step breaks the Frobenius ball: for `A = diag(1, 1/4)`,
`X₀ = !![0, √2]`, `O₀ = !![-1, 0]` (`SpecLe O₀ 1`), `X₁ = X₀ (I - A) - O₀ A^{1/2}` has
`‖X₀‖_F² = 2` yet `‖X₁‖_F² = 17/8 > 2`! The true forward-invariant set is the product of
per-eigenmode balls `‖(W_t R) q_i‖₂ ≤ s/λ`, strictly contained inside the Frobenius ball. -/
theorem shaped_wd_frob_ball_not_invariant_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 4]
    let As : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), 1 / 2]
    let X₀ : Matrix (Fin 1) (Fin 2) ℝ := !![0, Real.sqrt 2]
    let O₀ : Matrix (Fin 1) (Fin 2) ℝ := !![-1, 0]
    let X₁ := X₀ * (1 - A) - O₀ * As
    As * As = A ∧
    SpecLe O₀ 1 ∧
    frobInner X₀ X₀ = 2 ∧
    frobInner X₁ X₁ = 17 / 8 ∧
    (2 : ℝ) < frobInner X₁ X₁ := by
  intro A As X₀ O₀ X₁
  have hAs : As * As = A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [As, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hO : SpecLe O₀ 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    simp only [O₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    nlinarith [sq_nonneg (v 1)]
  have hrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hX0 : frobInner X₀ X₀ = 2 := by
    unfold frobInner
    simp only [X₀, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    linarith [hrt2]
  have hX1_val : X₁ = !![1, (3 / 4 : ℝ) * Real.sqrt 2] := by
    have h1 : X₀ * (1 - A) = !![0, (3 / 4 : ℝ) * Real.sqrt 2] := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      ext i j; fin_cases i; fin_cases j
      · change X₀ 0 0 - (X₀ * A) 0 0 = 0
        rw [show (X₀ * A) 0 0 = X₀ 0 0 * (1 : ℝ) by rw [Matrix.mul_diagonal]; rfl]
        simp [X₀]
      · change X₀ 0 1 - (X₀ * A) 0 1 = (3 / 4 : ℝ) * Real.sqrt 2
        rw [show (X₀ * A) 0 1 = X₀ 0 1 * (1 / 4 : ℝ) by rw [Matrix.mul_diagonal]; rfl]
        simp only [X₀, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have h2 : O₀ * As = !![-1, 0] := by
      ext i j; fin_cases i; fin_cases j
      · change (O₀ * As) 0 0 = -1
        rw [show (O₀ * As) 0 0 = O₀ 0 0 * (1 : ℝ) by rw [Matrix.mul_diagonal]; rfl]
        simp [O₀]
      · change (O₀ * As) 0 1 = 0
        rw [show (O₀ * As) 0 1 = O₀ 0 1 * (1 / 2 : ℝ) by rw [Matrix.mul_diagonal]; rfl]
        simp [O₀]
    dsimp only [X₁]
    rw [h1, h2]
    ext i j; fin_cases i; fin_cases j <;> simp
  have hX1 : frobInner X₁ X₁ = 17 / 8 := by
    rw [hX1_val]
    unfold frobInner
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
    nlinarith [hrt2]
  exact ⟨hAs, hO, hX0, hX1, by linarith⟩

/-- **O45 Theorem 4f (`shaped_wd_martingale_variance_recursion`)**:
Exact second-moment recursion for a scalar eigenmode under exogenous martingale-difference forcing
with constant conditional second moment `v`:
`E (t + 1) = (1 - d)² E t + η² s² r² v` (`d = η λ r² ∈ (0, 2)`).
Proves exact geometric convergence `E t - E* = (1 - d)^{2t} (E 0 - E*) → 0` to
`E* = η s² v / (λ (2 - d))`, matching the leading-order `r²`-cancellation identity
`shaped_wd_stationary_variance_cancellation` (and diverging as `d ↑ 2` for `v > 0`). -/
theorem shaped_wd_martingale_variance_recursion {η lam r s v : ℝ} (E : ℕ → ℝ)
    (hη : 0 < η) (hlam : 0 < lam) (hr : 0 < r)
    (hd2 : η * lam * r ^ 2 < 2)
    (hstep : ∀ t, E (t + 1) = (1 - η * lam * r ^ 2) ^ 2 * E t + (η * s * r) ^ 2 * v) :
    let d := η * lam * r ^ 2
    let E_star := η * s ^ 2 * v / (lam * (2 - d))
    (∀ t, E t - E_star = ((1 - d) ^ 2) ^ t * (E 0 - E_star)) ∧
    Filter.Tendsto E Filter.atTop (nhds E_star) := by
  intro d E_star
  have hd_pos : 0 < d := mul_pos (mul_pos hη hlam) (sq_pos_of_pos hr)
  have h2md : 0 < 2 - d := by linarith
  have hfp : E_star = (1 - d) ^ 2 * E_star + (η * s * r) ^ 2 * v := by
    have h2md' : 2 - η * lam * r ^ 2 ≠ 0 := h2md.ne'
    dsimp only [E_star, d]
    field_simp [hlam.ne', h2md']; ring
  have hrec : ∀ t, E t - E_star = ((1 - d) ^ 2) ^ t * (E 0 - E_star) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        have h1 : E (t + 1) - E_star = (1 - d) ^ 2 * (E t - E_star) := by
          have hs := hstep t; dsimp only [d] at hfp ⊢; linarith
        rw [h1, ih, pow_succ]; ring
  refine ⟨hrec, ?_⟩
  have hq0 : 0 ≤ (1 - d) ^ 2 := sq_nonneg _
  have hq1 : (1 - d) ^ 2 < 1 := by nlinarith
  have hpow : Filter.Tendsto (fun t : ℕ => ((1 - d) ^ 2) ^ t * (E 0 - E_star))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (E 0 - E_star)
  have hadd := hpow.add_const E_star
  rw [zero_add] at hadd
  refine hadd.congr fun t => ?_
  linarith [hrec t]

/-- **O45 Theorem 6c (`two_sided_right_precond_balance_necessary_iff`)**:
**Universal Second-Order Balance Preservation Necessity for ALL `n : ℕ`**:
For symmetric `R₁, R₂ : Matrix (Fin n) (Fin n) ℝ`, the second-order balance condition at `W₁ = W₂ = I_n`
over ALL orthogonal costates `U ∈ O(n)`,
`∀ U, U * Uᵀ = 1 → Uᵀ * U = 1 → U * (R₁ * R₁) * Uᵀ = R₂ * R₂`,
holds **if and only if** `∃ c : ℝ, R₁ * R₁ = c • 1 ∧ R₂ * R₂ = c • 1`! -/
theorem two_sided_right_precond_balance_necessary_iff {n : ℕ}
    (R₁ R₂ : Matrix (Fin n) (Fin n) ℝ) :
    (∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 →
      U * (R₁ * R₁) * Uᵀ = R₂ * R₂) ↔
    ∃ c : ℝ, R₁ * R₁ = c • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      R₂ * R₂ = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro hall
    have heq12 : R₁ * R₁ = R₂ * R₂ := by
      have h := hall 1 (by simp) (by simp)
      simpa using h
    set A := R₁ * R₁
    have hconj : ∀ U : Matrix (Fin n) (Fin n) ℝ, U * Uᵀ = 1 → Uᵀ * U = 1 → U * A * Uᵀ = A := by
      intro U h1 h2; exact (hall U h1 h2).trans heq12.symm
    -- Step 1: Off-diagonal entries vanish via sign-flip diagonal orthogonal matrix `U_i`
    have hoff : ∀ i j : Fin n, i ≠ j → A i j = 0 := by
      intro i j hij
      let U : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k => if k = i then (-1 : ℝ) else 1)
      have hUT : Uᵀ = U := Matrix.diagonal_transpose _
      have hU2 : U * U = 1 := by
        dsimp only [U]; rw [Matrix.diagonal_mul_diagonal]
        have h1 : (fun k : Fin n => (if k = i then (-1 : ℝ) else 1) * (if k = i then -1 else 1)) =
            fun _ => (1 : ℝ) := by funext k; split_ifs <;> norm_num
        rw [h1, Matrix.diagonal_one]
      have hU := hconj U (by rw [hUT, hU2]) (by rw [hUT, hU2])
      have hij_eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hU
      rw [hUT] at hij_eq
      simp only [U, Matrix.diagonal_mul, Matrix.mul_diagonal, ite_true, hij.symm, ite_false,
        neg_one_mul, mul_one] at hij_eq
      linarith
    -- Step 2: All diagonal entries are equal via transposition permutation matrix `P_{ij}`
    have hdiag : ∀ i j : Fin n, A i i = A j j := by
      intro i j
      let σ : Equiv.Perm (Fin n) := Equiv.swap i j
      let U : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun r c => if σ r = c then (1 : ℝ) else 0)
      have hU1 : U * Uᵀ = 1 := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ r)]
        · simp [σ.injective.eq_iff, eq_comm]
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hU2 : Uᵀ * U = 1 := by
        ext r c
        simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (σ.symm r)]
        · simp [σ.apply_symm_apply]
        · intro k _ hk
          have : σ k ≠ r := fun h => hk (by rw [← h, σ.symm_apply_apply])
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hU := hconj U hU1 hU2
      have hii := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) hU
      simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply] at hii
      have hsum : (∑ k : Fin n, (∑ a : Fin n, (if σ i = a then (1 : ℝ) else 0) * A a k) *
            (if σ i = k then 1 else 0)) = A (σ i) (σ i) := by
        rw [Finset.sum_eq_single (σ i)]
        · rw [if_pos rfl, mul_one, Finset.sum_eq_single (σ i)]
          · simp
          · intro a _ ha; simp [Ne.symm ha]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum] at hii
      have hσi : σ i = j := Equiv.swap_apply_left i j
      rw [hσi] at hii
      exact hii.symm
    by_cases hn : 0 < n
    · refine ⟨A ⟨0, hn⟩ ⟨0, hn⟩, ?_, ?_⟩
      · ext i j
        by_cases hij : i = j
        · subst hij; simp [hdiag i ⟨0, hn⟩]
        · simp [hij, hoff i j hij]
      · rw [← heq12]; ext i j
        by_cases hij : i = j
        · subst hij; simp [hdiag i ⟨0, hn⟩]
        · simp [hij, hoff i j hij]
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      exact ⟨0, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · rintro ⟨c, h1, h2⟩ U hU1 _
    rw [h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]

/-! ### 7. Concrete Quantitative Witnesses (`o45_asymmetric_polar_and_shaped_wd_witness`) -/

/-- **O45 Theorem 7 (`o45_asymmetric_polar_and_shaped_wd_witness`)**:
1. **Exact rational non-monotonicity witness for `(a, b) = (1/2, 1/8)` at `C = diag(256, 1)`**:
   With `r_a = 1/16, r_b = 1/2`, `m₁ = (64, 3)`, `m₂ = (96, 8)`:
   `D(m₁) = (2/5, 3/5)`, `D(m₂) = (3/10, 4/5)`, and
   `⟨m₂ - m₁, D(m₂) - D(m₁)⟩ = -11 / 5 < 0`!
2. **Exact `2×2` balance breaking** at `r₁ = 2, r₂ = 1, η = 1/10`:
   `imbalance W₁' W₂' = diag(-3/100, 3/100) ≠ 0`;
3. **Exact shaped-WD divergence** at `ηλ r² = 3`: `|1 - 3| = 2 > 1` (doubling with sign flip every step!). -/
theorem o45_asymmetric_polar_and_shaped_wd_witness :
    let d1 := asymPolar2 (1 / 16) (1 / 2) 64 3
    let d2 := asymPolar2 (1 / 16) (1 / 2) 96 8
    d1 = (2 / 5, 3 / 5) ∧
    d2 = (3 / 10, 4 / 5) ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) = -11 / 5 ∧
    (96 - 64 : ℝ) * (d2.1 - d1.1) + (8 - 3 : ℝ) * (d2.2 - d1.2) < 0 ∧
    imbalance ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1]))
              ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 10 : ℝ) • (!![0, 1; -1, 0] * Matrix.diagonal ![(2 : ℝ), 1])) =
      Matrix.diagonal ![(-3 / 100 : ℝ), 3 / 100] ∧
    (1 : ℝ) < |(1 : ℝ) - 3| := by
  have hrt25 : Real.sqrt ((1 / 16 * 64 : ℝ) ^ 2 + 3 ^ 2) = 5 := by
    rw [show (1 / 16 * 64 : ℝ) ^ 2 + 3 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrt100 : Real.sqrt ((1 / 16 * 96 : ℝ) ^ 2 + 8 ^ 2) = 10 := by
    rw [show (1 / 16 * 96 : ℝ) ^ 2 + 8 ^ 2 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hd1 : asymPolar2 (1 / 16) (1 / 2) 64 3 = (2 / 5, 3 / 5) := by
    dsimp only [asymPolar2]; rw [hrt25]; norm_num
  have hd2 : asymPolar2 (1 / 16) (1 / 2) 96 8 = (3 / 10, 4 / 5) := by
    dsimp only [asymPolar2]; rw [hrt100]; norm_num
  have himb := (one_sided_right_precond_breaks_balance_2x2 (r₁ := 2) (r₂ := 1) (η := 1 / 10)
    (by norm_num) (by norm_num)).2.2.2.1
  refine ⟨hd1, hd2, ?_, ?_, ?_, by norm_num⟩
  · rw [hd1, hd2]; norm_num
  · rw [hd1, hd2]; norm_num
  · rw [himb]; ext i j; fin_cases i <;> fin_cases j <;> norm_num

end TheoryLab.NNSubRiemannian.O45AsymmetricPolar
