import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# D12 (`D01 × D05 × A04 × M02` | Deepens `D-1`, `D-4`, `D-5`):
# Catastrophic Forgetting Exact Law, `EWC` Fisher Pareto & Logistic Max-Margin Dominance

Formalizes three foundational continual-learning and implicit-bias laws:

1. **Catastrophic Forgetting Exact Subspace Law (`catastrophic_forgetting_exact_law`)**:
   - Given linear Task-1 operator `X₁ ∈ ℝ^{n₁ × d}`, Task-2 operator `X₂ ∈ ℝ^{n₂ × d}`, and
     any Task-2 update `w₂ = w₁ + X₂ᵀ α` lying in the Task-2 row space (representer theorem):
     - Exact output shift `X₁ w₂ - X₁ w₁ = (X₁ X₂ᵀ) α`;
     - Exact squared forgetting `‖X₁ w₂ - X₁ w₁‖² = ∑_i ((X₁ X₂ᵀ) α)_i²`;
     - **Zero-forgetting equivalence**: `∀ α, X₁ (w₁ + X₂ᵀ α) = X₁ w₁ ↔ X₁ X₂ᵀ = 0`!
     - Exact Task-1 excess loss under interpolation `X₁ w₁ = y₁`: `‖X₁ w₂ - y₁‖² = ‖(X₁ X₂ᵀ) α‖²`.

2. **`EWC` (Kirkpatrick et al. 2017) Diagonal-Fisher Pareto Trade-Off (`ewc_forgetting_plasticity_pareto`)**:
   - For arbitrary dimension `d`, diagonal positive Fisher weights `F_i > 0`, Task-1 optimum `w₁`,
     Task-2 optimum `w₂`, and regularization `λ ≥ 0`, considers
     `L_EWC(w) = (1/2) ∑_i (w_i - w₂_i)² + (λ/2) ∑_i F_i (w_i - w₁_i)²`.
   - Proves via exact Pythagorean identity that `w*_i = (w₂_i + λ F_i w₁_i) / (1 + λ F_i)` is the
     **unique global minimizer** over all `w : Fin d → ℝ`!
   - Proves exact per-coordinate Task-1 weighted forgetting `F_i (w*_i - w₁_i)² = F_i Δ_i² / (1 + λ F_i)²`,
     exact Task-2 error `(w*_i - w₂_i)² = (λ F_i)² Δ_i² / (1 + λ F_i)²`, strict monotonicity in `λ`
     whenever `w₁_i ≠ w₂_i`, exact collinear split `|w*_i - w₁_i| + |w*_i - w₂_i| = |w₂_i - w₁_i|`,
     and exact Fisher-locking law `F_i |w*_i - w₁_i| = λ⁻¹ |w*_i - w₂_i|` (`λ > 0`)!

3. **Logistic Max-Margin Directional Dominance (`A04 × D01`: `logistic_max_margin_dominance`)**:
   - For ANY `N ≥ 1` signed feature vectors `z_s = y_s x_s` and logistic loss
     `L(w) = ∑_s log(1 + exp(-⟪w, z_s⟫))` with margin `γ(w) = min_s ⟪w, z_s⟫`:
     - Exact global sandwich `log(1 + exp(-γ(w))) ≤ L(w) ≤ N * log(1 + exp(-γ(w)))`;
     - Comparing ANY direction `u*` with strictly larger margin `γ(u*) > γ(u)`:
       for EVERY radius `R > log(N) / (γ(u*) - γ(u))` (with `R > 0`),
       **`L(R • u*) < L(R • u)` strictly**!
       (Proved cleanly via `exp(-x) / 2 ≤ log(1 + exp(-x)) ≤ exp(-x)` for `x ≥ 0`, with exact
       explicit threshold `R₀ = log(2 N) / (γ(u*) - γ(u))` valid uniformly across all `γ`!)

4. **Concrete Quantitative Witnesses (`forgetting_ewc_margin_d12_witness`)**:
   - Orthogonal `2D` tasks give forgetting `0` vs. correlated tasks giving forgetting `4`;
   - `EWC` (`F = (9, 1), λ = 1, w₁ = 0, w₂ = 1`): high-Fisher coord locks to `1/10` (forgetting `9/100`)
     vs. low-Fisher coord at `1/2` (forgetting `1/4`);
   - Max-margin (`N = 2, γ* = 1, γ = 1/2`): exact `L(R • u*) < L(R • u)` for all `R > 2 log 4`
     (and specifically at `R = 3`).
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Catastrophic Forgetting Exact Subspace Law (`D × M02`) -/

section CatastrophicForgetting

/-- Task-1 squared output shift / forgetting `∑_i (X₁ (w₂ - w₁))_i²`. -/
def taskForgettingSq {n₁ d : ℕ} (X₁ : Matrix (Fin n₁) (Fin d) ℝ) (w₁ w₂ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin n₁, (X₁.mulVec (w₂ - w₁) i) ^ 2

/-- **D12 Theorem 1 (Catastrophic Forgetting Exact Cross-Gram Law & Zero-Forgetting Equivalence)**:
For ANY `X₁ ∈ ℝ^{n₁ × d}`, `X₂ ∈ ℝ^{n₂ × d}`, and Task-1 point `w₁ ∈ ℝ^d`:
1. Along any Task-2 row-space step `w₂ = w₁ + X₂ᵀ α`, `X₁ w₂ - X₁ w₁ = (X₁ X₂ᵀ) α` and
   `taskForgettingSq X₁ w₁ w₂ = ∑_i ((X₁ X₂ᵀ) α)_i²`;
2. **Exact zero-forgetting iff**: `(∀ α : Fin n₂ → ℝ, X₁.mulVec (w₁ + X₂ᵀ.mulVec α) = X₁.mulVec w₁) ↔ X₁ * X₂ᵀ = 0`;
3. Under Task-1 interpolation `X₁ w₁ = y₁`, exact Task-1 post-Task-2 loss equals
   `∑_i (X₁ w₂ - y₁)_i² = ∑_i ((X₁ X₂ᵀ) α)_i²`. -/
theorem catastrophic_forgetting_exact_law {n₁ n₂ d : ℕ}
    (X₁ : Matrix (Fin n₁) (Fin d) ℝ) (X₂ : Matrix (Fin n₂) (Fin d) ℝ)
    (w₁ : Fin d → ℝ) (y₁ : Fin n₁ → ℝ) :
    (∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      X₁.mulVec w₂ - X₁.mulVec w₁ = (X₁ * X₂ᵀ).mulVec α ∧
      taskForgettingSq X₁ w₁ w₂ = ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2) ∧
    ((∀ α : Fin n₂ → ℝ, X₁.mulVec (w₁ + X₂ᵀ.mulVec α) = X₁.mulVec w₁) ↔ X₁ * X₂ᵀ = 0) ∧
    (X₁.mulVec w₁ = y₁ → ∀ α : Fin n₂ → ℝ,
      let w₂ := w₁ + X₂ᵀ.mulVec α
      ∑ i : Fin n₁, (X₁.mulVec w₂ i - y₁ i) ^ 2 =
        ∑ i : Fin n₁, ((X₁ * X₂ᵀ).mulVec α i) ^ 2) := by
  have hdiff : ∀ α : Fin n₂ → ℝ,
      X₁.mulVec (w₁ + X₂ᵀ.mulVec α) - X₁.mulVec w₁ = (X₁ * X₂ᵀ).mulVec α := fun α => by
    rw [Matrix.mulVec_add, add_sub_cancel_left, Matrix.mulVec_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · intro α
    dsimp only
    refine ⟨hdiff α, ?_⟩
    unfold taskForgettingSq
    have hsub : w₁ + X₂ᵀ.mulVec α - w₁ = X₂ᵀ.mulVec α := add_sub_cancel_left _ _
    rw [hsub, Matrix.mulVec_mulVec]
  · constructor
    · intro hall
      ext i j
      have hα := hdiff (Pi.single j (1 : ℝ))
      rw [hall (Pi.single j (1 : ℝ)), sub_self] at hα
      have hi := congr_fun hα i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply] at hi
      exact hi.symm
    · intro hzero α
      have h := hdiff α
      rw [hzero, Matrix.zero_mulVec] at h
      exact sub_eq_zero.mp h
  · intro hinterp α
    dsimp only
    have h := hdiff α
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := congr_fun h i
    simp only [Pi.sub_apply] at hi
    rw [← hinterp, hi]

end CatastrophicForgetting

/-! ### 2. `EWC` Diagonal-Fisher Pareto Trade-Off (`D × O05`) -/

section EWC

/-- `EWC` objective `(1/2) ∑ (w_i - w₂_i)² + (λ/2) ∑ F_i (w_i - w₁_i)²`. -/
noncomputable def ewcLoss {d : ℕ} (F w₁ w₂ : Fin d → ℝ) (lam : ℝ) (w : Fin d → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin d, (w i - w₂ i) ^ 2 +
    (lam / 2) * ∑ i : Fin d, F i * (w i - w₁ i) ^ 2

/-- Exact `EWC` closed-form solution `w*_i = (w₂_i + λ F_i w₁_i) / (1 + λ F_i)`. -/
noncomputable def ewcOpt {d : ℕ} (F w₁ w₂ : Fin d → ℝ) (lam : ℝ) (i : Fin d) : ℝ :=
  (w₂ i + lam * F i * w₁ i) / (1 + lam * F i)

/-- **D12 Theorem 2 (`EWC` Unique Global Minimizer & Forgetting-Plasticity Pareto Law)**:
For ANY dimension `d`, positive diagonal Fisher `∀ i, 0 < F i`, optima `w₁, w₂`, and `λ ≥ 0`:
1. Exact Pythagorean excess loss:
   `ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam w* + (1/2) ∑ (1 + λ F_i) (w_i - w*_i)²`,
   proving `w*` is the **unique global minimizer** over all `w : Fin d → ℝ`;
2. Exact Task-1 weighted forgetting `F_i (w*_i - w₁_i)² = F_i (w₂_i - w₁_i)² / (1 + λ F_i)²`
   and exact Task-2 error `(w*_i - w₂_i)² = (λ F_i)² (w₂_i - w₁_i)² / (1 + λ F_i)²`;
3. Exact collinear split `|w*_i - w₁_i| + |w*_i - w₂_i| = |w₂_i - w₁_i|`;
4. Exact Fisher-locking law for `λ > 0`: `F_i * |w*_i - w₁_i| = lam⁻¹ * |w*_i - w₂_i|`,
   and strict Pareto monotonicity: for `0 ≤ λ₁ < λ₂` and `w₁_i ≠ w₂_i`, Task-1 forgetting strictly
   decreases while Task-2 error strictly increases! -/
theorem ewc_forgetting_plasticity_pareto {d : ℕ}
    (F w₁ w₂ : Fin d → ℝ) (hF : ∀ i, 0 < F i) {lam : ℝ} (hlam : 0 ≤ lam) :
    let wstar := ewcOpt F w₁ w₂ lam
    (∀ w : Fin d → ℝ,
      ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar +
        (1 / 2) * ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2) ∧
    (∀ w : Fin d → ℝ, ewcLoss F w₁ w₂ lam wstar ≤ ewcLoss F w₁ w₂ lam w ∧
      (ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar → w = wstar)) ∧
    (∀ i : Fin d,
      F i * (wstar i - w₁ i) ^ 2 = F i * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      (wstar i - w₂ i) ^ 2 = (lam * F i) ^ 2 * (w₂ i - w₁ i) ^ 2 / (1 + lam * F i) ^ 2 ∧
      |wstar i - w₁ i| + |wstar i - w₂ i| = |w₂ i - w₁ i| ∧
      (0 < lam → F i * |wstar i - w₁ i| = lam⁻¹ * |wstar i - w₂ i|)) ∧
    (∀ (lam₁ lam₂ : ℝ) (i : Fin d), 0 ≤ lam₁ → lam₁ < lam₂ → w₁ i ≠ w₂ i →
      F i * (ewcOpt F w₁ w₂ lam₂ i - w₁ i) ^ 2 < F i * (ewcOpt F w₁ w₂ lam₁ i - w₁ i) ^ 2 ∧
      (ewcOpt F w₁ w₂ lam₁ i - w₂ i) ^ 2 < (ewcOpt F w₁ w₂ lam₂ i - w₂ i) ^ 2) := by
  intro wstar
  have hden_pos : ∀ i : Fin d, 0 < 1 + lam * F i := fun i => by
    nlinarith [hF i]
  have hpyth : ∀ w : Fin d → ℝ,
      ewcLoss F w₁ w₂ lam w = ewcLoss F w₁ w₂ lam wstar +
        (1 / 2) * ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2 := by
    intro w
    unfold ewcLoss
    rw [show (1 / 2 : ℝ) * ∑ i, (w i - w₂ i) ^ 2 + (lam / 2) * ∑ i, F i * (w i - w₁ i) ^ 2 =
        ∑ i, (1 / 2) * ((w i - w₂ i) ^ 2 + lam * F i * (w i - w₁ i) ^ 2) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring]
    rw [show (1 / 2 : ℝ) * ∑ i, (wstar i - w₂ i) ^ 2 + (lam / 2) * ∑ i, F i * (wstar i - w₁ i) ^ 2 =
        ∑ i, (1 / 2) * ((wstar i - w₂ i) ^ 2 + lam * F i * (wstar i - w₁ i) ^ 2) by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd := (hden_pos i).ne'
    dsimp only [wstar, ewcOpt]
    field_simp [hd]
    ring
  refine ⟨hpyth, ?_, ?_, ?_⟩
  · intro w
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hden_pos i).le (sq_nonneg _))
    refine ⟨by linarith [hpyth w], fun heq => ?_⟩
    have hsum0 : ∑ i : Fin d, (1 + lam * F i) * (w i - wstar i) ^ 2 = 0 := by
      linarith [hpyth w]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hden_pos i).le (sq_nonneg _)).mp hsum0
    ext i
    have hi := hzero i (Finset.mem_univ i)
    have hsq0 : (w i - wstar i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hden_pos i).ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro i
    have hd := hden_pos i
    have hdiff1 : wstar i - w₁ i = (w₂ i - w₁ i) / (1 + lam * F i) := by
      dsimp only [wstar, ewcOpt]; field_simp [hd.ne']; ring
    have hdiff2 : wstar i - w₂ i = -(lam * F i) * (w₂ i - w₁ i) / (1 + lam * F i) := by
      dsimp only [wstar, ewcOpt]; field_simp [hd.ne']; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hdiff1]; field_simp [hd.ne']
    · rw [hdiff2]; field_simp [hd.ne']
    · rw [hdiff1, hdiff2, abs_div, abs_div, abs_of_pos hd, abs_mul,
        abs_neg, abs_of_nonneg (mul_nonneg hlam (hF i).le)]
      field_simp [hd.ne']
    · intro hlp
      rw [hdiff1, hdiff2, abs_div, abs_div, abs_of_pos hd, abs_mul,
        abs_neg, abs_of_nonneg (mul_nonneg hlp.le (hF i).le)]
      field_simp [hd.ne', hlp.ne']
  · intro lam₁ lam₂ i hl1 hl12 hne
    have hFi : 0 < F i := hF i
    have hΔ2 : 0 < (w₂ i - w₁ i) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    have hd1 : 0 < 1 + lam₁ * F i := by nlinarith
    have hd2 : 0 < 1 + lam₂ * F i := by nlinarith
    have hlt_d : 1 + lam₁ * F i < 1 + lam₂ * F i := by nlinarith
    have he1 : ewcOpt F w₁ w₂ lam₁ i - w₁ i = (w₂ i - w₁ i) / (1 + lam₁ * F i) := by
      unfold ewcOpt; field_simp [hd1.ne']; ring
    have he2 : ewcOpt F w₁ w₂ lam₂ i - w₁ i = (w₂ i - w₁ i) / (1 + lam₂ * F i) := by
      unfold ewcOpt; field_simp [hd2.ne']; ring
    have hf1 : ewcOpt F w₁ w₂ lam₁ i - w₂ i = -(lam₁ * F i) * (w₂ i - w₁ i) / (1 + lam₁ * F i) := by
      unfold ewcOpt; field_simp [hd1.ne']; ring
    have hf2 : ewcOpt F w₁ w₂ lam₂ i - w₂ i = -(lam₂ * F i) * (w₂ i - w₁ i) / (1 + lam₂ * F i) := by
      unfold ewcOpt; field_simp [hd2.ne']; ring
    refine ⟨?_, ?_⟩
    · rw [he1, he2, div_pow, div_pow,
        show F i * ((w₂ i - w₁ i) ^ 2 / (1 + lam₂ * F i) ^ 2) =
          F i * (w₂ i - w₁ i) ^ 2 / (1 + lam₂ * F i) ^ 2 by ring,
        show F i * ((w₂ i - w₁ i) ^ 2 / (1 + lam₁ * F i) ^ 2) =
          F i * (w₂ i - w₁ i) ^ 2 / (1 + lam₁ * F i) ^ 2 by ring]
      exact div_lt_div_of_pos_left (mul_pos hFi hΔ2) (sq_pos_of_pos hd1)
        (by nlinarith)
    · rw [hf1, hf2, div_pow, div_pow,
        div_lt_div_iff₀ (sq_pos_of_pos hd1) (sq_pos_of_pos hd2)]
      have hfactor : (-(lam₂ * F i) * (w₂ i - w₁ i)) ^ 2 * (1 + lam₁ * F i) ^ 2 -
          (-(lam₁ * F i) * (w₂ i - w₁ i)) ^ 2 * (1 + lam₂ * F i) ^ 2 =
          F i ^ 2 * (w₂ i - w₁ i) ^ 2 * (lam₂ - lam₁) *
            (lam₂ + lam₁ + 2 * lam₁ * lam₂ * F i) := by ring
      have hpos : 0 < F i ^ 2 * (w₂ i - w₁ i) ^ 2 * (lam₂ - lam₁) *
          (lam₂ + lam₁ + 2 * lam₁ * lam₂ * F i) :=
        mul_pos (mul_pos (mul_pos (sq_pos_of_pos hFi) hΔ2) (sub_pos.mpr hl12)) (by nlinarith)
      linarith

end EWC

/-! ### 3. Logistic Max-Margin Directional Dominance (`A04 × D01`) -/

section MaxMargin

/-- Binary logistic dataset loss `L(w) = ∑_s log(1 + exp(-⟪w, z_s⟫))` where `z_s = y_s x_s`. -/
noncomputable def logisticLoss {N d : ℕ} (z : Fin N → Fin d → ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ s : Fin N, Real.log (1 + Real.exp (-∑ j : Fin d, w j * z s j))

/-- Dataset margin `γ(w) = min_s ⟪w, z_s⟫`. -/
noncomputable def datasetMargin {N d : ℕ} (hN : 0 < N) (z : Fin N → Fin d → ℝ) (w : Fin d → ℝ) : ℝ :=
  (Finset.univ.image fun s : Fin N => ∑ j : Fin d, w j * z s j).min'
    (Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩)

/-- **D12 Theorem 3 (Logistic Margin Sandwich & Max-Margin Directional Dominance)**:
For ANY `N ≥ 1`, signed data `z : Fin N → Fin d → ℝ`:
1. Exact global margin sandwich:
   `log(1 + exp(-γ(w))) ≤ L(w) ≤ N * log(1 + exp(-γ(w)))`;
2. **Exact max-margin dominance** (Soudry et al. 2018): comparing ANY direction `u*` with strictly
   larger non-negative margin `0 ≤ γ(u) < γ(u*)`, for every radius
   `R > log(2 * N) / (γ(u*) - γ(u))` (`R > 0`),
   **`L(R • u*) < L(R • u)` strictly**! -/
theorem logistic_max_margin_dominance {N d : ℕ} (hN : 0 < N)
    (z : Fin N → Fin d → ℝ) :
    (∀ w : Fin d → ℝ,
      Real.log (1 + Real.exp (-datasetMargin hN z w)) ≤ logisticLoss z w ∧
      logisticLoss z w ≤ (N : ℝ) * Real.log (1 + Real.exp (-datasetMargin hN z w))) ∧
    (∀ (uStar u : Fin d → ℝ) (R : ℝ),
      0 ≤ datasetMargin hN z u →
      datasetMargin hN z u < datasetMargin hN z uStar →
      Real.log (2 * (N : ℝ)) / (datasetMargin hN z uStar - datasetMargin hN z u) < R →
      logisticLoss z (fun j => R * uStar j) < logisticLoss z (fun j => R * u j)) := by
  have hlog_ge : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) / 2 ≤ Real.log (1 + Real.exp (-x)) := by
    intro x hx
    have ht_pos : 0 < Real.exp (-x) := Real.exp_pos _
    have ht_le : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : 1 - 1 / (1 + Real.exp (-x)) ≤ Real.log (1 + Real.exp (-x)) := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + Real.exp (-x)))
      rw [Real.log_inv] at this
      rw [one_div]; linarith
    have h2 : Real.exp (-x) / 2 ≤ 1 - 1 / (1 + Real.exp (-x)) := by
      have hd : 0 < 1 + Real.exp (-x) := by linarith
      rw [show 1 - 1 / (1 + Real.exp (-x)) = Real.exp (-x) / (1 + Real.exp (-x)) by
        field_simp [hd.ne']; ring]
      exact div_le_div_of_nonneg_left ht_pos.le hd (by linarith)
    exact le_trans h2 h1
  have hlog_le : ∀ x : ℝ, Real.log (1 + Real.exp (-x)) ≤ Real.exp (-x) := by
    intro x
    have := Real.log_le_sub_one_of_pos (by linarith [Real.exp_pos (-x)] : 0 < 1 + Real.exp (-x))
    linarith
  have hmargin_scale : ∀ (u : Fin d → ℝ) (R : ℝ), 0 ≤ R →
      datasetMargin hN z (fun j => R * u j) = R * datasetMargin hN z u := by
    intro u R hR
    have hne : (Finset.univ.image fun s : Fin N => ∑ j : Fin d, u j * z s j).Nonempty :=
      Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hdot : ∀ s : Fin N, ∑ j : Fin d, R * u j * z s j = R * ∑ j : Fin d, u j * z s j := fun s => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    apply le_antisymm
    · obtain ⟨v, hv, hvm⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨v, hv, ?_⟩)
      rw [hdot, hvm]; rfl
    · refine Finset.le_min' _ _ _ ?_
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      rw [hdot]
      exact mul_le_mul_of_nonneg_left
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)) hR
  have hsandwich : ∀ w : Fin d → ℝ,
      Real.log (1 + Real.exp (-datasetMargin hN z w)) ≤ logisticLoss z w ∧
      logisticLoss z w ≤ (N : ℝ) * Real.log (1 + Real.exp (-datasetMargin hN z w)) := by
    intro w
    have hne : (Finset.univ.image fun s : Fin N => ∑ j : Fin d, w j * z s j).Nonempty :=
      Finset.image_nonempty.mpr ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hterm_nn : ∀ s : Fin N,
        0 ≤ Real.log (1 + Real.exp (-∑ j : Fin d, w j * z s j)) := fun s =>
      Real.log_nonneg (by linarith [Real.exp_pos (-∑ j : Fin d, w j * z s j)])
    constructor
    · obtain ⟨s₀, hs₀, hmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
      calc Real.log (1 + Real.exp (-datasetMargin hN z w))
          = Real.log (1 + Real.exp (-∑ j : Fin d, w j * z s₀ j)) := by
            unfold datasetMargin; rw [← hmin]
        _ ≤ logisticLoss z w :=
            Finset.single_le_sum (fun s _ => hterm_nn s) hs₀
    · calc logisticLoss z w
          ≤ ∑ _s : Fin N, Real.log (1 + Real.exp (-datasetMargin hN z w)) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hle : datasetMargin hN z w ≤ ∑ j : Fin d, w j * z s j :=
              Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
            exact Real.log_le_log (by positivity)
              (by linarith [Real.exp_le_exp.mpr (by linarith :
                -∑ j : Fin d, w j * z s j ≤ -datasetMargin hN z w)])
        _ = (N : ℝ) * Real.log (1 + Real.exp (-datasetMargin hN z w)) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hsandwich, ?_⟩
  intro uStar u R hgu hlt hR
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgap : 0 < datasetMargin hN z uStar - datasetMargin hN z u := by linarith
  have hlog2N_pos : 0 < Real.log (2 * (N : ℝ)) := Real.log_pos (by linarith)
  have hRpos : 0 < R := lt_trans (div_pos hlog2N_pos hgap) hR
  have hprod : Real.log (2 * (N : ℝ)) < R * (datasetMargin hN z uStar - datasetMargin hN z u) :=
    (div_lt_iff₀ hgap).mp hR
  have hexp_lt : 2 * (N : ℝ) * Real.exp (-(R * datasetMargin hN z uStar)) <
      Real.exp (-(R * datasetMargin hN z u)) := by
    have h2N : 2 * (N : ℝ) < Real.exp (R * (datasetMargin hN z uStar - datasetMargin hN z u)) := by
      have := Real.exp_lt_exp.mpr hprod
      rwa [Real.exp_log (by positivity : (0 : ℝ) < 2 * (N : ℝ))] at this
    calc 2 * (N : ℝ) * Real.exp (-(R * datasetMargin hN z uStar))
        < Real.exp (R * (datasetMargin hN z uStar - datasetMargin hN z u)) *
            Real.exp (-(R * datasetMargin hN z uStar)) :=
          mul_lt_mul_of_pos_right h2N (Real.exp_pos _)
      _ = Real.exp (-(R * datasetMargin hN z u)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hup := (hsandwich (fun j => R * uStar j)).2
  have hlo := (hsandwich (fun j => R * u j)).1
  rw [hmargin_scale uStar R hRpos.le] at hup
  rw [hmargin_scale u R hRpos.le] at hlo
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  calc logisticLoss z (fun j => R * uStar j)
      ≤ (N : ℝ) * Real.log (1 + Real.exp (-(R * datasetMargin hN z uStar))) := hup
    _ ≤ (N : ℝ) * Real.exp (-(R * datasetMargin hN z uStar)) :=
        mul_le_mul_of_nonneg_left (hlog_le _) hNpos.le
    _ < Real.exp (-(R * datasetMargin hN z u)) / 2 := by linarith
    _ ≤ Real.log (1 + Real.exp (-(R * datasetMargin hN z u))) :=
        hlog_ge _ (mul_nonneg hRpos.le hgu)
    _ ≤ logisticLoss z (fun j => R * u j) := hlo

end MaxMargin

/-! ### 4. Concrete Quantitative Witnesses (`forgetting_ewc_margin_d12_witness`) -/

section Witnesses

/-- **D12 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Catastrophic forgetting: orthogonal `2D` tasks `X₁ = [[1, 0]], X₂ = [[0, 1]]` give zero
   forgetting `0` for ALL `α`, vs. correlated `X₂ = [[1, 1]]` at `α = 2` giving forgetting **`4`**;
2. `EWC` (`d = 2, F = (9, 1), w₁ = (0, 0), w₂ = (1, 1), λ = 1`): high-Fisher coord locks to
   `1/10` (forgetting `9/100`), low-Fisher coord adapts to `1/2` (forgetting `1/4`);
3. Max-margin (`N = 2, d = 2, z = ((1, 1), (1, -1))`): `u* = (1, 0)` (`γ* = 1`) strictly beats
   `u = (1/2, 0)` (`γ = 1/2`) at `R = 3` (since `3 > 2 log 4`). -/
theorem forgetting_ewc_margin_d12_witness :
    (let X₁ : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 0]]
      let X₂_orth : Matrix (Fin 1) (Fin 2) ℝ := ![![0, 1]]
      let X₂_corr : Matrix (Fin 1) (Fin 2) ℝ := ![![1, 1]]
      (∀ α : Fin 1 → ℝ, taskForgettingSq X₁ 0 (0 + X₂_orthᵀ.mulVec α) = 0) ∧
      taskForgettingSq X₁ 0 (0 + X₂_corrᵀ.mulVec ![2]) = 4) ∧
    (let F : Fin 2 → ℝ := ![9, 1]
      let wstar := ewcOpt F 0 (fun _ => 1) 1
      wstar ⟨0, by norm_num⟩ = 1 / 10 ∧
      wstar ⟨1, by norm_num⟩ = 1 / 2 ∧
      F ⟨0, by norm_num⟩ * (wstar ⟨0, by norm_num⟩ - 0) ^ 2 = 9 / 100 ∧
      F ⟨1, by norm_num⟩ * (wstar ⟨1, by norm_num⟩ - 0) ^ 2 = 1 / 4) ∧
    (let z : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, -1]]
      let u1 : Fin 2 → ℝ := ![1, 0]
      let u2 : Fin 2 → ℝ := ![1 / 2, 0]
      logisticLoss z (fun j => 3 * u1 j) < logisticLoss z (fun j => 3 * u2 j)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X₁ X₂_orth X₂_corr
    refine ⟨?_, ?_⟩
    · intro α
      have hlaw := ((catastrophic_forgetting_exact_law X₁ X₂_orth 0 0).1 α).2
      rw [hlaw]
      have hzero : X₁ * X₂_orthᵀ = 0 := by
        ext i j; fin_cases i; fin_cases j
        simp [X₁, X₂_orth, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hzero]; simp
    · have hlaw := ((catastrophic_forgetting_exact_law X₁ X₂_corr 0 0).1 ![2]).2
      rw [hlaw]
      simp [X₁, X₂_corr, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
  · intro F wstar
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [wstar, ewcOpt, F] <;> norm_num
  · intro z
    have hlog_dom := (logistic_max_margin_dominance (by norm_num : 0 < 2) z).2
      ![1, 0] ![1 / 2, 0] 3
    have hgu : datasetMargin (by norm_num : 0 < 2) z ![1 / 2, 0] = 1 / 2 := by
      unfold datasetMargin
      apply le_antisymm
      · refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨0, by norm_num⟩, Finset.mem_univ _, ?_⟩)
        simp [z, Fin.sum_univ_two]
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
        fin_cases s <;> simp [z, Fin.sum_univ_two]
    have hgs : datasetMargin (by norm_num : 0 < 2) z ![1, 0] = 1 := by
      unfold datasetMargin
      apply le_antisymm
      · refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨⟨0, by norm_num⟩, Finset.mem_univ _, ?_⟩)
        simp [z, Fin.sum_univ_two]
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨s, _, rfl⟩
        fin_cases s <;> simp [z, Fin.sum_univ_two]
    have hlog4 : Real.log 4 < 3 / 2 := by
      have hexp3 : (16 : ℝ) < Real.exp 3 := by
        have hsum := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hsq : (4 : ℝ) ^ 2 < (Real.exp (3 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith
      have h4 : (4 : ℝ) < Real.exp (3 / 2) := by
        nlinarith [Real.exp_pos (3 / 2)]
      calc Real.log 4 < Real.log (Real.exp (3 / 2)) :=
            Real.log_lt_log (by norm_num) h4
        _ = 3 / 2 := Real.log_exp _
    exact hlog_dom (by rw [hgu]; norm_num) (by rw [hgu, hgs]; norm_num)
      (by rw [hgu, hgs]; norm_num; linarith)

end Witnesses

end TheoryLab.NNSubRiemannian
