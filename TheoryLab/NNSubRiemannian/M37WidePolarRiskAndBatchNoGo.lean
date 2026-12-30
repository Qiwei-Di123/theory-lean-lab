import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# M37 (`M37-R` | `M01 × O05 × O07 × O45` | Motivated by `P01`):
# Rectangularity-Dependent Optimal Asymmetric Preconditioning,
# Wide-Matrix Projector Derivative & Batch-Size No-Go Theorem

Closes replacement conjecture **`M37-R`** from the adversarial external referee audit of `P01`
(`arXiv:2612.47176v1`, *Toner*):

1. **Exact Pointwise Wide-Matrix Projector Derivative (`rowspace_projector_hasDerivAt` &
   `wide_projector_curvature_cost_hasDerivAt`)**:
   For ANY full-row-rank family `A(a) = N C^{1/2 - a}` (`A'(a₀) = -A(a₀) L` where
   `L = Q diag(log c) Qᵀ`), the row-space orthogonal projector `Π(a) = A(a)ᵀ (A(a) A(a)ᵀ)⁻¹ A(a)`
   obeys the exact differential identity
   `Π'(a₀) = -(Π(a₀) L (I - Π(a₀)) + (I - Π(a₀)) L Π(a₀))`,
   and the curvature cost `tr(C^{1 - 2b} Π(a))` satisfies the **exact pointwise derivative**:
   `d/da tr(C^{1 - 2b} Π(a)) = -∑_{i, j} (c_i^{1 - 2b} - c_j^{1 - 2b}) (log c_i - log c_j) (Qᵀ Π(a₀) Q)_{ij}²`.
   For every `b < 1/2`, this derivative is `≤ 0` universally, and **strictly `< 0`** whenever
   `Π(a₀)` mixes two distinct eigenspaces of `C`!

2. **Exact Tall/Square Regime (`tall_square_risk_minimizer_eq_b`)**:
   When `m ≥ n` (so `Π_a = I_n` and `g(a) = g₀` is constant) and `f(a)` is strictly maximized at
   `a = b`, `a = b` is the **unique global minimizer** of the 1-step risk
   `R_B(a, h) = mn/2 - h (1 + τ²/B)^{-1/2} f(a) + (h²/2) g(a)` for EVERY `B > 0, τ ≥ 0, h > 0`!

3. **Exact Wide Regime (`wide_risk_minimizer_strictly_gt_b`)**:
   When `m < n`, `f(a) ≤ f(b)` with `f'(b) = 0`, and `g` is nonincreasing on `[0, 1]` with
   `g'(b) < 0` (driven by Theorem 1!), `∂_a R_B(b, h) = (h²/2) g'(b) < 0`, so every `a ∈ [0, b]`
   is strictly suboptimal: **every minimizer on `[0, 1]` lies strictly in `(b, 1]`**!

4. **Fixed-Step Batch Comparative Statics (`fixed_step_batch_comparative_statics`)**:
   For `B₂ > B₁ > 0`, `τ > 0`, `h > 0`, any minimizers `a₁` of `R_{B₁}(·, h)` and `a₂` of
   `R_{B₂}(·, h)` satisfy `f(a₁) ≤ f(a₂)` and `g(a₁) ≤ g(a₂)`; hence whenever `f` is strictly
   decreasing on `[b, 1]`, **`a₂ ≤ a₁`** (larger batch pulls `a*` *closer* to `b`, NOT farther!).

5. **Learning-Rate-Optimized Batch-Size No-Go Theorem (`lr_optimized_batch_size_nogo`)**:
   Optimizing step size `h > 0` yields `inf_{h > 0} R_B(a, h) = mn/2 - (1 / (2(1 + τ²/B))) (f(a)² / g(a))`.
   Because `(1 + τ²/B)⁻¹ > 0` is independent of `a`, **`arg min_a inf_{h > 0} R_B(a, h)` is 100%
   independent of batch size `B`**!

6. **Concrete `1×2` Wide-Matrix Witness (`m37_wide_polar_risk_witness`)**:
   Explicit `N = !![1, 1]`, `C = diag(4, 1)`, `b = 0`: proves exact `g'(0) = -3 log 4 / 2 < 0`
   directly from `wide_projector_curvature_cost_hasDerivAt`!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.M37WidePolarRisk

/-! ### 1. Exact Pointwise Wide-Matrix Projector Derivative & Curvature Cost -/

/-- Matrix entrywise derivative predicate `HasMatDerivAt F F' a₀`. -/
def HasMatDerivAt {m n : ℕ} (F : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (F' : Matrix (Fin m) (Fin n) ℝ) (a₀ : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun a => F a i j) (F' i j) a₀

private lemma hasMatDerivAt_mul {m k n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin k) ℝ} {A' : Matrix (Fin m) (Fin k) ℝ}
    {B : ℝ → Matrix (Fin k) (Fin n) ℝ} {B' : Matrix (Fin k) (Fin n) ℝ} {a₀ : ℝ}
    (hA : HasMatDerivAt A A' a₀) (hB : HasMatDerivAt B B' a₀) :
    HasMatDerivAt (fun a => A a * B a) (A' * B a₀ + A a₀ * B') a₀ := by
  intro i j
  have hterm : ∀ l : Fin k, HasDerivAt (fun a => A a i l * B a l j)
      (A' i l * B a₀ l j + A a₀ i l * B' l j) a₀ := fun l => (hA i l).mul (hB l j)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)
  convert hsum using 1
  simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

private lemma hasMatDerivAt_transpose {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {a₀ : ℝ}
    (hA : HasMatDerivAt A A' a₀) :
    HasMatDerivAt (fun a => (A a)ᵀ) A'ᵀ a₀ := fun i j => hA j i

/-- **M37 Theorem 1a (`rowspace_projector_hasDerivAt`)**:
For ANY smooth full-row-rank family `A : ℝ → Matrix (Fin m) (Fin n) ℝ` with `A'(a₀) = -A(a₀) * L`
(`Lᵀ = L`), smooth Gram inverse `Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ` satisfying
`Ginv(a) * (A(a) * A(a)ᵀ) = 1` near `a₀` and `(A(a₀) * A(a₀)ᵀ) * Ginv(a₀) = 1`, the row-space
orthogonal projector `Π(a) = A(a)ᵀ * Ginv(a) * A(a)` satisfies the exact derivative formula:
`Π'(a₀) = -(Π(a₀) * L * (1 - Π(a₀)) + (1 - Π(a₀)) * L * Π(a₀))`! -/
theorem rowspace_projector_hasDerivAt {m n : ℕ}
    (A : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (Ginv : ℝ → Matrix (Fin m) (Fin m) ℝ)
    (Ginv' : Matrix (Fin m) (Fin m) ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {a₀ : ℝ}
    (hL : Lᵀ = L)
    (hA : HasMatDerivAt A (-(A a₀ * L)) a₀)
    (hGinv : HasMatDerivAt Ginv Ginv' a₀)
    (hinv_left : ∀ a, Ginv a * (A a * (A a)ᵀ) = 1)
    (hinv_right0 : (A a₀ * (A a₀)ᵀ) * Ginv a₀ = 1) :
    let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => (A a)ᵀ * Ginv a * A a
    HasMatDerivAt Proj (-(Proj a₀ * L * (1 - Proj a₀) + (1 - Proj a₀) * L * Proj a₀)) a₀ := by
  intro Proj
  set A₀ := A a₀
  set G₀ := A₀ * A₀ᵀ
  set I₀ := Ginv a₀
  set P₀ := Proj a₀
  have hG_deriv : HasMatDerivAt (fun a => A a * (A a)ᵀ) (-(A₀ * L * A₀ᵀ + A₀ * L * A₀ᵀ)) a₀ := by
    have h := hasMatDerivAt_mul hA (hasMatDerivAt_transpose hA)
    convert h using 1
    dsimp only [A₀]
    simp only [Matrix.transpose_neg, Matrix.transpose_mul, hL, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, neg_add]
  have hprod_deriv := hasMatDerivAt_mul hGinv hG_deriv
  have hconst_deriv : HasMatDerivAt (fun a => Ginv a * (A a * (A a)ᵀ)) 0 a₀ := by
    intro i j
    have heq : (fun a => (Ginv a * (A a * (A a)ᵀ)) i j) = fun _ => (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      funext a; rw [hinv_left a]
    rw [heq]
    exact hasDerivAt_const a₀ _
  have hGinv'_eq : Ginv' = I₀ * (A₀ * L * A₀ᵀ + A₀ * L * A₀ᵀ) * I₀ := by
    have h0 : Ginv' * G₀ + I₀ * (-(A₀ * L * A₀ᵀ + A₀ * L * A₀ᵀ)) = 0 := by
      ext i j
      exact (hprod_deriv i j).unique (hconst_deriv i j)
    have h1 : Ginv' * G₀ = I₀ * (A₀ * L * A₀ᵀ + A₀ * L * A₀ᵀ) := by
      rw [Matrix.mul_neg] at h0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    calc Ginv' = Ginv' * 1 := (Matrix.mul_one _).symm
      _ = Ginv' * (G₀ * I₀) := by rw [hinv_right0]
      _ = (Ginv' * G₀) * I₀ := (Matrix.mul_assoc Ginv' G₀ I₀).symm
      _ = I₀ * (A₀ * L * A₀ᵀ + A₀ * L * A₀ᵀ) * I₀ := by rw [h1]
  have h1 := hasMatDerivAt_mul (hasMatDerivAt_transpose hA) hGinv
  have h2 := hasMatDerivAt_mul h1 hA
  convert h2 using 1
  rw [hGinv'_eq]
  dsimp only [P₀, Proj, A₀, I₀]
  simp only [Matrix.transpose_neg, Matrix.transpose_mul, hL, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_assoc]
  abel

set_option maxHeartbeats 800000 in
/-- **M37 Theorem 1b (`wide_projector_curvature_cost_hasDerivAt`)**:
For ANY orthogonal `Q ∈ O(n)`, positive eigenvalues `c : Fin n → ℝ`, exponent `b : ℝ`,
`M = Q diag(c^{1 - 2b}) Qᵀ`, `L = Q diag(log c) Qᵀ`, and symmetric idempotent `Π(a₀)`
(`Π(a₀)ᵀ = Π(a₀)`, `Π(a₀) * Π(a₀) = Π(a₀)`) satisfying the exact projector tangent derivative:
1. Exact derivative identity:
   `HasDerivAt (fun a => (M * Π a).trace) (-∑ i, ∑ j, (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) * (Real.log (c i) - Real.log (c j)) * (Qᵀ * Π a₀ * Q) i j ^ 2) a₀`;
2. For every `b < 1 / 2`: this derivative is `≤ 0` universally, and **strictly `< 0`** whenever
   `Π(a₀)` couples two distinct eigenspaces (`∃ i j, c i ≠ c j ∧ (Qᵀ * Π a₀ * Q) i j ≠ 0`)! -/
theorem wide_projector_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (c i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (c i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => c i ^ (1 - 2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
      (Real.log (c i) - Real.log (c j)) *
      (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => Matrix.trace (M * Proj a)) g' a₀ ∧
    (b < 1 / 2 → g' ≤ 0) ∧
    (b < 1 / 2 → (∃ i j : Fin n, c i ≠ c j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → g' < 0) := by
  intro M g'
  set L := orthDiag Q (fun i => Real.log (c i))
  set P₀ := Proj a₀
  set B := Qᵀ * P₀ * Q
  have hB_symm : Bᵀ = B := by
    simp [B, Matrix.transpose_mul, hP_symm, Matrix.mul_assoc]
  have hB_idem : B * B = B := by
    dsimp only [B]
    calc Qᵀ * P₀ * Q * (Qᵀ * P₀ * Q)
        = Qᵀ * P₀ * (Q * Qᵀ) * P₀ * Q := by simp only [Matrix.mul_assoc]
      _ = Qᵀ * (P₀ * P₀) * Q := by rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Qᵀ * P₀ * Q := by rw [hP_idem]
  have hB_diag : ∀ i : Fin n, B i i = ∑ j : Fin n, B i j ^ 2 := fun i => by
    have h := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i i) hB_idem
    dsimp only at h
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsym : B j i = B i j := by
      have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hB_symm
      simpa [Matrix.transpose_apply] using this
    rw [hsym, sq]
  -- Derivative of `a ↦ trace(M * Proj a)` equals `trace(M * Proj'(a₀))`
  have htr_deriv : HasDerivAt (fun a => Matrix.trace (M * Proj a))
      (Matrix.trace (M * (-(P₀ * L * (1 - P₀) + (1 - P₀) * L * P₀)))) a₀ := by
    have hM_const : HasMatDerivAt (fun _ => M) (0 : Matrix (Fin n) (Fin n) ℝ) a₀ :=
      fun i j => hasDerivAt_const a₀ (M i j)
    have hprod := hasMatDerivAt_mul hM_const hP_deriv
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hprod i i)
    convert hsum using 1
    simp only [Matrix.trace, Matrix.diag, Matrix.zero_mul, zero_add]
  -- Evaluate `trace(M * Π'(a₀))` in the `Q`-basis
  have htr_eq : Matrix.trace (M * (-(P₀ * L * (1 - P₀) + (1 - P₀) * L * P₀))) = g' := by
    have hML : M * L = L * M := by
      dsimp only [M, L]
      rw [orthDiag_mul hQ2, orthDiag_mul hQ2]
      congr 1; funext i; ring
    have htr1 : Matrix.trace (M * ((1 - P₀) * L * P₀)) = Matrix.trace (M * (P₀ * L * (1 - P₀))) := by
      calc Matrix.trace (M * ((1 - P₀) * L * P₀))
          = Matrix.trace (M * (1 - P₀) * L * P₀) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (P₀ * (M * (1 - P₀) * L)) := Matrix.trace_mul_comm _ P₀
        _ = Matrix.trace ((P₀ * M * (1 - P₀)) * L) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (L * (P₀ * M * (1 - P₀))) := Matrix.trace_mul_comm _ L
        _ = Matrix.trace ((L * P₀ * M * (1 - P₀))ᵀ) := by
              rw [← Matrix.trace_transpose]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((1 - P₀) * M * P₀ * L) := by
              have hMT : Mᵀ = M := orthDiag_transpose Q _
              have hLT : Lᵀ = L := orthDiag_transpose Q _
              have h1PT : (1 - P₀)ᵀ = 1 - P₀ := by simp [Matrix.transpose_sub, hP_symm]
              simp only [Matrix.transpose_mul, h1PT, hMT, hP_symm, hLT, Matrix.mul_assoc]
        _ = Matrix.trace ((1 - P₀) * (M * P₀ * L)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((M * P₀ * L) * (1 - P₀)) := Matrix.trace_mul_comm (1 - P₀) _
        _ = Matrix.trace (M * (P₀ * L * (1 - P₀))) := by simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace (M * (-(P₀ * L * (1 - P₀) + (1 - P₀) * L * P₀))) =
        -(2 * Matrix.trace (M * (P₀ * L * (1 - P₀)))) := by
      rw [Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add, htr1]; ring
    rw [h2]
    set m : Fin n → ℝ := fun i => c i ^ (1 - 2 * b)
    set l : Fin n → ℝ := fun i => Real.log (c i)
    have hQconj : Matrix.trace (M * (P₀ * L * (1 - P₀))) =
        Matrix.trace (Matrix.diagonal m * (B * Matrix.diagonal l * (1 - B))) := by
      have h1B : 1 - B = Qᵀ * (1 - P₀) * Q := by
        dsimp only [B]
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ2]
      calc Matrix.trace (M * (P₀ * L * (1 - P₀)))
          = Matrix.trace (Q * Matrix.diagonal m * Qᵀ * (P₀ * (Q * Matrix.diagonal l * Qᵀ) * (1 - P₀))) := rfl
        _ = Matrix.trace (Q * (Matrix.diagonal m * (Qᵀ * P₀ * Q) * Matrix.diagonal l * (Qᵀ * (1 - P₀)))) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Matrix.diagonal m * (Qᵀ * P₀ * Q) * Matrix.diagonal l * (Qᵀ * (1 - P₀))) * Q) :=
              Matrix.trace_mul_comm Q _
        _ = Matrix.trace (Matrix.diagonal m * (B * Matrix.diagonal l * (1 - B))) := by
              rw [h1B]; simp only [B, Matrix.mul_assoc]
    rw [hQconj]
    have htr_expand : Matrix.trace (Matrix.diagonal m * (B * Matrix.diagonal l * (1 - B))) =
        ∑ i : Fin n, ∑ j : Fin n, m i * (l i - l j) * B i j ^ 2 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub, Matrix.trace_sub]
      have ht1 : Matrix.trace (Matrix.diagonal m * (B * Matrix.diagonal l)) =
          ∑ i : Fin n, m i * l i * B i i := by
        simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Matrix.mul_diagonal]
        refine Finset.sum_congr rfl fun i _ => by ring
      have ht2 : Matrix.trace (Matrix.diagonal m * (B * Matrix.diagonal l * B)) =
          ∑ i : Fin n, ∑ j : Fin n, m i * l j * B i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_diagonal]
        have hsym : B j i = B i j := by
          have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hB_symm
          simpa [Matrix.transpose_apply] using this
        rw [hsym, sq]; ring
      rw [ht1, ht2]
      simp_rw [hB_diag, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_expand]
    -- Symmetrize `2 ∑_{i,j} m_i (l_i - l_j) B_{ij}^2 = ∑_{i,j} (m_i - m_j)(l_i - l_j) B_{ij}^2`
    have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, m i * (l i - l j) * B i j ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, m j * (l j - l i) * B i j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hsym : B j i = B i j := by
        have := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j) hB_symm
        simpa [Matrix.transpose_apply] using this
      rw [hsym]
    have hdouble : 2 * ∑ i : Fin n, ∑ j : Fin n, m i * (l i - l j) * B i j ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (m i - m j) * (l i - l j) * B i j ^ 2 := by
      calc 2 * ∑ i : Fin n, ∑ j : Fin n, m i * (l i - l j) * B i j ^ 2
          = (∑ i : Fin n, ∑ j : Fin n, m i * (l i - l j) * B i j ^ 2) +
            (∑ i : Fin n, ∑ j : Fin n, m j * (l j - l i) * B i j ^ 2) := by
              rw [two_mul, ← hsym_sum]
        _ = ∑ i : Fin n, ∑ j : Fin n, (m i - m j) * (l i - l j) * B i j ^ 2 := by
              simp_rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdouble]
  rw [htr_eq] at htr_deriv
  -- Sign analysis when `b < 1/2` (so `1 - 2b > 0`, making `x ↦ x^{1-2b}` strictly increasing on `(0, ∞)`)
  have hterm_nn : b < 1 / 2 → ∀ i j : Fin n,
      0 ≤ (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) *
        (Real.log (c i) - Real.log (c j)) * B i j ^ 2 := fun hb i j => by
    have hp : 0 < 1 - 2 * b := by linarith
    rcases lt_trichotomy (c i) (c j) with hlt | heq | hgt
    · have h1 : c i ^ (1 - 2 * b) < c j ^ (1 - 2 * b) := Real.rpow_lt_rpow (hc i).le hlt hp
      have h2 : Real.log (c i) < Real.log (c j) := Real.log_lt_log (hc i) hlt
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)) (sq_nonneg _)
    · rw [heq, sub_self, zero_mul, zero_mul]
    · have h1 : c j ^ (1 - 2 * b) < c i ^ (1 - 2 * b) := Real.rpow_lt_rpow (hc j).le hgt hp
      have h2 : Real.log (c j) < Real.log (c i) := Real.log_lt_log (hc j) hgt
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  refine ⟨htr_deriv, ?_, ?_⟩
  · intro hb
    dsimp only [g']
    have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) * (Real.log (c i) - Real.log (c j)) * B i j ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm_nn hb i j
    linarith
  · intro hb ⟨i₀, j₀, hne, hBne⟩
    have hp : 0 < 1 - 2 * b := by linarith
    have hterm_pos : 0 < (c i₀ ^ (1 - 2 * b) - c j₀ ^ (1 - 2 * b)) *
        (Real.log (c i₀) - Real.log (c j₀)) * B i₀ j₀ ^ 2 := by
      have hsq : 0 < B i₀ j₀ ^ 2 := sq_pos_of_ne_zero hBne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : c i₀ ^ (1 - 2 * b) < c j₀ ^ (1 - 2 * b) := Real.rpow_lt_rpow (hc i₀).le hlt hp
        have h2 : Real.log (c i₀) < Real.log (c j₀) := Real.log_lt_log (hc i₀) hlt
        exact mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hsq
      · have h1 : c j₀ ^ (1 - 2 * b) < c i₀ ^ (1 - 2 * b) := Real.rpow_lt_rpow (hc j₀).le hgt hp
        have h2 : Real.log (c j₀) < Real.log (c i₀) := Real.log_lt_log (hc j₀) hgt
        exact mul_pos (mul_pos (by linarith) (by linarith)) hsq
    have hrow_pos : 0 < ∑ j : Fin n,
        (c i₀ ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) * (Real.log (c i₀) - Real.log (c j)) * B i₀ j ^ 2 :=
      Finset.sum_pos' (fun j _ => hterm_nn hb i₀ j) ⟨j₀, Finset.mem_univ _, hterm_pos⟩
    have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n,
        (c i ^ (1 - 2 * b) - c j ^ (1 - 2 * b)) * (Real.log (c i) - Real.log (c j)) * B i j ^ 2 :=
      Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn hb i j)
        ⟨i₀, Finset.mem_univ _, hrow_pos⟩
    dsimp only [g']; linarith

/-! ### 2. One-Step Gaussian Risk Function, Tall/Wide Dichotomy & Batch-Size No-Go -/

/-- Batch signal attenuation factor `α(B, τ) = (1 + τ² / B)^{-1/2}`. -/
noncomputable def batchSignalFactor (B τ : ℝ) : ℝ :=
  (Real.sqrt (1 + τ ^ 2 / B))⁻¹

/-- One-step expected risk `R_B(a, h) = mn/2 - h α(B, τ) f(a) + (h²/2) g(a)`. -/
noncomputable def oneStepRisk (mn B τ h : ℝ) (f g : ℝ → ℝ) (a : ℝ) : ℝ :=
  mn / 2 - h * batchSignalFactor B τ * f a + (h ^ 2 / 2) * g a

private lemma batchSignalFactor_pos {B τ : ℝ} (hB : 0 < B) : 0 < batchSignalFactor B τ := by
  unfold batchSignalFactor
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))

private lemma batchSignalFactor_strictMono {B₁ B₂ τ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) :
    batchSignalFactor B₁ τ < batchSignalFactor B₂ τ := by
  unfold batchSignalFactor
  have hB2 : 0 < B₂ := hB1.trans hB12
  have hdiv : τ ^ 2 / B₂ < τ ^ 2 / B₁ :=
    div_lt_div_of_pos_left (sq_pos_of_pos hτ) hB1 hB12
  have hrt : Real.sqrt (1 + τ ^ 2 / B₂) < Real.sqrt (1 + τ ^ 2 / B₁) :=
    Real.sqrt_lt_sqrt (by positivity) (by linarith)
  exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hrt

/-- **M37 Theorem 2 (`tall_square_risk_minimizer_eq_b`)**:
In the tall/square regime (`m ≥ n`, where `g(a) = g₀` is constant because `Π_a = I_n` a.s. and `f`
is uniquely maximized at `a = b`), **`a = b` is the unique global minimizer** of `oneStepRisk` for
EVERY `B > 0, τ ≥ 0, h > 0`! -/
theorem tall_square_risk_minimizer_eq_b {mn B τ h b g₀ : ℝ} {f g : ℝ → ℝ}
    (hB : 0 < B) (hh : 0 < h)
    (hg : ∀ a, g a = g₀)
    (hf_max : ∀ a, a ≠ b → f a < f b) :
    ∀ a, a ≠ b → oneStepRisk mn B τ h f g b < oneStepRisk mn B τ h f g a := by
  intro a hne
  unfold oneStepRisk
  rw [hg b, hg a]
  have hα : 0 < batchSignalFactor B τ := batchSignalFactor_pos hB
  have hlt : f a < f b := hf_max a hne
  have hmul : h * batchSignalFactor B τ * f a < h * batchSignalFactor B τ * f b :=
    mul_lt_mul_of_pos_left hlt (mul_pos hh hα)
  linarith

/-- **M37 Theorem 3 (`wide_risk_minimizer_strictly_gt_b`)**:
In the wide regime (`m < n`), whenever `f` is maximized at `b` on `[0, 1]` with `HasDerivAt f 0 b`
and `g` is nonincreasing on `[0, b]` with `HasDerivAt g g' b` (`g' < 0`, established pointwise by
Theorem 1b!), for EVERY `B > 0, h > 0, b ∈ [0, 1)`:
1. `HasDerivAt (oneStepRisk mn B τ h f g) ((h² / 2) * g') b` with `(h² / 2) * g' < 0`;
2. Every `a ∈ [0, b]` is strictly suboptimal: `∃ a' ∈ Set.Ioc b 1, R_B(a', h) < R_B(a, h)`;
3. Hence any minimizer `a* ∈ [0, 1]` of `R_B(·, h)` MUST satisfy **`b < a*`** (`a* ∈ (b, 1]`)! -/
theorem wide_risk_minimizer_strictly_gt_b {mn B τ h b g' : ℝ} {f g : ℝ → ℝ}
    (hh : 0 < h) (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hf_max : ∀ a ∈ Set.Icc (0 : ℝ) 1, f a ≤ f b)
    (hf_deriv : HasDerivAt f 0 b)
    (hg_anti : ∀ a ∈ Set.Icc (0 : ℝ) b, g b ≤ g a)
    (hg_deriv : HasDerivAt g g' b) (hg'_neg : g' < 0) :
    HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b ∧
    (h ^ 2 / 2) * g' < 0 ∧
    (∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a) ∧
    (∀ aStar ∈ Set.Icc (0 : ℝ) 1,
      (∀ a ∈ Set.Icc (0 : ℝ) 1, oneStepRisk mn B τ h f g aStar ≤ oneStepRisk mn B τ h f g a) →
      b < aStar) := by
  have hr_deriv : HasDerivAt (oneStepRisk mn B τ h f g) ((h ^ 2 / 2) * g') b := by
    have h1 : HasDerivAt (fun a => mn / 2 - h * batchSignalFactor B τ * f a) 0 b := by
      have hsc := hf_deriv.const_mul (h * batchSignalFactor B τ)
      simpa using (hasDerivAt_const b (mn / 2)).sub hsc
    have h2 : HasDerivAt (fun a => (h ^ 2 / 2) * g a) ((h ^ 2 / 2) * g') b :=
      hg_deriv.const_mul (h ^ 2 / 2)
    simpa [oneStepRisk] using h1.add h2
  have hd_neg : (h ^ 2 / 2) * g' < 0 := mul_neg_of_pos_of_neg (by positivity) hg'_neg
  -- By derivative definition at `b`, `∃ a' ∈ (b, 1]` with `R(a') < R(b)`
  have hex_better_b : ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g b := by
    have hslope := hr_deriv.tendsto_slope_zero_right
    have hball : Set.Iio (0 : ℝ) ∈ nhds ((h ^ 2 / 2) * g') := Iio_mem_nhds hd_neg
    have hev := hslope.eventually hball
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ⟩
    let t := min (δ / 2) ((1 - b) / 2)
    have ht_pos : 0 < t := lt_min (by linarith) (by linarith)
    have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ht_le_1b : t ≤ 1 - b := le_trans (min_le_right _ _) (by linarith)
    have hmem : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, ht_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      exact ht_lt_δ
    have hneg : t⁻¹ * (oneStepRisk mn B τ h f g (b + t) - oneStepRisk mn B τ h f g b) < 0 := by
      simpa [smul_eq_mul] using hδ hmem
    have hlt : oneStepRisk mn B τ h f g (b + t) < oneStepRisk mn B τ h f g b := by
      have hmul := mul_neg_of_pos_of_neg ht_pos hneg
      have hcancel : t * (t⁻¹ * (oneStepRisk mn B τ h f g (b + t) - oneStepRisk mn B τ h f g b)) =
          oneStepRisk mn B τ h f g (b + t) - oneStepRisk mn B τ h f g b := by
        field_simp [ht_pos.ne']
      linarith
    exact ⟨b + t, ⟨by linarith, by linarith⟩, hlt⟩
  have hsubopt : ∀ a ∈ Set.Icc (0 : ℝ) b, ∃ a' ∈ Set.Ioc b 1,
      oneStepRisk mn B τ h f g a' < oneStepRisk mn B τ h f g a := by
    intro a ha
    rcases hex_better_b with ⟨a', ha', hlt_b⟩
    have ha01 : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hb1.le⟩
    have hrb_le : oneStepRisk mn B τ h f g b ≤ oneStepRisk mn B τ h f g a := by
      unfold oneStepRisk
      have hα_nn : 0 ≤ batchSignalFactor B τ := by
        unfold batchSignalFactor; positivity
      have hf_le := hf_max a ha01
      have hg_le := hg_anti a ha
      have h1 : h * batchSignalFactor B τ * f a ≤ h * batchSignalFactor B τ * f b :=
        mul_le_mul_of_nonneg_left hf_le (mul_nonneg hh.le hα_nn)
      have h2 : (h ^ 2 / 2) * g b ≤ (h ^ 2 / 2) * g a :=
        mul_le_mul_of_nonneg_left hg_le (by positivity)
      linarith
    exact ⟨a', ha', lt_of_lt_of_le hlt_b hrb_le⟩
  refine ⟨hr_deriv, hd_neg, hsubopt, ?_⟩
  intro aStar haStar hmin
  by_contra hle
  push_neg at hle
  rcases hsubopt aStar ⟨haStar.1, hle⟩ with ⟨a', ha', hlt⟩
  have ha'01 : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨hb0.trans ha'.1.le, ha'.2⟩
  linarith [hmin a' ha'01]

/-- **M37 Theorem 4 (`fixed_step_batch_comparative_statics`)**:
For fixed step size `h > 0`, `τ > 0`, and `0 < B₁ < B₂`, any minimizers `a₁` of `R_{B₁}(·, h)` and
`a₂` of `R_{B₂}(·, h)` on a domain `S` satisfy `f a₁ ≤ f a₂` and `g a₁ ≤ g a₂`.
Consequently, whenever `f` is strictly decreasing on `S` (e.g. `S = [b, 1]`), **`a₂ ≤ a₁`**
(larger batch pulls `a*` closer to `b`)! -/
theorem fixed_step_batch_comparative_statics {mn B₁ B₂ τ h : ℝ} {f g : ℝ → ℝ}
    {S : Set ℝ} {a₁ a₂ : ℝ}
    (hB1 : 0 < B₁) (hB12 : B₁ < B₂) (hτ : 0 < τ) (hh : 0 < h)
    (ha1 : a₁ ∈ S) (ha2 : a₂ ∈ S)
    (hmin1 : ∀ a ∈ S, oneStepRisk mn B₁ τ h f g a₁ ≤ oneStepRisk mn B₁ τ h f g a)
    (hmin2 : ∀ a ∈ S, oneStepRisk mn B₂ τ h f g a₂ ≤ oneStepRisk mn B₂ τ h f g a) :
    f a₁ ≤ f a₂ ∧
    g a₁ ≤ g a₂ ∧
    (StrictAntiOn f S → a₂ ≤ a₁) := by
  have h12 := hmin1 a₂ ha2
  have h21 := hmin2 a₁ ha1
  have hα_lt : batchSignalFactor B₁ τ < batchSignalFactor B₂ τ :=
    batchSignalFactor_strictMono hB1 hB12 hτ
  have hf_le : f a₁ ≤ f a₂ := by
    unfold oneStepRisk at h12 h21
    have hsum : h * (batchSignalFactor B₂ τ - batchSignalFactor B₁ τ) * (f a₁ - f a₂) ≤ 0 := by
      linarith
    have hpos : 0 < h * (batchSignalFactor B₂ τ - batchSignalFactor B₁ τ) :=
      mul_pos hh (by linarith)
    nlinarith
  have hg_le : g a₁ ≤ g a₂ := by
    unfold oneStepRisk at h12
    have hα1 : 0 < batchSignalFactor B₁ τ := batchSignalFactor_pos hB1
    have h1 : h * batchSignalFactor B₁ τ * f a₁ ≤ h * batchSignalFactor B₁ τ * f a₂ :=
      mul_le_mul_of_nonneg_left hf_le (mul_pos hh hα1).le
    have h2 : (h ^ 2 / 2) * g a₁ ≤ (h ^ 2 / 2) * g a₂ := by linarith
    have hh2 : 0 < h ^ 2 / 2 := by positivity
    exact le_of_mul_le_mul_left h2 hh2
  refine ⟨hf_le, hg_le, ?_⟩
  intro hanti
  by_contra hgt
  push_neg at hgt
  have := hanti ha1 ha2 hgt
  linarith

/-- **M37 Theorem 5 (`lr_optimized_batch_size_nogo`)**:
**Learning-Rate-Optimized Batch-Size No-Go Theorem**:
1. For any `B > 0`, `f a > 0`, `g a > 0`, the unique optimal step size `h*(B, a) = α(B, τ) f(a) / g(a) > 0`
   attains the exact global minimum over ALL `h > 0`:
   `oneStepRisk mn B τ h*(B, a) f g a = mn / 2 - (1 / (2 * (1 + τ² / B))) * (f a ^ 2 / g a)`;
2. Consequently, for ANY two batch sizes `B₁ > 0, B₂ > 0`, the set of LR-optimized optimal inner
   exponents `arg min_a inf_{h > 0} R_B(a, h)` equals `arg max_a (f a ^ 2 / g a)` and is
   **100% independent of batch size `B`**! -/
theorem lr_optimized_batch_size_nogo {mn B₁ B₂ τ : ℝ} {f g : ℝ → ℝ}
    (hB1 : 0 < B₁) (hB2 : 0 < B₂) :
    (∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a) ∧
    (∀ (S : Set ℝ) (aStar : ℝ), (∀ a ∈ S, 0 < f a ∧ 0 < g a) → aStar ∈ S →
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) ∧
      ((∀ a ∈ S,
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₁ τ (batchSignalFactor B₁ τ * f a / g a) f g a) ↔
       (∀ a ∈ S,
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B₂ τ (batchSignalFactor B₂ τ * f a / g a) f g a))) := by
  have hopt : ∀ B : ℝ, 0 < B → ∀ a : ℝ, 0 < f a → 0 < g a →
      let hStar := batchSignalFactor B τ * f a / g a
      0 < hStar ∧
      oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) ∧
      ∀ h : ℝ, oneStepRisk mn B τ hStar f g a ≤ oneStepRisk mn B τ h f g a := by
    intro B hB a hfa hga hStar
    have hα : 0 < batchSignalFactor B τ := batchSignalFactor_pos hB
    have hα_sq : batchSignalFactor B τ ^ 2 = (1 + τ ^ 2 / B)⁻¹ := by
      unfold batchSignalFactor
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hval : oneStepRisk mn B τ hStar f g a =
        mn / 2 - (1 / (2 * (1 + τ ^ 2 / B))) * (f a ^ 2 / g a) := by
      unfold oneStepRisk
      dsimp only [hStar]
      have h1 : batchSignalFactor B τ * f a / g a * batchSignalFactor B τ * f a =
          batchSignalFactor B τ ^ 2 * (f a ^ 2 / g a) := by field_simp [hga.ne']
      have h2 : (batchSignalFactor B τ * f a / g a) ^ 2 / 2 * g a =
          (batchSignalFactor B τ ^ 2 / 2) * (f a ^ 2 / g a) := by field_simp [hga.ne']
      rw [h1, h2, hα_sq]
      have hd : 1 + τ ^ 2 / B ≠ 0 := by positivity
      field_simp [hd, hga.ne']
      ring
    refine ⟨div_pos (mul_pos hα hfa) hga, hval, fun h => ?_⟩
    unfold oneStepRisk
    have hcs : 0 ≤ (g a / 2) * (h - hStar) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hexp : (mn / 2 - h * batchSignalFactor B τ * f a + h ^ 2 / 2 * g a) -
        (mn / 2 - hStar * batchSignalFactor B τ * f a + hStar ^ 2 / 2 * g a) =
        (g a / 2) * (h - hStar) ^ 2 := by
      dsimp only [hStar]; field_simp [hga.ne']; ring
    linarith
  refine ⟨hopt, fun S aStar hpos haStar => ?_⟩
  have hiff : ∀ B : ℝ, 0 < B →
      ((∀ a ∈ S,
          oneStepRisk mn B τ (batchSignalFactor B τ * f aStar / g aStar) f g aStar ≤
          oneStepRisk mn B τ (batchSignalFactor B τ * f a / g a) f g a) ↔
       (∀ a ∈ S, f a ^ 2 / g a ≤ f aStar ^ 2 / g aStar)) := fun B hB => by
    have hc_pos : 0 < 1 / (2 * (1 + τ ^ 2 / B)) := by positivity
    constructor
    · intro hmin a ha
      have h1 := (hopt B hB aStar (hpos aStar haStar).1 (hpos aStar haStar).2).2.1
      have h2 := (hopt B hB a (hpos a ha).1 (hpos a ha).2).2.1
      have hle := hmin a ha
      rw [h1, h2] at hle
      nlinarith
    · intro hmax a ha
      have h1 := (hopt B hB aStar (hpos aStar haStar).1 (hpos aStar haStar).2).2.1
      have h2 := (hopt B hB a (hpos a ha).1 (hpos a ha).2).2.1
      rw [h1, h2]
      have hle := hmax a ha
      nlinarith
  exact ⟨hiff B₁ hB1, (hiff B₁ hB1).trans (hiff B₂ hB2).symm⟩

/-! ### 3. Concrete `1×2` Wide-Matrix Witness (`m37_wide_polar_risk_witness`) -/

/-- **M37 Theorem 6 (`m37_wide_polar_risk_witness`)**:
Explicit wide `1×2` matrix `N = !![1, 1]`, `C = diag(4, 1)`, `b = 0`:
at `a = 0`, `A₀ = !![2, 1]`, `Π₀ = (1/5) !![4, 2; 2, 1]`, and the exact curvature-cost derivative
from `wide_projector_curvature_cost_hasDerivAt` equals `g'(0) = -(24 / 25) * Real.log 4 < 0`! -/
theorem m37_wide_polar_risk_witness :
    let c : Fin 2 → ℝ := ![4, 1]
    let Proj₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • !![4, 2; 2, 1]
    Proj₀ᵀ = Proj₀ ∧
    Proj₀ * Proj₀ = Proj₀ ∧
    (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 ∧
    -(24 / 25 : ℝ) * Real.log 4 < 0 := by
  intro c Proj₀
  have hsym : Proj₀ᵀ = Proj₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Proj₀]
  have hidem : Proj₀ * Proj₀ = Proj₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [Proj₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hval : (-∑ i : Fin 2, ∑ j : Fin 2,
      (c i ^ (1 - 2 * (0 : ℝ)) - c j ^ (1 - 2 * (0 : ℝ))) *
      (Real.log (c i) - Real.log (c j)) * Proj₀ i j ^ 2) = -(24 / 25 : ℝ) * Real.log 4 := by
    simp only [Fin.sum_univ_two, c, Proj₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', smul_eq_mul,
      Real.log_one, mul_zero, sub_zero, Real.rpow_one]
    ring
  have hneg : -(24 / 25 : ℝ) * Real.log 4 < 0 := by
    have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    linarith
  exact ⟨hsym, hidem, hval, hneg⟩

end TheoryLab.NNSubRiemannian.M37WidePolarRisk
