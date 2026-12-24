import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.E09DeepHolonomy

/-!
# E10: Arbitrary-Depth `L`-Layer Linear `S⁺ / S⁻` Orthogonal Duality, Zero-Holonomy Balanced Law & Isotropic SGD Depth Separation

Unifies **C04** (`L_V K^{(2)} = 2⟨V, S⁺⟩`), **C05** (`P_V[X_U, X_V] = -2 S⁻`, holonomy NTK shift
`-4 δA ⟨S⁺, S⁻⟩`), **E02** (discrete mini-batch SGD imbalance drift), **E05** (`L`-layer linear
nets), and **E09** (`L`-layer moment-map adjoint & pure `∏ O(d_j)` balanced holonomy):

1. **Exact `L`-Layer NTK Trace Form & Finite-Step Imbalance Identity**:
   - `deepNTK2_eq_sum_trace`: `K_W^{(2)}(A, B) = ∑_k Tr(Aᵀ (S_{k+1} S_{k+1}ᵀ) B (P_kᵀ P_k))`
     for arbitrary depth `L`, rectangular widths `dims`, and `CommRing R`.
   - `deepDelta`: symmetric coupling matrix `Δ_j(A, B) = sym(X_A(j) X_B(j)ᵀ - X_A(j+1)ᵀ X_B(j+1))`.
   - `deepImbalance_horizStep_exact`: for ANY `W, U, η`,
     `C_j(W + η X_U) - C_j(W) = η² Δ_j(U, U)` exactly (no approximation, no rank assumption!).
2. **Exact Vertical Gauge Lie Derivative of `K^{(2)}` & Universal `∏ O(d_j)` Invariance**:
   - `deepHorizStepDeriv_gaugeVec`: `(D X_A[Z_M])_k = M_kᵀ (X_A)_k - (X_A)_k M_{k-1}ᵀ`.
   - `hasDerivAt_deepNTK2`: entrywise calculus derivative of `deepNTK2`.
   - `deepNTK2Deriv_gaugeVec_eq_moment`:
     `L_{Z_M} K^{(2)}(A, B) = 2 ∑_j ⟨M_{j,s}, Δ_j(A, B)⟩_F` (no rank, no balance assumption!).
   - `deepNTK2Deriv_skew_gauge_eq_zero`: `L_{Z_{M_a}} K^{(2)}(A, B) = 0` universally —
     skew gauge directions `∏ so(d_{j+1})` never alter `K^{(2)}` even when unbalanced!
   - `vertCouplingPlus_orth_skew_gauge` (`S⁺ ⊥ ∏ so(d_{j+1})`) and
     `vertCouplingPlus_dImbalance_eq_neg_two_delta` (`D C_j[S⁺(A, B)] = -2 Δ_j(A, B)`),
     linking `C04` directly to the exact finite-step `O(η²)` SGD imbalance step!
3. **Universal Balanced Zero-Holonomy-Drift Theorem (Any Depth `L`, Zero Rank Assumption)**:
   - `balanced_deep_holonomy_ntk_drift_eq_zero`: whenever `C_j = c_j I` for all `j` and
     `[X_U, X_V] = Z_M + X_Q`, `L_{Z_M} K^{(2)}(A, B) = 0` for all `A, B`.
   - `balanced_deep_Splus_inner_Sminus_eq_zero`: `⟨S⁺(A, B), S⁻(U, V)⟩_F = 0` identically.
4. **Sharp Depth Separation for Isotropic Mini-Batch SGD Balancing (`L = 2` vs `L = 3`)**:
   - `deepDelta_isotropic_sum_eq`: `∑_{a,b} Δ_j(E_{ab}, E_{ab}) = ‖P_j‖_F² S_{j+1}ᵀ S_{j+1} - ‖S_{j+2}‖_F² P_{j+1} P_{j+1}ᵀ`.
   - `l2_isotropic_sgd_exact_self_balancing`: for ANY `L = 2` net with `d₀ = d₂ = d` (arbitrary hidden width!),
     `∑_{a,b} (C₀(W + η X_{E_{ab}}) - C₀(W)) = -η² d C₀` (exact exponential self-balancing!).
   - `l3_balanced_isotropic_sgd_exact_formula` & `l3_balanced_isotropic_sgd_zero_iff_scalar`:
     for ANY balanced `L = 3` net with `d₀ = d₃ = d` (arbitrary hidden widths!),
     `∑_{a,b} (C₀(W + η X_{E_{ab}}) - C₀(W)) = η² (d G₀² - Tr(G₀) G₀)`, which for invertible `G₀`
     vanishes **iff** `G₀ = (Tr(G₀) / d) I` (all singular values equal)!
5. **Exact Pure-Integer / Rational Witnesses**:
   - `l2_balanced_closure_paradox_witness`: `C₀ = 0` yet `Δ₀ ≠ 0` and `L_{Z_{M_s}} K^{(2)} = -8 ≠ 0`
     transversely, while `L_{Z_M} K^{(2)} = 0` for every gauge tangent to `{C₀ = 0}`.
   - `l2_unbalanced_holonomy_ntk_shift_witness`: `W₁ = diag(2,1), W₂ = I₂` gives
     `L_{Z_M} K^{(2)}(U, V) = 9/10`, self-NTK shifts `18/5` and `-9/5`.
   - `l3_unbalanced_self_ntk_holonomy_witness`: `W₀ = diag(2,1), W₁ = W₂ = I₂` gives pure-integer
     opposite-sign self-NTK holonomy shifts `+16` (`⟨S⁺, S⁻⟩ = -4`) and `-16` (`⟨S⁺, S⁻⟩ = +4`).
   - `l3_balanced_iso_sgd_breaks_balance_witness`: `W₀ = W₁ = W₂ = diag(2,1)` (`C₀ = C₁ = 0`)
     breaks balance under isotropic SGD by `η² diag(12, -3)` and `η² diag(-12, 3)`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `L`-Layer NTK Trace Form, `deepDelta` & Finite-Step Imbalance Identity -/

/-- Exact trace representation of the `L`-layer linear NTK over any `CommRing R` and arbitrary
rectangular widths `dims`. -/
theorem deepNTK2_eq_sum_trace
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    deepNTK2 W A B =
      ∑ k : Fin L,
        Matrix.trace
          (Aᵀ * (suffixProd W (k.val + 1) k.isLt * (suffixProd W (k.val + 1) k.isLt)ᵀ) *
            B * ((prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ *
              prefixProd W k.val (Nat.le_of_lt k.isLt))) := by
  unfold deepNTK2 deepHorizStep frobInner
  refine Finset.sum_congr rfl fun k _ => ?_
  set S := suffixProd W (k.val + 1) k.isLt
  set P := prefixProd W k.val (Nat.le_of_lt k.isLt)
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  calc Matrix.trace (P * (Aᵀ * S) * (Sᵀ * B * Pᵀ))
      = Matrix.trace (P * (Aᵀ * (S * Sᵀ) * B * Pᵀ)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((Aᵀ * (S * Sᵀ) * B * Pᵀ) * P) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Aᵀ * (S * Sᵀ) * B * (Pᵀ * P)) := by simp only [Matrix.mul_assoc]

/-- Symmetry of the `L`-layer linear NTK in `(A, B)`. -/
theorem deepNTK2_symm
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    deepNTK2 W A B = deepNTK2 W B A :=
  Finset.sum_congr rfl fun k _ => frobInner_symm (deepHorizStep W A k) (deepHorizStep W B k)

/-- Symmetric boundary coupling tensor `Δ_j(A, B)` at internal boundary `j : Fin m`.
Unifies the NTK gauge Lie derivative (`L_{Z_M} K^{(2)}(A, B) = 2 ∑_j ⟨M_{j,s}, Δ_j(A, B)⟩_F`),
the vertical coupling (`D C_j[S⁺(A, B)] = -2 Δ_j(A, B)`), and the exact discrete SGD step
(`C_j(W + η X_U) - C_j(W) = η² Δ_j(U, U)`). -/
noncomputable def deepDelta {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (j : Fin m) : Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) ℝ :=
  symPart
    (deepHorizStep W A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (deepHorizStep W B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ -
      (deepHorizStep W A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        deepHorizStep W B ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

lemma deepDelta_transpose {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    (deepDelta W A B j)ᵀ = deepDelta W A B j :=
  symPart_transpose _

lemma deepDelta_symm {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    deepDelta W A B j = deepDelta W B A j := by
  unfold deepDelta symPart
  congr 1
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  abel

lemma deepDelta_self_eq {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    deepDelta W U U j =
      deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
          (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ -
        (deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
          deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
  unfold deepDelta symPart
  have hsym : (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ -
      (deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ =
      deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
        (deepHorizStep W U ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ -
      (deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
        deepHorizStep W U ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hsym, ← two_smul ℝ, smul_smul]
  norm_num

/-- Expanded prefix/suffix Gram form of `deepDelta`. -/
lemma deepDelta_eq_gram {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    deepDelta W A B j =
      symPart
        ((suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ *
            A * ((prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)))ᵀ *
              prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt))) *
            Bᵀ * suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) -
          prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) *
            Aᵀ * (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt) *
              (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt))ᵀ) *
            B * (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ) := by
  unfold deepDelta deepHorizStep
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

private lemma mat_add_smul_mul_transpose {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (η : ℝ) :
    (A + η • B) * (A + η • B)ᵀ =
      A * Aᵀ + η • (B * Aᵀ + A * Bᵀ) + (η ^ 2) • (B * Bᵀ) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul]
  rw [mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma mat_add_smul_transpose_mul {p q : ℕ}
    (A B : Matrix (Fin p) (Fin q) ℝ) (η : ℝ) :
    (A + η • B)ᵀ * (A + η • B) =
      Aᵀ * A + η • (Bᵀ * A + Aᵀ * B) + (η ^ 2) • (Bᵀ * B) := by
  simpa only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_transpose] using
    mat_add_smul_mul_transpose Aᵀ Bᵀ η

/-- **Exact Finite-Step Imbalance Identity (Any Depth `L`, Any Rectangular Widths, No Rank Assumption)**:
Along ANY discrete horizontal step `W' = W + η X_U`, the linear `O(η)` term vanishes identically
and the exact imbalance change is `C_j(W') - C_j(W) = η² Δ_j(U, U)`. -/
theorem deepImbalance_horizStep_exact
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (η : ℝ) (j : Fin m) :
    deepImbalance (W + η • deepHorizStep W U) j - deepImbalance W j =
      (η ^ 2) • deepDelta W U U j := by
  rw [deepDelta_self_eq]
  have hlin := deepImbalance_tangent_deriv_eq_zero W U j
  unfold deepImbalance
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [mat_add_smul_mul_transpose, mat_add_smul_transpose_mul]
  have hsub : ∀ {p : ℕ} (A B C D E F : Matrix (Fin p) (Fin p) ℝ),
      (A + η • B + (η ^ 2) • C - (D + η • E + (η ^ 2) • F)) - (A - D) =
        η • (B - E) + (η ^ 2) • (C - F) := by
    intro p A B C D E F
    simp only [smul_sub]
    abel
  rw [hsub, hlin, smul_zero, zero_add]

/-! ### 2. Exact Vertical Gauge Lie Derivative of `K^{(2)}` & Universal `∏ O(d_j)` Invariance -/

/-- Exact telescoping derivative of `prefixProd` along `Z_M`: `δ P_k = -M_{k-1} P_k`. -/
lemma prefixProdDeriv_gaugeVec
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R) :
    ∀ (i : ℕ) (hi : i < m + 1),
      prefixProdDeriv W (deepGaugeVec W M) i (Nat.le_of_lt hi) =
        -(deepGaugeLeft M ⟨i, hi⟩ * prefixProd W i (Nat.le_of_lt hi))
  | 0, hi => by
      simp [prefixProdDeriv, deepGaugeLeft_mk_zero M hi]
  | i + 1, hi => by
      have hi' : i < m + 1 := Nat.lt_of_succ_lt hi
      have ih := prefixProdDeriv_gaugeVec W M i hi'
      have hR : deepGaugeRight M ⟨i, hi'⟩ = deepGaugeLeft M ⟨i + 1, hi⟩ := by
        have hlt : i < m := Nat.lt_of_succ_lt_succ hi
        change deepGaugeRight M (⟨i, hlt⟩ : Fin m).castSucc =
          deepGaugeLeft M (⟨i, hlt⟩ : Fin m).succ
        rw [deepGaugeRight_castSucc, deepGaugeLeft_succ]
      simp only [prefixProdDeriv, prefixProd_succ W i hi', deepGaugeVec, ih, hR,
        Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      abel

/-- Exact telescoping derivative of `suffixProd` along `Z_M`: `δ S_{k+1} = S_{k+1} M_k`. -/
lemma suffixProdDeriv_gaugeVec
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R) :
    ∀ (d i : ℕ) (h : i + d = m),
      suffixProdDeriv W (deepGaugeVec W M) (i + 1) (by omega) =
        suffixProd W (i + 1) (by omega) * deepGaugeRight M ⟨i, by omega⟩
  | 0, i, h => by
      have him : i = m := by omega
      subst him
      rw [suffixProdDeriv_self, deepGaugeRight_mk_last, Matrix.mul_zero]
  | d + 1, i, h => by
      have hlt : i + 1 < m + 1 := by omega
      have ih := suffixProdDeriv_gaugeVec W M d (i + 1) (by omega)
      have hL : deepGaugeLeft M ⟨i + 1, hlt⟩ = deepGaugeRight M ⟨i, by omega⟩ := by
        have him : i < m := by omega
        change deepGaugeLeft M (⟨i, him⟩ : Fin m).succ =
          deepGaugeRight M (⟨i, him⟩ : Fin m).castSucc
        rw [deepGaugeLeft_succ, deepGaugeRight_castSucc]
      rw [suffixProdDeriv_step W (deepGaugeVec W M) (i + 1) hlt, ih,
        suffixProd_step W (i + 1) hlt]
      simp only [deepGaugeVec, hL, Matrix.mul_sub, Matrix.mul_assoc]
      abel

/-- Exact layerwise formula for the derivative of `X_A` along any gauge vector `Z_M`:
`(D X_A[Z_M])_k = M_kᵀ (X_A)_k - (X_A)_k M_{k-1}ᵀ`. -/
theorem deepHorizStepDeriv_gaugeVec
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (A : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) (k : Fin (m + 1)) :
    deepHorizStepDeriv W (deepGaugeVec W M) A k =
      (deepGaugeRight M k)ᵀ * deepHorizStep W A k -
        deepHorizStep W A k * (deepGaugeLeft M k)ᵀ := by
  unfold deepHorizStepDeriv deepHorizStep
  have hP := prefixProdDeriv_gaugeVec W M k.val k.isLt
  have hS := suffixProdDeriv_gaugeVec W M (m - k.val) k.val (by omega)
  rw [hP, hS]
  simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.mul_neg, Matrix.mul_assoc,
    sub_eq_add_neg]

/-- Explicit directional derivative `D(K_W^{(2)}(A, B))[dW]`. -/
def deepNTK2Deriv {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) : R :=
  ∑ k : Fin L,
    (frobInner (deepHorizStepDeriv W dW A k) (deepHorizStep W B k) +
      frobInner (deepHorizStep W A k) (deepHorizStepDeriv W dW B k))

/-- Calculus verification that `deepNTK2Deriv` is the exact derivative of `deepNTK2`
along any differentiable curve `τ ↦ W τ`. -/
theorem hasDerivAt_deepNTK2
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ) :
    HasDerivAt (fun τ => deepNTK2 (W τ) A B) (deepNTK2Deriv (W t) dW A B) t := by
  have hk : ∀ k : Fin L,
      HasDerivAt (fun τ => frobInner (deepHorizStep (W τ) A k) (deepHorizStep (W τ) B k))
        (frobInner (deepHorizStepDeriv (W t) dW A k) (deepHorizStep (W t) B k) +
          frobInner (deepHorizStep (W t) A k) (deepHorizStepDeriv (W t) dW B k)) t := by
    intro k
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims k.val)))) fun b _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (k.val + 1))))) fun a _ =>
        (hasDerivAt_deepHorizStep_entry W dW t hW A k a b).mul
          (hasDerivAt_deepHorizStep_entry W dW t hW B k a b)
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
    · simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Pi.mul_apply]
    · simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        ← Finset.sum_add_distrib]
  have htot := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin L))) fun k _ => hk k
  simpa only [deepNTK2, deepNTK2Deriv] using htot

private lemma frobInner_symPart_left {p : Type*} [Fintype p]
    (M X : Matrix p p ℝ) (hM : Mᵀ = M) :
    frobInner M (symPart X) = frobInner M X := by
  unfold symPart frobInner
  have htr : Matrix.trace (Mᵀ * Xᵀ) = Matrix.trace (Mᵀ * X) := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, hM,
      Matrix.trace_mul_comm, hM]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, htr,
    smul_eq_mul]
  ring

/-- **Exact Moment-Map Formula for the Vertical Gauge Lie Derivative of `K^{(2)}`**
(arbitrary depth `L = m + 1`, arbitrary rectangular widths `dims`, NO full-rank or balance assumption):
`L_{Z_M} K^{(2)}(A, B) = 2 ∑_{j=0}^{m-1} ⟨M_{j,s}, Δ_j(A, B)⟩_F`.
Notice the skew-symmetric part `M_{j,a}` drops out identically! -/
theorem deepNTK2Deriv_gaugeVec_eq_moment
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B =
      2 * ∑ j : Fin m, frobInner (gaugeSymPart M j) (deepDelta W A B j) := by
  have hk : ∀ k : Fin (m + 1),
      frobInner (deepHorizStepDeriv W (deepGaugeVec W M) A k) (deepHorizStep W B k) +
        frobInner (deepHorizStep W A k) (deepHorizStepDeriv W (deepGaugeVec W M) B k) =
      2 * frobInner (symPart (deepGaugeRight M k))
            (symPart (deepHorizStep W A k * (deepHorizStep W B k)ᵀ)) -
      2 * frobInner (symPart (deepGaugeLeft M k))
            (symPart ((deepHorizStep W A k)ᵀ * deepHorizStep W B k)) := by
    intro k
    rw [deepHorizStepDeriv_gaugeVec W M A k, deepHorizStepDeriv_gaugeVec W M B k]
    set XA := deepHorizStep W A k
    set XB := deepHorizStep W B k
    set MR := deepGaugeRight M k
    set ML := deepGaugeLeft M k
    have hr1 : frobInner (MRᵀ * XA) XB = Matrix.trace (MRᵀ * (XA * XBᵀ)) := by
      unfold frobInner
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Matrix.trace ((XAᵀ * MR) * XB)
          = Matrix.trace (XB * (XAᵀ * MR)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((XB * XAᵀ) * MR) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (((XB * XAᵀ) * MR)ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace (MRᵀ * (XA * XBᵀ)) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hr2 : frobInner XA (MRᵀ * XB) = Matrix.trace (MRᵀ * (XB * XAᵀ)) := by
      unfold frobInner
      calc Matrix.trace (XAᵀ * (MRᵀ * XB))
          = Matrix.trace ((XAᵀ * MRᵀ) * XB) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (XB * (XAᵀ * MRᵀ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((XB * XAᵀ) * MRᵀ) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (MRᵀ * (XB * XAᵀ)) := Matrix.trace_mul_comm _ _
    have hl1 : frobInner (XA * MLᵀ) XB = Matrix.trace (MLᵀ * (XBᵀ * XA)) := by
      unfold frobInner
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Matrix.trace ((ML * XAᵀ) * XB)
          = Matrix.trace (ML * (XAᵀ * XB)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((ML * (XAᵀ * XB))ᵀ) := (Matrix.trace_transpose _).symm
        _ = Matrix.trace ((XBᵀ * XA) * MLᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = Matrix.trace (MLᵀ * (XBᵀ * XA)) := Matrix.trace_mul_comm _ _
    have hl2 : frobInner XA (XB * MLᵀ) = Matrix.trace (MLᵀ * (XAᵀ * XB)) := by
      unfold frobInner
      calc Matrix.trace (XAᵀ * (XB * MLᵀ))
          = Matrix.trace ((XAᵀ * XB) * MLᵀ) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace (MLᵀ * (XAᵀ * XB)) := Matrix.trace_mul_comm _ _
    have hsplit_sub :
        frobInner (MRᵀ * XA - XA * MLᵀ) XB + frobInner XA (MRᵀ * XB - XB * MLᵀ) =
        (frobInner (MRᵀ * XA) XB + frobInner XA (MRᵀ * XB)) -
          (frobInner (XA * MLᵀ) XB + frobInner XA (XB * MLᵀ)) := by
      unfold frobInner
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      ring
    have hsymR :
        Matrix.trace (MRᵀ * (XA * XBᵀ)) + Matrix.trace (MRᵀ * (XB * XAᵀ)) =
          2 * frobInner (symPart MR) (symPart (XA * XBᵀ)) := by
      rw [frobInner_symPart_left (symPart MR) (XA * XBᵀ) (symPart_transpose _)]
      have hT : Matrix.trace (MRᵀ * (XB * XAᵀ)) = Matrix.trace (MR * (XA * XBᵀ)) := by
        rw [← Matrix.trace_transpose]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact Matrix.trace_mul_comm _ _
      unfold frobInner symPart
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, hT]
      ring
    have hsymL :
        Matrix.trace (MLᵀ * (XBᵀ * XA)) + Matrix.trace (MLᵀ * (XAᵀ * XB)) =
          2 * frobInner (symPart ML) (symPart (XAᵀ * XB)) := by
      rw [frobInner_symPart_left (symPart ML) (XAᵀ * XB) (symPart_transpose _)]
      have hT : Matrix.trace (MLᵀ * (XBᵀ * XA)) = Matrix.trace (ML * (XAᵀ * XB)) := by
        rw [← Matrix.trace_transpose]
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        exact Matrix.trace_mul_comm _ _
      unfold frobInner symPart
      simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
        Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, hT]
      ring
    rw [hsplit_sub, hr1, hr2, hl1, hl2, hsymR, hsymL]
  unfold deepNTK2Deriv
  simp_rw [hk]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hRsum :
      (∑ k : Fin (m + 1),
        frobInner (symPart (deepGaugeRight M k))
          (symPart (deepHorizStep W A k * (deepHorizStep W B k)ᵀ))) =
      ∑ j : Fin m,
        frobInner (gaugeSymPart M j)
          (symPart (deepHorizStep W A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
            (deepHorizStep W B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [deepGaugeRight_last, symPart, Matrix.transpose_zero, add_zero, smul_zero,
      frobInner, Matrix.zero_mul, Matrix.trace_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcs : j.castSucc = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl
    rw [hcs, deepGaugeRight_mk_castSucc]
    rfl
  have hLsum :
      (∑ k : Fin (m + 1),
        frobInner (symPart (deepGaugeLeft M k))
          (symPart ((deepHorizStep W A k)ᵀ * deepHorizStep W B k))) =
      ∑ j : Fin m,
        frobInner (gaugeSymPart M j)
          (symPart ((deepHorizStep W A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
            deepHorizStep W B ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
    rw [Fin.sum_univ_succ]
    simp only [deepGaugeLeft_zero, symPart, Matrix.transpose_zero, add_zero, smul_zero,
      frobInner, Matrix.zero_mul, Matrix.trace_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsc : j.succ = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := rfl
    rw [hsc, deepGaugeLeft_mk_succ]
    rfl
  rw [hRsum, hLsum, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold deepDelta symPart frobInner
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]
  ring

/-- **Universal `∏ O(d_{j+1})` NTK Invariance**: Along ANY skew-symmetric gauge vector `Z_{M_a}`,
`L_{Z_{M_a}} K^{(2)}(A, B) = 0` identically — even at unbalanced, rank-deficient, and rectangular
networks of arbitrary depth `L`! -/
theorem deepNTK2Deriv_skew_gauge_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (hskew : ∀ j : Fin m, (M j)ᵀ = -M j)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B = 0 := by
  rw [deepNTK2Deriv_gaugeVec_eq_moment]
  have h0 : ∀ j : Fin m, gaugeSymPart M j = 0 := fun j => by
    simp [gaugeSymPart, symPart, hskew j]
  simp [h0, frobInner]

/-- Only the symmetric gauge component `M_{j,s}` can change `K^{(2)}(A, B)`. -/
theorem deepNTK2Deriv_gaugeVec_eq_symPart
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B =
      deepNTK2Deriv W (deepGaugeVec W (gaugeSymPart M)) A B := by
  rw [deepNTK2Deriv_gaugeVec_eq_moment, deepNTK2Deriv_gaugeVec_eq_moment]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hidem : gaugeSymPart (gaugeSymPart M) j = gaugeSymPart M j := by
    change symPart (symPart (M j)) = symPart (M j)
    calc symPart (symPart (M j))
        = (2⁻¹ : ℝ) • (symPart (M j) + (symPart (M j))ᵀ) := rfl
      _ = (2⁻¹ : ℝ) • (symPart (M j) + symPart (M j)) := by rw [symPart_transpose]
      _ = symPart (M j) := by rw [← two_smul ℝ, smul_smul]; norm_num
  rw [hidem]

/-- **Universal Orthogonality `S⁺ ⊥ ∏ so(d_{j+1})`**: Any vector `Splus` satisfying C04's identity
`L_V K^{(2)}(A, B) = 2 ⟨V, S⁺(A, B)⟩_F` on gauge vectors is strictly orthogonal to every
skew-symmetric gauge vector `Z_{M_a}` (even when unbalanced!). -/
theorem vertCouplingPlus_orth_skew_gauge
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ M : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W M) A B = 2 * deepFrobInner (deepGaugeVec W M) Splus)
    (M : GaugeTuple m dims ℝ) (hskew : ∀ j : Fin m, (M j)ᵀ = -M j) :
    deepFrobInner (deepGaugeVec W M) Splus = 0 := by
  have h := hC04 M
  rw [deepNTK2Deriv_skew_gauge_eq_zero W M hskew A B] at h
  linarith

/-- **Exact `S⁺` Imbalance-Moment Law (Bridging C04 + E02 + E09)**:
If `Splus` satisfies C04's law `L_{Z_M} K^{(2)}(A, B) = 2 ⟨Z_M, Splus⟩_F` on gauge vectors,
then **unconditionally** (no full-rank, balance, or gauge-membership hypothesis!),
`D C_j[Splus] = -2 Δ_j(A, B)` for every internal boundary `j : Fin m`! -/
theorem vertCouplingPlus_dImbalance_eq_neg_two_delta
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ M : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W M) A B = 2 * deepFrobInner (deepGaugeVec W M) Splus)
    (j : Fin m) :
    deepDImbalance W Splus j = -(2 : ℝ) • deepDelta W A B j := by
  have hpair : ∀ Ms : Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) ℝ,
      Msᵀ = Ms →
      frobInner Ms (deepDImbalance W Splus j) =
        frobInner Ms (-(2 : ℝ) • deepDelta W A B j) := by
    intro Ms hMs
    let M : GaugeTuple m dims ℝ := fun i =>
      if h : i = j then h ▸ Ms else 0
    have hMsym : ∀ i : Fin m, (M i)ᵀ = M i := by
      intro i
      by_cases h : i = j
      · subst h; simp [M, hMs]
      · simp [M, h]
    have hgauge_sym : gaugeSymPart M = M := by
      funext i
      unfold gaugeSymPart symPart
      rw [hMsym i, ← two_smul ℝ, smul_smul]
      norm_num
    have hmom := moment_map_adjoint_identity W Splus M hMsym
    have hc := hC04 M
    rw [deepNTK2Deriv_gaugeVec_eq_moment, hgauge_sym] at hc
    have hinner : deepFrobInner (deepGaugeVec W M) Splus =
        ∑ i : Fin m, frobInner (M i) (deepDelta W A B i) := by linarith
    rw [hinner] at hmom
    have hsumL : (∑ i : Fin m, frobInner (M i) (deepDImbalance W Splus i)) =
        frobInner Ms (deepDImbalance W Splus j) := by
      rw [Finset.sum_eq_single j]
      · simp [M]
      · intro i _ hne; simp [M, hne, frobInner]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hsumR : (∑ i : Fin m, frobInner (M i) (deepDelta W A B i)) =
        frobInner Ms (deepDelta W A B j) := by
      rw [Finset.sum_eq_single j]
      · simp [M]
      · intro i _ hne; simp [M, hne, frobInner]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hsumL, hsumR] at hmom
    rw [hmom]
    simp only [frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  let E := deepDImbalance W Splus j - (-(2 : ℝ) • deepDelta W A B j)
  have hEsym : Eᵀ = E := by
    have hDC_sym : (deepDImbalance W Splus j)ᵀ = deepDImbalance W Splus j := by
      unfold deepDImbalance
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose]
      abel
    simp only [E, Matrix.transpose_sub, Matrix.transpose_smul, hDC_sym, deepDelta_transpose]
  have h0 : frobInner E E = 0 := by
    have hp := hpair E hEsym
    unfold E
    simp only [frobInner, Matrix.mul_sub, Matrix.trace_sub] at hp ⊢
    linarith
  exact sub_eq_zero.mp (eq_zero_of_frobInner_self_eq_zero h0)

/-! ### 3. Universal Balanced Zero-Holonomy-Drift Theorem (Any Depth `L`, Zero Rank Assumption) -/

private lemma deepHorizStepDeriv_zero
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A : Matrix (Fin (dims L)) (Fin (dims 0)) R) (k : Fin L) :
    deepHorizStepDeriv W 0 A k = 0 := by
  have hp0 : ∀ i hi, prefixProdDeriv W (0 : DeepWeights L dims R) i hi = 0 := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih => intro hi; simp [prefixProdDeriv, ih (Nat.le_of_lt hi)]
  have hs0 : ∀ d i (h : i + d = L),
      suffixProdDeriv W (0 : DeepWeights L dims R) i (by omega) = 0 := by
    intro d
    induction d with
    | zero =>
        intro i h
        have : i = L := by omega
        subst this; exact suffixProdDeriv_self W 0
    | succ d ih =>
        intro i h
        have hlt : i < L := by omega
        rw [suffixProdDeriv_step W 0 i hlt, ih (i + 1) (by omega)]
        simp
  unfold deepHorizStepDeriv
  rw [hp0, hs0 (L - (k.val + 1)) (k.val + 1) (by omega)]
  simp

private lemma deepNTK2Deriv_zero
    {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (A B : Matrix (Fin (dims L)) (Fin (dims 0)) R) :
    deepNTK2Deriv W 0 A B = 0 := by
  simp [deepNTK2Deriv, deepHorizStepDeriv_zero, frobInner]

/-- **Universal Balanced Zero-Holonomy-Drift Theorem (C05 + E09 Unification)**:
Whenever all internal boundaries are balanced (`C_j = c_j I`, arbitrary `c_j ∈ ℝ`) and
`[X_U, X_V] = Z_M + X_Q`, the vertical holonomy component causes **identically zero**
second-order NTK drift `L_{Z_M} K^{(2)}(A, B) = 0` for all `A, B` — at EVERY depth `L` and
with **ZERO full-rank assumption**! -/
theorem balanced_deep_holonomy_ntk_drift_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) :
    deepNTK2Deriv W (deepGaugeVec W M) A B = 0 := by
  have hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0 :=
    deepDImbalance_vertPart_eq_zero W U V Q (deepGaugeVec W M) hdecomp
  have hz0 := (balanced_deep_gaugeVec_symPart_eq_zero W M c hbal hDC).1
  rw [deepNTK2Deriv_gaugeVec_eq_symPart, hz0, deepNTK2Deriv_zero]

/-- Corollary in C05's `⟨S⁺, S⁻⟩` form: at every balanced point (any depth `L`, zero rank
assumption), `⟨S⁺(A, B), S⁻(U, V)⟩_F = 0`. -/
theorem balanced_deep_Splus_inner_Sminus_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W Splus : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q)
    (A B : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (hC04 : ∀ N : GaugeTuple m dims ℝ,
      deepNTK2Deriv W (deepGaugeVec W N) A B = 2 * deepFrobInner (deepGaugeVec W N) Splus) :
    deepFrobInner Splus (-(1 / 2 : ℝ) • deepGaugeVec W M) = 0 := by
  have hd := balanced_deep_holonomy_ntk_drift_eq_zero W U V Q M c hbal hdecomp A B
  rw [hC04 M] at hd
  have h0 : deepFrobInner (deepGaugeVec W M) Splus = 0 := by linarith
  rw [deepFrobInner_symm] at h0
  unfold deepFrobInner
  simp only [Pi.smul_apply, frobInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Finset.mul_sum]
  change -(1 / 2 : ℝ) * deepFrobInner Splus (deepGaugeVec W M) = 0
  rw [h0, mul_zero]

/-! ### 4. Sharp Depth Separation for Isotropic Mini-Batch SGD Balancing (`L = 2` vs `L = 3`) -/

/-- Standard matrix unit `E_{ab}` over `ℝ`. -/
def stdMatUnit {p q : ℕ} (a : Fin p) (b : Fin q) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun r c => if r = a ∧ c = b then 1 else 0

private lemma sum_stdMatUnit_mul_mul_transpose {p q : ℕ} (G : Matrix (Fin q) (Fin q) ℝ) :
    (∑ a : Fin p, ∑ b : Fin q, stdMatUnit a b * G * (stdMatUnit a b)ᵀ) =
      Matrix.trace G • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, stdMatUnit,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl, mul_one]
    rw [Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [true_and, if_true, mul_one]
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro h; exact (h (Finset.mem_univ b)).elim
      · intro c _ hcb; simp [hcb]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro a _ har
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => ?_
      have : r ≠ a := fun h => har h.symm
      simp [this]
    · intro h; exact (h (Finset.mem_univ r)).elim
  · rw [if_neg hrs, mul_zero]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => ?_
    by_cases hra : r = a
    · subst hra
      have hsa : s ≠ r := fun h => hrs h.symm
      simp [hsa]
    · simp [hra]

private lemma sum_stdMatUnit_transpose_mul_mul {p q : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    (∑ a : Fin p, ∑ b : Fin q, (stdMatUnit a b)ᵀ * G * stdMatUnit a b) =
      Matrix.trace G • (1 : Matrix (Fin q) (Fin q) ℝ) := by
  have h := sum_stdMatUnit_mul_mul_transpose (p := q) (q := p) G
  have heq : ∀ (a : Fin p) (b : Fin q),
      (stdMatUnit a b)ᵀ = stdMatUnit b a := by
    intro a b; ext r c; simp [stdMatUnit, Matrix.transpose_apply, and_comm]
  have h1 : ∀ (b : Fin q) (a : Fin p),
      (stdMatUnit a b)ᵀ * G * stdMatUnit a b = stdMatUnit b a * G * (stdMatUnit b a)ᵀ := by
    intro b a
    rw [heq a b, ← Matrix.transpose_transpose (stdMatUnit a b), heq a b]
  rw [Finset.sum_comm]
  simp_rw [h1]
  exact h

/-- **Exact Isotropic-Noise Sum of `Δ_j` (Any Depth `L`, Any Rectangular Widths)**:
`∑_{a,b} Δ_j(E_{ab}, E_{ab}) = ‖P_j‖_F² · S_{j+1}ᵀ S_{j+1} - ‖S_{j+2}‖_F² · P_{j+1} P_{j+1}ᵀ`. -/
theorem deepDelta_isotropic_sum_eq
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (j : Fin m) :
    (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        deepDelta W (stdMatUnit a b) (stdMatUnit a b) j) =
      frobInner (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt)))
          (prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt))) •
        ((suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ *
          suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt)) -
      frobInner (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt))
          (suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt)) •
        (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) *
          (prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt))ᵀ) := by
  let Pj := prefixProd W j.val (Nat.le_of_lt (Nat.lt_succ_of_lt j.isLt))
  let Pj1 := prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt)
  let Sj1 := suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt)
  let Sj2 := suffixProd W (j.val + 1 + 1) (Nat.succ_lt_succ j.isLt)
  have hterm : ∀ (a : Fin (dims (m + 1))) (b : Fin (dims 0)),
      deepDelta W (stdMatUnit a b) (stdMatUnit a b) j =
        Sj1ᵀ * (stdMatUnit a b * (Pjᵀ * Pj) * (stdMatUnit a b)ᵀ) * Sj1 -
          Pj1 * ((stdMatUnit a b)ᵀ * (Sj2 * Sj2ᵀ) * stdMatUnit a b) * Pj1ᵀ := by
    intro a b
    rw [deepDelta_self_eq]
    unfold deepHorizStep
    change (Sj1ᵀ * stdMatUnit a b * Pjᵀ) * (Sj1ᵀ * stdMatUnit a b * Pjᵀ)ᵀ -
        (Sj2ᵀ * stdMatUnit a b * Pj1ᵀ)ᵀ * (Sj2ᵀ * stdMatUnit a b * Pj1ᵀ) = _
    congr 1 <;> simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hL : (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        Sj1ᵀ * (stdMatUnit a b * (Pjᵀ * Pj) * (stdMatUnit a b)ᵀ) * Sj1) =
      frobInner Pj Pj • (Sj1ᵀ * Sj1) := by
    calc (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
            Sj1ᵀ * (stdMatUnit a b * (Pjᵀ * Pj) * (stdMatUnit a b)ᵀ) * Sj1)
        = Sj1ᵀ * (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
            stdMatUnit a b * (Pjᵀ * Pj) * (stdMatUnit a b)ᵀ) * Sj1 := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = Sj1ᵀ * (Matrix.trace (Pjᵀ * Pj) • (1 : Matrix (Fin (dims (m + 1))) _ ℝ)) * Sj1 := by
          rw [sum_stdMatUnit_mul_mul_transpose]
      _ = frobInner Pj Pj • (Sj1ᵀ * Sj1) := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
          rfl
  have hR : (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
        Pj1 * ((stdMatUnit a b)ᵀ * (Sj2 * Sj2ᵀ) * stdMatUnit a b) * Pj1ᵀ) =
      frobInner Sj2 Sj2 • (Pj1 * Pj1ᵀ) := by
    calc (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
            Pj1 * ((stdMatUnit a b)ᵀ * (Sj2 * Sj2ᵀ) * stdMatUnit a b) * Pj1ᵀ)
        = Pj1 * (∑ a : Fin (dims (m + 1)), ∑ b : Fin (dims 0),
            (stdMatUnit a b)ᵀ * (Sj2 * Sj2ᵀ) * stdMatUnit a b) * Pj1ᵀ := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = Pj1 * (Matrix.trace (Sj2 * Sj2ᵀ) • (1 : Matrix (Fin (dims 0)) _ ℝ)) * Pj1ᵀ := by
          rw [sum_stdMatUnit_transpose_mul_mul]
      _ = frobInner Sj2 Sj2 • (Pj1 * Pj1ᵀ) := by
          have htrS : Matrix.trace (Sj2 * Sj2ᵀ) = frobInner Sj2 Sj2 := by
            unfold frobInner; exact Matrix.trace_mul_comm _ _
          rw [htrS, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  simp_rw [hterm, Finset.sum_sub_distrib]
  rw [hL, hR]

/-- **Exact `L = 2` Isotropic Mini-Batch SGD Self-Balancing Law**:
For ANY `L = 2` network with `dims 0 = dims 2 = d` (arbitrary hidden width `dims 1`!),
the exact finite-step `O(η²)` isotropic SGD imbalance update is `-η² d C₀` — zero weight decay needed! -/
theorem l2_isotropic_sgd_exact_self_balancing
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d) (h2 : dims 2 = d)
    (W : DeepWeights 2 dims ℝ) (η : ℝ) :
    (∑ a : Fin (dims 2), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (-(η ^ 2 * (d : ℝ))) • deepImbalance W 0 := by
  simp_rw [deepImbalance_horizStep_exact, ← Finset.smul_sum, deepDelta_isotropic_sum_eq]
  have hfP : frobInner (prefixProd W 0 (by decide)) (prefixProd W 0 (by decide)) = (d : ℝ) := by
    simp [prefixProd, frobInner, Matrix.trace, Matrix.diag, h0]
  have hfS : frobInner (suffixProd W 2 (by decide)) (suffixProd W 2 (by decide)) = (d : ℝ) := by
    rw [suffixProd_self]
    simp [frobInner, Matrix.trace, Matrix.diag, h2]
  have hS1 : suffixProd W 1 (by decide) = W ⟨1, Nat.lt_succ_self 1⟩ := by
    rw [suffixProd_step W 1 (by decide), suffixProd_self, Matrix.one_mul]
  have hP1 : prefixProd W 1 (by decide) = W ⟨0, Nat.zero_lt_succ 1⟩ := by
    simp [prefixProd]
  change η ^ 2 • (frobInner (prefixProd W 0 (by decide)) (prefixProd W 0 (by decide)) •
        ((suffixProd W 1 (by decide))ᵀ * suffixProd W 1 (by decide)) -
      frobInner (suffixProd W 2 (by decide)) (suffixProd W 2 (by decide)) •
        (prefixProd W 1 (by decide) * (prefixProd W 1 (by decide))ᵀ)) =
    (-(η ^ 2 * (d : ℝ))) • (W ⟨0, Nat.zero_lt_succ 1⟩ * (W ⟨0, Nat.zero_lt_succ 1⟩)ᵀ -
      (W ⟨1, Nat.lt_succ_self 1⟩)ᵀ * W ⟨1, Nat.lt_succ_self 1⟩)
  rw [hfP, hfS, hS1, hP1, ← smul_sub, smul_smul, ← neg_sub, smul_neg, ← neg_smul]

/-- **Exact `L = 3` Balanced Isotropic Mini-Batch SGD Formula**:
For ANY balanced `L = 3` network (`C₀ = C₁ = 0`) with `dims 0 = d` (arbitrary hidden
widths `dims 1, dims 2` and output width `dims 3`!), setting `G₀ = W₀ W₀ᵀ`, the exact finite-step
`O(η²)` isotropic SGD shift at boundary 0 is `η² (d G₀² - Tr(G₀) G₀)`! -/
theorem l3_balanced_isotropic_sgd_exact_formula
    {dims : ℕ → ℕ} {d : ℕ} (h0 : dims 0 = d)
    (W : DeepWeights 3 dims ℝ) (η : ℝ)
    (hC0 : deepImbalance W 0 = 0) (hC1 : deepImbalance W 1 = 0) :
    let G0 := W 0 * (W 0)ᵀ
    (∑ a : Fin (dims 3), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (η ^ 2) • ((d : ℝ) • (G0 * G0) - Matrix.trace G0 • G0) := by
  intro G0
  have hbal0 : W ⟨0, Nat.zero_lt_succ 2⟩ * (W ⟨0, Nat.zero_lt_succ 2⟩)ᵀ =
      (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
        W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ :=
    sub_eq_zero.mp hC0
  have hbal1 : W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ *
        (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ =
      (W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * W ⟨2, Nat.lt_succ_self 2⟩ :=
    sub_eq_zero.mp hC1
  simp_rw [deepImbalance_horizStep_exact, ← Finset.smul_sum, deepDelta_isotropic_sum_eq]
  have hfP : frobInner (prefixProd W 0 (by decide)) (prefixProd W 0 (by decide)) = (d : ℝ) := by
    simp [prefixProd, frobInner, Matrix.trace, Matrix.diag, h0]
  have hS2 : suffixProd W 2 (by decide) = W ⟨2, Nat.lt_succ_self 2⟩ := by
    rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]
  have hS1 : suffixProd W 1 (by decide) =
      W ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
    rw [suffixProd_step W 1 (by decide), hS2]
  have hP1 : prefixProd W 1 (by decide) = W ⟨0, Nat.zero_lt_succ 2⟩ := by
    simp [prefixProd]
  have hS1G : (suffixProd W 1 (by decide))ᵀ * suffixProd W 1 (by decide) = G0 * G0 := by
    rw [hS1, Matrix.transpose_mul]
    calc (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ * (W ⟨2, Nat.lt_succ_self 2⟩)ᵀ *
            (W ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
        = (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
            ((W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * W ⟨2, Nat.lt_succ_self 2⟩) *
            W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
            simp only [Matrix.mul_assoc]
      _ = (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
            (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ *
              (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ) *
            W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
            rw [← hbal1]
      _ = ((W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
              W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) *
            ((W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
              W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) := by
            simp only [Matrix.mul_assoc]
      _ = G0 * G0 := by rw [← hbal0]; rfl
  have hfS : frobInner (suffixProd W 2 (by decide)) (suffixProd W 2 (by decide)) =
      Matrix.trace G0 := by
    rw [hS2]
    unfold frobInner
    calc Matrix.trace ((W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * W ⟨2, Nat.lt_succ_self 2⟩)
        = Matrix.trace (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ *
            (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ) := by rw [← hbal1]
      _ = Matrix.trace ((W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ *
            W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace G0 := by rw [← hbal0]; rfl
  change η ^ 2 • (frobInner (prefixProd W 0 (by decide)) (prefixProd W 0 (by decide)) •
        ((suffixProd W 1 (by decide))ᵀ * suffixProd W 1 (by decide)) -
      frobInner (suffixProd W 2 (by decide)) (suffixProd W 2 (by decide)) •
        (prefixProd W 1 (by decide) * (prefixProd W 1 (by decide))ᵀ)) = _
  rw [hfP, hS1G, hfS, hP1]
  rfl

/-- For an invertible balanced `L = 3` network (`d ≥ 1`, `IsUnit G₀`), isotropic SGD preserves
boundary-0 balance **if and only if** `G₀` is scalar (all singular values equal!). -/
theorem l3_balanced_isotropic_sgd_zero_iff_scalar
    {dims : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (h0 : dims 0 = d)
    (W : DeepWeights 3 dims ℝ) (η : ℝ) (hη : η ≠ 0)
    (hC0 : deepImbalance W 0 = 0) (hC1 : deepImbalance W 1 = 0)
    (hG : IsUnit (W 0 * (W 0)ᵀ)) :
    (∑ a : Fin (dims 3), ∑ b : Fin (dims 0),
        (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) = 0 ↔
      W 0 * (W 0)ᵀ = (Matrix.trace (W 0 * (W 0)ᵀ) / (d : ℝ)) • 1 := by
  set G0 := W 0 * (W 0)ᵀ
  rw [l3_balanced_isotropic_sgd_exact_formula h0 W η hC0 hC1]
  have hη2 : η ^ 2 ≠ 0 := pow_ne_zero 2 hη
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  constructor
  · intro heq
    have hinner : (d : ℝ) • (G0 * G0) - Matrix.trace G0 • G0 = 0 := by
      have := congrArg (fun X => (η ^ 2)⁻¹ • X) heq
      simpa [smul_smul, hη2] using this
    have hfact : G0 * ((d : ℝ) • G0 - Matrix.trace G0 • 1) = 0 := by
      simpa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hinner
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hG
    have hlin : (d : ℝ) • G0 - Matrix.trace G0 • 1 = 0 := by
      calc (d : ℝ) • G0 - Matrix.trace G0 • 1
          = (G0⁻¹ * G0) * ((d : ℝ) • G0 - Matrix.trace G0 • 1) := by
              rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        _ = G0⁻¹ * (G0 * ((d : ℝ) • G0 - Matrix.trace G0 • 1)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hfact, Matrix.mul_zero]
    have hlin' : (d : ℝ) • G0 = Matrix.trace G0 • 1 := sub_eq_zero.mp hlin
    have := congrArg (fun X => (d : ℝ)⁻¹ • X) hlin'
    simpa [smul_smul, hd0, div_eq_inv_mul] using this
  · intro hsc
    have hmul : (d : ℝ) • (G0 * G0) - Matrix.trace G0 • G0 = 0 := by
      have h1 : (d : ℝ) • G0 = Matrix.trace G0 • 1 := by
        conv_lhs => rw [hsc]
        rw [smul_smul, mul_div_cancel₀ _ hd0]
      calc (d : ℝ) • (G0 * G0) - Matrix.trace G0 • G0
          = G0 * ((d : ℝ) • G0) - Matrix.trace G0 • G0 := by rw [Matrix.mul_smul]
        _ = G0 * (Matrix.trace G0 • 1) - Matrix.trace G0 • G0 := by rw [h1]
        _ = 0 := by simp
    rw [hmul, smul_zero]

/-! ### 5. Exact Pure-Integer / Rational Witnesses (`L = 2` and `L = 3`) -/

private lemma e10_mat2_mul (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl)

private lemma e10_mat2_transpose (a b c d : ℝ) :
    (Matrix.of ![![a, b], ![c, d]])ᵀ = Matrix.of ![![a, c], ![b, d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_add (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] + Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a + e, b + f], ![c + g, d + h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_sub (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] - Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a - e, b - f], ![c - g, d - h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_neg (a b c d : ℝ) :
    -(Matrix.of ![![a, b], ![c, d]]) = Matrix.of ![![-a, -b], ![-c, -d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_smul (s a b c d : ℝ) :
    s • Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![s * a, s * b], ![s * c, s * d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma e10_mat2_of_eq (a b c d a' b' c' d' : ℝ)
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![a', b'], ![c', d']] := by
  subst h1; subst h2; subst h3; subst h4; rfl

private lemma e10_frob_mat2 (a b c d e f g h : ℝ) :
    frobInner (Matrix.of ![![a, b], ![c, d]]) (Matrix.of ![![e, f], ![g, h]]) =
      a * e + b * f + c * g + d * h := by
  rw [frobInner, e10_mat2_transpose, e10_mat2_mul, Matrix.trace_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma e10_horizStep_L2_eq {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 2 dims R) (U : Matrix (Fin (dims 2)) (Fin (dims 0)) R) :
    deepHorizStep W U ⟨0, by decide⟩ = (W ⟨1, by decide⟩)ᵀ * U ∧
    deepHorizStep W U ⟨1, by decide⟩ = U * (W ⟨0, by decide⟩)ᵀ := by
  have hs1 : suffixProd W 1 (by decide) = W ⟨1, by decide⟩ := by
    rw [suffixProd_step W 1 (by decide), suffixProd_self, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · change (suffixProd W 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ = _
    rw [hs1]; simp only [prefixProd, Matrix.transpose_one, Matrix.mul_one]
  · change (suffixProd W 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ = _
    rw [suffixProd_self]; simp only [prefixProd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma e10_bracket_L2_eq {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 2 dims R) (U V : Matrix (Fin (dims 2)) (Fin (dims 0)) R) :
    deepHorizLieBracket W U V ⟨0, by decide⟩ =
      W ⟨0, by decide⟩ * (Uᵀ * V - Vᵀ * U) ∧
    deepHorizLieBracket W U V ⟨1, by decide⟩ =
      (V * Uᵀ - U * Vᵀ) * W ⟨1, by decide⟩ := by
  have hXU := e10_horizStep_L2_eq W U
  have hXV := e10_horizStep_L2_eq W V
  have hs2 : ∀ dW : DeepWeights 2 dims R, suffixProdDeriv W dW 2 (by decide) = 0 :=
    fun dW => suffixProdDeriv_self W dW
  have hs1 : ∀ dW : DeepWeights 2 dims R,
      suffixProdDeriv W dW 1 (by decide) = dW ⟨1, by decide⟩ := by
    intro dW
    rw [suffixProdDeriv_step W dW 1 (by decide), hs2, suffixProd_self]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
  refine ⟨?_, ?_⟩
  · change (suffixProdDeriv W (deepHorizStep W U) 1 (by decide))ᵀ * V *
        (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * V *
        (prefixProdDeriv W (deepHorizStep W U) 0 (by decide))ᵀ -
      ((suffixProdDeriv W (deepHorizStep W V) 1 (by decide))ᵀ * U *
        (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * U *
        (prefixProdDeriv W (deepHorizStep W V) 0 (by decide))ᵀ) = _
    rw [hs1, hs1, hXU.2, hXV.2]
    simp only [prefixProd, prefixProdDeriv, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.transpose_one, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_sub, Matrix.mul_assoc]
  · change (suffixProdDeriv W (deepHorizStep W U) 2 (by decide))ᵀ * V *
        (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * V *
        (prefixProdDeriv W (deepHorizStep W U) 1 (by decide))ᵀ -
      ((suffixProdDeriv W (deepHorizStep W V) 2 (by decide))ᵀ * U *
        (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * U *
        (prefixProdDeriv W (deepHorizStep W V) 1 (by decide))ᵀ) = _
    rw [hs2, hs2, suffixProd_self]
    simp only [prefixProd, prefixProdDeriv, Matrix.transpose_zero, Matrix.zero_mul, zero_add,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_zero, add_zero, Matrix.mul_one]
    rw [hXU.1, hXV.1]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc]

private lemma e10_horizStep_L3_eq {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R) (U : Matrix (Fin (dims 3)) (Fin (dims 0)) R) :
    deepHorizStep W U ⟨0, Nat.zero_lt_succ 2⟩ =
      (W ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ * U ∧
    deepHorizStep W U ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ =
      (W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * U * (W ⟨0, Nat.zero_lt_succ 2⟩)ᵀ ∧
    deepHorizStep W U ⟨2, Nat.lt_succ_self 2⟩ =
      U * (W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * W ⟨0, Nat.zero_lt_succ 2⟩)ᵀ := by
  have hs2 : suffixProd W 2 (by decide) = W ⟨2, Nat.lt_succ_self 2⟩ := by
    rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]
  have hs1 : suffixProd W 1 (by decide) =
      W ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
    rw [suffixProd_step W 1 (by decide), hs2]
  refine ⟨?_, ?_, ?_⟩
  · change (suffixProd W 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ = _
    rw [hs1]; simp only [prefixProd, Matrix.transpose_one, Matrix.mul_one]
  · change (suffixProd W 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ = _
    rw [hs2]; simp only [prefixProd, Matrix.mul_one]
  · change (suffixProd W 3 (le_refl 3))ᵀ * U * (prefixProd W 2 (by decide))ᵀ = _
    rw [suffixProd_self]; simp only [prefixProd, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private lemma e10_bracket_L3_eq {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R) (U V : Matrix (Fin (dims 3)) (Fin (dims 0)) R) :
    let dW_U := deepHorizStep W U
    let dW_V := deepHorizStep W V
    (deepHorizLieBracket W U V ⟨0, Nat.zero_lt_succ 2⟩ =
      (dW_U ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ +
        W ⟨2, Nat.lt_succ_self 2⟩ * dW_U ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ * V -
      (dW_V ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ +
        W ⟨2, Nat.lt_succ_self 2⟩ * dW_V ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)ᵀ * U) ∧
    (deepHorizLieBracket W U V ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ =
      ((dW_U ⟨2, Nat.lt_succ_self 2⟩)ᵀ * V * (W ⟨0, Nat.zero_lt_succ 2⟩)ᵀ +
        (W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * V * (dW_U ⟨0, Nat.zero_lt_succ 2⟩)ᵀ) -
      ((dW_V ⟨2, Nat.lt_succ_self 2⟩)ᵀ * U * (W ⟨0, Nat.zero_lt_succ 2⟩)ᵀ +
        (W ⟨2, Nat.lt_succ_self 2⟩)ᵀ * U * (dW_V ⟨0, Nat.zero_lt_succ 2⟩)ᵀ)) ∧
    (deepHorizLieBracket W U V ⟨2, Nat.lt_succ_self 2⟩ =
      V * (dW_U ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * W ⟨0, Nat.zero_lt_succ 2⟩ +
        W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * dW_U ⟨0, Nat.zero_lt_succ 2⟩)ᵀ -
      U * (dW_V ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * W ⟨0, Nat.zero_lt_succ 2⟩ +
        W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * dW_V ⟨0, Nat.zero_lt_succ 2⟩)ᵀ) := by
  intro dW_U dW_V
  have hs3 : ∀ dW : DeepWeights 3 dims R, suffixProdDeriv W dW 3 (le_refl 3) = 0 :=
    fun dW => suffixProdDeriv_self W dW
  have hs2 : ∀ dW : DeepWeights 3 dims R,
      suffixProdDeriv W dW 2 (by decide) = dW ⟨2, Nat.lt_succ_self 2⟩ := by
    intro dW
    rw [suffixProdDeriv_step W dW 2 (by decide), hs3, suffixProd_self]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add]
  have hs1 : ∀ dW : DeepWeights 3 dims R,
      suffixProdDeriv W dW 1 (by decide) =
        dW ⟨2, Nat.lt_succ_self 2⟩ * W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ +
          W ⟨2, Nat.lt_succ_self 2⟩ * dW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ := by
    intro dW
    rw [suffixProdDeriv_step W dW 1 (by decide), hs2, suffixProd_step W 2 (by decide),
      suffixProd_self, Matrix.one_mul]
  have hp2 : ∀ dW : DeepWeights 3 dims R,
      prefixProdDeriv W dW 2 (by decide) =
        dW ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * W ⟨0, Nat.zero_lt_succ 2⟩ +
          W ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ * dW ⟨0, Nat.zero_lt_succ 2⟩ := by
    intro dW
    simp only [prefixProdDeriv, prefixProd, Matrix.mul_zero, add_zero, Matrix.mul_one]
  have hs2_val : suffixProd W 2 (by decide) = W ⟨2, Nat.lt_succ_self 2⟩ := by
    rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · change (suffixProdDeriv W dW_U 1 (by decide))ᵀ * V * (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * V * (prefixProdDeriv W dW_U 0 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * U * (prefixProdDeriv W dW_V 0 (by decide))ᵀ) = _
    rw [hs1, hs1]
    simp only [prefixProd, prefixProdDeriv, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.transpose_one, Matrix.mul_one]
  · change (suffixProdDeriv W dW_U 2 (by decide))ᵀ * V * (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * V * (prefixProdDeriv W dW_U 1 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * U * (prefixProdDeriv W dW_V 1 (by decide))ᵀ) = _
    rw [hs2, hs2, hs2_val]
    simp only [prefixProd, prefixProdDeriv, Matrix.mul_zero, add_zero, Matrix.mul_one]
  · change (suffixProdDeriv W dW_U 3 (le_refl 3))ᵀ * V * (prefixProd W 2 (by decide))ᵀ +
      (suffixProd W 3 (le_refl 3))ᵀ * V * (prefixProdDeriv W dW_U 2 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 3 (le_refl 3))ᵀ * U * (prefixProd W 2 (by decide))ᵀ +
      (suffixProd W 3 (le_refl 3))ᵀ * U * (prefixProdDeriv W dW_V 2 (by decide))ᵀ) = _
    rw [hs3, hs3, suffixProd_self, hp2, hp2]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, zero_add, Matrix.transpose_one,
      Matrix.one_mul]

/-- **Witness 1 (`L = 2` Balanced Closure Paradox)**:
At the balanced point `W₁ = W₂ = diag(2, 1)` (`C₀ = 0`), the symmetric coupling tensor is
**strictly nonzero** transversely (`Δ₀(A, A) = [[4, -2], [-2, -1]] ≠ 0` and
`L_{Z_{M_s}} K^{(2)}(A, A) = -8 ≠ 0` for `M_s = [[0, 1], [1, 0]]`), yet **every** vertical
holonomy vector `Z_M` tangent to `{C₀ = 0}` produces `L_{Z_M} K^{(2)}(A, A) = 0`! -/
theorem l2_balanced_closure_paradox_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 2 dims ℝ := ![D, D]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let Ms : GaugeTuple 1 dims ℝ := ![Matrix.of ![![0, 1], ![1, 0]]]
    deepImbalance W 0 = 0 ∧
    deepDelta W A A 0 = Matrix.of ![![4, -2], ![-2, -1]] ∧
    deepNTK2Deriv W (deepGaugeVec W Ms) A A = -8 ∧
    (∀ M : GaugeTuple 1 dims ℝ,
      deepDImbalance W (deepGaugeVec W M) 0 = 0 →
      deepNTK2Deriv W (deepGaugeVec W M) A A = 0) := by
  intro dims D W A Ms
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = D := rfl
  have hbal : deepImbalance W 0 = 0 := by
    change D * Dᵀ - Dᵀ * D = 0
    dsimp only [dims, D]
    simp only [e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hXA := e10_horizStep_L2_eq W A
  have hDelta : deepDelta W A A 0 = Matrix.of ![![4, -2], ![-2, -1]] := by
    rw [deepDelta_self_eq]
    change deepHorizStep W A ⟨0, by decide⟩ * (deepHorizStep W A ⟨0, by decide⟩)ᵀ -
        (deepHorizStep W A ⟨1, by decide⟩)ᵀ * deepHorizStep W A ⟨1, by decide⟩ = _
    rw [hXA.1, hXA.2, hW0, hW1]
    dsimp only [dims, D, A]
    simp only [e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    apply e10_mat2_of_eq <;> norm_num
  have hderiv : deepNTK2Deriv W (deepGaugeVec W Ms) A A = -8 := by
    rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_one, hDelta]
    have hsym : gaugeSymPart Ms 0 = Matrix.of ![![0, 1], ![1, 0]] := by
      change (2⁻¹ : ℝ) •
          (Matrix.of ![![0, 1], ![1, 0]] + (Matrix.of ![![0, 1], ![1, 0]])ᵀ) =
        Matrix.of ![![0, 1], ![1, 0]]
      dsimp only [dims]
      rw [e10_mat2_transpose]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [hsym, e10_frob_mat2]
    norm_num
  refine ⟨hbal, hDelta, hderiv, ?_⟩
  intro M hDC
  have hz := (balanced_deep_gaugeVec_symPart_eq_zero W M (fun _ => 0)
    (fun j => by fin_cases j; simp [hbal]) (fun j => by fin_cases j; exact hDC)).1
  rw [deepNTK2Deriv_gaugeVec_eq_symPart, hz, deepNTK2Deriv_zero]

/-- **Witness 2 (`L = 2` Unbalanced Non-Zero Holonomy NTK Shift)**:
At `W₁ = diag(2, 1), W₂ = I₂` with loop `(U = E₀₀, V = E₀₁ + E₁₀)`:
`[X_U, X_V] = Z_M + X_Q` produces exact non-zero holonomy shifts
`L_{Z_M} K^{(2)}(U, V) = 9/10`, `L_{Z_M} K^{(2)}(E₀₀+E₀₁, E₀₀+E₀₁) = 18/5`,
and `L_{Z_M} K^{(2)}(E₀₀+E₁₀, E₀₀+E₁₀) = -9/5`! -/
theorem l2_unbalanced_holonomy_ntk_shift_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 2 dims ℝ := ![D, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    let M : GaugeTuple 1 dims ℝ := ![Matrix.of ![![0, -3 / 2], ![3 / 5, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 5, 0]]
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    deepNTK2Deriv W (deepGaugeVec W M) U V = 9 / 10 ∧
    deepNTK2Deriv W (deepGaugeVec W M) A A = 18 / 5 ∧
    deepNTK2Deriv W (deepGaugeVec W M) B B = -9 / 5 := by
  intro dims D I2 W U V A B M Q
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = I2 := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -3 / 2], ![3 / 5, 0]] := rfl
  have hbr := e10_bracket_L2_eq W U V
  have hXQ := e10_horizStep_L2_eq W Q
  have hZ := deepGaugeVec_eq_C02 W M
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hZ.1, hXQ.1, hW0, hW1, hM0]
      unfold gaugeVec1
      dsimp only [dims, D, I2, U, V, Q]
      simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub,
        e10_mat2_neg]
      apply e10_mat2_of_eq <;> norm_num
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2, hZ.2, hXQ.2, hW0, hW1, hM0]
      unfold gaugeVec2
      dsimp only [dims, D, I2, U, V, Q]
      simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub]
      apply e10_mat2_of_eq <;> norm_num
  have hMsym : gaugeSymPart M 0 = Matrix.of ![![0, -9 / 20], ![-9 / 20, 0]] := by
    change (2⁻¹ : ℝ) •
        (Matrix.of ![![0, -3 / 2], ![3 / 5, 0]] + (Matrix.of ![![0, -3 / 2], ![3 / 5, 0]])ᵀ) =
      Matrix.of ![![0, -9 / 20], ![-9 / 20, 0]]
    dsimp only [dims]
    rw [e10_mat2_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hdecomp, ?_, ?_, ?_⟩
  · rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_one, hMsym]
    have hXU := e10_horizStep_L2_eq W U
    have hXV := e10_horizStep_L2_eq W V
    have hD : deepDelta W U V 0 =
        symPart (deepHorizStep W U ⟨0, by decide⟩ * (deepHorizStep W V ⟨0, by decide⟩)ᵀ -
          (deepHorizStep W U ⟨1, by decide⟩)ᵀ * deepHorizStep W V ⟨1, by decide⟩) := rfl
    rw [hD, symPart, hXU.1, hXU.2, hXV.1, hXV.2, hW0, hW1]
    dsimp only [dims, D, I2, U, V]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub,
      e10_mat2_smul]
    rw [e10_frob_mat2]; norm_num
  · rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_one, hMsym]
    have hXA := e10_horizStep_L2_eq W A
    have hD : deepDelta W A A 0 =
        deepHorizStep W A ⟨0, by decide⟩ * (deepHorizStep W A ⟨0, by decide⟩)ᵀ -
          (deepHorizStep W A ⟨1, by decide⟩)ᵀ * deepHorizStep W A ⟨1, by decide⟩ :=
      deepDelta_self_eq W A 0
    rw [hD, hXA.1, hXA.2, hW0, hW1]
    dsimp only [dims, D, I2, A]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    rw [e10_frob_mat2]; norm_num
  · rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_one, hMsym]
    have hXB := e10_horizStep_L2_eq W B
    have hD : deepDelta W B B 0 =
        deepHorizStep W B ⟨0, by decide⟩ * (deepHorizStep W B ⟨0, by decide⟩)ᵀ -
          (deepHorizStep W B ⟨1, by decide⟩)ᵀ * deepHorizStep W B ⟨1, by decide⟩ :=
      deepDelta_self_eq W B 0
    rw [hD, hXB.1, hXB.2, hW0, hW1]
    dsimp only [dims, D, I2, B]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    rw [e10_frob_mat2]; norm_num

/-- **Witness 3 (`L = 3` Unbalanced Pure-Integer Opposite-Sign Self-NTK Holonomy Shifts)**:
Reusing E09 Witness 4 (`W₀ = diag(2, 1), W₁ = W₂ = I₂`, `C₀ = diag(3, 0), C₁ = 0`,
`U = E₀₀, V = E₀₁ + E₁₀`), the control loop shifts the self-NTK by **exact pure integers**
of opposite sign: `+16` along `A = E₀₀ + E₀₁` (`⟨S⁺, S⁻⟩ = -4`) and `-16` along
`B = E₀₀ + E₁₀` (`⟨S⁺, S⁻⟩ = +4`)! -/
theorem l3_unbalanced_self_ntk_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![D, I2, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4 / 3, 0]], Matrix.of ![![0, -5], ![11 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2 / 3, 0]]
    deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    deepImbalance W 1 = 0 ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    deepNTK2Deriv W (deepGaugeVec W M) A A = 16 ∧
    deepNTK2Deriv W (deepGaugeVec W M) B B = -16 := by
  intro dims D I2 W U V A B M Q
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = I2 := rfl
  have hW2 : W ⟨2, by decide⟩ = I2 := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -4], ![4 / 3, 0]] := rfl
  have hM1 : M ⟨1, by decide⟩ = Matrix.of ![![0, -5], ![11 / 3, 0]] := rfl
  have hC0 : deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] := by
    change D * Dᵀ - I2ᵀ * I2 = Matrix.of ![![3, 0], ![0, 0]]
    dsimp only [dims, D, I2]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    apply e10_mat2_of_eq <;> norm_num
  have hC1 : deepImbalance W 1 = 0 := by
    change I2 * I2ᵀ - I2ᵀ * I2 = 0
    dsimp only [dims, I2]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hbr := e10_bracket_L3_eq W U V
  have hXU := e10_horizStep_L3_eq W U
  have hXV := e10_horizStep_L3_eq W V
  have hXQ := e10_horizStep_L3_eq W Q
  have hZ0 : deepGaugeVec W M ⟨0, by decide⟩ = -(M ⟨0, by decide⟩ * W ⟨0, by decide⟩) := by
    change W ⟨0, by decide⟩ * deepGaugeLeft M ⟨0, by decide⟩ -
      deepGaugeRight M ⟨0, by decide⟩ * W ⟨0, by decide⟩ = _
    have hL : deepGaugeLeft M ⟨0, by decide⟩ = 0 := deepGaugeLeft_mk_zero M (by decide)
    have hR : deepGaugeRight M ⟨0, by decide⟩ = M ⟨0, by decide⟩ :=
      deepGaugeRight_mk_castSucc M ⟨0, by decide⟩
    rw [hL, hR, Matrix.mul_zero, zero_sub]
  have hZ1 : deepGaugeVec W M ⟨1, by decide⟩ =
      W ⟨1, by decide⟩ * M ⟨0, by decide⟩ - M ⟨1, by decide⟩ * W ⟨1, by decide⟩ := by
    change W ⟨1, by decide⟩ * deepGaugeLeft M ⟨1, by decide⟩ -
      deepGaugeRight M ⟨1, by decide⟩ * W ⟨1, by decide⟩ = _
    have hL : deepGaugeLeft M ⟨1, by decide⟩ = M ⟨0, by decide⟩ :=
      deepGaugeLeft_mk_succ M ⟨0, by decide⟩
    have hR : deepGaugeRight M ⟨1, by decide⟩ = M ⟨1, by decide⟩ :=
      deepGaugeRight_mk_castSucc M ⟨1, by decide⟩
    rw [hL, hR]
  have hZ2 : deepGaugeVec W M ⟨2, by decide⟩ = W ⟨2, by decide⟩ * M ⟨1, by decide⟩ := by
    change W ⟨2, by decide⟩ * deepGaugeLeft M ⟨2, by decide⟩ -
      deepGaugeRight M ⟨2, by decide⟩ * W ⟨2, by decide⟩ = _
    have hL : deepGaugeLeft M ⟨2, by decide⟩ = M ⟨1, by decide⟩ :=
      deepGaugeLeft_mk_succ M ⟨1, by decide⟩
    have hR : deepGaugeRight M ⟨2, by decide⟩ = 0 := deepGaugeRight_mk_last M (by decide)
    rw [hL, hR, Matrix.zero_mul, sub_zero]
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hZ0, hXQ.1, hW0, hW1, hW2, hM0]
      dsimp only [dims, D, I2, U, V, Q]
      simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub,
        e10_mat2_neg]
      apply e10_mat2_of_eq <;> norm_num
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hZ1, hXQ.2.1, hW0, hW1, hW2, hM0, hM1]
      dsimp only [dims, D, I2, U, V, Q]
      simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub]
      apply e10_mat2_of_eq <;> norm_num
    · change deepHorizLieBracket W U V ⟨2, by decide⟩ =
        deepGaugeVec W M ⟨2, by decide⟩ + deepHorizStep W Q ⟨2, by decide⟩
      rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hZ2, hXQ.2.2, hW0, hW1, hW2, hM1]
      dsimp only [dims, D, I2, U, V, Q]
      simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_add, e10_mat2_sub]
      apply e10_mat2_of_eq <;> norm_num
  have hMs0 : gaugeSymPart M 0 = Matrix.of ![![0, -4 / 3], ![-4 / 3, 0]] := by
    change (2⁻¹ : ℝ) •
        (Matrix.of ![![0, -4], ![4 / 3, 0]] + (Matrix.of ![![0, -4], ![4 / 3, 0]])ᵀ) =
      Matrix.of ![![0, -4 / 3], ![-4 / 3, 0]]
    dsimp only [dims]
    rw [e10_mat2_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hMs1 : gaugeSymPart M 1 = Matrix.of ![![0, -2 / 3], ![-2 / 3, 0]] := by
    change (2⁻¹ : ℝ) •
        (Matrix.of ![![0, -5], ![11 / 3, 0]] + (Matrix.of ![![0, -5], ![11 / 3, 0]])ᵀ) =
      Matrix.of ![![0, -2 / 3], ![-2 / 3, 0]]
    dsimp only [dims]
    rw [e10_mat2_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨hC0, hC1, hdecomp, ?_, ?_⟩
  · rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_two, hMs0, hMs1]
    have hXA := e10_horizStep_L3_eq W A
    have hD0 : deepDelta W A A 0 =
        deepHorizStep W A ⟨0, by decide⟩ * (deepHorizStep W A ⟨0, by decide⟩)ᵀ -
          (deepHorizStep W A ⟨1, by decide⟩)ᵀ * deepHorizStep W A ⟨1, by decide⟩ :=
      deepDelta_self_eq W A 0
    have hD1 : deepDelta W A A 1 =
        deepHorizStep W A ⟨1, by decide⟩ * (deepHorizStep W A ⟨1, by decide⟩)ᵀ -
          (deepHorizStep W A ⟨2, by decide⟩)ᵀ * deepHorizStep W A ⟨2, by decide⟩ :=
      deepDelta_self_eq W A 1
    rw [hD0, hD1, hXA.1, hXA.2.1, hXA.2.2, hW0, hW1, hW2]
    dsimp only [dims, D, I2, A]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    rw [e10_frob_mat2, e10_frob_mat2]; norm_num
  · rw [deepNTK2Deriv_gaugeVec_eq_moment, Fin.sum_univ_two, hMs0, hMs1]
    have hXB := e10_horizStep_L3_eq W B
    have hD0 : deepDelta W B B 0 =
        deepHorizStep W B ⟨0, by decide⟩ * (deepHorizStep W B ⟨0, by decide⟩)ᵀ -
          (deepHorizStep W B ⟨1, by decide⟩)ᵀ * deepHorizStep W B ⟨1, by decide⟩ :=
      deepDelta_self_eq W B 0
    have hD1 : deepDelta W B B 1 =
        deepHorizStep W B ⟨1, by decide⟩ * (deepHorizStep W B ⟨1, by decide⟩)ᵀ -
          (deepHorizStep W B ⟨2, by decide⟩)ᵀ * deepHorizStep W B ⟨2, by decide⟩ :=
      deepDelta_self_eq W B 1
    rw [hD0, hD1, hXB.1, hXB.2.1, hXB.2.2, hW0, hW1, hW2]
    dsimp only [dims, D, I2, B]
    simp only [e10_mat2_one, e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    rw [e10_frob_mat2, e10_frob_mat2]; norm_num

/-- **Witness 4 (`L = 3` Balanced Isotropic SGD Breaks Balance)**:
Unlike `L = 2` (where isotropic SGD strictly balances every network via `-η² d C₀`),
at `L = 3` starting from the perfectly balanced non-scalar network `W₀ = W₁ = W₂ = diag(2, 1)`
(`C₀ = C₁ = 0`), isotropic mini-batch SGD breaks balance immediately by
`η² diag(12, -3)` at boundary 0 and `η² diag(-12, 3)` at boundary 1! -/
theorem l3_balanced_iso_sgd_breaks_balance_witness (η : ℝ) :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    deepImbalance W 0 = 0 ∧
    deepImbalance W 1 = 0 ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (η ^ 2) • Matrix.of ![![12, 0], ![0, -3]] ∧
    (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 1 - deepImbalance W 1)) =
      (η ^ 2) • Matrix.of ![![-12, 0], ![0, 3]] := by
  intro dims D W
  have hC0 : deepImbalance W 0 = 0 := by
    change D * Dᵀ - Dᵀ * D = 0
    dsimp only [dims, D]
    simp only [e10_mat2_transpose, e10_mat2_mul, e10_mat2_sub]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hC1 : deepImbalance W 1 = 0 := hC0
  have h0_eq : (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 0 - deepImbalance W 0)) =
      (η ^ 2) • Matrix.of ![![12, 0], ![0, -3]] := by
    rw [l3_balanced_isotropic_sgd_exact_formula (d := 2) rfl W η hC0 hC1]
    congr 1
    change (2 : ℝ) • ((D * Dᵀ) * (D * Dᵀ)) - Matrix.trace (D * Dᵀ) • (D * Dᵀ) = _
    dsimp only [dims, D]
    simp only [e10_mat2_transpose, e10_mat2_mul, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, e10_mat2_smul, e10_mat2_sub]
    apply e10_mat2_of_eq <;> norm_num
  have h1_eq : (∑ a : Fin 2, ∑ b : Fin 2,
      (deepImbalance (W + η • deepHorizStep W (stdMatUnit a b)) 1 - deepImbalance W 1)) =
      (η ^ 2) • Matrix.of ![![-12, 0], ![0, 3]] := by
    simp_rw [deepImbalance_horizStep_exact, ← Finset.smul_sum]
    congr 1
    rw [show (∑ a : Fin 2, ∑ b : Fin 2, deepDelta W (stdMatUnit a b) (stdMatUnit a b) 1) =
        ∑ a : Fin (dims 3), ∑ b : Fin (dims 0), deepDelta W (stdMatUnit a b) (stdMatUnit a b) 1
        from rfl,
      deepDelta_isotropic_sum_eq W 1]
    have hS2 : suffixProd W 2 (by decide) = D := by
      rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]; rfl
    have hP2 : prefixProd W 2 (by decide) = D * D := by
      simp [prefixProd]; rfl
    have hP1 : prefixProd W 1 (by decide) = D := by
      simp [prefixProd]; rfl
    change frobInner (prefixProd W 1 (by decide)) (prefixProd W 1 (by decide)) •
        ((suffixProd W 2 (by decide))ᵀ * suffixProd W 2 (by decide)) -
      frobInner (suffixProd W 3 (le_refl 3)) (suffixProd W 3 (le_refl 3)) •
        (prefixProd W 2 (by decide) * (prefixProd W 2 (by decide))ᵀ) = _
    rw [hP1, hS2, hP2, suffixProd_self]
    have hfS : frobInner (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 2 := by
      simp [frobInner, Matrix.trace, Matrix.diag]
    rw [hfS]
    dsimp only [dims, D]
    rw [e10_frob_mat2]
    simp only [e10_mat2_transpose, e10_mat2_mul, e10_mat2_smul, e10_mat2_sub]
    apply e10_mat2_of_eq <;> norm_num
  exact ⟨hC0, hC1, h0_eq, h1_eq⟩

end TheoryLab.NNSubRiemannian
