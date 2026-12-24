import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C06MirrorHessian
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy
import TheoryLab.NNSubRiemannian.E13DeepBuresCodazzi

/-!
# E14: Canonical All-Depth `SPD(2)` `L`-th Root, Scalar-Point Codazzi Flatness & Unconditional No-Mirror-Descent

Closes every remaining `MINOR_DIFF` of `E13` by constructing the canonical all-depth `L = m + 1`
balanced `SPD(2)` metric pair `(deepBalancedK m, deepBalancedG m)` directly via spectral theory
and Mathlib's Inverse Function Theorem (`HasStrictFDerivAt.localInverse`):

1. **Universal PSD `L`-th Root Uniqueness & NTK Independence**:
   - `sym_psd_pow_inj`: for any finite dimension `r`, any `1 ≤ L`, and any symmetric PSD matrices
     `A, B : Matrix r r ℝ`, `A ^ L = B ^ L → A = B`.
   - `sym_sq_eq_of_pow_eq`: for any real symmetric matrices `A, B` (no positivity assumed!) and
     `1 ≤ L`, `A ^ L = B ^ L → A * A = B * B`.
   - `deepSymNTK_eq_of_sym_pow_eq`: any two real symmetric `L`-th roots yield the exact same
     `deepSymNTK m`.
2. **Global Canonical `(deepBalancedK m, deepBalancedG m)` & IFT Local Regularity**:
   - `sym2ToVec`, `sym2PowMap`, `deepSymRoot`, `deepBalancedK`, and `deepBalancedG = inv3 ∘ K`
     (with self-contained `det3`, `adj3`, `inv3`).
   - `deepBalancedK_eq_deepSymNTK`: holds unconditionally for ALL real symmetric `S` and `z` with
     `S ^ (m + 1) = sym2Mat z`.
   - `hasStrictFDerivAt_sym2PowMap_diag`: explicit diagonal `ContinuousLinearEquiv` with entries
     `(L g^m, L h^m, ∑_{k=0}^m g^{m-k} h^k)` (strictly invertible for ALL `g, h > 0`, including `g = h`).
   - `deepSymRoot_hasFDerivAt_diag` & `deepBalancedK_regular_at_diag`: local differentiability and
     two-sided invertibility of `(deepBalancedK m, deepBalancedG m)` at every `diag(g^L, h^L)`.
3. **All-Depth `L ≥ 1` Scalar-Point Codazzi Flatness**:
   - `deep_spd2_dK_scalar`: at every `P = g^L I₂` (`g > 0`),
     `∂_c K_{ab} = m g^{m-1} ⟨E_a, E_c E_b + E_b E_c⟩_F`.
   - `deep_spd2_dg_scalar`: exact `∂_c g_{ab} = -(L g^{2m})⁻² m g^{m-1} ⟨E_a, E_c E_b + E_b E_c⟩_F`.
   - `deep_spd2_scalar_codazzi_all_zero`: `∂_c g_{ab} = ∂_b g_{ac}` for ALL 27 triples `(a, b, c)`.
4. **Unconditional All-Depth `SPD(2)` No-Mirror-Descent & Concrete `L = 1, 2, 3` Witness**:
   - `deep_spd2_codazzi_diag_exact`, `deep_spd2_codazzi_diag_nonzero_and_sign`,
     `deep_spd2_no_local_hessian_potential`, `deep_spd2_horizProj_lieBracket_ne_zero` directly on
     `(deepBalancedK m, deepBalancedG m)` with zero abstract metric hypotheses.
   - `deep_spd2_codazzi_witness`: `L = 1, diag(2, 1) → 0`; `L = 2, diag(4, 1) → 3/200`;
     `L = 3, diag(8, 1) → 1/336`; `L = 3, diag(8, 8) →` all 27 Codazzi differences vanish.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Universal Finite-Dimensional Symmetric PSD `L`-th Root Uniqueness -/

/-- Real symmetric positive semidefinite matrix: `Aᵀ = A` and `vᵀ A v ≥ 0` for all `v`. -/
def IsSymPSD {r : Type*} [Fintype r] [DecidableEq r] (A : Matrix r r ℝ) : Prop :=
  Aᵀ = A ∧ ∀ v : r → ℝ, 0 ≤ dotProduct v (A.mulVec v)

private lemma e14_conj_orth_pow {r : Type*} [Fintype r] [DecidableEq r]
    {U A : Matrix r r ℝ} (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (n : ℕ) :
    (U * A * Uᵀ) ^ n = U * A ^ n * Uᵀ := by
  induction n with
  | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact hU1.symm
  | succ n ih =>
      calc (U * A * Uᵀ) ^ (n + 1)
          = (U * A * Uᵀ) ^ n * (U * A * Uᵀ) := pow_succ _ n
        _ = (U * A ^ n * Uᵀ) * (U * A * Uᵀ) := by rw [ih]
        _ = U * (A ^ n * ((Uᵀ * U) * A)) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (A ^ n * A) * Uᵀ := by rw [hU2, Matrix.one_mul]
        _ = U * A ^ (n + 1) * Uᵀ := by rw [← pow_succ]

private lemma e14_diagonal_pow {r : Type*} [Fintype r] [DecidableEq r]
    (d : r → ℝ) (n : ℕ) :
    (Matrix.diagonal d) ^ n = Matrix.diagonal (fun i => d i ^ n) := by
  induction n with
  | zero =>
      ext i j
      by_cases h : i = j <;> simp [h]
  | succ n ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      congr 1

private lemma e14_spectral_eig_nonneg {r : Type*} [Fintype r] [DecidableEq r]
    {A U : Matrix r r ℝ} {a : r → ℝ}
    (hPSD : IsSymPSD A) (hU2 : Uᵀ * U = 1) (hA : A = U * Matrix.diagonal a * Uᵀ) (i : r) :
    0 ≤ a i := by
  set v : r → ℝ := fun j => U j i
  have hv_norm : dotProduct v v = 1 := by
    have h := congrArg (fun M : Matrix r r ℝ => M i i) hU2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
  have heig : A.mulVec v = a i • v := by
    have hmul : A * U = U * Matrix.diagonal a := by
      calc A * U = (U * Matrix.diagonal a * Uᵀ) * U := by rw [hA]
        _ = U * Matrix.diagonal a * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal a := by rw [hU2, Matrix.mul_one]
    ext j
    have h := congrArg (fun M : Matrix r r ℝ => M j i) hmul
    simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
  have h := hPSD.2 v
  rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h
  exact h

private lemma e14_spectral_pow_eq_rel {r : Type*} [Fintype r] [DecidableEq r]
    {A B U V : Matrix r r ℝ} {a b : r → ℝ} {L : ℕ}
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (hV1 : V * Vᵀ = 1) (hV2 : Vᵀ * V = 1)
    (hA : A = U * Matrix.diagonal a * Uᵀ) (hB : B = V * Matrix.diagonal b * Vᵀ)
    (hpow : A ^ L = B ^ L) (i j : r) :
    (Uᵀ * V) i j = 0 ∨ a i ^ L = b j ^ L := by
  have h1 : A ^ L = U * Matrix.diagonal (fun k => a k ^ L) * Uᵀ := by
    rw [hA, e14_conj_orth_pow hU1 hU2 L, e14_diagonal_pow]
  have h2 : B ^ L = V * Matrix.diagonal (fun k => b k ^ L) * Vᵀ := by
    rw [hB, e14_conj_orth_pow hV1 hV2 L, e14_diagonal_pow]
  have hconj := congrArg (fun M => Uᵀ * M * V) (h1.symm.trans (hpow.trans h2))
  have hcomm :
      Matrix.diagonal (fun k => a k ^ L) * (Uᵀ * V) =
        (Uᵀ * V) * Matrix.diagonal (fun k => b k ^ L) := by
    have hL :
        Uᵀ * (U * Matrix.diagonal (fun k => a k ^ L) * Uᵀ) * V =
          Matrix.diagonal (fun k => a k ^ L) * (Uᵀ * V) := by
      calc Uᵀ * (U * Matrix.diagonal (fun k => a k ^ L) * Uᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal (fun k => a k ^ L) * (Uᵀ * V) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => a k ^ L) * (Uᵀ * V) := by rw [hU2, Matrix.one_mul]
    have hR :
        Uᵀ * (V * Matrix.diagonal (fun k => b k ^ L) * Vᵀ) * V =
          (Uᵀ * V) * Matrix.diagonal (fun k => b k ^ L) := by
      calc Uᵀ * (V * Matrix.diagonal (fun k => b k ^ L) * Vᵀ) * V
          = (Uᵀ * V) * Matrix.diagonal (fun k => b k ^ L) * (Vᵀ * V) := by
              simp only [Matrix.mul_assoc]
        _ = (Uᵀ * V) * Matrix.diagonal (fun k => b k ^ L) := by rw [hV2, Matrix.mul_one]
    exact hL.symm.trans (hconj.trans hR)
  have hentry := congrArg (fun M : Matrix r r ℝ => M i j) hcomm
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have hsub : (Uᵀ * V) i j * (a i ^ L - b j ^ L) = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h0)

private lemma e14_eq_of_spectral_rel {r : Type*} [Fintype r] [DecidableEq r]
    {U V : Matrix r r ℝ} {fa fb : r → ℝ}
    (hU1 : U * Uᵀ = 1) (hV1 : V * Vᵀ = 1)
    (hrel : ∀ i j : r, (Uᵀ * V) i j = 0 ∨ fa i = fb j) :
    U * Matrix.diagonal fa * Uᵀ = V * Matrix.diagonal fb * Vᵀ := by
  have hcomm : Matrix.diagonal fa * (Uᵀ * V) = (Uᵀ * V) * Matrix.diagonal fb := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    rcases hrel i j with h0 | h1
    · rw [h0, mul_zero, zero_mul]
    · rw [h1, mul_comm]
  calc U * Matrix.diagonal fa * Uᵀ
      = U * Matrix.diagonal fa * (Uᵀ * (V * Vᵀ)) := by rw [hV1, Matrix.mul_one]
    _ = U * (Matrix.diagonal fa * (Uᵀ * V)) * Vᵀ := by simp only [Matrix.mul_assoc]
    _ = U * ((Uᵀ * V) * Matrix.diagonal fb) * Vᵀ := by rw [hcomm]
    _ = (U * Uᵀ) * (V * Matrix.diagonal fb * Vᵀ) := by simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal fb * Vᵀ := by rw [hU1, Matrix.one_mul]

/-- **Universal PSD `L`-th Root Uniqueness**:
In any finite dimension `r`, for any `L ≥ 1` and any symmetric PSD matrices `A, B`,
`A ^ L = B ^ L → A = B`. -/
theorem sym_psd_pow_inj {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hA : IsSymPSD A) (hB : IsSymPSD B) (hpow : A ^ L = B ^ L) :
    A = B := by
  rcases real_symm_spectral hA.1 with ⟨U, a, hU1, hU2, hAspec⟩
  rcases real_symm_spectral hB.1 with ⟨V, b, hV1, hV2, hBspec⟩
  have ha_nn : ∀ i, 0 ≤ a i := e14_spectral_eig_nonneg hA hU2 hAspec
  have hb_nn : ∀ j, 0 ≤ b j := e14_spectral_eig_nonneg hB hV2 hBspec
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL
  rw [hAspec, hBspec]
  refine e14_eq_of_spectral_rel hU1 hV1 fun i j => ?_
  rcases e14_spectral_pow_eq_rel hU1 hU2 hV1 hV2 hAspec hBspec hpow i j with h0 | heq
  · exact Or.inl h0
  · rcases lt_trichotomy (a i) (b j) with hlt | hab | hgt
    · exact (ne_of_lt (pow_lt_pow_left₀ hlt (ha_nn i) hL0) heq).elim
    · exact Or.inr hab
    · exact (ne_of_gt (pow_lt_pow_left₀ hgt (hb_nn j) hL0) heq).elim

/-- **Unconditional Real Symmetric Square Uniqueness**:
For ANY two real symmetric matrices `A, B` (no positivity or invertibility assumed!) and `L ≥ 1`,
`A ^ L = B ^ L → A * A = B * B`. -/
theorem sym_sq_eq_of_pow_eq {r : Type*} [Fintype r] [DecidableEq r]
    {A B : Matrix r r ℝ} {L : ℕ} (hL : 1 ≤ L)
    (hA : Aᵀ = A) (hB : Bᵀ = B) (hpow : A ^ L = B ^ L) :
    A * A = B * B := by
  rcases real_symm_spectral hA with ⟨U, a, hU1, hU2, hAspec⟩
  rcases real_symm_spectral hB with ⟨V, b, hV1, hV2, hBspec⟩
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL
  have hA2 : A * A = U * Matrix.diagonal (fun i => a i ^ 2) * Uᵀ := by
    rw [← sq, hAspec, e14_conj_orth_pow hU1 hU2 2, e14_diagonal_pow]
  have hB2 : B * B = V * Matrix.diagonal (fun j => b j ^ 2) * Vᵀ := by
    rw [← sq, hBspec, e14_conj_orth_pow hV1 hV2 2, e14_diagonal_pow]
  rw [hA2, hB2]
  refine e14_eq_of_spectral_rel hU1 hV1 fun i j => ?_
  rcases e14_spectral_pow_eq_rel hU1 hU2 hV1 hV2 hAspec hBspec hpow i j with h0 | heq
  · exact Or.inl h0
  · have habs_pow : |a i| ^ L = |b j| ^ L := by rw [← abs_pow, ← abs_pow, heq]
    have habs : |a i| = |b j| := by
      rcases lt_trichotomy |a i| |b j| with hlt | hab | hgt
      · exact (ne_of_lt (pow_lt_pow_left₀ hlt (abs_nonneg _) hL0) habs_pow).elim
      · exact hab
      · exact (ne_of_gt (pow_lt_pow_left₀ hgt (abs_nonneg _) hL0) habs_pow).elim
    refine Or.inr ?_
    rw [← sq_abs (a i), ← sq_abs (b j), habs]

/-- Any two real symmetric `(m + 1)`-th roots yield the exact same `deepSymNTK m`. -/
theorem deepSymNTK_eq_of_sym_pow_eq (m : ℕ) {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₁ : S₁ᵀ = S₁) (hS₂ : S₂ᵀ = S₂) (hpow : S₁ ^ (m + 1) = S₂ ^ (m + 1))
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    deepSymNTK m S₁ U V = deepSymNTK m S₂ U V := by
  unfold deepSymNTK
  rw [sym_sq_eq_of_pow_eq (Nat.succ_pos m) hS₁ hS₂ hpow]

/-! ### 2. Canonical `(deepBalancedK m, deepBalancedG m)` & IFT Local Regularity -/

/-- Inverse Frobenius coordinate map `Sym(2) → EuclideanSpace ℝ (Fin 3)`:
`M ↦ (M₀₀, M₁₁, √2 M₀₁)`. -/
noncomputable def sym2ToVec (M : Matrix (Fin 2) (Fin 2) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![M 0 0, M 1 1, Real.sqrt 2 * M 0 1]

lemma sym2ToVec_sym2Mat (z : EuclideanSpace ℝ (Fin 3)) : sym2ToVec (sym2Mat z) = z := by
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  ext i
  fin_cases i <;> simp [sym2ToVec, sym2Mat]
  exact mul_div_cancel₀ _ hs0

lemma sym2Mat_sym2ToVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    sym2Mat (sym2ToVec M) = M := by
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h10 : M 1 0 = M 0 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hM
    simpa [Matrix.transpose_apply] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sym2Mat, sym2ToVec, hs0, h10]

private lemma sym2Mat_add (u v : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (u + v) = sym2Mat u + sym2Mat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, add_div]

private lemma sym2Mat_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (c • u) = c • sym2Mat u := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, mul_div_assoc]

private lemma sym2Mat_eq_sum_stdE (u : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat u = ∑ r : Fin 3, u r • sym2Mat (stdE r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sym2Mat, stdE, Fin.sum_univ_three, div_eq_mul_inv]

/-- Every point of the open cone `isSPD2` represents a symmetric PSD (in fact SPD) `2×2` matrix. -/
lemma sym2Mat_isSymPSD_of_isSPD2 {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    IsSymPSD (sym2Mat z) := by
  refine ⟨sym2Mat_transpose z, fun v => ?_⟩
  rcases hz with ⟨h0, _, hΔ⟩
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hquad :
      2 * z 0 * dotProduct v ((sym2Mat z).mulVec v) =
        (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 + (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, sym2Mat, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 =
        Real.sqrt 2 ^ 2 * z 0 ^ 2 * v 0 ^ 2 + 2 * Real.sqrt 2 * z 0 * z 2 * v 0 * v 1 +
          z 2 ^ 2 * v 1 ^ 2 by ring, hs2]
    field_simp [hs0]
    ring_nf
    rw [hs2]
    ring
  have hnn : 0 ≤ 2 * z 0 * dotProduct v ((sym2Mat z).mulVec v) := by
    rw [hquad]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hΔ) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hnn (by linarith)

/-- Every strictly positive-definite real symmetric `2×2` matrix lies in the open cone `isSPD2`. -/
lemma isSPD2_of_pos_def {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : Sᵀ = S)
    (hpd : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v)) :
    isSPD2 (sym2ToVec S) := by
  have h10 : S 1 0 = S 0 1 := by
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 1) hS
    simpa [Matrix.transpose_apply] using h
  have hs0 : 0 < S 0 0 := by
    have h := hpd ![1, 0] (fun h0 => by have := congrFun h0 0; norm_num at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hs1 : 0 < S 1 1 := by
    have h := hpd ![0, 1] (fun h0 => by have := congrFun h0 1; norm_num at this)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h
  have hdet : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have hne : (![S 0 1, -S 0 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h0
      have := congrFun h0 1
      simp at this
      linarith
    have h := hpd ![S 0 1, -S 0 0] hne
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h10] at h
    rw [show S 0 1 * (S 0 0 * S 0 1 + S 0 1 * -S 0 0) +
        -S 0 0 * (S 0 1 * S 0 1 + S 1 1 * -S 0 0) =
        S 0 0 * (S 0 0 * S 1 1 - S 0 1 ^ 2) by ring] at h
    exact pos_of_mul_pos_right h (le_of_lt hs0)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨hs0, hs1, ?_⟩
  change 0 < 2 * S 0 0 * S 1 1 - (Real.sqrt 2 * S 0 1) ^ 2
  rw [mul_pow, hs2]
  linarith

/-- Symmetric `2×2` matrix `(m + 1)`-th power map in orthonormal Frobenius coordinates. -/
noncomputable def sym2PowMap (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  sym2ToVec ((sym2Mat z) ^ (m + 1))

lemma sym2Mat_sym2PowMap (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) :
    sym2Mat (sym2PowMap m z) = (sym2Mat z) ^ (m + 1) := by
  apply sym2Mat_sym2ToVec
  rw [Matrix.transpose_pow, sym2Mat_transpose]

private lemma e14_diag_pow (a b : ℝ) (n : ℕ) :
    (Matrix.of ![![a, 0], ![0, b]]) ^ n = Matrix.of ![![a ^ n, 0], ![0, b ^ n]] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

lemma sym2PowMap_diag (m : ℕ) (g h : ℝ) :
    sym2PowMap m (WithLp.toLp 2 ![g, h, 0]) = WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0] := by
  unfold sym2PowMap
  have hM : sym2Mat (WithLp.toLp 2 ![g, h, 0]) = Matrix.of ![![g, 0], ![0, h]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat]
  rw [hM, e14_diag_pow]
  ext i; fin_cases i <;> simp [sym2ToVec]

/-- Every `P ∈ SPD(2)` admits a **unique** `S ∈ SPD(2)` with `S ^ (m + 1) = P`. -/
theorem exists_unique_spd_sym2PowMap (m : ℕ) {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) :
    ∃! w : EuclideanSpace ℝ (Fin 3), isSPD2 w ∧ sym2PowMap m w = z := by
  have hPSD : IsSymPSD (sym2Mat z) := sym2Mat_isSymPSD_of_isSPD2 hz
  rcases real_symm_spectral hPSD.1 with ⟨U, d, hU1, hU2, hspec⟩
  have hpd_z : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v ((sym2Mat z).mulVec v) := by
    intro v hv
    rcases hz with ⟨h0, _, hΔ⟩
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hquad :
        2 * z 0 * dotProduct v ((sym2Mat z).mulVec v) =
          (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 + (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, sym2Mat, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 =
          Real.sqrt 2 ^ 2 * z 0 ^ 2 * v 0 ^ 2 + 2 * Real.sqrt 2 * z 0 * z 2 * v 0 * v 1 +
            z 2 ^ 2 * v 1 ^ 2 by ring, hs2]
      field_simp [hs0]
      ring_nf
      rw [hs2]
      ring
    have hpos : 0 < (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1) ^ 2 +
        (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := by
      by_cases hv1 : v 1 = 0
      · have hv0 : v 0 ≠ 0 := fun h0' => hv (by ext i; fin_cases i <;> assumption)
        have ht : Real.sqrt 2 * z 0 * v 0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hs0 (ne_of_gt h0)) hv0
        rw [hv1]
        simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sq_pos_of_ne_zero ht
      · have ht2 : 0 < (2 * z 0 * z 1 - z 2 ^ 2) * v 1 ^ 2 := mul_pos hΔ (sq_pos_of_ne_zero hv1)
        linarith [sq_nonneg (Real.sqrt 2 * z 0 * v 0 + z 2 * v 1)]
    rw [← hquad] at hpos
    exact pos_of_mul_pos_right hpos (by linarith)
  have hd_pos : ∀ i : Fin 2, 0 < d i := by
    intro i
    set v : Fin 2 → ℝ := fun j => U j i
    have hv_norm : dotProduct v v = 1 := by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, v] using h
    have hv_ne : v ≠ 0 := fun h => by rw [h, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have heig : (sym2Mat z).mulVec v = d i • v := by
      have hmul : sym2Mat z * U = U * Matrix.diagonal d := by
        calc sym2Mat z * U = (U * Matrix.diagonal d * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal d * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal d := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M j i) hmul
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, v, mul_comm] using h
    have h := hpd_z v hv_ne
    rw [heig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h
    exact h
  set s : Fin 2 → ℝ := fun i => (d i) ^ (((m + 1 : ℕ) : ℝ)⁻¹)
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i => Real.rpow_pos_of_pos (hd_pos i) _
  have hs_pow : ∀ i : Fin 2, s i ^ (m + 1) = d i := by
    intro i
    have hL0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    calc s i ^ (m + 1)
        = (d i ^ (((m + 1 : ℕ) : ℝ)⁻¹)) ^ ((m + 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = d i ^ ((((m + 1 : ℕ) : ℝ)⁻¹) * ((m + 1 : ℕ) : ℝ)) :=
            (Real.rpow_mul (le_of_lt (hd_pos i)) _ _).symm
      _ = d i ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hL0]
      _ = d i := Real.rpow_one _
  set S : Matrix (Fin 2) (Fin 2) ℝ := U * Matrix.diagonal s * Uᵀ
  have hS_sym : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hS_pd : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v (S.mulVec v) := by
    intro v hv
    set u : Fin 2 → ℝ := Uᵀ.mulVec v
    have hu_ne : u ≠ 0 := by
      intro h0
      apply hv
      calc v = (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec v := (Matrix.one_mulVec v).symm
        _ = (U * Uᵀ).mulVec v := by rw [hU1]
        _ = U.mulVec u := (Matrix.mulVec_mulVec v U Uᵀ).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hquad : dotProduct v (S.mulVec v) = ∑ i : Fin 2, s i * (u i) ^ 2 := by
      have h1 : dotProduct v ((U * Matrix.diagonal s * Uᵀ).mulVec v) =
          dotProduct u ((Matrix.diagonal s).mulVec u) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec]
        have hvu : Matrix.vecMul v U = u := by
          ext i; simp [u, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [hvu]
      rw [h1]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    have hex : ∃ i : Fin 2, u i ≠ 0 := by
      by_contra hall; push_neg at hall; exact hu_ne (funext hall)
    rcases hex with ⟨i0, hi0⟩
    refine Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hs_pos i)) (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (hs_pos i0) (sq_pos_of_ne_zero hi0)⟩
  set w : EuclideanSpace ℝ (Fin 3) := sym2ToVec S
  have hw_spd : isSPD2 w := isSPD2_of_pos_def hS_sym hS_pd
  have hS_pow : S ^ (m + 1) = sym2Mat z := by
    calc S ^ (m + 1)
        = (U * Matrix.diagonal s * Uᵀ) ^ (m + 1) := rfl
      _ = U * Matrix.diagonal (fun i => s i ^ (m + 1)) * Uᵀ := by
            rw [e14_conj_orth_pow hU1 hU2 (m + 1), e14_diagonal_pow]
      _ = U * Matrix.diagonal d * Uᵀ := by
            have hd_eq : (fun i => s i ^ (m + 1)) = d := funext hs_pow
            rw [hd_eq]
      _ = sym2Mat z := hspec.symm
  have hw_map : sym2PowMap m w = z := by
    unfold sym2PowMap
    rw [sym2Mat_sym2ToVec hS_sym, hS_pow, sym2ToVec_sym2Mat]
  refine ⟨w, ⟨hw_spd, hw_map⟩, fun w' ⟨hw'_spd, hw'_map⟩ => ?_⟩
  have hpow_eq : (sym2Mat w') ^ (m + 1) = (sym2Mat w) ^ (m + 1) := by
    rw [← sym2Mat_sym2PowMap m w', ← sym2Mat_sym2PowMap m w, hw'_map, hw_map]
  have hm_eq : sym2Mat w' = sym2Mat w :=
    sym_psd_pow_inj (Nat.succ_pos m) (sym2Mat_isSymPSD_of_isSPD2 hw'_spd)
      (sym2Mat_isSymPSD_of_isSPD2 hw_spd) hpow_eq
  simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm_eq

/-- Canonical symmetric `(m + 1)`-th root map on `EuclideanSpace ℝ (Fin 3)`:
prefers the unique symmetric PSD root whenever one exists, falls back to any real symmetric root
whenever one exists (all real symmetric roots share the same `deepSymNTK`), and `0` otherwise. -/
noncomputable def deepSymRoot (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  open Classical in
  if h : ∃ w : EuclideanSpace ℝ (Fin 3), IsSymPSD (sym2Mat w) ∧ sym2PowMap m w = z
  then Classical.choose h
  else if h' : ∃ w : EuclideanSpace ℝ (Fin 3), sym2PowMap m w = z
  then Classical.choose h'
  else 0

lemma sym2PowMap_deepSymRoot_eq {m : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hS : Sᵀ = S) (hP : S ^ (m + 1) = sym2Mat z) :
    sym2PowMap m (deepSymRoot m z) = z := by
  classical
  have hex : ∃ w : EuclideanSpace ℝ (Fin 3), sym2PowMap m w = z := by
    refine ⟨sym2ToVec S, ?_⟩
    unfold sym2PowMap
    rw [sym2Mat_sym2ToVec hS, hP, sym2ToVec_sym2Mat]
  unfold deepSymRoot
  by_cases h : ∃ w : EuclideanSpace ℝ (Fin 3), IsSymPSD (sym2Mat w) ∧ sym2PowMap m w = z
  · simp only [dif_pos h]; exact (Classical.choose_spec h).2
  · simp only [dif_neg h, dif_pos hex]; exact Classical.choose_spec hex

lemma deepSymRoot_sym2PowMap_of_isSymPSD {m : ℕ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : IsSymPSD (sym2Mat w)) :
    deepSymRoot m (sym2PowMap m w) = w := by
  classical
  have hex : ∃ w' : EuclideanSpace ℝ (Fin 3),
      IsSymPSD (sym2Mat w') ∧ sym2PowMap m w' = sym2PowMap m w := ⟨w, hw, rfl⟩
  unfold deepSymRoot
  simp only [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hpow : (sym2Mat (Classical.choose hex)) ^ (m + 1) = (sym2Mat w) ^ (m + 1) := by
    rw [← sym2Mat_sym2PowMap m (Classical.choose hex), ← sym2Mat_sym2PowMap m w, hspec.2]
  have hm := sym_psd_pow_inj (Nat.succ_pos m) hspec.1 hw hpow
  simpa only [sym2ToVec_sym2Mat] using congrArg sym2ToVec hm

/-- Canonical global all-depth balanced NTK matrix in the `sym2Mat` orthonormal basis. -/
noncomputable def deepBalancedK (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s =>
    deepSymNTK m (sym2Mat (deepSymRoot m z)) (sym2Mat (stdE r)) (sym2Mat (stdE s))

private lemma frobInner_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  unfold frobInner; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

private lemma frobInner_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add]

private lemma frobInner_smul_left (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (c • A) B = c * frobInner A B := by
  unfold frobInner; rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

private lemma frobInner_smul_right (c : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

private lemma deepSymNTK_expand (m : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    deepSymNTK m S (sym2Mat u) (sym2Mat v) =
      ∑ r : Fin 3, ∑ s : Fin 3,
        u r * v s * deepSymNTK m S (sym2Mat (stdE r)) (sym2Mat (stdE s)) := by
  have hL : ∀ (V : Matrix (Fin 2) (Fin 2) ℝ),
      deepSymNTK m S (sym2Mat u) V = ∑ r : Fin 3, u r * deepSymNTK m S (sym2Mat (stdE r)) V := by
    intro V
    unfold deepSymNTK
    rw [sym2Mat_eq_sum_stdE u]
    have hstep : ∀ k : Fin (m + 1),
        frobInner (∑ r : Fin 3, u r • sym2Mat (stdE r))
            ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val) =
          ∑ r : Fin 3, u r *
            frobInner (sym2Mat (stdE r)) ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val) := by
      intro k
      rw [Fin.sum_univ_three, frobInner_add_left, frobInner_add_left,
        frobInner_smul_left, frobInner_smul_left, frobInner_smul_left, Fin.sum_univ_three]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  have hR : ∀ (r : Fin 3),
      deepSymNTK m S (sym2Mat (stdE r)) (sym2Mat v) =
        ∑ s : Fin 3, v s * deepSymNTK m S (sym2Mat (stdE r)) (sym2Mat (stdE s)) := by
    intro r
    unfold deepSymNTK
    rw [sym2Mat_eq_sum_stdE v]
    have hstep : ∀ k : Fin (m + 1),
        frobInner (sym2Mat (stdE r))
            ((S * S) ^ (m - k.val) * (∑ s : Fin 3, v s • sym2Mat (stdE s)) * (S * S) ^ k.val) =
          ∑ s : Fin 3, v s *
            frobInner (sym2Mat (stdE r))
              ((S * S) ^ (m - k.val) * sym2Mat (stdE s) * (S * S) ^ k.val) := by
      intro k
      rw [Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        frobInner_add_right, frobInner_add_right,
        frobInner_smul_right, frobInner_smul_right, frobInner_smul_right, Fin.sum_univ_three]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hL (sym2Mat v)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hR r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- **Unconditional Exact Identification**: for EVERY depth `L = m + 1`, EVERY real symmetric
`2×2` matrix `S` (no positivity or rank assumption!), and EVERY `z` with `S ^ (m + 1) = sym2Mat z`,
`deepBalancedK m z` matches `deepSymNTK m S` identically. -/
theorem deepBalancedK_eq_deepSymNTK (m : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) (hS : Sᵀ = S) (hP : S ^ (m + 1) = sym2Mat z)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    dotProduct u ((deepBalancedK m z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v) := by
  have hpow : (sym2Mat (deepSymRoot m z)) ^ (m + 1) = S ^ (m + 1) := by
    rw [← sym2Mat_sym2PowMap m (deepSymRoot m z), sym2PowMap_deepSymRoot_eq hS hP, hP]
  rw [deepSymNTK_eq_of_sym_pow_eq m hS (sym2Mat_transpose _) hpow.symm]
  rw [deepSymNTK_expand m (sym2Mat (deepSymRoot m z)) u v]
  simp only [dotProduct, Matrix.mulVec, deepBalancedK, Matrix.of_apply, Fin.sum_univ_three]
  ring

/-- Explicit `3×3` determinant. -/
def det3 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Explicit `3×3` adjugate matrix. -/
def adj3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![M 1 1 * M 2 2 - M 1 2 * M 2 1, -(M 0 1 * M 2 2 - M 0 2 * M 2 1), M 0 1 * M 1 2 - M 0 2 * M 1 1],
      ![-(M 1 0 * M 2 2 - M 1 2 * M 2 0), M 0 0 * M 2 2 - M 0 2 * M 2 0, -(M 0 0 * M 1 2 - M 0 2 * M 1 0)],
      ![M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1 - M 0 1 * M 2 0), M 0 0 * M 1 1 - M 0 1 * M 1 0]]

/-- Explicit `3×3` inverse matrix via adjugate / determinant. -/
noncomputable def inv3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (det3 M)⁻¹ • adj3 M

private lemma adj3_mul_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : adj3 M * M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma mul_adj3_eq (M : Matrix (Fin 3) (Fin 3) ℝ) : M * adj3 M = det3 M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, adj3, det3] <;> ring

private lemma inv3_mul_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    inv3 M * M = 1 := by
  unfold inv3
  rw [Matrix.smul_mul, adj3_mul_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma mul_inv3_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : det3 M ≠ 0) :
    M * inv3 M = 1 := by
  unfold inv3
  rw [Matrix.mul_smul, mul_adj3_eq, smul_smul, inv_mul_cancel₀ hdet, one_smul]

/-- Canonical global inverse all-depth balanced metric `g^{(L)} = (deepBalancedK m)⁻¹` on `SPD(2)`. -/
noncomputable def deepBalancedG (m : ℕ) (z : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  inv3 (deepBalancedK m z)

/-- Matrix-power directional derivative `D(S ↦ S^n)[H] = ∑_{k=0}^{n-1} S^{n-1-k} H S^k`. -/
def matPowDeriv (n : ℕ) (S H : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ k : Fin n, S ^ (n - 1 - k.val) * H * S ^ k.val

private lemma matPowDeriv_add (n : ℕ) (S H₁ H₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    matPowDeriv n S (H₁ + H₂) = matPowDeriv n S H₁ + matPowDeriv n S H₂ := by
  unfold matPowDeriv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_add, Matrix.add_mul]

private lemma matPowDeriv_smul (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ) :
    matPowDeriv n S (c • H) = c • matPowDeriv n S H := by
  unfold matPowDeriv
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma matPowDeriv_succ (n : ℕ) (S H : Matrix (Fin 2) (Fin 2) ℝ) :
    matPowDeriv (n + 1) S H = matPowDeriv n S H * S + S ^ n * H := by
  unfold matPowDeriv
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, Matrix.mul_one,
    Fin.val_succ]
  rw [add_comm, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : n - (k.val + 1) = n - 1 - k.val := by omega
  rw [he, pow_succ, ← Matrix.mul_assoc]

private noncomputable def sym2MatEntryCLM (i j : Fin 2) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => sym2Mat h i j
      map_add' := fun u v => by rw [sym2Mat_add]; rfl
      map_smul' := fun (c : ℝ) u => by rw [sym2Mat_smul]; rfl }

private noncomputable def matPowDerivEntryCLM (n : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => matPowDeriv n S (sym2Mat h) i j
      map_add' := fun u v => by rw [sym2Mat_add, matPowDeriv_add]; rfl
      map_smul' := fun (c : ℝ) u => by rw [sym2Mat_smul, matPowDeriv_smul]; rfl }

private lemma hasStrictFDerivAt_powMat_entry (n : ℕ) (z : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 2) :
    HasStrictFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => ((sym2Mat w) ^ n) i j)
      (matPowDerivEntryCLM n (sym2Mat z) i j) z := by
  induction n generalizing i j with
  | zero =>
      have hf : HasStrictFDerivAt
          (fun _ : EuclideanSpace ℝ (Fin 3) => ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j))
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) z := hasStrictFDerivAt_const _ _
      refine hf.congr_fderiv ?_
      ext h
      simp [matPowDerivEntryCLM, matPowDeriv]
  | succ n ih =>
      have hterm : ∀ l : Fin 2,
          HasStrictFDerivAt
            (fun w : EuclideanSpace ℝ (Fin 3) => ((sym2Mat w) ^ n) i l * sym2Mat w l j)
            (((sym2Mat z) ^ n) i l • sym2MatEntryCLM l j +
              sym2Mat z l j • matPowDerivEntryCLM n (sym2Mat z) i l) z := fun l =>
        (ih i l).mul (sym2MatEntryCLM l j).hasStrictFDerivAt
      have hadd := (hterm 0).add (hterm 1)
      have hfn :
          (fun w : EuclideanSpace ℝ (Fin 3) => ((sym2Mat w) ^ (n + 1)) i j) =
            (fun w : EuclideanSpace ℝ (Fin 3) =>
              ((sym2Mat w) ^ n) i 0 * sym2Mat w 0 j +
              ((sym2Mat w) ^ n) i 1 * sym2Mat w 1 j) := by
        funext w
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hfn]
      refine hadd.congr_fderiv ?_
      ext h
      change ((sym2Mat z) ^ n) i 0 * sym2Mat h 0 j +
          sym2Mat z 0 j * matPowDeriv n (sym2Mat z) (sym2Mat h) i 0 +
          (((sym2Mat z) ^ n) i 1 * sym2Mat h 1 j +
            sym2Mat z 1 j * matPowDeriv n (sym2Mat z) (sym2Mat h) i 1) =
        matPowDeriv (n + 1) (sym2Mat z) (sym2Mat h) i j
      rw [matPowDeriv_succ]
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- Off-diagonal eigenvalue sum for the derivative of `S ↦ S^{m+1}` at `diag(g, h)`. -/
def deepDiagDeriv2 (m : ℕ) (g h : ℝ) : ℝ :=
  ∑ k : Fin (m + 1), g ^ (m - k.val) * h ^ k.val

lemma deepDiagDeriv2_pos (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    0 < deepDiagDeriv2 m g h :=
  Finset.sum_pos (fun _k _ => mul_pos (pow_pos hg _) (pow_pos hh _)) Finset.univ_nonempty

/-- Diagonal continuous linear equivalence on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def diagCLE (d₀ d₁ d₂ : ℝ) (h0 : d₀ ≠ 0) (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => WithLp.toLp 2 ![d₀ * u 0, d₁ * u 1, d₂ * u 2]
      invFun := fun v => WithLp.toLp 2 ![d₀⁻¹ * v 0, d₁⁻¹ * v 1, d₂⁻¹ * v 2]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp [PiLp.add_apply] <;> ring
      map_smul' := fun (c : ℝ) u => by
        ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> ring
      left_inv := fun u => by
        ext i; fin_cases i <;> simp [h0, h1, h2]
      right_inv := fun v => by
        ext i; fin_cases i <;> simp [h0, h1, h2] }

/-- **Exact Strict Fréchet Derivative of `sym2PowMap m` at `diag(g, h)`** (including `g = h`!):
`D(sym2PowMap m)(diag(g, h)) = diag(L g^m, L h^m, deepDiagDeriv2 m g h)`. -/
theorem hasStrictFDerivAt_sym2PowMap_diag (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g, h, 0]
    let d₀ : ℝ := ((m + 1 : ℕ) : ℝ) * g ^ m
    let d₁ : ℝ := ((m + 1 : ℕ) : ℝ) * h ^ m
    let d₂ : ℝ := deepDiagDeriv2 m g h
    HasStrictFDerivAt (sym2PowMap m)
      (diagCLE d₀ d₁ d₂
        (ne_of_gt (mul_pos (by positivity) (pow_pos hg m)))
        (ne_of_gt (mul_pos (by positivity) (pow_pos hh m)))
        (ne_of_gt (deepDiagDeriv2_pos m hg hh))).toContinuousLinearMap w₀ := by
  intro w₀ d₀ d₁ d₂
  have hS0 : sym2Mat w₀ = Matrix.of ![![g, 0], ![0, h]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, w₀]
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hc0 := hasStrictFDerivAt_powMat_entry (m + 1) w₀ 0 0
  have hc1 := hasStrictFDerivAt_powMat_entry (m + 1) w₀ 1 1
  have hc2 := (hasStrictFDerivAt_powMat_entry (m + 1) w₀ 0 1).const_mul (Real.sqrt 2)
  have hpi : HasStrictFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 3) =>
        ![((sym2Mat w) ^ (m + 1)) 0 0,
          ((sym2Mat w) ^ (m + 1)) 1 1,
          Real.sqrt 2 * ((sym2Mat w) ^ (m + 1)) 0 1])
      (ContinuousLinearMap.pi
        ![matPowDerivEntryCLM (m + 1) (sym2Mat w₀) 0 0,
          matPowDerivEntryCLM (m + 1) (sym2Mat w₀) 1 1,
          Real.sqrt 2 • matPowDerivEntryCLM (m + 1) (sym2Mat w₀) 0 1]) w₀ := by
    rw [hasStrictFDerivAt_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := toE.hasStrictFDerivAt.comp w₀ hpi
  have hdiag_conj : ∀ (c1 c2 e1 e2 : ℝ) (u : EuclideanSpace ℝ (Fin 3)),
      Matrix.of ![![c1, 0], ![0, c2]] * sym2Mat u * Matrix.of ![![e1, 0], ![0, e2]] =
        Matrix.of ![![c1 * e1 * u 0, c1 * e2 * (u 2 / Real.sqrt 2)],
                    ![c2 * e1 * (u 2 / Real.sqrt 2), c2 * e2 * u 1]] := by
    intro c1 c2 e1 e2 u
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  refine hcomp.congr_fderiv ?_
  ext u i
  fin_cases i
  · change matPowDeriv (m + 1) (sym2Mat w₀) (sym2Mat u) 0 0 = d₀ * u 0
    rw [hS0]
    unfold matPowDeriv
    simp only [Nat.add_sub_cancel, Matrix.sum_apply, e14_diag_pow, hdiag_conj,
      Matrix.of_apply, Matrix.cons_val_zero]
    have ht : ∀ k : Fin (m + 1), g ^ (m - k.val) * g ^ k.val * u 0 = g ^ m * u 0 := fun k => by
      rw [← pow_add, show m - k.val + k.val = m by omega]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [d₀]; ring
  · change matPowDeriv (m + 1) (sym2Mat w₀) (sym2Mat u) 1 1 = d₁ * u 1
    rw [hS0]
    unfold matPowDeriv
    simp only [Nat.add_sub_cancel, Matrix.sum_apply, e14_diag_pow, hdiag_conj,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    have ht : ∀ k : Fin (m + 1), h ^ (m - k.val) * h ^ k.val * u 1 = h ^ m * u 1 := fun k => by
      rw [← pow_add, show m - k.val + k.val = m by omega]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [d₁]; ring
  · change Real.sqrt 2 * matPowDeriv (m + 1) (sym2Mat w₀) (sym2Mat u) 0 1 = d₂ * u 2
    rw [hS0]
    unfold matPowDeriv
    simp only [Nat.add_sub_cancel, Matrix.sum_apply, e14_diag_pow, hdiag_conj,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Finset.mul_sum]
    simp only [d₂, deepDiagDeriv2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hs0]

/-- Local IFT differentiability and exact inverse Jacobian of `deepSymRoot m` at `diag(g^L, h^L)`. -/
lemma deepSymRoot_hasFDerivAt_diag (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let d₀ : ℝ := ((m + 1 : ℕ) : ℝ) * g ^ m
    let d₁ : ℝ := ((m + 1 : ℕ) : ℝ) * h ^ m
    let d₂ : ℝ := deepDiagDeriv2 m g h
    let e := diagCLE d₀ d₁ d₂
      (ne_of_gt (mul_pos (by positivity) (pow_pos hg m)))
      (ne_of_gt (mul_pos (by positivity) (pow_pos hh m)))
      (ne_of_gt (deepDiagDeriv2_pos m hg hh))
    HasFDerivAt (deepSymRoot m) e.symm.toContinuousLinearMap
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) := by
  intro d₀ d₁ d₂ e
  set w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g, h, 0]
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  have hstrict : HasStrictFDerivAt (sym2PowMap m) e.toContinuousLinearMap w₀ :=
    hasStrictFDerivAt_sym2PowMap_diag m hg hh
  set fInv := hstrict.localInverse (sym2PowMap m) e w₀
  have hmap0 : sym2PowMap m w₀ = y := sym2PowMap_diag m g h
  have hfInv_der : HasFDerivAt fInv e.symm.toContinuousLinearMap y := by
    have ht := hstrict.to_localInverse.hasFDerivAt
    rwa [hmap0] at ht
  have hfInv_y : fInv y = w₀ := by
    have ht := hstrict.localInverse_apply_image
    rwa [hmap0] at ht
  have hw₀_spd : isSPD2 w₀ := by
    refine ⟨hg, hh, ?_⟩
    simp [w₀]; nlinarith [mul_pos hg hh]
  have hspd_ev : ∀ᶠ z in nhds y, isSPD2 (fInv z) := by
    have hmem : {w : EuclideanSpace ℝ (Fin 3) | isSPD2 w} ∈ nhds (fInv y) := by
      rw [hfInv_y]; exact isOpen_isSPD2.mem_nhds hw₀_spd
    exact hfInv_der.continuousAt.eventually hmem
  have hright_ev : ∀ᶠ z in nhds y, sym2PowMap m (fInv z) = z := by
    have hr := hstrict.eventually_right_inverse
    rwa [hmap0] at hr
  have hroot_ev : deepSymRoot m =ᶠ[nhds y] fInv := by
    filter_upwards [hspd_ev, hright_ev] with z hspd hrz
    calc deepSymRoot m z
        = deepSymRoot m (sym2PowMap m (fInv z)) := by rw [hrz]
      _ = fInv z := deepSymRoot_sym2PowMap_of_isSymPSD (sym2Mat_isSymPSD_of_isSPD2 hspd)
  exact hfInv_der.congr_of_eventuallyEq hroot_ev

private lemma differentiableAt_deepSymNTK_entry (m : ℕ) (w : EuclideanSpace ℝ (Fin 3))
    (r s : Fin 3) :
    DifferentiableAt ℝ
      (fun u : EuclideanSpace ℝ (Fin 3) =>
        deepSymNTK m (sym2Mat u) (sym2Mat (stdE r)) (sym2Mat (stdE s))) w := by
  have hpow : ∀ (n : ℕ) (i j : Fin 2),
      DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) => ((sym2Mat u) ^ n) i j) w :=
    fun n i j => (hasStrictFDerivAt_powMat_entry n w i j).differentiableAt
  have hsq_pow : ∀ (p : ℕ) (i j : Fin 2),
      DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin 3) => ((sym2Mat u * sym2Mat u) ^ p) i j) w := by
    intro p i j
    have heq : (fun u : EuclideanSpace ℝ (Fin 3) => ((sym2Mat u * sym2Mat u) ^ p) i j) =
        (fun u : EuclideanSpace ℝ (Fin 3) => ((sym2Mat u) ^ (2 * p)) i j) := by
      funext u; rw [← sq, ← pow_mul]
    rw [heq]; exact hpow (2 * p) i j
  unfold deepSymNTK
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have hA := hsq_pow (m - k.val)
  have hB := hsq_pow k.val
  have hpair : ∀ i j : Fin 2,
      DifferentiableAt ℝ
        (fun u : EuclideanSpace ℝ (Fin 3) =>
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val) i j) w := by
    intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((((hA i 0).mul_const _).add ((hA i 1).mul_const _)).mul (hB 0 j)).add
      ((((hA i 0).mul_const _).add ((hA i 1).mul_const _)).mul (hB 1 j))
  have htr :
      (fun u : EuclideanSpace ℝ (Fin 3) =>
        frobInner (sym2Mat (stdE r))
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val)) =
      (fun u : EuclideanSpace ℝ (Fin 3) =>
        (sym2Mat (stdE r)) 0 0 *
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val) 0 0 +
        (sym2Mat (stdE r)) 1 0 *
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val) 1 0 +
        ((sym2Mat (stdE r)) 0 1 *
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val) 0 1 +
        (sym2Mat (stdE r)) 1 1 *
          ((sym2Mat u * sym2Mat u) ^ (m - k.val) * sym2Mat (stdE s) *
            (sym2Mat u * sym2Mat u) ^ k.val) 1 1)) := by
    funext u
    unfold frobInner
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  rw [htr]
  exact (((hpair 0 0).const_mul _).add ((hpair 1 0).const_mul _)).add
    (((hpair 0 1).const_mul _).add ((hpair 1 1).const_mul _))

/-- **Full Local Regularity of Canonical `(deepBalancedK m, deepBalancedG m)` at Every `diag(g^L, h^L)`**:
both `K` and `g = inv3 K` are differentiable at `y = (g^L, h^L, 0)`, with two-sided inverse
`g * K = 1` on a neighborhood of `y` and `K(y) * g(y) = 1`. -/
lemma deepBalancedK_regular_at_diag (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun z => deepBalancedK m z r s) y) ∧
    (∀ r s : Fin 3, DifferentiableAt ℝ (fun z => deepBalancedG m z r s) y) ∧
    (∀ᶠ z in nhds y, deepBalancedG m z * deepBalancedK m z = 1) ∧
    (deepBalancedK m y * deepBalancedG m y = 1) := by
  intro y
  have hroot_diff : DifferentiableAt ℝ (deepSymRoot m) y :=
    (deepSymRoot_hasFDerivAt_diag m hg hh).differentiableAt
  have hK_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun z => deepBalancedK m z r s) y := by
    intro r s
    exact (differentiableAt_deepSymNTK_entry m (deepSymRoot m y) r s).comp y hroot_diff
  have hKy_entry : ∀ r s : Fin 3,
      deepBalancedK m y r s = match r, s with
        | 0, 0 => ((m + 1 : ℕ) : ℝ) * g ^ (2 * m)
        | 1, 1 => ((m + 1 : ℕ) : ℝ) * h ^ (2 * m)
        | 2, 2 => deepK22 m g h
        | _, _ => 0 := by
    intro r s
    set S0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, h]]
    have hS0_sym : S0ᵀ = S0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hS0_pow : S0 ^ (m + 1) = sym2Mat y := by
      rw [e14_diag_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y]
    have hev := deepBalancedK_eq_deepSymNTK m S0 y hS0_sym hS0_pow (stdE r) (stdE s)
    have hdot : dotProduct (stdE r) ((deepBalancedK m y).mulVec (stdE s)) =
        deepBalancedK m y r s := by simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot, deepSymNTK_diag_eq m g h (stdE r) (stdE s)] at hev
    fin_cases r <;> fin_cases s <;> simpa [stdE] using hev
  have hdet_y : det3 (deepBalancedK m y) ≠ 0 := by
    simp only [det3, hKy_entry]
    have hpos : 0 < (((m + 1 : ℕ) : ℝ) * g ^ (2 * m)) *
        ((((m + 1 : ℕ) : ℝ) * h ^ (2 * m)) * deepK22 m g h) :=
      mul_pos (mul_pos (by positivity) (pow_pos hg _))
        (mul_pos (mul_pos (by positivity) (pow_pos hh _)) (deepK22_pos m hg hh))
    linarith
  have hdet_diff : DifferentiableAt ℝ (fun z => det3 (deepBalancedK m z)) y := by
    unfold det3
    exact (((hK_diff 0 0).mul (((hK_diff 1 1).mul (hK_diff 2 2)).sub
      ((hK_diff 1 2).mul (hK_diff 2 1)))).sub
      ((hK_diff 0 1).mul (((hK_diff 1 0).mul (hK_diff 2 2)).sub
        ((hK_diff 1 2).mul (hK_diff 2 0))))).add
      ((hK_diff 0 2).mul (((hK_diff 1 0).mul (hK_diff 2 1)).sub
        ((hK_diff 1 1).mul (hK_diff 2 0))))
  have hdet_ev : ∀ᶠ z in nhds y, det3 (deepBalancedK m z) ≠ 0 :=
    hdet_diff.continuousAt.eventually (isOpen_ne.mem_nhds hdet_y)
  have hg_diff : ∀ r s : Fin 3, DifferentiableAt ℝ (fun z => deepBalancedG m z r s) y := by
    intro r s
    unfold deepBalancedG inv3
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hinv : DifferentiableAt ℝ (fun z => (det3 (deepBalancedK m z))⁻¹) y :=
      hdet_diff.inv hdet_y
    refine hinv.mul ?_
    unfold adj3
    fin_cases r <;> fin_cases s <;> dsimp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    · exact ((hK_diff 1 1).mul (hK_diff 2 2)).sub ((hK_diff 1 2).mul (hK_diff 2 1))
    · exact (((hK_diff 0 1).mul (hK_diff 2 2)).sub ((hK_diff 0 2).mul (hK_diff 2 1))).neg
    · exact ((hK_diff 0 1).mul (hK_diff 1 2)).sub ((hK_diff 0 2).mul (hK_diff 1 1))
    · exact (((hK_diff 1 0).mul (hK_diff 2 2)).sub ((hK_diff 1 2).mul (hK_diff 2 0))).neg
    · exact ((hK_diff 0 0).mul (hK_diff 2 2)).sub ((hK_diff 0 2).mul (hK_diff 2 0))
    · exact (((hK_diff 0 0).mul (hK_diff 1 2)).sub ((hK_diff 0 2).mul (hK_diff 1 0))).neg
    · exact ((hK_diff 1 0).mul (hK_diff 2 1)).sub ((hK_diff 1 1).mul (hK_diff 2 0))
    · exact (((hK_diff 0 0).mul (hK_diff 2 1)).sub ((hK_diff 0 1).mul (hK_diff 2 0))).neg
    · exact ((hK_diff 0 0).mul (hK_diff 1 1)).sub ((hK_diff 0 1).mul (hK_diff 1 0))
  refine ⟨hK_diff, hg_diff, hdet_ev.mono fun z hz => inv3_mul_eq_one hz, mul_inv3_eq_one hdet_y⟩

/-! ### 3. All-Depth `L ≥ 1` Scalar-Point Codazzi Flatness (All 27 Triples Vanish!) -/

private lemma sum_fin_val_real (m : ℕ) :
    ∑ k : Fin (m + 1), (k.val : ℝ) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring

private lemma matPowDeriv_scalar (n : ℕ) (c : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    matPowDeriv n (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) H =
      ((n : ℝ) * c ^ (n - 1)) • H := by
  unfold matPowDeriv
  have hterm : ∀ k : Fin n,
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ (n - 1 - k.val) * H *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ k.val =
        (c ^ (n - 1)) • H := by
    intro k
    rw [smul_pow, one_pow, smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, ← pow_add,
      show k.val + (n - 1 - k.val) = n - 1 by omega]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ext i j
  simp only [Matrix.smul_apply, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma deepSymNTK_scalar_hasFDerivAt (m : ℕ) (g : ℝ) (a b : Fin 3) :
    let w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g, g, 0]
    let Ea := sym2Mat (stdE a)
    let Eb := sym2Mat (stdE b)
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u =>
            ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * g ^ (2 * m - 1)) *
              frobInner Ea (sym2Mat u * Eb + Eb * sym2Mat u)
          map_add' := fun u v => by
            rw [sym2Mat_add, Matrix.add_mul, Matrix.mul_add]
            rw [show sym2Mat u * Eb + sym2Mat v * Eb + (Eb * sym2Mat u + Eb * sym2Mat v) =
                (sym2Mat u * Eb + Eb * sym2Mat u) + (sym2Mat v * Eb + Eb * sym2Mat v) by abel]
            rw [frobInner_add_right, mul_add]
          map_smul' := fun (c : ℝ) u => by
            rw [sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
              frobInner_smul_right, RingHom.id_apply]
            change _ = c * _; ring }
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 3) => deepSymNTK m (sym2Mat w) Ea Eb) L w₀ := by
  intro w₀ Ea Eb L
  have hS0 : sym2Mat w₀ = g • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, w₀]
  have hpow_at : ∀ p : ℕ, (sym2Mat w₀) ^ (2 * p) = (g ^ (2 * p)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro p; rw [hS0, smul_pow, one_pow]
  have hterm : ∀ k : Fin (m + 1),
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin 3) =>
          frobInner Ea ((sym2Mat w * sym2Mat w) ^ (m - k.val) * Eb * (sym2Mat w * sym2Mat w) ^ k.val))
        (LinearMap.toContinuousLinearMap
          { toFun := fun u =>
              ((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (sym2Mat u * Eb) +
              ((2 * k.val : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (Eb * sym2Mat u)
            map_add' := fun u v => by
              rw [sym2Mat_add, Matrix.add_mul, Matrix.mul_add,
                frobInner_add_right, frobInner_add_right]; ring
            map_smul' := fun (c : ℝ) u => by
              rw [sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul,
                frobInner_smul_right, frobInner_smul_right, RingHom.id_apply]
              change _ = c * _; ring }) w₀ := by
    intro k
    have hrewrite :
        (fun w : EuclideanSpace ℝ (Fin 3) =>
          frobInner Ea ((sym2Mat w * sym2Mat w) ^ (m - k.val) * Eb * (sym2Mat w * sym2Mat w) ^ k.val)) =
        (fun w : EuclideanSpace ℝ (Fin 3) =>
          ∑ i : Fin 2, ∑ j : Fin 2, Eaᵀ i j *
            (∑ p : Fin 2, ∑ q : Fin 2,
              ((sym2Mat w) ^ (2 * (m - k.val))) j p * Eb p q *
                ((sym2Mat w) ^ (2 * k.val)) q i)) := by
      funext w
      have h1 : (sym2Mat w * sym2Mat w) ^ (m - k.val) = (sym2Mat w) ^ (2 * (m - k.val)) := by
        rw [← sq, ← pow_mul]
      have h2 : (sym2Mat w * sym2Mat w) ^ k.val = (sym2Mat w) ^ (2 * k.val) := by
        rw [← sq, ← pow_mul]
      rw [h1, h2]
      unfold frobInner
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hrewrite]
    have hsum_fderiv : ∀ {f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ}
        {f' : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ},
        (∀ i : Fin 2, HasFDerivAt (f i) (f' i) w₀) →
        HasFDerivAt (fun w => ∑ i : Fin 2, f i w) (∑ i : Fin 2, f' i) w₀ :=
      fun hf => (HasFDerivAt.sum fun i _ => hf i).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp [Finset.sum_apply])
    have hsum_fd :=
      hsum_fderiv fun i =>
        hsum_fderiv fun j =>
          (hsum_fderiv fun p =>
            hsum_fderiv fun q =>
              (((hasStrictFDerivAt_powMat_entry (2 * (m - k.val)) w₀ j p).hasFDerivAt.mul_const
                (Eb p q)).mul
                (hasStrictFDerivAt_powMat_entry (2 * k.val) w₀ q i).hasFDerivAt)).const_mul
            (Eaᵀ i j)
    refine hsum_fd.congr_fderiv ?_
    ext u
    have hcoeff1 :
        ((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * (m - k.val) - 1) * g ^ (2 * k.val) =
          ((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * m - 1) := by
      by_cases h0 : m - k.val = 0
      · simp [h0]
      · rw [mul_assoc, ← pow_add]; congr 2; omega
    have hcoeff2 :
        g ^ (2 * (m - k.val)) * (((2 * k.val : ℕ) : ℝ) * g ^ (2 * k.val - 1)) =
          ((2 * k.val : ℕ) : ℝ) * g ^ (2 * m - 1) := by
      by_cases h0 : k.val = 0
      · simp [h0]
      · rw [mul_left_comm, ← pow_add]; congr 2; omega
    have hLHS :
        (∑ i : Fin 2, ∑ j : Fin 2, Eaᵀ i j *
          ∑ p : Fin 2, ∑ q : Fin 2,
            (((sym2Mat w₀) ^ (2 * (m - k.val))) j p * Eb p q *
              matPowDeriv (2 * k.val) (sym2Mat w₀) (sym2Mat u) q i +
            ((sym2Mat w₀) ^ (2 * k.val)) q i *
              (matPowDeriv (2 * (m - k.val)) (sym2Mat w₀) (sym2Mat u) j p * Eb p q))) =
        ((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (sym2Mat u * Eb) +
        ((2 * k.val : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (Eb * sym2Mat u) := by
      simp_rw [hpow_at, hS0, matPowDeriv_scalar, Matrix.smul_apply, smul_eq_mul]
      have hsplit : ∀ i j p q : Fin 2,
          g ^ (2 * (m - k.val)) * (1 : Matrix (Fin 2) (Fin 2) ℝ) j p * Eb p q *
            (((2 * k.val : ℕ) : ℝ) * g ^ (2 * k.val - 1) * sym2Mat u q i) +
          g ^ (2 * k.val) * (1 : Matrix (Fin 2) (Fin 2) ℝ) q i *
            (((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * (m - k.val) - 1) * sym2Mat u j p * Eb p q) =
          (((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * m - 1)) *
            (sym2Mat u j p * Eb p q * (1 : Matrix (Fin 2) (Fin 2) ℝ) q i) +
          (((2 * k.val : ℕ) : ℝ) * g ^ (2 * m - 1)) *
            ((1 : Matrix (Fin 2) (Fin 2) ℝ) j p * Eb p q * sym2Mat u q i) := by
        intro i j p q
        rw [← hcoeff1, ← hcoeff2]; ring
      simp_rw [hsplit]
      unfold frobInner
      have hEa_sym : Eaᵀ = Ea := sym2Mat_transpose (stdE a)
      rw [hEa_sym]
      simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.reduceEq, if_true, if_false]
      ring
    change (∑ i : Fin 2, ∑ j : Fin 2, Eaᵀ i j *
          ∑ p : Fin 2, ∑ q : Fin 2,
            (((sym2Mat w₀) ^ (2 * (m - k.val))) j p * Eb p q *
              matPowDeriv (2 * k.val) (sym2Mat w₀) (sym2Mat u) q i +
            ((sym2Mat w₀) ^ (2 * k.val)) q i *
              (matPowDeriv (2 * (m - k.val)) (sym2Mat w₀) (sym2Mat u) j p * Eb p q))) = _ at hLHS
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, matPowDerivEntryCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [← hLHS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hsum' :
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) => deepSymNTK m (sym2Mat w) Ea Eb)
        (∑ k : Fin (m + 1), LinearMap.toContinuousLinearMap
          { toFun := fun u =>
              ((2 * (m - k.val) : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (sym2Mat u * Eb) +
              ((2 * k.val : ℕ) : ℝ) * g ^ (2 * m - 1) * frobInner Ea (Eb * sym2Mat u)
            map_add' := fun u v => by
              rw [sym2Mat_add, Matrix.add_mul, Matrix.mul_add,
                frobInner_add_right, frobInner_add_right]; ring
            map_smul' := fun (c : ℝ) u => by
              rw [sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul,
                frobInner_smul_right, frobInner_smul_right, RingHom.id_apply]
              change _ = c * _; ring }) w₀ :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
      simp [deepSymNTK, Finset.sum_apply])
  refine hsum'.congr_fderiv ?_
  ext u
  have hsk : ∑ k : Fin (m + 1), ((2 * k.val : ℕ) : ℝ) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    simp_rw [Nat.cast_mul, Nat.cast_ofNat]
    rw [← Finset.mul_sum, sum_fin_val_real m]
    ring
  have hsrev : ∑ k : Fin (m + 1), ((2 * (m - k.val) : ℕ) : ℝ) = (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
    have heq : ∑ k : Fin (m + 1), ((2 * (m - k.val) : ℕ) : ℝ) =
        ∑ k : Fin (m + 1), ((2 * k.val : ℕ) : ℝ) := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 2; omega
    exact heq.trans hsk
  simp only [ContinuousLinearMap.sum_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, hsrev, hsk]
  change _ = ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * g ^ (2 * m - 1)) *
    frobInner Ea (sym2Mat u * Eb + Eb * sym2Mat u)
  rw [frobInner_add_right]
  ring

/-- **Exact Scalar-Point First Derivative of `deepBalancedK m` for ALL Depths `L = m + 1 ≥ 1`**:
`∂_c K_{ab}(g^L I₂) = m g^{m-1} ⟨E_a, E_c E_b + E_b E_c⟩_F`. -/
theorem deep_spd2_dK_scalar (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    fderiv ℝ (fun z => deepBalancedK m z a b) y (stdE c) =
      (m : ℝ) * g ^ (m - 1) *
        frobInner (sym2Mat (stdE a))
          (sym2Mat (stdE c) * sym2Mat (stdE b) + sym2Mat (stdE b) * sym2Mat (stdE c)) := by
  intro y
  set w₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g, g, 0]
  have hw₀_spd : isSPD2 w₀ := by refine ⟨hg, hg, ?_⟩; simp [w₀]; nlinarith [mul_pos hg hg]
  have hroot_y : deepSymRoot m y = w₀ := by
    dsimp only [y]
    rw [← sym2PowMap_diag m g g]
    exact deepSymRoot_sym2PowMap_of_isSymPSD (sym2Mat_isSymPSD_of_isSPD2 hw₀_spd)
  have hroot_fd := deepSymRoot_hasFDerivAt_diag m hg hg
  have hF_fd : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 3) =>
        deepSymNTK m (sym2Mat w) (sym2Mat (stdE a)) (sym2Mat (stdE b))) _ w₀ :=
    deepSymNTK_scalar_hasFDerivAt m g a b
  rw [← hroot_y] at hF_fd
  have hcomp := hF_fd.comp y hroot_fd
  change fderiv ℝ
    ((fun w : EuclideanSpace ℝ (Fin 3) =>
        deepSymNTK m (sym2Mat w) (sym2Mat (stdE a)) (sym2Mat (stdE b))) ∘ deepSymRoot m)
    y (stdE c) = _
  rw [hcomp.fderiv]
  have hd2_eq : deepDiagDeriv2 m g g = ((m + 1 : ℕ) : ℝ) * g ^ m := by
    unfold deepDiagDeriv2
    have ht : ∀ k : Fin (m + 1), g ^ (m - k.val) * g ^ k.val = g ^ m := fun k => by
      rw [← pow_add, show m - k.val + k.val = m by omega]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set c0 := ((m + 1 : ℕ) : ℝ) * g ^ m
  have hc0_pos : 0 < c0 := mul_pos (by positivity) (pow_pos hg m)
  have he_symm :
      (diagCLE c0 c0 (deepDiagDeriv2 m g g)
        (ne_of_gt hc0_pos) (ne_of_gt hc0_pos)
        (ne_of_gt (deepDiagDeriv2_pos m hg hg))).symm (stdE c) =
      c0⁻¹ • stdE c := by
    ext i
    fin_cases c <;> fin_cases i <;> simp [diagCLE, stdE, hd2_eq, c0]
  change ((m : ℝ) * ((m + 1 : ℕ) : ℝ) * g ^ (2 * m - 1)) *
      frobInner (sym2Mat (stdE a))
        (sym2Mat ((diagCLE c0 c0 (deepDiagDeriv2 m g g) _ _ _).symm (stdE c)) * sym2Mat (stdE b) +
          sym2Mat (stdE b) * sym2Mat ((diagCLE c0 c0 (deepDiagDeriv2 m g g) _ _ _).symm (stdE c))) = _
  rw [he_symm, sym2Mat_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, frobInner_smul_right]
  cases m with
  | zero => simp
  | succ m' =>
      have hL0 : ((m' + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hg0 : g ≠ 0 := ne_of_gt hg
      have hpow_split : g ^ (2 * (m' + 1) - 1) = g ^ m' * g ^ (m' + 1) := by
        rw [← pow_add]; congr 1; omega
      have hne : ((m' + 1 + 1 : ℕ) : ℝ) * g ^ (m' + 1) ≠ 0 :=
        mul_ne_zero hL0 (pow_ne_zero _ hg0)
      have hcoeff :
          ((m' + 1 : ℕ) : ℝ) * ((m' + 1 + 1 : ℕ) : ℝ) * g ^ (2 * (m' + 1) - 1) * c0⁻¹ =
          ((m' + 1 : ℕ) : ℝ) * g ^ m' := by
        rw [hpow_split]
        calc ((m' + 1 : ℕ) : ℝ) * ((m' + 1 + 1 : ℕ) : ℝ) * (g ^ m' * g ^ (m' + 1)) *
              (((m' + 1 + 1 : ℕ) : ℝ) * g ^ (m' + 1))⁻¹
            = ((m' + 1 : ℕ) : ℝ) * g ^ m' *
              ((((m' + 1 + 1 : ℕ) : ℝ) * g ^ (m' + 1)) *
                (((m' + 1 + 1 : ℕ) : ℝ) * g ^ (m' + 1))⁻¹) := by ring
          _ = ((m' + 1 : ℕ) : ℝ) * g ^ m' := by rw [mul_inv_cancel₀ hne, mul_one]
      rw [Nat.add_sub_cancel, ← mul_assoc, hcoeff]

/-- **Exact Scalar-Point First Derivative of `deepBalancedG m` for ALL Depths `L = m + 1 ≥ 1`**:
`∂_c g_{ab}(g^L I₂) = -(L g^{2m})⁻² · m g^{m-1} ⟨E_a, E_c E_b + E_b E_c⟩_F`. -/
theorem deep_spd2_dg_scalar (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    let c0 : ℝ := ((m + 1 : ℕ) : ℝ) * g ^ (2 * m)
    fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) =
      -(c0⁻¹ ^ 2 * ((m : ℝ) * g ^ (m - 1) *
        frobInner (sym2Mat (stdE a))
          (sym2Mat (stdE c) * sym2Mat (stdE b) + sym2Mat (stdE b) * sym2Mat (stdE c)))) := by
  intro y c0
  rcases deepBalancedK_regular_at_diag m hg hg with ⟨hK_diff, hg_diff, hgK, hKg⟩
  have hK22_scalar : deepK22 m g g = c0 := by
    unfold deepK22
    have ht : ∀ r : Fin (m + 1), g ^ (2 * r.val) * g ^ (2 * (m - r.val)) = g ^ (2 * m) := fun r => by
      rw [← pow_add]; congr 1; omega
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hKy_entry : ∀ r s : Fin 3, deepBalancedK m y r s = if r = s then c0 else 0 := by
    intro r s
    set S0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, g]]
    have hS0_sym : S0ᵀ = S0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hS0_pow : S0 ^ (m + 1) = sym2Mat y := by
      rw [e14_diag_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y]
    have hev := deepBalancedK_eq_deepSymNTK m S0 y hS0_sym hS0_pow (stdE r) (stdE s)
    have hdot : dotProduct (stdE r) ((deepBalancedK m y).mulVec (stdE s)) =
        deepBalancedK m y r s := by simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot, deepSymNTK_diag_eq m g g (stdE r) (stdE s), hK22_scalar] at hev
    fin_cases r <;> fin_cases s <;> simpa [stdE, c0] using hev
  have hc0_pos : 0 < c0 := mul_pos (by positivity) (pow_pos hg _)
  have hgy_entry : ∀ r s : Fin 3, deepBalancedG m y r s = if r = s then c0⁻¹ else 0 := by
    intro r s
    have hm : (deepBalancedK m y * deepBalancedG m y) r s =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) r s :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M r s) hKg
    rw [Matrix.mul_apply, Finset.sum_eq_single r] at hm
    · simp only [hKy_entry, if_true, Matrix.one_apply] at hm
      by_cases hrs : r = s
      · subst hrs; simp only [if_true] at hm ⊢; exact eq_inv_of_mul_eq_one_right hm
      · simp only [if_neg hrs] at hm ⊢
        exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hc0_pos)
    · intro u _ hur; rw [hKy_entry r u, if_neg hur.symm, zero_mul]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hd := sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK hKg a c b
  rw [Finset.sum_eq_single a] at hd
  · rw [Finset.sum_eq_single b] at hd
    · change deepBalancedG m y a a * fderiv ℝ (fun z => deepBalancedK m z a b) y (stdE c) *
          deepBalancedG m y b b = -fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) at hd
      rw [hgy_entry a a, hgy_entry b b, if_pos rfl, if_pos rfl] at hd
      have hdg : fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) =
          -(c0⁻¹ * fderiv ℝ (fun z => deepBalancedK m z a b) y (stdE c) * c0⁻¹) :=
        neg_eq_iff_eq_neg.mp hd.symm
      rw [hdg, deep_spd2_dK_scalar m hg a b c]
      ring
    · intro v _ hvb; rw [hgy_entry v b, if_neg hvb, mul_zero]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro u _ hua
    exact Finset.sum_eq_zero fun v _ => by rw [hgy_entry a u, if_neg hua.symm, zero_mul, zero_mul]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- **All-Depth `L ≥ 1` Scalar-Point Codazzi Flatness (All `3×3×3 = 27` Triples Vanish!)**:
At every scalar matrix `P = g^L I₂` (`g > 0`), `∂_c g_{ab} = ∂_b g_{ac}` for ALL `a, b, c : Fin 3`. -/
theorem deep_spd2_scalar_codazzi_all_zero (m : ℕ) {g : ℝ} (hg : 0 < g) (a b c : Fin 3) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), g ^ (m + 1), 0]
    fderiv ℝ (fun z => deepBalancedG m z a b) y (stdE c) =
      fderiv ℝ (fun z => deepBalancedG m z a c) y (stdE b) := by
  intro y
  rw [deep_spd2_dg_scalar m hg a b c, deep_spd2_dg_scalar m hg a c b,
    add_comm (sym2Mat (stdE c) * sym2Mat (stdE b))]

/-! ### 4. Unconditional All-Depth `SPD(2)` No-Mirror-Descent & Concrete Witnesses -/

/-- **Unconditional All-Depth `SPD(2)` Exact Codazzi Formula** (zero abstract `(K, gMet)` input!):
For EVERY `L = m + 1 ≥ 1` and ANY `g, h > 0` with `g ≠ h` (`a = g^L, b = h^L`),
the canonical inverse balanced NTK metric `deepBalancedG m` satisfies:
`∂₂ g₂₀ - ∂₀ g₂₂ = (a - b) · T(m, g, h) / (L · g^{2m} · K₂₂(m, g, h)²)`. -/
theorem deep_spd2_codazzi_diag_exact (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => deepBalancedG m z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG m z 2 2) y (stdE 0) =
      (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2) := by
  intro a b y
  have hpow_ne : g ^ (m + 1) ≠ h ^ (m + 1) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt hg) (Nat.succ_ne_zero m))
    · exact ne_of_gt (pow_lt_pow_left₀ hgt (le_of_lt hh) (Nat.succ_ne_zero m))
  rcases deepBalancedK_regular_at_diag m hg hh with ⟨hK_diff, hg_diff, hgK, hKg⟩
  exact deep_codazzi_diag_exact m hg hh hpow_ne hK_diff hg_diff hgK hKg
    (deepBalancedK_eq_deepSymNTK m)

/-- **Unconditional All-Depth `L ≥ 2` Sign & Non-Vanishing on `deepBalancedG m`**. -/
theorem deep_spd2_codazzi_diag_nonzero_and_sign {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    let obs := fderiv ℝ (fun z => deepBalancedG m z 2 0) y (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG m z 2 2) y (stdE 0)
    obs ≠ 0 ∧ (h < g → 0 < obs) ∧ (g < h → obs < 0) := by
  intro y obs
  have heq := deep_spd2_codazzi_diag_exact m hg hh hne
  dsimp only at heq
  change obs = _ at heq
  rw [heq]
  exact deep_codazzi_diag_sign_and_nonzero hm hg hh hne

/-- **Unconditional All-Depth `L ≥ 2` No Local `C³` Mirror-Descent Potential on `SPD(2)`**:
For EVERY finite depth `L = m + 1 ≥ 2` and EVERY non-scalar diagonal `P = diag(g^L, h^L) ∈ SPD(2)`
(`g, h > 0, g ≠ h`), NO `C³` scalar potential `ψ` satisfies `deepBalancedG m = ∇² ψ` in any
neighborhood of `y = (g^L, h^L, 0)`! -/
theorem deep_spd2_no_local_hessian_potential {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          deepBalancedG m z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  rcases deepBalancedK_regular_at_diag m hg hh with ⟨hK_diff, hg_diff, hgK, hKg⟩
  exact deep_no_local_hessian_potential hm hg hh hne hK_diff hg_diff hgK hKg
    (deepBalancedK_eq_deepSymNTK m)

/-- **Unconditional All-Depth `L ≥ 2` Non-Integrable Horizontal Distribution via `C06`**:
For ANY closed `C²` realization `Φ : E → ℝ³` hitting `P = diag(g^L, h^L)` (`g ≠ h, L ≥ 2`)
with `ntk2 = deepBalancedK m ∘ Φ` locally, `P_H[X_{e_j}, X_{e_k}] ≠ 0` for some `j, k`. -/
theorem deep_spd2_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3,
      ntk2 Φ x (stdE r) (stdE s) = deepBalancedK m (Φ x) r s) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  rcases deepBalancedK_regular_at_diag m hg hh with ⟨hK_diff, hg_diff, hgK, hKg⟩
  rw [← hθ] at hK_diff hg_diff hgK hKg
  exact deep_horizProj_lieBracket_ne_zero hm hg hh hne hΦ hθ hclosed hK_diff hg_diff hgK hKg
    (deepBalancedK_eq_deepSymNTK m)

/-- **Concrete Unconditional Witness directly on `deepBalancedG m` (`g = 2, h = 1` & scalar `g = 2`)**:
- `L = 1` (`m = 0`) at `diag(2, 1)`: `∂₂ g₂₀ - ∂₀ g₂₂ = 0`;
- `L = 2` (`m = 1`) at `diag(4, 1)`: `∂₂ g₂₀ - ∂₀ g₂₂ = 3 / 200`;
- `L = 3` (`m = 2`) at `diag(8, 1)`: `∂₂ g₂₀ - ∂₀ g₂₂ = 1 / 336`;
- `L = 3` (`m = 2`) at scalar `diag(8, 8)`: ALL 27 Codazzi differences vanish! -/
theorem deep_spd2_codazzi_witness :
    let y1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 1, 0]
    let y2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![4, 1, 0]
    let y3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 1, 0]
    let yI3 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![8, 8, 0]
    (fderiv ℝ (fun z => deepBalancedG 0 z 2 0) y1 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 0 z 2 2) y1 (stdE 0) = 0) ∧
    (fderiv ℝ (fun z => deepBalancedG 1 z 2 0) y2 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 1 z 2 2) y2 (stdE 0) = (3 : ℝ) / 200) ∧
    (fderiv ℝ (fun z => deepBalancedG 2 z 2 0) y3 (stdE 2) -
      fderiv ℝ (fun z => deepBalancedG 2 z 2 2) y3 (stdE 0) = (1 : ℝ) / 336) ∧
    (∀ a b c : Fin 3,
      fderiv ℝ (fun z => deepBalancedG 2 z a b) yI3 (stdE c) =
        fderiv ℝ (fun z => deepBalancedG 2 z a c) yI3 (stdE b)) := by
  intro y1 y2 y3 yI3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := deep_spd2_codazzi_diag_exact 0 (g := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    norm_num at h
    simpa [y1, deepT] using h
  · have h := deep_spd2_codazzi_diag_exact 1 (g := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    norm_num at h
    rw [show y2 = WithLp.toLp 2 ![4, 1, 0] from rfl, h]
    simp [deepT, deepK22, Fin.sum_univ_two]; norm_num
  · have h := deep_spd2_codazzi_diag_exact 2 (g := 2) (h := 1) (by norm_num) (by norm_num) (by norm_num)
    dsimp only at h
    norm_num at h
    rw [show y3 = WithLp.toLp 2 ![8, 1, 0] from rfl, h]
    simp [deepT, deepK22, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num
  · intro a b c
    have h := deep_spd2_scalar_codazzi_all_zero 2 (g := 2) (by norm_num) a b c
    dsimp only at h
    norm_num at h
    exact h

end TheoryLab.NNSubRiemannian
