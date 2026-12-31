import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A43MultiTokenAttnPrePostNorm

/-!
# A44 (`A-3` | `A39 × A41 × A43`):
# Exact Backpropagation PL, Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Attention GD
# & Non-Uniform Learned-`B` Post-Norm Contraction

Closes the two open core gaps of `FRAMEWORK.md` **`A-3`** (*"open: non-uniform learned `B_ℓ`
Post-Norm contraction, full backward-Jacobian exact `∇L` PL & multi-step `(W_t, B_t)`
self-attention GD trajectories"*), directly reusing `A39` (`rmsNormEpsDerivCLM`,
`rmsNormEpsDerivCLM_opNorm_le`, `hasFDerivAt_rmsNormEps`), `A41` (`Euc`, `matCLM`,
`matCLM_opNorm_le_frobNorm`, `outerVec`, `frobNorm_outerVec`, `inner_matCLM_eq_frobInner`,
`tanhVec`, `hasDerivAt_tanh'`, `sech_sq_eq_one_sub_tanh_sq`, `tanh_bounds_four_fifths_six_fifths`,
`norm_rmsNormEps_sub_le_two`), `A43` (`smProb`, `smProb_l1_sub_le`, `tokMax`, `tokNormSq`,
`tokL1`, `attnLogits`, `attnProb`, `attnAvg`, `attnOut`, `rnSeq`, `orthTokens`,
`preNormAttnState`, `preNormAttnLoss`, `preNormAttnState_drift_le`, `symSoftmax_gram_lower`),
and `M31` (`frobNorm_sq_eq_sum`, `frobNorm_nonneg`, `frobNorm_add_le`):

1. **Exact `RMSNorm_ε` Derivative Geometry (`rmsNormEpsDerivCLM_symm`,
   `rmsNormEpsDerivCLM_opNorm_le_div`, `rmsNormEpsDerivCLM_sub_le`)**:
   - Self-adjointness, sharp `1 / √(c₀² + ε)` operator-norm bound, and
     `6 / (√d (c₀² + ε))` operator-norm Lipschitzness via unit-scaled `x̂ = x / s(x)`.
2. **Exact Closed-Form Full-Stack Backpropagation (`hasDerivAt_attnAvg_curve`,
   `hasDerivAt_preNormAttnLoss_line`)**:
   - Explicit backward cotangent recursion `deltaAt ℓ`, exact gradients `exactGradW ℓ` and
     `exactGradB ℓ`, proved via `HasDerivAt` to be the **exact** directional derivative of
     `preNormAttnLoss` for ALL `T, d, L ≥ 1, ε > 0, B, W, ΔB, ΔW, X₀, YStar`.
3. **Backward-Jacobian Bounds & True-Gradient `L`-Independent PL (`backprop_delta_bounds`,
   `exactGrad_norm_le`, `preNorm_attn_exact_grad_pl_lower`)**:
   - Column-sum-controlled backward adjoint bound `‖δ_ℓ‖₂ ≤ e^{γ_bk} ‖r‖₂` and
     `‖δ_ℓ - r‖₂ ≤ (e^{γ_bk} - 1) ‖r‖₂`;
   - Exact PL lower bound `∑_ℓ (‖∇_{B_ℓ} L‖_F² + ‖∇_{W_ℓ} L‖_F²) ≥ ∑_ℓ ‖∇_{W_ℓ} L‖_F² ≥ (2 μ₀ / L) L(B, W)`
     with `μ₀ = (s₀ · gap)² / 4 > 0` **100% independent of depth `L`**, for ALL `T ≤ d`, ALL `L ≥ 1`,
     and ALL learned `(B_ℓ, W_ℓ)` in `‖B_ℓ - β I_d‖_F ≤ R_B, ‖W_ℓ‖_F ≤ R_W`.
4. **Full-Stack `(β₀ / L)`-Smoothness & Multi-Step Joint `(B_t, W_t)` GD Global Convergence
   (`exactGrad_lipschitz_on_ball`, `preNorm_attn_gd_descent_step`,
   `preNorm_attn_joint_gd_global_convergence`)**:
   - Explicit `L`-independent smoothness constant `smoothConst0 T d ε R_W M_B R_r`;
   - Step size `η = c_η L` (`0 < c_η ≤ min (1 / β₀) (1 / (2 μ₀))`) yields `L`-independent
     linear rate `q = 1 - c_η μ₀ ∈ (0, 1)`, automatic infinite-horizon ball trapping, and
     `L(B_t, W_t) ≤ q^t L(B₀, W₀) → 0`.
5. **Non-Uniform Learned-`B` Post-Norm Contraction (`postNorm_attn_learnedB_contraction`)**:
   - Global finite-perturbation `tokMax` contraction `q ≤ 97/100 < 1` on `[4/5, 6/5]^{2T}`
     for ALL `T ≥ 1`, ALL `‖W - 20 I₂‖_F ≤ 1/2`, and ALL **non-uniform** `‖B‖_F ≤ 1/500`.
6. **Concrete `T = 2, d = 2, ε = 1/4, β = 1` Separation Witness
   (`a44_exact_grad_gd_and_learnedB_post_witness`)**.
-/

open scoped BigOperators Matrix
open Real
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A39PrePostNorm
open TheoryLab.NNSubRiemannian.A41TrainedPrePost
open TheoryLab.NNSubRiemannian.A43AttnPrePost

namespace TheoryLab.NNSubRiemannian.A44AttnExactGD

/-! ### 1. Matrix, `tokNormSq` & `rmsNormEpsDerivCLM` Helper Geometry -/

lemma inner_matCLM_transpose {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u v : Euc d) :
    inner ℝ u (matCLM W v) = inner ℝ (matCLM Wᵀ u) v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, matCLM_apply,
    Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

lemma frobNorm_transpose {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm Wᵀ = frobNorm W := by
  have hsq : frobNorm Wᵀ ^ 2 = frobNorm W ^ 2 := by
    simp only [M31.frobNorm_sq_eq_sum, Matrix.transpose_apply]
    exact Finset.sum_comm
  nlinarith [M31.frobNorm_nonneg Wᵀ, M31.frobNorm_nonneg W]

lemma frobNorm_sub_eq_neg {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) = frobNorm (B - A) := by
  have h : A - B = (-1 : ℝ) • (B - A) := by ext i j; simp
  rw [h, frobNorm_smul]; norm_num

lemma frobNorm_finset_sum_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frobInner_eq_sum]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (M31.frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

lemma frobNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have h : A - B = A + (-1 : ℝ) • B := by ext i j; simp [sub_eq_add_neg]
  rw [h]
  refine (M31.frobNorm_add_le A ((-1 : ℝ) • B)).trans ?_
  rw [frobNorm_smul]; norm_num

lemma frobNorm_id_eq_sqrt {d : ℕ} :
    frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) = Real.sqrt (d : ℝ) := by
  unfold frobNorm
  rw [frobInner_eq_sum, Fintype.sum_prod_type]
  congr 1
  simp [Matrix.one_apply]

lemma frobInner_smul_left' {d : ℕ} (a : ℝ) (M N : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (a • M) N = a * frobInner M N := by
  simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma frobInner_sum_left' {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin d) (Fin d) ℝ) (N : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (∑ i ∈ s, f i) N = ∑ i ∈ s, frobInner (f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner_eq_sum]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [frobInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

lemma frobInner_sub_left' {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  simp only [frobInner_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma frobInner_comm' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = frobInner B A := by
  simp only [frobInner_eq_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma attnProb_pos {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i j : Fin T) : 0 < attnProb B Z i j :=
  smProb_pos hT _ j

lemma attnProb_sum_one {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (i : Fin T) : ∑ j : Fin T, attnProb B Z i j = 1 :=
  smProb_sum_one hT _

lemma norm_attnAvg_le_of_tokMax {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) {R : ℝ} (hZ : tokMax hT Z ≤ R) (i : Fin T) :
    ‖attnAvg B Z i‖ ≤ R :=
  (norm_attnAvg_le hT B Z i).trans hZ

lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

lemma sqrt_sum_add_le' {T : ℕ} (a b : Fin T → ℝ) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    Real.sqrt (∑ k : Fin T, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k : Fin T, a k ^ 2) + Real.sqrt (∑ k : Fin T, b k ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T)) a b
  have hcr : ∑ k, a k * b k ≤ Real.sqrt (∑ k, a k ^ 2) * Real.sqrt (∑ k, b k ^ 2) := by
    have hsr := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (hb k)),
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsr
  have hsq' : ∑ k, (a k + b k) ^ 2 ≤
      (Real.sqrt (∑ k, a k ^ 2) + Real.sqrt (∑ k, b k ^ 2)) ^ 2 := by
    have hexp : ∑ k, (a k + b k) ^ 2 = (∑ k, a k ^ 2) + 2 * (∑ k, a k * b k) + ∑ k, b k ^ 2 := by
      calc ∑ k, (a k + b k) ^ 2
          = ∑ k, (a k ^ 2 + 2 * (a k * b k) + b k ^ 2) := Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp]
    have ha' : Real.sqrt (∑ k : Fin T, a k ^ 2) ^ 2 = ∑ k : Fin T, a k ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (a k))
    have hb' : Real.sqrt (∑ k : Fin T, b k ^ 2) ^ 2 = ∑ k : Fin T, b k ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (b k))
    nlinarith
  have hsr := Real.sqrt_le_sqrt hsq'
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsr

lemma sqrt_sum_scalar_schur_le {T : ℕ} (M : Fin T → Fin T → ℝ) (a : Fin T → ℝ) {A B' : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hA : 0 ≤ A) (hB' : 0 ≤ B')
    (hcol : ∀ k, ∑ i, |M i k| ≤ A) (hrow : ∀ i, ∑ k, |M i k| ≤ B') :
    Real.sqrt (∑ k : Fin T, (∑ i : Fin T, |M i k| * a i) ^ 2) ≤
      Real.sqrt (A * B') * Real.sqrt (∑ i : Fin T, a i ^ 2) := by
  have _ := ha
  have hsq : ∑ k : Fin T, (∑ i : Fin T, |M i k| * a i) ^ 2 ≤ A * B' * ∑ i : Fin T, a i ^ 2 := by
    have hpt : ∀ k : Fin T, (∑ i : Fin T, |M i k| * a i) ^ 2 ≤ A * ∑ i : Fin T, |M i k| * a i ^ 2 := fun k => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
        (fun i => Real.sqrt |M i k|) (fun i => Real.sqrt |M i k| * a i)
      have hl : ∑ i : Fin T, Real.sqrt |M i k| * (Real.sqrt |M i k| * a i) = ∑ i : Fin T, |M i k| * a i :=
        Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : ∑ i : Fin T, Real.sqrt |M i k| ^ 2 = ∑ i : Fin T, |M i k| :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : ∑ i : Fin T, (Real.sqrt |M i k| * a i) ^ 2 = ∑ i : Fin T, |M i k| * a i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      rw [hl, hr1, hr2] at hcs
      have hnn : 0 ≤ ∑ i : Fin T, |M i k| * a i ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact hcs.trans (mul_le_mul_of_nonneg_right (hcol k) hnn)
    calc ∑ k : Fin T, (∑ i : Fin T, |M i k| * a i) ^ 2
        ≤ ∑ k : Fin T, A * ∑ i : Fin T, |M i k| * a i ^ 2 := Finset.sum_le_sum fun k _ => hpt k
      _ = A * ∑ i : Fin T, (∑ k : Fin T, |M i k|) * a i ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ A * ∑ i : Fin T, B' * a i ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)) hA
      _ = A * B' * ∑ i : Fin T, a i ^ 2 := by rw [← Finset.mul_sum]; ring
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (mul_nonneg hA hB')] at hsr

lemma abs_frobInner_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hsq : frobInner A B ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [frobInner_eq_sum, mul_pow, M31.frobNorm_sq_eq_sum, M31.frobNorm_sq_eq_sum,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    simpa only [sq] using hcs
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs,
    Real.sqrt_sq (mul_nonneg (M31.frobNorm_nonneg A) (M31.frobNorm_nonneg B))] at hsr

lemma tokNormSq_nonneg {T d : ℕ} (X : Fin T → Euc d) : 0 ≤ tokNormSq X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_le_sqrt_tokNormSq {T d : ℕ} (X : Fin T → Euc d) (i : Fin T) :
    ‖X i‖ ≤ Real.sqrt (tokNormSq X) := by
  have h : ‖X i‖ ^ 2 ≤ tokNormSq X :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖X j‖) (Finset.mem_univ i)
  have hsr := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsr

lemma sqrt_tokNormSq_le_sqrt_T_mul_tokMax {T d : ℕ} (hT : 0 < T) (X : Fin T → Euc d) :
    Real.sqrt (tokNormSq X) ≤ Real.sqrt (T : ℝ) * tokMax hT X := by
  have hsq : tokNormSq X ≤ (Real.sqrt (T : ℝ) * tokMax hT X) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    calc ∑ i : Fin T, ‖X i‖ ^ 2
        ≤ ∑ _i : Fin T, tokMax hT X ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_tokMax hT X i) 2
      _ = (T : ℝ) * tokMax hT X ^ 2 := by simp
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (tokMax_nonneg hT X))] at hsr

lemma sqrt_tokNormSq_add_le {T d : ℕ} (X Y : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => X i + Y i)) ≤
      Real.sqrt (tokNormSq X) + Real.sqrt (tokNormSq Y) := by
  have hsq : tokNormSq (fun i => X i + Y i) ≤
      (Real.sqrt (tokNormSq X) + Real.sqrt (tokNormSq Y)) ^ 2 := by
    have hexp : tokNormSq (fun i => X i + Y i) ≤
        tokNormSq X + 2 * ∑ i : Fin T, ‖X i‖ * ‖Y i‖ + tokNormSq Y := by
      unfold tokNormSq
      have hterm : ∀ i : Fin T, ‖X i + Y i‖ ^ 2 ≤ ‖X i‖ ^ 2 + 2 * (‖X i‖ * ‖Y i‖) + ‖Y i‖ ^ 2 := by
        intro i
        have h := norm_add_le (X i) (Y i)
        nlinarith [norm_nonneg (X i + Y i), norm_nonneg (X i), norm_nonneg (Y i)]
      calc ∑ i : Fin T, ‖X i + Y i‖ ^ 2
          ≤ ∑ i : Fin T, (‖X i‖ ^ 2 + 2 * (‖X i‖ * ‖Y i‖) + ‖Y i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin T, ‖X i‖ ^ 2) + 2 * (∑ i : Fin T, ‖X i‖ * ‖Y i‖) +
              ∑ i : Fin T, ‖Y i‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
      (fun i => ‖X i‖) (fun i => ‖Y i‖)
    have hcross : ∑ i : Fin T, ‖X i‖ * ‖Y i‖ ≤
        Real.sqrt (tokNormSq X) * Real.sqrt (tokNormSq Y) := by
      have hsr := Real.sqrt_le_sqrt hcs
      unfold tokNormSq at hsr ⊢
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsr
      exact hsr
    have hsqx : Real.sqrt (tokNormSq X) ^ 2 = tokNormSq X := Real.sq_sqrt (tokNormSq_nonneg X)
    have hsqy : Real.sqrt (tokNormSq Y) ^ 2 = tokNormSq Y := Real.sq_sqrt (tokNormSq_nonneg Y)
    nlinarith
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsr

lemma sqrt_tokNormSq_sub_le {T d : ℕ} (X Y : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => X i - Y i)) ≤
      Real.sqrt (tokNormSq X) + Real.sqrt (tokNormSq Y) := by
  have h := sqrt_tokNormSq_add_le X (fun i => -Y i)
  have h1 : tokNormSq (fun i => X i + -Y i) = tokNormSq (fun i => X i - Y i) := by
    refine Finset.sum_congr rfl fun i _ => by simp [sub_eq_add_neg]
  have h2 : tokNormSq (fun i => -Y i) = tokNormSq Y := by
    refine Finset.sum_congr rfl fun i _ => by simp
  rwa [h1, h2] at h

lemma sqrt_tokNormSq_smul {T d : ℕ} (c : ℝ) (X : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => c • X i)) = |c| * Real.sqrt (tokNormSq X) := by
  have h : tokNormSq (fun i => c • X i) = c ^ 2 * tokNormSq X := by
    unfold tokNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma sqrt_tokNormSq_add_three_le {T d : ℕ} (X Y Z : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => X i + Y i + Z i)) ≤
      Real.sqrt (tokNormSq X) + Real.sqrt (tokNormSq Y) + Real.sqrt (tokNormSq Z) :=
  (sqrt_tokNormSq_add_le (fun i => X i + Y i) Z).trans
    (add_le_add (sqrt_tokNormSq_add_le X Y) le_rfl)

/-- Schur test bound on token-mixing operator `k ↦ ∑_i M_{ik} • v_i`. -/
lemma sqrt_tokNormSq_matVec_le {T d : ℕ} (M : Fin T → Fin T → ℝ) (v : Fin T → Euc d)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcol : ∀ k : Fin T, ∑ i : Fin T, |M i k| ≤ A)
    (hrow : ∀ i : Fin T, ∑ k : Fin T, |M i k| ≤ B) :
    Real.sqrt (tokNormSq (fun k => ∑ i : Fin T, M i k • v i)) ≤
      Real.sqrt (A * B) * Real.sqrt (tokNormSq v) := by
  have hsq : tokNormSq (fun k => ∑ i : Fin T, M i k • v i) ≤ A * B * tokNormSq v := by
    unfold tokNormSq
    have hpt : ∀ k : Fin T, ‖∑ i : Fin T, M i k • v i‖ ^ 2 ≤
        A * ∑ i : Fin T, |M i k| * ‖v i‖ ^ 2 := fun k => by
      have h1 : ‖∑ i : Fin T, M i k • v i‖ ≤ ∑ i : Fin T, |M i k| * ‖v i‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
        (fun i => Real.sqrt |M i k|) (fun i => Real.sqrt |M i k| * ‖v i‖)
      have hl : ∑ i : Fin T, Real.sqrt |M i k| * (Real.sqrt |M i k| * ‖v i‖) =
          ∑ i : Fin T, |M i k| * ‖v i‖ :=
        Finset.sum_congr rfl fun i _ => by
          rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : ∑ i : Fin T, Real.sqrt |M i k| ^ 2 = ∑ i : Fin T, |M i k| :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : ∑ i : Fin T, (Real.sqrt |M i k| * ‖v i‖) ^ 2 =
          ∑ i : Fin T, |M i k| * ‖v i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      rw [hl, hr1, hr2] at hcs
      have hsum_nn : 0 ≤ ∑ i : Fin T, |M i k| * ‖v i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact h2.trans (hcs.trans (mul_le_mul_of_nonneg_right (hcol k) hsum_nn))
    calc ∑ k : Fin T, ‖∑ i : Fin T, M i k • v i‖ ^ 2
        ≤ ∑ k : Fin T, A * ∑ i : Fin T, |M i k| * ‖v i‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => hpt k
      _ = A * ∑ i : Fin T, (∑ k : Fin T, |M i k|) * ‖v i‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ A * ∑ i : Fin T, B * ‖v i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)) hA
      _ = A * B * ∑ i : Fin T, ‖v i‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (mul_nonneg hA hB)] at hsr

/-- Weighted Schur bound when `‖u k‖ ≤ ∑_i |M_{ik}| * a_i`. -/
lemma sqrt_tokNormSq_of_le_matVec {T d : ℕ} (u : Fin T → Euc d) (M : Fin T → Fin T → ℝ)
    (a : Fin T → ℝ) (ha : ∀ i, 0 ≤ a i) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcol : ∀ k : Fin T, ∑ i : Fin T, |M i k| ≤ A)
    (hrow : ∀ i : Fin T, ∑ k : Fin T, |M i k| ≤ B)
    (hu : ∀ k : Fin T, ‖u k‖ ≤ ∑ i : Fin T, |M i k| * a i) :
    Real.sqrt (tokNormSq u) ≤ Real.sqrt (A * B) * Real.sqrt (∑ i : Fin T, a i ^ 2) := by
  have _ := ha
  have hsq : tokNormSq u ≤ A * B * ∑ i : Fin T, a i ^ 2 := by
    unfold tokNormSq
    have hpt : ∀ k : Fin T, ‖u k‖ ^ 2 ≤ A * ∑ i : Fin T, |M i k| * a i ^ 2 := fun k => by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hu k) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
        (fun i => Real.sqrt |M i k|) (fun i => Real.sqrt |M i k| * a i)
      have hl : ∑ i : Fin T, Real.sqrt |M i k| * (Real.sqrt |M i k| * a i) =
          ∑ i : Fin T, |M i k| * a i :=
        Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hr1 : ∑ i : Fin T, Real.sqrt |M i k| ^ 2 = ∑ i : Fin T, |M i k| :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (abs_nonneg _)
      have hr2 : ∑ i : Fin T, (Real.sqrt |M i k| * a i) ^ 2 =
          ∑ i : Fin T, |M i k| * a i ^ 2 :=
        Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      rw [hl, hr1, hr2] at hcs
      have hnn : 0 ≤ ∑ i : Fin T, |M i k| * a i ^ 2 :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
      exact h2.trans (hcs.trans (mul_le_mul_of_nonneg_right (hcol k) hnn))
    calc ∑ k : Fin T, ‖u k‖ ^ 2
        ≤ ∑ k : Fin T, A * ∑ i : Fin T, |M i k| * a i ^ 2 := Finset.sum_le_sum fun k _ => hpt k
      _ = A * ∑ i : Fin T, (∑ k : Fin T, |M i k|) * a i ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ A * ∑ i : Fin T, B * a i ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)) hA
      _ = A * B * ∑ i : Fin T, a i ^ 2 := by rw [← Finset.mul_sum]; ring
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (mul_nonneg hA hB)] at hsr

lemma sqrt_tokNormSq_le_of_norm_le {T d : ℕ} (u v : Fin T → Euc d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i : Fin T, ‖u i‖ ≤ C * ‖v i‖) :
    Real.sqrt (tokNormSq u) ≤ C * Real.sqrt (tokNormSq v) := by
  have hsq : tokNormSq u ≤ C ^ 2 * tokNormSq v := by
    unfold tokNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    rwa [mul_pow] at this
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC] at hsr

lemma tokMax_add_le {T d : ℕ} (hT : 0 < T) (X Y : Fin T → Euc d) :
    tokMax hT (fun i => X i + Y i) ≤ tokMax hT X + tokMax hT Y := by
  rw [tokMax_le_iff]; intro i
  exact (norm_add_le (X i) (Y i)).trans (add_le_add (norm_le_tokMax hT X i) (norm_le_tokMax hT Y i))

lemma tokMax_smul {T d : ℕ} (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) (X : Fin T → Euc d) :
    tokMax hT (fun i => c • X i) = c * tokMax hT X := by
  refine le_antisymm ?_ ?_
  · rw [tokMax_le_iff]; intro i
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_le_tokMax hT X i) hc
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup'
      (⟨⟨0, hT⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin T)).Nonempty) (fun i => ‖X i‖)
    have h := norm_le_tokMax hT (fun i => c • X i) i₀
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc] at h
    have heq : ‖X i₀‖ = tokMax hT X := hi₀.symm
    rwa [heq] at h

/-- Self-adjointness of `rmsNormEpsDerivCLM ε x`. -/
theorem rmsNormEpsDerivCLM_symm {d : ℕ} (ε : ℝ) (x u v : Euc d) :
    inner ℝ u (rmsNormEpsDerivCLM ε x v) = inner ℝ (rmsNormEpsDerivCLM ε x u) v := by
  simp only [rmsNormEpsDerivCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [inner_smul_right, inner_smul_left, inner_sub_right, inner_sub_left,
    inner_smul_right, inner_smul_left]
  simp only [conj_trivial]
  rw [real_inner_comm u x]
  ring

/-- Sharp `1 / √(c₀² + ε)` operator-norm bound on `rmsNormEpsDerivCLM ε x` when `c₀² d ≤ ‖x‖²`. -/
theorem rmsNormEpsDerivCLM_opNorm_le_div {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀) {x : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) :
    ‖rmsNormEpsDerivCLM ε x‖ ≤ 1 / Real.sqrt (c₀ ^ 2 + ε) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have _ := hc₀
  have h1 := rmsNormEpsDerivCLM_opNorm_le hd hε x
  have h2 : Real.sqrt (d : ℝ) / Real.sqrt (‖x‖ ^ 2 + (d : ℝ) * ε) ≤
      1 / Real.sqrt (c₀ ^ 2 + ε) := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)),
      one_mul, ← Real.sqrt_mul hd_pos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  exact h1.trans h2

set_option maxHeartbeats 400000 in
/-- Elementary `6 / (√d (c₀² + ε))` operator-norm Lipschitz bound for `rmsNormEpsDerivCLM ε`
on `{x : c₀² d ≤ ‖x‖²}` via unit-scaled `x̂ = x / s(x)`. -/
theorem rmsNormEpsDerivCLM_sub_le {d : ℕ} {ε c₀ : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 ≤ c₀)
    {x y : Euc d} (hx : c₀ ^ 2 * (d : ℝ) ≤ ‖x‖ ^ 2) (hy : c₀ ^ 2 * (d : ℝ) ≤ ‖y‖ ^ 2)
    (v : Euc d) :
    ‖rmsNormEpsDerivCLM ε x v - rmsNormEpsDerivCLM ε y v‖ ≤
      (6 / (Real.sqrt (d : ℝ) * (c₀ ^ 2 + ε))) * ‖x - y‖ * ‖v‖ := by
  have _ := hc₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set sx := Real.sqrt (‖x‖ ^ 2 + (d : ℝ) * ε)
  set sy := Real.sqrt (‖y‖ ^ 2 + (d : ℝ) * ε)
  set s0 := Real.sqrt ((d : ℝ) * (c₀ ^ 2 + ε))
  have hs0_pos : 0 < s0 := Real.sqrt_pos.mpr (by positivity)
  have hsx_ge : s0 ≤ sx := Real.sqrt_le_sqrt (by linarith)
  have hsy_ge : s0 ≤ sy := Real.sqrt_le_sqrt (by linarith)
  have hsx_pos : 0 < sx := lt_of_lt_of_le hs0_pos hsx_ge
  have hsy_pos : 0 < sy := lt_of_lt_of_le hs0_pos hsy_ge
  have hx_le_sx : ‖x‖ ≤ sx := by
    have hsq : ‖x‖ ^ 2 ≤ sx ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [mul_pos hd_pos hε]
    nlinarith [norm_nonneg x, hsx_pos]
  have hy_le_sy : ‖y‖ ≤ sy := by
    have hsq : ‖y‖ ^ 2 ≤ sy ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [mul_pos hd_pos hε]
    nlinarith [norm_nonneg y, hsy_pos]
  have hs_lip : |sx - sy| ≤ ‖x - y‖ := by
    have hsq : sx ^ 2 - sy ^ 2 = ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hfac : |sx - sy| * (sx + sy) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      calc |sx - sy| * (sx + sy)
          = |(sx - sy) * (sx + sy)| := by rw [abs_mul, abs_of_pos (add_pos hsx_pos hsy_pos)]
        _ = |sx ^ 2 - sy ^ 2| := by ring_nf
        _ = |‖x‖ ^ 2 - ‖y‖ ^ 2| := by rw [hsq]
        _ = |(‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)| := by ring_nf
        _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
            rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    have h1 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    have h2 : ‖x‖ + ‖y‖ ≤ sx + sy := add_le_add hx_le_sx hy_le_sy
    nlinarith [abs_nonneg (sx - sy), add_pos hsx_pos hsy_pos,
      add_nonneg (norm_nonneg x) (norm_nonneg y), norm_nonneg (x - y)]
  set xh : Euc d := sx⁻¹ • x
  set yh : Euc d := sy⁻¹ • y
  have hxh_le : ‖xh‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx_pos)]
    exact (inv_mul_le_iff₀ hsx_pos).mpr (by linarith)
  have hyh_le : ‖yh‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsy_pos)]
    exact (inv_mul_le_iff₀ hsy_pos).mpr (by linarith)
  have hinv_diff : |sx⁻¹ - sy⁻¹| ≤ ‖x - y‖ / s0 ^ 2 := by
    have heq : sx⁻¹ - sy⁻¹ = (sy - sx) / (sx * sy) := by field_simp [hsx_pos.ne', hsy_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hsx_pos hsy_pos), abs_sub_comm]
    calc |sx - sy| / (sx * sy)
        ≤ ‖x - y‖ / (sx * sy) := div_le_div_of_nonneg_right hs_lip (mul_pos hsx_pos hsy_pos).le
      _ ≤ ‖x - y‖ / s0 ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hs0_pos) (by nlinarith)
  have hh_diff : ‖xh - yh‖ ≤ (2 / s0) * ‖x - y‖ := by
    have hsp : xh - yh = sx⁻¹ • (x - y) + (sx⁻¹ - sy⁻¹) • y := by
      dsimp only [xh, yh]; rw [smul_sub, sub_smul]; abel
    rw [hsp]
    have h1 : ‖sx⁻¹ • (x - y)‖ ≤ (1 / s0) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx_pos), one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hs0_pos hsx_ge) (norm_nonneg _)
    have h2 : ‖(sx⁻¹ - sy⁻¹) • y‖ ≤ (1 / s0) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have heq : (sx⁻¹ - sy⁻¹) = (sy - sx) / (sx * sy) := by field_simp [hsx_pos.ne', hsy_pos.ne']
      rw [heq, abs_div, abs_of_pos (mul_pos hsx_pos hsy_pos), abs_sub_comm]
      calc |sx - sy| / (sx * sy) * ‖y‖
          = (|sx - sy| / sx) * (‖y‖ / sy) := by ring
        _ ≤ (‖x - y‖ / s0) * 1 :=
            mul_le_mul
              ((div_le_div_of_nonneg_right hs_lip hsx_pos.le).trans
                (div_le_div_of_nonneg_left (norm_nonneg _) hs0_pos hsx_ge))
              ((div_le_one hsy_pos).mpr hy_le_sy)
              (div_nonneg (norm_nonneg y) hsy_pos.le)
              (div_nonneg (norm_nonneg _) hs0_pos.le)
        _ = (1 / s0) * ‖x - y‖ := by ring
    have hsum := (norm_add_le (sx⁻¹ • (x - y)) ((sx⁻¹ - sy⁻¹) • y)).trans (add_le_add h1 h2)
    exact hsum.trans_eq (by ring)
  have hrepr : ∀ (z : Euc d) (sz : ℝ), sz = Real.sqrt (‖z‖ ^ 2 + (d : ℝ) * ε) →
      rmsNormEpsDerivCLM ε z v =
        Real.sqrt (d : ℝ) • (sz⁻¹ • v - (sz⁻¹ * inner ℝ (sz⁻¹ • z) v) • (sz⁻¹ • z)) := by
    intro z sz hsz
    have hsz_pos : 0 < sz := by rw [hsz]; exact Real.sqrt_pos.mpr (by positivity)
    have hsz_sq : inner ℝ z z + (d : ℝ) * ε = sz ^ 2 := by
      rw [real_inner_self_eq_norm_sq, hsz, Real.sq_sqrt (by positivity)]
    simp only [rmsNormEpsDerivCLM, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      smul_eq_mul, hsz_sq]
    rw [Real.sqrt_sq hsz_pos.le, real_inner_smul_left]
    simp only [smul_sub, smul_smul]
    exact congrArg₂ (fun a b : Euc d => a - b)
      (congrArg (fun c : ℝ => c • v) (by field_simp [hsz_pos.ne']))
      (congrArg (fun c : ℝ => c • z) (by field_simp [hsz_pos.ne']))
  rw [hrepr x sx rfl, hrepr y sy rfl, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hd_pos)]
  have hinner_diff :
      ‖(sx⁻¹ • v - (sx⁻¹ * inner ℝ xh v) • xh) - (sy⁻¹ • v - (sy⁻¹ * inner ℝ yh v) • yh)‖ ≤
        (6 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by
    have hsp :
        (sx⁻¹ • v - (sx⁻¹ * inner ℝ xh v) • xh) - (sy⁻¹ • v - (sy⁻¹ * inner ℝ yh v) • yh) =
        (sx⁻¹ - sy⁻¹) • v - ((sx⁻¹ - sy⁻¹) * inner ℝ xh v) • xh -
        (sy⁻¹ * inner ℝ (xh - yh) v) • xh - (sy⁻¹ * inner ℝ yh v) • (xh - yh) := by
      rw [inner_sub_left]; simp only [mul_sub, sub_mul, sub_smul, smul_sub]; abel
    rw [hsp]
    have h1 : ‖(sx⁻¹ - sy⁻¹) • v‖ ≤ (1 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right hinv_diff (norm_nonneg v)).trans_eq (by ring)
    have h2 : ‖((sx⁻¹ - sy⁻¹) * inner ℝ xh v) • xh‖ ≤ (1 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hi : |inner ℝ xh v| ≤ ‖v‖ :=
        (abs_real_inner_le_norm xh v).trans (by nlinarith [norm_nonneg v, hxh_le])
      calc |sx⁻¹ - sy⁻¹| * |inner ℝ xh v| * ‖xh‖
          ≤ (‖x - y‖ / s0 ^ 2) * ‖v‖ * 1 :=
            mul_le_mul (mul_le_mul hinv_diff hi (abs_nonneg _) (by positivity)) hxh_le
              (norm_nonneg _) (by positivity)
        _ = (1 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by ring
    have h3 : ‖(sy⁻¹ * inner ℝ (xh - yh) v) • xh‖ ≤ (2 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hsy_pos)]
      have hi : |inner ℝ (xh - yh) v| ≤ (2 / s0) * ‖x - y‖ * ‖v‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hh_diff (norm_nonneg v))
      calc sy⁻¹ * |inner ℝ (xh - yh) v| * ‖xh‖
          ≤ s0⁻¹ * ((2 / s0) * ‖x - y‖ * ‖v‖) * 1 :=
            mul_le_mul
              (mul_le_mul (inv_anti₀ hs0_pos hsy_ge) hi (abs_nonneg _) (by positivity))
              hxh_le (norm_nonneg _) (by positivity)
        _ = (2 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by ring
    have h4 : ‖(sy⁻¹ * inner ℝ yh v) • (xh - yh)‖ ≤ (2 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hsy_pos)]
      have hi : |inner ℝ yh v| ≤ ‖v‖ :=
        (abs_real_inner_le_norm yh v).trans (by nlinarith [norm_nonneg v, hyh_le])
      calc sy⁻¹ * |inner ℝ yh v| * ‖xh - yh‖
          ≤ s0⁻¹ * ‖v‖ * ((2 / s0) * ‖x - y‖) :=
            mul_le_mul
              (mul_le_mul (inv_anti₀ hs0_pos hsy_ge) hi (abs_nonneg _) (by positivity))
              hh_diff (norm_nonneg _) (by positivity)
        _ = (2 / s0 ^ 2) * ‖x - y‖ * ‖v‖ := by ring
    have ht1 := norm_sub_le ((sx⁻¹ - sy⁻¹) • v - ((sx⁻¹ - sy⁻¹) * inner ℝ xh v) • xh -
      (sy⁻¹ * inner ℝ (xh - yh) v) • xh) ((sy⁻¹ * inner ℝ yh v) • (xh - yh))
    have ht2 := norm_sub_le ((sx⁻¹ - sy⁻¹) • v - ((sx⁻¹ - sy⁻¹) * inner ℝ xh v) • xh)
      ((sy⁻¹ * inner ℝ (xh - yh) v) • xh)
    have ht3 := norm_sub_le ((sx⁻¹ - sy⁻¹) • v) (((sx⁻¹ - sy⁻¹) * inner ℝ xh v) • xh)
    exact (ht1.trans (add_le_add (ht2.trans (add_le_add (ht3.trans (add_le_add h1 h2)) h3)) h4)).trans_eq (by ring)
  calc Real.sqrt (d : ℝ) *
          ‖(sx⁻¹ • v - (sx⁻¹ * inner ℝ xh v) • xh) - (sy⁻¹ • v - (sy⁻¹ * inner ℝ yh v) • yh)‖
      ≤ Real.sqrt (d : ℝ) * ((6 / s0 ^ 2) * ‖x - y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hinner_diff (Real.sqrt_nonneg _)
    _ = (6 / (Real.sqrt (d : ℝ) * (c₀ ^ 2 + ε))) * ‖x - y‖ * ‖v‖ := by
        have hs0_sq : s0 ^ 2 = (d : ℝ) * (c₀ ^ 2 + ε) := Real.sq_sqrt (by positivity)
        rw [hs0_sq]
        field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (by positivity : c₀ ^ 2 + ε ≠ 0)]
        rw [Real.sq_sqrt hd_pos.le]

/-! ### 2. Exact Full-Stack Backpropagation (`HasDerivAt`) -/

/-- Directional derivative of `attnAvg B Z i` along `(ΔB, ΔZ)`. -/
noncomputable def attnAvgDeriv {T d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (Z : Fin T → Euc d)
    (ΔB : Matrix (Fin d) (Fin d) ℝ) (ΔZ : Fin T → Euc d) (i : Fin T) : Euc d :=
  let p := attnProb B Z i
  let zbar := attnAvg B Z i
  let ds : Fin T → ℝ := fun j =>
    inner ℝ (ΔZ i) (matCLM B (Z j)) + inner ℝ (Z i) (matCLM ΔB (Z j)) +
      inner ℝ (Z i) (matCLM B (ΔZ j))
  (∑ j : Fin T, (p j * ds j) • (Z j - zbar)) + (∑ j : Fin T, p j • ΔZ j)

/-- Exact attention backward adjoint message `g_{ℓ, k}` with respect to `Z_{ℓ, k}`. -/
noncomputable def attnAdjG {T d : ℕ} (B W : Matrix (Fin d) (Fin d) ℝ)
    (Z δ : Fin T → Euc d) (k : Fin T) : Euc d :=
  let p := attnProb B Z
  let zbar := attnAvg B Z
  let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
  let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (c i) (Z j - zbar i)
  (∑ i : Fin T, p i k • c i) +
    (∑ j : Fin T, w k j • matCLM B (Z j)) +
    (∑ i : Fin T, w i k • matCLM Bᵀ (Z i))

/-- Exact layer-`ℓ` value-matrix gradient `∇_{W_ℓ} L`. -/
noncomputable def layerGradW {T d L : ℕ} (ε : ℝ) (B _W : Matrix (Fin d) (Fin d) ℝ)
    (X δ : Fin T → Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (δ i) (attnAvg B (rnSeq ε X) i)

/-- Exact layer-`ℓ` attention-logit-matrix gradient `∇_{B_ℓ} L`. -/
noncomputable def layerGradB {T d L : ℕ} (ε : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (X δ : Fin T → Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  let Z := rnSeq ε X
  let p := attnProb B Z
  let zbar := attnAvg B Z
  (1 / (L : ℝ)) • ∑ i : Fin T, ∑ j : Fin T,
    (p i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - zbar i)) • outerVec (Z i) (Z j)

/-- Exact single-layer backward Jacobian adjoint `J_ℓ^* δ`. -/
noncomputable def layerPullback {T d L : ℕ} (ε : ℝ) (B W : Matrix (Fin d) (Fin d) ℝ)
    (X δ : Fin T → Euc d) (k : Fin T) : Euc d :=
  δ k + (1 / (L : ℝ)) • rmsNormEpsDerivCLM ε (X k) (attnAdjG B W (rnSeq ε X) δ k)

/-- Backward cotangent recursion indexed by distance `r` from the output layer (`r = 0 ↦ δ_L`). -/
noncomputable def deltaFromTop {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) :
    ℕ → (Fin T → Euc d)
  | 0 => fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
  | r + 1 =>
    if hr : r < L then
      let idx : Fin L := ⟨L - 1 - r, by omega⟩
      layerPullback (L := L) ε (B idx) (W idx)
        (preNormAttnState ε (1 / (L : ℝ)) B W X₀ idx.val)
        (deltaFromTop ε B W X₀ YStar r)
    else deltaFromTop ε B W X₀ YStar r

/-- Exact cotangent `δ_ℓ` at layer `0 ≤ ℓ ≤ L`. -/
noncomputable def deltaAt {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) (ℓ : ℕ) :
    Fin T → Euc d :=
  deltaFromTop ε B W X₀ YStar (L - ℓ)

lemma deltaAt_top {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) :
    deltaAt ε B W X₀ YStar L = fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i := by
  simp [deltaAt, deltaFromTop]

lemma deltaAt_step {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    {k : ℕ} (hk : k < L) :
    deltaAt ε B W X₀ YStar k =
      layerPullback (L := L) ε (B ⟨k, hk⟩) (W ⟨k, hk⟩)
        (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k)
        (deltaAt ε B W X₀ YStar (k + 1)) := by
  unfold deltaAt
  have heq : L - k = (L - (k + 1)) + 1 := by omega
  have hlt : L - (k + 1) < L := by omega
  rw [heq, deltaFromTop.eq_2, dif_pos hlt]
  have hidx : (⟨L - 1 - (L - (k + 1)), by omega⟩ : Fin L) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
  have hsub : L - 1 - (L - (k + 1)) = k := by omega
  simp only [hsub]

/-- Exact full-stack gradient w.r.t. value matrix `W_ℓ`. -/
noncomputable def exactGradW {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) (ℓ : Fin L) :
    Matrix (Fin d) (Fin d) ℝ :=
  layerGradW (L := L) ε (B ℓ) (W ℓ)
    (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)
    (deltaAt ε B W X₀ YStar (ℓ.val + 1))

/-- Exact full-stack gradient w.r.t. attention-logit matrix `B_ℓ`. -/
noncomputable def exactGradB {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) (ℓ : Fin L) :
    Matrix (Fin d) (Fin d) ℝ :=
  layerGradB (L := L) ε (B ℓ) (W ℓ)
    (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)
    (deltaAt ε B W X₀ YStar (ℓ.val + 1))

/-- Exact directional derivative of `attnAvg` along any differentiable curve `(B(τ), Z(τ))`. -/
theorem hasDerivAt_attnAvg_curve {T d : ℕ} (hT : 0 < T)
    (Bf : ℝ → Matrix (Fin d) (Fin d) ℝ) (Zf : ℝ → Fin T → Euc d)
    (ΔB : Matrix (Fin d) (Fin d) ℝ) (ΔZ : Fin T → Euc d) {t : ℝ}
    (hB : ∀ p q : Fin d, HasDerivAt (fun τ => Bf τ p q) (ΔB p q) t)
    (hZ : ∀ j : Fin T, HasDerivAt (fun τ => Zf τ j) (ΔZ j) t) (i : Fin T) :
    HasDerivAt (fun τ => attnAvg (Bf τ) (Zf τ) i) (attnAvgDeriv (Bf t) (Zf t) ΔB ΔZ i) t := by
  let B := Bf t
  let Z := Zf t
  let sf : Fin T → ℝ → ℝ := fun j τ => attnLogits (Bf τ) (Zf τ) i j
  let ds : Fin T → ℝ := fun j =>
    inner ℝ (ΔZ i) (matCLM B (Z j)) + inner ℝ (Z i) (matCLM ΔB (Z j)) +
      inner ℝ (Z i) (matCLM B (ΔZ j))
  have hBZ : ∀ j : Fin T, HasDerivAt (fun τ => matCLM (Bf τ) (Zf τ j))
      (matCLM ΔB (Z j) + matCLM B (ΔZ j)) t := fun j => by
    have hcoord : ∀ p : Fin d, HasDerivAt (fun τ => (matCLM (Bf τ) (Zf τ j)) p)
        ((matCLM ΔB (Z j) + matCLM B (ΔZ j)) p) t := fun p => by
      have hZc : ∀ q : Fin d, HasDerivAt (fun τ => Zf τ j q) (ΔZ j q) t := fun q => by
        have hp := (innerSL ℝ (stdBasis q)).hasFDerivAt.comp_hasDerivAt t (hZ j)
        simpa only [Function.comp_def, innerSL_apply_apply, inner_stdBasis] using hp
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hB p q).mul (hZc q)
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
        simp [matCLM_apply])).congr_deriv ?_
      simp only [PiLp.add_apply, matCLM_apply, ← Finset.sum_add_distrib]; rfl
    have hvec_eq : ∀ v : Euc d, ∑ p : Fin d, v p • stdBasis p = v := fun v => by
      ext q; rw [← inner_stdBasis q, inner_sum]; simp_rw [inner_smul_right, inner_stdBasis]
      simp [stdBasis, EuclideanSpace.single_apply]
    have hsum : (fun τ => matCLM (Bf τ) (Zf τ j)) =
        fun τ => ∑ p : Fin d, (matCLM (Bf τ) (Zf τ j) p) • stdBasis p :=
      funext fun τ => (hvec_eq _).symm
    have hd_eq : ∑ p : Fin d, ((matCLM ΔB (Z j) + matCLM B (ΔZ j)) p) • stdBasis p =
        matCLM ΔB (Z j) + matCLM B (ΔZ j) := hvec_eq _
    rw [hsum, ← hd_eq]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun p _ => (hcoord p).smul_const (stdBasis p)
  have hs_d : ∀ j : Fin T, HasDerivAt (sf j) (ds j) t := fun j => by
    have h := (hZ i).inner ℝ (hBZ j)
    refine h.congr_deriv ?_
    dsimp only [ds, B, Z]
    rw [inner_add_right]
    ring
  have hZexp_pos : 0 < ∑ r : Fin T, Real.exp (sf r t) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hT⟩, Finset.mem_univ _⟩
  have hZexp_d : HasDerivAt (fun τ => ∑ r : Fin T, Real.exp (sf r τ))
      (∑ r : Fin T, Real.exp (sf r t) * ds r) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hs_d r).exp
  have hp_d : ∀ j : Fin T, HasDerivAt (fun τ => attnProb (Bf τ) (Zf τ) i j)
      (attnProb B Z i j * (ds j - ∑ r : Fin T, attnProb B Z i r * ds r)) t := fun j => by
    have h := ((hs_d j).exp).div hZexp_d hZexp_pos.ne'
    refine h.congr_deriv ?_
    unfold attnProb smProb
    set E := ∑ r : Fin T, Real.exp (sf r t)
    have hEne : E ≠ 0 := hZexp_pos.ne'
    have hsum : ∑ r : Fin T, Real.exp (sf r t) / E * ds r =
        (∑ r : Fin T, Real.exp (sf r t) * ds r) / E := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => by ring
    change (Real.exp (sf j t) * ds j * E - Real.exp (sf j t) *
        ∑ r : Fin T, Real.exp (sf r t) * ds r) / E ^ 2 =
      Real.exp (sf j t) / E * (ds j - ∑ r : Fin T, Real.exp (sf r t) / E * ds r)
    rw [hsum]; field_simp [hEne]
  have havg_d : HasDerivAt (fun τ => ∑ j : Fin T, attnProb (Bf τ) (Zf τ) i j • Zf τ j)
      (∑ j : Fin T, (attnProb B Z i j • ΔZ j +
        (attnProb B Z i j * (ds j - ∑ r : Fin T, attnProb B Z i r * ds r)) • Z j)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hp_d j).smul (hZ j)
  refine havg_d.congr_deriv ?_
  rw [Finset.sum_congr rfl fun j _ => add_comm _ _]
  dsimp only [attnAvgDeriv, B, Z]
  rw [Finset.sum_add_distrib]
  congr 1
  set p := attnProb (Bf t) (Zf t) i
  set zbar := attnAvg (Bf t) (Zf t) i
  set m := ∑ r : Fin T, p r * ds r
  calc ∑ j : Fin T, (p j * (ds j - m)) • Zf t j
      = (∑ j : Fin T, (p j * ds j) • Zf t j) - m • ∑ j : Fin T, p j • Zf t j := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_sub, sub_smul, smul_smul, mul_comm m (p j)]
    _ = (∑ j : Fin T, (p j * ds j) • Zf t j) - (∑ j : Fin T, p j * ds j) • zbar := rfl
    _ = ∑ j : Fin T, (p j * ds j) • (Zf t j - zbar) := by
        simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul]

/-- Exact adjoint identity tying `attnAvgDeriv` to `layerGradB` and `attnAdjG`. -/
theorem sum_inner_attnAvgDeriv_eq_adjoint {T d : ℕ}
    (B W : Matrix (Fin d) (Fin d) ℝ) (Z δ ΔZ : Fin T → Euc d) (ΔB : Matrix (Fin d) (Fin d) ℝ) :
    let p := attnProb B Z
    let zbar := attnAvg B Z
    let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - zbar i)
    ∑ i : Fin T, inner ℝ (δ i) (matCLM W (attnAvgDeriv B Z ΔB ΔZ i)) =
      frobInner (∑ i : Fin T, ∑ j : Fin T, w i j • outerVec (Z i) (Z j)) ΔB +
        ∑ k : Fin T, inner ℝ (attnAdjG B W Z δ k) (ΔZ k) := by
  intro p zbar w
  let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
  have hlhs : ∑ i : Fin T, inner ℝ (δ i) (matCLM W (attnAvgDeriv B Z ΔB ΔZ i)) =
      ∑ i : Fin T, inner ℝ (c i) (attnAvgDeriv B Z ΔB ΔZ i) :=
    Finset.sum_congr rfl fun i _ => inner_matCLM_transpose W (δ i) _
  rw [hlhs]
  have hsplit : ∑ i : Fin T, inner ℝ (c i) (attnAvgDeriv B Z ΔB ΔZ i) =
      (∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM ΔB (Z j))) +
      (∑ i : Fin T, ∑ j : Fin T, p i j * inner ℝ (c i) (ΔZ j)) +
      (∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (ΔZ i) (matCLM B (Z j))) +
      (∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM B (ΔZ j))) := by
    have hpt : ∀ i : Fin T, inner ℝ (c i) (attnAvgDeriv B Z ΔB ΔZ i) =
        (∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM ΔB (Z j))) +
        (∑ j : Fin T, p i j * inner ℝ (c i) (ΔZ j)) +
        (∑ j : Fin T, w i j * inner ℝ (ΔZ i) (matCLM B (Z j))) +
        (∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM B (ΔZ j))) := fun i => by
      dsimp only [attnAvgDeriv]
      rw [inner_add_right, inner_sum, inner_sum]
      have h1 : ∀ j : Fin T,
          inner ℝ (c i) ((p i j * (inner ℝ (ΔZ i) (matCLM B (Z j)) +
            inner ℝ (Z i) (matCLM ΔB (Z j)) + inner ℝ (Z i) (matCLM B (ΔZ j)))) • (Z j - zbar i)) =
          w i j * inner ℝ (Z i) (matCLM ΔB (Z j)) +
          w i j * inner ℝ (ΔZ i) (matCLM B (Z j)) +
          w i j * inner ℝ (Z i) (matCLM B (ΔZ j)) := fun j => by
        rw [inner_smul_right]; dsimp only [w, c]; ring
      have h2 : ∀ j : Fin T, inner ℝ (c i) (p i j • ΔZ j) = p i j * inner ℝ (c i) (ΔZ j) :=
        fun j => inner_smul_right _ _ _
      have hsum1 : ∑ j : Fin T, inner ℝ (c i) ((p i j * (inner ℝ (ΔZ i) (matCLM B (Z j)) +
          inner ℝ (Z i) (matCLM ΔB (Z j)) + inner ℝ (Z i) (matCLM B (ΔZ j)))) • (Z j - zbar i)) =
          (∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM ΔB (Z j))) +
          (∑ j : Fin T, w i j * inner ℝ (ΔZ i) (matCLM B (Z j))) +
          (∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM B (ΔZ j))) := by
        simp_rw [h1, Finset.sum_add_distrib]
      have hsum2 : ∑ j : Fin T, inner ℝ (c i) (p i j • ΔZ j) =
          ∑ j : Fin T, p i j * inner ℝ (c i) (ΔZ j) := Finset.sum_congr rfl fun j _ => h2 j
      rw [hsum1, hsum2]; ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [hsplit]
  have hB_term : frobInner (∑ i : Fin T, ∑ j : Fin T, w i j • outerVec (Z i) (Z j)) ΔB =
      ∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM ΔB (Z j)) := by
    rw [frobInner_sum_left']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_sum_left']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_smul_left', ← inner_matCLM_eq_frobInner]
  have hZ1 : ∑ k : Fin T, inner ℝ (∑ i : Fin T, p i k • c i) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, p i j * inner ℝ (c i) (ΔZ j) := by
    simp_rw [sum_inner, inner_smul_left, conj_trivial]
    exact Finset.sum_comm
  have hZ2 : ∑ k : Fin T, inner ℝ (∑ j : Fin T, w k j • matCLM B (Z j)) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (ΔZ i) (matCLM B (Z j)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [sum_inner, inner_smul_left, conj_trivial]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_comm (matCLM B (Z j)) (ΔZ k)]
  have hZ3 : ∑ k : Fin T, inner ℝ (∑ i : Fin T, w i k • matCLM Bᵀ (Z i)) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM B (ΔZ j)) := by
    simp_rw [sum_inner, inner_smul_left, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (inner_matCLM_transpose B (Z i) (ΔZ k)).symm
  rw [hB_term]
  have hG : ∑ k : Fin T, inner ℝ (attnAdjG B W Z δ k) (ΔZ k) =
      (∑ k : Fin T, inner ℝ (∑ i : Fin T, p i k • c i) (ΔZ k)) +
      (∑ k : Fin T, inner ℝ (∑ j : Fin T, w k j • matCLM B (Z j)) (ΔZ k)) +
      (∑ k : Fin T, inner ℝ (∑ i : Fin T, w i k • matCLM Bᵀ (Z i)) (ΔZ k)) := by
    simp_rw [attnAdjG, inner_add_left]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hZ1' : ∑ k : Fin T, inner ℝ (∑ i : Fin T, p i k • c i) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, p i j * inner ℝ (c i) (ΔZ j) := hZ1
  have hZ2' : ∑ k : Fin T, inner ℝ (∑ j : Fin T, w k j • matCLM B (Z j)) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (ΔZ i) (matCLM B (Z j)) := hZ2
  have hZ3' : ∑ k : Fin T, inner ℝ (∑ i : Fin T, w i k • matCLM Bᵀ (Z i)) (ΔZ k) =
      ∑ i : Fin T, ∑ j : Fin T, w i j * inner ℝ (Z i) (matCLM B (ΔZ j)) := hZ3
  dsimp only [p, c, w] at hG hZ1' hZ2' hZ3' ⊢
  rw [hG, hZ1', hZ2', hZ3']; ring

/-- **A44 Theorem 1 (Exact Full-Stack Backpropagation `HasDerivAt`)**:
For ALL `T, d, L ≥ 1`, ALL `ε > 0`, ALL parameters `(B, W)`, ALL perturbations `(ΔB, ΔW)`,
ALL inputs/targets `(X₀, YStar)`, and ALL `t : ℝ`:
`(exactGradB, exactGradW)` is the **exact** gradient of `preNormAttnLoss`! -/
theorem hasDerivAt_preNormAttnLoss_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ YStar : Fin T → Euc d) (t : ℝ) :
    let Bt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B ℓ + t • ΔB ℓ
    let Wt : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + t • ΔW ℓ
    HasDerivAt
      (fun τ => preNormAttnLoss ε (fun ℓ => B ℓ + τ • ΔB ℓ) (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ YStar)
      (∑ ℓ : Fin L,
        (frobInner (exactGradB ε Bt Wt X₀ YStar ℓ) (ΔB ℓ) +
         frobInner (exactGradW ε Bt Wt X₀ YStar ℓ) (ΔW ℓ))) t := by
  intro Bt Wt
  let Bf : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ := fun τ ℓ => B ℓ + τ • ΔB ℓ
  let Wf : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ := fun τ ℓ => W ℓ + τ • ΔW ℓ
  let Xf : ℕ → ℝ → Fin T → Euc d := fun k τ =>
    preNormAttnState ε (1 / (L : ℝ)) (Bf τ) (Wf τ) X₀ k
  let recDX : ℕ → Fin T → Euc d := Nat.rec (fun _ => 0) fun k dXk =>
    if hk : k < L then
      let idx : Fin L := ⟨k, hk⟩
      let Zk := rnSeq ε (Xf k t)
      let dZk : Fin T → Euc d := fun j => rmsNormEpsDerivCLM ε (Xf k t j) (dXk j)
      fun i => dXk i + (1 / (L : ℝ)) •
        (matCLM (ΔW idx) (attnAvg (Bt idx) Zk i) +
         matCLM (Wt idx) (attnAvgDeriv (Bt idx) Zk (ΔB idx) dZk i))
    else dXk
  have hXf_d : ∀ k ≤ L, ∀ i : Fin T, HasDerivAt (fun τ => Xf k τ i) (recDX k i) t := by
    intro k hk
    induction k with
    | zero =>
      intro i
      simpa [Xf, preNormAttnState, recDX] using hasDerivAt_const t (X₀ i)
    | succ k ih =>
      have hk_lt : k < L := by omega
      let idx : Fin L := ⟨k, hk_lt⟩
      have hZk_d : ∀ j : Fin T, HasDerivAt (fun τ => rnSeq ε (Xf k τ) j)
          (rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) t := fun j =>
        (hasFDerivAt_rmsNormEps hd hε (Xf k t j)).comp_hasDerivAt t (ih hk_lt.le j)
      have hB_d : ∀ p q : Fin d, HasDerivAt (fun τ => Bf τ idx p q) (ΔB idx p q) t := fun p q =>
        (((hasDerivAt_id t).mul_const (ΔB idx p q)).const_add (B idx p q)).congr_deriv (by ring)
      have hW_d : ∀ p q : Fin d, HasDerivAt (fun τ => Wf τ idx p q) (ΔW idx p q) t := fun p q =>
        (((hasDerivAt_id t).mul_const (ΔW idx p q)).const_add (W idx p q)).congr_deriv (by ring)
      intro i
      have havg_d := hasDerivAt_attnAvg_curve hT (fun τ => Bf τ idx) (fun τ => rnSeq ε (Xf k τ))
        (ΔB idx) (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) hB_d hZk_d i
      have hWa_d : HasDerivAt (fun τ => matCLM (Wf τ idx) (attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i))
          (matCLM (ΔW idx) (attnAvg (Bt idx) (rnSeq ε (Xf k t)) i) +
           matCLM (Wt idx) (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
             (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i)) t := by
        have hcoord : ∀ p : Fin d,
            HasDerivAt (fun τ => (matCLM (Wf τ idx) (attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i)) p)
              ((matCLM (ΔW idx) (attnAvg (Bt idx) (rnSeq ε (Xf k t)) i) +
                matCLM (Wt idx) (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
                  (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i)) p) t := fun p => by
          have hac : ∀ q : Fin d,
              HasDerivAt (fun τ => attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i q)
                (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
                  (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i q) t := fun q => by
            have hp := (innerSL ℝ (stdBasis q)).hasFDerivAt.comp_hasDerivAt t havg_d
            simpa only [Function.comp_def, innerSL_apply_apply, inner_stdBasis] using hp
          have hs := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hW_d p q).mul (hac q)
          refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
            simp [matCLM_apply])).congr_deriv ?_
          simp only [PiLp.add_apply, matCLM_apply, ← Finset.sum_add_distrib]; rfl
        have hvec_eq : ∀ v : Euc d, ∑ p : Fin d, v p • stdBasis p = v := fun v => by
          ext q; rw [← inner_stdBasis q, inner_sum]; simp_rw [inner_smul_right, inner_stdBasis]
          simp [stdBasis, EuclideanSpace.single_apply]
        have hsum : (fun τ => matCLM (Wf τ idx) (attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i)) =
            fun τ => ∑ p : Fin d,
              (matCLM (Wf τ idx) (attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i) p) • stdBasis p :=
          funext fun τ => (hvec_eq _).symm
        have hd_eq : ∑ p : Fin d,
            ((matCLM (ΔW idx) (attnAvg (Bt idx) (rnSeq ε (Xf k t)) i) +
              matCLM (Wt idx) (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
                (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i)) p) • stdBasis p =
            matCLM (ΔW idx) (attnAvg (Bt idx) (rnSeq ε (Xf k t)) i) +
              matCLM (Wt idx) (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
                (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i) := hvec_eq _
        rw [hsum, ← hd_eq]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun p _ => (hcoord p).smul_const (stdBasis p)
      have hstep := (ih hk_lt.le i).add (hWa_d.const_smul (1 / (L : ℝ)))
      have heq_f : (fun τ => Xf (k + 1) τ i) =
          fun τ => Xf k τ i + (1 / (L : ℝ)) •
            matCLM (Wf τ idx) (attnAvg (Bf τ idx) (rnSeq ε (Xf k τ)) i) := by
        funext τ; dsimp only [Xf]; rw [preNormAttnState.eq_2, dif_pos hk_lt]; rfl
      have heq_d : recDX (k + 1) i = recDX k i + (1 / (L : ℝ)) •
          (matCLM (ΔW idx) (attnAvg (Bt idx) (rnSeq ε (Xf k t)) i) +
           matCLM (Wt idx) (attnAvgDeriv (Bt idx) (rnSeq ε (Xf k t)) (ΔB idx)
             (fun j => rmsNormEpsDerivCLM ε (Xf k t j) (recDX k j)) i)) := by
        dsimp only [recDX]; rw [dif_pos hk_lt]
      rw [heq_f, heq_d]; exact hstep
  have hloss_d : HasDerivAt
      (fun τ => preNormAttnLoss ε (Bf τ) (Wf τ) X₀ YStar)
      (∑ i : Fin T, inner ℝ (Xf L t i - YStar i) (recDX L i)) t := by
    have hsq : ∀ i : Fin T, HasDerivAt (fun τ => ‖Xf L τ i - YStar i‖ ^ 2)
        (2 * inner ℝ (Xf L t i - YStar i) (recDX L i)) t := fun i => by
      have hsub := (hXf_d L le_rfl i).sub_const (YStar i)
      have hin := hsub.inner ℝ hsub
      have hfeq : (fun τ => ‖Xf L τ i - YStar i‖ ^ 2) =
          fun τ => inner ℝ (Xf L τ i - YStar i) (Xf L τ i - YStar i) := by
        funext τ; exact (real_inner_self_eq_norm_sq _).symm
      rw [hfeq]
      refine hin.congr_deriv ?_
      rw [real_inner_comm (recDX L i)]; ring
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hsq i).const_mul (1 / 2 : ℝ)
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  let δ := deltaAt ε Bt Wt X₀ YStar
  let term : Fin L → ℝ := fun ℓ =>
    frobInner (exactGradB ε Bt Wt X₀ YStar ℓ) (ΔB ℓ) +
    frobInner (exactGradW ε Bt Wt X₀ YStar ℓ) (ΔW ℓ)
  have hstep_tel : ∀ (k : ℕ) (hk : k < L),
      ∑ i : Fin T, inner ℝ (δ (k + 1) i) (recDX (k + 1) i) =
        (∑ i : Fin T, inner ℝ (δ k i) (recDX k i)) + term ⟨k, hk⟩ := by
    intro k hk
    let idx : Fin L := ⟨k, hk⟩
    let Xk := Xf k t
    let Zk := rnSeq ε Xk
    let dZk : Fin T → Euc d := fun j => rmsNormEpsDerivCLM ε (Xk j) (recDX k j)
    have hdx_eq : ∀ i : Fin T, recDX (k + 1) i = recDX k i + (1 / (L : ℝ)) •
        (matCLM (ΔW idx) (attnAvg (Bt idx) Zk i) +
         matCLM (Wt idx) (attnAvgDeriv (Bt idx) Zk (ΔB idx) dZk i)) := fun i => by
      dsimp only [recDX]; rw [dif_pos hk]
    have hlhs : ∑ i : Fin T, inner ℝ (δ (k + 1) i) (recDX (k + 1) i) =
        (∑ i : Fin T, inner ℝ (δ (k + 1) i) (recDX k i)) +
        (1 / (L : ℝ)) * (∑ i : Fin T, inner ℝ (δ (k + 1) i) (matCLM (ΔW idx) (attnAvg (Bt idx) Zk i))) +
        (1 / (L : ℝ)) * (∑ i : Fin T, inner ℝ (δ (k + 1) i)
          (matCLM (Wt idx) (attnAvgDeriv (Bt idx) Zk (ΔB idx) dZk i))) := by
      have hpt : ∀ i : Fin T, inner ℝ (δ (k + 1) i) (recDX (k + 1) i) =
          inner ℝ (δ (k + 1) i) (recDX k i) +
          (1 / (L : ℝ)) * inner ℝ (δ (k + 1) i) (matCLM (ΔW idx) (attnAvg (Bt idx) Zk i)) +
          (1 / (L : ℝ)) * inner ℝ (δ (k + 1) i) (matCLM (Wt idx) (attnAvgDeriv (Bt idx) Zk (ΔB idx) dZk i)) :=
        fun i => by rw [hdx_eq i, inner_add_right, inner_smul_right, inner_add_right]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hW_eq : (1 / (L : ℝ)) * ∑ i : Fin T,
          inner ℝ (δ (k + 1) i) (matCLM (ΔW idx) (attnAvg (Bt idx) Zk i)) =
        frobInner (exactGradW ε Bt Wt X₀ YStar idx) (ΔW idx) := by
      simp_rw [inner_matCLM_eq_frobInner]
      unfold exactGradW layerGradW
      rw [frobInner_smul_left', frobInner_sum_left']
    have hB_adj := sum_inner_attnAvgDeriv_eq_adjoint (Bt idx) (Wt idx) Zk (δ (k + 1)) dZk (ΔB idx)
    have hB_eq : (1 / (L : ℝ)) * ∑ i : Fin T,
          inner ℝ (δ (k + 1) i) (matCLM (Wt idx) (attnAvgDeriv (Bt idx) Zk (ΔB idx) dZk i)) =
        frobInner (exactGradB ε Bt Wt X₀ YStar idx) (ΔB idx) +
        (1 / (L : ℝ)) * ∑ j : Fin T,
          inner ℝ (rmsNormEpsDerivCLM ε (Xk j) (attnAdjG (Bt idx) (Wt idx) Zk (δ (k + 1)) j))
            (recDX k j) := by
      rw [hB_adj, mul_add]
      congr 1
      · unfold exactGradB layerGradB
        rw [frobInner_smul_left']
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact rmsNormEpsDerivCLM_symm ε (Xk j) _ (recDX k j)
    have hδ_eq : ∑ i : Fin T, inner ℝ (δ k i) (recDX k i) =
        (∑ i : Fin T, inner ℝ (δ (k + 1) i) (recDX k i)) +
        (1 / (L : ℝ)) * ∑ j : Fin T,
          inner ℝ (rmsNormEpsDerivCLM ε (Xk j) (attnAdjG (Bt idx) (Wt idx) Zk (δ (k + 1)) j))
            (recDX k j) := by
      have hd_step : ∀ i : Fin T, δ k i = δ (k + 1) i + (1 / (L : ℝ)) •
          rmsNormEpsDerivCLM ε (Xk i) (attnAdjG (Bt idx) (Wt idx) Zk (δ (k + 1)) i) := fun i => by
        exact congrFun (deltaAt_step ε Bt Wt X₀ YStar hk) i
      simp_rw [hd_step, inner_add_left, inner_smul_left, conj_trivial,
        Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hlhs, hW_eq, hB_eq, hδ_eq]; dsimp only [term]; ring
  have htel : ∀ k ≤ L, ∑ i : Fin T, inner ℝ (δ k i) (recDX k i) =
      ∑ ℓ : Fin L, if ℓ.val < k then term ℓ else 0 := by
    intro k hk
    induction k with
    | zero => simp [recDX]
    | succ k ih =>
      have hk_lt : k < L := by omega
      rw [hstep_tel k hk_lt, ih hk_lt.le]
      have hsplit : (∑ ℓ : Fin L, if ℓ.val < k + 1 then term ℓ else 0) =
          (∑ ℓ : Fin L, if ℓ.val < k then term ℓ else 0) + term ⟨k, hk_lt⟩ := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k, hk_lt⟩ : Fin L)),
          ← Finset.add_sum_erase Finset.univ (fun ℓ : Fin L => if ℓ.val < k then term ℓ else 0)
            (Finset.mem_univ (⟨k, hk_lt⟩ : Fin L))]
        simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
        have hrest : ∑ x ∈ Finset.univ.erase (⟨k, hk_lt⟩ : Fin L),
            (if x.val < k + 1 then term x else 0) =
          ∑ x ∈ Finset.univ.erase (⟨k, hk_lt⟩ : Fin L),
            (if x.val < k then term x else 0) :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x.val ≠ k := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            have hiff : x.val < k + 1 ↔ x.val < k := by omega
            simp only [hiff]
        rw [hrest]; ring
      exact hsplit.symm
  have _ := hL
  refine hloss_d.congr_deriv ?_
  have htop := htel L le_rfl
  have hdtop : δ L = fun i => Xf L t i - YStar i := deltaAt_top ε Bt Wt X₀ YStar
  rw [hdtop] at htop
  have heq : (∑ ℓ : Fin L, if ℓ.val < L then term ℓ else 0) = ∑ ℓ : Fin L, term ℓ :=
    Finset.sum_congr rfl fun ℓ _ => by simp [ℓ.isLt]
  rw [heq] at htop
  exact htop

/-! ### 3. Backward-Jacobian Bounds, Gradient Caps & True-Gradient `L`-Independent PL -/

/-- Maximum column sum `max_k ∑_i P_{ik}` of attention matrix `attnProb B Z`. -/
noncomputable def colMaxProb {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (fun k => ∑ i : Fin T, attnProb B Z i k)

lemma col_sum_le_colMaxProb {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) (k : Fin T) :
    ∑ i : Fin T, attnProb B Z i k ≤ colMaxProb hT B Z :=
  Finset.le_sup' (fun j => ∑ i : Fin T, attnProb B Z i j) (Finset.mem_univ k)

lemma colMaxProb_nonneg {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) : 0 ≤ colMaxProb hT B Z :=
  (Finset.sum_nonneg fun i _ => (attnProb_pos hT B Z i ⟨0, hT⟩).le).trans (col_sum_le_colMaxProb hT B Z ⟨0, hT⟩)

lemma colMaxProb_le_T {T d : ℕ} (hT : 0 < T) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Fin T → Euc d) : colMaxProb hT B Z ≤ (T : ℝ) := by
  refine Finset.sup'_le _ _ fun k _ => ?_
  calc ∑ i : Fin T, attnProb B Z i k
      ≤ ∑ _i : Fin T, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Finset.single_le_sum (f := fun j => attnProb B Z i j)
          (fun j _ => (attnProb_pos hT B Z i j).le) (Finset.mem_univ k)).trans_eq
          (attnProb_sum_one hT B Z i)
    _ = (T : ℝ) := by simp

set_option maxHeartbeats 400000 in
/-- Token-norm bound on `attnAdjG` parameterized by column-sum cap `C_col`. -/
lemma attnAdjG_tokNorm_le {T d : ℕ} (hT : 0 < T) {M_B R_W C_col : ℝ}
    (hd : 0 < d) (hMB : 0 ≤ M_B) (hRW : 0 ≤ R_W) (hC : 0 ≤ C_col)
    (B W : Matrix (Fin d) (Fin d) ℝ) (Z δ : Fin T → Euc d)
    (hB : frobNorm B ≤ M_B) (hW : frobNorm W ≤ R_W)
    (hZ : tokMax hT Z ≤ Real.sqrt (d : ℝ))
    (hcol : colMaxProb hT B Z ≤ C_col) :
    Real.sqrt (tokNormSq (attnAdjG B W Z δ)) ≤
      (Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)) * R_W *
        Real.sqrt (tokNormSq δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let p := attnProb B Z
  let zbar := attnAvg B Z
  let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
  let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (c i) (Z j - zbar i)
  have hc_le : Real.sqrt (tokNormSq c) ≤ R_W * Real.sqrt (tokNormSq δ) :=
    sqrt_tokNormSq_le_of_norm_le c δ hRW fun i =>
      (ContinuousLinearMap.le_opNorm (matCLM Wᵀ) (δ i)).trans
        (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
          (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))
  have hdiff_Z : ∀ i j : Fin T, ‖Z j - zbar i‖ ≤ 2 * Real.sqrt (d : ℝ) := fun i j =>
    (norm_sub_le _ _).trans (by
      linarith [(norm_le_tokMax hT Z j).trans hZ, (norm_attnAvg_le_of_tokMax hT B Z hZ i)])
  have hw_abs : ∀ i j : Fin T, |w i j| ≤ p i j * (2 * Real.sqrt (d : ℝ)) * ‖c i‖ := fun i j => by
    dsimp only [w]
    rw [abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _)]
    have hin : |inner ℝ (c i) (Z j - zbar i)| ≤ 2 * Real.sqrt (d : ℝ) * ‖c i‖ :=
      (abs_real_inner_le_norm (c i) (Z j - zbar i)).trans
        ((mul_le_mul_of_nonneg_left (hdiff_Z i j) (norm_nonneg _)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hin (attnProb_pos hT B Z i j).le).trans_eq (by ring)
  have hBZ_le : ∀ j : Fin T, ‖matCLM B (Z j)‖ ≤ M_B * Real.sqrt (d : ℝ) := fun j =>
    (ContinuousLinearMap.le_opNorm (matCLM B) (Z j)).trans
      (mul_le_mul ((matCLM_opNorm_le_frobNorm B).trans hB) ((norm_le_tokMax hT Z j).trans hZ)
        (norm_nonneg _) hMB)
  have hBtZ_le : ∀ i : Fin T, ‖matCLM Bᵀ (Z i)‖ ≤ M_B * Real.sqrt (d : ℝ) := fun i =>
    (ContinuousLinearMap.le_opNorm (matCLM Bᵀ) (Z i)).trans
      (mul_le_mul ((matCLM_opNorm_le_frobNorm Bᵀ).trans (by rw [frobNorm_transpose]; exact hB))
        ((norm_le_tokMax hT Z i).trans hZ) (norm_nonneg _) hMB)
  have hp_col : ∀ k : Fin T, ∑ i : Fin T, |p i k| ≤ C_col := fun k => by
    have heq : ∑ i : Fin T, |p i k| = ∑ i : Fin T, p i k :=
      Finset.sum_congr rfl fun i _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq]; exact (col_sum_le_colMaxProb hT B Z k).trans hcol
  have hp_row : ∀ i : Fin T, ∑ k : Fin T, |p i k| ≤ 1 := fun i => by
    have heq : ∑ k : Fin T, |p i k| = ∑ k : Fin T, p i k :=
      Finset.sum_congr rfl fun k _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq, attnProb_sum_one hT]
  have hT1 : Real.sqrt (tokNormSq (fun k => ∑ i : Fin T, p i k • c i)) ≤
      Real.sqrt C_col * Real.sqrt (tokNormSq c) := by
    have h := sqrt_tokNormSq_matVec_le p c hC zero_le_one hp_col hp_row
    rwa [mul_one] at h
  have hT2 : Real.sqrt (tokNormSq (fun k => ∑ j : Fin T, w k j • matCLM B (Z j))) ≤
      2 * (d : ℝ) * M_B * Real.sqrt (tokNormSq c) :=
    sqrt_tokNormSq_le_of_norm_le _ c (by positivity) fun k => by
      calc ‖∑ j : Fin T, w k j • matCLM B (Z j)‖
          ≤ ∑ j : Fin T, |w k j| * ‖matCLM B (Z j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ j : Fin T, (p k j * (2 * Real.sqrt (d : ℝ)) * ‖c k‖) * (M_B * Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul (hw_abs k j) (hBZ_le j) (norm_nonneg _) (mul_nonneg (mul_nonneg (attnProb_pos hT B Z k j).le (by positivity)) (norm_nonneg _))
        _ = (∑ j : Fin T, p k j) * (2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * M_B * ‖c k‖) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 2 * (d : ℝ) * M_B * ‖c k‖ := by
            rw [attnProb_sum_one hT, Real.mul_self_sqrt hd_pos.le]; ring
  have hT3 : Real.sqrt (tokNormSq (fun k => ∑ i : Fin T, w i k • matCLM Bᵀ (Z i))) ≤
      2 * (d : ℝ) * M_B * Real.sqrt C_col * Real.sqrt (tokNormSq c) := by
    have h := sqrt_tokNormSq_of_le_matVec (fun k => ∑ i : Fin T, w i k • matCLM Bᵀ (Z i))
      p (fun i => 2 * (d : ℝ) * M_B * ‖c i‖) (fun _ => by positivity) hC zero_le_one hp_col hp_row
      fun k => by
        calc ‖∑ i : Fin T, w i k • matCLM Bᵀ (Z i)‖
            ≤ ∑ i : Fin T, |w i k| * ‖matCLM Bᵀ (Z i)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_smul, Real.norm_eq_abs])
          _ ≤ ∑ i : Fin T, (p i k * (2 * Real.sqrt (d : ℝ)) * ‖c i‖) * (M_B * Real.sqrt (d : ℝ)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul (hw_abs i k) (hBtZ_le i) (norm_nonneg _) (mul_nonneg (mul_nonneg (attnProb_pos hT B Z i k).le (by positivity)) (norm_nonneg _))
          _ = ∑ i : Fin T, |p i k| * (2 * (d : ℝ) * M_B * ‖c i‖) :=
              Finset.sum_congr rfl fun i _ => by
                rw [abs_of_pos (attnProb_pos hT _ _ _ _)]
                have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
                calc attnProb B Z i k * (2 * Real.sqrt (d : ℝ)) * ‖c i‖ * (M_B * Real.sqrt (d : ℝ))
                    = attnProb B Z i k * (2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * M_B * ‖c i‖) := by ring
                  _ = attnProb B Z i k * (2 * (d : ℝ) * M_B * ‖c i‖) := by rw [hdsq]
    rw [mul_one] at h
    have ha_sq : Real.sqrt (∑ i : Fin T, (2 * (d : ℝ) * M_B * ‖c i‖) ^ 2) =
        2 * (d : ℝ) * M_B * Real.sqrt (tokNormSq c) := by
      have heq : ∑ i : Fin T, (2 * (d : ℝ) * M_B * ‖c i‖) ^ 2 =
          (2 * (d : ℝ) * M_B) ^ 2 * tokNormSq c := by
        unfold tokNormSq; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [ha_sq] at h; exact h.trans_eq (by ring)
  calc Real.sqrt (tokNormSq (attnAdjG B W Z δ))
      ≤ _ := sqrt_tokNormSq_add_three_le _ _ _
    _ ≤ (Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)) * Real.sqrt (tokNormSq c) := by
        linarith
    _ ≤ (Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)) *
          (R_W * Real.sqrt (tokNormSq δ)) :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
    _ = _ := by ring

/-- Exact backward-Jacobian bounds: `‖δ_ℓ‖₂ ≤ e^{γ_bk} ‖r‖₂` and `‖δ_ℓ - r‖₂ ≤ (e^{γ_bk} - 1) ‖r‖₂`. -/
theorem backprop_delta_bounds {T d L : ℕ} {ε R_W M_B C_col : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_nn : 0 ≤ R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hC : 0 ≤ C_col)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hX_lo : ∀ k < L, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤
      ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hcol : ∀ ℓ : Fin L, colMaxProb hT (B ℓ)
      (rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)) ≤ C_col) :
    let Lφ := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
    let Kg := Real.sqrt C_col + 2 * (d : ℝ) * M_B * (1 + Real.sqrt C_col)
    let γ := Lφ * Kg * R_W
    let r := fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
    ∀ ℓ ≤ L,
      Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar ℓ)) ≤ Real.exp γ * Real.sqrt (tokNormSq r) ∧
      Real.sqrt (tokNormSq (fun i => deltaAt ε B W X₀ YStar ℓ i - r i)) ≤
        (Real.exp γ - 1) * Real.sqrt (tokNormSq r) := by
  intro Lφ Kg γ r
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hγ_nn : 0 ≤ γ := by dsimp only [γ, Lφ, Kg]; positivity
  let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
  let δ := deltaAt ε B W X₀ YStar
  have hstep_diff : ∀ {k : ℕ} (hk : k < L),
      Real.sqrt (tokNormSq (fun i => δ k i - δ (k + 1) i)) ≤
        (γ / (L : ℝ)) * Real.sqrt (tokNormSq (δ (k + 1))) := by
    intro k hk
    have hdiff_eq : (fun i => δ k i - δ (k + 1) i) = fun i =>
        (1 / (L : ℝ)) • rmsNormEpsDerivCLM ε (X k i)
          (attnAdjG (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε (X k)) (δ (k + 1)) i) := by
      funext i
      have h := congrFun (deltaAt_step ε B W X₀ YStar hk) i
      dsimp only [layerPullback] at h
      rw [show δ k i = _ from h]; abel
    rw [hdiff_eq, sqrt_tokNormSq_smul, abs_of_pos (div_pos one_pos hL_pos)]
    have hop : ∀ i : Fin T,
        ‖rmsNormEpsDerivCLM ε (X k i)
          (attnAdjG (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε (X k)) (δ (k + 1)) i)‖ ≤
        Lφ * ‖attnAdjG (B ⟨k, hk⟩) (W ⟨k, hk⟩) (rnSeq ε (X k)) (δ (k + 1)) i‖ := fun i => by
      have hxsq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X k i‖ ^ 2 := by
        have h := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hX_lo k hk i) 2
        rwa [mul_pow, Real.sq_sqrt hd_pos.le] at h
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (rmsNormEpsDerivCLM_opNorm_le_div hd hε (by linarith) hxsq) (norm_nonneg _))
    have h1 := sqrt_tokNormSq_le_of_norm_le _ _ (by dsimp only [Lφ]; positivity) hop
    have h2 := attnAdjG_tokNorm_le hT hd hMB hRW_nn hC (B ⟨k, hk⟩) (W ⟨k, hk⟩)
      (rnSeq ε (X k)) (δ (k + 1)) (hB ⟨k, hk⟩) (hW ⟨k, hk⟩)
      (tokMax_rnSeq_le hT hd hε (X k)) (hcol ⟨k, hk⟩)
    calc (1 / (L : ℝ)) * _
        ≤ (1 / (L : ℝ)) * (Lφ * (Kg * R_W * Real.sqrt (tokNormSq (δ (k + 1))))) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left h2 (by dsimp only [Lφ]; positivity))) (by positivity)
      _ = (γ / (L : ℝ)) * Real.sqrt (tokNormSq (δ (k + 1))) := by dsimp only [γ]; ring
  have hind : ∀ s ≤ L,
      Real.sqrt (tokNormSq (δ (L - s))) ≤ (1 + γ / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r) ∧
      Real.sqrt (tokNormSq (fun i => δ (L - s) i - r i)) ≤
        ((1 + γ / (L : ℝ)) ^ s - 1) * Real.sqrt (tokNormSq r) := by
    intro s hs
    induction s with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul, sub_self, zero_mul]
      have htop : δ L = r := deltaAt_top ε B W X₀ YStar
      rw [htop]
      exact ⟨le_rfl, by simp [tokNormSq]⟩
    | succ s ih =>
      have hk : L - (s + 1) < L := by omega
      have hsucc : L - (s + 1) + 1 = L - s := by omega
      have ⟨ih_n, ih_d⟩ := ih (by omega)
      have hsd := hstep_diff hk
      rw [hsucc] at hsd
      have h1 : Real.sqrt (tokNormSq (δ (L - (s + 1)))) ≤
          (1 + γ / (L : ℝ)) ^ (s + 1) * Real.sqrt (tokNormSq r) := by
        have htri : Real.sqrt (tokNormSq (δ (L - (s + 1)))) ≤
            Real.sqrt (tokNormSq (δ (L - s))) +
              Real.sqrt (tokNormSq (fun i => δ (L - (s + 1)) i - δ (L - s) i)) := by
          have h := sqrt_tokNormSq_add_le (δ (L - s)) (fun i => δ (L - (s + 1)) i - δ (L - s) i)
          simpa only [add_sub_cancel] using h
        calc Real.sqrt (tokNormSq (δ (L - (s + 1))))
            ≤ (1 + γ / (L : ℝ)) * Real.sqrt (tokNormSq (δ (L - s))) := by linarith
          _ ≤ (1 + γ / (L : ℝ)) * ((1 + γ / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r)) :=
              mul_le_mul_of_nonneg_left ih_n (by positivity)
          _ = (1 + γ / (L : ℝ)) ^ (s + 1) * Real.sqrt (tokNormSq r) := by ring
      have h2 : Real.sqrt (tokNormSq (fun i => δ (L - (s + 1)) i - r i)) ≤
          ((1 + γ / (L : ℝ)) ^ (s + 1) - 1) * Real.sqrt (tokNormSq r) := by
        have htri : Real.sqrt (tokNormSq (fun i => δ (L - (s + 1)) i - r i)) ≤
            Real.sqrt (tokNormSq (fun i => δ (L - s) i - r i)) +
              Real.sqrt (tokNormSq (fun i => δ (L - (s + 1)) i - δ (L - s) i)) := by
          have h := sqrt_tokNormSq_add_le (fun i => δ (L - s) i - r i)
            (fun i => δ (L - (s + 1)) i - δ (L - s) i)
          have heq : (fun i => δ (L - s) i - r i + (δ (L - (s + 1)) i - δ (L - s) i)) =
              fun i => δ (L - (s + 1)) i - r i := by funext i; abel
          rwa [heq] at h
        have hstep_bd := hsd.trans (mul_le_mul_of_nonneg_left ih_n (by positivity))
        have hrw : (γ / (L : ℝ)) * ((1 + γ / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r)) =
            ((1 + γ / (L : ℝ)) ^ (s + 1) - (1 + γ / (L : ℝ)) ^ s) * Real.sqrt (tokNormSq r) := by ring
        linarith
      exact ⟨h1, h2⟩
  intro ℓ hℓ
  have ⟨h1, h2⟩ := hind (L - ℓ) (by omega)
  have hsub : L - (L - ℓ) = ℓ := by omega
  rw [hsub] at h1 h2
  have hexp : (1 + γ / (L : ℝ)) ^ (L - ℓ) ≤ Real.exp γ := by
    calc (1 + γ / (L : ℝ)) ^ (L - ℓ)
        ≤ (Real.exp (γ / (L : ℝ))) ^ (L - ℓ) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (γ / (L : ℝ))]) _
      _ = Real.exp (((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp γ := Real.exp_le_exp.mpr (by
          have hle : ((L - ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.sub_le L ℓ)
          calc ((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ))
              = (((L - ℓ : ℕ) : ℝ) / (L : ℝ)) * γ := by ring
            _ ≤ 1 * γ := mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hle) hγ_nn
            _ = γ := one_mul _)
  have hr_nn : 0 ≤ Real.sqrt (tokNormSq r) := Real.sqrt_nonneg _
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hexp hr_nn),
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) hr_nn)⟩

/-- Exact layer-wise gradient norm bounds (`O(1/L)` scaling with `‖r‖₂`). -/
lemma layerGrad_norm_le {T d L : ℕ} {ε R_W : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hRW : 0 ≤ R_W)
    (B W : Matrix (Fin d) (Fin d) ℝ) (X δ : Fin T → Euc d) (hW : frobNorm W ≤ R_W) :
    frobNorm (layerGradW (L := L) ε B W X δ) ≤
      (Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) * Real.sqrt (tokNormSq δ) ∧
    frobNorm (layerGradB (L := L) ε B W X δ) ≤
      (2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) * Real.sqrt (tokNormSq δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Z := rnSeq ε X
  have hZ : tokMax hT Z ≤ Real.sqrt (d : ℝ) := tokMax_rnSeq_le hT hd hε X
  constructor
  · unfold layerGradW
    rw [frobNorm_smul, abs_of_pos (div_pos one_pos hL_pos)]
    calc (1 / (L : ℝ)) * frobNorm (∑ i : Fin T, outerVec (δ i) (attnAvg B Z i))
        ≤ (1 / (L : ℝ)) * ∑ i : Fin T, frobNorm (outerVec (δ i) (attnAvg B Z i)) :=
          mul_le_mul_of_nonneg_left (frobNorm_finset_sum_le _ _) (by positivity)
      _ = (1 / (L : ℝ)) * ∑ i : Fin T, ‖δ i‖ * ‖attnAvg B Z i‖ := by
          congr 1; exact Finset.sum_congr rfl fun i _ => frobNorm_outerVec _ _
      _ ≤ (1 / (L : ℝ)) * ∑ i : Fin T, ‖δ i‖ * Real.sqrt (d : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (norm_attnAvg_le_of_tokMax hT B Z hZ i) (norm_nonneg _))
            (by positivity)
      _ = (1 / (L : ℝ)) * (tokL1 δ * Real.sqrt (d : ℝ)) := by rw [← Finset.sum_mul]; rfl
      _ ≤ (1 / (L : ℝ)) * ((Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq δ)) * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul δ) (Real.sqrt_nonneg _)) (by positivity)
      _ = (Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) * Real.sqrt (tokNormSq δ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg T)]; ring
  · unfold layerGradB
    rw [frobNorm_smul, abs_of_pos (div_pos one_pos hL_pos)]
    have hpt : ∀ i j : Fin T,
        frobNorm ((attnProb B Z i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - attnAvg B Z i)) •
          outerVec (Z i) (Z j)) ≤
        attnProb B Z i j * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W * ‖δ i‖) := fun i j => by
      rw [frobNorm_smul, abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _), frobNorm_outerVec]
      have hWδ : ‖matCLM Wᵀ (δ i)‖ ≤ R_W * ‖δ i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
            (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))
      have hdiff : ‖Z j - attnAvg B Z i‖ ≤ 2 * Real.sqrt (d : ℝ) :=
        (norm_sub_le _ _).trans (by linarith [(norm_le_tokMax hT Z j).trans hZ, norm_attnAvg_le_of_tokMax hT B Z hZ i])
      have hin : |inner ℝ (matCLM Wᵀ (δ i)) (Z j - attnAvg B Z i)| ≤
          2 * Real.sqrt (d : ℝ) * R_W * ‖δ i‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul hWδ hdiff (norm_nonneg _) (by positivity)).trans_eq (by ring))
      have hZZ : ‖Z i‖ * ‖Z j‖ ≤ (d : ℝ) :=
        (mul_le_mul ((norm_le_tokMax hT Z i).trans hZ) ((norm_le_tokMax hT Z j).trans hZ)
          (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hd_pos.le)
      calc attnProb B Z i j * |inner ℝ (matCLM Wᵀ (δ i)) (Z j - attnAvg B Z i)| * (‖Z i‖ * ‖Z j‖)
          ≤ attnProb B Z i j * (2 * Real.sqrt (d : ℝ) * R_W * ‖δ i‖) * (d : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hin (attnProb_pos hT _ _ _ _).le) hZZ
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (attnProb_pos hT _ _ _ _).le (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hRW) (norm_nonneg _)))
        _ = attnProb B Z i j * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W * ‖δ i‖) := by ring
    calc (1 / (L : ℝ)) * frobNorm (∑ i : Fin T, ∑ j : Fin T,
            (attnProb B Z i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - attnAvg B Z i)) •
              outerVec (Z i) (Z j))
        ≤ (1 / (L : ℝ)) * ∑ i : Fin T, ∑ j : Fin T,
            frobNorm ((attnProb B Z i j * inner ℝ (matCLM Wᵀ (δ i)) (Z j - attnAvg B Z i)) •
              outerVec (Z i) (Z j)) :=
          mul_le_mul_of_nonneg_left
            ((frobNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => frobNorm_finset_sum_le _ _))
            (by positivity)
      _ ≤ (1 / (L : ℝ)) * ∑ i : Fin T, ∑ j : Fin T,
            attnProb B Z i j * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W * ‖δ i‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j) (by positivity)
      _ = (1 / (L : ℝ)) * (tokL1 δ * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W)) := by
          congr 1
          have hrow : ∀ i : Fin T,
              ∑ j : Fin T, attnProb B Z i j * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W * ‖δ i‖) =
              ‖δ i‖ * (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W) := fun i => by
            rw [← Finset.sum_mul, attnProb_sum_one hT, one_mul]; ring
          simp_rw [hrow, ← Finset.sum_mul]; rfl
      _ ≤ (1 / (L : ℝ)) * ((Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq δ)) *
            (2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_W)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul δ) (by positivity)) (by positivity)
      _ = (2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) * Real.sqrt (tokNormSq δ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg T)]; ring

/-- Exact `attnAvg` Lipschitz bound in the logit matrix `B`. -/
lemma norm_attnAvg_sub_B_le {T d : ℕ} (hT : 0 < T) (hd : 0 < d)
    (B B' : Matrix (Fin d) (Fin d) ℝ) (Z : Fin T → Euc d)
    (hZ : tokMax hT Z ≤ Real.sqrt (d : ℝ)) (i : Fin T) :
    ‖attnAvg B' Z i - attnAvg B Z i‖ ≤
      2 * (d : ℝ) * Real.sqrt (d : ℝ) * frobNorm (B' - B) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlog : ∀ j : Fin T, |attnLogits B' Z i j - attnLogits B Z i j| ≤
      (d : ℝ) * frobNorm (B' - B) := fun j => by
    unfold attnLogits
    rw [← inner_sub_right, ← ContinuousLinearMap.sub_apply, ← matCLM_sub]
    calc |inner ℝ (Z i) (matCLM (B' - B) (Z j))|
        ≤ ‖Z i‖ * ‖matCLM (B' - B) (Z j)‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt (d : ℝ) * (frobNorm (B' - B) * Real.sqrt (d : ℝ)) :=
          mul_le_mul ((norm_le_tokMax hT Z i).trans hZ)
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (matCLM_opNorm_le_frobNorm _) ((norm_le_tokMax hT Z j).trans hZ)
                (norm_nonneg _) (M31.frobNorm_nonneg _)))
            (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (d : ℝ) * frobNorm (B' - B) := by
          calc Real.sqrt (d : ℝ) * (frobNorm (B' - B) * Real.sqrt (d : ℝ))
              = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * frobNorm (B' - B) := by ring
            _ = (d : ℝ) * frobNorm (B' - B) := by rw [Real.mul_self_sqrt hd_pos.le]
  have hl1 := smProb_l1_sub_le hT (attnLogits B Z i) (attnLogits B' Z i)
    (mul_nonneg hd_pos.le (M31.frobNorm_nonneg _)) hlog
  have hdiff : attnAvg B' Z i - attnAvg B Z i =
      ∑ j : Fin T, (attnProb B' Z i j - attnProb B Z i j) • Z j := by
    unfold attnAvg; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hdiff]
  calc ‖∑ j : Fin T, (attnProb B' Z i j - attnProb B Z i j) • Z j‖
      ≤ ∑ j : Fin T, |attnProb B' Z i j - attnProb B Z i j| * ‖Z j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by rw [norm_smul, Real.norm_eq_abs])
    _ ≤ ∑ j : Fin T, |attnProb B' Z i j - attnProb B Z i j| * Real.sqrt (d : ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((norm_le_tokMax hT Z j).trans hZ) (abs_nonneg _)
    _ = (∑ j : Fin T, |attnProb B' Z i j - attnProb B Z i j|) * Real.sqrt (d : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (2 * ((d : ℝ) * frobNorm (B' - B))) * Real.sqrt (d : ℝ) :=
        mul_le_mul_of_nonneg_right hl1 (Real.sqrt_nonneg _)
    _ = 2 * (d : ℝ) * Real.sqrt (d : ℝ) * frobNorm (B' - B) := by ring

/-- Exact `attnProb` `ℓ₁` Lipschitz bound for joint `(B, Z)` perturbation. -/
lemma attnProb_l1_sub_le {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {M_B : ℝ} (hMB : 0 ≤ M_B)
    (B B' : Matrix (Fin d) (Fin d) ℝ) (Z Z' : Fin T → Euc d)
    (hB : frobNorm B ≤ M_B)
    (hZ : tokMax hT Z ≤ Real.sqrt (d : ℝ)) (hZ' : tokMax hT Z' ≤ Real.sqrt (d : ℝ))
    (i : Fin T) :
    ∑ j : Fin T, |attnProb B' Z' i j - attnProb B Z i j| ≤
      2 * (d : ℝ) * frobNorm (B' - B) +
        4 * Real.sqrt (d : ℝ) * M_B * tokMax hT (fun j => Z' j - Z j) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set δZ := tokMax hT (fun j => Z' j - Z j)
  have hlog : ∀ j : Fin T, |attnLogits B' Z' i j - attnLogits B Z i j| ≤
      (d : ℝ) * frobNorm (B' - B) + 2 * Real.sqrt (d : ℝ) * M_B * δZ := fun j => by
    unfold attnLogits
    have hsp : inner ℝ (Z' i) (matCLM B' (Z' j)) - inner ℝ (Z i) (matCLM B (Z j)) =
        inner ℝ (Z' i) (matCLM (B' - B) (Z' j)) +
        inner ℝ (Z' i - Z i) (matCLM B (Z' j)) +
        inner ℝ (Z i) (matCLM B (Z' j - Z j)) := by
      rw [matCLM_sub, ContinuousLinearMap.sub_apply, inner_sub_right,
        inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsp]
    have h1 : |inner ℝ (Z' i) (matCLM (B' - B) (Z' j))| ≤ (d : ℝ) * frobNorm (B' - B) :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul ((norm_le_tokMax hT Z' i).trans hZ')
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (matCLM_opNorm_le_frobNorm _) ((norm_le_tokMax hT Z' j).trans hZ')
              (norm_nonneg _) (M31.frobNorm_nonneg _)))
          (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by
            calc Real.sqrt (d : ℝ) * (frobNorm (B' - B) * Real.sqrt (d : ℝ))
                = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * frobNorm (B' - B) := by ring
              _ = (d : ℝ) * frobNorm (B' - B) := by rw [Real.mul_self_sqrt hd_pos.le]))
    have h2 : |inner ℝ (Z' i - Z i) (matCLM B (Z' j))| ≤ Real.sqrt (d : ℝ) * M_B * δZ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul (norm_le_tokMax hT (fun r => Z' r - Z r) i)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul ((matCLM_opNorm_le_frobNorm B).trans hB)
              ((norm_le_tokMax hT Z' j).trans hZ') (norm_nonneg _) hMB))
          (norm_nonneg _) (tokMax_nonneg hT _)).trans_eq (by ring))
    have h3 : |inner ℝ (Z i) (matCLM B (Z' j - Z j))| ≤ Real.sqrt (d : ℝ) * M_B * δZ :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul ((norm_le_tokMax hT Z i).trans hZ)
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul ((matCLM_opNorm_le_frobNorm B).trans hB)
              (norm_le_tokMax hT (fun r => Z' r - Z r) j) (norm_nonneg _) hMB))
          (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring))
    linarith [abs_add_le (inner ℝ (Z' i) (matCLM (B' - B) (Z' j)) +
        inner ℝ (Z' i - Z i) (matCLM B (Z' j))) (inner ℝ (Z i) (matCLM B (Z' j - Z j))),
      abs_add_le (inner ℝ (Z' i) (matCLM (B' - B) (Z' j))) (inner ℝ (Z' i - Z i) (matCLM B (Z' j)))]
  have hl1 := smProb_l1_sub_le hT (attnLogits B Z i) (attnLogits B' Z' i)
    (add_nonneg (mul_nonneg hd_pos.le (M31.frobNorm_nonneg _))
      (mul_nonneg (by positivity) (tokMax_nonneg hT _))) hlog
  exact hl1.trans_eq (by ring)

/-- Exact column-sum bound near `B₀ = β I_d` and `Z₀ = rnSeq ε (orthTokens hTd)`. -/
lemma colMaxProb_le_two_of_pert {T d : ℕ} {ε β R_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hTd : T ≤ d) (hε : 0 < ε) (hβ : 0 < β) (_hRB : 0 ≤ R_B)
    (B : Matrix (Fin d) (Fin d) ℝ) (Z : Fin T → Euc d)
    (hB : frobNorm (B - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B)
    (hZ_bd : tokMax hT Z ≤ Real.sqrt (d : ℝ))
    {δZ : ℝ} (hδZ : tokMax hT (fun j => Z j - rnSeq ε (orthTokens hTd) j) ≤ δZ)
    (hcol_small : (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1) :
    colMaxProb hT B Z ≤ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let B₀ : Matrix (Fin d) (Fin d) ℝ := β • (1 : Matrix (Fin d) (Fin d) ℝ)
  let Z₀ : Fin T → Euc d := rnSeq ε (orthTokens hTd)
  let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
  let s := β * ((d : ℝ) / (1 + ε))
  let a := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
  let b := 1 / (Real.exp s + ((T : ℝ) - 1))
  have hZ₀_eq : ∀ i : Fin T, Z₀ i = s₀ • stdBasis ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ := fun i => by
    dsimp only [Z₀, rnSeq, rmsNormEps]
    rw [real_inner_self_eq_norm_sq, orthTokens_norm hTd hd i, Real.sq_sqrt hd_pos.le]
    dsimp only [orthTokens]; rw [smul_smul]
    congr 1; dsimp only [s₀]
    rw [show (d : ℝ) + (d : ℝ) * ε = (d : ℝ) * (1 + ε) by ring,
      Real.sqrt_mul hd_pos.le, Real.sqrt_div hd_pos.le]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ε)).ne']
  have hP₀_eq : ∀ i j : Fin T, attnProb B₀ Z₀ i j = if j = i then a else b := fun i j => by
    have hlog : ∀ r : Fin T, attnLogits B₀ Z₀ i r = if r = i then s else 0 := fun r => by
      unfold attnLogits
      rw [hZ₀_eq i, hZ₀_eq r, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [inner_stdBasis]; simp only [stdBasis, EuclideanSpace.single_apply]
      by_cases hri : r = i
      · subst hri; simp only [↓reduceIte, mul_one]; dsimp only [s, s₀]
        calc Real.sqrt ((d : ℝ) / (1 + ε)) * (β * Real.sqrt ((d : ℝ) / (1 + ε)))
            = β * (Real.sqrt ((d : ℝ) / (1 + ε)) * Real.sqrt ((d : ℝ) / (1 + ε))) := by ring
          _ = β * ((d : ℝ) / (1 + ε)) := by rw [Real.mul_self_sqrt (by positivity)]
      · have hne : (⟨r.val, lt_of_lt_of_le r.isLt hTd⟩ : Fin d) ≠
            ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ :=
          fun h => hri (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        rw [if_neg hri, if_neg hne.symm]; ring
    unfold attnProb smProb
    have hsum_exp : ∑ r : Fin T, Real.exp (attnLogits B₀ Z₀ i r) = Real.exp s + ((T : ℝ) - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hlog i, if_pos rfl]
      have hrest : ∑ r ∈ Finset.univ.erase i, Real.exp (attnLogits B₀ Z₀ i r) =
          ((Finset.univ.erase i).card : ℝ) := by
        calc ∑ r ∈ Finset.univ.erase i, Real.exp (attnLogits B₀ Z₀ i r)
            = ∑ _r ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_congr rfl fun r hr => by
                rw [hlog r, if_neg (Finset.ne_of_mem_erase hr), Real.exp_zero]
          _ = _ := by simp
      rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt hT), Nat.cast_one]
    rw [hsum_exp, hlog j]; split_ifs <;> simp [a, b, Real.exp_zero]
  have hB₀_frob : frobNorm B₀ = β * Real.sqrt (d : ℝ) := by
    dsimp only [B₀]; rw [frobNorm_smul, abs_of_pos hβ, frobNorm_id_eq_sqrt]
  have hcol0 : ∀ k : Fin T, ∑ i : Fin T, attnProb B₀ Z₀ i k = 1 := fun k => by
    have hsym : ∀ i : Fin T, attnProb B₀ Z₀ i k = attnProb B₀ Z₀ k i := fun i => by
      rw [hP₀_eq i k, hP₀_eq k i]; by_cases h : i = k <;> simp [h, Ne.symm]
    simp_rw [hsym]; exact attnProb_sum_one hT _ _ _
  refine Finset.sup'_le _ _ fun k _ => ?_
  have hpt : ∀ i : Fin T, attnProb B Z i k ≤ attnProb B₀ Z₀ i k +
      (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) := fun i => by
    have hl1 := attnProb_l1_sub_le hT hd (by positivity) B₀ B Z₀ Z hB₀_frob.le
      (tokMax_rnSeq_le hT hd hε _) hZ_bd i
    have hsingle : |attnProb B Z i k - attnProb B₀ Z₀ i k| ≤
        ∑ j : Fin T, |attnProb B Z i j - attnProb B₀ Z₀ i j| :=
      Finset.single_le_sum (f := fun j => |attnProb B Z i j - attnProb B₀ Z₀ i j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ k)
    have hbd : 2 * (d : ℝ) * frobNorm (B - B₀) +
        4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * tokMax hT (fun j => Z j - Z₀ j) ≤
        2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ :=
      add_le_add (mul_le_mul_of_nonneg_left hB (by positivity))
        (mul_le_mul_of_nonneg_left hδZ (by positivity))
    linarith [(abs_le.mp (hsingle.trans (hl1.trans hbd))).2]
  calc ∑ i : Fin T, attnProb B Z i k
      ≤ ∑ i : Fin T, (attnProb B₀ Z₀ i k +
          (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ)) :=
        Finset.sum_le_sum fun i _ => hpt i
    _ = (∑ i : Fin T, attnProb B₀ Z₀ i k) +
          (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ 2 := by rw [hcol0 k]; linarith

/-- **A44 Theorem 2 (True-Gradient `L`-Independent PL Inequality for Pre-Norm Self-Attention)**:
For ALL `T ≤ d`, ALL `L ≥ 1`, ALL `ε, β, R_W > 0` (`R_W < 1`), `R_B ≥ 0`, and ALL learned
`(B_ℓ, W_ℓ)` in `‖B_ℓ - β I_d‖_F ≤ R_B, ‖W_ℓ‖_F ≤ R_W`:
the **exact** full-stack backward gradient `(exactGradB, exactGradW)` obeys
`(2 μ₀ / L) * L(B, W) ≤ ∑_ℓ ‖∇_{W_ℓ} L‖_F² ≤ ∑_ℓ (‖∇_{B_ℓ} L‖_F² + ‖∇_{W_ℓ} L‖_F²)`
with **`μ₀ = (s₀ · gap)² / 4 > 0` 100% independent of `L`!** -/
theorem preNorm_attn_exact_grad_pl_lower {T d L : ℕ} {ε β R_W R_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB : 0 ≤ R_B)
    (YStar : Fin T → Euc d)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    0 < μ₀ ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 ∧
    (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, (frobNorm (exactGradB ε B W X₀ YStar ℓ) ^ 2 +
        frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2) := by
  intro X₀ s₀ s gap μ₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0_pos : 0 < (1 - R_W) ^ 2 := by nlinarith
  have hs₀_pos : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hT1_nn : (0 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hgap_pos : 0 < gap := div_pos (by linarith [Real.one_lt_exp_iff.mpr hs_pos])
    (by linarith [Real.exp_pos s])
  have hμ₀_pos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  let B₀ : Matrix (Fin d) (Fin d) ℝ := β • (1 : Matrix (Fin d) (Fin d) ℝ)
  let Z₀ : Fin T → Euc d := rnSeq ε X₀
  let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
  let r : Fin T → Euc d := fun i => X L i - YStar i
  let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
  let M_B := β * Real.sqrt (d : ℝ) + R_B
  let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
  let γbk := Lφ1 * Kg2 * R_W
  have hB₀_frob : frobNorm B₀ = β * Real.sqrt (d : ℝ) := by
    dsimp only [B₀]; rw [frobNorm_smul, abs_of_pos hβ, frobNorm_id_eq_sqrt]
  have hB_le : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B := fun ℓ => by
    have h := M31.frobNorm_add_le B₀ (B ℓ - B₀)
    rw [add_sub_cancel, hB₀_frob] at h; linarith [hB ℓ]
  have hdrift : ∀ k ≤ L, ∀ i : Fin T, ‖X k i - X₀ i‖ ≤ R_W * Real.sqrt (d : ℝ) := fun k hk i => by
    have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B W hW X₀ k hk
    have hkL : (k : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hk)
    exact ((norm_le_tokMax hT _ i).trans hd0).trans (by
      calc ((k : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ)
          ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkL hRW_pos.le) (Real.sqrt_nonneg _)
        _ = R_W * Real.sqrt (d : ℝ) := by ring)
  have hX_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤ ‖X k i‖ := fun k hk i => by
    have htri := norm_sub_norm_le (X₀ i) (X₀ i - X k i)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    linarith [orthTokens_norm hTd hd i, hdrift k hk i]
  have hZ_diff : ∀ k ≤ L, tokMax hT (fun j => rnSeq ε (X k) j - Z₀ j) ≤
      (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) := fun k hk => by
    rw [tokMax_le_iff]; intro j
    have h0_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X₀ j‖ ^ 2 := by
      rw [orthTokens_norm hTd hd j, Real.sq_sqrt hd_pos.le]
      exact mul_le_of_le_one_left hd_pos.le (by nlinarith [hRW_pos, hRW_lt])
    have hl_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X k j‖ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hX_lo k hk j) 2
      rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
    have hlip := norm_rmsNormEps_sub_le_two hd hε hc0_pos h0_sq hl_sq
    rw [show 2 / Real.sqrt ((1 - R_W) ^ 2 + ε) = 2 * Lφ1 by dsimp only [Lφ1]; ring] at hlip
    exact hlip.trans ((mul_le_mul_of_nonneg_left (hdrift k hk j) (by dsimp only [Lφ1]; positivity)).trans_eq (by ring))
  have hcol : ∀ ℓ : Fin L, colMaxProb hT (B ℓ) (rnSeq ε (X ℓ.val)) ≤ 2 := fun ℓ =>
    colMaxProb_le_two_of_pert hT hd hTd hε hβ hRB (B ℓ) (rnSeq ε (X ℓ.val))
      (hB ℓ) (tokMax_rnSeq_le hT hd hε _)
      ((hZ_diff ℓ.val ℓ.isLt.le).trans_eq (by dsimp only [Lφ1]; ring)) hcol_small
  have hback := backprop_delta_bounds hT hd hL hε hRW_pos.le hRW_lt (by dsimp only [M_B]; positivity)
    (by norm_num : (0 : ℝ) ≤ 2) B W X₀ YStar hB_le hW (fun k hk i => hX_lo k hk.le i) hcol
  -- Exact `M₀` lower bound (mirroring `A43.preNorm_attn_orth_pl_lower`)
  have hZ₀_eq : ∀ i : Fin T, Z₀ i = s₀ • stdBasis ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ := fun i => by
    dsimp only [Z₀, rnSeq, rmsNormEps, X₀]
    rw [real_inner_self_eq_norm_sq, orthTokens_norm hTd hd i, Real.sq_sqrt hd_pos.le]
    dsimp only [orthTokens]; rw [smul_smul]
    congr 1; dsimp only [s₀]
    rw [show (d : ℝ) + (d : ℝ) * ε = (d : ℝ) * (1 + ε) by ring,
      Real.sqrt_mul hd_pos.le, Real.sqrt_div hd_pos.le]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
      (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + ε)).ne']
  let a := Real.exp s / (Real.exp s + ((T : ℝ) - 1))
  let b := 1 / (Real.exp s + ((T : ℝ) - 1))
  have hP₀_eq : ∀ i j : Fin T, attnProb B₀ Z₀ i j = if j = i then a else b := fun i j => by
    have hlog : ∀ q : Fin T, attnLogits B₀ Z₀ i q = if q = i then s else 0 := fun q => by
      unfold attnLogits
      rw [hZ₀_eq i, hZ₀_eq q, matCLM_smul, matCLM_one, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, smul_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [inner_stdBasis]; simp only [stdBasis, EuclideanSpace.single_apply]
      by_cases hqi : q = i
      · subst hqi; simp only [↓reduceIte, mul_one]; dsimp only [s, s₀]
        calc Real.sqrt ((d : ℝ) / (1 + ε)) * (β * Real.sqrt ((d : ℝ) / (1 + ε)))
            = β * (Real.sqrt ((d : ℝ) / (1 + ε)) * Real.sqrt ((d : ℝ) / (1 + ε))) := by ring
          _ = β * ((d : ℝ) / (1 + ε)) := by rw [Real.mul_self_sqrt (by positivity)]
      · have hne : (⟨q.val, lt_of_lt_of_le q.isLt hTd⟩ : Fin d) ≠
            ⟨i.val, lt_of_lt_of_le i.isLt hTd⟩ :=
          fun h => hqi (Fin.ext (congrArg (Fin.val : Fin d → ℕ) h))
        rw [if_neg hqi, if_neg hne.symm]; ring
    unfold attnProb smProb
    have hsum_exp : ∑ q : Fin T, Real.exp (attnLogits B₀ Z₀ i q) = Real.exp s + ((T : ℝ) - 1) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hlog i, if_pos rfl]
      have hrest : ∑ q ∈ Finset.univ.erase i, Real.exp (attnLogits B₀ Z₀ i q) =
          ((Finset.univ.erase i).card : ℝ) := by
        calc ∑ q ∈ Finset.univ.erase i, Real.exp (attnLogits B₀ Z₀ i q)
            = ∑ _q ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_congr rfl fun q hq => by
                rw [hlog q, if_neg (Finset.ne_of_mem_erase hq), Real.exp_zero]
          _ = _ := by simp
      rw [hrest, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (Nat.succ_le_of_lt hT), Nat.cast_one]
    rw [hsum_exp, hlog j]; split_ifs <;> simp [a, b, Real.exp_zero]
  let M₀ : Matrix (Fin d) (Fin d) ℝ := ∑ i : Fin T, outerVec (r i) (attnAvg B₀ Z₀ i)
  have hM₀_frob : (s₀ * gap) ^ 2 * tokNormSq r ≤ frobNorm M₀ ^ 2 := by
    have hM₀_entry : ∀ (p q : Fin d), M₀ p q = if hq : q.val < T then
        s₀ * (a * r ⟨q.val, hq⟩ p + b * ∑ i : Fin T, if i = ⟨q.val, hq⟩ then 0 else r i p)
      else 0 := by
      intro p q
      simp only [M₀, Matrix.sum_apply, outerVec, Matrix.of_apply]
      have havg_q : ∀ i : Fin T, attnAvg B₀ Z₀ i q =
          if hq : q.val < T then s₀ * attnProb B₀ Z₀ i ⟨q.val, hq⟩ else 0 := fun i => by
        unfold attnAvg; rw [← inner_stdBasis q, inner_sum]
        have hterm : ∀ j : Fin T, inner ℝ (stdBasis q) (attnProb B₀ Z₀ i j • Z₀ j) =
            attnProb B₀ Z₀ i j * (s₀ * if q = ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ then 1 else 0) :=
          fun j => by
            rw [inner_smul_right, hZ₀_eq j, inner_smul_right, inner_stdBasis]
            simp only [stdBasis, EuclideanSpace.single_apply]
        rw [Finset.sum_congr rfl fun j _ => hterm j]
        split_ifs with hq
        · rw [Finset.sum_eq_single ⟨q.val, hq⟩]
          · simp [mul_comm]
          · intro j _ hj
            have hne : q ≠ ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ :=
              fun he => hj (Fin.ext (congrArg (Fin.val : Fin d → ℕ) he).symm)
            rw [if_neg hne, mul_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · exact Finset.sum_eq_zero fun j _ => by
            have hne : q ≠ ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩ :=
              fun he => hq (by rw [he]; exact j.isLt)
            rw [if_neg hne, mul_zero, mul_zero]
      calc ∑ i : Fin T, r i p * attnAvg B₀ Z₀ i q
          = ∑ i : Fin T, r i p * (if hq : q.val < T then s₀ * attnProb B₀ Z₀ i ⟨q.val, hq⟩ else 0) :=
            Finset.sum_congr rfl fun i _ => by rw [havg_q i]
        _ = _ := by
            split_ifs with hq
            · let j₀ : Fin T := ⟨q.val, hq⟩
              have hrew : ∑ i : Fin T, r i p * (s₀ * attnProb B₀ Z₀ i j₀) =
                  s₀ * ∑ i : Fin T, r i p * (if j₀ = i then a else b) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hP₀_eq i j₀]; ring
              rw [hrew]; congr 1
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]; simp only [↓reduceIte]
              have hrest : ∑ i ∈ Finset.univ.erase j₀, r i p * (if j₀ = i then a else b) =
                  b * ∑ i : Fin T, if i = j₀ then 0 else r i p := by
                rw [Finset.mul_sum, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j₀)]
                simp only [↓reduceIte, mul_zero, add_zero]
                refine Finset.sum_congr rfl fun i hi => by
                  have hne := Finset.ne_of_mem_erase hi; simp [hne, Ne.symm hne]; ring
              rw [hrest]; ring
            · simp
    rw [M31.frobNorm_sq_eq_sum]
    have hgap_eq : a - b = gap := by dsimp only [a, b, gap]; rw [← sub_div]
    calc (s₀ * gap) ^ 2 * tokNormSq r
        = ∑ p : Fin d, s₀ ^ 2 * ((a - b) ^ 2 * ∑ j : Fin T, r j p ^ 2) := by
          rw [hgap_eq]; unfold tokNormSq
          simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p : Fin d, s₀ ^ 2 * ∑ j : Fin T,
            (a * r j p + b * ∑ i : Fin T, if i = j then 0 else r i p) ^ 2 :=
          Finset.sum_le_sum fun p _ =>
            mul_le_mul_of_nonneg_left (symSoftmax_gram_lower hT hs_pos (fun i => r i p)).2 (sq_nonneg s₀)
      _ ≤ ∑ p : Fin d, ∑ q : Fin d, M₀ p q ^ 2 :=
          Finset.sum_le_sum fun p _ => by
            let f : Fin T → Fin d := fun j => ⟨j.val, lt_of_lt_of_le j.isLt hTd⟩
            have hfinj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (Fin.val : Fin d → ℕ) h)
            calc s₀ ^ 2 * ∑ j : Fin T,
                    (a * r j p + b * ∑ i : Fin T, if i = j then 0 else r i p) ^ 2
                = ∑ j : Fin T, M₀ p (f j) ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
                    rw [hM₀_entry p (f j), dif_pos j.isLt, mul_pow]
              _ = ∑ q ∈ Finset.univ.image f, M₀ p q ^ 2 :=
                  (Finset.sum_image (f := fun q => M₀ p q ^ 2) fun _ _ _ _ h => hfinj h).symm
              _ ≤ ∑ q : Fin d, M₀ p q ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hlayer_lo : ∀ ℓ : Fin L, (s₀ * gap / 2) * Real.sqrt (tokNormSq r) ≤
      (L : ℝ) * frobNorm (exactGradW ε B W X₀ YStar ℓ) := by
    intro ℓ
    let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
              2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
    let δℓ := deltaAt ε B W X₀ YStar (ℓ.val + 1)
    let Gℓ := (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i)
    have havg_diff : ∀ i : Fin T,
        ‖attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i‖ ≤ δZ := fun i => by
      have h1 := attnAvg_tokMax_lip hT B₀ Z₀ (rnSeq ε (X ℓ.val)) (Real.sqrt_nonneg _)
        (tokMax_rnSeq_le hT hd hε _) (tokMax_rnSeq_le hT hd hε _) i
      rw [Real.sq_sqrt hd_pos.le, hB₀_frob] at h1
      have h1' : ‖attnAvg B₀ (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i‖ ≤
          (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) :=
        h1.trans ((mul_le_mul_of_nonneg_left (hZ_diff ℓ.val ℓ.isLt.le) (by positivity)).trans_eq (by ring))
      have h2 := (norm_attnAvg_sub_B_le hT hd B₀ (B ℓ) (rnSeq ε (X ℓ.val))
        (tokMax_rnSeq_le hT hd hε _) i).trans (mul_le_mul_of_nonneg_left (hB ℓ) (by positivity))
      have htri := norm_add_le (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg B₀ (rnSeq ε (X ℓ.val)) i)
        (attnAvg B₀ (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i)
      rw [sub_add_sub_cancel] at htri
      dsimp only [δZ]; linarith
    have hLG : (L : ℝ) • Gℓ = ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i) := by
      dsimp only [Gℓ]; rw [smul_smul]; simp [hL_pos.ne']
    have hLW : (L : ℝ) • exactGradW ε B W X₀ YStar ℓ =
        ∑ i : Fin T, outerVec (δℓ i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i) := by
      unfold exactGradW layerGradW; rw [smul_smul]; simp [hL_pos.ne', δℓ, X]
    have hG_pert : frobNorm ((L : ℝ) • Gℓ - M₀) ≤ Real.sqrt (T : ℝ) * δZ * Real.sqrt (tokNormSq r) := by
      have heq : (L : ℝ) • Gℓ - M₀ =
          ∑ i : Fin T, outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i) := by
        rw [hLG]; dsimp only [M₀]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ext p q; simp [outerVec, mul_sub]
      rw [heq]
      calc frobNorm _
          ≤ ∑ i : Fin T, frobNorm (outerVec (r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i)) :=
            frobNorm_finset_sum_le _ _
        _ = ∑ i : Fin T, ‖r i‖ * ‖attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i - attnAvg B₀ Z₀ i‖ :=
            Finset.sum_congr rfl fun i _ => frobNorm_outerVec _ _
        _ ≤ ∑ i : Fin T, ‖r i‖ * δZ :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (havg_diff i) (norm_nonneg _)
        _ = tokL1 r * δZ := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq r)) * δZ :=
            mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul r) (by dsimp only [δZ, Lφ1]; positivity)
        _ = _ := by ring
    have hW_pert : frobNorm ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ - (L : ℝ) • Gℓ) ≤
        Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) * Real.sqrt (tokNormSq r) := by
      have heq : (L : ℝ) • exactGradW ε B W X₀ YStar ℓ - (L : ℝ) • Gℓ =
          ∑ i : Fin T, outerVec (δℓ i - r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i) := by
        rw [hLW, hLG, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ext p q; simp [outerVec, sub_mul]
      rw [heq]
      calc frobNorm _
          ≤ ∑ i : Fin T, frobNorm (outerVec (δℓ i - r i) (attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i)) :=
            frobNorm_finset_sum_le _ _
        _ = ∑ i : Fin T, ‖δℓ i - r i‖ * ‖attnAvg (B ℓ) (rnSeq ε (X ℓ.val)) i‖ :=
            Finset.sum_congr rfl fun i _ => frobNorm_outerVec _ _
        _ ≤ ∑ i : Fin T, ‖δℓ i - r i‖ * Real.sqrt (d : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (norm_attnAvg_le_of_tokMax hT (B ℓ) _ (tokMax_rnSeq_le hT hd hε _) i) (norm_nonneg _)
        _ = tokL1 (fun i => δℓ i - r i) * Real.sqrt (d : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq (fun i => δℓ i - r i))) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul _) (Real.sqrt_nonneg _)
        _ ≤ (Real.sqrt (T : ℝ) * ((Real.exp γbk - 1) * Real.sqrt (tokNormSq r))) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hback (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)).2 (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
        _ = Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) * Real.sqrt (tokNormSq r) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg T)]; ring
    have hM₀_lo : s₀ * gap * Real.sqrt (tokNormSq r) ≤ frobNorm M₀ := by
      have hsr := Real.sqrt_le_sqrt hM₀_frob
      rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_sq (M31.frobNorm_nonneg _)] at hsr
    have htot_pert : frobNorm ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ - M₀) ≤
        (Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1)) *
          Real.sqrt (tokNormSq r) := by
      have h := M31.frobNorm_add_le ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ - (L : ℝ) • Gℓ)
        ((L : ℝ) • Gℓ - M₀)
      rw [sub_add_sub_cancel] at h; linarith
    have htri : frobNorm M₀ - frobNorm ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ - M₀) ≤
        frobNorm ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ) := by
      have h := M31.frobNorm_add_le ((L : ℝ) • exactGradW ε B W X₀ YStar ℓ)
        (M₀ - (L : ℝ) • exactGradW ε B W X₀ YStar ℓ)
      rw [add_sub_cancel, frobNorm_sub_eq_neg] at h; linarith
    rw [frobNorm_smul, abs_of_pos hL_pos] at htri
    have hmul_p := mul_le_mul_of_nonneg_right hpert (Real.sqrt_nonneg (tokNormSq r))
    linarith
  have hW_pl : (2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 := by
    have hts_nn := tokNormSq_nonneg r
    have hpt : ∀ ℓ : Fin L, (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) ^ 2 ≤
        frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 := fun ℓ => by
      have hsq := pow_le_pow_left₀ (by positivity) (hlayer_lo ℓ) 2
      rw [mul_pow, Real.sq_sqrt hts_nn, mul_pow] at hsq
      rw [div_le_iff₀ (sq_pos_of_pos hL_pos)]; linarith
    have hsum : (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) ≤
        ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 := by
      calc (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ)
          = ∑ _ℓ : Fin L, (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hL_pos.ne']
        _ ≤ _ := Finset.sum_le_sum fun ℓ _ => hpt ℓ
    change (2 * μ₀ / (L : ℝ)) * ((1 / 2 : ℝ) * tokNormSq r) ≤ _
    have heq : (2 * μ₀ / (L : ℝ)) * ((1 / 2 : ℝ) * tokNormSq r) =
        (s₀ * gap / 2) ^ 2 * tokNormSq r / (L : ℝ) := by dsimp only [μ₀]; ring
    linarith
  exact ⟨hμ₀_pos, hW_pl, hW_pl.trans (Finset.sum_le_sum fun ℓ _ => by nlinarith [sq_nonneg (frobNorm (exactGradB ε B W X₀ YStar ℓ))])⟩

/-! ### 4. Full-Stack `(β₀ / L)`-Smoothness & Multi-Step Joint `(B_t, W_t)` GD Convergence -/

/-- Squared Euclidean parameter distance `∑_ℓ (‖ΔB_ℓ‖_F² + ‖ΔW_ℓ‖_F²)`. -/
noncomputable def paramDistSq {d L : ℕ} (ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ ℓ : Fin L, (frobNorm (ΔB ℓ) ^ 2 + frobNorm (ΔW ℓ) ^ 2)

/-- Euclidean parameter distance `√(∑_ℓ (‖ΔB_ℓ‖_F² + ‖ΔW_ℓ‖_F²))`. -/
noncomputable def paramDist {d L : ℕ} (ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.sqrt (paramDistSq ΔB ΔW)

lemma paramDistSq_nonneg {d L : ℕ} (ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ paramDistSq ΔB ΔW :=
  Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma frobNorm_le_paramDist {d L : ℕ} (ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) (ℓ : Fin L) :
    frobNorm (ΔB ℓ) ≤ paramDist ΔB ΔW ∧ frobNorm (ΔW ℓ) ≤ paramDist ΔB ΔW := by
  have h1 : frobNorm (ΔB ℓ) ^ 2 ≤ paramDistSq ΔB ΔW :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => frobNorm (ΔB j) ^ 2 + frobNorm (ΔW j) ^ 2)
        (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ ℓ))
  have h2 : frobNorm (ΔW ℓ) ^ 2 ≤ paramDistSq ΔB ΔW :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun j => frobNorm (ΔB j) ^ 2 + frobNorm (ΔW j) ^ 2)
        (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ ℓ))
  exact ⟨by have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (M31.frobNorm_nonneg _)] at this,
    by have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (M31.frobNorm_nonneg _)] at this⟩

lemma sum_frobNorm_le_sqrt_L_paramDist {d L : ℕ} (ΔB ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∑ ℓ : Fin L, (frobNorm (ΔB ℓ) + frobNorm (ΔW ℓ)) ≤
      Real.sqrt (2 * (L : ℝ)) * paramDist ΔB ΔW := by
  have hsq : (∑ ℓ : Fin L, (frobNorm (ΔB ℓ) + frobNorm (ΔW ℓ))) ^ 2 ≤
      (2 * (L : ℝ)) * paramDistSq ΔB ΔW := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun _ => (1 : ℝ)) (fun ℓ => frobNorm (ΔB ℓ) + frobNorm (ΔW ℓ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hcs
    have hpt : ∑ ℓ : Fin L, (frobNorm (ΔB ℓ) + frobNorm (ΔW ℓ)) ^ 2 ≤ 2 * paramDistSq ΔB ΔW := by
      unfold paramDistSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ℓ _ => by nlinarith [sq_nonneg (frobNorm (ΔB ℓ) - frobNorm (ΔW ℓ))]
    calc _ ≤ (L : ℝ) * ∑ ℓ : Fin L, (frobNorm (ΔB ℓ) + frobNorm (ΔW ℓ)) ^ 2 := hcs
      _ ≤ (L : ℝ) * (2 * paramDistSq ΔB ΔW) := mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg L)
      _ = _ := by ring
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => add_nonneg (M31.frobNorm_nonneg _) (M31.frobNorm_nonneg _)),
    Real.sqrt_mul (by positivity)] at hsr

/-- Explicit `L`-independent smoothness constant `β₀` for `preNormAttnLoss` on the ball
`{‖W_ℓ‖_F ≤ R_W, ‖B_ℓ‖_F ≤ M_B, ‖X_{0,i}‖ ≥ √d, ‖r‖₂ ≤ R_r}`. -/
noncomputable def smoothConst0 (T d : ℕ) (ε R_W M_B R_r : ℝ) : ℝ :=
  let sqd := Real.sqrt (d : ℝ)
  let sqT := Real.sqrt (T : ℝ)
  let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
  let LφZ := 2 * Lφ1
  let Lφ2 := 6 / (sqd * ((1 - R_W) ^ 2 + ε))
  let L_pZ := 4 * sqd * M_B
  let L_pB := 2 * (d : ℝ)
  let L_AZ := 1 + 4 * (d : ℝ) * M_B
  let L_AB := 2 * (d : ℝ) * sqd
  let γ_fwd := R_W * L_AZ * LφZ
  let C_fwd := Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB)
  let Kg := sqT + 2 * (d : ℝ) * M_B * (1 + sqT)
  let γ_bk := Lφ1 * Kg * R_W
  let R_δ := Real.exp γ_bk * R_r
  let K_gB := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pB +
              2 * sqT * M_B * sqd * L_AB + 4 * sqT * (d : ℝ)
  let K_gZ := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pZ +
              2 * sqT * M_B * sqd * (1 + L_AZ) + 4 * sqT * sqd * M_B
  let C_δ := Real.exp γ_bk * (sqT * C_fwd +
    Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) +
    (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd)
  let a_W := 0
  let b_W := sqT * R_δ * L_AB
  let c_W := sqT * sqd * C_δ + sqT * R_δ * L_AZ * LφZ * C_fwd
  let a_B := 2 * (d : ℝ) * sqd * sqT * R_δ
  let b_B := 2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd + L_pB)
  let c_B := 2 * (d : ℝ) * sqd * sqT * R_W * C_δ +
             sqT * (d : ℝ) * R_W * R_δ * (1 + L_AZ) * LφZ * C_fwd +
             2 * (d : ℝ) * sqd * sqT * R_W * R_δ * L_pZ * LφZ * C_fwd +
             4 * (d : ℝ) * sqT * R_W * R_δ * LφZ * C_fwd
  2 * (a_W + b_W + c_W + a_B + b_B + c_B) + 1

lemma smoothConst0_pos (T d : ℕ) {ε R_W M_B R_r : ℝ}
    (hε : 0 < ε) (hRW : 0 ≤ R_W) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r) :
    0 < smoothConst0 T d ε R_W M_B R_r := by
  unfold smoothConst0; dsimp only; positivity

set_option maxHeartbeats 800000 in
/-- Single-layer difference bound for `attnAdjG`. -/
lemma attnAdjG_sub_le {T d : ℕ} (hT : 0 < T) (hd : 0 < d) {M_B R_W R_δ : ℝ}
    (hMB : 0 ≤ M_B) (hRW : 0 ≤ R_W) (hRδ : 0 ≤ R_δ)
    (B B' W W' : Matrix (Fin d) (Fin d) ℝ) (Z Z' δ δ' : Fin T → Euc d)
    (hB : frobNorm B ≤ M_B) (hB' : frobNorm B' ≤ M_B)
    (hW : frobNorm W ≤ R_W) (hW' : frobNorm W' ≤ R_W)
    (hZ : tokMax hT Z ≤ Real.sqrt (d : ℝ)) (hZ' : tokMax hT Z' ≤ Real.sqrt (d : ℝ))
    (hδ : Real.sqrt (tokNormSq δ) ≤ R_δ) (hδ' : Real.sqrt (tokNormSq δ') ≤ R_δ) :
    let sqd := Real.sqrt (d : ℝ)
    let sqT := Real.sqrt (T : ℝ)
    let L_pZ := 4 * sqd * M_B
    let L_pB := 2 * (d : ℝ)
    let L_AZ := 1 + 4 * (d : ℝ) * M_B
    let L_AB := 2 * (d : ℝ) * sqd
    let Kg := sqT + 2 * (d : ℝ) * M_B * (1 + sqT)
    let K_gB := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pB +
                2 * sqT * M_B * sqd * L_AB + 4 * sqT * (d : ℝ)
    let K_gZ := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pZ +
                2 * sqT * M_B * sqd * (1 + L_AZ) + 4 * sqT * sqd * M_B
    Real.sqrt (tokNormSq (fun k => attnAdjG B' W' Z' δ' k - attnAdjG B W Z δ k)) ≤
      Kg * R_W * Real.sqrt (tokNormSq (fun i => δ' i - δ i)) +
      Kg * R_δ * frobNorm (W' - W) +
      R_W * R_δ * (K_gB * frobNorm (B' - B) + K_gZ * tokMax hT (fun j => Z' j - Z j)) := by
  intro sqd sqT L_pZ L_pB L_AZ L_AB Kg K_gB K_gZ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqT_ge : 1 ≤ sqT := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have h := Real.sqrt_le_sqrt this; rwa [Real.sqrt_one] at h
  have hsqd_sq : sqd * sqd = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  let p := attnProb B Z; let p' := attnProb B' Z'
  let zb := attnAvg B Z; let zb' := attnAvg B' Z'
  let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
  let c' : Fin T → Euc d := fun i => matCLM W'ᵀ (δ' i)
  let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (c i) (Z j - zb i)
  let w' : Fin T → Fin T → ℝ := fun i j => p' i j * inner ℝ (c' i) (Z' j - zb' i)
  set dB := frobNorm (B' - B)
  set dW := frobNorm (W' - W)
  set dZ := tokMax hT (fun j => Z' j - Z j)
  set dδ := Real.sqrt (tokNormSq (fun i => δ' i - δ i))
  set δp := L_pB * dB + L_pZ * dZ
  set δzb := L_AB * dB + L_AZ * dZ
  have hdB_nn : 0 ≤ dB := M31.frobNorm_nonneg _
  have hdW_nn : 0 ≤ dW := M31.frobNorm_nonneg _
  have hdZ_nn : 0 ≤ dZ := tokMax_nonneg hT _
  have hdδ_nn : 0 ≤ dδ := Real.sqrt_nonneg _
  have hδp_nn : 0 ≤ δp := by dsimp only [δp, L_pB, L_pZ]; positivity
  have hδzb_nn : 0 ≤ δzb := by dsimp only [δzb, L_AB, L_AZ]; positivity
  have hdp_row : ∀ i : Fin T, ∑ j : Fin T, |p' i j - p i j| ≤ δp := fun i =>
    attnProb_l1_sub_le hT hd hMB B B' Z Z' hB hZ hZ' i
  have hdp_col : ∀ k : Fin T, ∑ i : Fin T, |p' i k - p i k| ≤ (T : ℝ) * δp := fun k => by
    calc ∑ i : Fin T, |p' i k - p i k|
        ≤ ∑ i : Fin T, ∑ j : Fin T, |p' i j - p i j| :=
          Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => |p' i j - p i j|)
            (fun j _ => abs_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ _i : Fin T, δp := Finset.sum_le_sum fun i _ => hdp_row i
      _ = (T : ℝ) * δp := by simp
  have hp'_col : ∀ k : Fin T, ∑ i : Fin T, |p' i k| ≤ (T : ℝ) := fun k => by
    have heq : ∑ i : Fin T, |p' i k| = ∑ i : Fin T, p' i k :=
      Finset.sum_congr rfl fun i _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq]; exact (col_sum_le_colMaxProb hT B' Z' k).trans (colMaxProb_le_T hT B' Z')
  have hp'_row : ∀ i : Fin T, ∑ k : Fin T, |p' i k| ≤ 1 := fun i => by
    have heq : ∑ k : Fin T, |p' i k| = ∑ k : Fin T, p' i k :=
      Finset.sum_congr rfl fun k _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq, attnProb_sum_one hT]
  have hp_col : ∀ k : Fin T, ∑ i : Fin T, |p i k| ≤ (T : ℝ) := fun k => by
    have heq : ∑ i : Fin T, |p i k| = ∑ i : Fin T, p i k :=
      Finset.sum_congr rfl fun i _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq]; exact (col_sum_le_colMaxProb hT B Z k).trans (colMaxProb_le_T hT B Z)
  have hp_row : ∀ i : Fin T, ∑ k : Fin T, |p i k| ≤ 1 := fun i => by
    have heq : ∑ k : Fin T, |p i k| = ∑ k : Fin T, p i k :=
      Finset.sum_congr rfl fun k _ => abs_of_pos (attnProb_pos hT _ _ _ _)
    rw [heq, attnProb_sum_one hT]
  have hdzb : ∀ i : Fin T, ‖zb' i - zb i‖ ≤ δzb := fun i => by
    have h1 := norm_attnAvg_sub_B_le hT hd B B' Z' hZ' i
    have h2 := attnAvg_tokMax_lip hT B Z Z' (Real.sqrt_nonneg _) hZ hZ' i
    rw [Real.sq_sqrt hd_pos.le] at h2
    have h2' : ‖attnAvg B Z' i - attnAvg B Z i‖ ≤ L_AZ * dZ :=
      h2.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [L_AZ]; nlinarith [hB, hd_pos]) hdZ_nn)
    have htri := norm_add_le (attnAvg B' Z' i - attnAvg B Z' i) (attnAvg B Z' i - attnAvg B Z i)
    rw [sub_add_sub_cancel] at htri
    dsimp only [δzb, L_AB]; linarith
  have hc_le : Real.sqrt (tokNormSq c) ≤ R_W * R_δ :=
    (sqrt_tokNormSq_le_of_norm_le c δ hRW fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
          (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left hδ hRW)
  have hdc_le : Real.sqrt (tokNormSq (fun i => c' i - c i)) ≤ R_W * dδ + R_δ * dW := by
    have hsp : (fun i => c' i - c i) =
        fun i => matCLM Wᵀ (δ' i - δ i) + matCLM (W' - W)ᵀ (δ' i) := by
      funext i; dsimp only [c, c']
      rw [Matrix.transpose_sub, matCLM_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [hsp]
    have h1 := sqrt_tokNormSq_le_of_norm_le (fun i => matCLM Wᵀ (δ' i - δ i)) (fun i => δ' i - δ i) hRW fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
          (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))
    have h2 := (sqrt_tokNormSq_le_of_norm_le (fun i => matCLM (W' - W)ᵀ (δ' i)) δ' hdW_nn fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm _).trans_eq (frobNorm_transpose _))
          (norm_nonneg _))).trans (mul_le_mul_of_nonneg_left hδ' hdW_nn)
    linarith [sqrt_tokNormSq_add_le (fun i => matCLM Wᵀ (δ' i - δ i)) (fun i => matCLM (W' - W)ᵀ (δ' i))]
  -- Bound Term 1: `u' - u`
  have hU_le : Real.sqrt (tokNormSq (fun k => (∑ i : Fin T, p' i k • c' i) - ∑ i : Fin T, p i k • c i)) ≤
      sqT * (Real.sqrt (tokNormSq (fun i => c' i - c i)) + δp * Real.sqrt (tokNormSq c)) := by
    have hsp : (fun k => (∑ i : Fin T, p' i k • c' i) - ∑ i : Fin T, p i k • c i) =
        fun k => (∑ i : Fin T, p' i k • (c' i - c i)) + ∑ i : Fin T, (p' i k - p i k) • c i := by
      funext k; simp_rw [smul_sub, sub_smul, Finset.sum_sub_distrib]; abel
    rw [hsp]
    have h1 := sqrt_tokNormSq_matVec_le p' (fun i => c' i - c i) (Nat.cast_nonneg T) zero_le_one hp'_col hp'_row
    have h2 := sqrt_tokNormSq_matVec_le (fun i k => p' i k - p i k) c (by positivity) hδp_nn hdp_col hdp_row
    rw [mul_one] at h1
    have hsq_p : Real.sqrt ((T : ℝ) * δp * δp) = sqT * δp := by
      rw [show (T : ℝ) * δp * δp = (T : ℝ) * δp ^ 2 by ring,
        Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hδp_nn]
    rw [hsq_p] at h2
    linarith [sqrt_tokNormSq_add_le (fun k => ∑ i : Fin T, p' i k • (c' i - c i))
      (fun k => ∑ i : Fin T, (p' i k - p i k) • c i)]
  -- Common bounds on `Z - zb`, `w' - w`, `B' Z' - B Z`, `B'ᵀ Z' - Bᵀ Z`
  have hZzb_le : ∀ i j : Fin T, ‖Z j - zb i‖ ≤ 2 * sqd := fun i j =>
    (norm_sub_le _ _).trans (by linarith [(norm_le_tokMax hT Z j).trans hZ, norm_attnAvg_le_of_tokMax hT B Z hZ i])
  have hZzb'_le : ∀ i j : Fin T, ‖Z' j - zb' i‖ ≤ 2 * sqd := fun i j =>
    (norm_sub_le _ _).trans (by linarith [(norm_le_tokMax hT Z' j).trans hZ', norm_attnAvg_le_of_tokMax hT B' Z' hZ' i])
  have hBZ_le : ∀ j : Fin T, ‖matCLM B (Z j)‖ ≤ M_B * sqd := fun j =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((matCLM_opNorm_le_frobNorm B).trans hB) ((norm_le_tokMax hT Z j).trans hZ)
        (norm_nonneg _) hMB)
  have hBZ'_le : ∀ j : Fin T, ‖matCLM B' (Z' j)‖ ≤ M_B * sqd := fun j =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((matCLM_opNorm_le_frobNorm B').trans hB') ((norm_le_tokMax hT Z' j).trans hZ')
        (norm_nonneg _) hMB)
  have hBtZ'_le : ∀ i : Fin T, ‖matCLM B'ᵀ (Z' i)‖ ≤ M_B * sqd := fun i =>
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((matCLM_opNorm_le_frobNorm B'ᵀ).trans (by rw [frobNorm_transpose]; exact hB'))
        ((norm_le_tokMax hT Z' i).trans hZ') (norm_nonneg _) hMB)
  have hdBZ_le : ∀ j : Fin T, ‖matCLM B' (Z' j) - matCLM B (Z j)‖ ≤ sqd * dB + M_B * dZ := fun j => by
    have hsp : matCLM B' (Z' j) - matCLM B (Z j) =
        matCLM (B' - B) (Z' j) + matCLM B (Z' j - Z j) := by
      rw [matCLM_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [hsp]
    have h1 : ‖matCLM (B' - B) (Z' j)‖ ≤ sqd * dB :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul (matCLM_opNorm_le_frobNorm _) ((norm_le_tokMax hT Z' j).trans hZ')
          (norm_nonneg _) hdB_nn).trans_eq (by ring))
    have h2 : ‖matCLM B (Z' j - Z j)‖ ≤ M_B * dZ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((matCLM_opNorm_le_frobNorm B).trans hB)
          (norm_le_tokMax hT (fun r => Z' r - Z r) j) (norm_nonneg _) hMB)
    linarith [norm_add_le (matCLM (B' - B) (Z' j)) (matCLM B (Z' j - Z j))]
  have hdBtZ_le : ∀ i : Fin T, ‖matCLM B'ᵀ (Z' i) - matCLM Bᵀ (Z i)‖ ≤ sqd * dB + M_B * dZ := fun i => by
    have hsp : matCLM B'ᵀ (Z' i) - matCLM Bᵀ (Z i) =
        matCLM (B' - B)ᵀ (Z' i) + matCLM Bᵀ (Z' i - Z i) := by
      rw [Matrix.transpose_sub, matCLM_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
    rw [hsp]
    have h1 : ‖matCLM (B' - B)ᵀ (Z' i)‖ ≤ sqd * dB :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans_eq (frobNorm_transpose _))
          ((norm_le_tokMax hT Z' i).trans hZ') (norm_nonneg _) hdB_nn).trans_eq (by ring))
    have h2 : ‖matCLM Bᵀ (Z' i - Z i)‖ ≤ M_B * dZ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul ((matCLM_opNorm_le_frobNorm Bᵀ).trans (by rw [frobNorm_transpose]; exact hB))
          (norm_le_tokMax hT (fun r => Z' r - Z r) i) (norm_nonneg _) hMB)
    linarith [norm_add_le (matCLM (B' - B)ᵀ (Z' i)) (matCLM Bᵀ (Z' i - Z i))]
  have hterm_pt : ∀ (v v' : Fin T → Euc d) (i j : Fin T),
      ‖v' j‖ ≤ M_B * sqd →
      ‖v' j - v j‖ ≤ sqd * dB + M_B * dZ →
      ‖w' i j • v' j - w i j • v j‖ ≤
        p' i j * (2 * (d : ℝ) * M_B * ‖c' i - c i‖) +
        p' i j * (M_B * sqd * (dZ + δzb) * ‖c i‖) +
        |p' i j - p i j| * (2 * (d : ℝ) * M_B * ‖c i‖) +
        p i j * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c i‖) := fun v v' i j hv'_bd hdv_bd => by
    have hds : |inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i)| ≤
        2 * sqd * ‖c' i - c i‖ + (dZ + δzb) * ‖c i‖ := by
      have hsp : inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i) =
          inner ℝ (c' i - c i) (Z' j - zb' i) + inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i)) := by
        rw [inner_sub_left, inner_sub_right]; simp only [inner_sub_right]; ring
      rw [hsp]
      have h1 : |inner ℝ (c' i - c i) (Z' j - zb' i)| ≤ 2 * sqd * ‖c' i - c i‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hZzb'_le i j) (norm_nonneg _)).trans_eq (by ring))
      have h2 : |inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i))| ≤ (dZ + δzb) * ‖c i‖ :=
        (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left
            ((norm_sub_le _ _).trans (add_le_add (norm_le_tokMax hT (fun r => Z' r - Z r) j) (hdzb i)))
            (norm_nonneg _)).trans_eq (by ring))
      linarith [abs_add_le (inner ℝ (c' i - c i) (Z' j - zb' i))
        (inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i)))]
    have hsp : w' i j • v' j - w i j • v j =
        (p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) • v' j +
        ((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • v' j +
        w i j • (v' j - v j) := by
      dsimp only [w, w']; simp only [mul_sub, sub_mul, sub_smul, smul_sub]; abel
    rw [hsp]
    have hA : ‖(p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) • v' j‖ ≤
        p' i j * (2 * (d : ℝ) * M_B * ‖c' i - c i‖) + p' i j * (M_B * sqd * (dZ + δzb) * ‖c i‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _)]
      calc p' i j * |inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i)| * ‖v' j‖
          ≤ p' i j * (2 * sqd * ‖c' i - c i‖ + (dZ + δzb) * ‖c i‖) * (M_B * sqd) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hds (attnProb_pos hT _ _ _ _).le) hv'_bd (norm_nonneg _)
              (mul_nonneg (attnProb_pos hT _ _ _ _).le
                (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _))
                  (mul_nonneg (add_nonneg hdZ_nn hδzb_nn) (norm_nonneg _))))
        _ = p' i j * (2 * (sqd * sqd) * M_B * ‖c' i - c i‖) +
            p' i j * (M_B * sqd * (dZ + δzb) * ‖c i‖) := by ring
        _ = _ := by rw [hsqd_sq]
    have hB1 : ‖((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • v' j‖ ≤
        |p' i j - p i j| * (2 * (d : ℝ) * M_B * ‖c i‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hin : |inner ℝ (c i) (Z j - zb i)| ≤ 2 * sqd * ‖c i‖ :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hZzb_le i j) (norm_nonneg _)).trans_eq (by ring))
      calc |p' i j - p i j| * |inner ℝ (c i) (Z j - zb i)| * ‖v' j‖
          ≤ |p' i j - p i j| * (2 * sqd * ‖c i‖) * (M_B * sqd) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hin (abs_nonneg _)) hv'_bd (norm_nonneg _) (by positivity)
        _ = |p' i j - p i j| * (2 * (sqd * sqd) * M_B * ‖c i‖) := by ring
        _ = _ := by rw [hsqd_sq]
    have hC1 : ‖w i j • (v' j - v j)‖ ≤ p i j * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c i‖) := by
      rw [norm_smul, Real.norm_eq_abs]; dsimp only [w]
      rw [abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _)]
      have hin : |inner ℝ (c i) (Z j - zb i)| ≤ 2 * sqd * ‖c i‖ :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hZzb_le i j) (norm_nonneg _)).trans_eq (by ring))
      calc p i j * |inner ℝ (c i) (Z j - zb i)| * ‖v' j - v j‖
          ≤ p i j * (2 * sqd * ‖c i‖) * (sqd * dB + M_B * dZ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hin (attnProb_pos hT _ _ _ _).le) hdv_bd (norm_nonneg _)
              (mul_nonneg (attnProb_pos hT _ _ _ _).le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)))
        _ = _ := by ring
    have ht1 := norm_add_le
      ((p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) • v' j +
        ((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • v' j) (w i j • (v' j - v j))
    have ht2 := norm_add_le
      ((p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) • v' j)
      (((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • v' j)
    linarith
  have hsqrt_scale : ∀ (α : ℝ) (f : Fin T → ℝ), 0 ≤ α →
      Real.sqrt (∑ i : Fin T, (α * f i) ^ 2) = α * Real.sqrt (∑ i : Fin T, f i ^ 2) := fun α f hα => by
    have heq : ∑ i : Fin T, (α * f i) ^ 2 = α ^ 2 * ∑ i : Fin T, f i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα]
  -- Bound Term 2: `v' - v`
  have hV_le : Real.sqrt (tokNormSq (fun k =>
      (∑ j : Fin T, w' k j • matCLM B' (Z' j)) - ∑ j : Fin T, w k j • matCLM B (Z j))) ≤
      2 * (d : ℝ) * M_B * Real.sqrt (tokNormSq (fun i => c' i - c i)) +
      (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) + 2 * sqd * (sqd * dB + M_B * dZ)) *
        Real.sqrt (tokNormSq c) := by
    have hpt : ∀ k : Fin T,
        ‖(∑ j : Fin T, w' k j • matCLM B' (Z' j)) - ∑ j : Fin T, w k j • matCLM B (Z j)‖ ≤
          2 * (d : ℝ) * M_B * ‖c' k - c k‖ +
          (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) + 2 * sqd * (sqd * dB + M_B * dZ)) * ‖c k‖ := by
      intro k; rw [← Finset.sum_sub_distrib]
      calc ‖∑ j : Fin T, (w' k j • matCLM B' (Z' j) - w k j • matCLM B (Z j))‖
          ≤ ∑ j : Fin T, ‖w' k j • matCLM B' (Z' j) - w k j • matCLM B (Z j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin T, (p' k j * (2 * (d : ℝ) * M_B * ‖c' k - c k‖) +
              p' k j * (M_B * sqd * (dZ + δzb) * ‖c k‖) +
              |p' k j - p k j| * (2 * (d : ℝ) * M_B * ‖c k‖) +
              p k j * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c k‖)) :=
            Finset.sum_le_sum fun j _ =>
              hterm_pt (fun r => matCLM B (Z r)) (fun r => matCLM B' (Z' r)) k j (hBZ'_le j) (hdBZ_le j)
        _ = (∑ j : Fin T, p' k j) * (2 * (d : ℝ) * M_B * ‖c' k - c k‖) +
            (∑ j : Fin T, p' k j) * (M_B * sqd * (dZ + δzb) * ‖c k‖) +
            (∑ j : Fin T, |p' k j - p k j|) * (2 * (d : ℝ) * M_B * ‖c k‖) +
            (∑ j : Fin T, p k j) * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c k‖) := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ 1 * (2 * (d : ℝ) * M_B * ‖c' k - c k‖) +
            1 * (M_B * sqd * (dZ + δzb) * ‖c k‖) +
            δp * (2 * (d : ℝ) * M_B * ‖c k‖) +
            1 * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c k‖) := by
            rw [attnProb_sum_one hT, attnProb_sum_one hT]
            have h := mul_le_mul_of_nonneg_right (hdp_row k) (by positivity : 0 ≤ 2 * (d : ℝ) * M_B * ‖c k‖)
            linarith
        _ = _ := by ring
    let f1 : Fin T → ℝ := fun k => 2 * (d : ℝ) * M_B * ‖c' k - c k‖
    let f2 : Fin T → ℝ := fun k =>
      (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) + 2 * sqd * (sqd * dB + M_B * dZ)) * ‖c k‖
    have hsq : tokNormSq (fun k => (∑ j : Fin T, w' k j • matCLM B' (Z' j)) - ∑ j : Fin T, w k j • matCLM B (Z j)) ≤
        (Real.sqrt (∑ k : Fin T, f1 k ^ 2) + Real.sqrt (∑ k : Fin T, f2 k ^ 2)) ^ 2 := by
      have h1 : tokNormSq _ ≤ ∑ k : Fin T, (f1 k + f2 k) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T)) f1 f2
      have hcross : ∑ k : Fin T, f1 k * f2 k ≤
          Real.sqrt (∑ k : Fin T, f1 k ^ 2) * Real.sqrt (∑ k : Fin T, f2 k ^ 2) := by
        have hsr := Real.sqrt_le_sqrt hcs
        rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (by dsimp only [f1]; positivity) (by dsimp only [f2]; positivity)),
          Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsr
        exact hsr
      have hexp : ∑ k : Fin T, (f1 k + f2 k) ^ 2 =
          (∑ k : Fin T, f1 k ^ 2) + 2 * (∑ k : Fin T, f1 k * f2 k) + ∑ k : Fin T, f2 k ^ 2 := by
        calc ∑ k : Fin T, (f1 k + f2 k) ^ 2
            = ∑ k : Fin T, (f1 k ^ 2 + 2 * (f1 k * f2 k) + f2 k ^ 2) := Finset.sum_congr rfl fun k _ => by ring
          _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum]
      have hs1 : Real.sqrt (∑ k : Fin T, f1 k ^ 2) ^ 2 = ∑ k : Fin T, f1 k ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (f1 k))
      have hs2 : Real.sqrt (∑ k : Fin T, f2 k ^ 2) ^ 2 = ∑ k : Fin T, f2 k ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg (f2 k))
      nlinarith
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at hsr
    have hf1_eq : Real.sqrt (∑ k : Fin T, f1 k ^ 2) = 2 * (d : ℝ) * M_B * Real.sqrt (tokNormSq (fun i => c' i - c i)) :=
      hsqrt_scale _ _ (by positivity)
    have hf2_eq : Real.sqrt (∑ k : Fin T, f2 k ^ 2) =
        (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) + 2 * sqd * (sqd * dB + M_B * dZ)) * Real.sqrt (tokNormSq c) :=
      hsqrt_scale _ _ (by positivity)
    rwa [hf1_eq, hf2_eq] at hsr
  -- Bound Term 3: `q' - q` (via Schur test)
  have hQ_le : Real.sqrt (tokNormSq (fun k =>
      (∑ i : Fin T, w' i k • matCLM B'ᵀ (Z' i)) - ∑ i : Fin T, w i k • matCLM Bᵀ (Z i))) ≤
      sqT * (2 * (d : ℝ) * M_B * Real.sqrt (tokNormSq (fun i => c' i - c i)) +
        (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) + 2 * sqd * (sqd * dB + M_B * dZ)) *
          Real.sqrt (tokNormSq c)) := by
    have _hpiece : ∀ (M : Fin T → Fin T → ℝ) (a : Fin T → ℝ) (A B' : ℝ),
        (∀ i, 0 ≤ a i) → 0 ≤ A → 0 ≤ B' →
        (∀ k, ∑ i, |M i k| ≤ A) → (∀ i, ∑ k, |M i k| ≤ B') →
        ∀ (u : Fin T → Euc d), (∀ k, ‖u k‖ ≤ ∑ i, |M i k| * a i) →
        Real.sqrt (tokNormSq u) ≤ Real.sqrt (A * B') * Real.sqrt (∑ i, a i ^ 2) :=
      fun M a A B' ha hA hB' hc hr u hu => sqrt_tokNormSq_of_le_matVec u M a ha hA hB' hc hr hu
    have hsq_sum : tokNormSq (fun k =>
        (∑ i : Fin T, w' i k • matCLM B'ᵀ (Z' i)) - ∑ i : Fin T, w i k • matCLM Bᵀ (Z i)) ≤
        (∑ k : Fin T, (2 * (d : ℝ) * M_B * ∑ i : Fin T, p' i k * ‖c' i - c i‖ +
          M_B * sqd * (dZ + δzb) * ∑ i : Fin T, p' i k * ‖c i‖ +
          2 * (d : ℝ) * M_B * ∑ i : Fin T, |p' i k - p i k| * ‖c i‖ +
          2 * sqd * (sqd * dB + M_B * dZ) * ∑ i : Fin T, p i k * ‖c i‖) ^ 2) := by
      refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      dsimp only
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ i : Fin T, (w' i k • matCLM B'ᵀ (Z' i) - w i k • matCLM Bᵀ (Z i))‖
          ≤ ∑ i : Fin T, ‖w' i k • matCLM B'ᵀ (Z' i) - w i k • matCLM Bᵀ (Z i)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin T, (p' i k * (2 * (d : ℝ) * M_B * ‖c' i - c i‖) +
              p' i k * (M_B * sqd * (dZ + δzb) * ‖c i‖) +
              |p' i k - p i k| * (2 * (d : ℝ) * M_B * ‖c i‖) +
              p i k * (2 * sqd * (sqd * dB + M_B * dZ) * ‖c i‖)) :=
            Finset.sum_le_sum fun i _ => by
              have h := hterm_pt (fun _ => matCLM Bᵀ (Z i)) (fun _ => matCLM B'ᵀ (Z' i)) i k
                (hBtZ'_le i) (hdBtZ_le i)
              exact h
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
            refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
              (Finset.sum_congr rfl fun i _ => by ring)
              (Finset.sum_congr rfl fun i _ => by ring))
              (Finset.sum_congr rfl fun i _ => by ring))
              (Finset.sum_congr rfl fun i _ => by ring)
    let g1 : Fin T → ℝ := fun k => 2 * (d : ℝ) * M_B * ∑ i, p' i k * ‖c' i - c i‖
    let g2 : Fin T → ℝ := fun k => M_B * sqd * (dZ + δzb) * ∑ i, p' i k * ‖c i‖
    let g3 : Fin T → ℝ := fun k => 2 * (d : ℝ) * M_B * ∑ i, |p' i k - p i k| * ‖c i‖
    let g4 : Fin T → ℝ := fun k => 2 * sqd * (sqd * dB + M_B * dZ) * ∑ i, p i k * ‖c i‖
    have htri4 : ∀ (x1 x2 x3 x4 : Fin T → ℝ), (∀ k, 0 ≤ x1 k) → (∀ k, 0 ≤ x2 k) →
        (∀ k, 0 ≤ x3 k) → (∀ k, 0 ≤ x4 k) →
        Real.sqrt (∑ k, (x1 k + x2 k + x3 k + x4 k) ^ 2) ≤
          Real.sqrt (∑ k, x1 k ^ 2) + Real.sqrt (∑ k, x2 k ^ 2) +
          Real.sqrt (∑ k, x3 k ^ 2) + Real.sqrt (∑ k, x4 k ^ 2) := by
      intro x1 x2 x3 x4 h1 h2 h3 h4
      have p1 := sqrt_sum_add_le' (fun k => x1 k + x2 k + x3 k) x4 (fun k => by linarith [h1 k, h2 k, h3 k]) h4
      have p2 := sqrt_sum_add_le' (fun k => x1 k + x2 k) x3 (fun k => by linarith [h1 k, h2 k]) h3
      have p3 := sqrt_sum_add_le' x1 x2 h1 h2
      linarith
    have hscalar_schur : ∀ (M : Fin T → Fin T → ℝ) (a : Fin T → ℝ) (A B' : ℝ),
        (∀ i, 0 ≤ a i) → 0 ≤ A → 0 ≤ B' →
        (∀ k, ∑ i, |M i k| ≤ A) → (∀ i, ∑ k, |M i k| ≤ B') →
        Real.sqrt (∑ k, (∑ i, |M i k| * a i) ^ 2) ≤ Real.sqrt (A * B') * Real.sqrt (∑ i, a i ^ 2) :=
      fun M a _A _B' ha hA hB' hc hr => sqrt_sum_scalar_schur_le M a ha hA hB' hc hr
    have hg1 : Real.sqrt (∑ k, g1 k ^ 2) ≤ 2 * (d : ℝ) * M_B * sqT * Real.sqrt (tokNormSq (fun i => c' i - c i)) := by
      dsimp only [g1]; rw [hsqrt_scale _ _ (by positivity)]
      have heq : ∀ k, (∑ i, p' i k * ‖c' i - c i‖) = ∑ i, |p' i k| * ‖c' i - c i‖ :=
        fun k => Finset.sum_congr rfl fun i _ => by rw [abs_of_pos (attnProb_pos hT _ _ _ _)]
      simp_rw [heq]
      have h := hscalar_schur p' (fun i => ‖c' i - c i‖) (T : ℝ) 1 (fun _ => norm_nonneg _)
        (Nat.cast_nonneg T) zero_le_one hp'_col hp'_row
      rw [mul_one] at h
      have hrt : Real.sqrt (∑ i : Fin T, ‖c' i - c i‖ ^ 2) = Real.sqrt (tokNormSq (fun i => c' i - c i)) := rfl
      rw [hrt] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [sqT]; ring)
    have hg2 : Real.sqrt (∑ k, g2 k ^ 2) ≤ M_B * sqd * (dZ + δzb) * sqT * Real.sqrt (tokNormSq c) := by
      dsimp only [g2]; rw [hsqrt_scale _ _ (by positivity)]
      have heq : ∀ k, (∑ i, p' i k * ‖c i‖) = ∑ i, |p' i k| * ‖c i‖ :=
        fun k => Finset.sum_congr rfl fun i _ => by rw [abs_of_pos (attnProb_pos hT _ _ _ _)]
      simp_rw [heq]
      have h := hscalar_schur p' (fun i => ‖c i‖) (T : ℝ) 1 (fun _ => norm_nonneg _)
        (Nat.cast_nonneg T) zero_le_one hp'_col hp'_row
      rw [mul_one] at h
      have hrt : Real.sqrt (∑ i : Fin T, ‖c i‖ ^ 2) = Real.sqrt (tokNormSq c) := rfl
      rw [hrt] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [sqT]; ring)
    have hg3 : Real.sqrt (∑ k, g3 k ^ 2) ≤ 2 * (d : ℝ) * M_B * δp * sqT * Real.sqrt (tokNormSq c) := by
      dsimp only [g3]; rw [hsqrt_scale _ _ (by positivity)]
      have h := hscalar_schur (fun i k => p' i k - p i k) (fun i => ‖c i‖) ((T : ℝ) * δp) δp
        (fun _ => norm_nonneg _) (by positivity) hδp_nn hdp_col hdp_row
      have hsq_p : Real.sqrt ((T : ℝ) * δp * δp) = sqT * δp := by
        rw [show (T : ℝ) * δp * δp = (T : ℝ) * δp ^ 2 by ring,
          Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq hδp_nn]
      rw [hsq_p] at h
      have hrt : Real.sqrt (∑ i : Fin T, ‖c i‖ ^ 2) = Real.sqrt (tokNormSq c) := rfl
      rw [hrt] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    have hg4 : Real.sqrt (∑ k, g4 k ^ 2) ≤ 2 * sqd * (sqd * dB + M_B * dZ) * sqT * Real.sqrt (tokNormSq c) := by
      dsimp only [g4]; rw [hsqrt_scale _ _ (by positivity)]
      have heq : ∀ k, (∑ i, p i k * ‖c i‖) = ∑ i, |p i k| * ‖c i‖ :=
        fun k => Finset.sum_congr rfl fun i _ => by rw [abs_of_pos (attnProb_pos hT _ _ _ _)]
      simp_rw [heq]
      have h := hscalar_schur p (fun i => ‖c i‖) (T : ℝ) 1 (fun _ => norm_nonneg _)
        (Nat.cast_nonneg T) zero_le_one hp_col hp_row
      rw [mul_one] at h
      have hrt : Real.sqrt (∑ i : Fin T, ‖c i‖ ^ 2) = Real.sqrt (tokNormSq c) := rfl
      rw [hrt] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by dsimp only [sqT]; ring)
    have hnn1 : ∀ k, 0 ≤ g1 k := fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (attnProb_pos hT _ _ _ _).le (norm_nonneg _))
    have hnn2 : ∀ k, 0 ≤ g2 k := fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (attnProb_pos hT _ _ _ _).le (norm_nonneg _))
    have hnn3 : ∀ k, 0 ≤ g3 k := fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
    have hnn4 : ∀ k, 0 ≤ g4 k := fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i _ => mul_nonneg (attnProb_pos hT _ _ _ _).le (norm_nonneg _))
    have hsr := (Real.sqrt_le_sqrt hsq_sum).trans (htri4 g1 g2 g3 g4 hnn1 hnn2 hnn3 hnn4)
    linarith
  have hsp_G : (fun k => attnAdjG B' W' Z' δ' k - attnAdjG B W Z δ k) =
      fun k => ((∑ i : Fin T, p' i k • c' i) - ∑ i : Fin T, p i k • c i) +
        ((∑ j : Fin T, w' k j • matCLM B' (Z' j)) - ∑ j : Fin T, w k j • matCLM B (Z j)) +
        ((∑ i : Fin T, w' i k • matCLM B'ᵀ (Z' i)) - ∑ i : Fin T, w i k • matCLM Bᵀ (Z i)) := by
    funext k; dsimp only [attnAdjG]; abel
  rw [hsp_G]
  have htot := sqrt_tokNormSq_add_three_le
    (fun k => (∑ i : Fin T, p' i k • c' i) - ∑ i : Fin T, p i k • c i)
    (fun k => (∑ j : Fin T, w' k j • matCLM B' (Z' j)) - ∑ j : Fin T, w k j • matCLM B (Z j))
    (fun k => (∑ i : Fin T, w' i k • matCLM B'ᵀ (Z' i)) - ∑ i : Fin T, w i k • matCLM Bᵀ (Z i))
  have hcomb_c : Kg * Real.sqrt (tokNormSq (fun i => c' i - c i)) ≤
      Kg * R_W * dδ + Kg * R_δ * dW := by
    calc Kg * Real.sqrt (tokNormSq (fun i => c' i - c i))
        ≤ Kg * (R_W * dδ + R_δ * dW) := mul_le_mul_of_nonneg_left hdc_le (by dsimp only [Kg]; positivity)
      _ = _ := by ring
  have hcoeff : sqT * δp + (1 + sqT) * (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) +
      2 * sqd * (sqd * dB + M_B * dZ)) ≤ K_gB * dB + K_gZ * dZ := by
    dsimp only [δp, δzb, K_gB, K_gZ, L_pB, L_pZ, L_AB, L_AZ]
    have h12 : 1 + sqT ≤ 2 * sqT := by linarith
    have hpos1 : 0 ≤ 2 * (d : ℝ) * M_B * (2 * (d : ℝ) * dB + 4 * sqd * M_B * dZ) := by positivity
    have hpos2 : 0 ≤ M_B * sqd * (dZ + (2 * (d : ℝ) * sqd * dB + (1 + 4 * (d : ℝ) * M_B) * dZ)) := by positivity
    have hpos3 : 0 ≤ 2 * sqd * (sqd * dB + M_B * dZ) := by positivity
    have hmul12 := mul_le_mul_of_nonneg_right h12 (add_nonneg (add_nonneg hpos1 hpos2) hpos3)
    have hsq_rw : 2 * sqd * (sqd * dB + M_B * dZ) = 2 * (d : ℝ) * dB + 2 * sqd * M_B * dZ := by
      calc 2 * sqd * (sqd * dB + M_B * dZ)
          = 2 * (sqd * sqd) * dB + 2 * sqd * M_B * dZ := by ring
        _ = 2 * (d : ℝ) * dB + 2 * sqd * M_B * dZ := by rw [hsqd_sq]
    have hsq_rw2 : M_B * sqd * (2 * (d : ℝ) * sqd * dB) = 2 * (d : ℝ) ^ 2 * M_B * dB := by
      calc M_B * sqd * (2 * (d : ℝ) * sqd * dB)
          = 2 * (d : ℝ) * (sqd * sqd) * M_B * dB := by ring
        _ = 2 * (d : ℝ) * (d : ℝ) * M_B * dB := by rw [hsqd_sq]
        _ = 2 * (d : ℝ) ^ 2 * M_B * dB := by ring
    have hsq_rw3 : 2 * sqT * M_B * sqd * (2 * (d : ℝ) * sqd) = 4 * sqT * (d : ℝ) ^ 2 * M_B := by
      calc 2 * sqT * M_B * sqd * (2 * (d : ℝ) * sqd)
          = 4 * sqT * (d : ℝ) * (sqd * sqd) * M_B := by ring
        _ = 4 * sqT * (d : ℝ) * (d : ℝ) * M_B := by rw [hsqd_sq]
        _ = 4 * sqT * (d : ℝ) ^ 2 * M_B := by ring
    have hlhs_eq :
        sqT * (2 * (d : ℝ) * dB + 4 * sqd * M_B * dZ) +
        2 * sqT * (2 * (d : ℝ) * M_B * (2 * (d : ℝ) * dB + 4 * sqd * M_B * dZ) +
          M_B * sqd * (dZ + (2 * (d : ℝ) * sqd * dB + (1 + 4 * (d : ℝ) * M_B) * dZ)) +
          2 * sqd * (sqd * dB + M_B * dZ)) =
        (sqT * (6 * (d : ℝ) + 12 * (d : ℝ) ^ 2 * M_B)) * dB +
        (sqT * (12 * sqd * M_B + 24 * (d : ℝ) * sqd * M_B ^ 2)) * dZ := by
      rw [hsq_rw, mul_add (M_B * sqd) dZ, mul_add (M_B * sqd) (2 * (d : ℝ) * sqd * dB), hsq_rw2]; ring
    have hrhs_eq :
        (2 * sqT * (1 + 2 * (d : ℝ) * M_B) * (2 * (d : ℝ)) +
          2 * sqT * M_B * sqd * (2 * (d : ℝ) * sqd) + 4 * sqT * (d : ℝ)) * dB +
        (2 * sqT * (1 + 2 * (d : ℝ) * M_B) * (4 * sqd * M_B) +
          2 * sqT * M_B * sqd * (1 + (1 + 4 * (d : ℝ) * M_B)) + 4 * sqT * sqd * M_B) * dZ =
        (sqT * (8 * (d : ℝ) + 12 * (d : ℝ) ^ 2 * M_B)) * dB +
        (sqT * (16 * sqd * M_B + 24 * (d : ℝ) * sqd * M_B ^ 2)) * dZ := by
      rw [hsq_rw3]; ring
    have hgap1 : 0 ≤ 2 * sqT * (d : ℝ) * dB := by positivity
    have hgap2 : 0 ≤ 4 * sqT * sqd * M_B * dZ := by positivity
    linarith [hmul12, hlhs_eq, hrhs_eq, hgap1, hgap2]
  have hcomb_c0 : (sqT * δp + (1 + sqT) * (2 * (d : ℝ) * M_B * δp + M_B * sqd * (dZ + δzb) +
      2 * sqd * (sqd * dB + M_B * dZ))) * Real.sqrt (tokNormSq c) ≤
      R_W * R_δ * (K_gB * dB + K_gZ * dZ) := by
    calc _ ≤ (K_gB * dB + K_gZ * dZ) * (R_W * R_δ) :=
          mul_le_mul hcoeff hc_le (Real.sqrt_nonneg _) (by dsimp only [K_gB, K_gZ, L_pB, L_pZ, L_AB, L_AZ]; positivity)
      _ = _ := by ring
  have hkg_eq : sqT + 2 * (d : ℝ) * M_B + sqT * (2 * (d : ℝ) * M_B) = Kg := by dsimp only [Kg]; ring
  nlinarith

/-- Single-layer difference bounds for `layerGradW` and `layerGradB`. -/
lemma layerGrad_sub_le {T d L : ℕ} {ε M_B R_W R_δ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hMB : 0 ≤ M_B) (hRW : 0 ≤ R_W) (hRδ : 0 ≤ R_δ)
    (B B' W W' : Matrix (Fin d) (Fin d) ℝ) (X X' δ δ' : Fin T → Euc d)
    (hB : frobNorm B ≤ M_B) (hW : frobNorm W ≤ R_W)
    (hδ : Real.sqrt (tokNormSq δ) ≤ R_δ) (hδ' : Real.sqrt (tokNormSq δ') ≤ R_δ) :
    let sqd := Real.sqrt (d : ℝ)
    let sqT := Real.sqrt (T : ℝ)
    let L_pZ := 4 * sqd * M_B
    let L_pB := 2 * (d : ℝ)
    let L_AZ := 1 + 4 * (d : ℝ) * M_B
    let L_AB := 2 * (d : ℝ) * sqd
    let dZ := tokMax hT (fun j => rnSeq ε X' j - rnSeq ε X j)
    let dB := frobNorm (B' - B)
    let dW := frobNorm (W' - W)
    let dδ := Real.sqrt (tokNormSq (fun i => δ' i - δ i))
    frobNorm (layerGradW (L := L) ε B' W' X' δ' - layerGradW (L := L) ε B W X δ) ≤
      (1 / (L : ℝ)) * (sqT * sqd * dδ + sqT * R_δ * (L_AB * dB + L_AZ * dZ)) ∧
    frobNorm (layerGradB (L := L) ε B' W' X' δ' - layerGradB (L := L) ε B W X δ) ≤
      (1 / (L : ℝ)) * (2 * (d : ℝ) * sqd * sqT * R_δ * dW +
        2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd + L_pB) * dB +
        2 * (d : ℝ) * sqd * sqT * R_W * dδ +
        (sqT * (d : ℝ) * R_W * R_δ * (1 + L_AZ) +
          2 * (d : ℝ) * sqd * sqT * R_W * R_δ * L_pZ +
          4 * (d : ℝ) * sqT * R_W * R_δ) * dZ) := by
  intro sqd sqT L_pZ L_pB L_AZ L_AB dZ dB dW dδ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsqd_sq : sqd * sqd = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
  let Z := rnSeq ε X; let Z' := rnSeq ε X'
  let p := attnProb B Z; let p' := attnProb B' Z'
  let zb := attnAvg B Z; let zb' := attnAvg B' Z'
  have hZ : tokMax hT Z ≤ sqd := tokMax_rnSeq_le hT hd hε X
  have hZ' : tokMax hT Z' ≤ sqd := tokMax_rnSeq_le hT hd hε X'
  have hdZ_nn : 0 ≤ dZ := tokMax_nonneg hT _
  have hdB_nn : 0 ≤ dB := M31.frobNorm_nonneg _
  have hdW_nn : 0 ≤ dW := M31.frobNorm_nonneg _
  have hdzb : ∀ i : Fin T, ‖zb' i - zb i‖ ≤ L_AB * dB + L_AZ * dZ := fun i => by
    have h1 := norm_attnAvg_sub_B_le hT hd B B' Z' hZ' i
    have h2 := attnAvg_tokMax_lip hT B Z Z' (Real.sqrt_nonneg _) hZ hZ' i
    rw [Real.sq_sqrt hd_pos.le] at h2
    have h2' := h2.trans (mul_le_mul_of_nonneg_right
      (by show 1 + 4 * (d : ℝ) * frobNorm B ≤ L_AZ
          have : 4 * (d : ℝ) * frobNorm B ≤ 4 * (d : ℝ) * M_B := mul_le_mul_of_nonneg_left hB (by positivity)
          dsimp only [L_AZ]; linarith)
      hdZ_nn)
    have htri := norm_add_le (attnAvg B' Z' i - attnAvg B Z' i) (attnAvg B Z' i - attnAvg B Z i)
    rw [sub_add_sub_cancel] at htri
    dsimp only [L_AB] at h1 ⊢; linarith
  have hdp_row : ∀ i : Fin T, ∑ j : Fin T, |p' i j - p i j| ≤ L_pB * dB + L_pZ * dZ := fun i =>
    attnProb_l1_sub_le hT hd hMB B B' Z Z' hB hZ hZ' i
  constructor
  · unfold layerGradW
    rw [← smul_sub, frobNorm_smul, abs_of_pos (div_pos one_pos hL_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have heq : (∑ i : Fin T, outerVec (δ' i) (zb' i)) - ∑ i : Fin T, outerVec (δ i) (zb i) =
        ∑ i : Fin T, (outerVec (δ' i - δ i) (zb' i) + outerVec (δ i) (zb' i - zb i)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ext a b; simp [outerVec]; ring
    rw [heq]
    calc frobNorm _
        ≤ ∑ i : Fin T, (frobNorm (outerVec (δ' i - δ i) (zb' i)) +
            frobNorm (outerVec (δ i) (zb' i - zb i))) :=
          (frobNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => M31.frobNorm_add_le _ _)
      _ = ∑ i : Fin T, (‖δ' i - δ i‖ * ‖zb' i‖ + ‖δ i‖ * ‖zb' i - zb i‖) :=
          Finset.sum_congr rfl fun i _ => by rw [frobNorm_outerVec, frobNorm_outerVec]
      _ ≤ ∑ i : Fin T, (‖δ' i - δ i‖ * sqd + ‖δ i‖ * (L_AB * dB + L_AZ * dZ)) :=
          Finset.sum_le_sum fun i _ => add_le_add
            (mul_le_mul_of_nonneg_left (norm_attnAvg_le_of_tokMax hT B' Z' hZ' i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hdzb i) (norm_nonneg _))
      _ = tokL1 (fun i => δ' i - δ i) * sqd + tokL1 δ * (L_AB * dB + L_AZ * dZ) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; rfl
      _ ≤ (sqT * dδ) * sqd + (sqT * R_δ) * (L_AB * dB + L_AZ * dZ) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (tokL1_le_sqrt_T_mul _) (Real.sqrt_nonneg _))
            (mul_le_mul_of_nonneg_right
              ((tokL1_le_sqrt_T_mul δ).trans (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _)))
              (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)) hdB_nn)
                (mul_nonneg (by dsimp only [L_AZ]; positivity) hdZ_nn)))
      _ = _ := by ring
  · unfold layerGradB
    rw [← smul_sub, frobNorm_smul, abs_of_pos (div_pos one_pos hL_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
    let c' : Fin T → Euc d := fun i => matCLM W'ᵀ (δ' i)
    have hc_n : ∀ i : Fin T, ‖c i‖ ≤ R_W * ‖δ i‖ := fun i =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
          (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))
    have hdc_n : ∀ i : Fin T, ‖c' i - c i‖ ≤ R_W * ‖δ' i - δ i‖ + dW * ‖δ' i‖ := fun i => by
      have hsp : c' i - c i = matCLM Wᵀ (δ' i - δ i) + matCLM (W' - W)ᵀ (δ' i) := by
        dsimp only [c, c']; rw [Matrix.transpose_sub, matCLM_sub, ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [hsp]
      have h1 : ‖matCLM Wᵀ (δ' i - δ i)‖ ≤ R_W * ‖δ' i - δ i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm Wᵀ).trans
            (by rw [frobNorm_transpose]; exact hW)) (norm_nonneg _))
      have h2 : ‖matCLM (W' - W)ᵀ (δ' i)‖ ≤ dW * ‖δ' i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((matCLM_opNorm_le_frobNorm _).trans_eq (frobNorm_transpose _))
            (norm_nonneg _))
      linarith [norm_add_le (matCLM Wᵀ (δ' i - δ i)) (matCLM (W' - W)ᵀ (δ' i))]
    have hpt : ∀ i j : Fin T,
        frobNorm ((p' i j * inner ℝ (c' i) (Z' j - zb' i)) • outerVec (Z' i) (Z' j) -
          (p i j * inner ℝ (c i) (Z j - zb i)) • outerVec (Z i) (Z j)) ≤
        p' i j * (2 * (d : ℝ) * sqd * ‖c' i - c i‖ + (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖) +
        |p' i j - p i j| * (2 * (d : ℝ) * sqd * ‖c i‖) +
        p i j * (4 * (d : ℝ) * dZ * ‖c i‖) := fun i j => by
      have hsp : (p' i j * inner ℝ (c' i) (Z' j - zb' i)) • outerVec (Z' i) (Z' j) -
            (p i j * inner ℝ (c i) (Z j - zb i)) • outerVec (Z i) (Z j) =
          (p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) • outerVec (Z' i) (Z' j) +
          ((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • outerVec (Z' i) (Z' j) +
          (p i j * inner ℝ (c i) (Z j - zb i)) • (outerVec (Z' i - Z i) (Z' j) + outerVec (Z i) (Z' j - Z j)) := by
        ext a b; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerVec,
          Matrix.of_apply, PiLp.sub_apply]; ring
      rw [hsp]
      have hZZ' : ‖Z' i‖ * ‖Z' j‖ ≤ (d : ℝ) :=
        (mul_le_mul ((norm_le_tokMax hT Z' i).trans hZ') ((norm_le_tokMax hT Z' j).trans hZ')
          (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq hsqd_sq
      have hZzb_le : ‖Z j - zb i‖ ≤ 2 * sqd :=
        (norm_sub_le _ _).trans (by linarith [(norm_le_tokMax hT Z j).trans hZ, norm_attnAvg_le_of_tokMax hT B Z hZ i])
      have hZzb'_le : ‖Z' j - zb' i‖ ≤ 2 * sqd :=
        (norm_sub_le _ _).trans (by linarith [(norm_le_tokMax hT Z' j).trans hZ', norm_attnAvg_le_of_tokMax hT B' Z' hZ' i])
      have hds : |inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i)| ≤
          2 * sqd * ‖c' i - c i‖ + (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖ := by
        have hsp2 : inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i) =
            inner ℝ (c' i - c i) (Z' j - zb' i) + inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i)) := by
          rw [inner_sub_left, inner_sub_right]; simp only [inner_sub_right]; ring
        rw [hsp2]
        have h1 : |inner ℝ (c' i - c i) (Z' j - zb' i)| ≤ 2 * sqd * ‖c' i - c i‖ :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hZzb'_le (norm_nonneg _)).trans_eq (by ring))
        have h2 : |inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i))| ≤ (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖ :=
          (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left
              (by
                have hj : ‖Z' j - Z j‖ ≤ dZ := norm_le_tokMax hT (fun r => rnSeq ε X' r - rnSeq ε X r) j
                exact (norm_sub_le _ _).trans
                  ((add_le_add hj (hdzb i)).trans_eq
                    (by ring : dZ + (L_AB * dB + L_AZ * dZ) = dZ + L_AB * dB + L_AZ * dZ)))
              (norm_nonneg _)).trans_eq (mul_comm _ _))
        linarith [abs_add_le (inner ℝ (c' i - c i) (Z' j - zb' i))
          (inner ℝ (c i) ((Z' j - Z j) - (zb' i - zb i)))]
      have h1 : frobNorm ((p' i j * (inner ℝ (c' i) (Z' j - zb' i) - inner ℝ (c i) (Z j - zb i))) •
            outerVec (Z' i) (Z' j)) ≤
          p' i j * (2 * (d : ℝ) * sqd * ‖c' i - c i‖ + (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖) := by
        rw [frobNorm_smul, abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _), frobNorm_outerVec]
        calc _ ≤ p' i j * (2 * sqd * ‖c' i - c i‖ + (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖) * (d : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hds (attnProb_pos hT _ _ _ _).le) hZZ'
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                (mul_nonneg (attnProb_pos hT _ _ _ _).le
                  (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _))
                    (mul_nonneg (add_nonneg (add_nonneg hdZ_nn (mul_nonneg (by dsimp only [L_AB]; positivity) hdB_nn))
                      (mul_nonneg (by dsimp only [L_AZ]; positivity) hdZ_nn)) (norm_nonneg _))))
          _ = _ := by ring
      have h2 : frobNorm (((p' i j - p i j) * inner ℝ (c i) (Z j - zb i)) • outerVec (Z' i) (Z' j)) ≤
          |p' i j - p i j| * (2 * (d : ℝ) * sqd * ‖c i‖) := by
        rw [frobNorm_smul, abs_mul, frobNorm_outerVec]
        have hin : |inner ℝ (c i) (Z j - zb i)| ≤ 2 * sqd * ‖c i‖ :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hZzb_le (norm_nonneg _)).trans_eq (by ring))
        calc _ ≤ |p' i j - p i j| * (2 * sqd * ‖c i‖) * (d : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hin (abs_nonneg _)) hZZ' (by positivity) (by positivity)
          _ = _ := by ring
      have h3 : frobNorm ((p i j * inner ℝ (c i) (Z j - zb i)) •
            (outerVec (Z' i - Z i) (Z' j) + outerVec (Z i) (Z' j - Z j))) ≤
          p i j * (4 * (d : ℝ) * dZ * ‖c i‖) := by
        rw [frobNorm_smul, abs_mul, abs_of_pos (attnProb_pos hT _ _ _ _)]
        have hin : |inner ℝ (c i) (Z j - zb i)| ≤ 2 * sqd * ‖c i‖ :=
          (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hZzb_le (norm_nonneg _)).trans_eq (by ring))
        have hout : frobNorm (outerVec (Z' i - Z i) (Z' j) + outerVec (Z i) (Z' j - Z j)) ≤ 2 * sqd * dZ := by
          have ht := M31.frobNorm_add_le (outerVec (Z' i - Z i) (Z' j)) (outerVec (Z i) (Z' j - Z j))
          rw [frobNorm_outerVec, frobNorm_outerVec] at ht
          have ha := mul_le_mul (norm_le_tokMax hT (fun r => Z' r - Z r) i)
            ((norm_le_tokMax hT Z' j).trans hZ') (norm_nonneg _) hdZ_nn
          have hb := mul_le_mul ((norm_le_tokMax hT Z i).trans hZ)
            (norm_le_tokMax hT (fun r => Z' r - Z r) j) (norm_nonneg _) (Real.sqrt_nonneg _)
          linarith
        calc _ ≤ p i j * (2 * sqd * ‖c i‖) * (2 * sqd * dZ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hin (attnProb_pos hT _ _ _ _).le) hout (M31.frobNorm_nonneg _)
                (mul_nonneg (attnProb_pos hT _ _ _ _).le (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)))
          _ = p i j * (4 * (sqd * sqd) * dZ * ‖c i‖) := by ring
          _ = _ := by rw [hsqd_sq]
      exact (M31.frobNorm_add_le _ _).trans (add_le_add ((M31.frobNorm_add_le _ _).trans (add_le_add h1 h2)) h3)
    have hsum_eq : (∑ i : Fin T, ∑ j : Fin T, (p' i j * inner ℝ (c' i) (Z' j - zb' i)) • outerVec (Z' i) (Z' j)) -
        ∑ i : Fin T, ∑ j : Fin T, (p i j * inner ℝ (c i) (Z j - zb i)) • outerVec (Z i) (Z j) =
        ∑ i : Fin T, ∑ j : Fin T,
          ((p' i j * inner ℝ (c' i) (Z' j - zb' i)) • outerVec (Z' i) (Z' j) -
            (p i j * inner ℝ (c i) (Z j - zb i)) • outerVec (Z i) (Z j)) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsum_eq]
    have hsum_i : ∀ i : Fin T,
        ∑ j : Fin T, (p' i j * (2 * (d : ℝ) * sqd * ‖c' i - c i‖ + (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖) +
          |p' i j - p i j| * (2 * (d : ℝ) * sqd * ‖c i‖) + p i j * (4 * (d : ℝ) * dZ * ‖c i‖)) ≤
        (2 * (d : ℝ) * sqd * R_W) * ‖δ' i - δ i‖ +
        (2 * (d : ℝ) * sqd * dW) * ‖δ' i‖ +
        ((d : ℝ) * R_W * (dZ + L_AB * dB + L_AZ * dZ) +
          2 * (d : ℝ) * sqd * R_W * (L_pB * dB + L_pZ * dZ) +
          4 * (d : ℝ) * R_W * dZ) * ‖δ i‖ := fun i => by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ j : Fin T, p' i j = 1 from attnProb_sum_one hT B' Z' i,
        show ∑ j : Fin T, p i j = 1 from attnProb_sum_one hT B Z i, one_mul]
      have h1 := mul_le_mul_of_nonneg_left (hdc_n i) (by positivity : 0 ≤ 2 * (d : ℝ) * sqd)
      have h2 := mul_le_mul_of_nonneg_left (hc_n i) (by dsimp only [L_AB, L_AZ]; positivity : 0 ≤ (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ))
      have h3 := mul_le_mul (hdp_row i) (mul_le_mul_of_nonneg_left (hc_n i) (by positivity : 0 ≤ 2 * (d : ℝ) * sqd))
        (by positivity) (by dsimp only [L_pB, L_pZ]; positivity)
      have h4 := mul_le_mul_of_nonneg_left (hc_n i) (by positivity : 0 ≤ 4 * (d : ℝ) * dZ)
      have hsum4 :
          (2 * (d : ℝ) * sqd * ‖c' i - c i‖ + (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ) * ‖c i‖) +
          (∑ j : Fin T, |p' i j - p i j|) * (2 * (d : ℝ) * sqd * ‖c i‖) +
          4 * (d : ℝ) * dZ * ‖c i‖ ≤
          2 * (d : ℝ) * sqd * (R_W * ‖δ' i - δ i‖ + dW * ‖δ' i‖) +
          (d : ℝ) * (dZ + L_AB * dB + L_AZ * dZ) * (R_W * ‖δ i‖) +
          (L_pB * dB + L_pZ * dZ) * (2 * (d : ℝ) * sqd * (R_W * ‖δ i‖)) +
          4 * (d : ℝ) * dZ * (R_W * ‖δ i‖) := by linarith only [h1, h2, h3, h4]
      exact hsum4.trans_eq (by ring)
    have hL1_d : tokL1 δ ≤ sqT * R_δ :=
      (tokL1_le_sqrt_T_mul δ).trans (mul_le_mul_of_nonneg_left hδ (Real.sqrt_nonneg _))
    have hL1_d' : tokL1 δ' ≤ sqT * R_δ :=
      (tokL1_le_sqrt_T_mul δ').trans (mul_le_mul_of_nonneg_left hδ' (Real.sqrt_nonneg _))
    have hL1_dd : tokL1 (fun i => δ' i - δ i) ≤ sqT * dδ := tokL1_le_sqrt_T_mul _
    calc frobNorm _
        ≤ ∑ i : Fin T, ∑ j : Fin T,
            frobNorm ((p' i j * inner ℝ (c' i) (Z' j - zb' i)) • outerVec (Z' i) (Z' j) -
              (p i j * inner ℝ (c i) (Z j - zb i)) • outerVec (Z i) (Z j)) :=
          (frobNorm_finset_sum_le _ _).trans (Finset.sum_le_sum fun i _ => frobNorm_finset_sum_le _ _)
      _ ≤ ∑ i : Fin T, ((2 * (d : ℝ) * sqd * R_W) * ‖δ' i - δ i‖ +
            (2 * (d : ℝ) * sqd * dW) * ‖δ' i‖ +
            ((d : ℝ) * R_W * (dZ + L_AB * dB + L_AZ * dZ) +
              2 * (d : ℝ) * sqd * R_W * (L_pB * dB + L_pZ * dZ) +
              4 * (d : ℝ) * R_W * dZ) * ‖δ i‖) :=
          Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hpt i j).trans (hsum_i i)
      _ = (2 * (d : ℝ) * sqd * R_W) * tokL1 (fun i => δ' i - δ i) +
          (2 * (d : ℝ) * sqd * dW) * tokL1 δ' +
          ((d : ℝ) * R_W * (dZ + L_AB * dB + L_AZ * dZ) +
            2 * (d : ℝ) * sqd * R_W * (L_pB * dB + L_pZ * dZ) +
            4 * (d : ℝ) * R_W * dZ) * tokL1 δ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ (2 * (d : ℝ) * sqd * R_W) * (sqT * dδ) +
          (2 * (d : ℝ) * sqd * dW) * (sqT * R_δ) +
          ((d : ℝ) * R_W * (dZ + L_AB * dB + L_AZ * dZ) +
            2 * (d : ℝ) * sqd * R_W * (L_pB * dB + L_pZ * dZ) +
            4 * (d : ℝ) * R_W * dZ) * (sqT * R_δ) := by
          have ha := mul_le_mul_of_nonneg_left hL1_dd (by positivity : 0 ≤ 2 * (d : ℝ) * sqd * R_W)
          have hb := mul_le_mul_of_nonneg_left hL1_d' (by positivity : 0 ≤ 2 * (d : ℝ) * sqd * dW)
          have hcc_nn : 0 ≤ (d : ℝ) * R_W * (dZ + L_AB * dB + L_AZ * dZ) +
              2 * (d : ℝ) * sqd * R_W * (L_pB * dB + L_pZ * dZ) +
              4 * (d : ℝ) * R_W * dZ := by
            dsimp only [L_AB, L_AZ, L_pB, L_pZ]; positivity
          have hc := mul_le_mul_of_nonneg_left hL1_d hcc_nn
          linarith [ha, hb, hc]
      _ ≤ _ := by
          have hstep : (d : ℝ) * R_W * L_AB * dB * (sqT * R_δ) ≤
              2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd) * dB := by
            have hcanc : sqd * (L_AB / sqd) = L_AB := mul_div_cancel₀ L_AB (Real.sqrt_pos.mpr hd_pos).ne'
            have h2eq : 2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd) * dB =
                2 * ((d : ℝ) * R_W * (sqd * (L_AB / sqd)) * dB * (sqT * R_δ)) := by ring
            rw [h2eq, hcanc]
            have hnn : 0 ≤ (d : ℝ) * R_W * L_AB * dB * (sqT * R_δ) := by
              have : 0 ≤ L_AB := mul_nonneg (by positivity) (Real.sqrt_nonneg _); positivity
            linarith
          linarith

private structure SmoothConsts where
  sqd : ℝ
  sqT : ℝ
  Lφ1 : ℝ
  LφZ : ℝ
  Lφ2 : ℝ
  L_pZ : ℝ
  L_pB : ℝ
  L_AZ : ℝ
  L_AB : ℝ
  γ_fwd : ℝ
  C_fwd : ℝ
  Kg : ℝ
  γ_bk : ℝ
  R_δ : ℝ
  K_gB : ℝ
  K_gZ : ℝ
  C_δ : ℝ
  b_W : ℝ
  c_W : ℝ
  a_B : ℝ
  b_B : ℝ
  c_B : ℝ

private structure SmoothConstsSpec (T d : ℕ) (ε R_W M_B R_r : ℝ) (c : SmoothConsts) : Prop where
  hsqd : c.sqd = Real.sqrt (d : ℝ)
  hsqT : c.sqT = Real.sqrt (T : ℝ)
  hLφ1 : c.Lφ1 = 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
  hLφZ : c.LφZ = 2 * c.Lφ1
  hLφ2 : c.Lφ2 = 6 / (c.sqd * ((1 - R_W) ^ 2 + ε))
  hLpZ : c.L_pZ = 4 * c.sqd * M_B
  hLpB : c.L_pB = 2 * (d : ℝ)
  hLAZ : c.L_AZ = 1 + 4 * (d : ℝ) * M_B
  hLAB : c.L_AB = 2 * (d : ℝ) * c.sqd
  hγf : c.γ_fwd = R_W * c.L_AZ * c.LφZ
  hCf : c.C_fwd = Real.exp c.γ_fwd * Real.sqrt 2 * (c.sqd + R_W * c.L_AB)
  hKg : c.Kg = c.sqT + 2 * (d : ℝ) * M_B * (1 + c.sqT)
  hγb : c.γ_bk = c.Lφ1 * c.Kg * R_W
  hRδ : c.R_δ = Real.exp c.γ_bk * R_r
  hKgB : c.K_gB = 2 * c.sqT * (1 + 2 * (d : ℝ) * M_B) * c.L_pB +
         2 * c.sqT * M_B * c.sqd * c.L_AB + 4 * c.sqT * (d : ℝ)
  hKgZ : c.K_gZ = 2 * c.sqT * (1 + 2 * (d : ℝ) * M_B) * c.L_pZ +
         2 * c.sqT * M_B * c.sqd * (1 + c.L_AZ) + 4 * c.sqT * c.sqd * M_B
  hCδ : c.C_δ = Real.exp c.γ_bk * (c.sqT * c.C_fwd +
    Real.sqrt 2 * (c.Lφ1 * c.Kg * c.R_δ + c.Lφ1 * R_W * c.R_δ * c.K_gB) +
    (c.Lφ2 * c.Kg * R_W * c.R_δ + c.Lφ1 * R_W * c.R_δ * c.K_gZ * c.LφZ) * c.C_fwd)
  hbW : c.b_W = c.sqT * c.R_δ * c.L_AB
  hcW : c.c_W = c.sqT * c.sqd * c.C_δ + c.sqT * c.R_δ * c.L_AZ * c.LφZ * c.C_fwd
  haB : c.a_B = 2 * (d : ℝ) * c.sqd * c.sqT * c.R_δ
  hbB : c.b_B = 2 * (d : ℝ) * c.sqd * c.sqT * R_W * c.R_δ * (c.L_AB / c.sqd + c.L_pB)
  hcB : c.c_B = 2 * (d : ℝ) * c.sqd * c.sqT * R_W * c.C_δ +
        c.sqT * (d : ℝ) * R_W * c.R_δ * (1 + c.L_AZ) * c.LφZ * c.C_fwd +
        2 * (d : ℝ) * c.sqd * c.sqT * R_W * c.R_δ * c.L_pZ * c.LφZ * c.C_fwd +
        4 * (d : ℝ) * c.sqT * R_W * c.R_δ * c.LφZ * c.C_fwd
  hβ : smoothConst0 T d ε R_W M_B R_r = 2 * (0 + c.b_W + c.c_W + c.a_B + c.b_B + c.c_B) + 1

private noncomputable def mkSmoothConsts (T d : ℕ) (ε R_W M_B R_r : ℝ) : SmoothConsts :=
  let sqd := Real.sqrt (d : ℝ)
  let sqT := Real.sqrt (T : ℝ)
  let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
  let LφZ := 2 * Lφ1
  let Lφ2 := 6 / (sqd * ((1 - R_W) ^ 2 + ε))
  let L_pZ := 4 * sqd * M_B
  let L_pB := 2 * (d : ℝ)
  let L_AZ := 1 + 4 * (d : ℝ) * M_B
  let L_AB := 2 * (d : ℝ) * sqd
  let γ_fwd := R_W * L_AZ * LφZ
  let C_fwd := Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB)
  let Kg := sqT + 2 * (d : ℝ) * M_B * (1 + sqT)
  let γ_bk := Lφ1 * Kg * R_W
  let R_δ := Real.exp γ_bk * R_r
  let K_gB := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pB +
              2 * sqT * M_B * sqd * L_AB + 4 * sqT * (d : ℝ)
  let K_gZ := 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pZ +
              2 * sqT * M_B * sqd * (1 + L_AZ) + 4 * sqT * sqd * M_B
  let C_δ := Real.exp γ_bk * (sqT * C_fwd +
    Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) +
    (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd)
  let b_W := sqT * R_δ * L_AB
  let c_W := sqT * sqd * C_δ + sqT * R_δ * L_AZ * LφZ * C_fwd
  let a_B := 2 * (d : ℝ) * sqd * sqT * R_δ
  let b_B := 2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd + L_pB)
  let c_B := 2 * (d : ℝ) * sqd * sqT * R_W * C_δ +
             sqT * (d : ℝ) * R_W * R_δ * (1 + L_AZ) * LφZ * C_fwd +
             2 * (d : ℝ) * sqd * sqT * R_W * R_δ * L_pZ * LφZ * C_fwd +
             4 * (d : ℝ) * sqT * R_W * R_δ * LφZ * C_fwd
  { sqd, sqT, Lφ1, LφZ, Lφ2, L_pZ, L_pB, L_AZ, L_AB, γ_fwd, C_fwd, Kg, γ_bk, R_δ, K_gB, K_gZ, C_δ,
    b_W, c_W, a_B, b_B, c_B }

private lemma mkSmoothConsts_spec (T d : ℕ) (ε R_W M_B R_r : ℝ) :
    SmoothConstsSpec T d ε R_W M_B R_r (mkSmoothConsts T d ε R_W M_B R_r) where
  hsqd := rfl
  hsqT := rfl
  hLφ1 := rfl
  hLφZ := rfl
  hLφ2 := rfl
  hLpZ := rfl
  hLpB := rfl
  hLAZ := rfl
  hLAB := rfl
  hγf := rfl
  hCf := rfl
  hKg := rfl
  hγb := rfl
  hRδ := rfl
  hKgB := rfl
  hKgZ := rfl
  hCδ := rfl
  hbW := rfl
  hcW := rfl
  haB := rfl
  hbB := rfl
  hcB := rfl
  hβ := by unfold smoothConst0 mkSmoothConsts; rfl

private lemma exactGrad_fwd_diff_le {T d L : ℕ} {ε R_W M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hMB : 0 ≤ M_B)
    (sqd LφZ L_AZ L_AB γ_fwd C_fwd : ℝ)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (hLAZ : L_AZ = 1 + 4 * (d : ℝ) * M_B)
    (hLAB : L_AB = 2 * (d : ℝ) * sqd)
    (hγf : γ_fwd = R_W * L_AZ * LφZ)
    (hCf : C_fwd = Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB))
    (hsqd_nn : 0 ≤ sqd) (hLφZ_nn : 0 ≤ LφZ) (hLAZ_nn : 0 ≤ L_AZ) (hLAB_nn : 0 ≤ L_AB)
    (hγf_nn : 0 ≤ γ_fwd)
    (X₀ : Fin T → Euc d)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hZ_diff_le : ∀ k ≤ L,
      tokMax hT (fun j => rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k) j -
        rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k) j) ≤
      LφZ * tokMax hT (fun j => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k j -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k j)) :
    ∀ k ≤ L,
      tokMax hT (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i) ≤
      (C_fwd / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ΔB : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B' ℓ - B ℓ
  let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W' ℓ - W ℓ
  let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
  let X' := preNormAttnState ε (1 / (L : ℝ)) B' W' X₀
  have hfwd_sum : ∀ k ≤ L,
      tokMax hT (fun i => X' k i - X k i) ≤
        (1 + γ_fwd / (L : ℝ)) ^ k * ((1 / (L : ℝ)) *
          ∑ j : Fin L, if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0) := by
    intro k hk
    induction k with
    | zero => simp [X, X', preNormAttnState, tokMax]
    | succ k ih =>
      have hk_lt : k < L := by omega
      let idx : Fin L := ⟨k, hk_lt⟩
      have hstep : tokMax hT (fun i => X' (k + 1) i - X (k + 1) i) ≤
          (1 + γ_fwd / (L : ℝ)) * tokMax hT (fun i => X' k i - X k i) +
            (1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx)) := by
        rw [tokMax_le_iff]; intro i
        have heq : X' (k + 1) i - X (k + 1) i = (X' k i - X k i) +
            (1 / (L : ℝ)) • (matCLM (ΔW idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i) +
              matCLM (W idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X' k)) i) +
              matCLM (W idx) (attnAvg (B idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X k)) i)) := by
          dsimp only [X, X', ΔW]; rw [preNormAttnState.eq_2, preNormAttnState.eq_2, dif_pos hk_lt, dif_pos hk_lt]
          dsimp only [attnOut]
          simp only [matCLM_sub, ContinuousLinearMap.sub_apply, map_sub, smul_sub, smul_add]; abel
        rw [heq]
        have h1 : ‖matCLM (ΔW idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i)‖ ≤ sqd * frobNorm (ΔW idx) := by
          rw [hsqd]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul (matCLM_opNorm_le_frobNorm _)
              (norm_attnAvg_le_of_tokMax hT (B' idx) _ (tokMax_rnSeq_le hT hd hε _) i)
              (norm_nonneg _) (M31.frobNorm_nonneg _)).trans_eq (mul_comm _ _))
        have h2 : ‖matCLM (W idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X' k)) i)‖ ≤
            R_W * L_AB * frobNorm (ΔB idx) := by
          rw [hLAB, hsqd]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW idx))
              (norm_attnAvg_sub_B_le hT hd (B idx) (B' idx) _ (tokMax_rnSeq_le hT hd hε _) i)
              (norm_nonneg _) hRW_pos.le).trans_eq (by ring))
        have h3 : ‖matCLM (W idx) (attnAvg (B idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X k)) i)‖ ≤
            γ_fwd * tokMax hT (fun j => X' k j - X k j) := by
          have ha := attnAvg_tokMax_lip hT (B idx) (rnSeq ε (X k)) (rnSeq ε (X' k))
            (Real.sqrt_nonneg _) (tokMax_rnSeq_le hT hd hε _) (tokMax_rnSeq_le hT hd hε _) i
          rw [Real.sq_sqrt hd_pos.le] at ha
          have hcoef : 1 + 4 * (d : ℝ) * frobNorm (B idx) ≤ L_AZ := by
            rw [hLAZ]; nlinarith [hB idx, hd_pos]
          have ha' := ha.trans (mul_le_mul_of_nonneg_right hcoef (tokMax_nonneg hT _))
          have ha'' := ha'.trans (mul_le_mul_of_nonneg_left (hZ_diff_le k hk_lt.le) hLAZ_nn)
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            ((mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW idx)) ha''
              (norm_nonneg _) hRW_pos.le).trans_eq (by rw [hγf]; ring))
        have htri := norm_add_le (X' k i - X k i)
          ((1 / (L : ℝ)) • (matCLM (ΔW idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i) +
            matCLM (W idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X' k)) i) +
            matCLM (W idx) (attnAvg (B idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X k)) i)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)] at htri
        have htri2 :=
          (norm_add_le
            (matCLM (ΔW idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i) +
              matCLM (W idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X' k)) i))
            (matCLM (W idx) (attnAvg (B idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X k)) i))).trans
          (add_le_add
            (norm_add_le
              (matCLM (ΔW idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i))
              (matCLM (W idx) (attnAvg (B' idx) (rnSeq ε (X' k)) i - attnAvg (B idx) (rnSeq ε (X' k)) i)))
            le_rfl)
        have hbase := norm_le_tokMax hT (fun j => X' k j - X k j) i
        have hmul := mul_le_mul_of_nonneg_left (htri2.trans (add_le_add (add_le_add h1 h2) h3))
          (div_nonneg zero_le_one hL_pos.le)
        have halg : (1 + γ_fwd / (L : ℝ)) * tokMax hT (fun i => X' k i - X k i) +
            (1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx)) =
            tokMax hT (fun j => X' k j - X k j) +
            (1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx) +
              γ_fwd * tokMax hT (fun j => X' k j - X k j)) := by ring
        rw [halg]
        linarith only [htri, hbase, hmul]
      have hsplit : (∑ j : Fin L, if j.val < k + 1 then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0) =
          (∑ j : Fin L, if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0) +
          (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase Finset.univ
            (fun j : Fin L => if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0)
            (Finset.mem_univ idx)]
        simp only [idx, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, lt_self_iff_false, zero_add]
        have hr : ∑ x ∈ Finset.univ.erase idx,
            (if x.val < k + 1 then (sqd * frobNorm (ΔW x) + R_W * L_AB * frobNorm (ΔB x)) else 0) =
            ∑ x ∈ Finset.univ.erase idx,
            (if x.val < k then (sqd * frobNorm (ΔW x) + R_W * L_AB * frobNorm (ΔB x)) else 0) :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x.val ≠ k := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            simp only [show x.val < k + 1 ↔ x.val < k by omega]
        rw [hr]; ring
      have hih := mul_le_mul_of_nonneg_left (ih hk_lt.le) (add_nonneg zero_le_one (div_nonneg hγf_nn hL_pos.le))
      have hnn : 0 ≤ (1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx)) :=
        mul_nonneg (div_nonneg zero_le_one hL_pos.le)
          (add_nonneg (mul_nonneg hsqd_nn (M31.frobNorm_nonneg _))
            (mul_nonneg (mul_nonneg hRW_pos.le hLAB_nn) (M31.frobNorm_nonneg _)))
      have h1_le : (1 : ℝ) ≤ (1 + γ_fwd / (L : ℝ)) ^ (k + 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hγf_nn hL_pos.le))
      rw [hsplit]
      calc _ ≤ (1 + γ_fwd / (L : ℝ)) * ((1 + γ_fwd / (L : ℝ)) ^ k *
                ((1 / (L : ℝ)) * ∑ j : Fin L, if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0)) +
              (1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx)) := by linarith only [hstep, hih]
        _ ≤ (1 + γ_fwd / (L : ℝ)) ^ (k + 1) *
              ((1 / (L : ℝ)) * ∑ j : Fin L, if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0) +
              (1 + γ_fwd / (L : ℝ)) ^ (k + 1) *
              ((1 / (L : ℝ)) * (sqd * frobNorm (ΔW idx) + R_W * L_AB * frobNorm (ΔB idx))) := by
            rw [← mul_assoc, ← pow_succ']
            exact add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le hnn)
        _ = _ := by ring
  intro k hk
  have hexp : (1 + γ_fwd / (L : ℝ)) ^ k ≤ Real.exp γ_fwd := by
    calc (1 + γ_fwd / (L : ℝ)) ^ k
        ≤ (Real.exp (γ_fwd / (L : ℝ))) ^ k :=
          pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hγf_nn hL_pos.le))
            (by linarith only [Real.add_one_le_exp (γ_fwd / (L : ℝ))]) k
      _ = Real.exp ((k : ℝ) * (γ_fwd / (L : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp γ_fwd := Real.exp_le_exp.mpr (by
          have hle : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hk
          calc (k : ℝ) * (γ_fwd / (L : ℝ)) = ((k : ℝ) / (L : ℝ)) * γ_fwd := by ring
            _ ≤ 1 * γ_fwd := mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hle) hγf_nn
            _ = γ_fwd := one_mul _)
  have hsum_bd : ∑ j : Fin L, (if j.val < k then (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) else 0) ≤
      (sqd + R_W * L_AB) * (Real.sqrt (2 * (L : ℝ)) * paramDist ΔB ΔW) := by
    calc _ ≤ ∑ j : Fin L, (sqd * frobNorm (ΔW j) + R_W * L_AB * frobNorm (ΔB j)) :=
          Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact le_rfl
            · exact add_nonneg (mul_nonneg hsqd_nn (M31.frobNorm_nonneg _))
                (mul_nonneg (mul_nonneg hRW_pos.le hLAB_nn) (M31.frobNorm_nonneg _))
      _ ≤ ∑ j : Fin L, (sqd + R_W * L_AB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) :=
          Finset.sum_le_sum fun j _ => by
            have h1 := M31.frobNorm_nonneg (ΔB j); have h2 := M31.frobNorm_nonneg (ΔW j)
            have h3 : 0 ≤ R_W * L_AB := mul_nonneg hRW_pos.le hLAB_nn
            nlinarith only [h1, h2, h3, hsqd_nn]
      _ = (sqd + R_W * L_AB) * ∑ j : Fin L, (frobNorm (ΔB j) + frobNorm (ΔW j)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (sqd + R_W * L_AB) * (Real.sqrt (2 * (L : ℝ)) * paramDist ΔB ΔW) :=
          mul_le_mul_of_nonneg_left (sum_frobNorm_le_sqrt_L_paramDist ΔB ΔW)
            (add_nonneg hsqd_nn (mul_nonneg hRW_pos.le hLAB_nn))
  calc tokMax hT (fun i => X' k i - X k i)
      ≤ Real.exp γ_fwd * ((1 / (L : ℝ)) * ((sqd + R_W * L_AB) * (Real.sqrt (2 * (L : ℝ)) * paramDist ΔB ΔW))) :=
        (hfwd_sum k hk).trans (mul_le_mul hexp
          (mul_le_mul_of_nonneg_left hsum_bd (div_nonneg zero_le_one hL_pos.le))
          (mul_nonneg (div_nonneg zero_le_one hL_pos.le) (Finset.sum_nonneg fun j _ => by
            split_ifs
            · exact add_nonneg (mul_nonneg hsqd_nn (M31.frobNorm_nonneg _))
                (mul_nonneg (mul_nonneg hRW_pos.le hLAB_nn) (M31.frobNorm_nonneg _))
            · exact le_rfl))
          (Real.exp_pos _).le)
    _ = (C_fwd / Real.sqrt (L : ℝ)) * paramDist ΔB ΔW := by
        have hfrac : Real.sqrt (L : ℝ) / (L : ℝ) = 1 / Real.sqrt (L : ℝ) := by
          rw [div_eq_div_iff hL_pos.ne' (Real.sqrt_pos.mpr hL_pos).ne', one_mul]
          exact Real.mul_self_sqrt hL_pos.le
        rw [hCf, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc Real.exp γ_fwd * (1 / (L : ℝ) * ((sqd + R_W * L_AB) * (Real.sqrt 2 * Real.sqrt (L : ℝ) * paramDist ΔB ΔW)))
            = Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB) * (Real.sqrt (L : ℝ) / (L : ℝ)) * paramDist ΔB ΔW := by ring
          _ = Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB) * (1 / Real.sqrt (L : ℝ)) * paramDist ΔB ΔW := by rw [hfrac]
          _ = Real.exp γ_fwd * Real.sqrt 2 * (sqd + R_W * L_AB) / Real.sqrt (L : ℝ) * paramDist ΔB ΔW := by ring

set_option maxHeartbeats 1200000 in
private lemma exactGrad_bwd_diff_le {T d L : ℕ} {ε R_W M_B R_r : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (_hRr : 0 ≤ R_r)
    (sqd sqT Lφ1 LφZ Lφ2 L_pZ L_pB L_AZ L_AB C_fwd Kg γ_bk R_δ K_gB K_gZ C_δ : ℝ)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (hsqT : sqT = Real.sqrt (T : ℝ))
    (hLφ1 : Lφ1 = 1 / Real.sqrt ((1 - R_W) ^ 2 + ε))
    (hLφ2 : Lφ2 = 6 / (sqd * ((1 - R_W) ^ 2 + ε)))
    (hLpZ : L_pZ = 4 * sqd * M_B)
    (hLpB : L_pB = 2 * (d : ℝ))
    (hLAZ : L_AZ = 1 + 4 * (d : ℝ) * M_B)
    (hLAB : L_AB = 2 * (d : ℝ) * sqd)
    (hKg : Kg = sqT + 2 * (d : ℝ) * M_B * (1 + sqT))
    (hγb : γ_bk = Lφ1 * Kg * R_W)
    (hKgB : K_gB = 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pB +
            2 * sqT * M_B * sqd * L_AB + 4 * sqT * (d : ℝ))
    (hKgZ : K_gZ = 2 * sqT * (1 + 2 * (d : ℝ) * M_B) * L_pZ +
            2 * sqT * M_B * sqd * (1 + L_AZ) + 4 * sqT * sqd * M_B)
    (hCδ : C_δ = Real.exp γ_bk * (sqT * C_fwd +
      Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) +
      (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd))
    (hsqd_nn : 0 ≤ sqd) (hsqT_nn : 0 ≤ sqT) (hLφ1_nn : 0 ≤ Lφ1) (hLφZ_nn : 0 ≤ LφZ)
    (hLφ2_nn : 0 ≤ Lφ2) (hCf_nn : 0 ≤ C_fwd) (hKg_nn : 0 ≤ Kg) (hγb_nn : 0 ≤ γ_bk)
    (hRδ_nn : 0 ≤ R_δ) (hKgB_nn : 0 ≤ K_gB) (hKgZ_nn : 0 ≤ K_gZ)
    (X₀ YStar : Fin T → Euc d)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hW' : ∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B) (hB' : ∀ ℓ : Fin L, frobNorm (B' ℓ) ≤ M_B)
    (hX_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hX'_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i‖)
    (hZ_diff_le : ∀ k ≤ L,
      tokMax hT (fun j => rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k) j -
        rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k) j) ≤
      LφZ * tokMax hT (fun j => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k j -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k j))
    (hfwd_le : ∀ k ≤ L,
      tokMax hT (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i) ≤
      (C_fwd / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ))
    (hδ_bd : ∀ k ≤ L, Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar k)) ≤ R_δ)
    (hδ'_bd : ∀ k ≤ L, Real.sqrt (tokNormSq (deltaAt ε B' W' X₀ YStar k)) ≤ R_δ) :
    ∀ k ≤ L,
      Real.sqrt (tokNormSq (fun i => deltaAt ε B' W' X₀ YStar k i - deltaAt ε B W X₀ YStar k i)) ≤
      (C_δ / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ΔB : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B' ℓ - B ℓ
  let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W' ℓ - W ℓ
  set D := paramDist ΔB ΔW
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
  let X' := preNormAttnState ε (1 / (L : ℝ)) B' W' X₀
  let δ := deltaAt ε B W X₀ YStar
  let δ' := deltaAt ε B' W' X₀ YStar
  have hterm_nn : ∀ j : Fin L, 0 ≤
      (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
      (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D := fun j =>
    add_nonneg
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hKg_nn) hRδ_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgB_nn))
        (add_nonneg (M31.frobNorm_nonneg _) (M31.frobNorm_nonneg _)))
      (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLφ2_nn hKg_nn) hRW_pos.le) hRδ_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgZ_nn) hLφZ_nn))
        (div_nonneg hCf_nn (Real.sqrt_nonneg _))) hD_nn)
  have hbk_sum : ∀ s ≤ L,
      Real.sqrt (tokNormSq (fun i => δ' (L - s) i - δ (L - s) i)) ≤
        (1 + γ_bk / (L : ℝ)) ^ s * (sqT * (C_fwd / Real.sqrt (L : ℝ)) * D +
          (1 / (L : ℝ)) * ∑ j : Fin L, if L - s ≤ j.val then
            ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
             (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D)
          else 0) := by
    intro s hs
    induction s with
    | zero =>
      simp only [Nat.sub_zero, pow_zero, one_mul]
      dsimp only [δ', δ]
      rw [deltaAt_top, deltaAt_top]
      have hsub : (fun i => (X' L i - YStar i) - (X L i - YStar i)) = fun i => X' L i - X L i := by
        funext i; abel
      rw [hsub]
      have h1 : Real.sqrt (tokNormSq (fun i => X' L i - X L i)) ≤ sqT * ((C_fwd / Real.sqrt (L : ℝ)) * D) := by
        rw [hsqT]
        exact (sqrt_tokNormSq_le_sqrt_T_mul_tokMax hT _).trans
          (mul_le_mul_of_nonneg_left (hfwd_le L le_rfl) (Real.sqrt_nonneg _))
      have hnn : 0 ≤ (1 / (L : ℝ)) * ∑ j : Fin L, if L ≤ j.val then
          ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
           (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0 :=
        mul_nonneg (div_nonneg zero_le_one hL_pos.le) (Finset.sum_nonneg fun j _ => by
          split_ifs <;> first | exact hterm_nn j | exact le_rfl)
      linarith only [h1, hnn]
    | succ s ih =>
      have hk : L - (s + 1) < L := by omega
      let k := L - (s + 1)
      let idx : Fin L := ⟨k, hk⟩
      have hsucc : k + 1 = L - s := by omega
      have hstep : Real.sqrt (tokNormSq (fun i => δ' k i - δ k i)) ≤
          (1 + γ_bk / (L : ℝ)) * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
          (1 / (L : ℝ)) * ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
            (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) := by
        let g := attnAdjG (B idx) (W idx) (rnSeq ε (X k)) (δ (k + 1))
        let g' := attnAdjG (B' idx) (W' idx) (rnSeq ε (X' k)) (δ' (k + 1))
        have hsp : (fun i => δ' k i - δ k i) = fun i =>
            (δ' (k + 1) i - δ (k + 1) i) +
            (1 / (L : ℝ)) • (rmsNormEpsDerivCLM ε (X' k i) (g' i) - rmsNormEpsDerivCLM ε (X k i) (g i)) := by
          funext i
          have h1 := congrFun (deltaAt_step ε B' W' X₀ YStar hk) i
          have h2 := congrFun (deltaAt_step ε B W X₀ YStar hk) i
          dsimp only [layerPullback] at h1 h2
          rw [show δ' k i = _ from h1, show δ k i = _ from h2, smul_sub]; abel
        rw [hsp]
        have hphi_split : Real.sqrt (tokNormSq (fun i =>
              rmsNormEpsDerivCLM ε (X' k i) (g' i) - rmsNormEpsDerivCLM ε (X k i) (g i))) ≤
            Lφ1 * Real.sqrt (tokNormSq (fun i => g' i - g i)) +
            Lφ2 * tokMax hT (fun j => X' k j - X k j) * Real.sqrt (tokNormSq g) := by
          have hs2 : (fun i => rmsNormEpsDerivCLM ε (X' k i) (g' i) - rmsNormEpsDerivCLM ε (X k i) (g i)) =
              fun i => rmsNormEpsDerivCLM ε (X' k i) (g' i - g i) +
                (rmsNormEpsDerivCLM ε (X' k i) (g i) - rmsNormEpsDerivCLM ε (X k i) (g i)) := by
            funext i; rw [map_sub]; abel
          rw [hs2]
          have h1 := sqrt_tokNormSq_le_of_norm_le
            (fun i => rmsNormEpsDerivCLM ε (X' k i) (g' i - g i)) (fun i => g' i - g i) hLφ1_nn fun i => by
            have hxsq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X' k i‖ ^ 2 := by
              have := pow_le_pow_left₀ (mul_nonneg (by linarith only [hRW_lt]) hsqd_nn) (hX'_lo k hk.le i) 2
              rw [mul_pow, hsqd, Real.sq_sqrt hd_pos.le] at this; exact this
            rw [hLφ1]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (rmsNormEpsDerivCLM_opNorm_le_div hd hε (by linarith only [hRW_lt]) hxsq) (norm_nonneg _))
          have h2 := sqrt_tokNormSq_le_of_norm_le
            (fun i => rmsNormEpsDerivCLM ε (X' k i) (g i) - rmsNormEpsDerivCLM ε (X k i) (g i)) g
            (mul_nonneg hLφ2_nn (tokMax_nonneg hT (fun j => X' k j - X k j))) fun i => by
            have hxsq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X k i‖ ^ 2 := by
              have := pow_le_pow_left₀ (mul_nonneg (by linarith only [hRW_lt]) hsqd_nn) (hX_lo k hk.le i) 2
              rw [mul_pow, hsqd, Real.sq_sqrt hd_pos.le] at this; exact this
            have hxsq' : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X' k i‖ ^ 2 := by
              have := pow_le_pow_left₀ (mul_nonneg (by linarith only [hRW_lt]) hsqd_nn) (hX'_lo k hk.le i) 2
              rw [mul_pow, hsqd, Real.sq_sqrt hd_pos.le] at this; exact this
            rw [hLφ2, hsqd]
            exact (rmsNormEpsDerivCLM_sub_le hd hε (by linarith only [hRW_lt]) hxsq' hxsq (g i)).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_le_tokMax hT (fun j => X' k j - X k j) i)
                  (div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (sq_nonneg _) hε.le))))
                (norm_nonneg _))
          linarith only [h1, h2, sqrt_tokNormSq_add_le (fun i => rmsNormEpsDerivCLM ε (X' k i) (g' i - g i))
            (fun i => rmsNormEpsDerivCLM ε (X' k i) (g i) - rmsNormEpsDerivCLM ε (X k i) (g i))]
        have hg_bd : Real.sqrt (tokNormSq g) ≤ Kg * R_W * R_δ := by
          rw [hKg, hsqT]
          exact (attnAdjG_tokNorm_le hT hd hMB hRW_pos.le (Nat.cast_nonneg T) (B idx) (W idx)
            (rnSeq ε (X k)) (δ (k + 1)) (hB idx) (hW idx) (tokMax_rnSeq_le hT hd hε _) (colMaxProb_le_T hT _ _)).trans
            (mul_le_mul_of_nonneg_left (hδ_bd (k + 1) hk) (by rw [← hsqT, ← hKg]; exact mul_nonneg hKg_nn hRW_pos.le))
        have hdg_bd : Real.sqrt (tokNormSq (fun i => g' i - g i)) ≤
            Kg * R_W * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
            Kg * R_δ * frobNorm (ΔW idx) +
            R_W * R_δ * (K_gB * frobNorm (ΔB idx) +
              K_gZ * tokMax hT (fun j => rnSeq ε (X' k) j - rnSeq ε (X k) j)) := by
          rw [hKgB, hKgZ, hKg, hLAB, hLAZ, hLpB, hLpZ, hsqT, hsqd]
          exact attnAdjG_sub_le hT hd hMB hRW_pos.le hRδ_nn
            (B idx) (B' idx) (W idx) (W' idx) (rnSeq ε (X k)) (rnSeq ε (X' k)) (δ (k + 1)) (δ' (k + 1))
            (hB idx) (hB' idx) (hW idx) (hW' idx) (tokMax_rnSeq_le hT hd hε _) (tokMax_rnSeq_le hT hd hε _)
            (hδ_bd (k + 1) hk) (hδ'_bd (k + 1) hk)
        have hdZ_bd : tokMax hT (fun j => rnSeq ε (X' k) j - rnSeq ε (X k) j) ≤
            LφZ * ((C_fwd / Real.sqrt (L : ℝ)) * D) :=
          (hZ_diff_le k hk.le).trans (mul_le_mul_of_nonneg_left (hfwd_le k hk.le) hLφZ_nn)
        have htri := sqrt_tokNormSq_add_le (fun i => δ' (k + 1) i - δ (k + 1) i)
          (fun i => (1 / (L : ℝ)) • (rmsNormEpsDerivCLM ε (X' k i) (g' i) - rmsNormEpsDerivCLM ε (X k i) (g i)))
        rw [sqrt_tokNormSq_smul, abs_of_pos (div_pos one_pos hL_pos)] at htri
        have hmul_L := mul_le_mul_of_nonneg_left hphi_split (div_nonneg zero_le_one hL_pos.le)
        have h1 := mul_le_mul_of_nonneg_left hdg_bd hLφ1_nn
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left (hfwd_le k hk.le) hLφ2_nn) hg_bd
          (Real.sqrt_nonneg _) (mul_nonneg hLφ2_nn (mul_nonneg (div_nonneg hCf_nn (Real.sqrt_nonneg _)) hD_nn))
        have h3 := mul_le_mul_of_nonneg_left hdZ_bd (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgZ_nn)
        have hnnB : 0 ≤ frobNorm (ΔB idx) := M31.frobNorm_nonneg _
        have hnnW : 0 ≤ frobNorm (ΔW idx) := M31.frobNorm_nonneg _
        have hnn_kB : 0 ≤ Lφ1 * R_W * R_δ * K_gB := mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgB_nn
        have hnn_kg : 0 ≤ Lφ1 * Kg * R_δ := mul_nonneg (mul_nonneg hLφ1_nn hKg_nn) hRδ_nn
        have hkBW : Lφ1 * Kg * R_δ * frobNorm (ΔW idx) + Lφ1 * R_W * R_δ * K_gB * frobNorm (ΔB idx) ≤
            (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) := by
          linarith only [add_nonneg (mul_nonneg hnn_kg hnnB) (mul_nonneg hnn_kB hnnW)]
        have hgam : Lφ1 * (Kg * R_W * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i))) =
            γ_bk * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) := by
          rw [hγb]; ring
        have hcore : Lφ1 * Real.sqrt (tokNormSq (fun i => g' i - g i)) +
            Lφ2 * tokMax hT (fun j => X' k j - X k j) * Real.sqrt (tokNormSq g) ≤
            γ_bk * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
            ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
              (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) := by
          linarith only [h1, h2, h3, hkBW, hgam]
        have hcore_L := mul_le_mul_of_nonneg_left hcore (div_nonneg zero_le_one hL_pos.le)
        calc _ ≤ Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
              (1 / (L : ℝ)) * (Lφ1 * Real.sqrt (tokNormSq (fun i => g' i - g i)) +
                Lφ2 * tokMax hT (fun j => X' k j - X k j) * Real.sqrt (tokNormSq g)) :=
              htri.trans (add_le_add le_rfl hmul_L)
          _ ≤ Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
              (1 / (L : ℝ)) * (γ_bk * Real.sqrt (tokNormSq (fun i => δ' (k + 1) i - δ (k + 1) i)) +
                ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
                  (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D)) :=
              add_le_add le_rfl hcore_L
          _ = _ := by ring
      rw [hsucc] at hstep
      have hsplit : (∑ j : Fin L, if k ≤ j.val then
          ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
           (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) =
          (∑ j : Fin L, if L - s ≤ j.val then
          ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
           (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) +
          ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
           (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase Finset.univ
            (fun j : Fin L => if L - s ≤ j.val then
              ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
               (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0)
            (Finset.mem_univ idx)]
        have hk_ge : k ≤ idx.val := le_rfl
        have hk_not : ¬ L - s ≤ idx.val := by dsimp only [idx]; omega
        rw [if_pos hk_ge, if_neg hk_not, zero_add]
        have hr : ∑ x ∈ Finset.univ.erase idx,
            (if k ≤ x.val then
              ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB x) + frobNorm (ΔW x)) +
               (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) =
            ∑ x ∈ Finset.univ.erase idx,
            (if L - s ≤ x.val then
              ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB x) + frobNorm (ΔW x)) +
               (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) :=
          Finset.sum_congr rfl fun x hx => by
            have hne : x.val ≠ k := fun h => (Finset.ne_of_mem_erase hx) (Fin.ext h)
            simp only [show k ≤ x.val ↔ L - s ≤ x.val by omega]
        rw [hr]; ring
      have hge1 : 1 ≤ (1 + γ_bk / (L : ℝ)) ^ (s + 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (div_nonneg hγb_nn hL_pos.le))
      have hih := mul_le_mul_of_nonneg_left (ih (by omega)) (add_nonneg zero_le_one (div_nonneg hγb_nn hL_pos.le))
      have hnn_term := mul_nonneg (div_nonneg zero_le_one hL_pos.le) (hterm_nn idx)
      rw [hsplit]
      calc _ ≤ (1 + γ_bk / (L : ℝ)) * ((1 + γ_bk / (L : ℝ)) ^ s *
                (sqT * (C_fwd / Real.sqrt (L : ℝ)) * D +
                  (1 / (L : ℝ)) * ∑ j : Fin L, if L - s ≤ j.val then
                    ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
                     (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0)) +
              (1 / (L : ℝ)) * ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
                (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) := by
            linarith only [hstep, hih]
        _ ≤ (1 + γ_bk / (L : ℝ)) ^ (s + 1) * (sqT * (C_fwd / Real.sqrt (L : ℝ)) * D +
              (1 / (L : ℝ)) * ∑ j : Fin L, if L - s ≤ j.val then
                ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
                 (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) +
              (1 + γ_bk / (L : ℝ)) ^ (s + 1) * ((1 / (L : ℝ)) *
                ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB idx) + frobNorm (ΔW idx)) +
                 (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D)) := by
            rw [← mul_assoc, ← pow_succ']
            exact add_le_add le_rfl (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 hnn_term)
        _ = _ := by ring
  intro k hk
  have hs := hbk_sum (L - k) (by omega)
  rw [show L - (L - k) = k by omega] at hs
  have hexp : (1 + γ_bk / (L : ℝ)) ^ (L - k) ≤ Real.exp γ_bk := by
    calc _ ≤ (Real.exp (γ_bk / (L : ℝ))) ^ (L - k) :=
          pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg hγb_nn hL_pos.le))
            (by linarith only [Real.add_one_le_exp (γ_bk / (L : ℝ))]) _
      _ = Real.exp (((L - k : ℕ) : ℝ) * (γ_bk / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp γ_bk := Real.exp_le_exp.mpr (by
          have hle : ((L - k : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.sub_le L k)
          calc ((L - k : ℕ) : ℝ) * (γ_bk / (L : ℝ)) = (((L - k : ℕ) : ℝ) / (L : ℝ)) * γ_bk := by ring
            _ ≤ 1 * γ_bk := mul_le_mul_of_nonneg_right ((div_le_one hL_pos).mpr hle) hγb_nn
            _ = γ_bk := one_mul _)
  have hsum_bd : (1 / (L : ℝ)) * ∑ j : Fin L, (if k ≤ j.val then
        ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
         (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) ≤
      (Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) +
        (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd) * (D / Real.sqrt (L : ℝ)) := by
    have hdrop : ∑ j : Fin L, (if k ≤ j.val then
          ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
           (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0) ≤
        (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * ∑ j : Fin L, (frobNorm (ΔB j) + frobNorm (ΔW j)) +
        (L : ℝ) * ((Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) := by
      calc _ ≤ ∑ j : Fin L, ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
              (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) :=
            Finset.sum_le_sum fun j _ => by split_ifs <;> first | exact le_rfl | exact hterm_nn j
        _ = _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcs_bd := mul_le_mul_of_nonneg_left (sum_frobNorm_le_sqrt_L_paramDist ΔB ΔW)
      (add_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hKg_nn) hRδ_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgB_nn))
    have hfrac : Real.sqrt (L : ℝ) / (L : ℝ) = 1 / Real.sqrt (L : ℝ) := by
      rw [div_eq_div_iff hL_pos.ne' (Real.sqrt_pos.mpr hL_pos).ne', one_mul]
      exact Real.mul_self_sqrt hL_pos.le
    calc _ ≤ (1 / (L : ℝ)) * ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (Real.sqrt (2 * (L : ℝ)) * D) +
            (L : ℝ) * ((Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D)) :=
          mul_le_mul_of_nonneg_left (hdrop.trans (add_le_add hcs_bd le_rfl)) (div_nonneg zero_le_one hL_pos.le)
      _ = Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * D * (Real.sqrt (L : ℝ) / (L : ℝ)) +
            (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd * (D / Real.sqrt (L : ℝ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp [hL_pos.ne']
      _ = _ := by rw [hfrac]; ring
  have hnn_in : 0 ≤ sqT * (C_fwd / Real.sqrt (L : ℝ)) * D +
      (1 / (L : ℝ)) * ∑ j : Fin L, if k ≤ j.val then
        ((Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) * (frobNorm (ΔB j) + frobNorm (ΔW j)) +
         (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * (C_fwd / Real.sqrt (L : ℝ)) * D) else 0 :=
    add_nonneg (mul_nonneg (mul_nonneg hsqT_nn (div_nonneg hCf_nn (Real.sqrt_nonneg _))) hD_nn)
      (mul_nonneg (div_nonneg zero_le_one hL_pos.le) (Finset.sum_nonneg fun j _ => by
        split_ifs <;> first | exact hterm_nn j | exact le_rfl))
  calc Real.sqrt (tokNormSq (fun i => δ' k i - δ k i))
      ≤ Real.exp γ_bk * (sqT * (C_fwd / Real.sqrt (L : ℝ)) * D +
          (Real.sqrt 2 * (Lφ1 * Kg * R_δ + Lφ1 * R_W * R_δ * K_gB) +
            (Lφ2 * Kg * R_W * R_δ + Lφ1 * R_W * R_δ * K_gZ * LφZ) * C_fwd) * (D / Real.sqrt (L : ℝ))) :=
        hs.trans (mul_le_mul hexp (add_le_add le_rfl hsum_bd) hnn_in (Real.exp_pos _).le)
    _ = (C_δ / Real.sqrt (L : ℝ)) * D := by rw [hCδ]; ring

private lemma exactGrad_combine_le {T d L : ℕ} {ε R_W M_B β₀ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hMB : 0 ≤ M_B) (hβ_pos : 0 < β₀)
    (sqd sqT LφZ L_pZ L_pB L_AZ L_AB C_fwd R_δ C_δ b_W c_W a_B b_B c_B : ℝ)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (hsqT : sqT = Real.sqrt (T : ℝ))
    (hLpZ : L_pZ = 4 * sqd * M_B)
    (hLpB : L_pB = 2 * (d : ℝ))
    (hLAZ : L_AZ = 1 + 4 * (d : ℝ) * M_B)
    (hLAB : L_AB = 2 * (d : ℝ) * sqd)
    (hbW : b_W = sqT * R_δ * L_AB)
    (hcW : c_W = sqT * sqd * C_δ + sqT * R_δ * L_AZ * LφZ * C_fwd)
    (haB : a_B = 2 * (d : ℝ) * sqd * sqT * R_δ)
    (hbB : b_B = 2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd + L_pB))
    (hcB : c_B = 2 * (d : ℝ) * sqd * sqT * R_W * C_δ +
           sqT * (d : ℝ) * R_W * R_δ * (1 + L_AZ) * LφZ * C_fwd +
           2 * (d : ℝ) * sqd * sqT * R_W * R_δ * L_pZ * LφZ * C_fwd +
           4 * (d : ℝ) * sqT * R_W * R_δ * LφZ * C_fwd)
    (hβ : β₀ = 2 * (0 + b_W + c_W + a_B + b_B + c_B) + 1)
    (hsqd_nn : 0 ≤ sqd) (hsqT_nn : 0 ≤ sqT) (hLφZ_nn : 0 ≤ LφZ)
    (hLpZ_nn : 0 ≤ L_pZ) (hLpB_nn : 0 ≤ L_pB) (hLAZ_nn : 0 ≤ L_AZ) (hLAB_nn : 0 ≤ L_AB)
    (hCf_nn : 0 ≤ C_fwd) (hRδ_nn : 0 ≤ R_δ) (hCδ_nn : 0 ≤ C_δ)
    (X₀ YStar : Fin T → Euc d)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hZ_diff_le : ∀ k ≤ L,
      tokMax hT (fun j => rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k) j -
        rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k) j) ≤
      LφZ * tokMax hT (fun j => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k j -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k j))
    (hfwd_le : ∀ k ≤ L,
      tokMax hT (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i) ≤
      (C_fwd / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ))
    (hδ_bd : ∀ k ≤ L, Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar k)) ≤ R_δ)
    (hδ'_bd : ∀ k ≤ L, Real.sqrt (tokNormSq (deltaAt ε B' W' X₀ YStar k)) ≤ R_δ)
    (hδ_diff_le : ∀ k ≤ L,
      Real.sqrt (tokNormSq (fun i => deltaAt ε B' W' X₀ YStar k i - deltaAt ε B W X₀ YStar k i)) ≤
      (C_δ / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ)) :
    paramDist (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
      (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
    (β₀ / (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ΔB : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => B' ℓ - B ℓ
  let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W' ℓ - W ℓ
  set D := paramDist ΔB ΔW
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  let X := preNormAttnState ε (1 / (L : ℝ)) B W X₀
  let X' := preNormAttnState ε (1 / (L : ℝ)) B' W' X₀
  let δ := deltaAt ε B W X₀ YStar
  let δ' := deltaAt ε B' W' X₀ YStar
  have hlayer : ∀ ℓ : Fin L,
      frobNorm (exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
        (1 / (L : ℝ)) * (b_W * frobNorm (ΔB ℓ) + c_W * (D / Real.sqrt (L : ℝ))) ∧
      frobNorm (exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ) ≤
        (1 / (L : ℝ)) * (a_B * frobNorm (ΔW ℓ) + b_B * frobNorm (ΔB ℓ) + c_B * (D / Real.sqrt (L : ℝ))) := fun ℓ => by
    have ⟨hglW, hglB⟩ :
        frobNorm (exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
          (1 / (L : ℝ)) * (sqT * sqd * Real.sqrt (tokNormSq (fun i => δ' (ℓ.val + 1) i - δ (ℓ.val + 1) i)) +
            sqT * R_δ * (L_AB * frobNorm (ΔB ℓ) + L_AZ * tokMax hT (fun j => rnSeq ε (X' ℓ.val) j - rnSeq ε (X ℓ.val) j))) ∧
        frobNorm (exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ) ≤
          (1 / (L : ℝ)) * (2 * (d : ℝ) * sqd * sqT * R_δ * frobNorm (ΔW ℓ) +
            2 * (d : ℝ) * sqd * sqT * R_W * R_δ * (L_AB / sqd + L_pB) * frobNorm (ΔB ℓ) +
            2 * (d : ℝ) * sqd * sqT * R_W * Real.sqrt (tokNormSq (fun i => δ' (ℓ.val + 1) i - δ (ℓ.val + 1) i)) +
            (sqT * (d : ℝ) * R_W * R_δ * (1 + L_AZ) +
              2 * (d : ℝ) * sqd * sqT * R_W * R_δ * L_pZ +
              4 * (d : ℝ) * sqT * R_W * R_δ) * tokMax hT (fun j => rnSeq ε (X' ℓ.val) j - rnSeq ε (X ℓ.val) j)) := by
      rw [hLAB, hLAZ, hLpB, hLpZ, hsqT, hsqd]
      exact layerGrad_sub_le hT hd hL hε hMB hRW_pos.le hRδ_nn
        (B ℓ) (B' ℓ) (W ℓ) (W' ℓ) (X ℓ.val) (X' ℓ.val) (δ (ℓ.val + 1)) (δ' (ℓ.val + 1))
        (hB ℓ) (hW ℓ) (hδ_bd (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))
        (hδ'_bd (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt))
    have hdZ_ℓ : tokMax hT (fun j => rnSeq ε (X' ℓ.val) j - rnSeq ε (X ℓ.val) j) ≤
        LφZ * C_fwd * (D / Real.sqrt (L : ℝ)) :=
      (hZ_diff_le ℓ.val ℓ.isLt.le).trans
        ((mul_le_mul_of_nonneg_left (hfwd_le ℓ.val ℓ.isLt.le) hLφZ_nn).trans_eq (by ring))
    have hdδ_ℓ := (hδ_diff_le (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)).trans_eq
      (by ring : (C_δ / Real.sqrt (L : ℝ)) * D = C_δ * (D / Real.sqrt (L : ℝ)))
    refine ⟨hglW.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hL_pos.le)),
      hglB.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hL_pos.le))⟩
    · have h1 := mul_le_mul_of_nonneg_left hdδ_ℓ (mul_nonneg hsqT_nn hsqd_nn)
      have h2 := mul_le_mul_of_nonneg_left hdZ_ℓ (mul_nonneg (mul_nonneg hsqT_nn hRδ_nn) hLAZ_nn)
      rw [hbW, hcW]; linarith only [h1, h2]
    · have h1 := mul_le_mul_of_nonneg_left hdδ_ℓ
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRW_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hdZ_ℓ (add_nonneg (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hsqT_nn hd_pos.le) hRW_pos.le) hRδ_nn) (add_nonneg zero_le_one hLAZ_nn))
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRW_pos.le) hRδ_nn) hLpZ_nn))
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_pos.le) hsqT_nn) (mul_nonneg hRW_pos.le hRδ_nn)))
      rw [haB, hbB, hcB]; linarith only [h1, h2]
  have hsq_all : paramDistSq
        (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
        (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
      ((β₀ / (L : ℝ)) * D) ^ 2 := by
    have hpt : ∀ ℓ : Fin L,
        frobNorm (exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ) ^ 2 +
        frobNorm (exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ^ 2 ≤
        (1 / (L : ℝ)) ^ 2 * (3 * (a_B ^ 2 * frobNorm (ΔW ℓ) ^ 2 + b_B ^ 2 * frobNorm (ΔB ℓ) ^ 2 +
          c_B ^ 2 * (D ^ 2 / (L : ℝ))) + 2 * (b_W ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_W ^ 2 * (D ^ 2 / (L : ℝ)))) := fun ℓ => by
      have ⟨hw, hb⟩ := hlayer ℓ
      have hsqW := pow_le_pow_left₀ (M31.frobNorm_nonneg _) hw 2
      have hsqB := pow_le_pow_left₀ (M31.frobNorm_nonneg _) hb 2
      have hDsq : (D / Real.sqrt (L : ℝ)) ^ 2 = D ^ 2 / (L : ℝ) := by
        rw [div_pow, Real.sq_sqrt hL_pos.le]
      have hi2 : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by
        linarith only [sq_nonneg (x - y), show 2 * (x ^ 2 + y ^ 2) - (x + y) ^ 2 = (x - y) ^ 2 by ring]
      have hi3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
        linarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z),
          show 3 * (x ^ 2 + y ^ 2 + z ^ 2) - (x + y + z) ^ 2 = (x - y) ^ 2 + (y - z) ^ 2 + (x - z) ^ 2 by ring]
      rw [mul_pow] at hsqW hsqB
      have hw' : (b_W * frobNorm (ΔB ℓ) + c_W * (D / Real.sqrt (L : ℝ))) ^ 2 ≤
          2 * (b_W ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_W ^ 2 * (D ^ 2 / (L : ℝ))) := by
        have := hi2 (b_W * frobNorm (ΔB ℓ)) (c_W * (D / Real.sqrt (L : ℝ)))
        rw [mul_pow, mul_pow, hDsq] at this; exact this
      have hb' : (a_B * frobNorm (ΔW ℓ) + b_B * frobNorm (ΔB ℓ) + c_B * (D / Real.sqrt (L : ℝ))) ^ 2 ≤
          3 * (a_B ^ 2 * frobNorm (ΔW ℓ) ^ 2 + b_B ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_B ^ 2 * (D ^ 2 / (L : ℝ))) := by
        have := hi3 (a_B * frobNorm (ΔW ℓ)) (b_B * frobNorm (ΔB ℓ)) (c_B * (D / Real.sqrt (L : ℝ)))
        rw [mul_pow, mul_pow, mul_pow, hDsq] at this; exact this
      have hsum_sq : (b_W * frobNorm (ΔB ℓ) + c_W * (D / Real.sqrt (L : ℝ))) ^ 2 +
          (a_B * frobNorm (ΔW ℓ) + b_B * frobNorm (ΔB ℓ) + c_B * (D / Real.sqrt (L : ℝ))) ^ 2 ≤
          3 * (a_B ^ 2 * frobNorm (ΔW ℓ) ^ 2 + b_B ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_B ^ 2 * (D ^ 2 / (L : ℝ))) +
          2 * (b_W ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_W ^ 2 * (D ^ 2 / (L : ℝ))) := by linarith only [hw', hb']
      exact (add_le_add hsqB hsqW).trans (by
        calc (1 / (L : ℝ)) ^ 2 * (a_B * frobNorm (ΔW ℓ) + b_B * frobNorm (ΔB ℓ) + c_B * (D / Real.sqrt (L : ℝ))) ^ 2 +
              (1 / (L : ℝ)) ^ 2 * (b_W * frobNorm (ΔB ℓ) + c_W * (D / Real.sqrt (L : ℝ))) ^ 2
            = (1 / (L : ℝ)) ^ 2 * ((b_W * frobNorm (ΔB ℓ) + c_W * (D / Real.sqrt (L : ℝ))) ^ 2 +
              (a_B * frobNorm (ΔW ℓ) + b_B * frobNorm (ΔB ℓ) + c_B * (D / Real.sqrt (L : ℝ))) ^ 2) := by ring
          _ ≤ (1 / (L : ℝ)) ^ 2 * _ := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _))
    have hsum_le : paramDistSq
        (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
        (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
        (1 / (L : ℝ)) ^ 2 * (3 * a_B ^ 2 + 3 * b_B ^ 2 + 3 * c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2) * D ^ 2 := by
      calc paramDistSq _ _
          ≤ ∑ ℓ : Fin L, (1 / (L : ℝ)) ^ 2 * (3 * (a_B ^ 2 * frobNorm (ΔW ℓ) ^ 2 + b_B ^ 2 * frobNorm (ΔB ℓ) ^ 2 +
              c_B ^ 2 * (D ^ 2 / (L : ℝ))) + 2 * (b_W ^ 2 * frobNorm (ΔB ℓ) ^ 2 + c_W ^ 2 * (D ^ 2 / (L : ℝ)))) :=
            Finset.sum_le_sum fun ℓ _ => hpt ℓ
        _ = (1 / (L : ℝ)) ^ 2 * (3 * a_B ^ 2 * ∑ ℓ, frobNorm (ΔW ℓ) ^ 2 +
              (3 * b_B ^ 2 + 2 * b_W ^ 2) * ∑ ℓ, frobNorm (ΔB ℓ) ^ 2 +
              (3 * c_B ^ 2 + 2 * c_W ^ 2) * D ^ 2) := by
            rw [← Finset.mul_sum]; congr 1
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hL_pos.ne']; ring
        _ ≤ (1 / (L : ℝ)) ^ 2 * (3 * a_B ^ 2 + 3 * b_B ^ 2 + 3 * c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2) * D ^ 2 := by
            have hW_sum : ∑ ℓ : Fin L, frobNorm (ΔW ℓ) ^ 2 ≤ D ^ 2 := by
              rw [show D ^ 2 = paramDistSq ΔB ΔW from Real.sq_sqrt (paramDistSq_nonneg _ _)]
              exact Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_left (sq_nonneg _)
            have hB_sum : ∑ ℓ : Fin L, frobNorm (ΔB ℓ) ^ 2 ≤ D ^ 2 := by
              rw [show D ^ 2 = paramDistSq ΔB ΔW from Real.sq_sqrt (paramDistSq_nonneg _ _)]
              exact Finset.sum_le_sum fun ℓ _ => le_add_of_nonneg_right (sq_nonneg _)
            have hD_le :
                3 * a_B ^ 2 * ∑ ℓ, frobNorm (ΔW ℓ) ^ 2 +
                  (3 * b_B ^ 2 + 2 * b_W ^ 2) * ∑ ℓ, frobNorm (ΔB ℓ) ^ 2 +
                  (3 * c_B ^ 2 + 2 * c_W ^ 2) * D ^ 2 ≤
                (3 * a_B ^ 2 + 3 * b_B ^ 2 + 3 * c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2) * D ^ 2 := by
              have t1 := mul_le_mul_of_nonneg_left hW_sum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg a_B))
              have t2 := mul_le_mul_of_nonneg_left hB_sum (add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg b_B))
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg b_W)))
              linarith only [t1, t2, mul_nonneg (show 0 ≤ (3 : ℝ) * c_B ^ 2 + 2 * c_W ^ 2 by positivity) (sq_nonneg D)]
            exact (mul_le_mul_of_nonneg_left hD_le (sq_nonneg (1 / (L : ℝ)))).trans_eq (by ring)
    have hconst : 3 * a_B ^ 2 + 3 * b_B ^ 2 + 3 * c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2 ≤ β₀ ^ 2 := by
      have haB_nn : 0 ≤ a_B := by
        rw [haB]; exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRδ_nn
      have hbB_nn : 0 ≤ b_B := by
        rw [hbB]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRW_pos.le) hRδ_nn)
          (add_nonneg (div_nonneg hLAB_nn hsqd_nn) hLpB_nn)
      have hcB_nn : 0 ≤ c_B := by
        rw [hcB]
        exact add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRW_pos.le) hCδ_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hsqT_nn hd_pos.le) hRW_pos.le) hRδ_nn) (add_nonneg zero_le_one hLAZ_nn)) hLφZ_nn) hCf_nn))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd_pos.le) hsqd_nn) hsqT_nn) hRW_pos.le) hRδ_nn) hLpZ_nn) hLφZ_nn) hCf_nn))
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd_pos.le) hsqT_nn) hRW_pos.le) hRδ_nn) hLφZ_nn) hCf_nn)
      have hbW_nn : 0 ≤ b_W := by rw [hbW]; exact mul_nonneg (mul_nonneg hsqT_nn hRδ_nn) hLAB_nn
      have hcW_nn : 0 ≤ c_W := by
        rw [hcW]; exact add_nonneg (mul_nonneg (mul_nonneg hsqT_nn hsqd_nn) hCδ_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hsqT_nn hRδ_nn) hLAZ_nn) hLφZ_nn) hCf_nn)
      rw [hβ]
      have hsq_pos : 3 * a_B ^ 2 + 3 * b_B ^ 2 + 3 * c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2 ≤
          4 * (a_B + b_B + c_B + b_W + c_W) ^ 2 := by
        have hcross : 0 ≤ a_B * b_B + a_B * c_B + a_B * b_W + a_B * c_W +
            b_B * c_B + b_B * b_W + b_B * c_W + c_B * b_W + c_B * c_W + b_W * c_W := by
          repeat (first | apply add_nonneg | exact mul_nonneg (by assumption) (by assumption))
        have h1 : 0 ≤ a_B ^ 2 + b_B ^ 2 + c_B ^ 2 + 2 * b_W ^ 2 + 2 * c_W ^ 2 := by positivity
        linarith only [hcross, h1, show 4 * (a_B + b_B + c_B + b_W + c_W) ^ 2 =
          4 * (a_B ^ 2 + b_B ^ 2 + c_B ^ 2 + b_W ^ 2 + c_W ^ 2) +
          8 * (a_B * b_B + a_B * c_B + a_B * b_W + a_B * c_W +
            b_B * c_B + b_B * b_W + b_B * c_W + c_B * b_W + c_B * c_W + b_W * c_W) by ring]
      have hs0 : 0 ≤ a_B + b_B + c_B + b_W + c_W := by linarith only [haB_nn, hbB_nn, hcB_nn, hbW_nn, hcW_nn]
      have hsq2 : 4 * (a_B + b_B + c_B + b_W + c_W) ^ 2 ≤ (2 * (0 + b_W + c_W + a_B + b_B + c_B) + 1) ^ 2 := by
        have heq_sq : (2 * (0 + b_W + c_W + a_B + b_B + c_B) + 1) ^ 2 =
            4 * (a_B + b_B + c_B + b_W + c_W) ^ 2 + 4 * (a_B + b_B + c_B + b_W + c_W) + 1 := by ring
        linarith only [heq_sq, hs0]
      exact hsq_pos.trans hsq2
    exact hsum_le.trans (by
      calc _ ≤ (1 / (L : ℝ)) ^ 2 * β₀ ^ 2 * D ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (sq_nonneg _)) (sq_nonneg _)
        _ = ((β₀ / (L : ℝ)) * D) ^ 2 := by ring)
  have hsr := Real.sqrt_le_sqrt hsq_all
  rwa [Real.sqrt_sq (mul_nonneg (div_nonneg hβ_pos.le hL_pos.le) hD_nn)] at hsr

private lemma exactGrad_X_lo {T d L : ℕ} {ε R_W sqd : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hRW_pos : 0 < R_W)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (X₀ : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) :
    ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖ := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  intro k hk i
  have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B W hW X₀ k hk
  have hkL : (k : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hk)
  have hdi : ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i - X₀ i‖ ≤ R_W * sqd :=
    ((norm_le_tokMax hT _ i).trans hd0).trans (by
      rw [hsqd]
      calc ((k : ℝ) / (L : ℝ)) * R_W * Real.sqrt (d : ℝ) ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkL hRW_pos.le) (Real.sqrt_nonneg _)
        _ = R_W * Real.sqrt (d : ℝ) := by ring)
  have htri := norm_sub_norm_le (X₀ i) (X₀ i - preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i)
  rw [sub_sub_cancel, norm_sub_rev] at htri
  rw [hsqd] at hdi ⊢; linarith only [htri, hdi, hX₀_lo i]

private lemma rnSeq_tokMax_lip {T d : ℕ} {ε R_W sqd Lφ1 LφZ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε) (hRW_lt : R_W < 1)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (hLφ1 : Lφ1 = 1 / Real.sqrt ((1 - R_W) ^ 2 + ε))
    (hLφZ : LφZ = 2 * Lφ1)
    (hsqd_nn : 0 ≤ sqd) (hLφZ_nn : 0 ≤ LφZ)
    (X X' : Fin T → Euc d)
    (hX_lo : ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖X i‖)
    (hX'_lo : ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖X' i‖) :
    tokMax hT (fun j => rnSeq ε X' j - rnSeq ε X j) ≤
      LφZ * tokMax hT (fun j => X' j - X j) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc0_pos : 0 < (1 - R_W) ^ 2 := by nlinarith only [hRW_lt]
  rw [tokMax_le_iff]; intro j
  have h1 : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X j‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg (by linarith only [hRW_lt]) hsqd_nn) (hX_lo j) 2
    rwa [mul_pow, hsqd, Real.sq_sqrt hd_pos.le] at this
  have h2 : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X' j‖ ^ 2 := by
    have := pow_le_pow_left₀ (mul_nonneg (by linarith only [hRW_lt]) hsqd_nn) (hX'_lo j) 2
    rwa [mul_pow, hsqd, Real.sq_sqrt hd_pos.le] at this
  have hlip := norm_rmsNormEps_sub_le_two hd hε hc0_pos h1 h2
  rw [show 2 / Real.sqrt ((1 - R_W) ^ 2 + ε) = LφZ by rw [hLφZ, hLφ1]; ring] at hlip
  dsimp only [rnSeq]
  exact hlip.trans (mul_le_mul_of_nonneg_left (norm_le_tokMax hT (fun i => X' i - X i) j) hLφZ_nn)

private lemma exactGrad_Z_diff_le {T d L : ℕ} {ε R_W sqd Lφ1 LφZ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε) (hRW_lt : R_W < 1)
    (hsqd : sqd = Real.sqrt (d : ℝ))
    (hLφ1 : Lφ1 = 1 / Real.sqrt ((1 - R_W) ^ 2 + ε))
    (hLφZ : LφZ = 2 * Lφ1)
    (hsqd_nn : 0 ≤ sqd) (hLφZ_nn : 0 ≤ LφZ)
    (X₀ : Fin T → Euc d) (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hX_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hX'_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i‖) :
    ∀ k ≤ L,
      tokMax hT (fun j => rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k) j -
        rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k) j) ≤
      LφZ * tokMax hT (fun j => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k j -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k j) :=
  fun k hk => rnSeq_tokMax_lip hT hd hε hRW_lt hsqd hLφ1 hLφZ hsqd_nn hLφZ_nn
    (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k)
    (preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k)
    (hX_lo k hk) (hX'_lo k hk)

private lemma exactGrad_delta_bd {T d L : ℕ} {ε R_W M_B R_r sqd sqT Lφ1 Kg γ_bk R_δ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B)
    (hsqd : sqd = Real.sqrt (d : ℝ)) (hsqT : sqT = Real.sqrt (T : ℝ))
    (hLφ1 : Lφ1 = 1 / Real.sqrt ((1 - R_W) ^ 2 + ε))
    (hKg : Kg = sqT + 2 * (d : ℝ) * M_B * (1 + sqT))
    (hγb : γ_bk = Lφ1 * Kg * R_W) (hRδ : R_δ = Real.exp γ_bk * R_r)
    (X₀ YStar : Fin T → Euc d) (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hX_lo : ∀ k ≤ L, ∀ i : Fin T, (1 - R_W) * sqd ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i‖)
    (hr_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) ≤ R_r) :
    ∀ k ≤ L, Real.sqrt (tokNormSq (deltaAt ε B W X₀ YStar k)) ≤ R_δ := fun k hk => by
  have h := (backprop_delta_bounds hT hd hL hε hRW_pos.le hRW_lt hMB (Nat.cast_nonneg T) B W X₀ YStar
    hB hW (fun j hj i => by rw [← hsqd]; exact hX_lo j hj.le i) (fun ℓ => colMaxProb_le_T hT _ _) k hk).1.trans
    (mul_le_mul_of_nonneg_left hr_le (Real.exp_pos _).le)
  rwa [hRδ, hγb, hLφ1, hKg, hsqT]

set_option maxHeartbeats 400000 in
set_option profiler true in
private theorem exactGrad_lipschitz_from_spec {T d L : ℕ} {ε R_W M_B R_r β₀ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hW' : ∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B) (hB' : ∀ ℓ : Fin L, frobNorm (B' ℓ) ≤ M_B)
    (hr_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) ≤ R_r)
    (hr'_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ L i - YStar i)) ≤ R_r)
    (c : SmoothConsts) (s : SmoothConstsSpec T d ε R_W M_B R_r c)
    (hβ : β₀ = 2 * (0 + c.b_W + c.c_W + c.a_B + c.b_B + c.c_B) + 1)
    (hβ_pos : 0 < β₀) :
    paramDist (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
      (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
    (β₀ / (L : ℝ)) *
      paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqd_nn : 0 ≤ c.sqd := by rw [s.hsqd]; exact Real.sqrt_nonneg _
  have hsqT_nn : 0 ≤ c.sqT := by rw [s.hsqT]; exact Real.sqrt_nonneg _
  have hLφ1_nn : 0 ≤ c.Lφ1 := by rw [s.hLφ1]; exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hLφZ_nn : 0 ≤ c.LφZ := by rw [s.hLφZ]; exact mul_nonneg (by norm_num) hLφ1_nn
  have hLφ2_nn : 0 ≤ c.Lφ2 := by
    rw [s.hLφ2]; exact div_nonneg (by norm_num) (mul_nonneg hsqd_nn (add_nonneg (sq_nonneg _) hε.le))
  have hLpZ_nn : 0 ≤ c.L_pZ := by rw [s.hLpZ]; exact mul_nonneg (mul_nonneg (by norm_num) hsqd_nn) hMB
  have hLpB_nn : 0 ≤ c.L_pB := by rw [s.hLpB]; exact mul_nonneg (by norm_num) hd_pos.le
  have hLAZ_nn : 0 ≤ c.L_AZ := by rw [s.hLAZ]; exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hMB)
  have hLAB_nn : 0 ≤ c.L_AB := by rw [s.hLAB]; exact mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hsqd_nn
  have hγf_nn : 0 ≤ c.γ_fwd := by rw [s.hγf]; exact mul_nonneg (mul_nonneg hRW_pos.le hLAZ_nn) hLφZ_nn
  have hCf_nn : 0 ≤ c.C_fwd := by
    rw [s.hCf]; exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
      (add_nonneg hsqd_nn (mul_nonneg hRW_pos.le hLAB_nn))
  have hKg_nn : 0 ≤ c.Kg := by
    rw [s.hKg]; exact add_nonneg hsqT_nn
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hMB) (add_nonneg zero_le_one hsqT_nn))
  have hγb_nn : 0 ≤ c.γ_bk := by rw [s.hγb]; exact mul_nonneg (mul_nonneg hLφ1_nn hKg_nn) hRW_pos.le
  have hRδ_nn : 0 ≤ c.R_δ := by rw [s.hRδ]; exact mul_nonneg (Real.exp_pos _).le hRr
  have hKgB_nn : 0 ≤ c.K_gB := by
    rw [s.hKgB]; exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn)
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hMB))) hLpB_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn) hMB) hsqd_nn) hLAB_nn))
      (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn) hd_pos.le)
  have hKgZ_nn : 0 ≤ c.K_gZ := by
    rw [s.hKgZ]; exact add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn)
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hd_pos.le) hMB))) hLpZ_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn) hMB) hsqd_nn)
        (add_nonneg zero_le_one hLAZ_nn)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsqT_nn) hsqd_nn) hMB)
  have hCδ_nn : 0 ≤ c.C_δ := by
    rw [s.hCδ]; exact mul_nonneg (Real.exp_pos _).le (add_nonneg (add_nonneg
      (mul_nonneg hsqT_nn hCf_nn)
      (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hKg_nn) hRδ_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgB_nn))))
      (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLφ2_nn hKg_nn) hRW_pos.le) hRδ_nn)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hLφ1_nn hRW_pos.le) hRδ_nn) hKgZ_nn) hLφZ_nn)) hCf_nn))
  have hX_lo := exactGrad_X_lo hT hd hL hε hRW_pos s.hsqd X₀ hX₀_lo B W hW
  have hX'_lo := exactGrad_X_lo hT hd hL hε hRW_pos s.hsqd X₀ hX₀_lo B' W' hW'
  have hZ_diff_le := exactGrad_Z_diff_le hT hd hε hRW_lt s.hsqd s.hLφ1 s.hLφZ hsqd_nn hLφZ_nn
    X₀ B W B' W' hX_lo hX'_lo
  have hfwd_le : ∀ k ≤ L,
      tokMax hT (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ k i -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i) ≤
      (c.C_fwd / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) :=
    exactGrad_fwd_diff_le hT hd hL hε hRW_pos hMB
      c.sqd c.LφZ c.L_AZ c.L_AB c.γ_fwd c.C_fwd s.hsqd s.hLAZ s.hLAB s.hγf s.hCf
      hsqd_nn hLφZ_nn hLAZ_nn hLAB_nn hγf_nn X₀ B W B' W' hW hB hZ_diff_le
  have hδ_bd := exactGrad_delta_bd hT hd hL hε hRW_pos hRW_lt hMB
    s.hsqd s.hsqT s.hLφ1 s.hKg s.hγb s.hRδ X₀ YStar B W hW hB hX_lo hr_le
  have hδ'_bd := exactGrad_delta_bd hT hd hL hε hRW_pos hRW_lt hMB
    s.hsqd s.hsqT s.hLφ1 s.hKg s.hγb s.hRδ X₀ YStar B' W' hW' hB' hX'_lo hr'_le
  have hδ_diff_le : ∀ k ≤ L,
      Real.sqrt (tokNormSq (fun i => deltaAt ε B' W' X₀ YStar k i - deltaAt ε B W X₀ YStar k i)) ≤
      (c.C_δ / Real.sqrt (L : ℝ)) * paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) :=
    exactGrad_bwd_diff_le hT hd hL hε hRW_pos hRW_lt hMB hRr
      c.sqd c.sqT c.Lφ1 c.LφZ c.Lφ2 c.L_pZ c.L_pB c.L_AZ c.L_AB c.C_fwd c.Kg c.γ_bk c.R_δ c.K_gB c.K_gZ c.C_δ
      s.hsqd s.hsqT s.hLφ1 s.hLφ2 s.hLpZ s.hLpB s.hLAZ s.hLAB s.hKg s.hγb s.hKgB s.hKgZ s.hCδ
      hsqd_nn hsqT_nn hLφ1_nn hLφZ_nn hLφ2_nn hCf_nn hKg_nn hγb_nn hRδ_nn hKgB_nn hKgZ_nn
      X₀ YStar B W B' W' hW hW' hB hB' hX_lo hX'_lo hZ_diff_le hfwd_le hδ_bd hδ'_bd
  exact exactGrad_combine_le hT hd hL hε hRW_pos hMB hβ_pos
    c.sqd c.sqT c.LφZ c.L_pZ c.L_pB c.L_AZ c.L_AB c.C_fwd c.R_δ c.C_δ c.b_W c.c_W c.a_B c.b_B c.c_B
    s.hsqd s.hsqT s.hLpZ s.hLpB s.hLAZ s.hLAB s.hbW s.hcW s.haB s.hbB s.hcB hβ
    hsqd_nn hsqT_nn hLφZ_nn hLpZ_nn hLpB_nn hLAZ_nn hLAB_nn hCf_nn hRδ_nn hCδ_nn
    X₀ YStar B W B' W' hW hB hZ_diff_le hfwd_le hδ_bd hδ'_bd hδ_diff_le

/-- **A44 Theorem 3 (Full-Stack `(β₀ / L)`-Smoothness on the Parameter Ball)**:
For ALL `T, d, L ≥ 1`, ALL `ε > 0`, `0 < R_W < 1`, `0 ≤ M_B`, and ANY `(B, W), (B', W')` inside
`{‖W_ℓ‖_F ≤ R_W, ‖B_ℓ‖_F ≤ M_B}` (with `‖X_{0,i}‖ ≥ √d` and `‖r‖₂ ≤ R_r`):
`paramDist (∇B' - ∇B) (∇W' - ∇W) ≤ (smoothConst0 T d ε R_W M_B R_r / L) * paramDist (B' - B) (W' - W)`. -/
theorem exactGrad_lipschitz_on_ball {T d L : ℕ} {ε R_W M_B R_r : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (B W B' W' : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hW' : ∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R_W)
    (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B) (hB' : ∀ ℓ : Fin L, frobNorm (B' ℓ) ≤ M_B)
    (hr_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) ≤ R_r)
    (hr'_le : Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B' W' X₀ L i - YStar i)) ≤ R_r) :
    paramDist (fun ℓ => exactGradB ε B' W' X₀ YStar ℓ - exactGradB ε B W X₀ YStar ℓ)
      (fun ℓ => exactGradW ε B' W' X₀ YStar ℓ - exactGradW ε B W X₀ YStar ℓ) ≤
    (smoothConst0 T d ε R_W M_B R_r / (L : ℝ)) *
      paramDist (fun ℓ => B' ℓ - B ℓ) (fun ℓ => W' ℓ - W ℓ) :=
  exactGrad_lipschitz_from_spec hT hd hL hε hRW_pos hRW_lt hMB hRr X₀ YStar hX₀_lo B W B' W'
    hW hW' hB hB' hr_le hr'_le
    (mkSmoothConsts T d ε R_W M_B R_r) (mkSmoothConsts_spec T d ε R_W M_B R_r)
    (mkSmoothConsts_spec T d ε R_W M_B R_r).hβ
    (smoothConst0_pos T d hε hRW_pos.le hMB hRr)

/-- **A44 Descent Lemma (`L`-Scaled Smooth Descent Step)**:
If the entire line segment from `(B, W)` to `(B - η ∇B, W - η ∇W)` stays in the ball `ℬ`
and `0 < η ≤ L / β₀`, then `L(B - η ∇B, W - η ∇W) ≤ L(B, W) - (η / 2) ‖∇L(B, W)‖²`. -/
theorem preNorm_attn_gd_descent_step {T d L : ℕ} {ε R_W M_B R_r η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hMB : 0 ≤ M_B) (hRr : 0 ≤ R_r)
    (hη_pos : 0 < η) (hη_le : η ≤ (L : ℝ) / smoothConst0 T d ε R_W M_B R_r)
    (X₀ YStar : Fin T → Euc d) (hX₀_lo : ∀ i : Fin T, Real.sqrt (d : ℝ) ≤ ‖X₀ i‖)
    (hRr_ball : Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) +
      Real.sqrt (tokNormSq YStar) ≤ R_r)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R_W) (hB : ∀ ℓ : Fin L, frobNorm (B ℓ) ≤ M_B)
    (hW' : ∀ ℓ : Fin L, frobNorm (W ℓ - η • exactGradW ε B W X₀ YStar ℓ) ≤ R_W)
    (hB' : ∀ ℓ : Fin L, frobNorm (B ℓ - η • exactGradB ε B W X₀ YStar ℓ) ≤ M_B) :
    let gB := exactGradB ε B W X₀ YStar
    let gW := exactGradW ε B W X₀ YStar
    preNormAttnLoss ε (fun ℓ => B ℓ - η • gB ℓ) (fun ℓ => W ℓ - η • gW ℓ) X₀ YStar ≤
      preNormAttnLoss ε B W X₀ YStar - (η / 2) * paramDistSq gB gW := by
  intro gB gW
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  set β₀ := smoothConst0 T d ε R_W M_B R_r
  have hβ₀_pos : 0 < β₀ := smoothConst0_pos T d hε hRW_pos.le hMB hRr
  let ΔB : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => (-η) • gB ℓ
  let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => (-η) • gW ℓ
  let Bf : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ := fun τ ℓ => B ℓ + τ • ΔB ℓ
  let Wf : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ := fun τ ℓ => W ℓ + τ • ΔW ℓ
  have hseg_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∀ ℓ : Fin L, frobNorm (Wf τ ℓ) ≤ R_W) ∧ (∀ ℓ : Fin L, frobNorm (Bf τ ℓ) ≤ M_B) := by
    intro τ hτ
    constructor <;> intro ℓ
    · have hcv : Wf τ ℓ = (1 - τ) • W ℓ + τ • (W ℓ - η • gW ℓ) := by
        ext i j; dsimp only [Wf, ΔW]; simp; ring
      rw [hcv]
      calc frobNorm _ ≤ frobNorm ((1 - τ) • W ℓ) + frobNorm (τ • (W ℓ - η • gW ℓ)) := M31.frobNorm_add_le _ _
        _ = (1 - τ) * frobNorm (W ℓ) + τ * frobNorm (W ℓ - η • gW ℓ) := by
            rw [frobNorm_smul, frobNorm_smul, abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1]
        _ ≤ (1 - τ) * R_W + τ * R_W := add_le_add (mul_le_mul_of_nonneg_left (hW ℓ) (by linarith [hτ.2]))
            (mul_le_mul_of_nonneg_left (hW' ℓ) hτ.1)
        _ = R_W := by ring
    · have hcv : Bf τ ℓ = (1 - τ) • B ℓ + τ • (B ℓ - η • gB ℓ) := by
        ext i j; dsimp only [Bf, ΔB]; simp; ring
      rw [hcv]
      calc frobNorm _ ≤ frobNorm ((1 - τ) • B ℓ) + frobNorm (τ • (B ℓ - η • gB ℓ)) := M31.frobNorm_add_le _ _
        _ = (1 - τ) * frobNorm (B ℓ) + τ * frobNorm (B ℓ - η • gB ℓ) := by
            rw [frobNorm_smul, frobNorm_smul, abs_of_nonneg (by linarith [hτ.2]), abs_of_nonneg hτ.1]
        _ ≤ (1 - τ) * M_B + τ * M_B := add_le_add (mul_le_mul_of_nonneg_left (hB ℓ) (by linarith [hτ.2]))
            (mul_le_mul_of_nonneg_left (hB' ℓ) hτ.1)
        _ = M_B := by ring
  have hr_of_ball : ∀ (B1 W1 : Fin L → Matrix (Fin d) (Fin d) ℝ),
      (∀ ℓ, frobNorm (W1 ℓ) ≤ R_W) →
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ L i - YStar i)) ≤ R_r := by
    intro B1 W1 hW1
    have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B1 W1 hW1 X₀ L le_rfl
    have hX_bd : tokMax hT (preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ L) ≤
        tokMax hT X₀ + R_W * Real.sqrt (d : ℝ) := by
      rw [tokMax_le_iff]; intro i
      have htri := norm_add_le (X₀ i) (preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ L i - X₀ i)
      rw [add_sub_cancel] at htri
      have hd_i := (norm_le_tokMax hT _ i).trans hd0
      rw [div_self hL_pos.ne', one_mul] at hd_i
      linarith [norm_le_tokMax hT X₀ i]
    exact (sqrt_tokNormSq_sub_le _ YStar).trans
      ((add_le_add ((sqrt_tokNormSq_le_sqrt_T_mul_tokMax hT _).trans
        (mul_le_mul_of_nonneg_left hX_bd (Real.sqrt_nonneg _))) le_rfl).trans hRr_ball)
  let h : ℝ → ℝ := fun τ =>
    preNormAttnLoss ε (Bf τ) (Wf τ) X₀ YStar -
    preNormAttnLoss ε B W X₀ YStar +
    τ * η * paramDistSq gB gW -
    (β₀ / (2 * (L : ℝ))) * τ ^ 2 * η ^ 2 * paramDistSq gB gW
  have hh_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h
        (∑ ℓ : Fin L, (frobInner (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) (ΔB ℓ) +
          frobInner (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) (ΔW ℓ)) -
          (β₀ / (L : ℝ)) * τ * η ^ 2 * paramDistSq gB gW) τ := by
    intro τ _
    have hloss_d := hasDerivAt_preNormAttnLoss_line hT hd hL hε B W ΔB ΔW X₀ YStar τ
    have hlin_d : HasDerivAt (fun s => s * η * paramDistSq gB gW) (η * paramDistSq gB gW) τ := by
      have := (hasDerivAt_id τ).mul_const (η * paramDistSq gB gW)
      simpa only [mul_assoc] using this.congr_deriv (by ring)
    have hquad_d : HasDerivAt (fun s => (β₀ / (2 * (L : ℝ))) * s ^ 2 * η ^ 2 * paramDistSq gB gW)
        ((β₀ / (L : ℝ)) * τ * η ^ 2 * paramDistSq gB gW) τ := by
      have := ((hasDerivAt_pow 2 τ).const_mul (β₀ / (2 * (L : ℝ)))).mul_const (η ^ 2 * paramDistSq gB gW)
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by ring)).congr_deriv ?_
      field_simp [hL_pos.ne']; ring
    refine (((hloss_d.sub_const _).add hlin_d).sub hquad_d).congr_deriv ?_
    have h0 : η * paramDistSq gB gW =
        -(∑ ℓ : Fin L, (frobInner (gB ℓ) (ΔB ℓ) + frobInner (gW ℓ) (ΔW ℓ))) := by
      have hself : ∀ (M : Matrix (Fin d) (Fin d) ℝ), frobInner M ((-η) • M) = -η * frobNorm M ^ 2 := fun M => by
        rw [frobInner_comm', frobInner_smul_left', frobInner_comm']; unfold frobNorm
        rw [Real.sq_sqrt (by rw [frobInner_eq_sum]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)]
      simp_rw [ΔB, ΔW, hself]; unfold paramDistSq
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by ring
    rw [h0, sub_eq_add_neg (∑ ℓ, _), ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [frobInner_sub_left', frobInner_sub_left']; ring
  have hh_nonpos : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (∑ ℓ : Fin L, (frobInner (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) (ΔB ℓ) +
        frobInner (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) (ΔW ℓ)) -
        (β₀ / (L : ℝ)) * τ * η ^ 2 * paramDistSq gB gW) ≤ 0 := by
    intro τ hτ
    have ⟨hWτ, hBτ⟩ := hseg_ball τ hτ
    have hlip := exactGrad_lipschitz_on_ball hT hd hL hε hRW_pos hRW_lt hMB hRr X₀ YStar hX₀_lo
      B W (Bf τ) (Wf τ) hW hWτ hB hBτ (hr_of_ball B W hW) (hr_of_ball (Bf τ) (Wf τ) hWτ)
    have hcs : ∑ ℓ : Fin L, (frobInner (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) (ΔB ℓ) +
        frobInner (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) (ΔW ℓ)) ≤
        paramDist (fun ℓ => exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ)
          (fun ℓ => exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) * paramDist ΔB ΔW := by
      have h1 : ∑ ℓ : Fin L, (frobInner (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) (ΔB ℓ) +
          frobInner (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) (ΔW ℓ)) ≤
          ∑ ℓ : Fin L, (frobNorm (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) * frobNorm (ΔB ℓ) +
            frobNorm (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) * frobNorm (ΔW ℓ)) :=
        Finset.sum_le_sum fun ℓ _ => add_le_add ((le_abs_self _).trans (abs_frobInner_le _ _))
          ((le_abs_self _).trans (abs_frobInner_le _ _))
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L ⊕ Fin L))
        (Sum.elim (fun ℓ => frobNorm (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ))
          (fun ℓ => frobNorm (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ)))
        (Sum.elim (fun ℓ => frobNorm (ΔB ℓ)) (fun ℓ => frobNorm (ΔW ℓ)))
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h2
      have hsr := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_sq (add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (M31.frobNorm_nonneg _) (M31.frobNorm_nonneg _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (M31.frobNorm_nonneg _) (M31.frobNorm_nonneg _))),
        Real.sqrt_mul (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hsr
      have heq_sum : ∑ ℓ, (frobNorm (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) * frobNorm (ΔB ℓ) +
          frobNorm (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) * frobNorm (ΔW ℓ)) =
          (∑ ℓ, frobNorm (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) * frobNorm (ΔB ℓ)) +
          (∑ ℓ, frobNorm (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) * frobNorm (ΔW ℓ)) := Finset.sum_add_distrib
      have heq_pd1 : (∑ ℓ, frobNorm (exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ) ^ 2) +
          (∑ ℓ, frobNorm (exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) ^ 2) =
          paramDistSq (fun ℓ => exactGradB ε (Bf τ) (Wf τ) X₀ YStar ℓ - gB ℓ)
            (fun ℓ => exactGradW ε (Bf τ) (Wf τ) X₀ YStar ℓ - gW ℓ) := by
        unfold paramDistSq; exact (Finset.sum_add_distrib).symm
      have heq_pd2 : (∑ ℓ, frobNorm (ΔB ℓ) ^ 2) + (∑ ℓ, frobNorm (ΔW ℓ) ^ 2) = paramDistSq ΔB ΔW := by
        unfold paramDistSq; exact (Finset.sum_add_distrib).symm
      rw [heq_pd1, heq_pd2] at hsr
      exact h1.trans (by rw [heq_sum]; exact hsr)
    have hpd_τ : paramDistSq (fun ℓ => Bf τ ℓ - B ℓ) (fun ℓ => Wf τ ℓ - W ℓ) =
        τ ^ 2 * η ^ 2 * paramDistSq gB gW := by
      unfold paramDistSq
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by
        dsimp only
        have h1 : Bf τ ℓ - B ℓ = (-(τ * η)) • gB ℓ := by ext i j; dsimp only [Bf, ΔB]; simp; ring
        have h2 : Wf τ ℓ - W ℓ = (-(τ * η)) • gW ℓ := by ext i j; dsimp only [Wf, ΔW]; simp; ring
        rw [h1, h2, frobNorm_smul, frobNorm_smul, mul_pow, mul_pow, sq_abs]; ring
    have hpd_Δ : paramDistSq ΔB ΔW = η ^ 2 * paramDistSq gB gW := by
      unfold paramDistSq; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ℓ _ => by
        dsimp only [ΔB, ΔW]; rw [frobNorm_smul, frobNorm_smul, mul_pow, mul_pow, sq_abs]; ring
    have hpd_τ_rt : paramDist (fun ℓ => Bf τ ℓ - B ℓ) (fun ℓ => Wf τ ℓ - W ℓ) =
        τ * (η * paramDist gB gW) := by
      unfold paramDist; rw [hpd_τ, show τ ^ 2 * η ^ 2 * paramDistSq gB gW = (τ * η) ^ 2 * paramDistSq gB gW by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hτ.1 hη_pos.le)]; ring
    have hpd_Δ_rt : paramDist ΔB ΔW = η * paramDist gB gW := by
      unfold paramDist; rw [hpd_Δ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hη_pos.le]
    rw [hpd_τ_rt] at hlip; rw [hpd_Δ_rt] at hcs
    have hmul := mul_le_mul_of_nonneg_right hlip (mul_nonneg hη_pos.le (Real.sqrt_nonneg (paramDistSq gB gW)))
    have hsq_eq : Real.sqrt (paramDistSq gB gW) * Real.sqrt (paramDistSq gB gW) = paramDistSq gB gW :=
      Real.mul_self_sqrt (paramDistSq_nonneg gB gW)
    have hrhs : (smoothConst0 T d ε R_W M_B R_r / (L : ℝ)) * (τ * (η * paramDist gB gW)) * (η * paramDist gB gW) =
        (β₀ / (L : ℝ)) * τ * η ^ 2 * paramDistSq gB gW := by
      unfold paramDist
      calc (smoothConst0 T d ε R_W M_B R_r / (L : ℝ)) * (τ * (η * Real.sqrt (paramDistSq gB gW))) *
              (η * Real.sqrt (paramDistSq gB gW))
          = (β₀ / (L : ℝ)) * τ * η ^ 2 *
              (Real.sqrt (paramDistSq gB gW) * Real.sqrt (paramDistSq gB gW)) := by dsimp only [β₀]; ring
        _ = (β₀ / (L : ℝ)) * τ * η ^ 2 * paramDistSq gB gW := by rw [hsq_eq]
    exact sub_nonpos.mpr (hcs.trans (hmul.trans_eq hrhs))
  have hanti : AntitoneOn h (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun τ hτ => (hh_deriv τ hτ).continuousAt.continuousWithinAt)
      (fun τ hτ => (hh_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by rw [(hh_deriv τ (interior_subset hτ)).deriv]; exact hh_nonpos τ (interior_subset hτ))
  have h10 : h 1 ≤ h 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have h0_eq : h 0 = 0 := by dsimp only [h, Bf, Wf]; simp
  have h1_eq : h 1 = preNormAttnLoss ε (fun ℓ => B ℓ - η • gB ℓ) (fun ℓ => W ℓ - η • gW ℓ) X₀ YStar -
      preNormAttnLoss ε B W X₀ YStar + η * paramDistSq gB gW -
      (β₀ / (2 * (L : ℝ))) * η ^ 2 * paramDistSq gB gW := by
    dsimp only [h, Bf, Wf, ΔB, ΔW]
    have hB1 : (fun ℓ => B ℓ + (1 : ℝ) • (-η) • gB ℓ) = fun ℓ => B ℓ - η • gB ℓ := by
      funext ℓ; ext i j; simp [sub_eq_add_neg]
    have hW1 : (fun ℓ => W ℓ + (1 : ℝ) • (-η) • gW ℓ) = fun ℓ => W ℓ - η • gW ℓ := by
      funext ℓ; ext i j; simp [sub_eq_add_neg]
    rw [hB1, hW1]; ring
  rw [h0_eq, h1_eq] at h10
  have hηβ : β₀ / (2 * (L : ℝ)) * η ≤ 1 / 2 := by
    have : β₀ * η ≤ (L : ℝ) := by
      calc β₀ * η ≤ β₀ * ((L : ℝ) / β₀) := mul_le_mul_of_nonneg_left hη_le hβ₀_pos.le
        _ = (L : ℝ) := by field_simp [hβ₀_pos.ne']
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hpd_nn := paramDistSq_nonneg gB gW
  have hterm : (β₀ / (2 * (L : ℝ))) * η ^ 2 * paramDistSq gB gW ≤ (1 / 2) * η * paramDistSq gB gW := by
    calc (β₀ / (2 * (L : ℝ))) * η ^ 2 * paramDistSq gB gW
        = (β₀ / (2 * (L : ℝ)) * η) * (η * paramDistSq gB gW) := by ring
      _ ≤ (1 / 2) * (η * paramDistSq gB gW) := mul_le_mul_of_nonneg_right hηβ (mul_nonneg hη_pos.le hpd_nn)
      _ = _ := by ring
  linarith

/-- Joint `(B, W)` GD iterate for Pre-Norm `RMSNorm_ε` multi-token self-attention. -/
noncomputable def jointGDState {T d L : ℕ} (ε η : ℝ)
    (B₀ W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) :
    ℕ → (Fin L → Matrix (Fin d) (Fin d) ℝ) × (Fin L → Matrix (Fin d) (Fin d) ℝ)
  | 0 => (B₀, W₀)
  | t + 1 =>
    let p := jointGDState ε η B₀ W₀ X₀ YStar t
    (fun ℓ => p.1 ℓ - η • exactGradB ε p.1 p.2 X₀ YStar ℓ,
     fun ℓ => p.2 ℓ - η • exactGradW ε p.1 p.2 X₀ YStar ℓ)

set_option maxHeartbeats 800000 in
/-- **A44 Theorem 4 (Multi-Step Joint `(B_t, W_t)` Pre-Norm Self-Attention GD Global Convergence)**:
For ALL `T ≤ d`, ALL `L ≥ 1`, step size **`η = c_η * L`** (`0 < c_η ≤ min (1/β₀) (1/(2 μ₀))`),
and any target `YStar` with sufficiently small initial residual `r₀ = √(2 L(B₀, W₀))`:
1. The ENTIRE infinite joint GD trajectory `(B_t, W_t)_{t=0}^∞` stays trapped inside
   `‖W_{t,ℓ}‖_F ≤ R_W` and `‖B_{t,ℓ} - β I_d‖_F ≤ R_B`;
2. **`L`-independent linear rate**: `L(B_t, W_t) ≤ (1 - c_η μ₀)^t L(B₀, W₀)` for ALL `t : ℕ`;
3. **Global interpolation**: `L(B_t, W_t) → 0` as `t → ∞`! -/
theorem preNorm_attn_joint_gd_global_convergence {T d L : ℕ} {ε β R_W R_B c_η : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hTd : T ≤ d)
    (hε : 0 < ε) (hβ : 0 < β) (hRW_pos : 0 < R_W) (hRW_lt : R_W < 1) (hRB_pos : 0 < R_B)
    (YStar : Fin T → Euc d)
    (B₀ W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB₀ : ∀ ℓ : Fin L, frobNorm (B₀ ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B / 2)
    (hW₀ : ∀ ℓ : Fin L, frobNorm (W₀ ℓ) ≤ R_W / 2)
    (hcol_small :
      let Lφ2 := 2 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let δZ := Lφ2 * R_W * Real.sqrt (d : ℝ)
      (T : ℝ) * (2 * (d : ℝ) * R_B + 4 * Real.sqrt (d : ℝ) * (β * Real.sqrt (d : ℝ)) * δZ) ≤ 1)
    (hpert :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let δZ := (1 + 4 * (d : ℝ) * (β * Real.sqrt (d : ℝ))) * (2 * Lφ1) * R_W * Real.sqrt (d : ℝ) +
                2 * (d : ℝ) * Real.sqrt (d : ℝ) * R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let γbk := Lφ1 * Kg2 * R_W
      Real.sqrt (T : ℝ) * δZ + Real.sqrt ((T : ℝ) * (d : ℝ)) * (Real.exp γbk - 1) ≤ s₀ * gap / 2)
    (hη_pos : 0 < c_η)
    (hη_beta :
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let X₀ := orthTokens hTd
      let R_r := Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) + Real.sqrt (tokNormSq YStar)
      c_η ≤ 1 / smoothConst0 T d ε R_W M_B R_r)
    (hη_mu :
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      c_η ≤ 1 / (2 * μ₀))
    (hr₀_W :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_W := Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_W * r₀ / (1 - Real.sqrt q) ≤ R_W / 2)
    (hr₀_B :
      let X₀ := orthTokens hTd
      let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
      let s := β * ((d : ℝ) / (1 + ε))
      let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
      let μ₀ := (s₀ * gap) ^ 2 / 4
      let q := 1 - c_η * μ₀
      let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
      let M_B := β * Real.sqrt (d : ℝ) + R_B
      let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
      let C_B := 2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp (Lφ1 * Kg2 * R_W)
      let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
      c_η * C_B * r₀ / (1 - Real.sqrt q) ≤ R_B / 2) :
    let X₀ := orthTokens hTd
    let s₀ := Real.sqrt ((d : ℝ) / (1 + ε))
    let s := β * ((d : ℝ) / (1 + ε))
    let gap := (Real.exp s - 1) / (Real.exp s + ((T : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    let q := 1 - c_η * μ₀
    let traj := jointGDState ε (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
    0 < μ₀ ∧ 0 < q ∧ q < 1 ∧
    (∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm ((traj t).2 ℓ) ≤ R_W) ∧
      (∀ ℓ : Fin L, frobNorm ((traj t).1 ℓ - β • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤ R_B) ∧
      preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar ≤ q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar) ∧
    Filter.Tendsto (fun t => preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) Filter.atTop (nhds 0) := by
  intro X₀ s₀ s gap μ₀ q traj
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hμ₀_pos : 0 < μ₀ := by
    have hT1 : (0 : ℝ) ≤ (T : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      linarith
    have hs_pos : 0 < s := by dsimp only [s]; positivity
    have hgap : 0 < gap := div_pos (by linarith [Real.one_lt_exp_iff.mpr hs_pos]) (by linarith [Real.exp_pos s])
    dsimp only [μ₀]; positivity
  have hq_pos : 0 < q := by
    have : c_η * μ₀ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hη_mu hμ₀_pos.le
      have heq : 1 / (2 * μ₀) * μ₀ = 1 / 2 := by field_simp [hμ₀_pos.ne']
      linarith
    dsimp only [q]; linarith
  have hq_lt : q < 1 := by dsimp only [q]; nlinarith
  have hsq_lt : Real.sqrt q < 1 := by
    have := Real.sqrt_lt_sqrt hq_pos.le hq_lt; rwa [Real.sqrt_one] at this
  let Bref : Matrix (Fin d) (Fin d) ℝ := β • (1 : Matrix (Fin d) (Fin d) ℝ)
  let M_B := β * Real.sqrt (d : ℝ) + R_B
  let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + ε)
  let Kg2 := Real.sqrt 2 + 2 * (d : ℝ) * M_B * (1 + Real.sqrt 2)
  let γbk := Lφ1 * Kg2 * R_W
  let C_W := Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp γbk
  let C_B := 2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.exp γbk
  let r₀ := Real.sqrt (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar)
  let R_r := Real.sqrt (T : ℝ) * (tokMax hT X₀ + R_W * Real.sqrt (d : ℝ)) + Real.sqrt (tokNormSq YStar)
  let η := c_η * (L : ℝ)
  have hBref_frob : frobNorm Bref = β * Real.sqrt (d : ℝ) := by
    dsimp only [Bref]; rw [frobNorm_smul, abs_of_pos hβ, frobNorm_id_eq_sqrt]
  have hB_abs : ∀ (B1 : Fin L → Matrix (Fin d) (Fin d) ℝ),
      (∀ ℓ, frobNorm (B1 ℓ - Bref) ≤ R_B) → ∀ ℓ, frobNorm (B1 ℓ) ≤ M_B := fun B1 hB1 ℓ => by
    have h := M31.frobNorm_add_le Bref (B1 ℓ - Bref)
    rw [add_sub_cancel, hBref_frob] at h; linarith [hB1 ℓ]
  have hstep_grad_cap : ∀ (B1 W1 : Fin L → Matrix (Fin d) (Fin d) ℝ),
      (∀ ℓ, frobNorm (W1 ℓ) ≤ R_W) → (∀ ℓ, frobNorm (B1 ℓ - Bref) ≤ R_B) →
      ∀ ℓ : Fin L,
        η * frobNorm (exactGradW ε B1 W1 X₀ YStar ℓ) ≤
          c_η * C_W * Real.sqrt (2 * preNormAttnLoss ε B1 W1 X₀ YStar) ∧
        η * frobNorm (exactGradB ε B1 W1 X₀ YStar ℓ) ≤
          c_η * C_B * Real.sqrt (2 * preNormAttnLoss ε B1 W1 X₀ YStar) := by
    intro B1 W1 hW1 hB1 ℓ
    have hX_lo : ∀ k < L, ∀ i : Fin T, (1 - R_W) * Real.sqrt (d : ℝ) ≤
        ‖preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ k i‖ := fun k hk i => by
      have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B1 W1 hW1 X₀ k hk.le
      have hkL : (k : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hk.le)
      have hdi : ‖preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ k i - X₀ i‖ ≤ R_W * Real.sqrt (d : ℝ) :=
        ((norm_le_tokMax hT _ i).trans hd0).trans (by
          calc _ ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkL hRW_pos.le) (Real.sqrt_nonneg _)
            _ = _ := by ring)
      have htri := norm_sub_norm_le (X₀ i) (X₀ i - preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ k i)
      rw [sub_sub_cancel, norm_sub_rev] at htri; linarith [orthTokens_norm hTd hd i]
    have hcol : ∀ j : Fin L, colMaxProb hT (B1 j)
        (rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ j.val)) ≤ 2 := fun j => by
      have hZ_diff : tokMax hT (fun i => rnSeq ε (preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ j.val) i -
          rnSeq ε X₀ i) ≤ (2 / Real.sqrt ((1 - R_W) ^ 2 + ε)) * R_W * Real.sqrt (d : ℝ) := by
        rw [tokMax_le_iff]; intro i
        have hc0 : 0 < (1 - R_W) ^ 2 := by nlinarith
        have h0_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖X₀ i‖ ^ 2 := by
          rw [orthTokens_norm hTd hd i, Real.sq_sqrt hd_pos.le]
          exact mul_le_of_le_one_left hd_pos.le (by nlinarith [hRW_pos, hRW_lt])
        have hl_sq : (1 - R_W) ^ 2 * (d : ℝ) ≤ ‖preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ j.val i‖ ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hX_lo j.val j.isLt i) 2
          rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
        have hdi : ‖preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ j.val i - X₀ i‖ ≤ R_W * Real.sqrt (d : ℝ) := by
          have hd0 := preNormAttnState_drift_le hT hd hL hε hRW_pos.le B1 W1 hW1 X₀ j.val j.isLt.le
          have hjL : (j.val : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast j.isLt.le)
          exact ((norm_le_tokMax hT _ i).trans hd0).trans (by
            calc _ ≤ 1 * R_W * Real.sqrt (d : ℝ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjL hRW_pos.le) (Real.sqrt_nonneg _)
              _ = _ := by ring)
        exact (norm_rmsNormEps_sub_le_two hd hε hc0 h0_sq hl_sq).trans
          ((mul_le_mul_of_nonneg_left hdi (by positivity)).trans_eq (by ring))
      exact colMaxProb_le_two_of_pert hT hd hTd hε hβ hRB_pos.le (B1 j) _ (hB1 j)
        (tokMax_rnSeq_le hT hd hε _) hZ_diff hcol_small
    have hδ := (backprop_delta_bounds hT hd hL hε hRW_pos.le hRW_lt (by dsimp only [M_B]; positivity)
      (by norm_num : (0 : ℝ) ≤ 2) B1 W1 X₀ YStar (hB_abs B1 hB1) hW1 hX_lo hcol
      (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)).1
    have ⟨hgW, hgB⟩ := layerGrad_norm_le (L := L) hT hd hL hε hRW_pos.le (B1 ℓ) (W1 ℓ)
      (preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ ℓ.val) (deltaAt ε B1 W1 X₀ YStar (ℓ.val + 1)) (hW1 ℓ)
    have hr_eq : tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B1 W1 X₀ L i - YStar i) =
        2 * preNormAttnLoss ε B1 W1 X₀ YStar := by unfold preNormAttnLoss; ring
    rw [hr_eq] at hδ
    constructor
    · calc η * frobNorm (exactGradW ε B1 W1 X₀ YStar ℓ)
          ≤ (c_η * (L : ℝ)) * ((Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) *
              (Real.exp γbk * Real.sqrt (2 * preNormAttnLoss ε B1 W1 X₀ YStar))) :=
            mul_le_mul_of_nonneg_left
              (hgW.trans (mul_le_mul_of_nonneg_left hδ (by positivity))) (by dsimp only [η]; positivity)
        _ = _ := by dsimp only [C_W]; field_simp [hL_pos.ne']
    · calc η * frobNorm (exactGradB ε B1 W1 X₀ YStar ℓ)
          ≤ (c_η * (L : ℝ)) * ((2 * (d : ℝ) * R_W * Real.sqrt ((T : ℝ) * (d : ℝ)) / (L : ℝ)) *
              (Real.exp γbk * Real.sqrt (2 * preNormAttnLoss ε B1 W1 X₀ YStar))) :=
            mul_le_mul_of_nonneg_left
              (hgB.trans (mul_le_mul_of_nonneg_left hδ (by positivity))) (by dsimp only [η]; positivity)
        _ = _ := by dsimp only [C_B]; field_simp [hL_pos.ne']
  have hgeom_sum : ∀ t : ℕ, ∑ k ∈ Finset.range t, (Real.sqrt q) ^ k ≤ 1 / (1 - Real.sqrt q) := fun t => by
    have h1 : (1 - Real.sqrt q) * ∑ k ∈ Finset.range t, (Real.sqrt q) ^ k = 1 - (Real.sqrt q) ^ t := by
      have := geom_sum_mul (Real.sqrt q) t; linarith
    have hpos : 0 < 1 - Real.sqrt q := by linarith
    rw [le_div_iff₀ hpos]; linarith [pow_nonneg (Real.sqrt_nonneg q) t]
  have hind : ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm ((traj t).2 ℓ) ≤ R_W / 2 + c_η * C_W * r₀ * ∑ k ∈ Finset.range t, (Real.sqrt q) ^ k) ∧
      (∀ ℓ : Fin L, frobNorm ((traj t).1 ℓ - Bref) ≤ R_B / 2 + c_η * C_B * r₀ * ∑ k ∈ Finset.range t, (Real.sqrt q) ^ k) ∧
      preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar ≤ q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar := by
    intro t
    induction t with
    | zero =>
      simp only [traj, jointGDState, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero, one_mul]
      exact ⟨hW₀, hB₀, le_rfl⟩
    | succ t ih =>
      have ⟨hWt, hBt, hLt⟩ := ih
      have hW_in : ∀ ℓ, frobNorm ((traj t).2 ℓ) ≤ R_W := fun ℓ =>
        (hWt ℓ).trans (by
          have := mul_le_mul_of_nonneg_left (hgeom_sum t) (by dsimp only [C_W, r₀]; positivity : 0 ≤ c_η * C_W * r₀)
          rw [mul_one_div] at this; linarith [hr₀_W])
      have hB_in : ∀ ℓ, frobNorm ((traj t).1 ℓ - Bref) ≤ R_B := fun ℓ =>
        (hBt ℓ).trans (by
          have := mul_le_mul_of_nonneg_left (hgeom_sum t) (by dsimp only [C_B, r₀]; positivity : 0 ≤ c_η * C_B * r₀)
          rw [mul_one_div] at this; linarith [hr₀_B])
      have hcap := hstep_grad_cap (traj t).1 (traj t).2 hW_in hB_in
      have hrt_le : Real.sqrt (2 * preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) ≤ (Real.sqrt q) ^ t * r₀ := by
        have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLt (by norm_num : (0 : ℝ) ≤ 2))
        rw [show 2 * (q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar) = q ^ t * (2 * preNormAttnLoss ε B₀ W₀ X₀ YStar) by ring,
          Real.sqrt_mul (pow_nonneg hq_pos.le t), sqrt_pow_eq hq_pos.le t] at h1
        exact h1
      have hW_next_rad : ∀ ℓ, frobNorm ((traj (t + 1)).2 ℓ) ≤
          R_W / 2 + c_η * C_W * r₀ * ∑ k ∈ Finset.range (t + 1), (Real.sqrt q) ^ k := fun ℓ => by
        change frobNorm ((traj t).2 ℓ - η • exactGradW ε (traj t).1 (traj t).2 X₀ YStar ℓ) ≤ _
        rw [Finset.sum_range_succ]
        have htri := frobNorm_sub_le ((traj t).2 ℓ) (η • exactGradW ε (traj t).1 (traj t).2 X₀ YStar ℓ)
        rw [frobNorm_smul, abs_of_pos (by dsimp only [η]; positivity)] at htri
        have hstep := (hcap ℓ).1.trans (mul_le_mul_of_nonneg_left hrt_le (by dsimp only [C_W]; positivity))
        linarith [hWt ℓ]
      have hB_next_rad : ∀ ℓ, frobNorm ((traj (t + 1)).1 ℓ - Bref) ≤
          R_B / 2 + c_η * C_B * r₀ * ∑ k ∈ Finset.range (t + 1), (Real.sqrt q) ^ k := fun ℓ => by
        change frobNorm (((traj t).1 ℓ - η • exactGradB ε (traj t).1 (traj t).2 X₀ YStar ℓ) - Bref) ≤ _
        rw [Finset.sum_range_succ,
          show ((traj t).1 ℓ - η • exactGradB ε (traj t).1 (traj t).2 X₀ YStar ℓ) - Bref =
            ((traj t).1 ℓ - Bref) - η • exactGradB ε (traj t).1 (traj t).2 X₀ YStar ℓ by abel]
        have htri := frobNorm_sub_le ((traj t).1 ℓ - Bref) (η • exactGradB ε (traj t).1 (traj t).2 X₀ YStar ℓ)
        rw [frobNorm_smul, abs_of_pos (by dsimp only [η]; positivity)] at htri
        have hstep := (hcap ℓ).2.trans (mul_le_mul_of_nonneg_left hrt_le (by dsimp only [C_B]; positivity))
        linarith [hBt ℓ]
      have hW_next_in : ∀ ℓ, frobNorm ((traj (t + 1)).2 ℓ) ≤ R_W := fun ℓ =>
        (hW_next_rad ℓ).trans (by
          have := mul_le_mul_of_nonneg_left (hgeom_sum (t + 1)) (by dsimp only [C_W, r₀]; positivity : 0 ≤ c_η * C_W * r₀)
          rw [mul_one_div] at this; linarith [hr₀_W])
      have hB_next_in : ∀ ℓ, frobNorm ((traj (t + 1)).1 ℓ - Bref) ≤ R_B := fun ℓ =>
        (hB_next_rad ℓ).trans (by
          have := mul_le_mul_of_nonneg_left (hgeom_sum (t + 1)) (by dsimp only [C_B, r₀]; positivity : 0 ≤ c_η * C_B * r₀)
          rw [mul_one_div] at this; linarith [hr₀_B])
      have hη_le : η ≤ (L : ℝ) / smoothConst0 T d ε R_W M_B R_r := by
        dsimp only [η]
        have := mul_le_mul_of_nonneg_right hη_beta hL_pos.le
        rwa [one_div_mul_eq_div] at this
      have hdesc := preNorm_attn_gd_descent_step hT hd hL hε hRW_pos hRW_lt
        (by dsimp only [M_B]; positivity)
        (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (tokMax_nonneg hT _) (mul_nonneg hRW_pos.le (Real.sqrt_nonneg _)))) (Real.sqrt_nonneg _))
        (mul_pos hη_pos hL_pos) hη_le X₀ YStar
        (fun i => (orthTokens_norm hTd hd i).ge) le_rfl (traj t).1 (traj t).2
        hW_in (hB_abs _ hB_in) hW_next_in (hB_abs _ hB_next_in)
      have hpl := (preNorm_attn_exact_grad_pl_lower hT hd hL hTd hε hβ hRW_pos hRW_lt hRB_pos.le
        YStar (traj t).1 (traj t).2 hB_in hW_in hcol_small hpert).2.2
      have hL_drop : preNormAttnLoss ε (traj (t + 1)).1 (traj (t + 1)).2 X₀ YStar ≤
          q * preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar := by
        have hmul := mul_le_mul_of_nonneg_left hpl (by dsimp only [η]; positivity : 0 ≤ η / 2)
        have hsimp : (η / 2) * (2 * μ₀ / (L : ℝ)) = c_η * μ₀ := by dsimp only [η]; field_simp [hL_pos.ne']
        have hdesc' : preNormAttnLoss ε (traj (t + 1)).1 (traj (t + 1)).2 X₀ YStar ≤
            preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar -
              (η / 2) * paramDistSq (exactGradB ε (traj t).1 (traj t).2 X₀ YStar)
                (exactGradW ε (traj t).1 (traj t).2 X₀ YStar) := hdesc
        change _ ≤ (1 - c_η * μ₀) * _
        have : (η / 2) * ((2 * μ₀ / (L : ℝ)) * preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) =
            c_η * μ₀ * preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar := by
          rw [← mul_assoc, hsimp]
        unfold paramDistSq at hdesc'
        linarith
      exact ⟨hW_next_rad, hB_next_rad, hL_drop.trans (by
        calc q * preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar
            ≤ q * (q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar) := mul_le_mul_of_nonneg_left hLt hq_pos.le
          _ = q ^ (t + 1) * preNormAttnLoss ε B₀ W₀ X₀ YStar := by ring)⟩
  have hmain : ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm ((traj t).2 ℓ) ≤ R_W) ∧
      (∀ ℓ : Fin L, frobNorm ((traj t).1 ℓ - Bref) ≤ R_B) ∧
      preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar ≤ q ^ t * preNormAttnLoss ε B₀ W₀ X₀ YStar := fun t => by
    have ⟨hWt, hBt, hLt⟩ := hind t
    exact ⟨fun ℓ => (hWt ℓ).trans (by
        have := mul_le_mul_of_nonneg_left (hgeom_sum t) (by dsimp only [C_W, r₀]; positivity : 0 ≤ c_η * C_W * r₀)
        rw [mul_one_div] at this; linarith [hr₀_W]),
      fun ℓ => (hBt ℓ).trans (by
        have := mul_le_mul_of_nonneg_left (hgeom_sum t) (by dsimp only [C_B, r₀]; positivity : 0 ≤ c_η * C_B * r₀)
        rw [mul_one_div] at this; linarith [hr₀_B]),
      hLt⟩
  have htend : Filter.Tendsto (fun t => preNormAttnLoss ε (traj t).1 (traj t).2 X₀ YStar) Filter.atTop (nhds 0) :=
    squeeze_zero (fun t => mul_nonneg (by norm_num) (tokNormSq_nonneg _))
      (fun t => (hmain t).2.2)
      (by simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).mul_const _)
  exact ⟨hμ₀_pos, hq_pos, hq_lt, hmain, htend⟩

/-! ### 5. Non-Uniform Learned-`B` Post-Norm `RMSNorm_ε` Contraction -/

set_option maxHeartbeats 600000 in
/-- **A44 Theorem 5 (Non-Uniform Learned-`B` Post-Norm Multi-Token Self-Attention Contraction)**:
For ALL `T ≥ 1`, ALL `‖W - 20 • I₂‖_F ≤ 1/2`, and ALL **non-uniform learned `B`** with `‖B‖_F ≤ 1/500`:
1. Every Post-Norm layer `X ↦ rmsNormEps (1/4) (X_i + W tanh(attnAvg B X i))` leaves `[4/5, 6/5]^{2T}`
   invariant (convex combination holds for **every** softmax attention matrix `P`);
2. Every pair `X, X' ∈ [4/5, 6/5]^{2T}` contracts strictly in `tokMax` with factor **`≤ 97/100 < 1`**,
   completely independent of `T ≥ 1` and `L ≥ 1`! -/
theorem postNorm_attn_learnedB_contraction {T : ℕ} (hT : 0 < T)
    (B W : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : frobNorm B ≤ 1 / 500)
    (hW : frobNorm (W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let layer := fun (X : Fin T → Euc 2) (i : Fin T) =>
      rmsNormEps (1 / 4) (X i + matCLM W (tanhVec (attnAvg B X i)))
    (∀ X : Fin T → Euc 2, (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (4 / 5 : ℝ) ≤ layer X i k ∧ layer X i k ≤ 6 / 5) ∧
    (∀ X X' : Fin T → Euc 2,
      (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
      tokMax hT (fun i => layer X' i - layer X i) ≤
        (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i)) := by
  intro layer
  let Δ := W - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hsq2_hi : Real.sqrt 2 ≤ 142 / 100 := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (142 / 100 : ℝ) ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have htb := tanh_bounds_four_fifths_six_fifths
  have htanh_mono : Monotone Real.tanh :=
    monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => by
      rw [(hasDerivAt_tanh' t).deriv]; positivity
  have hW_op : ‖matCLM W‖ ≤ 205 / 10 := by
    have hsp : matCLM W = (20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2) + matCLM Δ := by
      rw [show W = (20 : ℝ) • 1 + Δ by dsimp only [Δ]; abel, matCLM_add, matCLM_smul, matCLM_one]
    rw [hsp]
    have h1 : ‖(20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 20 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      linarith [ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Euc 2)]
    linarith [norm_add_le ((20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)) (matCLM Δ),
      (matCLM_opNorm_le_frobNorm Δ).trans hW]
  have havg_box : ∀ (X : Fin T → Euc 2),
      (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (4 / 5 : ℝ) ≤ attnAvg B X i k ∧ attnAvg B X i k ≤ 6 / 5 := fun X hX i k => by
    have heval : attnAvg B X i k = ∑ j : Fin T, attnProb B X i j * X j k := by
      unfold attnAvg; rw [← inner_stdBasis k, inner_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, inner_stdBasis]
    rw [heval]
    constructor
    · calc (4 / 5 : ℝ) = ∑ j : Fin T, attnProb B X i j * (4 / 5 : ℝ) := by
            rw [← Finset.sum_mul, attnProb_sum_one hT, one_mul]
        _ ≤ ∑ j : Fin T, attnProb B X i j * X j k :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX j k).1 (attnProb_pos hT B X i j).le
    · calc ∑ j : Fin T, attnProb B X i j * X j k
          ≤ ∑ j : Fin T, attnProb B X i j * (6 / 5 : ℝ) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hX j k).2 (attnProb_pos hT B X i j).le
        _ = 6 / 5 := by rw [← Finset.sum_mul, attnProb_sum_one hT, one_mul]
  have hpost_bd : ∀ (X : Fin T → Euc 2),
      (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (1339 : ℝ) / 100 ≤ (X i + matCLM W (tanhVec (attnAvg B X i))) k ∧
        (X i + matCLM W (tanhVec (attnAvg B X i))) k ≤ (1881 : ℝ) / 100 := fun X hX i k => by
    have hab := havg_box X hX i
    have htv : ∀ r : Fin 2, (33 : ℝ) / 50 ≤ Real.tanh (attnAvg B X i r) ∧
        Real.tanh (attnAvg B X i r) ≤ (17 : ℝ) / 20 := fun r =>
      ⟨htb.1.le.trans (htanh_mono (hab r).1), (htanh_mono (hab r).2).trans htb.2.le⟩
    have htv_n : ‖tanhVec (attnAvg B X i)‖ ≤ Real.sqrt 2 * (17 / 20) := by
      have hsq : ‖tanhVec (attnAvg B X i)‖ ^ 2 ≤ (Real.sqrt 2 * (17 / 20)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
        simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
        have h0 := htv 0; have h1 := htv 1
        rw [abs_of_nonneg (by linarith [h0.1]), abs_of_nonneg (by linarith [h1.1])]
        nlinarith [h0.2, h1.2]
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
    have hΔ_k : |matCLM Δ (tanhVec (attnAvg B X i)) k| ≤ 61 / 100 := by
      have h1 : |matCLM Δ (tanhVec (attnAvg B X i)) k| ≤ ‖matCLM Δ (tanhVec (attnAvg B X i))‖ := by
        have hs : ‖matCLM Δ (tanhVec (attnAvg B X i)) k‖ ^ 2 ≤ ‖matCLM Δ (tanhVec (attnAvg B X i))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (f := fun j => ‖matCLM Δ (tanhVec (attnAvg B X i)) j‖ ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ k)
        have hsr := Real.sqrt_le_sqrt hs
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at hsr
        exact hsr
      have h2 := (ContinuousLinearMap.le_opNorm (matCLM Δ) _).trans
        (mul_le_mul ((matCLM_opNorm_le_frobNorm Δ).trans hW) htv_n (norm_nonneg _) (by norm_num))
      linarith
    have hbl : matCLM W (tanhVec (attnAvg B X i)) k =
        20 * Real.tanh (attnAvg B X i k) + matCLM Δ (tanhVec (attnAvg B X i)) k := by
      rw [show W = (20 : ℝ) • 1 + Δ by dsimp only [Δ]; abel, matCLM_add, matCLM_smul, matCLM_one]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    rw [PiLp.add_apply, hbl]
    have hd := abs_le.mp hΔ_k
    exact ⟨by linarith [(hX i k).1, (htv k).1, hd.1], by linarith [(hX i k).2, (htv k).2, hd.2]⟩
  have hinv : ∀ X : Fin T → Euc 2, (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
      ∀ i k, (4 / 5 : ℝ) ≤ layer X i k ∧ layer X i k ≤ 6 / 5 := fun X hX i k => by
    let p := X i + matCLM W (tanhVec (attnAvg B X i))
    have hpk := hpost_bd X hX i k
    have hpo := hpost_bd X hX i
    have hs_pos : 0 < ‖p‖ ^ 2 + 2 * (1 / 4 : ℝ) := by positivity
    have hval : layer X i k = Real.sqrt 2 / Real.sqrt (‖p‖ ^ 2 + 2 * (1 / 4 : ℝ)) * p k := by
      dsimp only [layer, rmsNormEps]; rw [real_inner_self_eq_norm_sq]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply]
      dsimp only [p]; simp only [PiLp.add_apply]; norm_num
    rw [hval]
    have hlo : p k ^ 2 + (1339 / 100 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]; nlinarith [(hpo 1).1]
      · dsimp only [Fin.mk_one, Fin.isValue]; nlinarith [(hpo 0).1]
    have hhi : ‖p‖ ^ 2 ≤ p k ^ 2 + (1881 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      fin_cases k
      · dsimp only [Fin.zero_eta, Fin.isValue]; nlinarith [(hpo 1).1, (hpo 1).2]
      · dsimp only [Fin.mk_one, Fin.isValue]; nlinarith [(hpo 0).1, (hpo 0).2]
    have hsq_lo : (4 / 5 : ℝ) ^ 2 * (‖p‖ ^ 2 + 2 * (1 / 4 : ℝ)) ≤ 2 * p k ^ 2 := by nlinarith [hpk.1, hpk.2]
    have hsq_hi : 2 * p k ^ 2 ≤ (6 / 5 : ℝ) ^ 2 * (‖p‖ ^ 2 + 2 * (1 / 4 : ℝ)) := by nlinarith [hpk.1, hpk.2]
    have hpk_nn : 0 ≤ Real.sqrt 2 * p k := mul_nonneg (Real.sqrt_nonneg _) (by linarith [hpk.1])
    constructor
    · rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      have hsr := Real.sqrt_le_sqrt (show ((4 / 5 : ℝ) * Real.sqrt (‖p‖ ^ 2 + 2 * (1 / 4 : ℝ))) ^ 2 ≤
          (Real.sqrt 2 * p k) ^ 2 by rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt (by norm_num)]; exact hsq_lo)
      rwa [Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)), Real.sqrt_sq hpk_nn] at hsr
    · rw [div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]
      have hsr := Real.sqrt_le_sqrt (show (Real.sqrt 2 * p k) ^ 2 ≤
          ((6 / 5 : ℝ) * Real.sqrt (‖p‖ ^ 2 + 2 * (1 / 4 : ℝ))) ^ 2 by rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, Real.sq_sqrt (by norm_num)]; exact hsq_hi)
      rwa [Real.sqrt_sq hpk_nn, Real.sqrt_sq (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))] at hsr
  refine ⟨hinv, fun X X' hX hX' => ?_⟩
  have hX_norm : tokMax hT X ≤ Real.sqrt (72 / 25) := by
    rw [tokMax_le_iff]; intro i
    have hsq : ‖X i‖ ^ 2 ≤ 72 / 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [(hX i 0).1, (hX i 0).2, (hX i 1).1, (hX i 1).2]
    have hsr := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
  have hX'_norm : tokMax hT X' ≤ Real.sqrt (72 / 25) := by
    rw [tokMax_le_iff]; intro i
    have hsq : ‖X' i‖ ^ 2 ≤ 72 / 25 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [(hX' i 0).1, (hX' i 0).2, (hX' i 1).1, (hX' i 1).2]
    have hsr := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
  rw [tokMax_le_iff]; intro i
  let p := X i + matCLM W (tanhVec (attnAvg B X i))
  let p' := X' i + matCLM W (tanhVec (attnAvg B X' i))
  -- Segment MVT on `rmsNormEps (1/4)` between `p` and `p'`
  have hrms_lip : ‖rmsNormEps (1 / 4) p' - rmsNormEps (1 / 4) p‖ ≤
      (1 / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4)) * ‖p' - p‖ := by
    let seg : ℝ → Euc 2 := fun t => p + t • (p' - p)
    have hseg_sq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (133 / 10 : ℝ) ^ 2 * (2 : ℝ) ≤ ‖seg t‖ ^ 2 := fun t ht => by
      have hcoord : ∀ k : Fin 2, (1339 : ℝ) / 100 ≤ seg t k := fun k => by
        dsimp only [seg]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        nlinarith [(hpost_bd X hX i k).1, (hpost_bd X' hX' i k).1, ht.1, ht.2]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [hcoord 0, hcoord 1]
    have hdiff_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ => rmsNormEps (1 / 4) (seg τ))
          (rmsNormEpsDerivCLM (1 / 4) (seg t) (p' - p)) (Set.Icc 0 1) t := fun t _ => by
      have hseg_d : HasDerivAt seg (p' - p) t := by
        have := ((hasDerivAt_id t).smul_const (p' - p)).const_add p
        simpa only [one_smul] using this
      exact ((hasFDerivAt_rmsNormEps (by norm_num) (by norm_num) (seg t)).comp_hasDerivAt t hseg_d).hasDerivWithinAt
    have hbd_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖rmsNormEpsDerivCLM (1 / 4) (seg t) (p' - p)‖ ≤
          (1 / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4)) * ‖p' - p‖ := fun t ht =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right
          (rmsNormEpsDerivCLM_opNorm_le_div (by norm_num) (by norm_num) (by norm_num) (hseg_sq t ht))
          (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff_on hbd_on
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    simpa only [seg, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, Real.norm_eq_abs,
      abs_one, mul_one] using hmvt
  -- Segment MVT on `tanh` on `[4/5, 6/5]`
  have htanh_lip : ‖tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)‖ ≤
      (5644 / 10000 : ℝ) * ‖attnAvg B X' i - attnAvg B X i‖ := by
    have hcoord : ∀ k : Fin 2, |Real.tanh (attnAvg B X' i k) - Real.tanh (attnAvg B X i k)| ≤
        (5644 / 10000 : ℝ) * |attnAvg B X' i k - attnAvg B X i k| := fun k => by
      have hlo := (havg_box X hX i k).1; have hhi := (havg_box X hX i k).2
      have hlo' := (havg_box X' hX' i k).1; have hhi' := (havg_box X' hX' i k).2
      let seg : ℝ → ℝ := fun t => attnAvg B X i k + t * (attnAvg B X' i k - attnAvg B X i k)
      have hd_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt (fun τ => Real.tanh (seg τ))
            ((Real.cosh (seg t) ^ 2)⁻¹ * (attnAvg B X' i k - attnAvg B X i k)) (Set.Icc 0 1) t :=
        fun t _ => ((hasDerivAt_tanh' (seg t)).comp t
          ((((hasDerivAt_id t).mul_const _).const_add _).congr_deriv (by ring))).hasDerivWithinAt
      have hb_on : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(Real.cosh (seg t) ^ 2)⁻¹ * (attnAvg B X' i k - attnAvg B X i k)‖ ≤
            (5644 / 10000 : ℝ) * |attnAvg B X' i k - attnAvg B X i k| := fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        have hst : (4 / 5 : ℝ) ≤ seg t := by dsimp only [seg]; nlinarith [ht.1, ht.2]
        have hsec : (Real.cosh (seg t) ^ 2)⁻¹ ≤ 5644 / 10000 := by
          rw [sech_sq_eq_one_sub_tanh_sq]
          nlinarith [htb.1.le.trans (htanh_mono hst)]
        exact mul_le_mul_of_nonneg_right hsec (abs_nonneg _)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_on hb_on
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      simpa only [seg, zero_mul, add_zero, one_mul, add_sub_cancel, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one] using hmvt
    have hsq : ‖tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)‖ ^ 2 ≤
        ((5644 / 10000 : ℝ) * ‖attnAvg B X' i - attnAvg B X i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [PiLp.sub_apply, tanhVec, Real.norm_eq_abs]
      have := pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      rwa [mul_pow] at this
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
  have havg_lip := attnAvg_tokMax_lip hT B X X' (Real.sqrt_nonneg _) hX_norm hX'_norm i
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72 / 25)] at havg_lip
  have havg_bd : ‖attnAvg B X' i - attnAvg B X i‖ ≤
      (1 + 4 * (72 / 25 : ℝ) * (1 / 500)) * tokMax hT (fun j => X' j - X j) :=
    havg_lip.trans (mul_le_mul_of_nonneg_right (by nlinarith [hB]) (tokMax_nonneg hT _))
  have hp_lip : ‖p' - p‖ ≤ (1 + 1184 / 100 : ℝ) * tokMax hT (fun j => X' j - X j) := by
    have hsp : p' - p = (X' i - X i) + matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i)) := by
      dsimp only [p, p']; rw [map_sub]; abel
    rw [hsp]
    have h1 := norm_le_tokMax hT (fun j => X' j - X j) i
    have h2 := (ContinuousLinearMap.le_opNorm (matCLM W) _).trans
      (mul_le_mul hW_op (htanh_lip.trans (mul_le_mul_of_nonneg_left havg_bd (by norm_num)))
        (norm_nonneg _) (by norm_num))
    linarith [norm_add_le (X' i - X i) (matCLM W (tanhVec (attnAvg B X' i) - tanhVec (attnAvg B X i))),
      tokMax_nonneg hT (fun j => X' j - X j)]
  have hq_num : (1 + (1184 / 100 : ℝ)) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4) ≤ 97 / 100 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsr := Real.sqrt_le_sqrt (show ((1 + (1184 / 100 : ℝ)) / (97 / 100 : ℝ)) ^ 2 ≤
        (133 / 10 : ℝ) ^ 2 + 1 / 4 by norm_num)
    rw [Real.sqrt_sq (by norm_num)] at hsr; linarith
  calc ‖rmsNormEps (1 / 4) p' - rmsNormEps (1 / 4) p‖
      ≤ (1 / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4)) * ((1 + 1184 / 100 : ℝ) * tokMax hT (fun j => X' j - X j)) :=
        hrms_lip.trans (mul_le_mul_of_nonneg_left hp_lip (by positivity))
    _ = ((1 + 1184 / 100 : ℝ) / Real.sqrt ((133 / 10 : ℝ) ^ 2 + 1 / 4)) * tokMax hT (fun j => X' j - X j) := by ring
    _ ≤ (97 / 100 : ℝ) * tokMax hT (fun j => X' j - X j) :=
        mul_le_mul_of_nonneg_right hq_num (tokMax_nonneg hT _)

/-! ### 6. Concrete `T = 2, d = 2, ε = 1/4, β = 1` Separation Witness -/

set_option maxHeartbeats 600000 in
/-- **A44 Concrete Witness**:
Simultaneously certifies BOTH halves of `A-3`:
1. **Non-uniform learned-`B` Post-Norm**: `B_nu = (1/1000) diag(1, -1)` satisfies `‖B_nu‖_F ≤ 1/500`,
   produces **strictly non-uniform** softmax weights `attnProb B_nu X_nu 0 0 < attnProb B_nu X_nu 0 1`
   on `X_nu = ![(4/5, 6/5), (6/5, 4/5)]`, yet contracts globally with `q ≤ 97/100 < 1` for ALL `T ≥ 1`;
2. **Pre-Norm exact-gradient joint `(B_t, W_t)` GD global convergence**: for ALL `L ≥ 1` at
   `T = 2, d = 2, ε = 1/4, β = 1, R_W = 1/10000, R_B = 1/1000`, `W₀ = 0, B₀ = I₂`, there exist
   explicit `L`-independent `μ₀ > 0, c_η > 0, q ∈ (0, 1), r_max > 0` such that for **every**
   non-trivial target `YStar` with `‖X₀ - YStar‖_2 ≤ r_max`, joint `(B_t, W_t)` GD stays inside
   the ball and converges linearly `L(B_t, W_t) ≤ q^t L(B₀, W₀) → 0`! -/
theorem a44_exact_grad_gd_and_learnedB_post_witness :
    -- (1) Non-uniform learned-B Post-Norm contraction
    (let B_nu : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • Matrix.of ![![1, 0], ![0, -1]]
     let X_nu : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![4 / 5, 6 / 5], WithLp.toLp 2 ![6 / 5, 4 / 5]]
     frobNorm B_nu ≤ 1 / 500 ∧
     attnProb B_nu X_nu 0 0 < attnProb B_nu X_nu 0 1 ∧
     ∀ (T : ℕ) (hT : 0 < T) (X X' : Fin T → Euc 2),
       (∀ i k, (4 / 5 : ℝ) ≤ X i k ∧ X i k ≤ 6 / 5) →
       (∀ i k, (4 / 5 : ℝ) ≤ X' i k ∧ X' i k ≤ 6 / 5) →
       tokMax hT (fun i =>
         rmsNormEps (1 / 4) (X' i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X' i))) -
         rmsNormEps (1 / 4) (X i + matCLM ((20 : ℝ) • 1) (tanhVec (attnAvg B_nu X i)))) ≤
       (97 / 100 : ℝ) * tokMax hT (fun i => X' i - X i)) ∧
    -- (2) Pre-Norm exact-gradient joint (B_t, W_t) GD global convergence for ALL L ≥ 1
    (∀ (L : ℕ) (hL : 0 < L),
      let X₀ := orthTokens (le_refl 2)
      let B₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      let W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
      ∃ (c_η q r_max : ℝ), 0 < c_η ∧ 0 < q ∧ q < 1 ∧ 0 < r_max ∧
        ∀ (YStar : Fin 2 → Euc 2),
          Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤ r_max →
          let traj := jointGDState (1 / 4) (c_η * (L : ℝ)) B₀ W₀ X₀ YStar
          (∀ t : ℕ, preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar ≤
            q ^ t * preNormAttnLoss (1 / 4) B₀ W₀ X₀ YStar) ∧
          Filter.Tendsto (fun t => preNormAttnLoss (1 / 4) (traj t).1 (traj t).2 X₀ YStar)
            Filter.atTop (nhds 0)) := by
  refine ⟨?_, ?_⟩
  · let B_nu : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • Matrix.of ![![1, 0], ![0, -1]]
    let X_nu : Fin 2 → Euc 2 := ![WithLp.toLp 2 ![4 / 5, 6 / 5], WithLp.toLp 2 ![6 / 5, 4 / 5]]
    have hB_frob : frobNorm B_nu ≤ 1 / 500 := by
      have hsq : frobNorm B_nu ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by
        rw [M31.frobNorm_sq_eq_sum, Fin.sum_univ_two]
        simp [B_nu, Fin.sum_univ_two]; norm_num
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (M31.frobNorm_nonneg _), Real.sqrt_sq (by norm_num)] at hsr
    have hnonunif : attnProb B_nu X_nu 0 0 < attnProb B_nu X_nu 0 1 := by
      unfold attnProb smProb
      have hZ_pos : 0 < ∑ r : Fin 2, Real.exp (attnLogits B_nu X_nu 0 r) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_univ _⟩
      refine div_lt_div_of_pos_right (Real.exp_lt_exp.mpr ?_) hZ_pos
      unfold attnLogits
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, matCLM_apply,
        Fin.sum_univ_two, B_nu, X_nu, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    have hW0 : frobNorm ((20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (20 : ℝ) • 1) ≤ 1 / 2 := by
      rw [sub_self]; simp [frobNorm, frobInner_eq_sum]
    exact ⟨hB_frob, hnonunif, fun T hT X X' hX hX' =>
      (postNorm_attn_learnedB_contraction hT B_nu ((20 : ℝ) • 1) hB_frob hW0).2 X X' hX hX'⟩
  · intro L hL
    let X₀ := orthTokens (le_refl 2)
    let B₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ := fun _ => 0
    let R_W : ℝ := 1 / 10000
    let R_B : ℝ := 1 / 1000
    let M_B : ℝ := 1 * Real.sqrt 2 + R_B
    let s₀ := Real.sqrt ((2 : ℝ) / (1 + 1 / 4))
    let s := (1 : ℝ) * ((2 : ℝ) / (1 + 1 / 4))
    let gap := (Real.exp s - 1) / (Real.exp s + ((2 : ℝ) - 1))
    let μ₀ := (s₀ * gap) ^ 2 / 4
    let R_r_cap : ℝ := Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) +
      (Real.sqrt (tokNormSq X₀) + 1)
    let β₀ := smoothConst0 2 2 (1 / 4) R_W M_B R_r_cap
    let c_η := min (1 / β₀) (1 / (2 * μ₀))
    let q := 1 - c_η * μ₀
    let Lφ1 := 1 / Real.sqrt ((1 - R_W) ^ 2 + 1 / 4)
    let Kg2 := Real.sqrt 2 + 2 * (2 : ℝ) * M_B * (1 + Real.sqrt 2)
    let C_W := Real.sqrt ((2 : ℝ) * 2) * Real.exp (Lφ1 * Kg2 * R_W)
    let C_B := 2 * (2 : ℝ) * R_W * Real.sqrt ((2 : ℝ) * 2) * Real.exp (Lφ1 * Kg2 * R_W)
    let r_max := min 1 (min ((R_W / 2) * (1 - Real.sqrt q) / (c_η * C_W))
      ((R_B / 2) * (1 - Real.sqrt q) / (c_η * C_B)))
    have hsq2_hi : Real.sqrt 2 ≤ 3 / 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hden_lo : 1 ≤ Real.sqrt ((1 - R_W) ^ 2 + 1 / 4) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (1 - R_W) ^ 2 + 1 / 4 by dsimp only [R_W]; norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hLφ1_hi : Lφ1 ≤ 1 := by dsimp only [Lφ1]; exact div_le_self zero_le_one hden_lo
    have hμ₀_pos : 0 < μ₀ := by
      have hs_pos : 0 < s := by dsimp only [s]; norm_num
      have hgap_pos : 0 < gap := div_pos (by linarith [Real.one_lt_exp_iff.mpr hs_pos])
        (by linarith [Real.exp_pos s])
      dsimp only [μ₀]; positivity
    have hβ₀_pos : 0 < β₀ := smoothConst0_pos 2 2 (by norm_num) (by dsimp only [R_W]; norm_num)
      (by dsimp only [M_B, R_B]; positivity)
      (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (add_nonneg (tokMax_nonneg (by norm_num : 0 < 2) X₀)
          (mul_nonneg (by dsimp only [R_W]; norm_num) (Real.sqrt_nonneg _))))
        (add_nonneg (Real.sqrt_nonneg _) zero_le_one))
    have hcη_pos : 0 < c_η := lt_min (by positivity) (by positivity)
    have hq_pos : 0 < q := by
      have : c_η * μ₀ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right (1 / β₀) (1 / (2 * μ₀))) hμ₀_pos.le
        have heq : 1 / (2 * μ₀) * μ₀ = 1 / 2 := by field_simp [hμ₀_pos.ne']
        linarith
      dsimp only [q]; linarith
    have hq_lt : q < 1 := by dsimp only [q]; nlinarith
    have hsq_lt : Real.sqrt q < 1 := by
      have := Real.sqrt_lt_sqrt hq_pos.le hq_lt; rwa [Real.sqrt_one] at this
    have hCW_pos : 0 < C_W := by dsimp only [C_W]; positivity
    have hCB_pos : 0 < C_B := by dsimp only [C_B, R_W]; positivity
    have hrmax_pos : 0 < r_max := lt_min one_pos (lt_min
      (div_pos (mul_pos (by dsimp only [R_W]; norm_num) (by linarith)) (mul_pos hcη_pos hCW_pos))
      (div_pos (mul_pos (by dsimp only [R_B]; norm_num) (by linarith)) (mul_pos hcη_pos hCB_pos)))
    refine ⟨c_η, q, r_max, hcη_pos, hq_pos, hq_lt, hrmax_pos, fun YStar hY => ?_⟩
    have hcol_small : (2 : ℝ) * (2 * 2 * R_B + 4 * Real.sqrt 2 * (1 * Real.sqrt 2) *
        (2 / Real.sqrt ((1 - R_W) ^ 2 + 1 / 4) * R_W * Real.sqrt 2)) ≤ 1 := by
      have h1 : 2 / Real.sqrt ((1 - R_W) ^ 2 + 1 / 4) ≤ 2 := by
        rw [show 2 / Real.sqrt ((1 - R_W) ^ 2 + 1 / 4) = 2 * Lφ1 by dsimp only [Lφ1]; ring]; linarith
      have h2 : 4 * Real.sqrt 2 * (1 * Real.sqrt 2) = 8 := by nlinarith [hsq2_sq]
      rw [h2]; dsimp only [R_B, R_W]
      have h3 : 2 / Real.sqrt ((1 - (1 / 10000 : ℝ)) ^ 2 + 1 / 4) * (1 / 10000) * Real.sqrt 2 ≤ 2 * (1 / 10000) * (3 / 2) := by
        calc 2 / Real.sqrt ((1 - (1 / 10000 : ℝ)) ^ 2 + 1 / 4) * (1 / 10000) * Real.sqrt 2
            ≤ 2 * (1 / 10000) * Real.sqrt 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by norm_num)) (Real.sqrt_nonneg _)
          _ ≤ 2 * (1 / 10000) * (3 / 2) := mul_le_mul_of_nonneg_left hsq2_hi (by norm_num)
      linarith
    have hpert : Real.sqrt 2 * ((1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * Real.sqrt 2 +
          2 * 2 * Real.sqrt 2 * R_B) +
        Real.sqrt (2 * 2) * (Real.exp (Lφ1 * Kg2 * R_W) - 1) ≤ s₀ * gap / 2 := by
      have hγ_hi : Lφ1 * Kg2 * R_W ≤ 1 / 500 := by
        have hkg : Kg2 ≤ 18 := by dsimp only [Kg2, M_B, R_B]; nlinarith [hsq2_hi]
        have hnn : 0 ≤ Kg2 := by dsimp only [Kg2, M_B, R_B]; positivity
        dsimp only [R_W]; nlinarith [hLφ1_hi, hkg]
      have hexp_sub : Real.exp (Lφ1 * Kg2 * R_W) - 1 ≤ 2 * (Lφ1 * Kg2 * R_W) := by
        have hx0 : 0 ≤ Lφ1 * Kg2 * R_W := by dsimp only [Lφ1, Kg2, M_B, R_B, R_W]; positivity
        have hx1 : Lφ1 * Kg2 * R_W ≤ 1 / 2 := by linarith
        have h := Real.add_one_le_exp (-(Lφ1 * Kg2 * R_W))
        have hmul : Real.exp (Lφ1 * Kg2 * R_W) * (1 - Lφ1 * Kg2 * R_W) ≤ 1 := by
          calc _ ≤ Real.exp (Lφ1 * Kg2 * R_W) * Real.exp (-(Lφ1 * Kg2 * R_W)) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hpos_d : 0 < 1 - Lφ1 * Kg2 * R_W := sub_pos.mpr (lt_of_le_of_lt hγ_hi (by norm_num))
        have hexp_ub : Real.exp (Lφ1 * Kg2 * R_W) ≤ 1 / (1 - Lφ1 * Kg2 * R_W) :=
          (le_div_iff₀ hpos_d).mpr hmul
        have hfrac : 1 / (1 - Lφ1 * Kg2 * R_W) - 1 ≤ 2 * (Lφ1 * Kg2 * R_W) := by
          have : 1 / (1 - Lφ1 * Kg2 * R_W) - 1 = (Lφ1 * Kg2 * R_W) / (1 - Lφ1 * Kg2 * R_W) := by
            field_simp [hpos_d.ne']; ring
          rw [this, div_le_iff₀ hpos_d]
          have h2x : 2 * (Lφ1 * Kg2 * R_W) ≤ 1 :=
            (mul_le_mul_of_nonneg_left hx1 (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num)
          have h12 : (1 : ℝ) ≤ 2 * (1 - Lφ1 * Kg2 * R_W) := by
            rw [mul_sub, mul_one]
            exact le_sub_iff_add_le.mpr
              ((add_le_add le_rfl h2x).trans_eq (by norm_num : (1 : ℝ) + 1 = 2))
          calc Lφ1 * Kg2 * R_W = (Lφ1 * Kg2 * R_W) * 1 := (mul_one _).symm
            _ ≤ (Lφ1 * Kg2 * R_W) * (2 * (1 - Lφ1 * Kg2 * R_W)) := mul_le_mul_of_nonneg_left h12 hx0
            _ = 2 * (Lφ1 * Kg2 * R_W) * (1 - Lφ1 * Kg2 * R_W) := by ring
        exact (sub_le_sub_right hexp_ub 1).trans hfrac
      have hrt4 : Real.sqrt (2 * 2) = 2 := by norm_num
      have hterm1 : Real.sqrt 2 * ((1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * Real.sqrt 2 +
            2 * 2 * Real.sqrt 2 * R_B) ≤ 1 / 50 := by
        have h1 : 1 + 4 * (2 : ℝ) * (1 * Real.sqrt 2) ≤ 13 := by linarith
        have ha : Real.sqrt 2 * ((1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * Real.sqrt 2) =
            (1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * 2 := by
          calc Real.sqrt 2 * ((1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * Real.sqrt 2)
              = (1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = (1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * 2 := by rw [hsq2_sq]
        have hb : Real.sqrt 2 * (2 * 2 * Real.sqrt 2 * R_B) = 8 * R_B := by
          calc Real.sqrt 2 * (2 * 2 * Real.sqrt 2 * R_B)
              = 4 * (Real.sqrt 2 * Real.sqrt 2) * R_B := by ring
            _ = 4 * 2 * R_B := by rw [hsq2_sq]
            _ = 8 * R_B := by ring
        have hnnL : 0 ≤ Lφ1 := by dsimp only [Lφ1]; positivity
        have hnn1 : 0 ≤ 1 + 4 * (2 : ℝ) * (1 * Real.sqrt 2) := by positivity
        have ha_le : (1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) * R_W * 2 ≤ 13 * 2 * R_W * 2 := by
          have h1L : (1 + 4 * 2 * (1 * Real.sqrt 2)) * (2 * Lφ1) ≤ 13 * 2 := by
            have := mul_le_mul h1 (by linarith : 2 * Lφ1 ≤ 2) (by positivity) (by norm_num)
            exact this
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1L (by dsimp only [R_W]; norm_num)) (by norm_num)
        have hRW_eq : R_W = 1 / 10000 := rfl
        have hRB_eq : R_B = 1 / 1000 := rfl
        rw [hRW_eq] at ha_le
        rw [mul_add, ha, hb, hRW_eq, hRB_eq]; linarith [ha_le]
      have hs₀_lo : 1 ≤ s₀ := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (2 : ℝ) / (1 + 1 / 4) by norm_num)
        rwa [Real.sqrt_sq (by norm_num)] at this
      have he_lo : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp_lo : (27 : ℝ) / 10 ≤ Real.exp s := he_lo.le.trans (Real.exp_le_exp.mpr (by dsimp only [s]; norm_num))
      have hgap_lo : (1 / 3 : ℝ) ≤ gap := by
        dsimp only [gap]; rw [le_div_iff₀ (by linarith [Real.exp_pos s])]; linarith
      have hsg : 1 / 3 ≤ s₀ * gap := by
        calc (1 / 3 : ℝ) = 1 * (1 / 3) := by norm_num
          _ ≤ s₀ * gap := mul_le_mul hs₀_lo hgap_lo (by norm_num) (zero_le_one.trans hs₀_lo)
      rw [hrt4]
      have hterm2 : 2 * (Real.exp (Lφ1 * Kg2 * R_W) - 1) ≤ 4 / 500 := by
        calc 2 * (Real.exp (Lφ1 * Kg2 * R_W) - 1)
            ≤ 2 * (2 * (Lφ1 * Kg2 * R_W)) := mul_le_mul_of_nonneg_left hexp_sub (by norm_num)
          _ = 4 * (Lφ1 * Kg2 * R_W) := by ring
          _ ≤ 4 * (1 / 500) := mul_le_mul_of_nonneg_left hγ_hi (by norm_num)
          _ = 4 / 500 := by norm_num
      have hsg2 : (1 / 6 : ℝ) ≤ s₀ * gap / 2 :=
        (by norm_num : (1 / 6 : ℝ) = (1 / 3) / 2).le.trans
          (div_le_div_of_nonneg_right hsg (by norm_num))
      exact ((add_le_add hterm1 hterm2).trans (by norm_num : (1 : ℝ) / 50 + 4 / 500 ≤ 1 / 6)).trans hsg2
    have hX_L0 : preNormAttnState (1 / 4) (1 / (L : ℝ)) B₀ W₀ X₀ L = X₀ := by
      have hind : ∀ k : ℕ, preNormAttnState (1 / 4) (1 / (L : ℝ)) B₀ W₀ X₀ k = X₀ := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [preNormAttnState.eq_2]; split_ifs
          · rw [ih]; funext i; simp [attnOut, W₀, matCLM_zero]
          · exact ih
      exact hind L
    have hr₀_eq : Real.sqrt (2 * preNormAttnLoss (1 / 4) B₀ W₀ X₀ YStar) =
        Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) := by
      unfold preNormAttnLoss; rw [hX_L0]; congr 1; ring
    have hβ_mono : c_η ≤ 1 / smoothConst0 2 2 (1 / 4) R_W M_B
        (Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) + Real.sqrt (tokNormSq YStar)) := by
      have hY_norm : Real.sqrt (tokNormSq YStar) ≤ Real.sqrt (tokNormSq X₀) + 1 := by
        have htri : Real.sqrt (tokNormSq YStar) ≤
            Real.sqrt (tokNormSq X₀) + Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) := by
          have h := sqrt_tokNormSq_add_le X₀ (fun i => YStar i - X₀ i)
          have heq : (fun i => X₀ i + (YStar i - X₀ i)) = YStar := by funext i; abel
          have hneg : tokNormSq (fun i => YStar i - X₀ i) = tokNormSq (fun i => X₀ i - YStar i) :=
            Finset.sum_congr rfl fun i _ => by rw [norm_sub_rev]
          rwa [heq, hneg] at h
        linarith [hY.trans (min_le_left 1 _)]
      have hsm_le : smoothConst0 2 2 (1 / 4) R_W M_B
          (Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) + Real.sqrt (tokNormSq YStar)) ≤ β₀ := by
        have hR_le : Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) + Real.sqrt (tokNormSq YStar) ≤
            R_r_cap := by dsimp only [R_r_cap]; linarith
        have hsm_pos : 0 ≤ Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) + Real.sqrt (tokNormSq YStar) :=
          add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (tokMax_nonneg (by norm_num : 0 < 2) X₀)
              (mul_nonneg (by dsimp only [R_W]; norm_num) (Real.sqrt_nonneg _))))
            (Real.sqrt_nonneg _)
        unfold smoothConst0 β₀; unfold smoothConst0; dsimp only
        gcongr
      have hpos : 0 < smoothConst0 2 2 (1 / 4) R_W M_B
          (Real.sqrt 2 * (tokMax (by norm_num : 0 < 2) X₀ + R_W * Real.sqrt 2) + Real.sqrt (tokNormSq YStar)) :=
        smoothConst0_pos 2 2 (by norm_num) (by dsimp only [R_W]; norm_num)
          (by dsimp only [M_B, R_B]; positivity)
          (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (tokMax_nonneg (by norm_num : 0 < 2) X₀)
              (mul_nonneg (by dsimp only [R_W]; norm_num) (Real.sqrt_nonneg _))))
            (Real.sqrt_nonneg _))
      exact (min_le_left _ _).trans (one_div_le_one_div_of_le hpos hsm_le)
    have hmain := preNorm_attn_joint_gd_global_convergence (T := 2) (d := 2) (L := L)
      (ε := 1 / 4) (β := 1) (R_W := R_W) (R_B := R_B) (c_η := c_η)
      (by norm_num) (by norm_num) hL (le_refl 2) (by norm_num) (by norm_num)
      (by dsimp only [R_W]; norm_num) (by dsimp only [R_W]; norm_num) (by dsimp only [R_B]; norm_num)
      YStar B₀ W₀
      (fun _ => by rw [sub_self]; simp [frobNorm, frobInner_eq_sum]; dsimp only [R_B]; norm_num)
      (fun _ => by simp [W₀, frobNorm, frobInner_eq_sum]; dsimp only [R_W]; norm_num)
      hcol_small hpert hcη_pos hβ_mono (min_le_right _ _)
      (by
        have hpos_q : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
        have h1 : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
            (R_W / 2) * (1 - Real.sqrt q) / (c_η * C_W) :=
          hY.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := (le_div_iff₀ (mul_pos hcη_pos hCW_pos)).mp h1
        have h3 : c_η * C_W * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) / (1 - Real.sqrt q) ≤ R_W / 2 :=
          (div_le_iff₀ hpos_q).mpr
            ((by ring : c_η * C_W * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) =
              Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) * (c_η * C_W)).le.trans h2)
        dsimp only
        rw [hr₀_eq]
        dsimp only [C_W, Lφ1, Kg2, M_B, q, μ₀, s₀, gap, s] at h3
        exact h3)
      (by
        have hpos_q : 0 < 1 - Real.sqrt q := sub_pos.mpr hsq_lt
        have h1 : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
            (R_B / 2) * (1 - Real.sqrt q) / (c_η * C_B) :=
          hY.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h2 := (le_div_iff₀ (mul_pos hcη_pos hCB_pos)).mp h1
        have h3 : c_η * C_B * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) / (1 - Real.sqrt q) ≤ R_B / 2 :=
          (div_le_iff₀ hpos_q).mpr
            ((by ring : c_η * C_B * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) =
              Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) * (c_η * C_B)).le.trans h2)
        dsimp only
        rw [hr₀_eq]
        dsimp only [C_B, Lφ1, Kg2, M_B, q, μ₀, s₀, gap, s] at h3
        exact h3)
    exact ⟨fun t => (hmain.2.2.2.1 t).2.2, hmain.2.2.2.2⟩

end TheoryLab.NNSubRiemannian.A44AttnExactGD
