import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A44PreNormAttnExactGradGD
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# A45 (`A-ATTN-TRUE-PL` | `A43 × A39 × C04 × O07 × O45`):
# Aggregate Token-Frame Conditioning & Finite-Step Asymmetric Polar Training
# With True End-to-End Backpropagated Gradients

Closes the flagship `P0` target **`A-ATTN-TRUE-PL`** from `CONJECTURES.md` and Referee Audit R2:
replaces `A43`'s proxy gradient with the **exact end-to-end backpropagated gradient**
`A44.exactGradW` on the pre-norm `RMSNorm_ε` residual self-attention stack
`X_{ℓ+1} = X_ℓ + (1/L) W_ℓ Z_ℓ(X_ℓ)` (`Z_ℓ(X) = attnAvg B_ℓ (rnSeq ε X)`), under only the
initial **depth-aggregated feature-frame condition**
`(1/L) ∑_{ℓ=0}^{L-1} Z_ℓ(X₀)ᵀ Z_ℓ(X₀) ⪰ σ² I_T` (allowing `T > d` via complementary layers!).

Exported individually named mathematical primitives:
1. **Spectral / `outerVec` Duality Bridges**: `norm_matCLM_le_of_specLe`, `specLe_of_frobNorm_le`,
   `specLe_outerVec_le`, `abs_frobInner_sum_outerVec_le`, `frobNorm_sum_outerVec_le_of_specLe`.
2. **Attention Feature Bounds**: `attnFeat`, `featM`, `featK`, `attnFeat_frobNorm_le`,
   `attnFeat_frob_lip`, `attnPullback_frob_le` — proving `‖Z_ℓ(X)‖_F ≤ √(dT)` and
   `‖Z_ℓ(X) - Z_ℓ(X')‖_F ≤ √(T/ε)(1 + 4 d ‖B_ℓ‖_F) ‖X - X'‖_F` (exact constant `4`!).
3. **Exact Value-Only Forward/Backward Bounds & `HasDerivAt`**:
   `hasDerivAt_preNormAttn_inner_W_line`, `preNormAttn_state_drift_specLe`,
   `preNormAttn_delta_bounds_specLe` (with fixed top cotangent `r`, zero second derivatives!).
4. **Aggregate Token-Frame Condition & True Local PL**:
   `AggFrameCond`, `aggFrame_init_grad_lower`, `preNorm_attn_aggFrame_true_pl`:
   `max_ℓ ‖W_ℓ‖_op ≤ R_* ⇒ (σ² / (2L)) L(W) ≤ ∑_ℓ ‖∇_{W_ℓ} L(W)‖_F²`.
5. **Finite-Step Asymmetric Polar Optimizer Confinement & Hitting Time**:
   `exists_asymPolar_traj`, `asymPolar_one_step_progress`,
   `preNorm_attn_aggFrame_asymPolar_hitting` — under arbitrary time-varying commuting SPD factors
   `r I ⪯ R_{ℓ,t} ⪯ I`, `l I ⪯ H_{ℓ,t}⁻¹ R_{ℓ,t} ⪯ u I`, and ANY polar selection `IsRectPolar`,
   proves `e_{t+1} ≤ e_t - h q / 2`, `τ_h ≤ ⌈2 e₀ / (h q)⌉`, and `max_{t ≤ τ_h, ℓ} ‖W_{ℓ,t}‖_op ≤ R_*`.
6. **Concrete `T > d` Witness (`a45_t_gt_d_complementary_attn_witness`)**:
   `d = 1, T = 2, L = 2, ε = 1`, unequal positive input tokens `X₀ = [1, 2]`, uniform `B₀ = 0` and
   non-uniform `B₁ = [[1]]` — each individual layer has rank 1 (singular!), yet their depth average
   satisfies `AggFrameCond` with explicit `σ > 0`, and a genuine non-isotropic asymmetric polar
   trajectory (`d_a = 2, d_b = 1`) hits `{e_t ≤ 4 h M² / q}` within `⌈2 e₀ / (h q)⌉` steps while
   staying inside `‖W_{ℓ,t}‖_op ≤ R_*`.
-/

namespace TheoryLab.NNSubRiemannian.A45AttnTruePL

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A39PrePostNorm
open TheoryLab.NNSubRiemannian.A41TrainedPrePost
open TheoryLab.NNSubRiemannian.A43AttnPrePost
open TheoryLab.NNSubRiemannian.A44AttnExactGD
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

/-! ### 1. Spectral-Norm, `matCLM`, and `outerVec` Duality Bridges -/

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) * Real.exp x ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  nlinarith

private lemma pow_one_add_div_le_exp {x : ℝ} (hx0 : 0 ≤ x) {L : ℕ} (hL : 0 < L) :
    (1 + x / (L : ℝ)) ^ L ≤ Real.exp x := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  calc (1 + x / (L : ℝ)) ^ L
      ≤ (Real.exp (x / (L : ℝ))) ^ L :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (x / (L : ℝ))]) L
    _ = Real.exp ((L : ℝ) * (x / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp x := by congr 1; field_simp [hL_pos.ne']

private lemma quad_det_tr_ge (a b c x y : ℝ) :
    (a * c - b ^ 2) * (x ^ 2 + y ^ 2) ≤ (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
  have hid : (a + c) * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) -
      (a * c - b ^ 2) * (x ^ 2 + y ^ 2) = (a * x + b * y) ^ 2 + (b * x + c * y) ^ 2 := by ring
  linarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + c * y)]

private lemma exp_sq_le_three {x : ℝ} (hx : x ≤ 1 / 2) : Real.exp x ^ 2 ≤ 3 := by
  rw [← Real.exp_nat_mul]
  have hle : ((2 : ℕ) : ℝ) * x ≤ 1 := by
    rw [Nat.cast_ofNat]; linarith
  calc Real.exp (((2 : ℕ) : ℝ) * x) ≤ Real.exp 1 := Real.exp_le_exp.mpr hle
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

private lemma exp_sub_one_le_exp_mul {x : ℝ} :
    Real.exp x - 1 ≤ Real.exp x * x := by
  have h := Real.add_one_le_exp (-x)
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

private lemma frobInner_add_left' {d : ℕ} (A B C : Matrix (Fin d) (Fin d) ℝ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]

/-- Exact equivalence between `EuclideanSpace` inner product and `dotProduct`. -/
lemma inner_euc_eq_dot {d : ℕ} (u v : Euc d) :
    inner ℝ u v = dotProduct (fun i => u i) (fun i => v i) := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- `matCLM W u` agrees coordinatewise with `W.mulVec (fun i => u i)`. -/
lemma matCLM_apply_eq_mulVec {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (u : Euc d) (i : Fin d) :
    matCLM W u i = W.mulVec (fun j => u j) i := by
  simp [matCLM_apply, Matrix.mulVec, dotProduct]

/-- Spectral-norm bound implies `EuclideanSpace` operator bound `‖matCLM W u‖ ≤ c * ‖u‖`. -/
lemma norm_matCLM_le_of_specLe {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hW : SpecLe W c) (u : Euc d) :
    ‖matCLM W u‖ ≤ c * ‖u‖ := by
  have hsq : ‖matCLM W u‖ ^ 2 ≤ (c * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc_eq_dot,
        mul_pow, ← real_inner_self_eq_norm_sq, inner_euc_eq_dot]
    have h := hW.2 (fun j => u j)
    simpa [matCLM_apply_eq_mulVec] using h
  have hr : 0 ≤ c * ‖u‖ := mul_nonneg hW.1 (norm_nonneg u)
  nlinarith [norm_nonneg (matCLM W u)]

/-- Frobenius norm bound implies spectral-norm bound `SpecLe`. -/
lemma specLe_of_frobNorm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hA : frobNorm A ≤ c) : SpecLe A c := by
  have hc : 0 ≤ c := le_trans (frobNorm_nonneg A) hA
  refine (specLe_iff_sqrt A c).mpr ⟨hc, fun v => ?_⟩
  let u : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm v
  have h1 : ‖matCLM A u‖ ≤ frobNorm A * ‖u‖ := by
    have h := (matCLM A).le_opNorm u
    exact h.trans (mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm A) (norm_nonneg u))
  have h2 : ‖matCLM A u‖ ≤ c * ‖u‖ :=
    h1.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg u))
  have hL : ‖matCLM A u‖ = Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_euc_eq_dot]
    congr 1; simp [matCLM_apply_eq_mulVec, u]
  have hR : ‖u‖ = Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_euc_eq_dot]
    rfl
  rwa [hL, hR] at h2

/-- Spectral norm of a rank-1 matrix `outerVec u v` is at most `‖u‖ * ‖v‖`. -/
lemma specLe_outerVec_le {d : ℕ} (u v : Euc d) :
    SpecLe (outerVec u v) (‖u‖ * ‖v‖) := by
  refine ⟨mul_nonneg (norm_nonneg u) (norm_nonneg v), fun x => ?_⟩
  let xe : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm x
  have hm : ∀ i : Fin d, (outerVec u v).mulVec x i = (inner ℝ v xe) * u i := by
    intro i
    simp only [outerVec, Matrix.mulVec, dotProduct, Matrix.of_apply, inner_euc_eq_dot]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change u i * v k * x k = v k * x k * u i
    ring
  have hdotL : dotProduct ((outerVec u v).mulVec x) ((outerVec u v).mulVec x) =
      (inner ℝ v xe) ^ 2 * ‖u‖ ^ 2 := by
    have hinner : ‖u‖ ^ 2 = ∑ i : Fin d, u i * u i := by
      rw [← real_inner_self_eq_norm_sq u, inner_euc_eq_dot u u, dotProduct]
    rw [hinner, dotProduct]
    simp_rw [hm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hdotR : dotProduct x x = ‖xe‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc_eq_dot]; rfl
  have hcs : (inner ℝ v xe) ^ 2 ≤ ‖v‖ ^ 2 * ‖xe‖ ^ 2 := by
    have h := abs_real_inner_le_norm v xe
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs, mul_pow] using hsq
  rw [hdotL, hdotR]
  nlinarith [sq_nonneg ‖u‖]

/-- Spectral norm of `∑ i, outerVec (a i) (b i)` is at most `√(tokNormSq a) * √(tokNormSq b)`. -/
lemma specLe_sum_outerVec {T d : ℕ} (a b : Fin T → Euc d) :
    SpecLe (∑ i : Fin T, outerVec (a i) (b i))
      (Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b)) := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), fun x => ?_⟩
  let xe : Euc d := (EuclideanSpace.equiv (Fin d) ℝ).symm x
  have hvec : (∑ i : Fin T, outerVec (a i) (b i)).mulVec x =
      fun j => (∑ i : Fin T, inner ℝ (b i) xe • a i) j := by
    funext j
    have hL : (∑ i : Fin T, outerVec (a i) (b i)).mulVec x j =
        ∑ k : Fin d, (∑ i : Fin T, a i j * b i k) * x k := by
      simp [Matrix.mulVec, dotProduct, Matrix.sum_apply, outerVec]
    have hR : (∑ i : Fin T, inner ℝ (b i) xe • a i) j =
        ∑ i : Fin T, (∑ k : Fin d, b i k * x k) * a i j := by
      rw [← inner_stdBasis j, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, inner_stdBasis, inner_euc_eq_dot, dotProduct]; rfl
    rw [hL, hR]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have hdotL : dotProduct ((∑ i : Fin T, outerVec (a i) (b i)).mulVec x)
        ((∑ i : Fin T, outerVec (a i) (b i)).mulVec x) =
      ‖∑ i : Fin T, inner ℝ (b i) xe • a i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc_eq_dot, hvec]
  have hdotR : dotProduct x x = ‖xe‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc_eq_dot]; rfl
  have htri : ‖∑ i : Fin T, inner ℝ (b i) xe • a i‖ ≤
      ∑ i : Fin T, ‖a i‖ * ‖b i‖ * ‖xe‖ := by
    calc ‖∑ i : Fin T, inner ℝ (b i) xe • a i‖
        ≤ ∑ i : Fin T, ‖inner ℝ (b i) xe • a i‖ := norm_sum_le _ _
      _ = ∑ i : Fin T, |inner ℝ (b i) xe| * ‖a i‖ :=
          Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i : Fin T, (‖b i‖ * ‖xe‖) * ‖a i‖ :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (b i) xe) (norm_nonneg _)
      _ = ∑ i : Fin T, ‖a i‖ * ‖b i‖ * ‖xe‖ :=
          Finset.sum_congr rfl fun i _ => by ring
  have hcs : (∑ i : Fin T, ‖a i‖ * ‖b i‖) ^ 2 ≤ tokNormSq a * tokNormSq b := by
    simpa [tokNormSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hsum_eq : ∑ i : Fin T, ‖a i‖ * ‖b i‖ * ‖xe‖ = (∑ i : Fin T, ‖a i‖ * ‖b i‖) * ‖xe‖ := by
    rw [Finset.sum_mul]
  rw [hdotL, hdotR, mul_pow, Real.sq_sqrt (tokNormSq_nonneg a),
      Real.sq_sqrt (tokNormSq_nonneg b)]
  have hsq1 : ‖∑ i : Fin T, inner ℝ (b i) xe • a i‖ ^ 2 ≤
      ((∑ i : Fin T, ‖a i‖ * ‖b i‖) * ‖xe‖) ^ 2 := by
    rw [← hsum_eq]
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc ‖∑ i : Fin T, inner ℝ (b i) xe • a i‖ ^ 2
      ≤ (∑ i : Fin T, ‖a i‖ * ‖b i‖) ^ 2 * ‖xe‖ ^ 2 := by rwa [mul_pow] at hsq1
    _ ≤ tokNormSq a * tokNormSq b * ‖xe‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcs (sq_nonneg _)

/-- Dimension-free von Neumann inequality for summed outer products:
`‖U‖_op ≤ 1 ⇒ |⟨∑_i a_i b_iᵀ, U⟩_F| ≤ ‖a‖_F * ‖b‖_F`. -/
lemma abs_frobInner_sum_outerVec_le {T d : ℕ} (a b : Fin T → Euc d)
    {U : Matrix (Fin d) (Fin d) ℝ} (hU : SpecLe U 1) :
    |frobInner (∑ i : Fin T, outerVec (a i) (b i)) U| ≤
      Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b) := by
  have heq : frobInner (∑ i : Fin T, outerVec (a i) (b i)) U =
      ∑ i : Fin T, inner ℝ (a i) (matCLM U (b i)) := by
    rw [frobInner_sum_left']
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold frobInner
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, outerVec, inner_euc_eq_dot,
      matCLM_apply_eq_mulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
    exact Finset.sum_comm
  rw [heq]
  calc |∑ i : Fin T, inner ℝ (a i) (matCLM U (b i))|
      ≤ ∑ i : Fin T, |inner ℝ (a i) (matCLM U (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin T, ‖a i‖ * ‖matCLM U (b i)‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ i : Fin T, ‖a i‖ * ‖b i‖ :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by simpa using norm_matCLM_le_of_specLe hU (b i)) (norm_nonneg _)
    _ ≤ Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
        have hnn : 0 ≤ ∑ i : Fin T, ‖a i‖ * ‖b i‖ :=
          Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        have hsq : (∑ i : Fin T, ‖a i‖ * ‖b i‖) ^ 2 ≤
            (Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (tokNormSq_nonneg a), Real.sq_sqrt (tokNormSq_nonneg b)]
          simpa [tokNormSq] using hcs
        nlinarith [mul_nonneg (Real.sqrt_nonneg (tokNormSq a)) (Real.sqrt_nonneg (tokNormSq b))]

/-- Frobenius inner product of two token sequences. -/
noncomputable def tokInner {T d : ℕ} (X Y : Fin T → Euc d) : ℝ :=
  ∑ i : Fin T, inner ℝ (X i) (Y i)

lemma tokInner_self_eq_tokNormSq {T d : ℕ} (X : Fin T → Euc d) :
    tokInner X X = tokNormSq X := by
  simp [tokInner, tokNormSq]

lemma tokInner_add_right {T d : ℕ} (X Y Z : Fin T → Euc d) :
    tokInner X (fun i => Y i + Z i) = tokInner X Y + tokInner X Z := by
  simp [tokInner, inner_add_right, Finset.sum_add_distrib]

lemma tokInner_sub_right {T d : ℕ} (X Y Z : Fin T → Euc d) :
    tokInner X (fun i => Y i - Z i) = tokInner X Y - tokInner X Z := by
  simp [tokInner, inner_sub_right, Finset.sum_sub_distrib]

/-- Exact Frobenius norm identity for `∑ i, outerVec (r i) (z i)` via columns of `r`. -/
lemma frobNorm_sum_outerVec_sq_eq {T d : ℕ} (r z : Fin T → Euc d) :
    frobNorm (∑ i : Fin T, outerVec (r i) (z i)) ^ 2 =
      ∑ c : Fin d, ‖∑ i : Fin T, r i c • z i‖ ^ 2 := by
  rw [M31.frobNorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_euc_eq_dot]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hentry : (∑ i : Fin T, outerVec (r i) (z i)) c j = ∑ i : Fin T, r i c * z i j := by
    simp [Matrix.sum_apply, outerVec]
  have hvec : (∑ i : Fin T, r i c • z i) j = ∑ i : Fin T, r i c * z i j := by
    simp [Finset.sum_apply]
  rw [hentry, hvec, sq]

/-- `SpecLe` matrix product submultiplicativity: `SpecLe A a → SpecLe B b → SpecLe (A * B) (a * b)`. -/
lemma specLe_mul' {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc dotProduct (A.mulVec (B.mulVec v)) (A.mulVec (B.mulVec v))
      ≤ a ^ 2 * dotProduct (B.mulVec v) (B.mulVec v) := hA.2 _
    _ ≤ a ^ 2 * (b ^ 2 * dotProduct v v) :=
        mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg a)
    _ = (a * b) ^ 2 * dotProduct v v := by ring

/-- `SpecLe` of `orthDiag Q d` when `Q` is orthogonal and `∀ i, |d i| ≤ c`. -/
lemma specLe_orthDiag {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {d_vec : Fin n → ℝ} {c : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : 0 ≤ c) (hd : ∀ i, |d_vec i| ≤ c) :
    SpecLe (orthDiag Q d_vec) c := by
  have hQle : SpecLe Q 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    have h : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
      have hadj : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v (Qᵀ.mulVec (Q.mulVec v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
      rw [hadj, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    linarith
  have hQTle : SpecLe Qᵀ 1 := specLe_transpose hQle
  have hDle : SpecLe (Matrix.diagonal d_vec) c := by
    refine ⟨hc, fun v => ?_⟩
    simp only [Matrix.mulVec_diagonal, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : d_vec i ^ 2 ≤ c ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    nlinarith [sq_nonneg (v i)]
  have h := specLe_mul' (specLe_mul' hQle hDle) hQTle
  simpa [orthDiag] using h

/-- Exact Frobenius-norm inequality for `U * R` using `SpecLe R 1`: `frobInner (A * R) U = frobInner A (U * Rᵀ)`. -/
lemma frobInner_mul_right_eq {d : ℕ} (A U R : Matrix (Fin d) (Fin d) ℝ) (hRs : Rᵀ = R) :
    frobInner (A * R) U = frobInner A (U * R) := by
  unfold frobInner
  rw [Matrix.transpose_mul, hRs, Matrix.mul_assoc]
  calc Matrix.trace (R * (Aᵀ * U))
      = Matrix.trace ((Aᵀ * U) * R) := Matrix.trace_mul_comm R (Aᵀ * U)
    _ = Matrix.trace (Aᵀ * (U * R)) := by rw [Matrix.mul_assoc]

/-! ### 2. Attention Feature Bounds (`M = √(dT)`, `K = √(T/ε)(1 + 4 d ‖B‖_F)`) -/

/-- Actual pre-norm `RMSNorm_ε` attended feature map `Z_ℓ(X) = attnAvg B (rnSeq ε X)`. -/
noncomputable def attnFeat {T d : ℕ} (ε : ℝ) (B : Matrix (Fin d) (Fin d) ℝ)
    (X : Fin T → Euc d) : Fin T → Euc d :=
  attnAvg B (rnSeq ε X)

/-- Uniform Frobenius feature bound `M = √(d T)`. -/
noncomputable def featM (d T : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) * (T : ℝ))

/-- Uniform Frobenius Lipschitz constant `K = √(T / ε) (1 + 4 d M_B)`. -/
noncomputable def featK (d T : ℕ) (ε M_B : ℝ) : ℝ :=
  Real.sqrt ((T : ℝ) / ε) * (1 + 4 * (d : ℝ) * M_B)

lemma featM_pos {d T : ℕ} (hd : 0 < d) (hT : 0 < T) : 0 < featM d T :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hT))

lemma featK_pos {d T : ℕ} {ε M_B : ℝ} (hd : 0 < d) (hT : 0 < T) (hε : 0 < ε) (hMB : 0 ≤ M_B) :
    0 < featK d T ε M_B :=
  mul_pos (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hT) hε)) (by positivity)

lemma featK_mono {d T : ℕ} {ε M₁ M₂ : ℝ} (_hε : 0 < ε) (h : M₁ ≤ M₂) :
    featK d T ε M₁ ≤ featK d T ε M₂ := by
  unfold featK
  exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) (Real.sqrt_nonneg _)

/-- `‖Z_ℓ(X)‖_F ≤ √(d T) = M` for all `X`. -/
lemma attnFeat_frobNorm_le {T d : ℕ} {ε : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B : Matrix (Fin d) (Fin d) ℝ) (X : Fin T → Euc d) :
    Real.sqrt (tokNormSq (attnFeat ε B X)) ≤ featM d T := by
  have hsq : tokNormSq (attnFeat ε B X) ≤ (d : ℝ) * (T : ℝ) := by
    unfold tokNormSq
    have hpt : ∀ i : Fin T, ‖attnFeat ε B X i‖ ^ 2 ≤ (d : ℝ) := fun i => by
      have h1 : ‖attnFeat ε B X i‖ ≤ Real.sqrt (d : ℝ) :=
        norm_attnAvg_le_of_tokMax hT B (rnSeq ε X) (tokMax_rnSeq_le hT hd hε X) i
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg d)] at h2
    calc ∑ i : Fin T, ‖attnFeat ε B X i‖ ^ 2
        ≤ ∑ _i : Fin T, (d : ℝ) := Finset.sum_le_sum fun i _ => hpt i
      _ = (d : ℝ) * (T : ℝ) := by simp [mul_comm]
  exact Real.sqrt_le_sqrt hsq

/-- Global Frobenius Lipschitzness of `rmsNormEps`: `‖RMSNorm_ε(x) - RMSNorm_ε(y)‖ ≤ (1/√ε) ‖x - y‖`. -/
lemma norm_rmsNormEps_sub_le_inv_sqrt {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (x y : Euc d) :
    ‖rmsNormEps ε x - rmsNormEps ε y‖ ≤ (1 / Real.sqrt ε) * ‖x - y‖ := by
  have hdiff : ∀ z : Euc d, HasFDerivAt (rmsNormEps ε) (rmsNormEpsDerivCLM ε z) z :=
    fun z => hasFDerivAt_rmsNormEps hd hε z
  have hbd : ∀ z : Euc d, ‖rmsNormEpsDerivCLM ε z‖ ≤ 1 / Real.sqrt ε := fun z => by
    have h := rmsNormEpsDerivCLM_opNorm_le_div hd hε (c₀ := 0) le_rfl (x := z) (by simp)
    simpa using h
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := rmsNormEps ε) (f' := rmsNormEpsDerivCLM ε) (s := Set.univ) (C := 1 / Real.sqrt ε)
    (fun z _ => (hdiff z).hasFDerivWithinAt)
    (fun z _ => hbd z)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  exact hmvt

/-- Exact Frobenius Lipschitzness of `attnFeat`:
`‖Z_ℓ(X) - Z_ℓ(X')‖_F ≤ √(T/ε)(1 + 4 d ‖B‖_F) ‖X - X'‖_F`. -/
theorem attnFeat_frob_lip {T d : ℕ} {ε : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B : Matrix (Fin d) (Fin d) ℝ) (X X' : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i)) ≤
      featK d T ε (frobNorm B) * Real.sqrt (tokNormSq (fun i => X i - X' i)) := by
  let Z := rnSeq ε X
  let Z' := rnSeq ε X'
  let ΔZ : Fin T → Euc d := fun i => Z i - Z' i
  have hZbd : ∀ j : Fin T, ‖Z' j‖ ≤ Real.sqrt (d : ℝ) := fun j =>
    (norm_le_tokMax hT Z' j).trans (tokMax_rnSeq_le hT hd hε X')
  have hZbd' : ∀ j : Fin T, ‖Z j‖ ≤ Real.sqrt (d : ℝ) := fun j =>
    (norm_le_tokMax hT Z j).trans (tokMax_rnSeq_le hT hd hε X)
  have hΔZ_le : Real.sqrt (tokNormSq ΔZ) ≤
      (1 / Real.sqrt ε) * Real.sqrt (tokNormSq (fun i => X i - X' i)) := by
    have hsq : tokNormSq ΔZ ≤ (1 / ε) * tokNormSq (fun i => X i - X' i) := by
      unfold tokNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := norm_rmsNormEps_sub_le_inv_sqrt hd hε (X i) (X' i)
      have hsqi := pow_le_pow_left₀ (norm_nonneg _) hi 2
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt hε.le, ← one_div] at hsqi
      exact hsqi
    calc Real.sqrt (tokNormSq ΔZ)
        ≤ Real.sqrt ((1 / ε) * tokNormSq (fun i => X i - X' i)) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 / ε) * Real.sqrt (tokNormSq (fun i => X i - X' i)) :=
          Real.sqrt_mul (by positivity) _
      _ = (1 / Real.sqrt ε) * Real.sqrt (tokNormSq (fun i => X i - X' i)) := by
          rw [one_div, Real.sqrt_inv, ← one_div]
  have hpt : ∀ i : Fin T, ‖attnFeat ε B X i - attnFeat ε B X' i‖ ≤
      (1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ) := fun i => by
    have hdecomp : attnFeat ε B X i - attnFeat ε B X' i =
        (∑ j : Fin T, attnProb B Z i j • ΔZ j) +
        (∑ j : Fin T, (attnProb B Z i j - attnProb B Z' i j) • Z' j) := by
      simp [attnFeat, attnAvg, ΔZ, smul_sub, sub_smul, Finset.sum_sub_distrib]
      abel
    have ht1 : ‖∑ j : Fin T, attnProb B Z i j • ΔZ j‖ ≤ Real.sqrt (tokNormSq ΔZ) := by
      calc ‖∑ j : Fin T, attnProb B Z i j • ΔZ j‖
          ≤ ∑ j : Fin T, attnProb B Z i j * ‖ΔZ j‖ := by
            calc _ ≤ ∑ j : Fin T, ‖attnProb B Z i j • ΔZ j‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun j _ => by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (attnProb_pos hT B Z i j)]
        _ ≤ ∑ j : Fin T, attnProb B Z i j * Real.sqrt (tokNormSq ΔZ) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (norm_le_sqrt_tokNormSq ΔZ j) (attnProb_pos hT B Z i j).le
        _ = Real.sqrt (tokNormSq ΔZ) := by
            rw [← Finset.sum_mul, attnProb_sum_one hT B Z i, one_mul]
    have hlogit : ∀ j : Fin T,
        |attnLogits B Z' i j - attnLogits B Z i j| ≤
          2 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := fun j => by
      have heq : attnLogits B Z' i j - attnLogits B Z i j =
          -(inner ℝ (ΔZ i) (matCLM B (Z' j)) + inner ℝ (Z i) (matCLM B (ΔZ j))) := by
        simp [attnLogits, ΔZ, inner_sub_left, inner_sub_right, map_sub]
      rw [heq, abs_neg]
      have hBop := matCLM_opNorm_le_frobNorm B
      have h1 : |inner ℝ (ΔZ i) (matCLM B (Z' j))| ≤
          Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by
        calc |inner ℝ (ΔZ i) (matCLM B (Z' j))|
            ≤ ‖ΔZ i‖ * ‖matCLM B (Z' j)‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (tokNormSq ΔZ) * (frobNorm B * ‖Z' j‖) :=
              mul_le_mul (norm_le_sqrt_tokNormSq ΔZ i)
                (((matCLM B).le_opNorm (Z' j)).trans (mul_le_mul_of_nonneg_right hBop (norm_nonneg _)))
                (norm_nonneg _) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (tokNormSq ΔZ) * (frobNorm B * Real.sqrt (d : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hZbd j) (frobNorm_nonneg B))
                (Real.sqrt_nonneg _)
          _ = Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by ring
      have h2 : |inner ℝ (Z i) (matCLM B (ΔZ j))| ≤
          Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by
        calc |inner ℝ (Z i) (matCLM B (ΔZ j))|
            ≤ ‖Z i‖ * ‖matCLM B (ΔZ j)‖ := abs_real_inner_le_norm _ _
          _ ≤ Real.sqrt (d : ℝ) * (frobNorm B * ‖ΔZ j‖) :=
              mul_le_mul (hZbd' i)
                (((matCLM B).le_opNorm (ΔZ j)).trans (mul_le_mul_of_nonneg_right hBop (norm_nonneg _)))
                (norm_nonneg _) (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (d : ℝ) * (frobNorm B * Real.sqrt (tokNormSq ΔZ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_sqrt_tokNormSq ΔZ j) (frobNorm_nonneg B))
                (Real.sqrt_nonneg _)
          _ = Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by ring
      linarith [abs_add_le (inner ℝ (ΔZ i) (matCLM B (Z' j))) (inner ℝ (Z i) (matCLM B (ΔZ j)))]
    have hl1 : ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| ≤
        4 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by
      have hM_nn : 0 ≤ 2 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) :=
        mul_nonneg (mul_nonneg (by positivity) (frobNorm_nonneg B)) (Real.sqrt_nonneg _)
      have hsm : ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| ≤
          2 * (2 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ)) :=
        smProb_l1_sub_le hT (attnLogits B Z i) (attnLogits B Z' i) hM_nn hlogit
      linarith
    have ht2 : ‖∑ j : Fin T, (attnProb B Z i j - attnProb B Z' i j) • Z' j‖ ≤
        4 * (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by
      calc ‖∑ j : Fin T, (attnProb B Z i j - attnProb B Z' i j) • Z' j‖
          ≤ ∑ j : Fin T, |attnProb B Z i j - attnProb B Z' i j| * ‖Z' j‖ := by
            calc _ ≤ ∑ j : Fin T, ‖(attnProb B Z i j - attnProb B Z' i j) • Z' j‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j| * Real.sqrt (d : ℝ) :=
            Finset.sum_le_sum fun j _ => by
              rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (hZbd j) (abs_nonneg _)
        _ = (∑ j : Fin T, |attnProb B Z' i j - attnProb B Z i j|) * Real.sqrt (d : ℝ) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (4 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ)) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right hl1 (Real.sqrt_nonneg _)
        _ = 4 * (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by
            have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg d)
            calc (4 * Real.sqrt (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ)) * Real.sqrt (d : ℝ)
                = 4 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by ring
              _ = 4 * (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq ΔZ) := by rw [hdsq]
    rw [hdecomp]
    linarith [norm_add_le (∑ j : Fin T, attnProb B Z i j • ΔZ j)
      (∑ j : Fin T, (attnProb B Z i j - attnProb B Z' i j) • Z' j)]
  have hsum_bd : Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i)) ≤
      Real.sqrt (T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) := by
    have hsq : tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i) ≤
        (T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) ^ 2 := by
      unfold tokNormSq
      calc ∑ i : Fin T, ‖attnFeat ε B X i - attnFeat ε B X' i‖ ^ 2
          ≤ ∑ _i : Fin T, ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hpt i) 2
        _ = (T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) ^ 2 := by simp
    calc Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i))
        ≤ Real.sqrt ((T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq ΔZ)) := by
          have hfac_nn : 0 ≤ 1 + 4 * (d : ℝ) * frobNorm B :=
            add_nonneg zero_le_one (mul_nonneg (by positivity) (frobNorm_nonneg B))
          rw [Real.sqrt_mul (Nat.cast_nonneg T), Real.sqrt_sq (mul_nonneg hfac_nn (Real.sqrt_nonneg _))]
  calc Real.sqrt (tokNormSq (fun i => attnFeat ε B X i - attnFeat ε B X' i))
      ≤ Real.sqrt (T : ℝ) * ((1 + 4 * (d : ℝ) * frobNorm B) *
          ((1 / Real.sqrt ε) * Real.sqrt (tokNormSq (fun i => X i - X' i)))) := by
        have hfac_nn : 0 ≤ 1 + 4 * (d : ℝ) * frobNorm B :=
          add_nonneg zero_le_one (mul_nonneg (by positivity) (frobNorm_nonneg B))
        exact hsum_bd.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hΔZ_le hfac_nn) (Real.sqrt_nonneg _))
    _ = (Real.sqrt (T : ℝ) / Real.sqrt ε) * (1 + 4 * (d : ℝ) * frobNorm B) *
          Real.sqrt (tokNormSq (fun i => X i - X' i)) := by ring
    _ = featK d T ε (frobNorm B) * Real.sqrt (tokNormSq (fun i => X i - X' i)) := by
        unfold featK; rw [Real.sqrt_div (Nat.cast_nonneg T)]

/-- Exact backward Jacobian Frobenius bound in terms of `SpecLe W R` and `featK`:
`‖(D_X Z_ℓ(X))^* Wᵀ δ‖_F ≤ featK d T ε (frobNorm B) * R * ‖δ‖_F`. -/
lemma attnPullback_frob_le {T d : ℕ} {ε R : ℝ} (hT : 0 < T) (hd : 0 < d) (hε : 0 < ε)
    (B W : Matrix (Fin d) (Fin d) ℝ) (hW : SpecLe W R)
    (X δ : Fin T → Euc d) :
    Real.sqrt (tokNormSq (fun k =>
      rmsNormEpsDerivCLM ε (X k) (attnAdjG B W (rnSeq ε X) δ k))) ≤
      featK d T ε (frobNorm B) * R * Real.sqrt (tokNormSq δ) := by
  let Z := rnSeq ε X
  let p := attnProb B Z
  let zbar := attnAvg B Z
  let c : Fin T → Euc d := fun i => matCLM Wᵀ (δ i)
  have hWT : SpecLe Wᵀ R := specLe_transpose hW
  have hc_norm : ∀ i, ‖c i‖ ≤ R * ‖δ i‖ := fun i => norm_matCLM_le_of_specLe hWT (δ i)
  have hc_frob : Real.sqrt (tokNormSq c) ≤ R * Real.sqrt (tokNormSq δ) := by
    have hsq : tokNormSq c ≤ R ^ 2 * tokNormSq δ := by
      unfold tokNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hc_norm i) 2
        rwa [mul_pow] at this
    calc Real.sqrt (tokNormSq c)
        ≤ Real.sqrt (R ^ 2 * tokNormSq δ) := Real.sqrt_le_sqrt hsq
      _ = R * Real.sqrt (tokNormSq δ) := by rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hW.1]
  have hZbd : ∀ j, ‖Z j‖ ≤ Real.sqrt (d : ℝ) := fun j =>
    (norm_le_tokMax hT Z j).trans (tokMax_rnSeq_le hT hd hε X)
  have hzbar_bd : ∀ i, ‖zbar i‖ ≤ Real.sqrt (d : ℝ) := fun i =>
    norm_attnAvg_le_of_tokMax hT B Z (tokMax_rnSeq_le hT hd hε X) i
  have hcol_bound : Real.sqrt (tokNormSq (fun k => ∑ i : Fin T, p i k • c i)) ≤
      Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by
    have hpt : ∀ k : Fin T, ‖∑ i : Fin T, p i k • c i‖ ^ 2 ≤
        (∑ i : Fin T, p i k) * tokNormSq c := fun k => by
      have htri : ‖∑ i : Fin T, p i k • c i‖ ≤ ∑ i : Fin T, p i k * ‖c i‖ := by
        calc _ ≤ ∑ i : Fin T, ‖p i k • c i‖ := norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun i _ => by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (attnProb_pos hT B Z i k)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => p i k) (fun i => ‖c i‖)
      have hp2 : ∑ i : Fin T, p i k ^ 2 ≤ ∑ i : Fin T, p i k :=
        Finset.sum_le_sum fun i _ => by
          have hp0 := (attnProb_pos hT B Z i k).le
          have hp1 : p i k ≤ 1 := by
            have := Finset.single_le_sum (f := fun j => p i j) (fun j _ => (attnProb_pos hT B Z i j).le) (Finset.mem_univ k)
            linarith [attnProb_sum_one hT B Z i]
          nlinarith
      have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      exact hsq.trans (mul_le_mul_of_nonneg_right hp2 (tokNormSq_nonneg c))
    have hsum : tokNormSq (fun k => ∑ i : Fin T, p i k • c i) ≤ (T : ℝ) * tokNormSq c := by
      unfold tokNormSq
      calc ∑ k : Fin T, ‖∑ i : Fin T, p i k • c i‖ ^ 2
          ≤ ∑ k : Fin T, (∑ i : Fin T, p i k) * tokNormSq c := Finset.sum_le_sum fun k _ => hpt k
        _ = (∑ k : Fin T, ∑ i : Fin T, p i k) * tokNormSq c := (Finset.sum_mul _ _ _).symm
        _ = (T : ℝ) * tokNormSq c := by
            rw [Finset.sum_comm]
            congr 1
            simp [p, attnProb_sum_one hT B Z]
    calc Real.sqrt (tokNormSq (fun k => ∑ i : Fin T, p i k • c i))
        ≤ Real.sqrt ((T : ℝ) * tokNormSq c) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := Real.sqrt_mul (Nat.cast_nonneg T) _
  have hcol_scalar : Real.sqrt (∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2) ≤
      Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by
    have hsum : ∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2 ≤ (T : ℝ) * tokNormSq c := by
      have hpt : ∀ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2 ≤
          (∑ i : Fin T, p i k) * tokNormSq c := fun k => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => p i k) (fun i => ‖c i‖)
        have hp2 : ∑ i : Fin T, p i k ^ 2 ≤ ∑ i : Fin T, p i k :=
          Finset.sum_le_sum fun i _ => by
            have hp0 := (attnProb_pos hT B Z i k).le
            have hp1 : p i k ≤ 1 := by
              have := Finset.single_le_sum (f := fun j => p i j) (fun j _ => (attnProb_pos hT B Z i j).le) (Finset.mem_univ k)
              linarith [attnProb_sum_one hT B Z i]
            nlinarith
        exact hcs.trans (mul_le_mul_of_nonneg_right hp2 (tokNormSq_nonneg c))
      calc ∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2
          ≤ ∑ k : Fin T, (∑ i : Fin T, p i k) * tokNormSq c := Finset.sum_le_sum fun k _ => hpt k
        _ = (∑ i : Fin T, ∑ k : Fin T, p i k) * tokNormSq c := by
            rw [← Finset.sum_mul, Finset.sum_comm]
        _ = (T : ℝ) * tokNormSq c := by simp [p, attnProb_sum_one hT B Z]
    calc Real.sqrt (∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2)
        ≤ Real.sqrt ((T : ℝ) * tokNormSq c) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := Real.sqrt_mul (Nat.cast_nonneg T) _
  let t1 : Fin T → Euc d := fun k => ∑ i : Fin T, p i k • c i
  let w : Fin T → Fin T → ℝ := fun i j => p i j * inner ℝ (c i) (Z j - zbar i)
  let t2 : Fin T → Euc d := fun k => ∑ j : Fin T, w k j • matCLM B (Z j)
  let t3 : Fin T → Euc d := fun k => ∑ i : Fin T, w i k • matCLM Bᵀ (Z i)
  have hw_abs : ∀ i j, |w i j| ≤ 2 * Real.sqrt (d : ℝ) * p i j * ‖c i‖ := fun i j => by
    dsimp only [w]
    rw [abs_mul, abs_of_pos (attnProb_pos hT B Z i j)]
    have hzd : ‖Z j - zbar i‖ ≤ 2 * Real.sqrt (d : ℝ) := by
      linarith [norm_sub_le (Z j) (zbar i), hZbd j, hzbar_bd i]
    have hin : |inner ℝ (c i) (Z j - zbar i)| ≤ 2 * Real.sqrt (d : ℝ) * ‖c i‖ := by
      calc |inner ℝ (c i) (Z j - zbar i)|
          ≤ ‖c i‖ * ‖Z j - zbar i‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖c i‖ * (2 * Real.sqrt (d : ℝ)) := mul_le_mul_of_nonneg_left hzd (norm_nonneg _)
        _ = 2 * Real.sqrt (d : ℝ) * ‖c i‖ := by ring
    nlinarith [attnProb_pos hT B Z i j]
  have hBZ : ∀ j, ‖matCLM B (Z j)‖ ≤ frobNorm B * Real.sqrt (d : ℝ) := fun j =>
    ((matCLM B).le_opNorm (Z j)).trans
      ((mul_le_mul_of_nonneg_right (matCLM_opNorm_le_frobNorm B) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hZbd j) (frobNorm_nonneg B)))
  have hBTZ : ∀ i, ‖matCLM Bᵀ (Z i)‖ ≤ frobNorm B * Real.sqrt (d : ℝ) := fun i =>
    ((matCLM Bᵀ).le_opNorm (Z i)).trans
      ((mul_le_mul_of_nonneg_right (by simpa [frobNorm_transpose] using matCLM_opNorm_le_frobNorm Bᵀ) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hZbd i) (frobNorm_nonneg B)))
  have ht2_bd : Real.sqrt (tokNormSq t2) ≤
      2 * (d : ℝ) * frobNorm B * Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by
    have hpt : ∀ k, ‖t2 k‖ ≤ 2 * (d : ℝ) * frobNorm B * ‖c k‖ := fun k => by
      calc ‖t2 k‖ ≤ ∑ j : Fin T, |w k j| * ‖matCLM B (Z j)‖ := by
            calc _ ≤ ∑ j : Fin T, ‖w k j • matCLM B (Z j)‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun j _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin T, (2 * Real.sqrt (d : ℝ) * p k j * ‖c k‖) * (frobNorm B * Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul (hw_abs k j) (hBZ j) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (attnProb_pos hT B Z k j).le) (norm_nonneg _))
        _ = (∑ j : Fin T, p k j) * (2 * (d : ℝ) * frobNorm B * ‖c k‖) := by
            have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg d)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            calc (2 * Real.sqrt (d : ℝ) * p k j * ‖c k‖) * (frobNorm B * Real.sqrt (d : ℝ))
                = p k j * (2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * frobNorm B * ‖c k‖) := by ring
              _ = p k j * (2 * (d : ℝ) * frobNorm B * ‖c k‖) := by rw [hdsq]
        _ = 2 * (d : ℝ) * frobNorm B * ‖c k‖ := by rw [attnProb_sum_one hT B Z k, one_mul]
    have hsq : tokNormSq t2 ≤ (2 * (d : ℝ) * frobNorm B) ^ 2 * tokNormSq c := by
      unfold tokNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
        rwa [mul_pow] at this
    have h1T : (1 : ℝ) ≤ Real.sqrt (T : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hT)
    calc Real.sqrt (tokNormSq t2)
        ≤ Real.sqrt ((2 * (d : ℝ) * frobNorm B) ^ 2 * tokNormSq c) := Real.sqrt_le_sqrt hsq
      _ = 2 * (d : ℝ) * frobNorm B * Real.sqrt (tokNormSq c) := by
          have hnn : 0 ≤ 2 * (d : ℝ) * frobNorm B := mul_nonneg (by positivity) (frobNorm_nonneg B)
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
      _ ≤ 2 * (d : ℝ) * frobNorm B * (Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.sqrt_nonneg _) h1T)
            (mul_nonneg (by positivity) (frobNorm_nonneg B))
      _ = 2 * (d : ℝ) * frobNorm B * Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by ring
  have ht3_bd : Real.sqrt (tokNormSq t3) ≤
      2 * (d : ℝ) * frobNorm B * Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by
    have hpt : ∀ k, ‖t3 k‖ ≤ 2 * (d : ℝ) * frobNorm B * (∑ i : Fin T, p i k * ‖c i‖) := fun k => by
      calc ‖t3 k‖ ≤ ∑ i : Fin T, |w i k| * ‖matCLM Bᵀ (Z i)‖ := by
            calc _ ≤ ∑ i : Fin T, ‖w i k • matCLM Bᵀ (Z i)‖ := norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin T, (2 * Real.sqrt (d : ℝ) * p i k * ‖c i‖) * (frobNorm B * Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul (hw_abs i k) (hBTZ i) (norm_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) (attnProb_pos hT B Z i k).le) (norm_nonneg _))
        _ = 2 * (d : ℝ) * frobNorm B * (∑ i : Fin T, p i k * ‖c i‖) := by
            have hdsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg d)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            calc (2 * Real.sqrt (d : ℝ) * p i k * ‖c i‖) * (frobNorm B * Real.sqrt (d : ℝ))
                = 2 * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * frobNorm B * (p i k * ‖c i‖) := by ring
              _ = 2 * (d : ℝ) * frobNorm B * (p i k * ‖c i‖) := by rw [hdsq]
    have hsq : tokNormSq t3 ≤ (2 * (d : ℝ) * frobNorm B) ^ 2 *
        ∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2 := by
      unfold tokNormSq; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hpt k) 2
        rwa [mul_pow] at this
    calc Real.sqrt (tokNormSq t3)
        ≤ Real.sqrt ((2 * (d : ℝ) * frobNorm B) ^ 2 *
            ∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 * (d : ℝ) * frobNorm B * Real.sqrt (∑ k : Fin T, (∑ i : Fin T, p i k * ‖c i‖) ^ 2) := by
          have hnn : 0 ≤ 2 * (d : ℝ) * frobNorm B := mul_nonneg (by positivity) (frobNorm_nonneg B)
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
      _ ≤ 2 * (d : ℝ) * frobNorm B * (Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c)) :=
          mul_le_mul_of_nonneg_left hcol_scalar (mul_nonneg (by positivity) (frobNorm_nonneg B))
      _ = 2 * (d : ℝ) * frobNorm B * Real.sqrt (T : ℝ) * Real.sqrt (tokNormSq c) := by ring
  have hG_bd : Real.sqrt (tokNormSq (attnAdjG B W Z δ)) ≤
      Real.sqrt (T : ℝ) * (1 + 4 * (d : ℝ) * frobNorm B) * R * Real.sqrt (tokNormSq δ) := by
    have heq : attnAdjG B W Z δ = fun k => t1 k + t2 k + t3 k := rfl
    rw [heq]
    have h3 := sqrt_tokNormSq_add_three_le t1 t2 t3
    have htot : Real.sqrt (tokNormSq t1) + Real.sqrt (tokNormSq t2) + Real.sqrt (tokNormSq t3) ≤
        Real.sqrt (T : ℝ) * (1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq c) := by
      linarith [hcol_bound, ht2_bd, ht3_bd]
    exact (h3.trans htot).trans (by
      calc Real.sqrt (T : ℝ) * (1 + 4 * (d : ℝ) * frobNorm B) * Real.sqrt (tokNormSq c)
          ≤ Real.sqrt (T : ℝ) * (1 + 4 * (d : ℝ) * frobNorm B) * (R * Real.sqrt (tokNormSq δ)) :=
            mul_le_mul_of_nonneg_left hc_frob
              (mul_nonneg (Real.sqrt_nonneg _)
                (add_nonneg zero_le_one (mul_nonneg (by positivity) (frobNorm_nonneg B))))
        _ = _ := by ring)
  have hsq : tokNormSq (fun k => rmsNormEpsDerivCLM ε (X k) (attnAdjG B W Z δ k)) ≤
      (1 / ε) * tokNormSq (attnAdjG B W Z δ) := by
    unfold tokNormSq; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hop := rmsNormEpsDerivCLM_opNorm_le_div hd hε (c₀ := 0) le_rfl (x := X k) (by simp)
    have hnk : ‖rmsNormEpsDerivCLM ε (X k) (attnAdjG B W Z δ k)‖ ≤
        (1 / Real.sqrt ε) * ‖attnAdjG B W Z δ k‖ := by
      have := (rmsNormEpsDerivCLM ε (X k)).le_opNorm (attnAdjG B W Z δ k)
      exact this.trans (mul_le_mul_of_nonneg_right (by simpa using hop) (norm_nonneg _))
    have hsqk := pow_le_pow_left₀ (norm_nonneg _) hnk 2
    rwa [mul_pow, one_div, inv_pow, Real.sq_sqrt hε.le, ← one_div] at hsqk
  calc Real.sqrt (tokNormSq (fun k => rmsNormEpsDerivCLM ε (X k) (attnAdjG B W Z δ k)))
      ≤ Real.sqrt ((1 / ε) * tokNormSq (attnAdjG B W Z δ)) := Real.sqrt_le_sqrt hsq
    _ = (1 / Real.sqrt ε) * Real.sqrt (tokNormSq (attnAdjG B W Z δ)) := by
        rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, ← one_div]
    _ ≤ (1 / Real.sqrt ε) * (Real.sqrt (T : ℝ) * (1 + 4 * (d : ℝ) * frobNorm B) * R * Real.sqrt (tokNormSq δ)) :=
        mul_le_mul_of_nonneg_left hG_bd (by positivity)
    _ = featK d T ε (frobNorm B) * R * Real.sqrt (tokNormSq δ) := by
        unfold featK; rw [Real.sqrt_div (Nat.cast_nonneg T)]; ring

/-! ### 3. Value-Only Forward/Backward Bounds & Exact Directional Derivative -/

/-- Backward cotangent recursion with arbitrary fixed top vector `r` (independent of `YStar`). -/
noncomputable def deltaFromTopR {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ r : Fin T → Euc d) :
    ℕ → (Fin T → Euc d)
  | 0 => r
  | k + 1 =>
    if hk : k < L then
      let idx : Fin L := ⟨L - 1 - k, by omega⟩
      layerPullback (L := L) ε (B idx) (W idx)
        (preNormAttnState ε (1 / (L : ℝ)) B W X₀ idx.val)
        (deltaFromTopR ε B W X₀ r k)
    else deltaFromTopR ε B W X₀ r k

/-- Cotangent `δ_ℓ^{(r)}` at layer `0 ≤ ℓ ≤ L` with fixed top vector `r`. -/
noncomputable def deltaAtR {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ r : Fin T → Euc d) (ℓ : ℕ) :
    Fin T → Euc d :=
  deltaFromTopR ε B W X₀ r (L - ℓ)

lemma deltaAtR_eq_deltaAt {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d) (ℓ : ℕ) :
    deltaAtR ε B W X₀ (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i) ℓ =
      deltaAt ε B W X₀ YStar ℓ := by
  unfold deltaAtR deltaAt
  induction (L - ℓ) with
  | zero => rfl
  | succ k ih =>
    rw [deltaFromTopR.eq_2, deltaFromTop.eq_2]
    split_ifs with hk
    · simp only [ih]
    · exact ih

lemma deltaAtR_top {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ r : Fin T → Euc d) :
    deltaAtR ε B W X₀ r L = r := by
  simp [deltaAtR, deltaFromTopR]

lemma deltaAtR_step {T d L : ℕ} (ε : ℝ)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ r : Fin T → Euc d)
    {k : ℕ} (hk : k < L) :
    deltaAtR ε B W X₀ r k =
      layerPullback (L := L) ε (B ⟨k, hk⟩) (W ⟨k, hk⟩)
        (preNormAttnState ε (1 / (L : ℝ)) B W X₀ k)
        (deltaAtR ε B W X₀ r (k + 1)) := by
  unfold deltaAtR
  have heq : L - k = (L - (k + 1)) + 1 := by omega
  have hlt : L - (k + 1) < L := by omega
  rw [heq, deltaFromTopR.eq_2, dif_pos hlt]
  have hsub : L - 1 - (L - (k + 1)) = k := by omega
  simp only [hsub]

/-- Exact directional derivative of `s ↦ tokInner r (X_L(B, W + s • ΔW))` for fixed `r`. -/
theorem hasDerivAt_preNormAttn_inner_W_line {T d L : ℕ} {ε : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    (B W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ r : Fin T → Euc d) (s : ℝ) :
    let Ws : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + s • ΔW ℓ
    HasDerivAt
      (fun τ => tokInner r (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + τ • ΔW ℓ) X₀ L))
      (∑ ℓ : Fin L,
        frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B Ws X₀ ℓ.val)
          (deltaAtR ε B Ws X₀ r (ℓ.val + 1))) (ΔW ℓ)) s := by
  intro Ws
  let Wf : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ := fun τ ℓ => W ℓ + τ • ΔW ℓ
  let Xf : ℕ → ℝ → Fin T → Euc d := fun k τ =>
    preNormAttnState ε (1 / (L : ℝ)) B (Wf τ) X₀ k
  let recDX : ℕ → Fin T → Euc d := Nat.rec (fun _ => 0) fun k dXk =>
    if hk : k < L then
      let idx : Fin L := ⟨k, hk⟩
      let Zk := rnSeq ε (Xf k s)
      let dZk : Fin T → Euc d := fun j => rmsNormEpsDerivCLM ε (Xf k s j) (dXk j)
      fun i => dXk i + (1 / (L : ℝ)) •
        (matCLM (ΔW idx) (attnAvg (B idx) Zk i) +
         matCLM (Ws idx) (attnAvgDeriv (B idx) Zk 0 dZk i))
    else dXk
  have hXf_d : ∀ k ≤ L, ∀ i : Fin T, HasDerivAt (fun τ => Xf k τ i) (recDX k i) s := by
    intro k hk
    induction k with
    | zero =>
      intro i
      simpa [Xf, preNormAttnState, recDX] using hasDerivAt_const s (X₀ i)
    | succ k ih =>
      have hk_lt : k < L := by omega
      let idx : Fin L := ⟨k, hk_lt⟩
      have hih := ih (by omega)
      have hZf_d : ∀ j : Fin T, HasDerivAt (fun τ => rnSeq ε (Xf k τ) j)
          (rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) s := fun j => by
        have hcomp := (hasFDerivAt_rmsNormEps hd hε (Xf k s j)).comp_hasDerivAt s (hih j)
        simpa [rnSeq] using hcomp
      have hBf_d : ∀ p q : Fin d, HasDerivAt (fun _ : ℝ => B idx p q)
          ((0 : Matrix (Fin d) (Fin d) ℝ) p q) s := fun p q => hasDerivAt_const s (B idx p q)
      have hWf_d : ∀ p q : Fin d, HasDerivAt (fun τ => Wf τ idx p q) (ΔW idx p q) s := fun p q => by
        simpa [Wf] using ((hasDerivAt_id s).mul_const (ΔW idx p q)).const_add (W idx p q)
      intro i
      have havg_d := hasDerivAt_attnAvg_curve hT (fun _ => B idx) (fun τ => rnSeq ε (Xf k τ))
        0 (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) (t := s) hBf_d hZf_d i
      have hmat_d : HasDerivAt (fun τ => matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i))
          (matCLM (ΔW idx) (attnAvg (B idx) (rnSeq ε (Xf k s)) i) +
           matCLM (Ws idx) (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
             (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i)) s := by
        have hcoord : ∀ p : Fin d, HasDerivAt
            (fun τ => matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i) p)
            ((matCLM (ΔW idx) (attnAvg (B idx) (rnSeq ε (Xf k s)) i) +
              matCLM (Ws idx) (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
                (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i)) p) s := fun p => by
          have hac : ∀ q : Fin d, HasDerivAt (fun τ => attnAvg (B idx) (rnSeq ε (Xf k τ)) i q)
              (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
                (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i q) s := fun q => by
            have hp := (innerSL ℝ (stdBasis q)).hasFDerivAt.comp_hasDerivAt s havg_d
            simpa only [Function.comp_def, innerSL_apply_apply, inner_stdBasis] using hp
          have hs := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => (hWf_d p q).mul (hac q)
          refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => by
            simp [matCLM_apply])).congr_deriv ?_
          simp only [PiLp.add_apply, matCLM_apply, ← Finset.sum_add_distrib, Wf, Ws]
        have hvec_eq : ∀ v : Euc d, ∑ p : Fin d, v p • stdBasis p = v := fun v => by
          ext q; rw [← inner_stdBasis q, inner_sum]; simp_rw [inner_smul_right, inner_stdBasis]
          simp [stdBasis, EuclideanSpace.single_apply]
        have hsum : (fun τ => matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i)) =
            fun τ => ∑ p : Fin d,
              (matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i) p) • stdBasis p :=
          funext fun τ => (hvec_eq _).symm
        have hd_eq : ∑ p : Fin d,
            ((matCLM (ΔW idx) (attnAvg (B idx) (rnSeq ε (Xf k s)) i) +
              matCLM (Ws idx) (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
                (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i)) p) • stdBasis p =
            matCLM (ΔW idx) (attnAvg (B idx) (rnSeq ε (Xf k s)) i) +
              matCLM (Ws idx) (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
                (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i) := hvec_eq _
        rw [hsum, ← hd_eq]
        exact HasDerivAt.fun_sum (u := Finset.univ) fun p _ => (hcoord p).smul_const (stdBasis p)
      have hstep : HasDerivAt
          (fun τ => Xf k τ i + (1 / (L : ℝ)) • matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i))
          (recDX k i + (1 / (L : ℝ)) •
            (matCLM (ΔW idx) (attnAvg (B idx) (rnSeq ε (Xf k s)) i) +
             matCLM (Ws idx) (attnAvgDeriv (B idx) (rnSeq ε (Xf k s)) 0
               (fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)) i))) s :=
        (hih i).add (hmat_d.const_smul (1 / (L : ℝ)))
      have hfun_eq : (fun τ => Xf (k + 1) τ i) =
          fun τ => Xf k τ i + (1 / (L : ℝ)) • matCLM (Wf τ idx) (attnAvg (B idx) (rnSeq ε (Xf k τ)) i) := by
        funext τ; simp [Xf, preNormAttnState, hk_lt, idx, attnOut]
      rw [hfun_eq]
      simpa [recDX, hk_lt, idx] using hstep
  have hinner_d : HasDerivAt (fun τ => tokInner r (Xf L τ)) (tokInner r (recDX L)) s :=
    HasDerivAt.fun_sum fun i _ =>
      (hasDerivAt_const s (r i)).inner ℝ (hXf_d L le_rfl i) |>.congr_deriv (by simp)
  let term : Fin L → ℝ := fun ℓ =>
    frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
      (Xf ℓ.val s) (deltaAtR ε B Ws X₀ r (ℓ.val + 1))) (ΔW ℓ)
  have htel : ∀ k ≤ L,
      tokInner (deltaAtR ε B Ws X₀ r k) (recDX k) =
        ∑ ℓ : Fin L, if ℓ.val < k then term ℓ else 0 := by
    intro k hk
    induction k with
    | zero =>
      simp [tokInner, recDX]
    | succ k ih =>
      have hk_lt : k < L := by omega
      let idx : Fin L := ⟨k, hk_lt⟩
      let δp := deltaAtR ε B Ws X₀ r (k + 1)
      let Zk := rnSeq ε (Xf k s)
      let dZk : Fin T → Euc d := fun j => rmsNormEpsDerivCLM ε (Xf k s j) (recDX k j)
      have hδk := deltaAtR_step ε B Ws X₀ r hk_lt
      have hWterm : (1 / (L : ℝ)) * ∑ i : Fin T, inner ℝ (δp i) (matCLM (ΔW idx) (attnAvg (B idx) Zk i)) =
          term idx := by
        dsimp only [term]
        simp_rw [inner_matCLM_eq_frobInner]
        unfold layerGradW
        rw [frobInner_smul_left', frobInner_sum_left']
      have hZterm : ∑ i : Fin T, inner ℝ (δp i) (matCLM (Ws idx) (attnAvgDeriv (B idx) Zk 0 dZk i)) =
          ∑ j : Fin T, inner ℝ (attnAdjG (B idx) (Ws idx) Zk δp j) (dZk j) := by
        have hadj := sum_inner_attnAvgDeriv_eq_adjoint (B idx) (Ws idx) Zk δp dZk 0
        have hf0 : ∀ A : Matrix (Fin d) (Fin d) ℝ, frobInner A 0 = 0 := fun A => by
          simp [frobInner]
        simp only [hf0, zero_add] at hadj
        exact hadj
      have hrn_term : ∑ j : Fin T, inner ℝ (attnAdjG (B idx) (Ws idx) Zk δp j) (dZk j) =
          ∑ j : Fin T, inner ℝ (rmsNormEpsDerivCLM ε (Xf k s j) (attnAdjG (B idx) (Ws idx) Zk δp j)) (recDX k j) :=
        Finset.sum_congr rfl fun j _ => rmsNormEpsDerivCLM_symm ε (Xf k s j) _ _
      have hstep : tokInner δp (recDX (k + 1)) =
          tokInner (deltaAtR ε B Ws X₀ r k) (recDX k) + term idx := by
        unfold tokInner
        have hrec_eq : ∀ i, recDX (k + 1) i = recDX k i + (1 / (L : ℝ)) •
            (matCLM (ΔW idx) (attnAvg (B idx) Zk i) +
             matCLM (Ws idx) (attnAvgDeriv (B idx) Zk 0 dZk i)) := fun i => by
          simp [recDX, hk_lt, idx, Zk, dZk]
        simp_rw [hrec_eq, inner_add_right, inner_smul_right, inner_add_right, mul_add]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hZterm, hrn_term]
        have hδ_eq : ∑ i : Fin T, inner ℝ (deltaAtR ε B Ws X₀ r k i) (recDX k i) =
            (∑ i : Fin T, inner ℝ (δp i) (recDX k i)) +
            (1 / (L : ℝ)) * ∑ i : Fin T, inner ℝ
              (rmsNormEpsDerivCLM ε (Xf k s i) (attnAdjG (B idx) (Ws idx) Zk δp i)) (recDX k i) := by
          have hd_step : ∀ i : Fin T, deltaAtR ε B Ws X₀ r k i = δp i + (1 / (L : ℝ)) •
              rmsNormEpsDerivCLM ε (Xf k s i) (attnAdjG (B idx) (Ws idx) Zk δp i) := fun i =>
            congrFun hδk i
          simp_rw [hd_step, inner_add_left, inner_smul_left, conj_trivial,
            Finset.sum_add_distrib, ← Finset.mul_sum]
        linarith [hWterm, hδ_eq]
      rw [hstep, ih (by omega)]
      have hsplit : (∑ ℓ : Fin L, if ℓ.val < k + 1 then term ℓ else 0) =
          (∑ ℓ : Fin L, if ℓ.val < k then term ℓ else 0) + term idx := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
          ← Finset.add_sum_erase Finset.univ (fun ℓ : Fin L => if ℓ.val < k then term ℓ else 0)
            (Finset.mem_univ idx)]
        have hrest : ∑ x ∈ Finset.univ.erase idx, (if x.val < k + 1 then term x else 0) =
            ∑ x ∈ Finset.univ.erase idx, (if x.val < k then term x else 0) :=
          Finset.sum_congr rfl fun x hx => by
            by_cases hlt : x.val < k
            · simp [hlt, Nat.lt_succ_of_lt hlt]
            · have hgt : ¬ x.val < k + 1 := by
                intro hc
                have hxne : x ≠ idx := (Finset.mem_erase.mp hx).1
                exact hxne (Fin.ext (show x.val = k by omega))
              simp [hlt, hgt]
        simp [idx, hrest]; ring
      exact hsplit.symm
  have hsum_eq : tokInner r (recDX L) = ∑ ℓ : Fin L, term ℓ := by
    have h := htel L le_rfl
    rw [deltaAtR_top] at h
    rw [h]
    exact Finset.sum_congr rfl fun ℓ _ => by simp [ℓ.isLt]
  rw [← hsum_eq]
  exact hinner_d

/-- Forward state drift under `∀ ℓ, SpecLe (W ℓ) R`: `‖X_ℓ - X₀‖_F ≤ R * M`. -/
lemma preNormAttn_state_drift_specLe {T d L : ℕ} {ε R : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR : 0 ≤ R)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (hW : ∀ ℓ, SpecLe (W ℓ) R)
    (X₀ : Fin T → Euc d) (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ i - X₀ i)) ≤
      ((ℓ : ℝ) / (L : ℝ)) * R * featM d T := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  induction ℓ with
  | zero =>
    simp [preNormAttnState, tokNormSq]
  | succ k ih =>
    have hk : k < L := by omega
    let idx : Fin L := ⟨k, hk⟩
    let Xk := preNormAttnState ε (1 / (L : ℝ)) B W X₀ k
    let step : Fin T → Euc d := fun i => (1 / (L : ℝ)) • matCLM (W idx) (attnFeat ε (B idx) Xk i)
    have hdiff_eq : (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ (k + 1) i - X₀ i) =
        fun i => (Xk i - X₀ i) + step i := by
      funext i; simp [preNormAttnState, hk, idx, Xk, step, attnOut, attnFeat, add_sub_right_comm]
    have hstep_bd : Real.sqrt (tokNormSq step) ≤ (1 / (L : ℝ)) * R * featM d T := by
      have hsq : tokNormSq step ≤ ((1 / (L : ℝ)) * R) ^ 2 * tokNormSq (attnFeat ε (B idx) Xk) := by
        unfold tokNormSq; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hni : ‖step i‖ ≤ (1 / (L : ℝ)) * R * ‖attnFeat ε (B idx) Xk i‖ := by
          dsimp only [step]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (L : ℝ)), mul_assoc]
          exact mul_le_mul_of_nonneg_left (norm_matCLM_le_of_specLe (hW idx) _) (by positivity)
        have := pow_le_pow_left₀ (norm_nonneg _) hni 2
        rwa [mul_pow] at this
      calc Real.sqrt (tokNormSq step)
          ≤ Real.sqrt (((1 / (L : ℝ)) * R) ^ 2 * tokNormSq (attnFeat ε (B idx) Xk)) :=
            Real.sqrt_le_sqrt hsq
        _ = (1 / (L : ℝ)) * R * Real.sqrt (tokNormSq (attnFeat ε (B idx) Xk)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        _ ≤ (1 / (L : ℝ)) * R * featM d T :=
            mul_le_mul_of_nonneg_left (attnFeat_frobNorm_le hT hd hε (B idx) Xk) (by positivity)
    rw [hdiff_eq]
    have htri := sqrt_tokNormSq_add_le (fun i => Xk i - X₀ i) step
    have hih := ih (by omega)
    calc Real.sqrt (tokNormSq (fun i => (Xk i - X₀ i) + step i))
        ≤ ((k : ℝ) / (L : ℝ)) * R * featM d T + (1 / (L : ℝ)) * R * featM d T :=
          htri.trans (add_le_add hih hstep_bd)
      _ = (((k + 1 : ℕ) : ℝ) / (L : ℝ)) * R * featM d T := by push_cast; ring

/-- Value-only backward cotangent bounds under `SpecLe (W ℓ) R` and `frobNorm (B ℓ) ≤ M_B`:
`‖δ_ℓ^{(r)}‖_F ≤ exp (K R) ‖r‖_F` and `‖δ_ℓ^{(r)} - r‖_F ≤ (exp (K R) - 1) ‖r‖_F`. -/
lemma preNormAttn_delta_bounds_specLe {T d L : ℕ} {ε R M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B) (hW : ∀ ℓ, SpecLe (W ℓ) R)
    (X₀ r : Fin T → Euc d) (ℓ : ℕ) (hℓ : ℓ ≤ L) :
    let K := featK d T ε M_B
    Real.sqrt (tokNormSq (deltaAtR ε B W X₀ r ℓ)) ≤ Real.exp (K * R) * Real.sqrt (tokNormSq r) ∧
    Real.sqrt (tokNormSq (fun i => deltaAtR ε B W X₀ r ℓ i - r i)) ≤
      (Real.exp (K * R) - 1) * Real.sqrt (tokNormSq r) := by
  intro K
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hK_nn : 0 ≤ K := (featK_pos hd hT hε hMB).le
  have hind : ∀ s ≤ L,
      Real.sqrt (tokNormSq (deltaFromTopR ε B W X₀ r s)) ≤
        (1 + K * R / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r) ∧
      Real.sqrt (tokNormSq (fun i => deltaFromTopR ε B W X₀ r s i - r i)) ≤
        ((1 + K * R / (L : ℝ)) ^ s - 1) * Real.sqrt (tokNormSq r) := by
    intro s hs
    induction s with
    | zero => simp [deltaFromTopR, tokNormSq]
    | succ s ih =>
      have hs_lt : s < L := by omega
      let idx : Fin L := ⟨L - 1 - s, by omega⟩
      let δs := deltaFromTopR ε B W X₀ r s
      let Xk := preNormAttnState ε (1 / (L : ℝ)) B W X₀ idx.val
      let pb : Fin T → Euc d := fun k =>
        (1 / (L : ℝ)) • rmsNormEpsDerivCLM ε (Xk k) (attnAdjG (B idx) (W idx) (rnSeq ε Xk) δs k)
      have hstep_eq : deltaFromTopR ε B W X₀ r (s + 1) = fun k => δs k + pb k := by
        funext k; simp [deltaFromTopR, hs_lt, layerPullback, δs, Xk, pb, idx]
      have hpb_bd : Real.sqrt (tokNormSq pb) ≤ (K * R / (L : ℝ)) * Real.sqrt (tokNormSq δs) := by
        have h1 : Real.sqrt (tokNormSq pb) =
            (1 / (L : ℝ)) * Real.sqrt (tokNormSq (fun k =>
              rmsNormEpsDerivCLM ε (Xk k) (attnAdjG (B idx) (W idx) (rnSeq ε Xk) δs k))) := by
          rw [sqrt_tokNormSq_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
        rw [h1]
        have h2 := attnPullback_frob_le hT hd hε (B idx) (W idx) (hW idx) Xk δs
        have hKmono : featK d T ε (frobNorm (B idx)) ≤ K := featK_mono hε (hB idx)
        calc (1 / (L : ℝ)) * Real.sqrt (tokNormSq _)
            ≤ (1 / (L : ℝ)) * (featK d T ε (frobNorm (B idx)) * R * Real.sqrt (tokNormSq δs)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 / (L : ℝ)) * (K * R * Real.sqrt (tokNormSq δs)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hKmono hR) (Real.sqrt_nonneg _)) (by positivity)
          _ = (K * R / (L : ℝ)) * Real.sqrt (tokNormSq δs) := by ring
      have ⟨ih1, ih2⟩ := ih (by omega)
      have hn1 : Real.sqrt (tokNormSq (deltaFromTopR ε B W X₀ r (s + 1))) ≤
          (1 + K * R / (L : ℝ)) ^ (s + 1) * Real.sqrt (tokNormSq r) := by
        rw [hstep_eq]
        have htri := sqrt_tokNormSq_add_le δs pb
        calc Real.sqrt (tokNormSq (fun k => δs k + pb k))
            ≤ (1 + K * R / (L : ℝ)) * Real.sqrt (tokNormSq δs) := by linarith
          _ ≤ (1 + K * R / (L : ℝ)) * ((1 + K * R / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r)) :=
              mul_le_mul_of_nonneg_left ih1 (by positivity)
          _ = (1 + K * R / (L : ℝ)) ^ (s + 1) * Real.sqrt (tokNormSq r) := by rw [pow_succ]; ring
      have hn2 : Real.sqrt (tokNormSq (fun i => deltaFromTopR ε B W X₀ r (s + 1) i - r i)) ≤
          ((1 + K * R / (L : ℝ)) ^ (s + 1) - 1) * Real.sqrt (tokNormSq r) := by
        have hdiff_eq : (fun i => deltaFromTopR ε B W X₀ r (s + 1) i - r i) =
            fun i => (δs i - r i) + pb i := by
          funext i; rw [congrFun hstep_eq i]; abel
        rw [hdiff_eq]
        have htri := sqrt_tokNormSq_add_le (fun i => δs i - r i) pb
        have hpb2 : Real.sqrt (tokNormSq pb) ≤
            (K * R / (L : ℝ)) * ((1 + K * R / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r)) :=
          hpb_bd.trans (mul_le_mul_of_nonneg_left ih1 (by positivity))
        calc Real.sqrt (tokNormSq (fun i => (δs i - r i) + pb i))
            ≤ ((1 + K * R / (L : ℝ)) ^ s - 1) * Real.sqrt (tokNormSq r) +
              (K * R / (L : ℝ)) * ((1 + K * R / (L : ℝ)) ^ s * Real.sqrt (tokNormSq r)) :=
              htri.trans (add_le_add ih2 hpb2)
          _ = ((1 + K * R / (L : ℝ)) ^ (s + 1) - 1) * Real.sqrt (tokNormSq r) := by
              rw [pow_succ]; ring
      exact ⟨hn1, hn2⟩
  have hpow : (1 + K * R / (L : ℝ)) ^ (L - ℓ) ≤ Real.exp (K * R) := by
    calc (1 + K * R / (L : ℝ)) ^ (L - ℓ)
        ≤ (Real.exp (K * R / (L : ℝ))) ^ (L - ℓ) :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * R / (L : ℝ))]) _
      _ = Real.exp ((L - ℓ : ℕ) * (K * R / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (K * R) := by
          apply Real.exp_le_exp.mpr
          have hle : ((L - ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L ℓ
          have hdiv : ((L - ℓ : ℕ) : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr hle
          calc ((L - ℓ : ℕ) : ℝ) * (K * R / (L : ℝ))
              = (((L - ℓ : ℕ) : ℝ) / (L : ℝ)) * (K * R) := by ring
            _ ≤ 1 * (K * R) := mul_le_mul_of_nonneg_right hdiv (mul_nonneg hK_nn hR)
            _ = K * R := one_mul _
  have ⟨h1, h2⟩ := hind (L - ℓ) (Nat.sub_le L ℓ)
  exact ⟨h1.trans (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)),
         h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))⟩

/-! ### 4. Aggregate Token-Frame Condition & True Local PL Inequality -/

/-- Depth-aggregated feature-frame condition `(1/L) ∑_{ℓ=0}^{L-1} Z_ℓ(X₀)ᵀ Z_ℓ(X₀) ⪰ σ² I_T`. -/
def AggFrameCond {T d L : ℕ} (ε : ℝ) (B : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (X₀ : Fin T → Euc d) (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ v : Fin T → ℝ,
    σ ^ 2 * ∑ i : Fin T, v i ^ 2 ≤
      (1 / (L : ℝ)) * ∑ ℓ : Fin L, ‖∑ i : Fin T, v i • attnFeat ε (B ℓ) X₀ i‖ ^ 2

/-- Initial-frame exact proxy gradient sum lower bound:
`∑_ℓ ‖(1/L) r Z_ℓ(X₀)ᵀ‖_F² ≥ (σ² / L) ‖r‖_F²`. -/
lemma aggFrame_init_grad_lower {T d L : ℕ} {ε σ : ℝ} (hL : 0 < L)
    {B : Fin L → Matrix (Fin d) (Fin d) ℝ} {X₀ : Fin T → Euc d}
    (hframe : AggFrameCond ε B X₀ σ) (r : Fin T → Euc d) :
    (σ ^ 2 / (L : ℝ)) * tokNormSq r ≤
      ∑ ℓ : Fin L, frobNorm ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsum : ∑ ℓ : Fin L, frobNorm (∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 =
      ∑ c : Fin d, ∑ ℓ : Fin L, ‖∑ i : Fin T, r i c • attnFeat ε (B ℓ) X₀ i‖ ^ 2 := by
    simp_rw [frobNorm_sum_outerVec_sq_eq]; exact Finset.sum_comm
  have hrow : ∀ c : Fin d,
      (L : ℝ) * σ ^ 2 * ∑ i : Fin T, (r i c) ^ 2 ≤
        ∑ ℓ : Fin L, ‖∑ i : Fin T, r i c • attnFeat ε (B ℓ) X₀ i‖ ^ 2 := fun c => by
    have hf := hframe.2 (fun i => r i c)
    have hmul := mul_le_mul_of_nonneg_left hf hL_pos.le
    have hcanc : (L : ℝ) * ((1 / (L : ℝ)) *
        ∑ ℓ : Fin L, ‖∑ i : Fin T, r i c • attnFeat ε (B ℓ) X₀ i‖ ^ 2) =
        ∑ ℓ : Fin L, ‖∑ i : Fin T, r i c • attnFeat ε (B ℓ) X₀ i‖ ^ 2 := by
      field_simp
    rw [hcanc] at hmul; linarith
  have hnorm_swap : ∑ c : Fin d, ∑ i : Fin T, (r i c) ^ 2 = tokNormSq r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hbig : (L : ℝ) * σ ^ 2 * tokNormSq r ≤
      ∑ ℓ : Fin L, frobNorm (∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 := by
    rw [hsum, ← hnorm_swap, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hrow c
  have hsmul : ∀ ℓ : Fin L,
      frobNorm ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 =
        (1 / (L : ℝ) ^ 2) * frobNorm (∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 := fun ℓ => by
    rw [frobNorm_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ)), mul_pow, one_div, inv_pow, ← one_div]
  simp_rw [hsmul, ← Finset.mul_sum]
  have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ 1 / (L : ℝ) ^ 2)
  have hsimp : (1 / (L : ℝ) ^ 2) * ((L : ℝ) * σ ^ 2 * tokNormSq r) = (σ ^ 2 / (L : ℝ)) * tokNormSq r := by
    field_simp
  linarith

/-- Key perturbation estimate comparing `G_ℓ^{(s)} = (1/L) δ_{ℓ+1}^{(r)} Z_ℓ(X_ℓ)ᵀ` with
`G_ℓ^{(0)} = (1/L) r Z_ℓ(X₀)ᵀ` under `max_ℓ ‖W_ℓ‖_op ≤ R` and `K R ≤ 1/2`. -/
lemma gradW_perturbation_duality_bound {T d L : ℕ} {ε R M_B : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR : 0 ≤ R) (hMB : 0 ≤ M_B)
    (hKR : featK d T ε M_B * R ≤ 1 / 2)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B) (hW : ∀ ℓ, SpecLe (W ℓ) R)
    (X₀ r : Fin T → Euc d) (U : Fin L → Matrix (Fin d) (Fin d) ℝ) (hU : ∀ ℓ, SpecLe (U ℓ) 1) :
    let M := featM d T
    let K := featK d T ε M_B
    ∑ ℓ : Fin L,
      |frobInner (layerGradW (L := L) ε (B ℓ) (W ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)
          (deltaAtR ε B W X₀ r (ℓ.val + 1)) -
        (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) (U ℓ)| ≤
      3 * K * M * R * Real.sqrt (tokNormSq r) := by
  intro M K
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hexp_le : Real.exp (K * R) - 1 ≤ 2 * (K * R) :=
    exp_sub_one_le_two_mul (mul_nonneg (featK_pos hd hT hε hMB).le hR) hKR
  have hpt : ∀ ℓ : Fin L,
      |frobInner (layerGradW (L := L) ε (B ℓ) (W ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)
          (deltaAtR ε B W X₀ r (ℓ.val + 1)) -
        (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (attnFeat ε (B ℓ) X₀ i)) (U ℓ)| ≤
      (1 / (L : ℝ)) * (3 * K * M * R * Real.sqrt (tokNormSq r)) := fun ℓ => by
    let Xℓ := preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val
    let δp := deltaAtR ε B W X₀ r (ℓ.val + 1)
    let Zℓ := attnFeat ε (B ℓ) Xℓ
    let Z0 := attnFeat ε (B ℓ) X₀
    have hdiff_eq : layerGradW (L := L) ε (B ℓ) (W ℓ) Xℓ δp -
        (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (r i) (Z0 i) =
        (1 / (L : ℝ)) • ((∑ i : Fin T, outerVec (δp i - r i) (Zℓ i)) +
          (∑ i : Fin T, outerVec (r i) (Zℓ i - Z0 i))) := by
      unfold layerGradW
      rw [← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, outerVec, Matrix.of_apply, PiLp.sub_apply,
        Zℓ, Z0, attnFeat]
      ring
    rw [hdiff_eq, frobInner_smul_left', abs_mul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [frobInner_add_left']
    have ht1 : |frobInner (∑ i : Fin T, outerVec (δp i - r i) (Zℓ i)) (U ℓ)| ≤
        2 * K * M * R * Real.sqrt (tokNormSq r) := by
      have h1 := abs_frobInner_sum_outerVec_le (fun i => δp i - r i) Zℓ (hU ℓ)
      have hδ := (preNormAttn_delta_bounds_specLe hT hd hL hε hR hMB B W hB hW X₀ r (ℓ.val + 1) (by omega)).2
      have hZ := attnFeat_frobNorm_le hT hd hε (B ℓ) Xℓ
      calc _ ≤ ((Real.exp (K * R) - 1) * Real.sqrt (tokNormSq r)) * M :=
            h1.trans (mul_le_mul hδ hZ (Real.sqrt_nonneg _) (by
              have : 0 ≤ K * R := mul_nonneg (featK_pos hd hT hε hMB).le hR
              exact mul_nonneg (by linarith [Real.add_one_le_exp (K * R)]) (Real.sqrt_nonneg _)))
        _ ≤ (2 * (K * R) * Real.sqrt (tokNormSq r)) * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)) (featM_pos hd hT).le
        _ = 2 * K * M * R * Real.sqrt (tokNormSq r) := by ring
    have ht2 : |frobInner (∑ i : Fin T, outerVec (r i) (Zℓ i - Z0 i)) (U ℓ)| ≤
        K * M * R * Real.sqrt (tokNormSq r) := by
      have h1 := abs_frobInner_sum_outerVec_le r (fun i => Zℓ i - Z0 i) (hU ℓ)
      have hdrift := preNormAttn_state_drift_specLe hT hd hL hε hR B W hW X₀ ℓ.val (by omega)
      have hdiv_le : ((ℓ.val : ℝ) / (L : ℝ)) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast ℓ.isLt.le)
      have hdrift1 : Real.sqrt (tokNormSq (fun i => Xℓ i - X₀ i)) ≤ R * M :=
        hdrift.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hR hdiv_le) (featM_pos hd hT).le)
      have hZlip := attnFeat_frob_lip hT hd hε (B ℓ) Xℓ X₀
      have hZdiff : Real.sqrt (tokNormSq (fun i => Zℓ i - Z0 i)) ≤ K * R * M := by
        have h := hZlip.trans (mul_le_mul (featK_mono hε (hB ℓ)) hdrift1 (Real.sqrt_nonneg _) (featK_pos hd hT hε hMB).le)
        linarith
      calc _ ≤ Real.sqrt (tokNormSq r) * (K * R * M) :=
            h1.trans (mul_le_mul_of_nonneg_left hZdiff (Real.sqrt_nonneg _))
        _ = K * M * R * Real.sqrt (tokNormSq r) := by ring
    linarith [abs_add_le (frobInner (∑ i : Fin T, outerVec (δp i - r i) (Zℓ i)) (U ℓ))
      (frobInner (∑ i : Fin T, outerVec (r i) (Zℓ i - Z0 i)) (U ℓ))]
  calc ∑ ℓ : Fin L, |frobInner _ (U ℓ)|
      ≤ ∑ _ℓ : Fin L, (1 / (L : ℝ)) * (3 * K * M * R * Real.sqrt (tokNormSq r)) :=
        Finset.sum_le_sum fun ℓ _ => hpt ℓ
    _ = 3 * K * M * R * Real.sqrt (tokNormSq r) := by
        simp; field_simp

/-- Automatic upper bound `σ ≤ M` from `AggFrameCond`. -/
lemma sigma_le_featM {T d L : ℕ} {ε σ : ℝ} (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε)
    {B : Fin L → Matrix (Fin d) (Fin d) ℝ} {X₀ : Fin T → Euc d}
    (hframe : AggFrameCond ε B X₀ σ) : σ ≤ featM d T := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let e0 : Fin T → ℝ := fun i => if i = ⟨0, hT⟩ then 1 else 0
  have hf := hframe.2 e0
  have hsum_e : ∑ i : Fin T, e0 i ^ 2 = 1 := by simp [e0]
  have hpt : ∀ ℓ : Fin L, ‖∑ i : Fin T, e0 i • attnFeat ε (B ℓ) X₀ i‖ ^ 2 ≤ (d : ℝ) * (T : ℝ) := fun ℓ => by
    have heq : ∑ i : Fin T, e0 i • attnFeat ε (B ℓ) X₀ i = attnFeat ε (B ℓ) X₀ ⟨0, hT⟩ := by
      simp [e0]
    rw [heq]
    have h1 := norm_le_sqrt_tokNormSq (attnFeat ε (B ℓ) X₀) ⟨0, hT⟩
    have h2 := h1.trans (attnFeat_frobNorm_le hT hd hε (B ℓ) X₀)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [featM, Real.sq_sqrt (by positivity)] at hsq
  have hrhs : (1 / (L : ℝ)) * ∑ ℓ : Fin L, ‖∑ i : Fin T, e0 i • attnFeat ε (B ℓ) X₀ i‖ ^ 2 ≤
      (d : ℝ) * (T : ℝ) := by
    calc _ ≤ (1 / (L : ℝ)) * ∑ _ℓ : Fin L, (d : ℝ) * (T : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ => hpt ℓ) (by positivity)
      _ = (d : ℝ) * (T : ℝ) := by simp; field_simp
  rw [hsum_e, mul_one] at hf
  have hsq : σ ^ 2 ≤ (featM d T) ^ 2 := by
    rw [featM, Real.sq_sqrt (by positivity)]; exact hf.trans hrhs
  nlinarith [hframe.1, featM_pos hd hT]

/-- Exact Kantorovich factor `ρ = r * (2 * √(l * u) / (l + u))`. -/
noncomputable def kantRho (r l u : ℝ) : ℝ :=
  r * (2 * Real.sqrt (l * u) / (l + u))

/-- Exact progress constant `q = ρ * σ² / (16 * M)`. -/
noncomputable def progQ (d T : ℕ) (r l u σ : ℝ) : ℝ :=
  kantRho r l u * σ ^ 2 / (16 * featM d T)

/-- Exact confinement radius `R_* = q / (16 * K * M)`. -/
noncomputable def radiusStar (d T : ℕ) (ε M_B r l u σ : ℝ) : ℝ :=
  progQ d T r l u σ / (16 * featK d T ε M_B * featM d T)

lemma kantRho_pos_and_le_one {r l u : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) :
    0 < kantRho r l u ∧ kantRho r l u ≤ 1 := by
  have hpos : 0 < 2 * Real.sqrt (l * u) / (l + u) :=
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hl0 (lt_of_lt_of_le hl0 hlu)))) (by linarith)
  have hle1 : 2 * Real.sqrt (l * u) / (l + u) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have hsq : (2 * Real.sqrt (l * u)) ^ 2 ≤ (l + u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hl0 (lt_of_lt_of_le hl0 hlu)).le]
      nlinarith [sq_nonneg (l - u)]
    nlinarith [Real.sqrt_nonneg (l * u)]
  exact ⟨mul_pos hr0 hpos, by dsimp only [kantRho]; nlinarith⟩

lemma key_KR_bounds {d T : ℕ} {ε M_B r l u σ : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u)
    (hσ0 : 0 < σ) (hσM : σ ≤ featM d T) :
    let M := featM d T
    let K := featK d T ε M_B
    let q := progQ d T r l u σ
    let Rs := radiusStar d T ε M_B r l u σ
    0 < q ∧ 0 < Rs ∧
    K * Rs ≤ 1 / 2 ∧
    3 * K * M * Rs ≤ (1 / 2) * (σ ^ 2 / M) ∧
    3 * K * M * Rs = (3 / 16) * q ∧
    q ≤ M / 16 := by
  intro M K q Rs
  have hM : 0 < M := featM_pos hd hT
  have hK : 0 < K := featK_pos hd hT hε hMB
  have ⟨hρ0, hρ1⟩ := kantRho_pos_and_le_one hr0 hr1 hl0 hlu
  have hq0 : 0 < q := div_pos (mul_pos hρ0 (sq_pos_of_pos hσ0)) (by positivity)
  have hRs0 : 0 < Rs := div_pos hq0 (by positivity)
  have hKM_Rs : K * M * Rs = q / 16 := by
    change K * M * (q / (16 * K * M)) = q / 16
    field_simp [hK.ne', hM.ne']
  have hq_le_sig : q ≤ σ ^ 2 / (16 * M) := by
    dsimp only [q]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg σ) hρ1) (by positivity)
  have hq_le_M : q ≤ M / 16 := by
    calc q ≤ σ ^ 2 / (16 * M) := hq_le_sig
      _ ≤ M ^ 2 / (16 * M) := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ = M / 16 := by field_simp
  have hKR : K * Rs ≤ 1 / 2 := by
    have h1 : K * Rs = q / (16 * M) := by
      have := congrArg (· / M) hKM_Rs
      field_simp at this ⊢; linarith
    rw [h1]
    have : q / (16 * M) ≤ (M / 16) / (16 * M) :=
      div_le_div_of_nonneg_right hq_le_M (by positivity)
    have : (M / 16) / (16 * M) = 1 / 256 := by field_simp; ring
    linarith
  have h3_sig : 3 * K * M * Rs ≤ (1 / 2) * (σ ^ 2 / M) := by
    calc 3 * K * M * Rs = 3 * (K * M * Rs) := by ring
      _ = 3 * (q / 16) := by rw [hKM_Rs]
      _ ≤ 3 * ((σ ^ 2 / (16 * M)) / 16) := by linarith
      _ = (3 / 256) * (σ ^ 2 / M) := by ring
      _ ≤ (1 / 2) * (σ ^ 2 / M) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact ⟨hq0, hRs0, hKR, h3_sig, by linarith [hKM_Rs], hq_le_M⟩

/-- **A45 Theorem 1 (`preNorm_attn_aggFrame_true_pl` — True End-to-End Local PL Inequality)**:
Under ONLY the initial aggregate feature-frame condition `AggFrameCond ε B X₀ σ`
(permitting `T > d`!), for ALL `W` with `max_ℓ ‖W_ℓ‖_op ≤ R_*`, the **actual end-to-end
backpropagated gradients** `A44.exactGradW` satisfy
`(σ² / (2 L)) * L(W) ≤ ∑_ℓ ‖∇_{W_ℓ} L(W)‖_F²`! -/
theorem preNorm_attn_aggFrame_true_pl {T d L : ℕ} {ε M_B r l u σ : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u)
    (B W : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ)) :
    (σ ^ 2 / (2 * (L : ℝ))) * preNormAttnLoss ε B W X₀ YStar ≤
      ∑ ℓ : Fin L, frobNorm (exactGradW ε B W X₀ YStar ℓ) ^ 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hσM := sigma_le_featM hT hd hL hε hframe
  let M := featM d T
  let K := featK d T ε M_B
  let Rs := radiusStar d T ε M_B r l u σ
  have ⟨_, hRs0, hKR, h3_sig, _, _⟩ := key_KR_bounds hd hT hε hMB hr0 hr1 hl0 hlu hframe.1 hσM
  let res : Fin T → Euc d := fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
  have hloss_eq : preNormAttnLoss ε B W X₀ YStar = (1 / 2 : ℝ) * tokNormSq res := rfl
  let G0 : Fin L → Matrix (Fin d) (Fin d) ℝ :=
    fun ℓ => (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)
  let G : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => exactGradW ε B W X₀ YStar ℓ
  have hG0_lo : (σ ^ 2 / (L : ℝ)) * tokNormSq res ≤ ∑ ℓ : Fin L, frobNorm (G0 ℓ) ^ 2 :=
    aggFrame_init_grad_lower hL hframe res
  have hΔ_sq : ∑ ℓ : Fin L, frobNorm (G ℓ - G0 ℓ) ^ 2 ≤
      (9 * K ^ 2 * M ^ 2 * Rs ^ 2 / (L : ℝ)) * tokNormSq res := by
    have hpt : ∀ ℓ : Fin L, frobNorm (G ℓ - G0 ℓ) ≤
        (3 * K * M * Rs / (L : ℝ)) * Real.sqrt (tokNormSq res) := fun ℓ => by
      have hGeq : G ℓ = layerGradW (L := L) ε (B ℓ) (W ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val)
          (deltaAtR ε B W X₀ res (ℓ.val + 1)) := by
        dsimp only [G]
        rw [exactGradW, ← deltaAtR_eq_deltaAt ε B W X₀ YStar (ℓ.val + 1)]
      rw [hGeq]
      let Xℓ := preNormAttnState ε (1 / (L : ℝ)) B W X₀ ℓ.val
      let δp := deltaAtR ε B W X₀ res (ℓ.val + 1)
      let Zℓ := attnFeat ε (B ℓ) Xℓ
      let Z0 := attnFeat ε (B ℓ) X₀
      have hdiff_eq : layerGradW (L := L) ε (B ℓ) (W ℓ) Xℓ δp - G0 ℓ =
          (1 / (L : ℝ)) • ((∑ i : Fin T, outerVec (δp i - res i) (Zℓ i)) +
            (∑ i : Fin T, outerVec (res i) (Zℓ i - Z0 i))) := by
        unfold layerGradW G0
        rw [← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, outerVec, Matrix.of_apply, PiLp.sub_apply,
          Zℓ, Z0, attnFeat]
        ring
      have hsum_outer_frob : ∀ (a b : Fin T → Euc d),
          frobNorm (∑ i : Fin T, outerVec (a i) (b i)) ≤
            Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b) := fun a b => by
        calc frobNorm (∑ i : Fin T, outerVec (a i) (b i))
            ≤ ∑ i : Fin T, frobNorm (outerVec (a i) (b i)) := frobNorm_finset_sum_le _ _
          _ = ∑ i : Fin T, ‖a i‖ * ‖b i‖ :=
              Finset.sum_congr rfl fun i _ => frobNorm_outerVec (a i) (b i)
          _ ≤ Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b) := by
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
              have hnn : 0 ≤ ∑ i : Fin T, ‖a i‖ * ‖b i‖ :=
                Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
              have hsq : (∑ i : Fin T, ‖a i‖ * ‖b i‖) ^ 2 ≤
                  (Real.sqrt (tokNormSq a) * Real.sqrt (tokNormSq b)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (tokNormSq_nonneg a), Real.sq_sqrt (tokNormSq_nonneg b)]
                simpa [tokNormSq] using hcs
              nlinarith [mul_nonneg (Real.sqrt_nonneg (tokNormSq a)) (Real.sqrt_nonneg (tokNormSq b))]
      have hexp_le : Real.exp (K * Rs) - 1 ≤ 2 * (K * Rs) :=
        exp_sub_one_le_two_mul (mul_nonneg (featK_pos hd hT hε hMB).le hRs0.le) hKR
      rw [hdiff_eq, frobNorm_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
      have htri := frobNorm_add_le (∑ i : Fin T, outerVec (δp i - res i) (Zℓ i))
        (∑ i : Fin T, outerVec (res i) (Zℓ i - Z0 i))
      have ht1 : frobNorm (∑ i : Fin T, outerVec (δp i - res i) (Zℓ i)) ≤
          2 * K * M * Rs * Real.sqrt (tokNormSq res) := by
        have h1 := hsum_outer_frob (fun i => δp i - res i) Zℓ
        have hδ := (preNormAttn_delta_bounds_specLe hT hd hL hε hRs0.le hMB B W hB hW X₀ res (ℓ.val + 1) (by omega)).2
        have hZ := attnFeat_frobNorm_le hT hd hε (B ℓ) Xℓ
        calc _ ≤ ((Real.exp (K * Rs) - 1) * Real.sqrt (tokNormSq res)) * M :=
              h1.trans (mul_le_mul hδ hZ (Real.sqrt_nonneg _)
                (mul_nonneg (by linarith [Real.add_one_le_exp (K * Rs), mul_nonneg (featK_pos hd hT hε hMB).le hRs0.le]) (Real.sqrt_nonneg _)))
          _ ≤ (2 * (K * Rs) * Real.sqrt (tokNormSq res)) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (Real.sqrt_nonneg _)) (featM_pos hd hT).le
          _ = 2 * K * M * Rs * Real.sqrt (tokNormSq res) := by ring
      have ht2 : frobNorm (∑ i : Fin T, outerVec (res i) (Zℓ i - Z0 i)) ≤
          K * M * Rs * Real.sqrt (tokNormSq res) := by
        have h1 := hsum_outer_frob res (fun i => Zℓ i - Z0 i)
        have hdrift := preNormAttn_state_drift_specLe hT hd hL hε hRs0.le B W hW X₀ ℓ.val (by omega)
        have hdiv_le : ((ℓ.val : ℝ) / (L : ℝ)) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast ℓ.isLt.le)
        have hdrift1 := hdrift.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hRs0.le hdiv_le) (featM_pos hd hT).le)
        have hZdiff : Real.sqrt (tokNormSq (fun i => Zℓ i - Z0 i)) ≤ K * Rs * M := by
          have := (attnFeat_frob_lip hT hd hε (B ℓ) Xℓ X₀).trans
            (mul_le_mul (featK_mono hε (hB ℓ)) hdrift1 (Real.sqrt_nonneg _) (featK_pos hd hT hε hMB).le)
          linarith
        calc _ ≤ Real.sqrt (tokNormSq res) * (K * Rs * M) :=
              h1.trans (mul_le_mul_of_nonneg_left hZdiff (Real.sqrt_nonneg _))
          _ = K * M * Rs * Real.sqrt (tokNormSq res) := by ring
      have hsum := htri.trans (add_le_add ht1 ht2)
      calc (1 / (L : ℝ)) * _
          ≤ (1 / (L : ℝ)) * (3 * K * M * Rs * Real.sqrt (tokNormSq res)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (3 * K * M * Rs / (L : ℝ)) * Real.sqrt (tokNormSq res) := by ring
    calc ∑ ℓ : Fin L, frobNorm (G ℓ - G0 ℓ) ^ 2
        ≤ ∑ _ℓ : Fin L, ((3 * K * M * Rs / (L : ℝ)) * Real.sqrt (tokNormSq res)) ^ 2 :=
          Finset.sum_le_sum fun ℓ _ => pow_le_pow_left₀ (frobNorm_nonneg _) (hpt ℓ) 2
      _ = (L : ℝ) * ((3 * K * M * Rs / (L : ℝ)) ^ 2 * tokNormSq res) := by
          simp [mul_pow, Real.sq_sqrt (tokNormSq_nonneg res)]
      _ = (9 * K ^ 2 * M ^ 2 * Rs ^ 2 / (L : ℝ)) * tokNormSq res := by field_simp; ring
  have h3_le : 3 * K * M * Rs ≤ σ / 2 := by
    have hM : 0 < M := featM_pos hd hT
    have h1 := h3_sig
    calc 3 * K * M * Rs ≤ (1 / 2) * (σ ^ 2 / M) := h1
      _ = (σ / (2 * M)) * σ := by ring
      _ ≤ (1 / 2) * σ := by
          refine mul_le_mul_of_nonneg_right ?_ hframe.1.le
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      _ = σ / 2 := by ring
  have hΔ_le : ∑ ℓ : Fin L, frobNorm (G ℓ - G0 ℓ) ^ 2 ≤ (σ ^ 2 / (4 * (L : ℝ))) * tokNormSq res := by
    refine hΔ_sq.trans (mul_le_mul_of_nonneg_right ?_ (tokNormSq_nonneg res))
    have h3_nn : 0 ≤ 3 * K * M * Rs :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (featK_pos hd hT hε hMB).le)
        (featM_pos hd hT).le) hRs0.le
    have hsq : (3 * K * M * Rs) ^ 2 ≤ (σ / 2) ^ 2 :=
      pow_le_pow_left₀ h3_nn h3_le 2
    have hdiv := div_le_div_of_nonneg_right hsq hL_pos.le
    calc 9 * K ^ 2 * M ^ 2 * Rs ^ 2 / (L : ℝ)
        = (3 * K * M * Rs) ^ 2 / (L : ℝ) := by ring
      _ ≤ (σ / 2) ^ 2 / (L : ℝ) := hdiv
      _ = σ ^ 2 / (4 * (L : ℝ)) := by ring
  -- `‖G‖² ≥ (1/2) ‖G0‖² - ‖G - G0‖² ≥ (σ²/(2L) - σ²/(4L)) ‖r‖² = (σ²/(4L)) ‖r‖² = (σ²/(2L)) L(W)`.
  have hpara : ∀ ℓ : Fin L, (1 / 2 : ℝ) * frobNorm (G0 ℓ) ^ 2 - frobNorm (G ℓ - G0 ℓ) ^ 2 ≤
      frobNorm (G ℓ) ^ 2 := fun ℓ => by
    have htri : frobNorm (G0 ℓ) ≤ frobNorm (G ℓ) + frobNorm (G ℓ - G0 ℓ) := by
      have h := frobNorm_sub_le (G ℓ) (G ℓ - G0 ℓ)
      simpa using h
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    nlinarith [sq_nonneg (frobNorm (G ℓ) - frobNorm (G ℓ - G0 ℓ))]
  have hsum_para : (1 / 2 : ℝ) * ∑ ℓ : Fin L, frobNorm (G0 ℓ) ^ 2 -
      ∑ ℓ : Fin L, frobNorm (G ℓ - G0 ℓ) ^ 2 ≤ ∑ ℓ : Fin L, frobNorm (G ℓ) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun ℓ _ => hpara ℓ
  rw [hloss_eq]
  have hring : (1 / 2 : ℝ) * (σ ^ 2 / (L : ℝ)) - σ ^ 2 / (4 * (L : ℝ)) =
      (σ ^ 2 / (2 * (L : ℝ))) * (1 / 2 : ℝ) := by ring
  nlinarith [hG0_lo, hΔ_le, hsum_para, tokNormSq_nonneg res]

/-! ### 5. Finite-Step Asymmetric Polar Optimizer Confinement & Hitting Time -/

/-- Specification of one admissible time-varying commuting asymmetric polar step
`W' ℓ = W ℓ - h • (P ℓ * R_ℓ)` with `r I ⪯ R_ℓ ⪯ I` and `l I ⪯ H_ℓ⁻¹ R_ℓ ⪯ u I`. -/
structure AsymPolarStepSpec {T d L : ℕ} (ε : ℝ)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (r l u h : ℝ) (W W' : Fin L → Matrix (Fin d) (Fin d) ℝ) where
  Q : Fin L → Matrix (Fin d) (Fin d) ℝ
  d_a : Fin L → Fin d → ℝ
  d_b : Fin L → Fin d → ℝ
  P : Fin L → Matrix (Fin d) (Fin d) ℝ
  S : Fin L → Matrix (Fin d) (Fin d) ℝ
  hQ1 : ∀ ℓ, Q ℓ * (Q ℓ)ᵀ = 1
  hQ2 : ∀ ℓ, (Q ℓ)ᵀ * Q ℓ = 1
  hda : ∀ ℓ i, 0 < d_a ℓ i
  hdb : ∀ ℓ i, r ≤ d_b ℓ i ∧ d_b ℓ i ≤ 1
  hratio : ∀ ℓ i, l ≤ d_b ℓ i / d_a ℓ i ∧ d_b ℓ i / d_a ℓ i ≤ u
  hpol : ∀ ℓ, IsRectPolar (exactGradW ε B W X₀ YStar ℓ * orthDiag (Q ℓ) (d_a ℓ)) (P ℓ) (S ℓ)
  hupd : ∀ ℓ, W' ℓ = W ℓ - h • (P ℓ * orthDiag (Q ℓ) (d_b ℓ))

/-- Operator norm growth per asymmetric polar step is at most `h`. -/
lemma asymPolar_step_specLe {T d L : ℕ} {ε r l u h R : ℝ}
    {B : Fin L → Matrix (Fin d) (Fin d) ℝ} {X₀ YStar : Fin T → Euc d}
    {W W' : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hr0 : 0 < r) (hh0 : 0 ≤ h)
    (hspec : AsymPolarStepSpec ε B X₀ YStar r l u h W W')
    (hW : ∀ ℓ, SpecLe (W ℓ) R) :
    ∀ ℓ, SpecLe (W' ℓ) (R + h) := fun ℓ => by
  rw [hspec.hupd ℓ]
  have hP1 : SpecLe (hspec.P ℓ) 1 := (hspec.hpol ℓ).spec_le_one
  have hR1 : SpecLe (orthDiag (hspec.Q ℓ) (hspec.d_b ℓ)) 1 :=
    specLe_orthDiag (hspec.hQ1 ℓ) (hspec.hQ2 ℓ) (by norm_num) fun i => by
      have ⟨hb1, hb2⟩ := hspec.hdb ℓ i
      rw [abs_of_pos (lt_of_lt_of_le hr0 hb1)]; exact hb2
  have hPR1 : SpecLe (hspec.P ℓ * orthDiag (hspec.Q ℓ) (hspec.d_b ℓ)) 1 := by
    simpa using specLe_mul' hP1 hR1
  have hneg : SpecLe ((-h) • (hspec.P ℓ * orthDiag (hspec.Q ℓ) (hspec.d_b ℓ))) h := by
    have := specLe_smul (-h) hPR1
    simpa [abs_neg, abs_of_nonneg hh0] using this
  have hadd := specLe_add (hW ℓ) hneg
  simpa [sub_eq_add_neg, neg_smul] using hadd

/-- Non-vacuous existence of an admissible asymmetric polar trajectory for ANY commuting SPD
schedule `(Q, d_a, d_b)` (via `O07.exists_rect_polar_decomp`). -/
lemma exists_asymPolar_traj {T d L : ℕ} (ε : ℝ)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (r l u h : ℝ) (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (Q : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ)
    (d_a d_b : ℕ → Fin L → Fin d → ℝ)
    (hQ1 : ∀ t ℓ, Q t ℓ * (Q t ℓ)ᵀ = 1)
    (hQ2 : ∀ t ℓ, (Q t ℓ)ᵀ * Q t ℓ = 1)
    (hda : ∀ t ℓ i, 0 < d_a t ℓ i)
    (hdb : ∀ t ℓ i, r ≤ d_b t ℓ i ∧ d_b t ℓ i ≤ 1)
    (hratio : ∀ t ℓ i, l ≤ d_b t ℓ i / d_a t ℓ i ∧ d_b t ℓ i / d_a t ℓ i ≤ u) :
    ∃ W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ,
      W 0 = W₀ ∧ ∀ t, Nonempty (AsymPolarStepSpec ε B X₀ YStar r l u h (W t) (W (t + 1))) := by
  let stepFn : ℕ → (Fin L → Matrix (Fin d) (Fin d) ℝ) → (Fin L → Matrix (Fin d) (Fin d) ℝ) :=
    fun t Wt ℓ =>
      let P := Classical.choose (exists_rect_polar_decomp
        (exactGradW ε B Wt X₀ YStar ℓ * orthDiag (Q t ℓ) (d_a t ℓ)))
      Wt ℓ - h • (P * orthDiag (Q t ℓ) (d_b t ℓ))
  let W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ := Nat.rec W₀ stepFn
  refine ⟨W, rfl, fun t => ?_⟩
  let P : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
    Classical.choose (exists_rect_polar_decomp
      (exactGradW ε B (W t) X₀ YStar ℓ * orthDiag (Q t ℓ) (d_a t ℓ)))
  let S : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
    Classical.choose (Classical.choose_spec (exists_rect_polar_decomp
      (exactGradW ε B (W t) X₀ YStar ℓ * orthDiag (Q t ℓ) (d_a t ℓ))))
  exact ⟨⟨Q t, d_a t, d_b t, P, S, hQ1 t, hQ2 t, hda t, hdb t, hratio t,
    fun ℓ => Classical.choose_spec (Classical.choose_spec (exists_rect_polar_decomp
      (exactGradW ε B (W t) X₀ YStar ℓ * orthDiag (Q t ℓ) (d_a t ℓ)))),
    fun ℓ => rfl⟩⟩

private lemma asymPolar_combine_step {e e' x h M q φdiff remSq : ℝ}
    (hh0 : 0 < h) (hM0 : 0 < M) (hq0 : 0 < q) (he_pos : 0 < e) (he'_nn : 0 ≤ e')
    (hq_le_M : q ≤ M) (hx : x ≤ 1 / 2)
    (he_gt : 4 * h * M ^ 2 / q < e)
    (hlin : φdiff ≤ -(7 * h * q * e))
    (hrem_le : remSq ≤ (Real.exp x * h * M) ^ 2)
    (hsq_exp : e' ^ 2 = e ^ 2 + 2 * φdiff + remSq) :
    e' ≤ e - h * q / 2 := by
  have hexp2 : Real.exp x ^ 2 ≤ 3 := exp_sq_le_three hx
  have hrem_sq : remSq ≤ 3 * h ^ 2 * M ^ 2 := by
    calc remSq ≤ (Real.exp x * h * M) ^ 2 := hrem_le
      _ = Real.exp x ^ 2 * (h ^ 2 * M ^ 2) := by ring
      _ ≤ 3 * (h ^ 2 * M ^ 2) := mul_le_mul_of_nonneg_right hexp2 (by positivity)
      _ = 3 * h ^ 2 * M ^ 2 := by ring
  have hM2_lt : h * M ^ 2 < q * e / 4 := by
    have h1 := (div_lt_iff₀ hq0).mp he_gt
    nlinarith
  have hhq_lt : h * q < e / 4 := by
    have h1 : h * q ≤ h * M := mul_le_mul_of_nonneg_left hq_le_M hh0.le
    have h4 : q * (h * q) < q * (e / 4) := by
      calc q * (h * q) ≤ q * (h * M) := mul_le_mul_of_nonneg_left h1 hq0.le
        _ ≤ M * (h * M) := mul_le_mul_of_nonneg_right hq_le_M (mul_nonneg hh0.le hM0.le)
        _ = h * M ^ 2 := by ring
        _ < q * (e / 4) := by linarith
    exact lt_of_mul_lt_mul_left h4 hq0.le
  have hhq_le_e : h * q / 2 ≤ e := by linarith [mul_pos hh0 hq0]
  have hhq_sq : (h * q) ^ 2 ≤ h * q * e / 4 := by
    nlinarith [mul_pos hh0 hq0, hhq_lt]
  have he'_sq : e' ^ 2 ≤ (e - h * q / 2) ^ 2 := by
    have h3h : 3 * h ^ 2 * M ^ 2 ≤ (3 / 4) * h * q * e := by nlinarith [hh0, hM2_lt]
    have hpos : 0 < h * q * e := mul_pos (mul_pos hh0 hq0) he_pos
    nlinarith [hsq_exp, hlin, hrem_sq, h3h, hhq_sq, hpos]
  nlinarith [he'_sq, he'_nn, hhq_le_e]

private lemma asymPolar_step_out_diff {T d L : ℕ} {ε M_B Rs h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hRs0 : 0 < Rs) (hh0 : 0 < h)
    (B W W' U : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B) (hW : ∀ ℓ, SpecLe (W ℓ) Rs)
    (hU_spec : ∀ ℓ, SpecLe (U ℓ) 1)
    (hW'_eq : ∀ ℓ, W' ℓ = W ℓ + (-h) • U ℓ) :
    Real.sqrt (tokNormSq (fun i =>
      preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i -
      preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i)) ≤
    Real.exp (featK d T ε M_B * Rs) * h * featM d T := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let M := featM d T
  let K := featK d T ε M_B
  have hM0 : 0 < M := featM_pos hd hT
  have hKRs_pos : 0 < K * Rs := mul_pos (featK_pos hd hT hε hMB) hRs0
  have hind : ∀ k ≤ L,
      Real.sqrt (tokNormSq (fun i =>
        preNormAttnState ε (1 / (L : ℝ)) B W' X₀ k i -
        preNormAttnState ε (1 / (L : ℝ)) B W X₀ k i)) ≤
      ((1 + K * Rs / (L : ℝ)) ^ k - 1) * (h * M / (K * Rs)) := by
    intro k hk
    induction k with
    | zero => simp [preNormAttnState, tokNormSq]
    | succ k ih =>
      have hk_lt : k < L := by omega
      let idx : Fin L := ⟨k, hk_lt⟩
      let Xk := preNormAttnState ε (1 / (L : ℝ)) B W X₀ k
      let Xk' := preNormAttnState ε (1 / (L : ℝ)) B W' X₀ k
      let dX := fun i => Xk' i - Xk i
      let t1 := fun i => (1 / (L : ℝ)) • matCLM ((-h) • U idx) (attnFeat ε (B idx) Xk' i)
      let t2 := fun i => (1 / (L : ℝ)) • matCLM (W idx) (attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i)
      have heq : (fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ (k + 1) i -
          preNormAttnState ε (1 / (L : ℝ)) B W X₀ (k + 1) i) =
          fun i => dX i + t1 i + t2 i := by
        funext i
        simp only [preNormAttnState, hk_lt, ↓reduceDIte, idx, attnOut, attnFeat, dX, t1, t2,
          hW'_eq idx, matCLM_add, ContinuousLinearMap.add_apply, map_sub, smul_add,
          smul_sub, Xk, Xk']
        abel
      have ht1 : Real.sqrt (tokNormSq t1) ≤ h * M / (L : ℝ) := by
        rw [sqrt_tokNormSq_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
        have hΔW : SpecLe ((-h) • U idx) h := by
          have := specLe_smul (-h) (hU_spec idx)
          simpa [abs_neg, abs_of_pos hh0] using this
        have hsq : tokNormSq (fun i => matCLM ((-h) • U idx) (attnFeat ε (B idx) Xk' i)) ≤
            h ^ 2 * tokNormSq (attnFeat ε (B idx) Xk') := by
          unfold tokNormSq; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := norm_matCLM_le_of_specLe hΔW (attnFeat ε (B idx) Xk' i)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [mul_pow] at h2
          exact h2
        have h1 : Real.sqrt (tokNormSq (fun i => matCLM ((-h) • U idx) (attnFeat ε (B idx) Xk' i))) ≤ h * M := by
          calc _ ≤ Real.sqrt (h ^ 2 * tokNormSq (attnFeat ε (B idx) Xk')) := Real.sqrt_le_sqrt hsq
            _ = h * Real.sqrt (tokNormSq (attnFeat ε (B idx) Xk')) := by
                rw [Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh0.le]
            _ ≤ h * M := mul_le_mul_of_nonneg_left (attnFeat_frobNorm_le hT hd hε (B idx) Xk') hh0.le
        calc (1 / (L : ℝ)) * _ ≤ (1 / (L : ℝ)) * (h * M) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = h * M / (L : ℝ) := by ring
      have ht2 : Real.sqrt (tokNormSq t2) ≤ (K * Rs / (L : ℝ)) * Real.sqrt (tokNormSq dX) := by
        rw [sqrt_tokNormSq_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ))]
        have hsq : tokNormSq (fun i => matCLM (W idx) (attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i)) ≤
            Rs ^ 2 * tokNormSq (fun i => attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i) := by
          unfold tokNormSq; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := norm_matCLM_le_of_specLe (hW idx) (attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i)
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [mul_pow] at h2
          exact h2
        have h1 : Real.sqrt (tokNormSq (fun i => matCLM (W idx) (attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i))) ≤
            Rs * (K * Real.sqrt (tokNormSq dX)) := by
          calc _ ≤ Rs * Real.sqrt (tokNormSq (fun i => attnFeat ε (B idx) Xk' i - attnFeat ε (B idx) Xk i)) := by
                  calc _ ≤ Real.sqrt (Rs ^ 2 * _) := Real.sqrt_le_sqrt hsq
                    _ = _ := by rw [Real.sqrt_mul (sq_nonneg Rs), Real.sqrt_sq hRs0.le]
            _ ≤ Rs * (K * Real.sqrt (tokNormSq dX)) :=
                  mul_le_mul_of_nonneg_left
                    ((attnFeat_frob_lip hT hd hε (B idx) Xk' Xk).trans
                      (mul_le_mul_of_nonneg_right (featK_mono hε (hB idx)) (Real.sqrt_nonneg _))) hRs0.le
        calc (1 / (L : ℝ)) * _ ≤ (1 / (L : ℝ)) * (Rs * (K * Real.sqrt (tokNormSq dX))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (K * Rs / (L : ℝ)) * Real.sqrt (tokNormSq dX) := by ring
      rw [heq]
      have h3 := sqrt_tokNormSq_add_three_le dX t1 t2
      have hih := ih (by omega)
      calc Real.sqrt (tokNormSq (fun i => dX i + t1 i + t2 i))
          ≤ (1 + K * Rs / (L : ℝ)) * Real.sqrt (tokNormSq dX) + h * M / (L : ℝ) := by linarith
        _ ≤ (1 + K * Rs / (L : ℝ)) * (((1 + K * Rs / (L : ℝ)) ^ k - 1) * (h * M / (K * Rs))) +
            h * M / (L : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left hih
                (add_nonneg zero_le_one (div_nonneg hKRs_pos.le hL_pos.le))) le_rfl
        _ = ((1 + K * Rs / (L : ℝ)) ^ (k + 1) - 1) * (h * M / (K * Rs)) := by
            have hstep_alg : ∀ x a c : ℝ, x ≠ 0 → a ≠ 0 →
                (1 + x / a) * (((1 + x / a) ^ k - 1) * (c / x)) + c / a =
                  ((1 + x / a) ^ (k + 1) - 1) * (c / x) := fun x a c hx ha => by
              rw [pow_succ]; field_simp [hx, ha]; ring
            exact hstep_alg (K * Rs) (L : ℝ) (h * M) hKRs_pos.ne' hL_pos.ne'
  refine (hind L le_rfl).trans ?_
  have hpow : (1 + K * Rs / (L : ℝ)) ^ L - 1 ≤ Real.exp (K * Rs) * (K * Rs) := by
    have h1 := pow_one_add_div_le_exp hKRs_pos.le hL
    have h2 : Real.exp (K * Rs) - 1 ≤ Real.exp (K * Rs) * (K * Rs) := exp_sub_one_le_exp_mul
    linarith
  calc ((1 + K * Rs / (L : ℝ)) ^ L - 1) * (h * M / (K * Rs))
      ≤ (Real.exp (K * Rs) * (K * Rs)) * (h * M / (K * Rs)) :=
        mul_le_mul_of_nonneg_right hpow (div_nonneg (mul_nonneg hh0.le hM0.le) hKRs_pos.le)
    _ = Real.exp (K * Rs) * h * M := by
        have hc : ∀ a b c : ℝ, c ≠ 0 → (a * c) * (b / c) = a * b := fun a b c hc => by
          field_simp [hc]
        rw [hc (Real.exp (K * Rs)) (h * M) (K * Rs) hKRs_pos.ne', ← mul_assoc]

/-- **A45 Theorem 2a (`asymPolar_one_step_progress`)**:
Whenever `max_ℓ ‖W_ℓ‖_op ≤ R_*`, `max_ℓ ‖W'_ℓ‖_op ≤ R_*`, and `e > 4 h M² / q`,
a single asymmetric polar update decreases the residual norm by at least `h q / 2`! -/
theorem asymPolar_one_step_progress {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B W W' : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW : ∀ ℓ, SpecLe (W ℓ) (radiusStar d T ε M_B r l u σ))
    (hW' : ∀ ℓ, SpecLe (W' ℓ) (radiusStar d T ε M_B r l u σ))
    (hstep : AsymPolarStepSpec ε B X₀ YStar r l u h W W')
    (he_gt : 4 * h * featM d T ^ 2 / progQ d T r l u σ <
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i))) :
    Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - YStar i)) ≤
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i)) -
        h * progQ d T r l u σ / 2 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hσM := sigma_le_featM hT hd hL hε hframe
  let M := featM d T
  let K := featK d T ε M_B
  let ρ := kantRho r l u
  let q := progQ d T r l u σ
  let Rs := radiusStar d T ε M_B r l u σ
  have ⟨hq0, hRs0, hKR, h3_sig, h3_q, hq_le_M⟩ :=
    key_KR_bounds hd hT hε hMB hr0 hr1 hl0 hlu hframe.1 hσM
  have hM0 : 0 < M := featM_pos hd hT
  have ⟨hρ0, _⟩ := kantRho_pos_and_le_one hr0 hr1 hl0 hlu
  let res : Fin T → Euc d := fun i => preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i - YStar i
  let res' : Fin T → Euc d := fun i => preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - YStar i
  let e : ℝ := Real.sqrt (tokNormSq res)
  let e' : ℝ := Real.sqrt (tokNormSq res')
  have he_pos : 0 < e := lt_of_lt_of_le (by positivity) he_gt.le
  let U : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => hstep.P ℓ * orthDiag (hstep.Q ℓ) (hstep.d_b ℓ)
  let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => (-h) • U ℓ
  have hU_spec : ∀ ℓ, SpecLe (U ℓ) 1 := fun ℓ => by
    have hR1 : SpecLe (orthDiag (hstep.Q ℓ) (hstep.d_b ℓ)) 1 :=
      specLe_orthDiag (hstep.hQ1 ℓ) (hstep.hQ2 ℓ) (by norm_num) fun i => by
        have ⟨hb1, hb2⟩ := hstep.hdb ℓ i
        rw [abs_of_pos (lt_of_lt_of_le hr0 hb1)]; exact hb2
    simpa [U] using specLe_mul' (hstep.hpol ℓ).spec_le_one hR1
  have hW'_eq : ∀ ℓ, W' ℓ = W ℓ + (1 : ℝ) • ΔW ℓ := fun ℓ => by
    simp [ΔW, U, hstep.hupd ℓ, sub_eq_add_neg]
  -- 1. Lower bound `∑_ℓ ⟨G_ℓ(W), U_ℓ⟩_F ≥ 8 q e` using O45 Kantorovich + O07 von Neumann duality!
  have halign : 8 * q * e ≤ ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (U ℓ) := by
    let V : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
      (1 / (M * e)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)
    have hV_spec : ∀ ℓ, SpecLe (V ℓ) 1 := fun ℓ => by
      have ho := specLe_sum_outerVec res (attnFeat ε (B ℓ) X₀)
      have hZ := attnFeat_frobNorm_le hT hd hε (B ℓ) X₀
      have hprod : Real.sqrt (tokNormSq res) * Real.sqrt (tokNormSq (attnFeat ε (B ℓ) X₀)) ≤ M * e := by
        dsimp only [e]; nlinarith [Real.sqrt_nonneg (tokNormSq res)]
      have hsm := specLe_smul (1 / (M * e)) (specLe_mono ho hprod)
      have hcanc : |1 / (M * e)| * (M * e) = 1 := by
        rw [abs_of_pos (by positivity)]; field_simp [hM0.ne', he_pos.ne']
      rw [hcanc] at hsm
      exact hsm
    have htr_lo : ∀ ℓ : Fin L,
        ∃ P_R S_R, IsRectPolar (exactGradW ε B W X₀ YStar ℓ * orthDiag (hstep.Q ℓ) (hstep.d_b ℓ)) P_R S_R ∧
          r * frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ) ≤ Matrix.trace S_R := fun ℓ => by
      obtain ⟨P_R, S_R, hpolR⟩ := exists_rect_polar_decomp
        (exactGradW ε B W X₀ YStar ℓ * orthDiag (hstep.Q ℓ) (hstep.d_b ℓ))
      refine ⟨P_R, S_R, hpolR, ?_⟩
      let Rinv := orthDiag (hstep.Q ℓ) (fun i => (hstep.d_b ℓ i)⁻¹)
      let Rmat := orthDiag (hstep.Q ℓ) (hstep.d_b ℓ)
      have hRinv_spec : SpecLe (r • Rinv) 1 := by
        have h1 : SpecLe Rinv r⁻¹ :=
          specLe_orthDiag (hstep.hQ1 ℓ) (hstep.hQ2 ℓ) (by positivity) fun i => by
            have hbi := lt_of_lt_of_le hr0 (hstep.hdb ℓ i).1
            rw [abs_of_pos (inv_pos.mpr hbi)]
            exact inv_anti₀ hr0 (hstep.hdb ℓ i).1
        have h2 := specLe_smul r h1
        simpa [abs_of_pos hr0, mul_inv_cancel₀ hr0.ne'] using h2
      have hUR_spec : SpecLe (r • (V ℓ * Rinv)) 1 := by
        simpa [Matrix.mul_smul] using specLe_mul' (hV_spec ℓ) hRinv_spec
      have hvn := (rect_polar_vonNeumann_duality hpolR).2.1 (r • (V ℓ * Rinv)) hUR_spec
      have hRmul : Rinv * Rmat = 1 := by
        dsimp only [Rinv, Rmat]
        rw [orthDiag_mul (hstep.hQ2 ℓ)]
        have : (fun i => (hstep.d_b ℓ i)⁻¹ * hstep.d_b ℓ i) = fun _ => 1 := by
          funext i; exact inv_mul_cancel₀ (lt_of_lt_of_le hr0 (hstep.hdb ℓ i).1).ne'
        rw [this, orthDiag, Matrix.diagonal_one, Matrix.mul_one, hstep.hQ1 ℓ]
      have hshift : frobInner (exactGradW ε B W X₀ YStar ℓ * Rmat) (r • (V ℓ * Rinv)) =
          r * frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ) := by
        rw [frobInner_comm', frobInner_smul_left', frobInner_comm',
            frobInner_mul_right_eq _ _ Rmat (orthDiag_transpose _ _),
            Matrix.mul_assoc, hRmul, Matrix.mul_one]
      linarith
    have hkant_sum : (2 * Real.sqrt (l * u) / (l + u)) * r *
        ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ) ≤
        ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (U ℓ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ => ?_
      rw [mul_assoc]
      obtain ⟨P_R, S_R, hpolR, htr⟩ := htr_lo ℓ
      have hka := (asymmetric_polar_kantorovich_alignment
        (exactGradW ε B W X₀ YStar ℓ) (hstep.P ℓ) P_R (hstep.Q ℓ) (hstep.S ℓ) S_R
        (hstep.d_a ℓ) (hstep.d_b ℓ) (hstep.hQ1 ℓ) (hstep.hQ2 ℓ) (hstep.hda ℓ)
        (fun i => lt_of_lt_of_le hr0 (hstep.hdb ℓ i).1) hl0 (hstep.hratio ℓ)
        (hstep.hpol ℓ) hpolR).1
      have hfac_nn : 0 ≤ 2 * Real.sqrt (l * u) / (l + u) := by
        have hu0 : 0 < u := lt_of_lt_of_le hl0 hlu
        positivity
      exact (mul_le_mul_of_nonneg_left htr hfac_nn).trans hka
    have hG0_V : (σ ^ 2 / M) * e ≤ ∑ ℓ : Fin L,
        frobInner ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ) := by
      have hsq_eq : ∀ ℓ : Fin L,
          frobInner ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ) =
            ((L : ℝ) / (M * e)) *
              frobNorm ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) ^ 2 := fun ℓ => by
        dsimp only [V]
        rw [frobInner_comm', frobInner_smul_left', frobInner_comm', frobInner_smul_left']
        rw [← frobNorm_sq, frobNorm_smul, abs_of_pos (by positivity : 0 < 1 / (L : ℝ)), mul_pow]
        field_simp [hL_pos.ne', hM0.ne', he_pos.ne']
      simp_rw [hsq_eq, ← Finset.mul_sum]
      have hlo := aggFrame_init_grad_lower hL hframe res
      calc (σ ^ 2 / M) * e
          = ((L : ℝ) / (M * e)) * ((σ ^ 2 / (L : ℝ)) * tokNormSq res) := by
              have : tokNormSq res = e ^ 2 := (Real.sq_sqrt (tokNormSq_nonneg res)).symm
              rw [this]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    have hpert_V : ∑ ℓ : Fin L,
        |frobInner (exactGradW ε B W X₀ YStar ℓ -
          (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ)| ≤
        3 * K * M * Rs * e := by
      have hbd := gradW_perturbation_duality_bound hT hd hL hε hRs0.le hMB hKR B W hB hW X₀ res V hV_spec
      refine (le_of_eq (Finset.sum_congr rfl fun ℓ _ => ?_)).trans hbd
      rw [exactGradW, ← deltaAtR_eq_deltaAt ε B W X₀ YStar (ℓ.val + 1)]
    have hGV_lo : (σ ^ 2 / (2 * M)) * e ≤ ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ) := by
      have hdiff_sum : (∑ ℓ : Fin L,
          frobInner ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ)) -
          (∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ)) ≤ 3 * K * M * Rs * e := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ ℓ : Fin L, |frobInner ((1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ) -
                  frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ)| :=
                Finset.sum_le_sum fun ℓ _ => le_abs_self _
          _ = ∑ ℓ : Fin L, |frobInner (exactGradW ε B W X₀ YStar ℓ -
                  (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)) (V ℓ)| :=
                Finset.sum_congr rfl fun ℓ _ => by rw [abs_sub_comm, ← frobInner_sub_left']
          _ ≤ 3 * K * M * Rs * e := hpert_V
      have h3e : 3 * K * M * Rs * e ≤ (1 / 2) * (σ ^ 2 / M) * e :=
        mul_le_mul_of_nonneg_right h3_sig he_pos.le
      have hhalf : (σ ^ 2 / M) * e - (1 / 2) * (σ ^ 2 / M) * e = (σ ^ 2 / (2 * M)) * e := by ring
      linarith
    have hρ_eq : (2 * Real.sqrt (l * u) / (l + u)) * r = ρ := by
      dsimp only [ρ, kantRho]; ring
    have h8q : ρ * ((σ ^ 2 / (2 * M)) * e) = 8 * q * e := by
      dsimp only [q, progQ]; ring
    calc 8 * q * e = ρ * ((σ ^ 2 / (2 * M)) * e) := h8q.symm
      _ ≤ ρ * ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (V ℓ) :=
          mul_le_mul_of_nonneg_left hGV_lo hρ0.le
      _ ≤ ∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (U ℓ) := by
          rwa [hρ_eq] at hkant_sum
  -- 2. MVT on `s ↦ tokInner res (X_L(W + s ΔW))` on `[0, 1]` using fixed top cotangent `res`!
  let φ : ℝ → ℝ := fun s =>
    tokInner res (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + s • ΔW ℓ) X₀ L)
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (-h * ∑ ℓ : Fin L,
        frobInner (layerGradW (L := L) ε (B ℓ) (W ℓ + s • ΔW ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + s • ΔW ℓ) X₀ ℓ.val)
          (deltaAtR ε B (fun ℓ => W ℓ + s • ΔW ℓ) X₀ res (ℓ.val + 1))) (U ℓ)) s := by
    intro s _
    have hd1 := hasDerivAt_preNormAttn_inner_W_line hT hd hL hε B W ΔW X₀ res s
    refine hd1.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    dsimp only [ΔW]
    rw [frobInner_comm', frobInner_smul_left', frobInner_comm']
  have hφ'_ub : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      -h * ∑ ℓ : Fin L,
        frobInner (layerGradW (L := L) ε (B ℓ) (W ℓ + s • ΔW ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B (fun ℓ => W ℓ + s • ΔW ℓ) X₀ ℓ.val)
          (deltaAtR ε B (fun ℓ => W ℓ + s • ΔW ℓ) X₀ res (ℓ.val + 1))) (U ℓ) ≤
      -(7 * h * q * e) := fun s hs => by
    let Ws : Fin L → Matrix (Fin d) (Fin d) ℝ := fun ℓ => W ℓ + s • ΔW ℓ
    have hWs_spec : ∀ ℓ, SpecLe (Ws ℓ) Rs := fun ℓ => by
      have hconv : Ws ℓ = (1 - s) • W ℓ + s • W' ℓ := by
        dsimp only [Ws]; rw [hW'_eq ℓ]; simp [smul_add, sub_smul]; abel
      rw [hconv]
      have h1 := specLe_smul (1 - s) (hW ℓ)
      have h2 := specLe_smul s (hW' ℓ)
      rw [abs_of_nonneg (by linarith [hs.2])] at h1
      rw [abs_of_nonneg hs.1] at h2
      have h3 := specLe_add h1 h2
      have : (1 - s) * Rs + s * Rs = Rs := by ring
      rwa [this] at h3
    have hps := gradW_perturbation_duality_bound hT hd hL hε hRs0.le hMB hKR B Ws hB hWs_spec X₀ res U hU_spec
    have hp0 := gradW_perturbation_duality_bound hT hd hL hε hRs0.le hMB hKR B W hB hW X₀ res U hU_spec
    have hdiff_s0 : (∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (U ℓ)) -
        (∑ ℓ : Fin L, frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
          (preNormAttnState ε (1 / (L : ℝ)) B Ws X₀ ℓ.val)
          (deltaAtR ε B Ws X₀ res (ℓ.val + 1))) (U ℓ)) ≤ 6 * K * M * Rs * e := by
      let G0s := fun ℓ => (1 / (L : ℝ)) • ∑ i : Fin T, outerVec (res i) (attnFeat ε (B ℓ) X₀ i)
      have hb1 : (∑ ℓ : Fin L, frobInner (exactGradW ε B W X₀ YStar ℓ) (U ℓ)) -
          (∑ ℓ : Fin L, frobInner (G0s ℓ) (U ℓ)) ≤ 3 * K * M * Rs * e := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ ℓ : Fin L, |frobInner (exactGradW ε B W X₀ YStar ℓ - G0s ℓ) (U ℓ)| :=
                Finset.sum_le_sum fun ℓ _ => by rw [← frobInner_sub_left']; exact le_abs_self _
          _ ≤ 3 * K * M * Rs * e := by
              refine (le_of_eq (Finset.sum_congr rfl fun ℓ _ => ?_)).trans hp0
              dsimp only [G0s]
              rw [exactGradW, ← deltaAtR_eq_deltaAt ε B W X₀ YStar (ℓ.val + 1)]
      have hb2 : (∑ ℓ : Fin L, frobInner (G0s ℓ) (U ℓ)) -
          (∑ ℓ : Fin L, frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
            (preNormAttnState ε (1 / (L : ℝ)) B Ws X₀ ℓ.val)
            (deltaAtR ε B Ws X₀ res (ℓ.val + 1))) (U ℓ)) ≤ 3 * K * M * Rs * e := by
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ ℓ : Fin L, |frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
                  (preNormAttnState ε (1 / (L : ℝ)) B Ws X₀ ℓ.val)
                  (deltaAtR ε B Ws X₀ res (ℓ.val + 1)) - G0s ℓ) (U ℓ)| :=
                Finset.sum_le_sum fun ℓ _ => by
                  rw [frobInner_sub_left', abs_sub_comm]; exact le_abs_self _
          _ ≤ 3 * K * M * Rs * e := hps
      linarith
    have hlo : 7 * q * e ≤ ∑ ℓ : Fin L, frobInner (layerGradW (L := L) ε (B ℓ) (Ws ℓ)
        (preNormAttnState ε (1 / (L : ℝ)) B Ws X₀ ℓ.val)
        (deltaAtR ε B Ws X₀ res (ℓ.val + 1))) (U ℓ) := by
      have : 6 * K * M * Rs * e = (6 / 16) * q * e := by nlinarith [h3_q]
      linarith [halign, hdiff_s0, this, mul_pos hq0 he_pos]
    nlinarith
  have hlin : φ 1 - φ 0 ≤ -(7 * h * q * e) := by
    have hcont : ContinuousOn φ (Set.Icc 0 1) := fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ φ (Set.Ioo 0 1) := fun s hs =>
      (hφ_deriv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope φ zero_lt_one hcont hdiff
    have hdc := (hφ_deriv c (Set.Ioo_subset_Icc_self hc)).deriv
    have hub := hφ'_ub c (Set.Ioo_subset_Icc_self hc)
    rw [hdc] at hce
    simp only [sub_zero, div_one] at hce
    linarith
  -- 3. Output step size bound `‖X_L(W') - X_L(W)‖_F ≤ exp(K R_*) h M`!
  have hout_diff : Real.sqrt (tokNormSq (fun i => res' i - res i)) ≤ Real.exp (K * Rs) * h * M := by
    have hres_eq : (fun i => res' i - res i) = fun i =>
        preNormAttnState ε (1 / (L : ℝ)) B W' X₀ L i - preNormAttnState ε (1 / (L : ℝ)) B W X₀ L i := by
      funext i; simp [res', res]
    rw [hres_eq]
    exact asymPolar_step_out_diff hT hd hL hε hMB hRs0 hh0 B W W' U X₀ hB hW hU_spec
      (fun ℓ => by simp [ΔW, hW'_eq ℓ])
  -- 4. Combine `e'² = e² + 2 (φ 1 - φ 0) + ‖res' - res‖² ≤ (e - h q / 2)²`!
  have hsq_exp : e' ^ 2 = e ^ 2 + 2 * (φ 1 - φ 0) + tokNormSq (fun i => res' i - res i) := by
    have h1 : φ 1 - φ 0 = tokInner res (fun i => res' i - res i) := by
      dsimp only [φ, res', res]
      rw [← tokInner_sub_right]
      congr 1; funext i
      have h1W : (fun ℓ => W ℓ + (1 : ℝ) • ΔW ℓ) = W' := funext fun ℓ => (hW'_eq ℓ).symm
      have h0W : (fun ℓ => W ℓ + (0 : ℝ) • ΔW ℓ) = W := funext fun ℓ => by simp
      rw [h1W, h0W]; abel
    rw [h1]
    dsimp only [e', e]
    rw [Real.sq_sqrt (tokNormSq_nonneg _), Real.sq_sqrt (tokNormSq_nonneg _)]
    unfold tokNormSq tokInner
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : res' i = res i + (res' i - res i) := by abel
    conv_lhs => rw [this, norm_add_sq_real]
  have hrem_le : tokNormSq (fun i => res' i - res i) ≤ (Real.exp (K * Rs) * h * M) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hout_diff 2
    rwa [Real.sq_sqrt (tokNormSq_nonneg _)] at hsq
  exact asymPolar_combine_step hh0 hM0 hq0 he_pos (Real.sqrt_nonneg _)
    (by linarith [hq_le_M, hM0] : q ≤ M) hKR he_gt hlin hrem_le hsq_exp

/-- **A45 Theorem 2b (`preNorm_attn_aggFrame_asymPolar_hitting`)**:
Full end-to-end finite-step theorem from `W 0 = 0` under ANY admissible time-varying commuting
asymmetric polar update trajectory (`AsymPolarStepSpec`):
proves the first hitting time `τ_h` into `{e_t ≤ 4 h M² / q}` satisfies
`τ_h ≤ ⌈2 e₀ / (h q)⌉₊`, `max_{t ≤ τ_h, ℓ} ‖W_{ℓ,t}‖_op ≤ R_*`, and
`e_{t+1} ≤ e_t - h q / 2` for every `t < τ_h`! -/
theorem preNorm_attn_aggFrame_asymPolar_hitting {T d L : ℕ} {ε M_B r l u σ h : ℝ}
    (hT : 0 < T) (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hMB : 0 ≤ M_B)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hl0 : 0 < l) (hlu : l ≤ u) (hh0 : 0 < h)
    (B : Fin L → Matrix (Fin d) (Fin d) ℝ) (X₀ YStar : Fin T → Euc d)
    (W : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hB : ∀ ℓ, frobNorm (B ℓ) ≤ M_B)
    (hframe : AggFrameCond ε B X₀ σ)
    (hW0 : ∀ ℓ, W 0 ℓ = 0)
    (hstep : ∀ t, Nonempty (AsymPolarStepSpec ε B X₀ YStar r l u h (W t) (W (t + 1))))
    (he0_pos : 0 < Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)))
    (he0_le : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) ≤
      progQ d T r l u σ * radiusStar d T ε M_B r l u σ / 4)
    (hh_lt : h < progQ d T r l u σ * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
      (4 * featM d T ^ 2)) :
    let e : ℕ → ℝ := fun t =>
      Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W t) X₀ L i - YStar i))
    let τ_bound := ⌈2 * e 0 / (h * progQ d T r l u σ)⌉₊
    ∃ τ ≤ τ_bound,
      e τ ≤ 4 * h * featM d T ^ 2 / progQ d T r l u σ ∧
      (∀ t < τ, 4 * h * featM d T ^ 2 / progQ d T r l u σ < e t ∧
        e (t + 1) ≤ e t - h * progQ d T r l u σ / 2) ∧
      (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar d T ε M_B r l u σ)) := by
  intro e τ_bound
  have hσM := sigma_le_featM hT hd hL hε hframe
  let M := featM d T
  let q := progQ d T r l u σ
  let Rs := radiusStar d T ε M_B r l u σ
  have ⟨hq0, hRs0, _, _, _, hq_le_M⟩ :=
    key_KR_bounds hd hT hε hMB hr0 hr1 hl0 hlu hframe.1 hσM
  have hM0 : 0 < M := featM_pos hd hT
  have he0_eq : e 0 = Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) := by
    have hst : ∀ k ≤ L, preNormAttnState ε (1 / (L : ℝ)) B (W 0) X₀ k = X₀ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        funext i
        have ihk : preNormAttnState ε (1 / (L : ℝ)) B (W 0) X₀ k = X₀ := ih (by omega)
        rw [preNormAttnState.eq_2, dif_pos (show k < L by omega)]
        rw [ihk]
        simp [hW0, attnOut, matCLM_zero]
    have hfun : (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W 0) X₀ L i - YStar i) =
        fun i => X₀ i - YStar i := by
      funext i; rw [congrFun (hst L le_rfl) i]
    exact congrArg (fun f => Real.sqrt (tokNormSq f)) hfun
  have hball : ∀ t : ℕ, (t : ℝ) * h ≤ Rs → ∀ ℓ, SpecLe (W t ℓ) Rs := fun t ht ℓ => by
    have hstep_bd : ∀ k : ℕ, ∀ ℓ, SpecLe (W k ℓ) ((k : ℝ) * h) := by
      intro k
      induction k with
      | zero =>
        intro ℓ'; rw [hW0 ℓ']
        refine ⟨by norm_num, fun v => by simp⟩
      | succ k ih =>
        intro ℓ'
        obtain ⟨hs⟩ := hstep k
        have h1 := asymPolar_step_specLe hr0 hh0.le hs ih ℓ'
        simpa [Nat.cast_succ, add_mul, one_mul] using h1
    exact specLe_mono (hstep_bd t ℓ) ht
  have hτh_le : (τ_bound : ℝ) * h ≤ Rs := by
    have hceil : (τ_bound : ℝ) < 2 * e 0 / (h * q) + 1 :=
      Nat.ceil_lt_add_one (by rw [he0_eq]; positivity)
    have hh_le_Rs : h ≤ Rs / 2 := by
      have h1 : q * e 0 / (4 * M ^ 2) ≤ Rs / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hqM2 : q ^ 2 ≤ M ^ 2 := by
          have : q ≤ M := by linarith
          nlinarith
        have hqe0 : q * e 0 ≤ q ^ 2 * Rs / 4 := by
          have := mul_le_mul_of_nonneg_left (show e 0 ≤ q * Rs / 4 by rw [he0_eq]; exact he0_le) hq0.le
          linarith
        nlinarith [hq0, hRs0, hqM2, hqe0]
      rw [← he0_eq] at hh_lt
      linarith
    have hterm1 : (2 * e 0 / (h * q)) * h ≤ Rs / 2 := by
      have : (2 * e 0 / (h * q)) * h = 2 * e 0 / q := by field_simp [hh0.ne', hq0.ne']
      rw [this, div_le_div_iff₀ hq0 (by norm_num)]
      rw [← he0_eq] at he0_le
      linarith
    have hmul_lt := mul_le_mul_of_nonneg_right hceil.le hh0.le
    rw [add_mul, one_mul] at hmul_lt
    linarith
  have hhit : ∃ t ≤ τ_bound, e t ≤ 4 * h * M ^ 2 / q := by
    by_contra hno; push_neg at hno
    have hdec : ∀ k ≤ τ_bound, e k ≤ e 0 - (k : ℝ) * (h * q / 2) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_le : k ≤ τ_bound := by omega
        have hWk := hball k (by
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hh0.le).trans hτh_le)
        have hWk1 := hball (k + 1) (by
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh0.le).trans hτh_le)
        obtain ⟨hs⟩ := hstep k
        have hgt_k : 4 * h * featM d T ^ 2 / progQ d T r l u σ <
            Real.sqrt (tokNormSq (fun i => preNormAttnState ε (1 / (L : ℝ)) B (W k) X₀ L i - YStar i)) :=
          hno k hk_le
        have hp := asymPolar_one_step_progress hT hd hL hε hMB hr0 hr1 hl0 hlu hh0
          B (W k) (W (k + 1)) X₀ YStar hB hframe hWk hWk1 hs hgt_k
        have hp' : e (k + 1) ≤ e k - h * q / 2 := hp
        have hih := ih hk_le
        push_cast; linarith
    have hend := hdec τ_bound le_rfl
    have hceil_ge : 2 * e 0 / (h * q) ≤ (τ_bound : ℝ) := Nat.le_ceil _
    have hdrop : e 0 ≤ (τ_bound : ℝ) * (h * q / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hceil_ge (by positivity : 0 ≤ h * q / 2)
      have : (2 * e 0 / (h * q)) * (h * q / 2) = e 0 := by
        have hhq : h * q ≠ 0 := mul_ne_zero hh0.ne' hq0.ne'
        calc (2 * e 0 / (h * q)) * (h * q / 2) = e 0 * (h * q) / (h * q) := by ring
          _ = e 0 := mul_div_cancel_right₀ (e 0) hhq
      linarith
    have hpos_end := hno τ_bound le_rfl
    linarith [div_pos (by positivity : 0 < 4 * h * M ^ 2) hq0]
  classical
  let τ := Nat.find hhit
  have hτ_spec := Nat.find_spec hhit
  refine ⟨τ, hτ_spec.1, hτ_spec.2, fun t ht => ?_, fun t ht ℓ => ?_⟩
  · have ht_le : t ≤ τ_bound := by omega
    have hgt : 4 * h * M ^ 2 / q < e t := by
      by_contra hle; push_neg at hle
      exact Nat.find_min hhit ht ⟨ht_le, hle⟩
    have hWt := hball t ((mul_le_mul_of_nonneg_right (by exact_mod_cast ht_le) hh0.le).trans hτh_le)
    have hWt1 := hball (t + 1) ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show t + 1 ≤ τ_bound by omega)) hh0.le).trans hτh_le)
    obtain ⟨hs⟩ := hstep t
    exact ⟨hgt, asymPolar_one_step_progress hT hd hL hε hMB hr0 hr1 hl0 hlu hh0
      B (W t) (W (t + 1)) X₀ YStar hB hframe hWt hWt1 hs hgt⟩
  · exact hball t ((mul_le_mul_of_nonneg_right (by exact_mod_cast (le_trans ht hτ_spec.1)) hh0.le).trans hτh_le) ℓ

/-! ### 6. Concrete `T > d` Witness (`d = 1, T = 2, L = 2`, Alternating Uniform & Non-Uniform Attn) -/

/-- **A45 Concrete Witness (`a45_t_gt_d_complementary_attn_witness`)**:
`d = 1, T = 2, L = 2, ε = 1`, unequal positive input tokens `X₀ = [1, 2]`, uniform `B₀ = [[0]]`,
non-uniform `B₁ = [[1]]`:
1. `T > d` (`2 > 1`) and **neither individual layer has full token rank**: each `Z_ℓ(X₀)ᵀ Z_ℓ(X₀)`
   has a nonzero null vector `v_ℓ ≠ 0` with `‖∑_i v_{ℓ,i} Z_ℓ(X₀)_i‖ = 0`;
2. Their depth average satisfies `AggFrameCond 1 B X₀ σ` for an explicit `σ > 0`;
3. With genuinely asymmetric commuting factors `H = 2 I₁`, `R = I₁` (`r = 1, l = u = 1/2`),
   there exists a nonzero target `YStar`, step size `h > 0`, and full trajectory `W_t` from `0`
   satisfying the exact true-gradient PL lower bound AND hitting `{e_t ≤ 4 h M² / q}` within
   `⌈2 e₀ / (h q)⌉₊` steps while keeping `max_{t ≤ τ, ℓ} ‖W_{ℓ,t}‖_op ≤ R_*`! -/
theorem a45_t_gt_d_complementary_attn_witness :
    let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun ℓ => if ℓ = 0 then 0 else 1
    let X₀ : Fin 2 → Euc 1 := fun i =>
      (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => if i = 0 then 1 else 2)
    (1 < 2) ∧
    (∀ ℓ : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i = 0) ∧
    ∃ σ > 0, AggFrameCond 1 B X₀ σ ∧
      ∃ (YStar : Fin 2 → Euc 1) (h : ℝ) (W : ℕ → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
        0 < h ∧
        W 0 = 0 ∧
        (∀ t, Nonempty (AsymPolarStepSpec 1 B X₀ YStar 1 (1 / 2) (1 / 2) h (W t) (W (t + 1)))) ∧
        (∀ t, (∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ)) →
          (σ ^ 2 / 4) * preNormAttnLoss 1 B (W t) X₀ YStar ≤
            ∑ ℓ : Fin 2, frobNorm (exactGradW 1 B (W t) X₀ YStar ℓ) ^ 2) ∧
        ∃ τ ≤ ⌈2 * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
            (h * progQ 1 2 1 (1 / 2) (1 / 2) σ)⌉₊,
          Real.sqrt (tokNormSq (fun i => preNormAttnState 1 (1 / 2) B (W τ) X₀ 2 i - YStar i)) ≤
            4 * h * featM 1 2 ^ 2 / progQ 1 2 1 (1 / 2) (1 / 2) σ ∧
          (∀ t ≤ τ, ∀ ℓ, SpecLe (W t ℓ) (radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ)) := by
  intro B X₀
  have hT : 0 < 2 := by norm_num
  have hd : 0 < 1 := by norm_num
  have hL : 0 < 2 := by norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  -- Coordinate scalars of `Z = rnSeq 1 X₀` and `attnFeat 1 (B ℓ) X₀`
  let z0 : ℝ := 1 / Real.sqrt 2
  let z1 : ℝ := 2 / Real.sqrt 5
  have hz0_eq : rnSeq 1 X₀ 0 0 = z0 := by
    simp [rnSeq, rmsNormEps, X₀, z0, EuclideanSpace.norm_sq_eq]; norm_num
  have hz1_eq : rnSeq 1 X₀ 1 0 = z1 := by
    simp [rnSeq, rmsNormEps, X₀, z1, EuclideanSpace.norm_sq_eq]; norm_num; ring
  have hz_lt : z0 < z1 := by
    dsimp only [z0, z1]
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num))]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg 5]
  have hz0_pos : 0 < z0 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  -- 1. Individual rank deficiency (`T = 2 > d = 1`)
  have hsing : ∀ ℓ : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ ∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i = 0 := by
    intro ℓ
    let a := attnFeat 1 (B ℓ) X₀ 0 0
    let b := attnFeat 1 (B ℓ) X₀ 1 0
    by_cases ha : a = 0
    · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
      · intro h0; have := congrFun h0 0; norm_num at this
      · ext c; fin_cases c; simp [a, ha]
    · refine ⟨fun i => if i = 0 then b else -a, ?_, ?_⟩
      · intro h0; have := congrFun h0 1; norm_num at this; exact ha this
      · ext c; fin_cases c; simp [a, b, Fin.sum_univ_two]; ring
  -- 2. Strict determinant positivity of the depth-averaged Gram matrix
  let u0 := attnFeat 1 (B 0) X₀ 0 0
  let u1 := attnFeat 1 (B 0) X₀ 1 0
  let w0 := attnFeat 1 (B 1) X₀ 0 0
  let w1 := attnFeat 1 (B 1) X₀ 1 0
  have hu_eq : u0 = u1 := by
    simp [u0, u1, attnFeat, attnAvg, attnProb, smProb, attnLogits, B, matCLM, Fin.sum_univ_two]
  have hu_pos : 0 < u0 := by
    have hp0 := attnProb_pos hT (B 0) (rnSeq 1 X₀) 0 0
    have hp1 := attnProb_pos hT (B 0) (rnSeq 1 X₀) 0 1
    simp only [u0, attnFeat, attnAvg, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      hz0_eq, hz1_eq]
    nlinarith
  have hw_lt : w0 < w1 := by
    let p01 := attnProb (B 1) (rnSeq 1 X₀) 0 1
    let p11 := attnProb (B 1) (rnSeq 1 X₀) 1 1
    have hw0_eq : w0 = z0 + p01 * (z1 - z0) := by
      have hs := attnProb_sum_one hT (B 1) (rnSeq 1 X₀) 0
      simp only [Fin.sum_univ_two] at hs
      simp only [w0, attnFeat, attnAvg, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hz0_eq, hz1_eq]
      dsimp only [p01] at hs ⊢
      nlinarith
    have hw1_eq : w1 = z0 + p11 * (z1 - z0) := by
      have hs := attnProb_sum_one hT (B 1) (rnSeq 1 X₀) 1
      simp only [Fin.sum_univ_two] at hs
      simp only [w1, attnFeat, attnAvg, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hz0_eq, hz1_eq]
      dsimp only [p11] at hs ⊢
      nlinarith
    have hp_lt : p01 < p11 := by
      let s00 := attnLogits (B 1) (rnSeq 1 X₀) 0 0
      let s01 := attnLogits (B 1) (rnSeq 1 X₀) 0 1
      let s10 := attnLogits (B 1) (rnSeq 1 X₀) 1 0
      let s11 := attnLogits (B 1) (rnSeq 1 X₀) 1 1
      have hgap : s01 - s00 < s11 - s10 := by
        simp only [s00, s01, s10, s11, attnLogits, B, Fin.isValue, one_ne_zero, ↓reduceIte,
          matCLM_apply, inner_euc_eq_dot, dotProduct, Fin.sum_univ_one,
          Matrix.one_apply_eq, one_mul, hz0_eq, hz1_eq]
        nlinarith [hz_lt]
      have hd0 : 0 < Real.exp s00 + Real.exp s01 := by positivity
      have hd1 : 0 < Real.exp s10 + Real.exp s11 := by positivity
      have hexp := Real.exp_lt_exp.mpr hgap
      rw [Real.exp_sub, Real.exp_sub] at hexp
      have hmul : Real.exp s01 * Real.exp s10 < Real.exp s11 * Real.exp s00 := by
        rw [div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)] at hexp; exact hexp
      have hp01_eq : p01 = Real.exp s01 / (Real.exp s00 + Real.exp s01) := by
        dsimp only [p01, attnProb, smProb]; rw [Fin.sum_univ_two]
      have hp11_eq : p11 = Real.exp s11 / (Real.exp s10 + Real.exp s11) := by
        dsimp only [p11, attnProb, smProb]; rw [Fin.sum_univ_two]
      rw [hp01_eq, hp11_eq, div_lt_div_iff₀ hd0 hd1]; linarith
    rw [hw0_eq, hw1_eq]; nlinarith
  have hdet_pos : 0 < (u0 * w1 - u1 * w0) ^ 2 := by
    have : u0 * w1 - u1 * w0 = u0 * (w1 - w0) := by rw [hu_eq]; ring
    rw [this]; exact sq_pos_of_pos (mul_pos hu_pos (sub_pos.mpr hw_lt))
  let detG : ℝ := (1 / 4 : ℝ) * (u0 * w1 - u1 * w0) ^ 2
  let trG : ℝ := (1 / 2 : ℝ) * (u0 ^ 2 + u1 ^ 2 + w0 ^ 2 + w1 ^ 2)
  have htr_pos : 0 < trG := by dsimp only [trG]; positivity
  let σ : ℝ := Real.sqrt (detG / trG)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos (by dsimp only [detG]; positivity) htr_pos)
  have hframe : AggFrameCond 1 B X₀ σ := by
    refine ⟨hσ_pos, fun v => ?_⟩
    rw [Real.sq_sqrt (div_pos (by dsimp only [detG]; positivity) htr_pos).le]
    let a : ℝ := (1 / 2 : ℝ) * (u0 ^ 2 + w0 ^ 2)
    let b : ℝ := (1 / 2 : ℝ) * (u0 * u1 + w0 * w1)
    let c : ℝ := (1 / 2 : ℝ) * (u1 ^ 2 + w1 ^ 2)
    have hquad_eq : (1 / (2 : ℝ)) * ∑ ℓ : Fin 2, ‖∑ i : Fin 2, v i • attnFeat 1 (B ℓ) X₀ i‖ ^ 2 =
        a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2 := by
      simp only [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, b, c, u0, u1, w0, w1]
      ring
    have hsum_v : ∑ i : Fin 2, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Fin.sum_univ_two _
    simp only [Nat.cast_ofNat]
    rw [hquad_eq, hsum_v]
    have hdet_eq : a * c - b ^ 2 = detG := by dsimp only [a, b, c, detG]; ring
    have htr_eq : a + c = trG := by dsimp only [a, c, trG]; ring
    have hkey : (a * c - b ^ 2) * (v 0 ^ 2 + v 1 ^ 2) ≤
        (a + c) * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2) :=
      quad_det_tr_ge a b c (v 0) (v 1)
    rw [hdet_eq, htr_eq] at hkey
    rw [div_mul_eq_mul_div, div_le_iff₀ htr_pos]
    linarith
  -- 3. Instantiate `preNorm_attn_aggFrame_true_pl`, `exists_asymPolar_traj`, and `hitting`!
  have hB_bd : ∀ ℓ : Fin 2, frobNorm (B ℓ) ≤ 1 := fun ℓ => by
    have hsq : frobNorm (B ℓ) ^ 2 ≤ 1 := by
      rw [M31.frobNorm_sq_eq_sum]
      fin_cases ℓ <;> simp [B]
    nlinarith [frobNorm_nonneg (B ℓ)]
  let q := progQ 1 2 1 (1 / 2) (1 / 2) σ
  let Rs := radiusStar 1 2 1 1 1 (1 / 2) (1 / 2) σ
  have hσM := sigma_le_featM hT hd hL hε hframe
  have ⟨hq0, hRs0, _, _, _, _⟩ :=
    key_KR_bounds (d := 1) (T := 2) (ε := 1) (M_B := 1) (r := 1) (l := 1 / 2) (u := 1 / 2)
      hd hT hε (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hσ_pos hσM
  let δ0 : ℝ := q * Rs / 4
  let YStar : Fin 2 → Euc 1 := fun i =>
    if i = 0 then X₀ 0 - (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => δ0) else X₀ i
  have he0_eq : Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) = δ0 := by
    have hsq : tokNormSq (fun i => X₀ i - YStar i) = δ0 ^ 2 := by
      simp [tokNormSq, YStar, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq,
        Real.norm_eq_abs, sq_abs]
    rw [hsq, Real.sqrt_sq (by positivity)]
  let h : ℝ := q * δ0 / (8 * featM 1 2 ^ 2)
  have hM0 : 0 < featM 1 2 := featM_pos hd hT
  have hh0 : 0 < h := by positivity
  have hh_lt : h < q * δ0 / (4 * featM 1 2 ^ 2) := by
    have hpos8 : 0 < q * δ0 / (8 * featM 1 2 ^ 2) := by positivity
    have htwo : q * δ0 / (4 * featM 1 2 ^ 2) = 2 * (q * δ0 / (8 * featM 1 2 ^ 2)) := by ring
    dsimp only [h]; linarith
  obtain ⟨W, hW0, hstep⟩ := exists_asymPolar_traj (T := 2) (d := 1) (L := 2) 1 B X₀ YStar
    1 (1 / 2) (1 / 2) h (fun _ => 0)
    (fun _ _ => 1) (fun _ _ _ => 2) (fun _ _ _ => 1)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num) (fun _ _ _ => by norm_num)
  have hW0_fun : W 0 = 0 := funext fun ℓ => by simp [hW0]
  have hpl : ∀ t, (∀ ℓ, SpecLe (W t ℓ) Rs) →
      (σ ^ 2 / 4) * preNormAttnLoss 1 B (W t) X₀ YStar ≤
        ∑ ℓ : Fin 2, frobNorm (exactGradW 1 B (W t) X₀ YStar ℓ) ^ 2 := fun t hWt => by
    have hp := preNorm_attn_aggFrame_true_pl hT hd hL hε (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      B (W t) X₀ YStar hB_bd hframe hWt
    have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = 4 := by norm_num
    rw [h4] at hp
    exact hp
  obtain ⟨τ, hτ_le, hτ_hit, _, hτ_ball⟩ :=
    preNorm_attn_aggFrame_asymPolar_hitting hT hd hL hε (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hh0
      B X₀ YStar W hB_bd hframe (fun ℓ => by simp [hW0_fun]) hstep
      (by rw [he0_eq]; positivity) (by rw [he0_eq]) (by rw [he0_eq]; exact hh_lt)
  have hst0 : preNormAttnState 1 (1 / ((2 : ℕ) : ℝ)) B (W 0) X₀ 2 = X₀ := by
    have h1 : preNormAttnState 1 (1 / ((2 : ℕ) : ℝ)) B (W 0) X₀ 1 = X₀ := by
      rw [preNormAttnState.eq_2, dif_pos (by omega)]
      funext i; simp [preNormAttnState, hW0_fun, attnOut, matCLM_zero]
    rw [preNormAttnState.eq_2, dif_pos (by omega), h1]
    funext i; simp [hW0_fun, attnOut, matCLM_zero]
  have hτ_le' : τ ≤ ⌈2 * Real.sqrt (tokNormSq (fun i => X₀ i - YStar i)) /
      (h * progQ 1 2 1 (1 / 2) (1 / 2) σ)⌉₊ := by
    dsimp only at hτ_le
    rwa [hst0] at hτ_le
  have hτ_hit' : Real.sqrt (tokNormSq (fun i => preNormAttnState 1 (1 / 2) B (W τ) X₀ 2 i - YStar i)) ≤
      4 * h * featM 1 2 ^ 2 / progQ 1 2 1 (1 / 2) (1 / 2) σ := by
    rw [show (1 / (2 : ℝ)) = 1 / ((2 : ℕ) : ℝ) by norm_num]
    exact hτ_hit
  exact ⟨by norm_num, hsing, σ, hσ_pos, hframe, YStar, h, W, hh0, hW0_fun, hstep, hpl,
    τ, hτ_le', hτ_hit', hτ_ball⟩

end TheoryLab.NNSubRiemannian.A45AttnTruePL
