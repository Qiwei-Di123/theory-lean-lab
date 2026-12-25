import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TheoryLab.NNSubRiemannian.E03TransformerBlock
import TheoryLab.NNSubRiemannian.C06MirrorHessian

/-!
# F01: Softmax Information Geometry & Attention Coupling (Entropy Collapse vs. QK-Norm Lock)

Formalizes Tier-3 Priority-1 foundation module **F01** from
`topics/01_nn_subriemannian/CONJECTURES.md`, connecting `SubmersionBase.lean`,
`C06MirrorHessian.lean`, and `E03TransformerBlock.lean`:

1. **Exact Softmax Jacobian, Translation Gauge Fiber & Fisher-Rao Covariance**:
   - `softmaxE : EuclideanSpace ℝ (Fin T) → EuclideanSpace ℝ (Fin T)` (global `C^∞`).
   - Exact Fréchet derivative `D(softmaxE)(z) = softmaxJacCLM (softmaxVec z.ofLp)`,
     matrix `J_p = diag(p) - p pᵀ` (symmetric PSD).
   - `⟨u, J_p v⟩ = Cov_p(u, v)` and exact kernel `ker J_p = span{1}` (constant shift gauge fiber).
   - Exact trace `tr(J_p) = 1 - ‖p‖₂²`, Frobenius contraction `‖J_p‖_F² ≤ 1 - ‖p‖₂²`,
     sandwich `1 - max_i p_i ≤ tr(J_p) ≤ 2 (1 - max_i p_i)`, and one-hot vanishing equivalence
     `‖J_p‖_F² = 0 ↔ tr(J_p) = 0 ↔ ∃ k, p = e_k`.

2. **Log-Sum-Exp & Negative-Entropy Mirror-Descent Duality**:
   - `softmaxE = ∇ logSumExp` and `J_p = ∇² logSumExp(z)` (global `C^∞`).
   - On the positive orthant `{p | ∀ i, 0 < p i}`, negative entropy `H_neg(p) = ∑ p_i log p_i`
     is `C^3`, with `(∇ H_neg(p))_i = log p_i + 1` and exact Fisher-Rao Hessian
     `∇² H_neg(p) = diag(p)⁻¹ = fisherRaoMat p`.
   - Exact Legendre/inverse duality on simplex tangent space (`∑ v_i = 0`):
     `∇ H_neg(softmaxE z) = z + (1 - LSE(z)) · 1` and `J_p (diag(p)⁻¹ v) = v`.
   - Reuses `C06MirrorHessian.hessian_satisfies_codazzi` to verify that Fisher-Rao is a genuine
     Codazzi-flat Hessian metric (contrasting with E15/E16's non-Mirror-Descent matrix cones).

3. **Exact Softmax 2nd-Order Coupling (`S⁺, S⁻`), Third Central Moment,
   Entropy Collapse & QK-Norm Temperature Lock**:
   - Exact derivative of `J_p` equals the totally symmetric third central moment tensor:
     `⟨u, D(X_a)(z)[w]⟩ = thirdCentralMoment p u a w`.
   - Exact flat translation-fiber closure for bare softmax:
     `vertCoupling softmaxE z a b = 0`, hence `S_z⁺ = 0` and `S_z⁻ = 0` identically;
     exact bridge to `E03.deriv_deriv_sigmoid` for `T = 2`.
   - Exponential attention collapse as logit margin `Δ → ∞`:
     `p_j ≤ exp(-Δ)` (`j ≠ i*`), `tr(J_p) ≤ 2 (T - 1) exp(-Δ)`, `‖J_p‖_F² ≤ 2 (T - 1) exp(-Δ)`,
     and `0 ≤ H(p) ≤ (T - 1) (1 + Δ) exp(-Δ)` (for `Δ ≥ 1`), all tending to `0`.
   - **QK-Norm Temperature Lock Theorem**: for bounded queries/keys `‖q‖ ≤ R_q, ‖k_j‖ ≤ R_k`
     and temperature `τ > 0` (`T ≥ 2`), `p_j ≥ p_min := (1 + (T - 1) exp(2 R_q R_k / τ))⁻¹ > 0`,
     `H(p) ≥ -log(1 - (T - 1) p_min) > 0`, `tr(J_p) ≥ T (T - 1) p_min² > 0`, and
     `‖J_p‖_F² ≥ T ((T - 1) p_min²)² > 0`; specialized directly to `E03.rmsNormVec`
     (`R_q = R_k = √d_k`, scale-invariant under arbitrary weight rescaling!).

4. **Concrete 2-Token & 3-Token Witnesses**:
   - `T = 2` uniform `p = (1/2, 1/2)` (zero third moment, `tr = 1/2`, `‖J_p‖_F² = 1/4`, `H = log 2`)
     vs. skewed `p = (3/4, 1/4)` (`tr = 3/8`, third moment `-3/32 ≠ 0`).
   - `T = 3` uniform `p = (1/3, 1/3, 1/3)` (`tr = 2/3`, `‖J_p‖_F² = 2/9`, third moment `+2/27 ≠ 0`)
     vs. skewed `p = (2/3, 1/6, 1/6)` (`tr = 1/2`, third moment `-2/27`, sign flip!).
   - Explicit antipodal QK-Norm non-collapse witness (`T = 2, R_q = R_k = 1, τ = 1`):
     `p_j > 1/9`, `tr(J_p) > 2/81 > 0`, `H(p) > 0`.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### Core Definitions -/

/-- Softmax map on `EuclideanSpace ℝ (Fin T)`. -/
noncomputable def softmaxE {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (softmaxVec z.ofLp)

/-- Constant all-ones vector `1 ∈ ℝ^T`. -/
def onesVec (T : ℕ) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

/-- Log-sum-exp potential `LSE(z) = log (∑_k exp(z_k))`. -/
noncomputable def logSumExp {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) : ℝ :=
  Real.log (∑ k : Fin T, Real.exp (z k))

/-- Negative Shannon entropy `H_neg(p) = ∑_i p_i log(p_i)`. -/
noncomputable def negEntropy {T : ℕ} (p : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ i : Fin T, p i * Real.log (p i)

/-- Shannon entropy `H(p) = -∑_i p_i log(p_i)`. -/
noncomputable def shannonEntropy {T : ℕ} (p : EuclideanSpace ℝ (Fin T)) : ℝ :=
  -negEntropy p

/-- Expectation `E_p[u] = ∑_i p_i u_i`. -/
def meanP {T : ℕ} (p u : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, p i * u i

/-- Covariance `Cov_p(u, v) = ∑_i p_i (u_i - E_p[u]) (v_i - E_p[v])`. -/
def covP {T : ℕ} (p u v : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, p i * (u i - meanP p u) * (v i - meanP p v)

/-- Third central moment `M₃(p)(a, b, c) = ∑_i p_i (a_i - E_p[a]) (b_i - E_p[b]) (c_i - E_p[c])`. -/
def thirdCentralMoment {T : ℕ} (p a b c : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, p i * (a i - meanP p a) * (b i - meanP p b) * (c i - meanP p c)

/-- Softmax Jacobian matrix `J_p = diag(p) - p pᵀ`. -/
def softmaxJacMat {T : ℕ} (p : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.of fun i j => if i = j then p i - p i * p j else -(p i * p j)

/-- Fisher-Rao metric matrix `diag(p)⁻¹` on the open simplex interior. -/
noncomputable def fisherRaoMat {T : ℕ} (p : Fin T → ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  Matrix.diagonal fun i => (p i)⁻¹

/-- Softmax Jacobian as a continuous linear map `v ↦ J_p v`. -/
noncomputable def softmaxJacCLM {T : ℕ} (p : Fin T → ℝ) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => p i * (v i - meanP p v.ofLp)
      map_add' := fun u v => by
        ext i; simp only [PiLp.add_apply, WithLp.ofLp_add, meanP, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v => by
        ext i; simp only [PiLp.smul_apply, WithLp.ofLp_smul, smul_eq_mul, RingHom.id_apply,
          meanP, Pi.smul_apply]
        have h : ∑ j : Fin T, p j * (c * v j) = c * ∑ j : Fin T, p j * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h]; ring }

@[simp]
lemma softmaxJacCLM_apply {T : ℕ} (p : Fin T → ℝ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    softmaxJacCLM p v i = p i * (v i - meanP p v.ofLp) := rfl

lemma softmaxJacCLM_eq_mulVec {T : ℕ} (p : Fin T → ℝ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    softmaxJacCLM p v i = ∑ j : Fin T, softmaxJacMat p i j * v j := by
  simp only [softmaxJacCLM_apply, softmaxJacMat, Matrix.of_apply, meanP]
  have h : ∑ j : Fin T, (if i = j then p i - p i * p j else -(p i * p j)) * v j =
      ∑ j : Fin T, ((if i = j then p i * v j else 0) - p i * (p j * v j)) :=
    Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ i (fun j => p i * v j)]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
  ring

private lemma inner_eq_sum_mul {T : ℕ} (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u v = ∑ i : Fin T, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private def f01Proj {T : ℕ} (i : Fin T) : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp]
private lemma f01Proj_apply {T : ℕ} (i : Fin T) (z : EuclideanSpace ℝ (Fin T)) :
    f01Proj i z = z i := rfl

private lemma hasFDerivAt_coord_eucl {T : ℕ} (i : Fin T) (x : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) => y i) (f01Proj i) x :=
  (f01Proj i).hasFDerivAt

/-! ### 1. Exact Softmax Jacobian, Translation Gauge Fiber & Fisher-Rao Covariance -/

/-- `softmaxE` is globally `C^n` for every smoothness order `n` (when `T > 0`). -/
theorem contDiff_softmaxE {T : ℕ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxE (T := T)) := by
  have hcd_den : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (z k)) :=
    ContDiff.sum fun k _ => Real.contDiff_exp.comp (f01Proj k).contDiff
  have hcd_coord : ∀ i : Fin T,
      ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin T) => softmaxE z i) := fun i => by
    show ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin T) =>
      Real.exp (z i) / ∑ k : Fin T, Real.exp (z k))
    exact (Real.contDiff_exp.comp (f01Proj i).contDiff).div hcd_den
      fun z => ne_of_gt (softmaxVec_denom_pos hT z.ofLp)
  exact (EuclideanSpace.equiv (Fin T) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcd_coord)

/-- Coordinate Fréchet derivative of `softmaxE`. -/
lemma hasFDerivAt_softmaxE_coord {T : ℕ} (hT : 0 < T)
    (z : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxVec x.ofLp i)
      ((f01Proj i).comp (softmaxJacCLM (softmaxVec z.ofLp))) z := by
  set p := softmaxVec z.ofLp
  set Z := ∑ k : Fin T, Real.exp (z k)
  have hZ_pos : 0 < Z := softmaxVec_denom_pos hT z.ofLp
  have hZ_ne : Z ≠ 0 := ne_of_gt hZ_pos
  have hexp_d : ∀ k : Fin T,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => Real.exp (x k))
        ((Real.exp (z k)) • f01Proj k) z := fun k => by
    have hd := (Real.hasDerivAt_exp (z k)).comp_hasFDerivAt z (hasFDerivAt_coord_eucl k z)
    exact hd
  have hden_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (x k))
      (∑ k : Fin T, (Real.exp (z k)) • f01Proj k) z :=
    HasFDerivAt.sum (u := Finset.univ) fun k _ => hexp_d k
  have hinv_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => (∑ k : Fin T, Real.exp (x k))⁻¹)
      ((-(Z ^ 2)⁻¹) • ∑ k : Fin T, (Real.exp (z k)) • f01Proj k) z :=
    ((hasDerivAt_inv hZ_ne).comp_hasFDerivAt z hden_d)
  have hmul_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) =>
      Real.exp (x i) * (∑ k : Fin T, Real.exp (x k))⁻¹)
      (Real.exp (z i) • ((-(Z ^ 2)⁻¹) • ∑ k : Fin T, (Real.exp (z k)) • f01Proj k) +
       Z⁻¹ • ((Real.exp (z i)) • f01Proj i)) z :=
    (hexp_d i).mul hinv_d
  have hdiv_eq : (fun x : EuclideanSpace ℝ (Fin T) => softmaxVec x.ofLp i) =
      fun x => Real.exp (x i) * (∑ k : Fin T, Real.exp (x k))⁻¹ := by
    funext x; simp [softmaxVec, div_eq_mul_inv]
  rw [hdiv_eq]
  refine hmul_d.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    f01Proj_apply, softmaxJacCLM_apply, smul_eq_mul, meanP, p, softmaxVec, Z]
  have hsum : ∑ k : Fin T, Real.exp (z k) / Z * v k =
      (∑ k : Fin T, Real.exp (z k) * v k) / Z := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]; field_simp [hZ_ne]; first | done | ring

/-- Exact Fréchet derivative of `softmaxE`: `D(softmaxE)(z) = J_{softmax(z)}`. -/
theorem hasFDerivAt_softmaxE {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt softmaxE (softmaxJacCLM (softmaxVec z.ofLp)) z := by
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxVec x.ofLp)
      (ContinuousLinearMap.pi fun i =>
        (f01Proj i).comp (softmaxJacCLM (softmaxVec z.ofLp))) z :=
    hasFDerivAt_pi.mpr (hasFDerivAt_softmaxE_coord hT z)
  let toE : (Fin T → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
    (EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap
  have heq := toE.hasFDerivAt.comp z hpi
  refine heq.congr_fderiv ?_
  ext v i; simp [toE]

lemma fderiv_softmaxE_apply {T : ℕ} (hT : 0 < T) (z v : EuclideanSpace ℝ (Fin T)) :
    fderiv ℝ softmaxE z v = softmaxJacCLM (softmaxVec z.ofLp) v := by
  rw [(hasFDerivAt_softmaxE hT z).fderiv]

/-- Symmetry of the Softmax Jacobian matrix `J_pᵀ = J_p`. -/
theorem softmaxJacMat_symm {T : ℕ} (p : Fin T → ℝ) :
    (softmaxJacMat p)ᵀ = softmaxJacMat p := by
  ext i j
  simp only [Matrix.transpose_apply, softmaxJacMat, Matrix.of_apply]
  split_ifs with h1 h2
  · rw [h1]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- Exact Fisher-Rao covariance identity: `⟨u, J_p v⟩ = Cov_p(u, v)` whenever `∑ p_i = 1`. -/
theorem softmax_inner_eq_covP {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ i : Fin T, p i = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJacCLM p v) = covP p u.ofLp v.ofLp := by
  rw [inner_eq_sum_mul]
  unfold covP
  have h1 : ∑ i : Fin T, u i * softmaxJacCLM p v i =
      (∑ i : Fin T, p i * u i * v i) - meanP p u.ofLp * meanP p v.ofLp := by
    simp only [softmaxJacCLM_apply]
    have hx : ∑ i : Fin T, u i * (p i * (v i - meanP p v.ofLp)) =
        ∑ i : Fin T, (p i * u i * v i - (p i * u i) * meanP p v.ofLp) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hx, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
  have h2 : ∑ i : Fin T, p i * (u i - meanP p u.ofLp) * (v i - meanP p v.ofLp) =
      (∑ i : Fin T, p i * u i * v i) - meanP p u.ofLp * (∑ i : Fin T, p i * v i) -
      meanP p v.ofLp * (∑ i : Fin T, p i * u i) +
      meanP p u.ofLp * meanP p v.ofLp * (∑ i : Fin T, p i) := by
    have hx : ∑ i : Fin T, p i * (u i - meanP p u.ofLp) * (v i - meanP p v.ofLp) =
        ∑ i : Fin T, (p i * u i * v i - meanP p u.ofLp * (p i * v i) -
          meanP p v.ofLp * (p i * u i) + meanP p u.ofLp * meanP p v.ofLp * p i) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1, h2, hsum]; unfold meanP; ring

/-- Symmetry of the linear operator `J_p`: `⟨u, J_p v⟩ = ⟨J_p u, v⟩`. -/
lemma softmaxJacCLM_symm {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ i : Fin T, p i = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJacCLM p v) = inner ℝ (softmaxJacCLM p u) v := by
  rw [real_inner_comm (softmaxJacCLM p u) v, softmax_inner_eq_covP hsum u v,
    softmax_inner_eq_covP hsum v u]
  unfold covP
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact horizontal gradient field of `softmaxE`: `X_a(z) = J_{softmax(z)} a`. -/
theorem horizField_softmaxE {T : ℕ} (hT : 0 < T) (a z : EuclideanSpace ℝ (Fin T)) :
    horizField softmaxE a z = softmaxJacCLM (softmaxVec z.ofLp) a := by
  apply ext_inner_right ℝ; intro v
  rw [inner_horizField_eq_inner_fderiv a ((contDiff_softmaxE hT (n := 1)).differentiable (by simp) z) v,
    fderiv_softmaxE_apply hT z v, softmaxJacCLM_symm (softmaxVec_sum hT z.ofLp) a v]

/-- Positive semidefiniteness of `J_p` and exact translation-gauge kernel `ker J_p = span{1}`. -/
theorem softmaxJac_psd_and_ker {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    let p := softmaxVec z.ofLp
    (∀ v : EuclideanSpace ℝ (Fin T), 0 ≤ inner ℝ v (softmaxJacCLM p v)) ∧
    (∀ v : EuclideanSpace ℝ (Fin T),
      v ∈ vertSpace softmaxE z ↔ ∃ c : ℝ, v = c • onesVec T) := by
  intro p
  have hsum : ∑ i : Fin T, p i = 1 := softmaxVec_sum hT z.ofLp
  have hpos : ∀ i : Fin T, 0 < p i := softmaxVec_pos hT z.ofLp
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [softmax_inner_eq_covP hsum v v]
    unfold covP
    exact Finset.sum_nonneg fun i _ => by
      have : p i * (v i - meanP p v.ofLp) * (v i - meanP p v.ofLp) =
          p i * (v i - meanP p v.ofLp) ^ 2 := by ring
      rw [this]; exact mul_nonneg (le_of_lt (hpos i)) (sq_nonneg _)
  · constructor
    · intro hv
      have hzero : fderiv ℝ softmaxE z v = 0 := hv
      rw [fderiv_softmaxE_apply hT z v] at hzero
      have hvar : ∑ i : Fin T, p i * (v i - meanP p v.ofLp) ^ 2 = 0 := by
        have h1 : inner ℝ v (softmaxJacCLM p v) = 0 := by rw [hzero, inner_zero_right]
        rw [softmax_inner_eq_covP hsum v v] at h1
        simpa only [covP, mul_assoc, ← sq] using h1
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (le_of_lt (hpos i)) (sq_nonneg _)).mp hvar
      refine ⟨meanP p v.ofLp, ?_⟩
      ext i
      have hi := (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left (ne_of_gt (hpos i))
      have : v i - meanP p v.ofLp = 0 := eq_zero_of_pow_eq_zero hi
      simp only [PiLp.smul_apply, onesVec, smul_eq_mul, mul_one]
      linarith
    · rintro ⟨c, rfl⟩
      show fderiv ℝ softmaxE z (c • onesVec T) = 0
      rw [fderiv_softmaxE_apply hT z (c • onesVec T)]
      ext i
      simp only [softmaxJacCLM_apply, PiLp.smul_apply, onesVec, smul_eq_mul, mul_one,
        meanP, WithLp.ofLp_smul, Pi.smul_apply, ← Finset.sum_mul, hsum, one_mul,
        sub_self, mul_zero, PiLp.zero_apply]

/-- Exact trace, Frobenius contraction `‖J_p‖_F² ≤ tr(J_p) = 1 - ‖p‖₂²`,
one-hot distance sandwich, and exact one-hot vanishing equivalence. -/
theorem softmaxJac_trace_frob_and_onehot {T : ℕ} {p : Fin T → ℝ}
    (hp_nn : ∀ i : Fin T, 0 ≤ p i) (hsum : ∑ i : Fin T, p i = 1) :
    let trJ := Matrix.trace (softmaxJacMat p)
    let frobSq := ∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2
    trJ = 1 - ∑ i : Fin T, p i ^ 2 ∧
    frobSq ≤ trJ ∧
    (∀ k : Fin T, (∀ i : Fin T, p i ≤ p k) →
      1 - p k ≤ trJ ∧ trJ ≤ 2 * (1 - p k)) ∧
    (frobSq = 0 ↔ trJ = 0) ∧
    (trJ = 0 ↔ ∃ k : Fin T, p k = 1 ∧ ∀ i : Fin T, i ≠ k → p i = 0) := by
  intro trJ frobSq
  have hp_le1 : ∀ i : Fin T, p i ≤ 1 := fun i =>
    calc p i ≤ ∑ j : Fin T, p j :=
          Finset.single_le_sum (fun j _ => hp_nn j) (Finset.mem_univ i)
      _ = 1 := hsum
  have htr : trJ = 1 - ∑ i : Fin T, p i ^ 2 := by
    simp only [trJ, Matrix.trace, Matrix.diag, softmaxJacMat, Matrix.of_apply, ↓reduceIte,
      Finset.sum_sub_distrib, hsum, sq]
  have hfrob_eq : frobSq =
      (∑ i : Fin T, p i ^ 2) - 2 * (∑ i : Fin T, p i ^ 3) + (∑ i : Fin T, p i ^ 2) ^ 2 := by
    have hrow : ∀ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 =
        (p i ^ 2 - 2 * p i ^ 3) + p i ^ 2 * ∑ j : Fin T, p j ^ 2 := fun i => by
      have hterm : ∀ j : Fin T, (softmaxJacMat p i j) ^ 2 =
          (if i = j then p i ^ 2 - 2 * p i ^ 3 else 0) + p i ^ 2 * p j ^ 2 := fun j => by
        simp only [softmaxJacMat, Matrix.of_apply]
        split_ifs with h
        · rw [h]; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ i, ← Finset.mul_sum]
      simp
    simp only [frobSq]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hcs : (∑ i : Fin T, p i ^ 2) ^ 2 ≤ ∑ i : Fin T, p i ^ 3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin T => Real.sqrt (p i)) (fun i : Fin T => p i * Real.sqrt (p i))
    have hlhs : ∑ i : Fin T, Real.sqrt (p i) * (p i * Real.sqrt (p i)) = ∑ i : Fin T, p i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        calc Real.sqrt (p i) * (p i * Real.sqrt (p i))
            = p i * (Real.sqrt (p i) * Real.sqrt (p i)) := by ring
          _ = p i * p i := by rw [Real.mul_self_sqrt (hp_nn i)]
          _ = p i ^ 2 := by ring
    have hr1 : ∑ i : Fin T, Real.sqrt (p i) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hp_nn _)]; exact hsum
    have hr2 : ∑ i : Fin T, (p i * Real.sqrt (p i)) ^ 2 = ∑ i : Fin T, p i ^ 3 :=
      Finset.sum_congr rfl fun i _ => by
        rw [mul_pow, Real.sq_sqrt (hp_nn i)]; ring
    rw [hlhs, hr1, hr2, one_mul] at h
    exact h
  have hdiff_nn : 0 ≤ (1 - ∑ i : Fin T, p i ^ 2) -
      ((∑ i : Fin T, p i ^ 2) - ∑ i : Fin T, p i ^ 3) := by
    have hid : (1 - ∑ i : Fin T, p i ^ 2) -
        ((∑ i : Fin T, p i ^ 2) - ∑ i : Fin T, p i ^ 3) =
        ∑ i : Fin T, p i * (1 - p i) ^ 2 := by
      have hx : ∑ i : Fin T, p i * (1 - p i) ^ 2 =
          ∑ i : Fin T, (p i - 2 * p i ^ 2 + p i ^ 3) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
      ring
    rw [hid]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (sq_nonneg _)
  have hfrob_le : frobSq ≤ trJ := by linarith [htr, hfrob_eq, hcs, hdiff_nn]
  have hsand : ∀ k : Fin T, (∀ i : Fin T, p i ≤ p k) →
      1 - p k ≤ trJ ∧ trJ ≤ 2 * (1 - p k) := fun k hmax => by
    have hupper : ∑ i : Fin T, p i ^ 2 ≤ p k := by
      calc ∑ i : Fin T, p i ^ 2
          ≤ ∑ i : Fin T, p i * p k := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hmax i) (hp_nn i)
        _ = (∑ i : Fin T, p i) * p k := (Finset.sum_mul _ _ _).symm
        _ = p k := by rw [hsum, one_mul]
    have hlower : p k ^ 2 ≤ ∑ i : Fin T, p i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ k)
    constructor <;> nlinarith [htr, hp_nn k, hp_le1 k]
  have htr_fac : trJ = ∑ i : Fin T, p i * (1 - p i) := by
    rw [htr, ← hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have htr_nn : 0 ≤ trJ := by
    rw [htr_fac]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp_nn i) (by linarith [hp_le1 i])
  have hfrob_zero_iff : frobSq = 0 ↔ trJ = 0 := by
    constructor
    · intro hz
      have hrows := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg (softmaxJacMat p i j)).mp hz
      have hdiag : ∀ i : Fin T, p i * (1 - p i) = 0 := fun i => by
        have hcols := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          sq_nonneg (softmaxJacMat p i j)).mp (hrows i (Finset.mem_univ i))
        have hii := eq_zero_of_pow_eq_zero (hcols i (Finset.mem_univ i))
        simp only [softmaxJacMat, Matrix.of_apply, ↓reduceIte] at hii
        linarith
      rw [htr_fac]; exact Finset.sum_eq_zero fun i _ => hdiag i
    · intro hz
      have hf_nn : 0 ≤ frobSq :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      linarith [hfrob_le]
  have honehot_iff : trJ = 0 ↔ ∃ k : Fin T, p k = 1 ∧ ∀ i : Fin T, i ≠ k → p i = 0 := by
    constructor
    · intro hz
      rw [htr_fac] at hz
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hp_nn i) (by linarith [hp_le1 i])).mp hz
      have h01 : ∀ i : Fin T, p i = 0 ∨ p i = 1 := fun i => by
        rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with h | h
        · left; exact h
        · right; linarith
      have hex : ∃ k : Fin T, p k = 1 := by
        by_contra hno; push_neg at hno
        have hall0 : ∀ i : Fin T, p i = 0 := fun i => (h01 i).resolve_right (hno i)
        have : (0 : ℝ) = 1 := by rw [← hsum]; exact (Finset.sum_eq_zero fun i _ => hall0 i).symm
        norm_num at this
      rcases hex with ⟨k, hk1⟩
      refine ⟨k, hk1, fun i hik => ?_⟩
      have hpair : p k + p i ≤ ∑ j : Fin T, p j := by
        have hsub : ({k, i} : Finset (Fin T)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hp_nn j)
        rwa [Finset.sum_pair hik.symm] at hle
      linarith [hp_nn i, hsum, hk1]
    · rintro ⟨k, hk1, hrest⟩
      rw [htr_fac]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hik : i = k
      · subst hik; rw [hk1]; ring
      · rw [hrest i hik]; ring
  exact ⟨htr, hfrob_le, hsand, hfrob_zero_iff, honehot_iff⟩

/-! ### 2. Log-Sum-Exp & Negative-Entropy Mirror-Descent Duality -/

/-- `logSumExp` is globally `C^n` for every smoothness order `n` (when `T > 0`). -/
theorem contDiff_logSumExp {T : ℕ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (logSumExp (T := T)) := by
  have hcd_den : ContDiff ℝ n (fun z : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (z k)) :=
    ContDiff.sum fun k _ => Real.contDiff_exp.comp (f01Proj k).contDiff
  exact hcd_den.log fun z => ne_of_gt (softmaxVec_denom_pos hT z.ofLp)

/-- First-order duality: `softmax = ∇ LSE`. -/
theorem gradient_logSumExp_eq_softmaxE {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    gradient logSumExp z = softmaxE z := by
  set Z := ∑ k : Fin T, Real.exp (z k)
  have hZ_ne : Z ≠ 0 := ne_of_gt (softmaxVec_denom_pos hT z.ofLp)
  have hden_d : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (x k))
      (∑ k : Fin T, (Real.exp (z k)) • f01Proj k) z :=
    HasFDerivAt.sum (u := Finset.univ) fun k _ =>
      (Real.hasDerivAt_exp (z k)).comp_hasFDerivAt z (hasFDerivAt_coord_eucl k z)
  have hlog_d : HasFDerivAt logSumExp
      (Z⁻¹ • ∑ k : Fin T, (Real.exp (z k)) • f01Proj k) z :=
    (Real.hasDerivAt_log hZ_ne).comp_hasFDerivAt z hden_d
  apply ext_inner_right ℝ; intro v
  have h1 : inner ℝ (gradient logSumExp z) v =
      (Z⁻¹ • ∑ k : Fin T, (Real.exp (z k)) • f01Proj k) v := by
    have hg := hasGradientAt_iff_hasFDerivAt.mp hlog_d.differentiableAt.hasGradientAt
    have := congrArg (fun L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ => L v) (hg.fderiv.symm.trans hlog_d.fderiv)
    simpa only [InnerProductSpace.toDual_apply_apply] using this
  rw [h1, inner_eq_sum_mul]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    f01Proj_apply, smul_eq_mul, Finset.mul_sum, softmaxE, softmaxVec, Z]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Second-order duality: `∇² LSE(z) = J_{softmax(z)}` and `⟨u, ∇² LSE(z) v⟩ = Cov_p(u, v)`. -/
theorem hessian_logSumExp_eq_softmaxJac {T : ℕ} (hT : 0 < T) (z u v : EuclideanSpace ℝ (Fin T)) :
    fderiv ℝ (gradient logSumExp) z v = softmaxJacCLM (softmaxVec z.ofLp) v ∧
    inner ℝ u (fderiv ℝ (gradient logSumExp) z v) = covP (softmaxVec z.ofLp) u.ofLp v.ofLp := by
  have heq : gradient logSumExp = softmaxE (T := T) :=
    funext (gradient_logSumExp_eq_softmaxE hT)
  rw [heq, fderiv_softmaxE_apply hT z v]
  exact ⟨rfl, softmax_inner_eq_covP (softmaxVec_sum hT z.ofLp) u v⟩

/-- On the open positive orthant `{p | ∀ i, 0 < p i}`, negative entropy `H_neg(p) = ∑ p_i log p_i`
is `C^3`, its gradient is `log p + 1`, its Hessian is the exact Fisher-Rao metric `diag(p)⁻¹`,
`H_neg` is Legendre-dual to `LSE` on simplex tangent vectors (`∑ v_i = 0`), and `fisherRaoMat`
satisfies the C06 Codazzi flatness identity `∂_c g_{ab} = ∂_b g_{ac}`. -/
theorem negEntropy_fisherRao_mirror_duality {T : ℕ} (hT : 0 < T) {p : EuclideanSpace ℝ (Fin T)}
    (hp : ∀ i : Fin T, 0 < p i) :
    ContDiffAt ℝ 3 (negEntropy (T := T)) p ∧
    (∀ i : Fin T, gradient negEntropy p i = Real.log (p i) + 1) ∧
    (∀ v : EuclideanSpace ℝ (Fin T),
      fderiv ℝ (gradient negEntropy) p v =
        WithLp.toLp 2 (fun i => (p i)⁻¹ * v i)) ∧
    (∀ u v : EuclideanSpace ℝ (Fin T),
      inner ℝ u (fderiv ℝ (gradient negEntropy) p v) =
        ∑ i : Fin T, ∑ j : Fin T, fisherRaoMat p.ofLp i j * u i * v j) ∧
    (∀ a b c : Fin T,
      let hess := fun q i j => inner ℝ (stdE j) (fderiv ℝ (gradient negEntropy) q (stdE i))
      fderiv ℝ (fun q => hess q a b) p (stdE c) =
      fderiv ℝ (fun q => hess q a c) p (stdE b)) := by
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin T) | ∀ i : Fin T, 0 < q i} := by
    have heq : {q : EuclideanSpace ℝ (Fin T) | ∀ i : Fin T, 0 < q i} =
        ⋂ i : Fin T, {q : EuclideanSpace ℝ (Fin T) | 0 < q i} := by ext q; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (f01Proj i).continuous
  have hmem : {q : EuclideanSpace ℝ (Fin T) | ∀ i : Fin T, 0 < q i} ∈ nhds p :=
    hopen.mem_nhds hp
  have hcd_negE : ContDiffAt ℝ 3 (negEntropy (T := T)) p := by
    unfold negEntropy
    refine ContDiffAt.sum fun i _ => ?_
    have hi := (f01Proj i).contDiff.contDiffAt (x := p) (n := 3)
    exact hi.mul ((Real.contDiffAt_log.mpr (ne_of_gt (hp i))).comp p hi)
  have hgrad_at : ∀ q : EuclideanSpace ℝ (Fin T), (∀ i : Fin T, 0 < q i) →
      gradient negEntropy q = WithLp.toLp 2 (fun i => Real.log (q i) + 1) := fun q hq => by
    have hfd : HasFDerivAt negEntropy
        (∑ i : Fin T, (Real.log (q i) + 1) • f01Proj i) q := by
      unfold negEntropy
      refine HasFDerivAt.sum (u := Finset.univ) fun i _ => ?_
      have hcoord := hasFDerivAt_coord_eucl i q
      have hlog := (Real.hasDerivAt_log (ne_of_gt (hq i))).comp_hasFDerivAt q hcoord
      refine (hcoord.mul hlog).congr_fderiv ?_
      ext v; simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        f01Proj_apply, smul_eq_mul]
      field_simp [ne_of_gt (hq i)]; first | done | ring
    apply ext_inner_right ℝ; intro v
    have hg := hasGradientAt_iff_hasFDerivAt.mp hfd.differentiableAt.hasGradientAt
    have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ => L v)
      (hg.fderiv.symm.trans hfd.fderiv)
    simp only [InnerProductSpace.toDual_apply_apply] at h1
    rw [h1, inner_eq_sum_mul]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      f01Proj_apply, smul_eq_mul]
  have hgrad_ev : gradient negEntropy =ᶠ[nhds p]
      fun q => WithLp.toLp 2 (fun i => Real.log (q i) + 1) :=
    Filter.Eventually.mono hmem fun q hq => hgrad_at q hq
  have hhess_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin T) =>
      WithLp.toLp 2 (fun i => Real.log (q i) + 1))
      ((EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i => (p i)⁻¹ • f01Proj i)) p := by
    refine (EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p ?_
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hlog := (Real.hasDerivAt_log (ne_of_gt (hp i))).comp_hasFDerivAt p
      (hasFDerivAt_coord_eucl i p)
    exact hlog.add_const 1
  have hhess_apply : ∀ v : EuclideanSpace ℝ (Fin T),
      fderiv ℝ (gradient negEntropy) p v = WithLp.toLp 2 (fun i => (p i)⁻¹ * v i) := fun v => by
    rw [hgrad_ev.fderiv_eq, hhess_d.fderiv]
    ext i; simp
  have hpair : ∀ u v : EuclideanSpace ℝ (Fin T),
      inner ℝ u (fderiv ℝ (gradient negEntropy) p v) =
        ∑ i : Fin T, ∑ j : Fin T, fisherRaoMat p.ofLp i j * u i * v j := fun u v => by
    rw [hhess_apply v, inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [fisherRaoMat, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    ring
  exact ⟨hcd_negE,
    fun i => by rw [hgrad_at p hp],
    hhess_apply,
    hpair,
    hessian_satisfies_codazzi hcd_negE⟩

/-- Inverse duality between `J_p = ∇² LSE(z)` and `diag(p)⁻¹ = ∇² H_neg(p)` on simplex tangents
(`∑ v_i = 0`), plus exact Legendre pairing `⟨∇ H_neg(softmax z), v⟩ = ⟨z, v⟩`. -/
theorem softmax_mirror_inverse_on_tangent {T : ℕ} (hT : 0 < T)
    (z : EuclideanSpace ℝ (Fin T)) :
    let p := softmaxE z
    (∀ i : Fin T, gradient negEntropy p i = z i + (1 - logSumExp z)) ∧
    (∀ v : EuclideanSpace ℝ (Fin T), ∑ i : Fin T, v i = 0 →
      inner ℝ (gradient negEntropy p) v = inner ℝ z v) ∧
    (∀ v : EuclideanSpace ℝ (Fin T), ∑ i : Fin T, v i = 0 →
      softmaxJacCLM p.ofLp (fderiv ℝ (gradient negEntropy) p v) = v) := by
  intro p
  have hp_pos : ∀ i : Fin T, 0 < p i := softmaxVec_pos hT z.ofLp
  have hZ_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT z.ofLp
  have hdual := negEntropy_fisherRao_mirror_duality hT hp_pos
  have hgrad_eq : ∀ i : Fin T, gradient negEntropy p i = z i + (1 - logSumExp z) := fun i => by
    rw [hdual.2.1 i]
    show Real.log (Real.exp (z i) / ∑ k : Fin T, Real.exp (z k)) + 1 =
      z i + (1 - Real.log (∑ k : Fin T, Real.exp (z k)))
    rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt hZ_pos), Real.log_exp]
    ring
  refine ⟨hgrad_eq, fun v hv => ?_, fun v hv => ?_⟩
  · rw [inner_eq_sum_mul, inner_eq_sum_mul]
    have hx : ∑ i : Fin T, gradient negEntropy p i * v i =
        (∑ i : Fin T, z i * v i) + (1 - logSumExp z) * ∑ i : Fin T, v i := by
      simp_rw [hgrad_eq, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx, hv, mul_zero, add_zero]
  · rw [hdual.2.2.1 v]
    ext i
    simp only [softmaxJacCLM_apply, meanP]
    have hmean : ∑ j : Fin T, p j * ((p j)⁻¹ * v j) = 0 := by
      calc ∑ j : Fin T, p j * ((p j)⁻¹ * v j)
          = ∑ j : Fin T, v j := Finset.sum_congr rfl fun j _ => by
            field_simp [ne_of_gt (hp_pos j)]
        _ = 0 := hv
    rw [hmean, sub_zero]
    field_simp [ne_of_gt (hp_pos i)]

/-! ### 3. Third Central Moment, Vertical Coupling `S⁺/S⁻`, Entropy Collapse & QK-Norm Lock -/

/-- Exact directional derivative of `x ↦ J_{softmax(x)} a` equals the third central moment:
`⟨u, D(X_a)(z)[w]⟩ = thirdCentralMoment p u a w` (totally symmetric in `(u, a, w)`!). -/
theorem softmaxE_rawCoupling_eq_thirdMoment {T : ℕ} (hT : 0 < T)
    (z a u w : EuclideanSpace ℝ (Fin T)) :
    let p := softmaxVec z.ofLp
    inner ℝ u (fderiv ℝ (horizField softmaxE a) z w) =
      thirdCentralMoment p u.ofLp a.ofLp w.ofLp := by
  intro p
  have hsum : ∑ i : Fin T, p i = 1 := softmaxVec_sum hT z.ofLp
  have heq : horizField softmaxE a = fun x => softmaxJacCLM (softmaxVec x.ofLp) a :=
    funext (horizField_softmaxE hT a)
  let dpCLM : Fin T → (EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ) :=
    fun i => (f01Proj i).comp (softmaxJacCLM p)
  have hdp : ∀ i : Fin T,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxVec x.ofLp i) (dpCLM i) z :=
    hasFDerivAt_softmaxE_coord hT z
  have hpi_d : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin T) => (softmaxJacCLM (softmaxVec x.ofLp) a).ofLp)
      (ContinuousLinearMap.pi fun i =>
        (a i - meanP p a.ofLp) • dpCLM i + p i • (-(∑ j : Fin T, a j • dpCLM j))) z := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    have hmul := (hdp i).mul ((hasFDerivAt_const (a i) z).sub
      (HasFDerivAt.sum (u := Finset.univ) fun j _ => (hdp j).mul_const (a j)))
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      dpCLM, ContinuousLinearMap.comp_apply, f01Proj_apply,
      softmaxJacCLM_apply, smul_eq_mul, meanP]
    have hsc : ∑ j : Fin T, p j * (v j - ∑ k : Fin T, p k * v k) * a j =
        ∑ j : Fin T, a j * (p j * (v j - ∑ k : Fin T, p k * v k)) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsc]; ring
  have hf_d := (EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z hpi_d
  rw [heq, hf_d.fderiv, inner_eq_sum_mul]
  have hcov_eq : ∑ j : Fin T, a j * (p j * (w j - meanP p w.ofLp)) = covP p w.ofLp a.ofLp := by
    have h1 : inner ℝ a (softmaxJacCLM p w) = covP p a.ofLp w.ofLp :=
      softmax_inner_eq_covP hsum a w
    rw [inner_eq_sum_mul] at h1
    have h2 : ∑ j : Fin T, a j * (p j * (w j - meanP p w.ofLp)) =
        ∑ j : Fin T, a j * softmaxJacCLM p w j := rfl
    rw [h2, h1]; unfold covP; exact Finset.sum_congr rfl fun j _ => by ring
  have hsum_cov : ∑ i : Fin T, u i * (p i * (w i - meanP p w.ofLp) * (a i - meanP p a.ofLp)) -
      meanP p u.ofLp * covP p w.ofLp a.ofLp =
      thirdCentralMoment p u.ofLp a.ofLp w.ofLp := by
    unfold thirdCentralMoment covP
    have hx : ∑ i : Fin T, p i * (u i - meanP p u.ofLp) * (a i - meanP p a.ofLp) *
          (w i - meanP p w.ofLp) =
        ∑ i : Fin T, (u i * (p i * (w i - meanP p w.ofLp) * (a i - meanP p a.ofLp)) -
          meanP p u.ofLp * (p i * (w i - meanP p w.ofLp) * (a i - meanP p a.ofLp))) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hx, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlhs : ∑ i : Fin T, u i *
      (((EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k =>
          (a k - meanP p a.ofLp) • dpCLM k + p k • (-(∑ j : Fin T, a j • dpCLM j)))) w) i =
      ∑ i : Fin T, u i * (p i * (w i - meanP p w.ofLp) * (a i - meanP p a.ofLp)) -
      meanP p u.ofLp * covP p w.ofLp a.ofLp := by
    have ht : ∀ i : Fin T,
        u i * (((EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun k =>
            (a k - meanP p a.ofLp) • dpCLM k + p k • (-(∑ j : Fin T, a j • dpCLM j)))) w) i =
        u i * (p i * (w i - meanP p w.ofLp) * (a i - meanP p a.ofLp)) -
        (p i * u i) * covP p w.ofLp a.ofLp := fun i => by
      simp only [ContinuousLinearMap.comp_apply]
      change u i * (((ContinuousLinearMap.pi fun k =>
        (a k - meanP p a.ofLp) • dpCLM k + p k • (-(∑ j : Fin T, a j • dpCLM j))) w) i) = _
      simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.sum_apply, dpCLM, f01Proj_apply,
        softmaxJacCLM_apply, smul_eq_mul]
      rw [hcov_eq]; ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
  rw [hlhs, hsum_cov]

/-- Exact closure of bare softmax: because `V_z = span{1}` and `M₃(p)(1, a, w) = 0`,
`vertCoupling softmaxE z a b = 0`, so both `S_z⁺ = 0` and `S_z⁻ = 0` identically! -/
theorem softmaxE_vertCoupling_zero {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    vertCoupling softmaxE z a b = 0 ∧
    vertCouplingPlus softmaxE z a b = 0 ∧
    vertCouplingMinus softmaxE z a b = 0 := by
  have hvc : ∀ x y : EuclideanSpace ℝ (Fin T), vertCoupling softmaxE z x y = 0 := fun x y => by
    unfold vertCoupling
    have hmem : vertProj softmaxE z (rawCoupling softmaxE z x y) ∈ vertSpace softmaxE z :=
      vertProj_mem_vertSpace softmaxE z _
    have hself : inner ℝ (vertProj softmaxE z (rawCoupling softmaxE z x y))
        (vertProj softmaxE z (rawCoupling softmaxE z x y)) = 0 := by
      rw [inner_vertProj_of_mem softmaxE z hmem]
      rcases ((softmaxJac_psd_and_ker hT z).2 _).mp hmem with ⟨c, hc⟩
      rw [hc, inner_smul_left, RCLike.conj_to_real]
      rw [rawCoupling, softmaxE_rawCoupling_eq_thirdMoment hT z x (onesVec T) (horizField softmaxE y z)]
      have hmean1 : meanP (softmaxVec z.ofLp) (onesVec T).ofLp = 1 := by
        simp [meanP, onesVec, softmaxVec_sum hT z.ofLp]
      have hm3 : thirdCentralMoment (softmaxVec z.ofLp) (onesVec T).ofLp x.ofLp
          (horizField softmaxE y z).ofLp = 0 := by
        unfold thirdCentralMoment
        exact Finset.sum_eq_zero fun i _ => by simp [onesVec, hmean1]
      rw [hm3, mul_zero]
    exact inner_self_eq_zero.mp hself
  exact ⟨hvc a b,
    by simp [vertCouplingPlus, hvc],
    by simp [vertCouplingMinus, hvc]⟩

/-- Exact 2-token bridge to `E03.deriv_deriv_sigmoid`: the third central moment along `e₀`
equals `σ''(z₀ - z₁) = p(1 - p)(1 - 2p)`. -/
theorem softmax2_thirdMoment_eq_sigmoid_curv (z : Fin 2 → ℝ) :
    let e0 : Fin 2 → ℝ := ![1, 0]
    thirdCentralMoment (softmaxVec z) e0 e0 e0 = deriv (deriv sigmoid) (z 0 - z 1) := by
  intro e0
  set q := softmaxVec z 0
  have hq_sig : q = sigmoid (z 0 - z 1) := softmax2_eq_sigmoid z
  have hsum : softmaxVec z 0 + softmaxVec z 1 = 1 := by
    simpa [Fin.sum_univ_two] using softmaxVec_sum (by norm_num : 0 < 2) z
  have hq1 : softmaxVec z 1 = 1 - q := by linarith
  have hm : meanP (softmaxVec z) e0 = q := by
    simp [meanP, Fin.sum_univ_two, e0, q]
  rw [deriv_deriv_sigmoid, ← hq_sig]
  simp only [thirdCentralMoment, Fin.sum_univ_two, hm, e0,
    Matrix.cons_val_zero, Matrix.cons_val_one, hq1, q]
  ring

/-! ### Attention Entropy Collapse (Logit Margin `Δ → ∞`) & QK-Norm Temperature Lock -/

/-- **Exponential Attention Collapse**: if token `i*` strictly dominates every other logit by
margin `Δ ≥ 0` (`∀ j ≠ i*, z i* - z j ≥ Δ`), then non-max probabilities, Jacobian trace,
and Frobenius norm squared all decay like `O((T - 1) exp(-Δ))`; and for `Δ ≥ 1`, Shannon entropy
satisfies `0 ≤ H(p) ≤ (T - 1) (1 + Δ) exp(-Δ)`. -/
theorem softmax_attention_collapse {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (iStar : Fin T)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hmargin : ∀ j : Fin T, j ≠ iStar → Δ ≤ z iStar - z j) :
    let p := softmaxVec z
    (∀ j : Fin T, j ≠ iStar → p j ≤ Real.exp (-Δ)) ∧
    (1 - ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) ≤ p iStar) ∧
    (Matrix.trace (softmaxJacMat p) ≤ 2 * ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ)) ∧
    (∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 ≤
      2 * ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ)) ∧
    (0 ≤ shannonEntropy (WithLp.toLp 2 p)) ∧
    (1 ≤ Δ → shannonEntropy (WithLp.toLp 2 p) ≤
      ((T - 1 : ℕ) : ℝ) * (1 + Δ) * Real.exp (-Δ)) := by
  intro p
  have hpos : ∀ i : Fin T, 0 < p i := softmaxVec_pos hT z
  have hsum : ∑ i : Fin T, p i = 1 := softmaxVec_sum hT z
  have hZ_pos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT z
  have hle1 : ∀ i : Fin T, p i ≤ 1 := fun i =>
    calc p i ≤ ∑ j : Fin T, p j := Finset.single_le_sum (fun j _ => le_of_lt (hpos j)) (Finset.mem_univ i)
      _ = 1 := hsum
  have hcard : ((Finset.univ.erase iStar).card : ℝ) = ((T - 1 : ℕ) : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_fin]
  have hp_off : ∀ j : Fin T, j ≠ iStar → p j ≤ Real.exp (-Δ) := fun j hne => by
    have hZ_ge : Real.exp (z iStar) ≤ ∑ k : Fin T, Real.exp (z k) :=
      Finset.single_le_sum (fun k _ => le_of_lt (Real.exp_pos (z k))) (Finset.mem_univ iStar)
    calc p j = Real.exp (z j) / ∑ k : Fin T, Real.exp (z k) := rfl
      _ ≤ Real.exp (z j) / Real.exp (z iStar) :=
          div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos _)) (Real.exp_pos _) hZ_ge
      _ = Real.exp (z j - z iStar) := (Real.exp_sub _ _).symm
      _ ≤ Real.exp (-Δ) := Real.exp_le_exp.mpr (by linarith [hmargin j hne])
  have hsum_off : ∑ j ∈ Finset.univ.erase iStar, p j ≤ ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) := by
    calc ∑ j ∈ Finset.univ.erase iStar, p j
        ≤ ∑ _j ∈ Finset.univ.erase iStar, Real.exp (-Δ) :=
          Finset.sum_le_sum fun j hj => hp_off j (Finset.ne_of_mem_erase hj)
      _ = ((Finset.univ.erase iStar).card : ℝ) * Real.exp (-Δ) := by simp
      _ = ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) := by rw [hcard]
  have hsplit : p iStar + ∑ j ∈ Finset.univ.erase iStar, p j = 1 := by
    rw [Finset.add_sum_erase Finset.univ p (Finset.mem_univ iStar), hsum]
  have hp_star_lb : 1 - ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) ≤ p iStar := by linarith
  have htf := softmaxJac_trace_frob_and_onehot (fun i => le_of_lt (hpos i)) hsum
  have htr_ub : Matrix.trace (softmaxJacMat p) ≤ 2 * ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) := by
    have hpk_le : p iStar ^ 2 ≤ ∑ i : Fin T, p i ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ iStar)
    have h1 : 1 - p iStar ^ 2 = (1 + p iStar) * (1 - p iStar) := by ring
    have h2 : (1 + p iStar) * (1 - p iStar) ≤ 2 * (1 - p iStar) :=
      mul_le_mul_of_nonneg_right (by linarith [hle1 iStar]) (by linarith [hle1 iStar])
    linarith [htf.1]
  have hfrob_ub : ∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 ≤
      2 * ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ) := le_trans htf.2.1 htr_ub
  have hH_nn : 0 ≤ shannonEntropy (WithLp.toLp 2 p) := by
    unfold shannonEntropy negEntropy
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun i _ => by
      have hlog_np : Real.log (p i) ≤ 0 := Real.log_nonpos (le_of_lt (hpos i)) (hle1 i)
      nlinarith [hpos i]
  have hH_ub : 1 ≤ Δ → shannonEntropy (WithLp.toLp 2 p) ≤
      ((T - 1 : ℕ) : ℝ) * (1 + Δ) * Real.exp (-Δ) := fun hΔ1 => by
    unfold shannonEntropy negEntropy
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ
      (fun i => -(p i * Real.log (p i))) (Finset.mem_univ iStar)]
    have hstar_term : -(p iStar * Real.log (p iStar)) ≤ 1 - p iStar := by
      have hlog_inv : Real.log (p iStar)⁻¹ ≤ (p iStar)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos iStar))
      rw [Real.log_inv] at hlog_inv
      have := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt (hpos iStar))
      rw [mul_sub, mul_inv_cancel₀ (ne_of_gt (hpos iStar)), mul_one] at this
      linarith
    have hmono_neg_plogp : ∀ x : ℝ, 0 < x → x ≤ Real.exp (-Δ) →
        -(x * Real.log x) ≤ Δ * Real.exp (-Δ) := fun x hx hle => by
      by_cases hx_eq : x = Real.exp (-Δ)
      · subst hx_eq; rw [Real.log_exp]; ring_nf; exact le_rfl
      · have hx_lt : x < Real.exp (-Δ) := lt_of_le_of_ne hle hx_eq
        have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun y => -(y * Real.log y)) (-(Real.log t + 1)) t :=
          fun t ht => by
            have := (hasDerivAt_id t).mul (Real.hasDerivAt_log (ne_of_gt ht))
            refine this.neg.congr_deriv ?_
            field_simp [ne_of_gt ht]; first | done | ring
        rcases exists_deriv_eq_slope (fun y => -(y * Real.log y)) hx_lt
          (fun t ht => (hd t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (lt_trans hx ht.1)).differentiableAt.differentiableWithinAt)
          with ⟨c, hc, hcs⟩
        have hc_pos : 0 < c := lt_trans hx hc.1
        rw [(hd c hc_pos).deriv] at hcs
        have hc_lt_em1 : c < Real.exp (-1) :=
          lt_of_lt_of_le hc.2 (Real.exp_le_exp.mpr (by linarith))
        have hlog_c : Real.log c < -1 := by
          have := Real.log_lt_log hc_pos hc_lt_em1
          rwa [Real.log_exp] at this
        have hpos_slope : 0 < (-(Real.exp (-Δ) * Real.log (Real.exp (-Δ))) - -(x * Real.log x)) /
            (Real.exp (-Δ) - x) := by linarith
        have hnum_pos : 0 < -(Real.exp (-Δ) * Real.log (Real.exp (-Δ))) - -(x * Real.log x) :=
          (div_pos_iff_of_pos_right (sub_pos.mpr hx_lt)).mp hpos_slope
        rw [Real.log_exp] at hnum_pos
        linarith
    have hoff_sum : ∑ j ∈ Finset.univ.erase iStar, -(p j * Real.log (p j)) ≤
        ((T - 1 : ℕ) : ℝ) * Δ * Real.exp (-Δ) := by
      calc ∑ j ∈ Finset.univ.erase iStar, -(p j * Real.log (p j))
          ≤ ∑ _j ∈ Finset.univ.erase iStar, Δ * Real.exp (-Δ) :=
            Finset.sum_le_sum fun j hj =>
              hmono_neg_plogp (p j) (hpos j) (hp_off j (Finset.ne_of_mem_erase hj))
        _ = ((Finset.univ.erase iStar).card : ℝ) * (Δ * Real.exp (-Δ)) := by simp
        _ = ((T - 1 : ℕ) : ℝ) * Δ * Real.exp (-Δ) := by rw [hcard]; ring
    linarith
  exact ⟨hp_off, hp_star_lb, htr_ub, hfrob_ub, hH_nn, hH_ub⟩

/-- **QK-Norm Temperature Lock Theorem**: bounded query/key norms `‖q‖₂ ≤ R_q`, `‖k_j‖₂ ≤ R_k`
at temperature `τ > 0` (with `T ≥ 2`) prevent attention entropy collapse uniformly over all
parameter scales:
- `p_j ≥ p_min := (1 + (T - 1) exp(2 R_q R_k / τ))⁻¹ > 0`,
- `p_j ≤ 1 - (T - 1) p_min < 1`,
- `H(p) ≥ -log(1 - (T - 1) p_min) > 0`,
- `tr(J_p) ≥ T (T - 1) p_min² > 0`,
- `‖J_p‖_F² ≥ T ((T - 1) p_min²)² > 0`. -/
theorem qkNorm_temperature_lock {T d : ℕ} (hT : 2 ≤ T)
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin T → EuclideanSpace ℝ (Fin d))
    {R_q R_k τ : ℝ} (hRq : 0 ≤ R_q) (hRk : 0 ≤ R_k) (hτ : 0 < τ)
    (hq : ‖q‖ ≤ R_q) (hk : ∀ j : Fin T, ‖k j‖ ≤ R_k) :
    let z : Fin T → ℝ := fun j => inner ℝ q (k j) / τ
    let p := softmaxVec z
    let p_min := (1 + ((T - 1 : ℕ) : ℝ) * Real.exp (2 * R_q * R_k / τ))⁻¹
    0 < p_min ∧
    (∀ j : Fin T, p_min ≤ p j) ∧
    (∀ j : Fin T, p j ≤ 1 - ((T - 1 : ℕ) : ℝ) * p_min) ∧
    0 < -Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min) ∧
    -Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min) ≤ shannonEntropy (WithLp.toLp 2 p) ∧
    (T : ℝ) * ((T - 1 : ℕ) : ℝ) * p_min ^ 2 ≤ Matrix.trace (softmaxJacMat p) ∧
    (T : ℝ) * (((T - 1 : ℕ) : ℝ) * p_min ^ 2) ^ 2 ≤
      ∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 := by
  intro z p p_min
  have hT_pos : 0 < T := by omega
  have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < T - 1)
  have hp_pos : ∀ j : Fin T, 0 < p j := softmaxVec_pos hT_pos z
  have hsum : ∑ j : Fin T, p j = 1 := softmaxVec_sum hT_pos z
  have hdenom_pos : 0 < 1 + ((T - 1 : ℕ) : ℝ) * Real.exp (2 * R_q * R_k / τ) := by positivity
  have hpmin_pos : 0 < p_min := inv_pos.mpr hdenom_pos
  have hcard : ∀ j : Fin T, ((Finset.univ.erase j).card : ℝ) = ((T - 1 : ℕ) : ℝ) := fun j => by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
  have hz_abs : ∀ j : Fin T, |z j| ≤ R_q * R_k / τ := fun j => by
    dsimp only [z]; rw [abs_div, abs_of_pos hτ]
    exact div_le_div_of_nonneg_right
      (le_trans (abs_real_inner_le_norm q (k j))
        (mul_le_mul hq (hk j) (norm_nonneg _) hRq)) (le_of_lt hτ)
  have hp_lb : ∀ j : Fin T, p_min ≤ p j := fun j => by
    have hdiff_le : ∀ m : Fin T, z m - z j ≤ 2 * R_q * R_k / τ := fun m => by
      have h1 := (abs_le.mp (hz_abs m)).2
      have h2 := (abs_le.mp (hz_abs j)).1
      linarith
    have hexp_sum : ∑ m : Fin T, Real.exp (z m - z j) ≤
        1 + ((T - 1 : ℕ) : ℝ) * Real.exp (2 * R_q * R_k / τ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun m => Real.exp (z m - z j)) (Finset.mem_univ j),
        sub_self, Real.exp_zero]
      have hoff : ∑ m ∈ Finset.univ.erase j, Real.exp (z m - z j) ≤
          ((T - 1 : ℕ) : ℝ) * Real.exp (2 * R_q * R_k / τ) := by
        calc ∑ m ∈ Finset.univ.erase j, Real.exp (z m - z j)
            ≤ ∑ _m ∈ Finset.univ.erase j, Real.exp (2 * R_q * R_k / τ) :=
              Finset.sum_le_sum fun m _ => Real.exp_le_exp.mpr (hdiff_le m)
          _ = ((Finset.univ.erase j).card : ℝ) * Real.exp (2 * R_q * R_k / τ) := by simp
          _ = ((T - 1 : ℕ) : ℝ) * Real.exp (2 * R_q * R_k / τ) := by rw [hcard j]
      linarith
    have hp_eq : p j = (∑ m : Fin T, Real.exp (z m - z j))⁻¹ := by
      dsimp only [p, softmaxVec]
      have hrew : ∑ m : Fin T, Real.exp (z m - z j) =
          (∑ m : Fin T, Real.exp (z m)) / Real.exp (z j) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ => Real.exp_sub _ _
      rw [hrew, inv_div]
    rw [hp_eq]
    have hsp : 0 < ∑ m : Fin T, Real.exp (z m - z j) :=
      Finset.sum_pos (fun m _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
    exact (inv_le_inv₀ hdenom_pos hsp).mpr hexp_sum
  have hp_ub : ∀ j : Fin T, p j ≤ 1 - ((T - 1 : ℕ) : ℝ) * p_min := fun j => by
    have hoff : ((T - 1 : ℕ) : ℝ) * p_min ≤ ∑ m ∈ Finset.univ.erase j, p m := by
      calc ((T - 1 : ℕ) : ℝ) * p_min
          = ∑ _m ∈ Finset.univ.erase j, p_min := by simp [hcard j]
        _ ≤ ∑ m ∈ Finset.univ.erase j, p m := Finset.sum_le_sum fun m _ => hp_lb m
    have hsp := Finset.add_sum_erase Finset.univ p (Finset.mem_univ j)
    linarith
  have hup_pos : 0 < 1 - ((T - 1 : ℕ) : ℝ) * p_min :=
    lt_of_lt_of_le (hp_pos ⟨0, hT_pos⟩) (hp_ub ⟨0, hT_pos⟩)
  have hup_lt1 : 1 - ((T - 1 : ℕ) : ℝ) * p_min < 1 := by
    linarith [mul_pos hTm1_pos hpmin_pos]
  have hlog_pos : 0 < -Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min) := by
    linarith [Real.log_neg hup_pos hup_lt1]
  have hH_lb : -Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min) ≤
      shannonEntropy (WithLp.toLp 2 p) := by
    unfold shannonEntropy negEntropy
    rw [← Finset.sum_neg_distrib]
    calc -Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min)
        = (∑ j : Fin T, p j) * (-Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min)) := by
          rw [hsum, one_mul]
      _ = ∑ j : Fin T, p j * (-Real.log (1 - ((T - 1 : ℕ) : ℝ) * p_min)) := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin T, -(p j * Real.log (p j)) := Finset.sum_le_sum fun j _ => by
          have hl := Real.log_le_log (hp_pos j) (hp_ub j)
          nlinarith [hp_pos j]
  have hdiag_lb : ∀ j : Fin T, ((T - 1 : ℕ) : ℝ) * p_min ^ 2 ≤ p j - p j * p j := fun j => by
    have h1 : p_min ≤ p j := hp_lb j
    have h2 : ((T - 1 : ℕ) : ℝ) * p_min ≤ 1 - p j := by linarith [hp_ub j]
    have hmul := mul_le_mul h1 h2 (by positivity) (le_of_lt (hp_pos j))
    linarith [show p_min * (((T - 1 : ℕ) : ℝ) * p_min) = ((T - 1 : ℕ) : ℝ) * p_min ^ 2 by ring]
  have htr_lb : (T : ℝ) * ((T - 1 : ℕ) : ℝ) * p_min ^ 2 ≤ Matrix.trace (softmaxJacMat p) := by
    simp only [Matrix.trace, Matrix.diag, softmaxJacMat, Matrix.of_apply, ↓reduceIte]
    calc (T : ℝ) * ((T - 1 : ℕ) : ℝ) * p_min ^ 2
        = ∑ _j : Fin T, ((T - 1 : ℕ) : ℝ) * p_min ^ 2 := by simp [mul_assoc]
      _ ≤ ∑ j : Fin T, (p j - p j * p j) := Finset.sum_le_sum fun j _ => hdiag_lb j
  have hfrob_lb : (T : ℝ) * (((T - 1 : ℕ) : ℝ) * p_min ^ 2) ^ 2 ≤
      ∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 := by
    calc (T : ℝ) * (((T - 1 : ℕ) : ℝ) * p_min ^ 2) ^ 2
        = ∑ _i : Fin T, (((T - 1 : ℕ) : ℝ) * p_min ^ 2) ^ 2 := by simp
      _ ≤ ∑ i : Fin T, (softmaxJacMat p i i) ^ 2 := Finset.sum_le_sum fun i _ => by
          simp only [softmaxJacMat, Matrix.of_apply, ↓reduceIte]
          exact pow_le_pow_left₀ (by positivity) (hdiag_lb i) 2
      _ ≤ ∑ i : Fin T, ∑ j : Fin T, (softmaxJacMat p i j) ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact ⟨hpmin_pos, hp_lb, hp_ub, hlog_pos, hH_lb, htr_lb, hfrob_lb⟩

/-- **Scale-Invariant `E03.rmsNormVec` QK-Norm Lock**: wrapping arbitrary query/key vectors
`q_raw, k_raw` in `rmsNormVec` enforces `‖q‖ ≤ √d`, `‖k_j‖ ≤ √d`, yielding the exact
scale-invariant floor `p_min = (1 + (T - 1) exp(2 d / τ))⁻¹ > 0` regardless of `‖W_Q‖, ‖W_K‖`. -/
theorem rmsNorm_qkNorm_lock {T d : ℕ} (hT : 2 ≤ T)
    (q_raw : EuclideanSpace ℝ (Fin d)) (k_raw : Fin T → EuclideanSpace ℝ (Fin d))
    {τ : ℝ} (hτ : 0 < τ) :
    let z : Fin T → ℝ := fun j => inner ℝ (rmsNormVec q_raw) (rmsNormVec (k_raw j)) / τ
    let p_min := (1 + ((T - 1 : ℕ) : ℝ) * Real.exp (2 * (d : ℝ) / τ))⁻¹
    0 < p_min ∧
    (∀ j : Fin T, p_min ≤ softmaxVec z j) ∧
    (T : ℝ) * ((T - 1 : ℕ) : ℝ) * p_min ^ 2 ≤ Matrix.trace (softmaxJacMat (softmaxVec z)) := by
  intro z p_min
  have hnorm_le : ∀ v : EuclideanSpace ℝ (Fin d), ‖rmsNormVec v‖ ≤ Real.sqrt (d : ℝ) := fun v => by
    unfold rmsNormVec
    rw [norm_smul, Real.norm_of_nonneg (by positivity), real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg v)]
    by_cases hv : ‖v‖ = 0
    · rw [hv, mul_zero]; positivity
    · rw [div_mul_cancel₀ _ hv]
  have hlock := qkNorm_temperature_lock hT (rmsNormVec q_raw) (fun j => rmsNormVec (k_raw j))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hτ (hnorm_le q_raw) (fun j => hnorm_le (k_raw j))
  have hsq : 2 * Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) / τ = 2 * (d : ℝ) / τ := by
    rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg d)]
  dsimp only at hlock
  rw [hsq] at hlock
  exact ⟨hlock.1, hlock.2.1, hlock.2.2.2.2.2.1⟩

/-! ### 4. Concrete 2-Token & 3-Token Witnesses -/

/-- Concrete 2-token witnesses:
- Uniform `z = (0, 0)` → `p = (1/2, 1/2)`: `tr = 1/2`, `‖J_p‖_F² = 1/4`, `H = log 2`,
  **zero third central moment for ALL `(a, b, c)`**, and `S⁺ = S⁻ = 0`.
- Skewed `z = (log 3, 0)` → `p = (3/4, 1/4)`: `tr = 3/8`, and **nonzero skewness `-3/32`**. -/
theorem softmax_witness_2token :
    let zU : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let zS : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
    let e0 : Fin 2 → ℝ := ![1, 0]
    (softmaxVec zU.ofLp = ![1 / 2, 1 / 2] ∧
      Matrix.trace (softmaxJacMat (softmaxVec zU.ofLp)) = 1 / 2 ∧
      ∑ i : Fin 2, ∑ j : Fin 2, (softmaxJacMat (softmaxVec zU.ofLp) i j) ^ 2 = 1 / 4 ∧
      shannonEntropy (softmaxE zU) = Real.log 2 ∧
      (∀ a b c : Fin 2 → ℝ, thirdCentralMoment (softmaxVec zU.ofLp) a b c = 0) ∧
      (∀ a b : EuclideanSpace ℝ (Fin 2),
        vertCouplingPlus softmaxE zU a b = 0 ∧ vertCouplingMinus softmaxE zU a b = 0)) ∧
    (softmaxVec zS.ofLp = ![3 / 4, 1 / 4] ∧
      Matrix.trace (softmaxJacMat (softmaxVec zS.ofLp)) = 3 / 8 ∧
      thirdCentralMoment (softmaxVec zS.ofLp) e0 e0 e0 = -(3 / 32)) := by
  intro zU zS e0
  have hpU : softmaxVec zU.ofLp = ![1 / 2, 1 / 2] := by
    funext i; fin_cases i <;> simp [softmaxVec, zU, Fin.sum_univ_two] <;> norm_num
  have hpS : softmaxVec zS.ofLp = ![3 / 4, 1 / 4] := by
    funext i; fin_cases i <;> simp [softmaxVec, zS, Fin.sum_univ_two] <;>
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 3)] <;> norm_num
  have hm3U : ∀ a b c : Fin 2 → ℝ, thirdCentralMoment (![1 / 2, 1 / 2] : Fin 2 → ℝ) a b c = 0 :=
    fun a b c => by simp [thirdCentralMoment, meanP, Fin.sum_univ_two]; ring
  refine ⟨⟨hpU, ?_, ?_, ?_, fun a b c => by rw [hpU]; exact hm3U a b c,
      fun a b => (softmaxE_vertCoupling_zero (by norm_num) zU a b).2⟩,
    ⟨hpS, ?_, ?_⟩⟩
  · rw [hpU]; simp [Matrix.trace, Matrix.diag, softmaxJacMat, Fin.sum_univ_two]; norm_num
  · rw [hpU]; simp [softmaxJacMat, Fin.sum_univ_two]; norm_num
  · unfold shannonEntropy negEntropy softmaxE
    rw [hpU]; simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  · rw [hpS]; simp [Matrix.trace, Matrix.diag, softmaxJacMat, Fin.sum_univ_two]; norm_num
  · rw [hpS]; simp [thirdCentralMoment, meanP, Fin.sum_univ_two, e0]; norm_num

/-- Concrete 3-token witnesses (contrasting with `T = 2` reflection symmetry!):
- Uniform `p = (1/3, 1/3, 1/3)`: `tr = 2/3`, `‖J_p‖_F² = 2/9`, `H = log 3`,
  and **positive third moment `+2/27 ≠ 0`** along `e₀`.
- Skewed `z = (log 4, 0, 0)` → `p = (2/3, 1/6, 1/6)`: `tr = 1/2`,
  and **negative third moment `-2/27`** along `e₀` (exact sign flip!). -/
theorem softmax_witness_3token :
    let zU : Fin 3 → ℝ := ![0, 0, 0]
    let zS : Fin 3 → ℝ := ![Real.log 4, 0, 0]
    let e0 : Fin 3 → ℝ := ![1, 0, 0]
    (softmaxVec zU = ![1 / 3, 1 / 3, 1 / 3] ∧
      Matrix.trace (softmaxJacMat (softmaxVec zU)) = 2 / 3 ∧
      ∑ i : Fin 3, ∑ j : Fin 3, (softmaxJacMat (softmaxVec zU) i j) ^ 2 = 2 / 9 ∧
      shannonEntropy (WithLp.toLp 2 (softmaxVec zU)) = Real.log 3 ∧
      thirdCentralMoment (softmaxVec zU) e0 e0 e0 = 2 / 27) ∧
    (softmaxVec zS = ![2 / 3, 1 / 6, 1 / 6] ∧
      Matrix.trace (softmaxJacMat (softmaxVec zS)) = 1 / 2 ∧
      thirdCentralMoment (softmaxVec zS) e0 e0 e0 = -(2 / 27)) := by
  intro zU zS e0
  have hpU : softmaxVec zU = ![1 / 3, 1 / 3, 1 / 3] := by
    funext i; fin_cases i <;> simp [softmaxVec, zU, Fin.sum_univ_three] <;> norm_num
  have hpS : softmaxVec zS = ![2 / 3, 1 / 6, 1 / 6] := by
    funext i; fin_cases i <;> simp [softmaxVec, zS, Fin.sum_univ_three] <;>
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] <;> norm_num
  refine ⟨⟨hpU, ?_, ?_, ?_, ?_⟩, ⟨hpS, ?_, ?_⟩⟩
  · rw [hpU]; simp [Matrix.trace, Matrix.diag, softmaxJacMat, Fin.sum_univ_three]; norm_num
  · rw [hpU]; simp [softmaxJacMat, Fin.sum_univ_three]; norm_num
  · unfold shannonEntropy negEntropy
    rw [hpU]; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  · rw [hpU]; simp [thirdCentralMoment, meanP, Fin.sum_univ_three, e0]; norm_num
  · rw [hpS]; simp [Matrix.trace, Matrix.diag, softmaxJacMat, Fin.sum_univ_three]; norm_num
  · rw [hpS]; simp [thirdCentralMoment, meanP, Fin.sum_univ_three, e0]; norm_num

/-- Concrete antipodal QK-Norm non-collapse witness (`T = 2, d = 2, R_q = R_k = 1, τ = 1`):
even for maximally opposed keys `k₀ = (1, 0), k₁ = (-1, 0)` aligned with `q = (1, 0)`,
every weight satisfies `p_j > 1/9`, `tr(J_p) > 2/81 > 0`, and `H(p) > 0`. -/
theorem qkNorm_non_collapse_witness :
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let k : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
    let z : Fin 2 → ℝ := fun j => inner ℝ q (k j) / 1
    (∀ j : Fin 2, (1 / 9 : ℝ) < softmaxVec z j) ∧
    (2 / 81 : ℝ) < Matrix.trace (softmaxJacMat (softmaxVec z)) ∧
    0 < shannonEntropy (WithLp.toLp 2 (softmaxVec z)) := by
  intro q k z
  have hnq : ‖q‖ ≤ 1 := by
    have : ‖q‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul]; simp [q, Fin.sum_univ_two]
    nlinarith [norm_nonneg q]
  have hnk : ∀ j : Fin 2, ‖k j‖ ≤ 1 := fun j => by
    have : ‖k j‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_sum_mul]
      fin_cases j <;> simp [k, Fin.sum_univ_two]
    nlinarith [norm_nonneg (k j)]
  have hlock := qkNorm_temperature_lock (by norm_num : 2 ≤ 2) q k
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) hnq hnk
  have he2_lt8 : Real.exp 2 < 8 := by
    have he1 : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]; nlinarith [Real.exp_pos (1 : ℝ)]
  have hpmin_gt : (1 / 9 : ℝ) < (1 + ((2 - 1 : ℕ) : ℝ) * Real.exp (2 * 1 * 1 / 1))⁻¹ := by
    have hd : 1 + ((2 - 1 : ℕ) : ℝ) * Real.exp (2 * 1 * 1 / 1) < 9 := by norm_num; linarith
    have hp : 0 < 1 + ((2 - 1 : ℕ) : ℝ) * Real.exp (2 * 1 * 1 / 1) := by positivity
    rw [one_div]; exact inv_strictAnti₀ hp hd
  refine ⟨fun j => lt_of_lt_of_le hpmin_gt (hlock.2.1 j), ?_, ?_⟩
  · have htr := hlock.2.2.2.2.2.1
    have hsq : (2 / 81 : ℝ) < (2 : ℝ) * ((2 - 1 : ℕ) : ℝ) *
        ((1 + ((2 - 1 : ℕ) : ℝ) * Real.exp (2 * 1 * 1 / 1))⁻¹) ^ 2 := by
      norm_num at hpmin_gt ⊢; nlinarith
    exact lt_of_lt_of_le hsq htr
  · exact lt_of_lt_of_le hlock.2.2.2.1 hlock.2.2.2.2.1

/-- Asymptotic decay bounds for `softmax_attention_collapse`: as logit margin `Δ → ∞`,
both the Jacobian trace/Frobenius envelope `2 (T - 1) exp(-Δ)` and the entropy envelope
`(T - 1) (1 + Δ) exp(-Δ)` converge to `0`. -/
theorem softmax_collapse_envelopes_tendsto_zero (T : ℕ) :
    Filter.Tendsto (fun Δ : ℝ => 2 * ((T - 1 : ℕ) : ℝ) * Real.exp (-Δ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun Δ : ℝ => ((T - 1 : ℕ) : ℝ) * (1 + Δ) * Real.exp (-Δ))
      Filter.atTop (nhds 0) := by
  have hexp0 : Filter.Tendsto (fun Δ : ℝ => Real.exp (-Δ)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
  have hxexp0 : Filter.Tendsto (fun Δ : ℝ => Δ * Real.exp (-Δ)) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine ⟨?_, ?_⟩
  · simpa only [mul_zero] using hexp0.const_mul (2 * ((T - 1 : ℕ) : ℝ))
  · have hsum : Filter.Tendsto (fun Δ : ℝ => Real.exp (-Δ) + Δ * Real.exp (-Δ))
        Filter.atTop (nhds 0) := by simpa only [add_zero] using hexp0.add hxexp0
    simpa only [mul_zero] using (hsum.const_mul ((T - 1 : ℕ) : ℝ)).congr fun Δ => by ring

end TheoryLab.NNSubRiemannian
