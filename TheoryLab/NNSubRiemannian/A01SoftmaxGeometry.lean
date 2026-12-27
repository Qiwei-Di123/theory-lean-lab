import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.C06MirrorHessian
import TheoryLab.NNSubRiemannian.E03TransformerBlock

/-!
# A01 (Pillar 4.1): Softmax Information Geometry & Attention Coupling

Formalizes Conjecture **A01** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. **Exact Softmax Sub-Riemannian Structure (`p = softmax(z) ∈ Δ_{T-1}`)**:
   - Proves `D(softmaxEucl)(z) = J_p` (`(J_p v)_i = p_i (v_i - ∑_k p_k v_k)`), `C^∞` smoothness,
     self-adjointness `⟪u, J_p v⟫ = Cov_p(u, v)`, PSDness, exact vertical gauge fiber
     `vertSpace softmaxEucl z = span{1}`, exact horizontal field `X_a(z) = J_p a`, and
     exact trace & Frobenius collapse bounds `tr(J_p) = 1 - ‖p‖₂²`, `‖J_p‖_F² ≤ tr(J_p)`
     (via an exact sum-of-squares identity `tr(J_p) - ‖J_p‖_F² = ∑ p_i(1-p_i)² + ∑ p_i(p_i-S₂)²`).
2. **Log-Sum-Exp & Negative-Entropy Mirror-Descent Duality**:
   - Proves `∇ logSumExp(z) = softmaxEucl(z)` and `∇² logSumExp(z) = J_p`.
   - Proves on the positive simplex interior that `∇² H_neg(p) = diag(1 / p_i)` (the Fisher-Rao
     metric) and that `J_p` and `diag(1 / p_i)` are exact mutual inverses on `{∑ v_i = 0}` modulo
     the translation fiber `span{1}` — contrasting sharply with `E15`/`E16`'s non-Mirror-Descent
     matrix factorizations.
3. **Exact 3rd-Order Cumulant Tensor & Flat-Fiber Submersion Theorem**:
   - Proves `⟪b, D(z ↦ X_a(z))(z)[w]⟫ = κ_3(p; a, b, w)` (exact third central moment).
   - Deduces `vertCoupling softmaxEucl z a b = 0` (`S⁺ = 0`, `S⁻ = 0`) identically: standalone
     Softmax has a completely flat translation fiber, so Attention holonomy arises purely from
     coupling Softmax's skewness `κ_3` with upstream nonlinear/bilinear parameter fibers.
4. **Attention Entropy Collapse vs. QK-Norm Temperature Lock Theorem**:
   - `softmax_collapse_exponential_bound`: logit margin `Δ` forces `1 - p_{i₀} ≤ (T-1) e^{-Δ}`
     and Jacobian collapse `tr(J_p) ≤ 2 (T-1) e^{-Δ}`.
   - `qknorm_temperature_lock_theorem`: bounded query/key norms `‖q‖ ≤ R_q`, `‖k_j‖ ≤ R_k`
     enforce strict positive floors `p_j ≥ m`, `tr(J_p) ≥ (T-1) m`, and `H(p) ≥ (T-1) m > 0`,
     where `m = (1 + (T - 1) exp(2 R_q R_k / τ))⁻¹`.
5. **Concrete Finite-Dimensional Witnesses (`softmax_a01_witnesses`)**:
   - Uniform `T = 2` (`p = (1/2, 1/2)`, `κ_3 = 0`, `H = log 2`), skewed `T = 2` (`z = (log 3, 0)`,
     `p = (3/4, 1/4)`, `tr(J_p) = 3/8`, `κ_3 = -3/32 ≠ 0`), and `T = 2` QK-Norm non-collapse floor.
-/

open scoped BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Definitions: Softmax Map, Covariance / Cumulant Tensors & Information Potentials -/

/-- Constant all-ones vector `1 ∈ EuclideanSpace ℝ (Fin T)` spanning the Softmax gauge fiber. -/
def onesVec_a01 {T : ℕ} : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (fun _ => (1 : ℝ))

@[simp]
lemma onesVec_apply {T : ℕ} (i : Fin T) : onesVec_a01 (T := T) i = 1 := rfl

/-- Softmax map on `EuclideanSpace ℝ (Fin T)`. -/
noncomputable def softmaxEucl {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 (softmaxVec (fun i => z i))

@[simp]
lemma softmaxEucl_apply {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    softmaxEucl z i = softmaxVec (fun k => z k) i := rfl

/-- Expectation `E_p[v] = ∑_k p_k v_k`. -/
def pMean {T : ℕ} (p v : Fin T → ℝ) : ℝ :=
  ∑ k : Fin T, p k * v k

/-- Covariance `Cov_p(u, v) = ∑_k p_k (u_k - E_p[u]) (v_k - E_p[v])`. -/
def pCov {T : ℕ} (p u v : Fin T → ℝ) : ℝ :=
  ∑ k : Fin T, p k * (u k - pMean p u) * (v k - pMean p v)

/-- Third central moment / skewness cumulant
`κ_3(p; u, v, w) = ∑_k p_k (u_k - E_p[u]) (v_k - E_p[v]) (w_k - E_p[w])`. -/
def pCum3 {T : ℕ} (p u v w : Fin T → ℝ) : ℝ :=
  ∑ k : Fin T, p k * (u k - pMean p u) * (v k - pMean p v) * (w k - pMean p w)

/-- Softmax Jacobian / Fisher-Rao covariance operator `(J_p v)_i = p_i (v_i - E_p[v])`. -/
noncomputable def softmaxJac {T : ℕ} (p : Fin T → ℝ) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => p i * (v i - pMean p (fun k => v k)))
      map_add' := fun u v => by
        ext i
        simp only [PiLp.add_apply, pMean, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v => by
        ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, pMean]
        have hsum : ∑ k : Fin T, p k * (c * v k) = c * ∑ k : Fin T, p k * v k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [hsum]; ring }

@[simp]
lemma softmaxJac_apply {T : ℕ} (p : Fin T → ℝ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    softmaxJac p v i = p i * (v i - pMean p (fun k => v k)) := rfl

/-- Log-sum-exp potential `LSE(z) = log(∑_k exp(z_k))`. -/
noncomputable def logSumExp {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) : ℝ :=
  Real.log (∑ k : Fin T, Real.exp (z k))

/-- Negative Shannon entropy `H_neg(p) = ∑_k p_k log(p_k)` (convex Mirror-Descent potential on
the simplex interior). -/
noncomputable def negEntropy {T : ℕ} (p : EuclideanSpace ℝ (Fin T)) : ℝ :=
  ∑ k : Fin T, p k * Real.log (p k)

/-- Shannon entropy `H(p) = - ∑_k p_k log(p_k)`. -/
noncomputable def shannonEntropy {T : ℕ} (p : Fin T → ℝ) : ℝ :=
  - ∑ k : Fin T, p k * Real.log (p k)

/-- Diagonal Fisher-Rao metric operator `(G_p v)_i = v_i / p_i` on the positive simplex. -/
noncomputable def fisherRaoOp {T : ℕ} (p : Fin T → ℝ) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i => v i / p i)
      map_add' := fun u v => by
        ext i; simp only [PiLp.add_apply, add_div]
      map_smul' := fun c v => by
        ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }

@[simp]
lemma fisherRaoOp_apply {T : ℕ} (p : Fin T → ℝ) (v : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    fisherRaoOp p v i = v i / p i := rfl

/-! ### 2. Exact Softmax Calculus, Covariance Operator & Gauge Fiber -/

/-- Exact logit shift invariance in Euclidean coordinates: `softmax(z + c · 1) = softmax(z)`. -/
theorem softmaxEucl_add_smul_ones {T : ℕ} (z : EuclideanSpace ℝ (Fin T)) (c : ℝ) :
    softmaxEucl (z + c • onesVec_a01) = softmaxEucl z := by
  ext i
  simp only [softmaxEucl_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply, smul_eq_mul,
    mul_one]
  exact congrFun (softmaxVec_add_const (fun k => z k) c) i

lemma softmaxEucl_sum {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    ∑ k : Fin T, softmaxEucl z k = 1 :=
  softmaxVec_sum hT (fun k => z k)

lemma softmaxVec_le_one {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (s : Fin T) :
    softmaxVec z s ≤ 1 := by
  unfold softmaxVec
  rw [div_le_one (softmaxVec_denom_pos hT z)]
  exact Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ s)

/-- Coordinate evaluation `z ↦ z i` as a continuous linear functional `⟪e_i, z⟫`. -/
private lemma hasFDerivAt_coord {T : ℕ} (i : Fin T) (z : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => x i) (innerSL ℝ (stdE i)) z := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin T) => x i) = fun x => innerSL ℝ (stdE i) x := by
    funext x; exact (inner_stdE_left i x).symm
  rw [hfun]
  exact (innerSL ℝ (stdE i)).hasFDerivAt

/-- Exact coordinate Fréchet derivative of `softmaxEucl`. -/
lemma hasFDerivAt_softmaxEucl_coord {T : ℕ} (hT : 0 < T)
    (z : EuclideanSpace ℝ (Fin T)) (i : Fin T) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxEucl x i)
      ((innerSL ℝ (stdE i)).comp (softmaxJac (fun k => softmaxEucl z k))) z := by
  have hexp : ∀ k : Fin T,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => Real.exp (x k))
        (Real.exp (z k) • innerSL ℝ (stdE k)) z := fun k => by
    simpa only [smul_eq_mul] using (Real.hasDerivAt_exp (z k)).comp_hasFDerivAt z
      (hasFDerivAt_coord k z)
  have hden : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (x k))
      (∑ k : Fin T, Real.exp (z k) • innerSL ℝ (stdE k)) z :=
    HasFDerivAt.fun_sum fun k _ => hexp k
  have hDpos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT (fun k => z k)
  have hDne : ∑ k : Fin T, Real.exp (z k) ≠ 0 := ne_of_gt hDpos
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => (∑ k : Fin T, Real.exp (x k))⁻¹)
      ((-(((∑ k : Fin T, Real.exp (z k)) ^ 2)⁻¹)) •
        (∑ k : Fin T, Real.exp (z k) • innerSL ℝ (stdE k))) z :=
    (hasDerivAt_inv hDne).comp_hasFDerivAt z hden
  have hdiv : HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin T) => Real.exp (x i) / ∑ k : Fin T, Real.exp (x k))
      (Real.exp (z i) • ((-(((∑ k : Fin T, Real.exp (z k)) ^ 2)⁻¹)) •
          (∑ k : Fin T, Real.exp (z k) • innerSL ℝ (stdE k))) +
        (∑ k : Fin T, Real.exp (z k))⁻¹ • (Real.exp (z i) • innerSL ℝ (stdE i))) z := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin T) => Real.exp (x i) / ∑ k : Fin T, Real.exp (x k)) =
        fun x => Real.exp (x i) * (∑ k : Fin T, Real.exp (x k))⁻¹ := by
      funext x; exact div_eq_mul_inv _ _
    rw [hfun]
    exact (hexp i).mul hinv
  refine hdiv.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_stdE_left, smul_eq_mul,
    softmaxJac_apply, softmaxEucl_apply, softmaxVec, pMean]
  have hsum : ∑ k : Fin T, Real.exp (z k) / (∑ j : Fin T, Real.exp (z j)) * v k =
      (∑ k : Fin T, Real.exp (z k) * v k) / ∑ j : Fin T, Real.exp (z j) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  field_simp [hDne]
  ring

/-- **A01 Theorem 1**: Exact Fréchet derivative `D(softmaxEucl)(z) = softmaxJac (softmaxEucl z)`. -/
theorem hasFDerivAt_softmaxEucl {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    HasFDerivAt softmaxEucl (softmaxJac (fun k => softmaxEucl z k)) z := by
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) =>
      ∑ i : Fin T, softmaxEucl x i • stdE i)
      (∑ i : Fin T, ((innerSL ℝ (stdE i)).comp (softmaxJac (fun k => softmaxEucl z k))).smulRight
        (stdE i)) z :=
    HasFDerivAt.fun_sum fun i _ =>
      (hasFDerivAt_softmaxEucl_coord hT z i).smul_const (stdE i)
  have hsum' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) =>
      ∑ i : Fin T, softmaxEucl x i • stdE i)
      (softmaxJac (fun k => softmaxEucl z k)) z := by
    refine hsum.congr_fderiv ?_
    ext v j
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_stdE_left]
    exact congrArg (fun w : EuclideanSpace ℝ (Fin T) => w j)
      (sum_smul_stdE (softmaxJac (fun k => softmaxEucl z k) v))
  simpa only [sum_smul_stdE] using hsum'

lemma fderiv_softmaxEucl {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    fderiv ℝ softmaxEucl z = softmaxJac (fun k => softmaxEucl z k) :=
  (hasFDerivAt_softmaxEucl hT z).fderiv

/-- `softmaxEucl` is globally `C^∞` for any `T > 0`. -/
theorem contDiff_softmaxEucl {T : ℕ} (hT : 0 < T) {n : WithTop ℕ∞} :
    ContDiff ℝ n (softmaxEucl (T := T)) := by
  have hfun : (softmaxEucl (T := T)) = fun x : EuclideanSpace ℝ (Fin T) =>
      ∑ i : Fin T, (Real.exp (innerSL ℝ (stdE i) x) /
        ∑ k : Fin T, Real.exp (innerSL ℝ (stdE k) x)) • stdE i := by
    funext x
    rw [← sum_smul_stdE (softmaxEucl x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [softmaxEucl_apply, softmaxVec, innerSL_apply_apply, inner_stdE_left]
  rw [hfun]
  refine ContDiff.sum fun i _ => ContDiff.smul ?_ contDiff_const
  refine ContDiff.div ?_ ?_ fun x => ne_of_gt (by
    simpa only [innerSL_apply_apply, inner_stdE_left] using
      softmaxVec_denom_pos hT (fun k => x k))
  · exact Real.contDiff_exp.comp (innerSL ℝ (stdE i)).contDiff
  · exact ContDiff.sum fun k _ => Real.contDiff_exp.comp (innerSL ℝ (stdE k)).contDiff

/-- Exact covariance pairing `⟪u, J_p v⟫ = Cov_p(u, v)` whenever `∑ p_k = 1`. -/
theorem inner_softmaxJac_eq_pCov {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = pCov p (fun i => u i) (fun i => v i) := by
  have h1 : inner ℝ u (softmaxJac p v) =
      ∑ i : Fin T, p i * u i * v i - pMean p (fun i => u i) * pMean p (fun i => v i) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, softmaxJac_apply]
    calc ∑ i : Fin T, p i * (v i - pMean p (fun k => v k)) * u i
        = ∑ i : Fin T, (p i * u i * v i - pMean p (fun k => v k) * (p i * u i)) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, p i * u i * v i -
            ∑ i : Fin T, pMean p (fun k => v k) * (p i * u i) := Finset.sum_sub_distrib _ _
      _ = ∑ i : Fin T, p i * u i * v i -
            pMean p (fun i => u i) * pMean p (fun i => v i) := by
          rw [← Finset.mul_sum]; unfold pMean; ring
  have h2 : pCov p (fun i => u i) (fun i => v i) =
      ∑ i : Fin T, p i * u i * v i - pMean p (fun i => u i) * pMean p (fun i => v i) := by
    unfold pCov
    calc ∑ i : Fin T, p i * (u i - pMean p (fun k => u k)) * (v i - pMean p (fun k => v k))
        = ∑ i : Fin T, (p i * u i * v i - pMean p (fun k => u k) * (p i * v i) -
            pMean p (fun k => v k) * (p i * u i) +
            pMean p (fun k => u k) * pMean p (fun k => v k) * p i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, p i * u i * v i -
            ∑ i : Fin T, pMean p (fun k => u k) * (p i * v i) -
            ∑ i : Fin T, pMean p (fun k => v k) * (p i * u i) +
            ∑ i : Fin T, pMean p (fun k => u k) * pMean p (fun k => v k) * p i := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ i : Fin T, p i * u i * v i -
            pMean p (fun i => u i) * pMean p (fun i => v i) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
          unfold pMean; ring
  rw [h1, h2]

/-- Self-adjointness and PSDness of the Softmax Jacobian `J_p`. -/
theorem softmaxJac_symm_and_psd {T : ℕ} {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1)
    (u v : EuclideanSpace ℝ (Fin T)) :
    inner ℝ u (softmaxJac p v) = inner ℝ (softmaxJac p u) v ∧
    0 ≤ inner ℝ u (softmaxJac p u) := by
  constructor
  · rw [inner_softmaxJac_eq_pCov hsum u v, real_inner_comm, inner_softmaxJac_eq_pCov hsum v u]
    unfold pCov
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [inner_softmaxJac_eq_pCov hsum]
    unfold pCov
    refine Finset.sum_nonneg fun i _ => ?_
    have : p i * (u i - pMean p (fun k => u k)) * (u i - pMean p (fun k => u k)) =
        p i * (u i - pMean p (fun k => u k)) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (hnonneg i) (sq_nonneg _)

lemma softmaxJac_onesVec {T : ℕ} {p : Fin T → ℝ} (hsum : ∑ k : Fin T, p k = 1) :
    softmaxJac p onesVec_a01 = 0 := by
  ext i
  simp only [softmaxJac_apply, onesVec_apply, PiLp.zero_apply, pMean, mul_one, hsum, sub_self,
    mul_zero]

/-- **Exact Vertical Gauge Fiber of Softmax**: `V_z = ker J_p = span{1}` (no hidden gauge modes). -/
theorem softmax_vertSpace_eq_span_ones {T : ℕ} (hT : 0 < T)
    (z v : EuclideanSpace ℝ (Fin T)) :
    v ∈ vertSpace softmaxEucl z ↔ ∃ c : ℝ, v = c • onesVec_a01 := by
  change fderiv ℝ softmaxEucl z v = 0 ↔ ∃ c : ℝ, v = c • onesVec_a01
  rw [fderiv_softmaxEucl hT z]
  constructor
  · intro hv
    refine ⟨pMean (fun k => softmaxEucl z k) (fun k => v k), ?_⟩
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin T) => w i) hv
    simp only [softmaxJac_apply, PiLp.zero_apply] at hi
    have hpos : softmaxEucl z i ≠ 0 := ne_of_gt (softmaxVec_pos hT (fun k => z k) i)
    have hsub : v i - pMean (fun k => softmaxEucl z k) (fun k => v k) = 0 :=
      (mul_eq_zero.mp hi).resolve_left hpos
    simp only [PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
    linarith
  · rintro ⟨c, rfl⟩
    rw [map_smul, softmaxJac_onesVec (softmaxEucl_sum hT z), smul_zero]

/-- **Exact Horizontal Field & NTK of Softmax**: `X_a(z) = J_p a`, `K^{(2)}(a, b) = ⟪J_p a, J_p b⟫`. -/
theorem softmax_horizField_and_ntk2 {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    horizField softmaxEucl a z = softmaxJac (fun k => softmaxEucl z k) a ∧
    ntk2 softmaxEucl z a b =
      inner ℝ (softmaxJac (fun k => softmaxEucl z k) a)
        (softmaxJac (fun k => softmaxEucl z k) b) := by
  have hX : ∀ c : EuclideanSpace ℝ (Fin T),
      horizField softmaxEucl c z = softmaxJac (fun k => softmaxEucl z k) c := fun c => by
    apply ext_inner_right ℝ
    intro v
    rw [inner_horizField_eq_inner_fderiv c (hasFDerivAt_softmaxEucl hT z).differentiableAt v,
      fderiv_softmaxEucl hT z]
    exact (softmaxJac_symm_and_psd
      (fun i => (softmaxVec_pos hT (fun k => z k) i).le)
      (softmaxVec_sum hT (fun k => z k)) c v).1
  exact ⟨hX a, by unfold ntk2; rw [hX a, hX b]⟩

/-- **Exact Trace & Frobenius Collapse Bounds** for any probability vector `p ∈ Δ_{T-1}`:
1. `tr(J_p) = 1 - ∑ p_i²` (Gini impurity / collision gap);
2. `0 ≤ tr(J_p) ≤ 1 - 1/T` (maximal at uniform `p_i = 1/T`, zero iff one-hot);
3. Exact sum-of-squares gap `tr(J_p) - ‖J_p‖_F² = ∑ p_i(1-p_i)² + ∑ p_i(p_i - ∑ p_k²)² ≥ 0`,
   hence `‖J_p‖_F² ≤ 1 - ∑ p_i²` (so `‖p‖₂ → 1` forces the entire Softmax Jacobian to vanish!). -/
theorem softmaxJac_trace_and_frob_bounds {T : ℕ} (hT : 0 < T) {p : Fin T → ℝ}
    (hnonneg : ∀ i, 0 ≤ p i) (hsum : ∑ k : Fin T, p k = 1) :
    (∑ i : Fin T, softmaxJac p (stdE i) i = 1 - ∑ i : Fin T, p i ^ 2) ∧
    (0 ≤ 1 - ∑ i : Fin T, p i ^ 2) ∧
    (1 - ∑ i : Fin T, p i ^ 2 ≤ 1 - 1 / (T : ℝ)) ∧
    ((1 - ∑ i : Fin T, p i ^ 2) -
        ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
      ∑ i : Fin T, p i * (1 - p i) ^ 2 +
        ∑ i : Fin T, p i * (p i - ∑ k : Fin T, p k ^ 2) ^ 2) ∧
    (∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 ≤
      1 - ∑ i : Fin T, p i ^ 2) := by
  have hmean_e : ∀ j : Fin T, pMean p (fun k => stdE j k) = p j := fun j => by
    unfold pMean stdE
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
  have htr : ∑ i : Fin T, softmaxJac p (stdE i) i = 1 - ∑ i : Fin T, p i ^ 2 := by
    calc ∑ i : Fin T, softmaxJac p (stdE i) i
        = ∑ i : Fin T, (p i - p i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [softmaxJac_apply, hmean_e i]
          simp only [stdE, ↓reduceIte]; ring
      _ = ∑ i : Fin T, p i - ∑ i : Fin T, p i ^ 2 := Finset.sum_sub_distrib _ _
      _ = 1 - ∑ i : Fin T, p i ^ 2 := by rw [hsum]
  have hle1 : ∀ i : Fin T, p i ≤ 1 := fun i => by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ i)
  have hnonneg_tr : 0 ≤ 1 - ∑ i : Fin T, p i ^ 2 := by
    rw [← hsum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    have : p i - p i ^ 2 = p i * (1 - p i) := by ring
    rw [this]
    exact mul_nonneg (hnonneg i) (by linarith [hle1 i])
  have hupper_tr : 1 - ∑ i : Fin T, p i ^ 2 ≤ 1 - 1 / (T : ℝ) := by
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hcs : 0 ≤ ∑ i : Fin T, (p i - 1 / (T : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin T, (p i - 1 / (T : ℝ)) ^ 2 =
        ∑ i : Fin T, p i ^ 2 - 1 / (T : ℝ) := by
      calc ∑ i : Fin T, (p i - 1 / (T : ℝ)) ^ 2
          = ∑ i : Fin T, (p i ^ 2 - (2 / (T : ℝ)) * p i + (1 / (T : ℝ)) ^ 2) :=
            Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ i : Fin T, p i ^ 2 - ∑ i : Fin T, (2 / (T : ℝ)) * p i +
            ∑ _i : Fin T, (1 / (T : ℝ)) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ i : Fin T, p i ^ 2 - (2 / (T : ℝ)) * (∑ i : Fin T, p i) +
            (T : ℝ) * (1 / (T : ℝ)) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ i : Fin T, p i ^ 2 - 1 / (T : ℝ) := by
            rw [hsum]; field_simp [hTpos.ne']; ring
    linarith
  let S2 : ℝ := ∑ k : Fin T, p k ^ 2
  let S3 : ℝ := ∑ k : Fin T, p k ^ 3
  have hfrob : ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
      S2 - 2 * S3 + S2 ^ 2 := by
    have hrow : ∀ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
        p i ^ 2 - 2 * p i ^ 3 + p i ^ 2 * S2 := fun i => by
      have hterm : ∀ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
          p i ^ 2 * ((if i = j then (1 : ℝ) else 0) - 2 * (if i = j then (1 : ℝ) else 0) * p j +
            p j ^ 2) := fun j => by
        rw [softmaxJac_apply, hmean_e j]
        simp only [stdE]
        split_ifs <;> ring
      calc ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2
          = ∑ j : Fin T, (p i ^ 2 * (if i = j then (1 : ℝ) else 0) -
              2 * p i ^ 2 * (if i = j then p j else 0) + p i ^ 2 * p j ^ 2) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hterm j]; split_ifs <;> ring
        _ = ∑ j : Fin T, p i ^ 2 * (if i = j then (1 : ℝ) else 0) -
            ∑ j : Fin T, 2 * p i ^ 2 * (if i = j then p j else 0) +
            ∑ j : Fin T, p i ^ 2 * p j ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = p i ^ 2 - 2 * p i ^ 3 + p i ^ 2 * S2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            dsimp only [S2]; ring
    calc ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2
        = ∑ i : Fin T, (p i ^ 2 - 2 * p i ^ 3 + p i ^ 2 * S2) :=
          Finset.sum_congr rfl fun i _ => hrow i
      _ = ∑ i : Fin T, p i ^ 2 - ∑ i : Fin T, 2 * p i ^ 3 + ∑ i : Fin T, p i ^ 2 * S2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = S2 - 2 * S3 + S2 ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          dsimp only [S2, S3]; ring
  have hsos1 : ∑ i : Fin T, p i * (1 - p i) ^ 2 = 1 - 2 * S2 + S3 := by
    calc ∑ i : Fin T, p i * (1 - p i) ^ 2
        = ∑ i : Fin T, (p i - 2 * p i ^ 2 + p i ^ 3) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, p i - ∑ i : Fin T, 2 * p i ^ 2 + ∑ i : Fin T, p i ^ 3 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 1 - 2 * S2 + S3 := by
          rw [hsum, ← Finset.mul_sum]
  have hsos2 : ∑ i : Fin T, p i * (p i - S2) ^ 2 = S3 - S2 ^ 2 := by
    calc ∑ i : Fin T, p i * (p i - S2) ^ 2
        = ∑ i : Fin T, (p i ^ 3 - 2 * S2 * p i ^ 2 + S2 ^ 2 * p i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, p i ^ 3 - ∑ i : Fin T, 2 * S2 * p i ^ 2 + ∑ i : Fin T, S2 ^ 2 * p i := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = S3 - S2 ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, hsum]
          dsimp only [S2, S3]; ring
  have hgap : (1 - S2) - ∑ i : Fin T, ∑ j : Fin T, (softmaxJac p (stdE j) i) ^ 2 =
      ∑ i : Fin T, p i * (1 - p i) ^ 2 + ∑ i : Fin T, p i * (p i - S2) ^ 2 := by
    rw [hfrob, hsos1, hsos2]; ring
  have hgap_nn : 0 ≤ ∑ i : Fin T, p i * (1 - p i) ^ 2 + ∑ i : Fin T, p i * (p i - S2) ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg i) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (hnonneg i) (sq_nonneg _))
  exact ⟨htr, hnonneg_tr, hupper_tr, hgap, by linarith⟩

/-! ### 3. Log-Sum-Exp & Negative-Entropy Mirror-Descent Duality -/

/-- **A01 Theorem 2**: `∇ logSumExp(z) = softmaxEucl(z)` and `∇² logSumExp(z) = J_{p(z)}`. -/
theorem logSumExp_gradient_and_hessian {T : ℕ} (hT : 0 < T) (z : EuclideanSpace ℝ (Fin T)) :
    gradient logSumExp z = softmaxEucl z ∧
    fderiv ℝ (gradient logSumExp) z = softmaxJac (fun k => softmaxEucl z k) := by
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin T), gradient logSumExp x = softmaxEucl x := fun x => by
    have hexp : ∀ k : Fin T,
        HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) => Real.exp (y k))
          (Real.exp (x k) • innerSL ℝ (stdE k)) x := fun k => by
      simpa only [smul_eq_mul] using (Real.hasDerivAt_exp (x k)).comp_hasFDerivAt x
        (hasFDerivAt_coord k x)
    have hsum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin T) => ∑ k : Fin T, Real.exp (y k))
        (∑ k : Fin T, Real.exp (x k) • innerSL ℝ (stdE k)) x :=
      HasFDerivAt.fun_sum fun k _ => hexp k
    have hDne : ∑ k : Fin T, Real.exp (x k) ≠ 0 := ne_of_gt (softmaxVec_denom_pos hT (fun k => x k))
    have hlog : HasFDerivAt logSumExp
        ((∑ k : Fin T, Real.exp (x k))⁻¹ • ∑ k : Fin T, Real.exp (x k) • innerSL ℝ (stdE k)) x :=
      (Real.hasDerivAt_log hDne).comp_hasFDerivAt x hsum
    have hdual : HasFDerivAt logSumExp (InnerProductSpace.toDual ℝ _ (softmaxEucl x)) x := by
      refine hlog.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        innerSL_apply_apply, inner_stdE_left, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, softmaxEucl_apply, softmaxVec]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
  have hfun : gradient logSumExp = softmaxEucl := funext hgrad
  exact ⟨hgrad z, by rw [hfun]; exact fderiv_softmaxEucl hT z⟩

/-- **A01 Theorem 3 (Fisher-Rao / Negative-Entropy Mirror Descent Duality)**:
On the positive simplex interior (`∀ i, 0 < p i`, `∑ p = 1`):
1. `∇ H_neg(p) = (log p_i + 1)_i` and `∇² H_neg(p) = diag(1 / p_i)` (exact Hessian Fisher-Rao metric);
2. `J_p ∘ diag(1 / p_i) = id` on the simplex tangent space `{v : ∑ v_i = 0}`;
3. `diag(1 / p_i) ∘ J_p = id` modulo the translation gauge fiber `span{1}`. -/
theorem negEntropy_hessian_and_fisherRao_duality {T : ℕ}
    {p : EuclideanSpace ℝ (Fin T)}
    (hpos : ∀ i, 0 < p i) :
    (gradient negEntropy p = WithLp.toLp 2 (fun i => Real.log (p i) + 1)) ∧
    (fderiv ℝ (gradient negEntropy) p = fisherRaoOp (fun i => p i)) ∧
    (∀ v : EuclideanSpace ℝ (Fin T), ∑ i : Fin T, v i = 0 →
      softmaxJac (fun i => p i) (fisherRaoOp (fun i => p i) v) = v) ∧
    (∀ w : EuclideanSpace ℝ (Fin T),
      fisherRaoOp (fun i => p i) (softmaxJac (fun i => p i) w) =
        w - pMean (fun i => p i) (fun i => w i) • onesVec_a01) := by
  have hgrad_at : ∀ q : EuclideanSpace ℝ (Fin T), (∀ i, 0 < q i) →
      gradient negEntropy q = WithLp.toLp 2 (fun i => Real.log (q i) + 1) := fun q hq => by
    have hterm : ∀ k : Fin T,
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => x k * Real.log (x k))
          ((Real.log (q k) + 1) • innerSL ℝ (stdE k)) q := fun k => by
      have h1d : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log (q k) + 1) (q k) := by
        have h := (hasDerivAt_id (q k)).mul (Real.hasDerivAt_log (ne_of_gt (hq k)))
        refine h.congr_deriv ?_
        dsimp only [id]
        rw [one_mul, mul_inv_cancel₀ (hq k).ne']
      simpa only [smul_eq_mul] using h1d.comp_hasFDerivAt q (hasFDerivAt_coord k q)
    have hfd : HasFDerivAt negEntropy
        (∑ k : Fin T, (Real.log (q k) + 1) • innerSL ℝ (stdE k)) q :=
      HasFDerivAt.fun_sum fun k _ => hterm k
    have hdual : HasFDerivAt negEntropy
        (InnerProductSpace.toDual ℝ _ (WithLp.toLp 2 (fun i => Real.log (q i) + 1))) q := by
      refine hfd.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply, inner_stdE_left, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hdual).gradient
  have hev : gradient negEntropy =ᶠ[nhds p]
      fun q => WithLp.toLp 2 (fun i => Real.log (q i) + 1) := by
    have hopen : IsOpen {q : EuclideanSpace ℝ (Fin T) | ∀ i, 0 < q i} := by
      have heq : {q : EuclideanSpace ℝ (Fin T) | ∀ i, 0 < q i} =
          ⋂ i : Fin T, {q | 0 < innerSL ℝ (stdE i) q} := by
        ext q; simp only [Set.mem_setOf_eq, Set.mem_iInter, innerSL_apply_apply, inner_stdE_left]
      rw [heq]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt continuous_const (innerSL ℝ (stdE i)).continuous
    filter_upwards [hopen.mem_nhds hpos] with q hq
    exact hgrad_at q hq
  have hhess : fderiv ℝ (gradient negEntropy) p = fisherRaoOp (fun i => p i) := by
    rw [hev.fderiv_eq]
    have hcoord : ∀ i : Fin T,
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin T) => Real.log (q i) + 1)
          ((p i)⁻¹ • innerSL ℝ (stdE i)) p := fun i => by
      have h1d : HasDerivAt (fun t : ℝ => Real.log t + 1) (p i)⁻¹ (p i) := by
        simpa using (Real.hasDerivAt_log (ne_of_gt (hpos i))).add_const (1 : ℝ)
      simpa only [smul_eq_mul] using h1d.comp_hasFDerivAt p (hasFDerivAt_coord i p)
    have hfun : (fun q : EuclideanSpace ℝ (Fin T) =>
          WithLp.toLp 2 (fun i => Real.log (q i) + 1)) =
        fun q => ∑ i : Fin T, (Real.log (q i) + 1) • stdE i := by
      funext q; exact (sum_smul_stdE _).symm
    rw [hfun]
    have hfd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin T) =>
        ∑ i : Fin T, (Real.log (q i) + 1) • stdE i)
        (fisherRaoOp (fun i => p i)) p := by
      refine (HasFDerivAt.fun_sum fun i _ => (hcoord i).smul_const (stdE i)).congr_fderiv ?_
      ext v j
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_stdE_left, smul_eq_mul,
        fisherRaoOp_apply]
      have hsum_eq : (∑ i : Fin T, ((p i)⁻¹ * v i) • stdE i) =
          ∑ i : Fin T, (fisherRaoOp (fun k => p k) v i) • stdE i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [fisherRaoOp_apply, div_eq_inv_mul]
      rw [hsum_eq, sum_smul_stdE, fisherRaoOp_apply]
    exact hfd.fderiv
  refine ⟨hgrad_at p hpos, hhess, ?_, ?_⟩
  · intro v hv
    ext i
    simp only [softmaxJac_apply, fisherRaoOp_apply, pMean]
    have hcancel : ∑ k : Fin T, p k * (v k / p k) = 0 := by
      have h1 : ∑ k : Fin T, p k * (v k / p k) = ∑ k : Fin T, v k :=
        Finset.sum_congr rfl fun k _ => mul_div_cancel₀ _ (ne_of_gt (hpos k))
      rw [h1, hv]
    rw [hcancel, sub_zero, mul_div_cancel₀ _ (ne_of_gt (hpos i))]
  · intro w
    ext i
    simp only [fisherRaoOp_apply, softmaxJac_apply, PiLp.sub_apply, PiLp.smul_apply,
      onesVec_apply, smul_eq_mul, mul_one]
    exact mul_div_cancel_left₀ _ (ne_of_gt (hpos i))

/-! ### 4. Exact 3rd-Order Cumulant Tensor & Flat-Fiber Submersion (`S⁺ = 0, S⁻ = 0`) -/

/-- **A01 Theorem 4 (Exact 3rd-Order Cumulant Identity)**:
The directional derivative of the Softmax horizontal field `X_a(z) = J_{p(z)} a` along any
vector `w` pairs with `b` to give the exact third central moment `κ_3(p; a, b, w)`:
`⟪b, D(X_a)(z)[w]⟫ = ∑_i p_i (a_i - ā_p)(b_i - b̄_p)(w_i - w̄_p)`. -/
theorem softmax_horizField_deriv_eq_pCum3 {T : ℕ} (hT : 0 < T)
    (z a b w : EuclideanSpace ℝ (Fin T)) :
    inner ℝ b (fderiv ℝ (horizField softmaxEucl a) z w) =
      pCum3 (fun k => softmaxEucl z k) (fun k => a k) (fun k => b k) (fun k => w k) := by
  have hXfun : horizField softmaxEucl a = fun x => softmaxJac (fun k => softmaxEucl x k) a :=
    funext fun x => (softmax_horizField_and_ntk2 hT x a a).1
  have hpair : (fun x : EuclideanSpace ℝ (Fin T) => inner ℝ b (horizField softmaxEucl a x)) =
      fun x => ∑ i : Fin T, softmaxEucl x i * a i * b i -
        (∑ i : Fin T, softmaxEucl x i * a i) * (∑ j : Fin T, softmaxEucl x j * b j) := by
    funext x
    rw [hXfun]
    dsimp only
    rw [inner_softmaxJac_eq_pCov (softmaxEucl_sum hT x)]
    unfold pCov
    calc ∑ i : Fin T, softmaxEucl x i * (b i - pMean (fun k => softmaxEucl x k) (fun k => b k)) *
            (a i - pMean (fun k => softmaxEucl x k) (fun k => a k))
        = ∑ i : Fin T, (softmaxEucl x i * a i * b i -
            pMean (fun k => softmaxEucl x k) (fun k => a k) * (softmaxEucl x i * b i) -
            pMean (fun k => softmaxEucl x k) (fun k => b k) * (softmaxEucl x i * a i) +
            pMean (fun k => softmaxEucl x k) (fun k => a k) *
              pMean (fun k => softmaxEucl x k) (fun k => b k) * softmaxEucl x i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, softmaxEucl x i * a i * b i -
            ∑ i : Fin T, pMean (fun k => softmaxEucl x k) (fun k => a k) * (softmaxEucl x i * b i) -
            ∑ i : Fin T, pMean (fun k => softmaxEucl x k) (fun k => b k) * (softmaxEucl x i * a i) +
            ∑ i : Fin T, pMean (fun k => softmaxEucl x k) (fun k => a k) *
              pMean (fun k => softmaxEucl x k) (fun k => b k) * softmaxEucl x i := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ i : Fin T, softmaxEucl x i * a i * b i -
            (∑ i : Fin T, softmaxEucl x i * a i) * (∑ j : Fin T, softmaxEucl x j * b j) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            softmaxEucl_sum hT x]
          unfold pMean; ring
  have hXdiff : DifferentiableAt ℝ (horizField softmaxEucl a) z :=
    differentiableAt_horizField a (contDiff_softmaxEucl hT).contDiffAt
  have hlhs : HasFDerivAt (fun x => inner ℝ b (horizField softmaxEucl a x))
      ((innerSL ℝ b).comp (fderiv ℝ (horizField softmaxEucl a) z)) z :=
    (innerSL ℝ b).hasFDerivAt.comp z hXdiff.hasFDerivAt
  let p : Fin T → ℝ := fun k => softmaxEucl z k
  let dp : Fin T → EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ :=
    fun i => (innerSL ℝ (stdE i)).comp (softmaxJac p)
  have hdp : ∀ i, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin T) => softmaxEucl x i) (dp i) z :=
    hasFDerivAt_softmaxEucl_coord hT z
  have h1 : HasFDerivAt (fun x => ∑ i : Fin T, softmaxEucl x i * a i * b i)
      (∑ i : Fin T, (a i * b i) • dp i) z := by
    have heq : (fun x : EuclideanSpace ℝ (Fin T) => ∑ i : Fin T, softmaxEucl x i * a i * b i) =
        fun x => ∑ i : Fin T, (a i * b i) * softmaxEucl x i := by
      funext x; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact HasFDerivAt.fun_sum fun i _ => (hdp i).const_mul (a i * b i)
  have h2a : HasFDerivAt (fun x => ∑ i : Fin T, softmaxEucl x i * a i)
      (∑ i : Fin T, a i • dp i) z := by
    have heq : (fun x : EuclideanSpace ℝ (Fin T) => ∑ i : Fin T, softmaxEucl x i * a i) =
        fun x => ∑ i : Fin T, a i * softmaxEucl x i := by
      funext x; exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]
    exact HasFDerivAt.fun_sum fun i _ => (hdp i).const_mul (a i)
  have h2b : HasFDerivAt (fun x => ∑ j : Fin T, softmaxEucl x j * b j)
      (∑ j : Fin T, b j • dp j) z := by
    have heq : (fun x : EuclideanSpace ℝ (Fin T) => ∑ j : Fin T, softmaxEucl x j * b j) =
        fun x => ∑ j : Fin T, b j * softmaxEucl x j := by
      funext x; exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact HasFDerivAt.fun_sum fun j _ => (hdp j).const_mul (b j)
  have hrhs := h1.sub (h2a.mul h2b)
  rw [hpair] at hlhs
  have heq_fd := congrArg (fun L : EuclideanSpace ℝ (Fin T) →L[ℝ] ℝ => L w) (hlhs.unique hrhs)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    smul_eq_mul, dp, inner_stdE_left, softmaxJac_apply] at heq_fd
  rw [heq_fd]
  have hw0 : ∑ i : Fin T, p i * (w i - pMean p (fun k => w k)) = 0 := by
    calc ∑ i : Fin T, p i * (w i - pMean p (fun k => w k))
        = ∑ i : Fin T, (p i * w i - pMean p (fun k => w k) * p i) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin T, p i * w i - ∑ i : Fin T, pMean p (fun k => w k) * p i :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by
          rw [← Finset.mul_sum]
          have hp1 : ∑ i : Fin T, p i = 1 := softmaxEucl_sum hT z
          rw [hp1]
          unfold pMean; ring
  unfold pCum3
  calc ∑ i : Fin T, a i * b i * (p i * (w i - pMean p (fun k => w k))) -
        ((∑ i : Fin T, p i * a i) * ∑ j : Fin T, b j * (p j * (w j - pMean p (fun k => w k))) +
          (∑ j : Fin T, p j * b j) * ∑ i : Fin T, a i * (p i * (w i - pMean p (fun k => w k))))
      = ∑ i : Fin T, (p i * (a i - pMean p (fun k => a k)) * (b i - pMean p (fun k => b k)) *
          (w i - pMean p (fun k => w k))) -
        pMean p (fun k => a k) * pMean p (fun k => b k) *
          ∑ i : Fin T, p i * (w i - pMean p (fun k => w k)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [pMean]; ring
    _ = ∑ i : Fin T, p i * (a i - pMean p (fun k => a k)) * (b i - pMean p (fun k => b k)) *
          (w i - pMean p (fun k => w k)) := by
        rw [hw0, mul_zero, sub_zero]

/-- **A01 Theorem 5 (Standalone Softmax is a Flat-Fiber Submersion)**:
For standalone `softmaxEucl`, `S_z(a, b) = 0`, `S_z⁺(a, b) = 0`, and `S_z⁻(a, b) = 0` identically!
(The translation gauge fiber `span{1}` is totally flat; Attention holonomy therefore arises solely
from coupling Softmax's horizontal skewness `κ_3` with upstream parameter fibers.) -/
theorem softmax_vertCoupling_eq_zero {T : ℕ} (hT : 0 < T)
    (z a b : EuclideanSpace ℝ (Fin T)) :
    vertCoupling softmaxEucl z a b = 0 ∧
    vertCouplingPlus softmaxEucl z a b = 0 ∧
    vertCouplingMinus softmaxEucl z a b = 0 := by
  have hS : ∀ u v : EuclideanSpace ℝ (Fin T), vertCoupling softmaxEucl z u v = 0 := fun u v => by
    have hmem : vertCoupling softmaxEucl z u v ∈ vertSpace softmaxEucl z :=
      vertProj_mem_vertSpace softmaxEucl z _
    rcases (softmax_vertSpace_eq_span_ones hT z _).mp hmem with ⟨c, hc⟩
    have hpair : inner ℝ onesVec_a01 (vertCoupling softmaxEucl z u v) = 0 := by
      have h1mem : onesVec_a01 ∈ vertSpace softmaxEucl z :=
        (softmax_vertSpace_eq_span_ones hT z onesVec_a01).mpr ⟨1, by simp⟩
      rw [vertCoupling, inner_vertProj_of_mem softmaxEucl z h1mem, rawCoupling,
        softmax_horizField_deriv_eq_pCum3 hT z u onesVec_a01 (horizField softmaxEucl v z)]
      unfold pCum3
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1m : pMean (fun k => softmaxEucl z k) (fun k => onesVec_a01 k) = 1 := by
        unfold pMean; simp only [onesVec_apply, mul_one]; exact softmaxEucl_sum hT z
      dsimp only
      rw [h1m, onesVec_apply, sub_self, mul_zero, zero_mul]
    rw [hc, inner_smul_right] at hpair
    have hnorm : inner ℝ (onesVec_a01 (T := T)) onesVec_a01 = (T : ℝ) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, onesVec_apply, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hnorm] at hpair
    have hc0 : c = 0 := (mul_eq_zero.mp hpair).resolve_right (ne_of_gt (Nat.cast_pos.mpr hT))
    rw [hc, hc0, zero_smul]
  refine ⟨hS a b, ?_, ?_⟩
  · unfold vertCouplingPlus; rw [hS a b, hS b a, add_zero, smul_zero]
  · unfold vertCouplingMinus; rw [hS a b, hS b a, sub_zero, smul_zero]

/-! ### 5. Attention Entropy Collapse vs. QK-Norm Temperature Lock Theorem -/

/-- **A01 Theorem 6 (Exponential Attention Collapse Under Large Logit Margin)**:
If a dominant logit `z i₀` exceeds every other logit by at least `Δ`, then every off-peak weight
is `≤ exp(-Δ)`, total off-peak mass is `≤ (T - 1) exp(-Δ)`, and the Softmax Jacobian trace
collapses exponentially: `tr(J_p) = 1 - ∑ p_k² ≤ 2 (T - 1) exp(-Δ)`. -/
theorem softmax_collapse_exponential_bound {T : ℕ} (hT : 0 < T)
    (z : Fin T → ℝ) (i₀ : Fin T) (Δ : ℝ)
    (hgap : ∀ j : Fin T, j ≠ i₀ → Δ ≤ z i₀ - z j) :
    (∀ j : Fin T, j ≠ i₀ → softmaxVec z j ≤ Real.exp (-Δ)) ∧
    (1 - softmaxVec z i₀ ≤ ((T : ℝ) - 1) * Real.exp (-Δ)) ∧
    (1 - ∑ k : Fin T, softmaxVec z k ^ 2 ≤ 2 * ((T : ℝ) - 1) * Real.exp (-Δ)) := by
  have hDpos : 0 < ∑ k : Fin T, Real.exp (z k) := softmaxVec_denom_pos hT z
  have hoff : ∀ j : Fin T, j ≠ i₀ → softmaxVec z j ≤ Real.exp (-Δ) := fun j hj => by
    unfold softmaxVec
    have hDge : Real.exp (z i₀) ≤ ∑ k : Fin T, Real.exp (z k) :=
      Finset.single_le_sum (fun k _ => (Real.exp_pos (z k)).le) (Finset.mem_univ i₀)
    have h1 : Real.exp (z j) / ∑ k : Fin T, Real.exp (z k) ≤ Real.exp (z j) / Real.exp (z i₀) :=
      div_le_div_of_nonneg_left (Real.exp_pos (z j)).le (Real.exp_pos (z i₀)) hDge
    have h2 : Real.exp (z j) / Real.exp (z i₀) = Real.exp (-(z i₀ - z j)) := by
      rw [← Real.exp_sub]; congr 1; ring
    have h3 : Real.exp (-(z i₀ - z j)) ≤ Real.exp (-Δ) :=
      Real.exp_le_exp.mpr (by linarith [hgap j hj])
    linarith
  have hmass : 1 - softmaxVec z i₀ ≤ ((T : ℝ) - 1) * Real.exp (-Δ) := by
    have hsplit : ∑ k : Fin T, softmaxVec z k =
        softmaxVec z i₀ + ∑ k ∈ Finset.univ.erase i₀, softmaxVec z k := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hsum1 := softmaxVec_sum hT z
    have hsub : 1 - softmaxVec z i₀ = ∑ k ∈ Finset.univ.erase i₀, softmaxVec z k := by linarith
    rw [hsub]
    calc ∑ k ∈ Finset.univ.erase i₀, softmaxVec z k
        ≤ ∑ _k ∈ Finset.univ.erase i₀, Real.exp (-Δ) :=
          Finset.sum_le_sum fun k hk => hoff k (Finset.mem_erase.mp hk).1
      _ = ((Finset.univ.erase i₀).card : ℝ) * Real.exp (-Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((T : ℝ) - 1) * Real.exp (-Δ) := by
          have hcard : (Finset.univ.erase i₀).card = T - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          rw [hcard, Nat.cast_sub (Nat.succ_le_of_lt hT), Nat.cast_one]
  have htr : 1 - ∑ k : Fin T, softmaxVec z k ^ 2 ≤ 2 * ((T : ℝ) - 1) * Real.exp (-Δ) := by
    have hsq_ge : softmaxVec z i₀ ^ 2 ≤ ∑ k : Fin T, softmaxVec z k ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i₀)
    have hp_le : softmaxVec z i₀ ≤ 1 := softmaxVec_le_one hT z i₀
    have hp_pos : 0 ≤ softmaxVec z i₀ := (softmaxVec_pos hT z i₀).le
    have h1 : 1 - softmaxVec z i₀ ^ 2 = (1 - softmaxVec z i₀) * (1 + softmaxVec z i₀) := by ring
    have h2 : (1 - softmaxVec z i₀) * (1 + softmaxVec z i₀) ≤ 2 * (1 - softmaxVec z i₀) := by
      nlinarith
    linarith
  exact ⟨hoff, hmass, htr⟩

/-- **A01 Theorem 7 (QK-Norm Temperature Lock Theorem)**:
For any Attention logits `z_j = ⟪q, K_j⟫ / τ` (`τ > 0`, `T ≥ 2`) with bounded query/key norms
`‖q‖ ≤ R_q`, `‖K_j‖ ≤ R_k` (e.g., QK-Norm where `‖q‖ = ‖K_j‖ = √d`), let
`m = (1 + (T - 1) exp(2 R_q R_k / τ))⁻¹ > 0`. Then:
1. Every attention weight is strictly bounded away from `0`: `p_j ≥ m > 0`;
2. The Softmax Jacobian cannot collapse: `tr(J_p) = 1 - ∑ p_k² ≥ (T - 1) m > 0`;
3. Shannon attention entropy cannot collapse: `H(p) ≥ (T - 1) m > 0`! -/
theorem qknorm_temperature_lock_theorem {T d : ℕ} (hT : 2 ≤ T)
    (q : EuclideanSpace ℝ (Fin d)) (K : Fin T → EuclideanSpace ℝ (Fin d))
    {τ R_q R_k : ℝ} (hτ : 0 < τ) (hRq : 0 ≤ R_q)
    (hq : ‖q‖ ≤ R_q) (hK : ∀ j, ‖K j‖ ≤ R_k) :
    let z : Fin T → ℝ := fun j => inner ℝ q (K j) / τ
    let p : Fin T → ℝ := softmaxVec z
    let m : ℝ := (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹
    0 < m ∧
    (∀ j : Fin T, m ≤ p j) ∧
    (((T : ℝ) - 1) * m ≤ 1 - ∑ k : Fin T, p k ^ 2) ∧
    (((T : ℝ) - 1) * m ≤ shannonEntropy p) := by
  intro z p m
  have hTpos : 0 < T := by omega
  have hTm1 : (1 : ℝ) ≤ (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := Nat.ofNat_le_cast.mpr hT
    linarith
  have hden_pos : 0 < 1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ) := by
    have := mul_pos (by linarith : (0 : ℝ) < (T : ℝ) - 1) (Real.exp_pos (2 * R_q * R_k / τ))
    linarith
  have hm_pos : 0 < m := inv_pos.mpr hden_pos
  have hz_abs : ∀ j : Fin T, |z j| ≤ R_q * R_k / τ := fun j => by
    dsimp only [z]
    rw [abs_div, abs_of_pos hτ]
    refine div_le_div_of_nonneg_right ?_ hτ.le
    calc |inner ℝ q (K j)| ≤ ‖q‖ * ‖K j‖ := abs_real_inner_le_norm q (K j)
      _ ≤ R_q * R_k := mul_le_mul hq (hK j) (norm_nonneg _) hRq
  have hfloor : ∀ j : Fin T, m ≤ p j := fun j => by
    dsimp only [p, softmaxVec, m]
    have hnum_pos : 0 < Real.exp (z j) := Real.exp_pos (z j)
    have hDpos : 0 < ∑ i : Fin T, Real.exp (z i) := softmaxVec_denom_pos hTpos z
    have hratio : (∑ i : Fin T, Real.exp (z i)) / Real.exp (z j) ≤
        1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ) := by
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), div_self hnum_pos.ne']
      gcongr
      calc ∑ i ∈ Finset.univ.erase j, Real.exp (z i) / Real.exp (z j)
          ≤ ∑ _i ∈ Finset.univ.erase j, Real.exp (2 * R_q * R_k / τ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← Real.exp_sub]
            refine Real.exp_le_exp.mpr ?_
            have hi := (abs_le.mp (hz_abs i)).2
            have hj := (abs_le.mp (hz_abs j)).1
            have h2 : R_q * R_k / τ + R_q * R_k / τ = 2 * R_q * R_k / τ := by ring
            linarith
        _ = ((Finset.univ.erase j).card : ℝ) * Real.exp (2 * R_q * R_k / τ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ) := by
            have hcard : (Finset.univ.erase j).card = T - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            rw [hcard, Nat.cast_sub (Nat.succ_le_of_lt hTpos), Nat.cast_one]
    have hinv : (1 + ((T : ℝ) - 1) * Real.exp (2 * R_q * R_k / τ))⁻¹ ≤
        ((∑ i : Fin T, Real.exp (z i)) / Real.exp (z j))⁻¹ :=
      inv_anti₀ (div_pos hDpos hnum_pos) hratio
    simpa only [inv_div] using hinv
  have hupper : ∀ k : Fin T, p k ≤ 1 - ((T : ℝ) - 1) * m := fun k => by
    have hsplit : ∑ i : Fin T, p i = p k + ∑ i ∈ Finset.univ.erase k, p i := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hsum1 := softmaxVec_sum hTpos z
    have hrest : ((T : ℝ) - 1) * m ≤ ∑ i ∈ Finset.univ.erase k, p i := by
      calc ((T : ℝ) - 1) * m
          = ((Finset.univ.erase k).card : ℝ) * m := by
            have hcard : (Finset.univ.erase k).card = T - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
            rw [hcard, Nat.cast_sub (Nat.succ_le_of_lt hTpos), Nat.cast_one]
        _ = ∑ _i ∈ Finset.univ.erase k, m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.erase k, p i := Finset.sum_le_sum fun i _ => hfloor i
    linarith
  have htr : ((T : ℝ) - 1) * m ≤ 1 - ∑ k : Fin T, p k ^ 2 := by
    have hsq_le : ∑ k : Fin T, p k ^ 2 ≤ 1 - ((T : ℝ) - 1) * m := by
      calc ∑ k : Fin T, p k ^ 2
          = ∑ k : Fin T, p k * p k := Finset.sum_congr rfl fun k _ => sq (p k)
        _ ≤ ∑ k : Fin T, (1 - ((T : ℝ) - 1) * m) * p k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hupper k)
              (softmaxVec_pos hTpos z k).le
        _ = (1 - ((T : ℝ) - 1) * m) * ∑ k : Fin T, p k := (Finset.mul_sum _ _ _).symm
        _ = 1 - ((T : ℝ) - 1) * m := by rw [softmaxVec_sum hTpos z, mul_one]
    linarith
  have hent : ((T : ℝ) - 1) * m ≤ shannonEntropy p := by
    unfold shannonEntropy
    rw [← Finset.sum_neg_distrib]
    calc ((T : ℝ) - 1) * m
        = ((T : ℝ) - 1) * m * ∑ k : Fin T, p k := by rw [softmaxVec_sum hTpos z, mul_one]
      _ = ∑ k : Fin T, ((T : ℝ) - 1) * m * p k := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin T, -(p k * Real.log (p k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hpk : 0 < p k := softmaxVec_pos hTpos z k
          have hlog : Real.log (p k) ≤ -(((T : ℝ) - 1) * m) := by
            have h1 := Real.log_le_sub_one_of_pos hpk
            linarith [hupper k]
          nlinarith
  exact ⟨hm_pos, hfloor, htr, hent⟩

/-! ### 6. Concrete Finite-Dimensional Witnesses (`T = 2`) -/

/-- **A01 Concrete Witnesses**:
1. Uniform 2-token Softmax (`z = 0`): `p = (1/2, 1/2)`, `tr(J_p) = 1/2`, zero skewness
   `κ_3(e₀, e₀, e₀) = 0`, and `H(p) = log 2`;
2. Skewed 2-token Softmax (`z = (log 3, 0)`): `p = (3/4, 1/4)`, `tr(J_p) = 3/8`, strictly nonzero
   skewness `κ_3(e₀, e₀, e₀) = -3/32 ≠ 0`;
3. `T = 2` QK-Norm non-collapse witness (`R_q = R_k = τ = 1`): strict positive floor
   `(1 + exp 2)⁻¹` on weights, Jacobian trace, and Shannon entropy. -/
theorem softmax_a01_witnesses :
    let z0 : EuclideanSpace ℝ (Fin 2) := 0
    let z1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.log 3, 0]
    let p0 : Fin 2 → ℝ := fun k => softmaxEucl z0 k
    let p1 : Fin 2 → ℝ := fun k => softmaxEucl z1 k
    (p0 0 = 1 / 2 ∧ p0 1 = 1 / 2 ∧
      ∑ i : Fin 2, softmaxJac p0 (stdE i) i = 1 / 2 ∧
      pCum3 p0 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = 0 ∧
      shannonEntropy p0 = Real.log 2) ∧
    (p1 0 = 3 / 4 ∧ p1 1 = 1 / 4 ∧
      ∑ i : Fin 2, softmaxJac p1 (stdE i) i = 3 / 8 ∧
      pCum3 p1 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = -3 / 32) ∧
    (let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
     let K : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
       ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
     let pK := softmaxVec (fun j : Fin 2 => inner ℝ q (K j) / 1)
     (1 + Real.exp 2)⁻¹ ≤ pK 0 ∧ (1 + Real.exp 2)⁻¹ ≤ pK 1 ∧
     (1 + Real.exp 2)⁻¹ ≤ 1 - ∑ k : Fin 2, pK k ^ 2 ∧
     (1 + Real.exp 2)⁻¹ ≤ shannonEntropy pK) := by
  intro z0 z1 p0 p1
  have hp0_0 : p0 0 = 1 / 2 := by
    dsimp only [p0, softmaxEucl_apply, softmaxVec, z0]
    rw [Fin.sum_univ_two]; norm_num
  have hp0_1 : p0 1 = 1 / 2 := by
    dsimp only [p0, softmaxEucl_apply, softmaxVec, z0]
    rw [Fin.sum_univ_two]; norm_num
  have htr0 : ∑ i : Fin 2, softmaxJac p0 (stdE i) i = 1 / 2 := by
    have h := (softmaxJac_trace_and_frob_bounds (by norm_num : 0 < 2) (p := p0)
      (fun i => (softmaxVec_pos (by norm_num) (fun k => z0 k) i).le)
      (softmaxEucl_sum (by norm_num) z0)).1
    rw [h, Fin.sum_univ_two, hp0_0, hp0_1]; norm_num
  have hcum0 : pCum3 p0 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = 0 := by
    unfold pCum3 pMean
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0_0, hp0_1]
    simp [stdE]; norm_num
  have hent0 : shannonEntropy p0 = Real.log 2 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_two, hp0_0, hp0_1]
    have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    rw [hlog]; ring
  have hp1_0 : p1 0 = 3 / 4 := by
    dsimp only [p1, softmaxEucl_apply, softmaxVec, z1]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_zero]
    norm_num
  have hp1_1 : p1 1 = 1 / 4 := by
    dsimp only [p1, softmaxEucl_apply, softmaxVec, z1]
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_zero]
    norm_num
  have htr1 : ∑ i : Fin 2, softmaxJac p1 (stdE i) i = 3 / 8 := by
    have h := (softmaxJac_trace_and_frob_bounds (by norm_num : 0 < 2) (p := p1)
      (fun i => (softmaxVec_pos (by norm_num) (fun k => z1 k) i).le)
      (softmaxEucl_sum (by norm_num) z1)).1
    rw [h, Fin.sum_univ_two, hp1_0, hp1_1]; norm_num
  have hcum1 : pCum3 p1 (fun k => stdE 0 k) (fun k => stdE 0 k) (fun k => stdE 0 k) = -3 / 32 := by
    unfold pCum3 pMean
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp1_0, hp1_1]
    simp [stdE]; norm_num
  refine ⟨⟨hp0_0, hp0_1, htr0, hcum0, hent0⟩, ⟨hp1_0, hp1_1, htr1, hcum1⟩, ?_⟩
  intro q K pK
  have hq : ‖q‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [q]
  have hK : ∀ j : Fin 2, ‖K j‖ ≤ 1 := fun j => by
    fin_cases j <;> rw [EuclideanSpace.norm_eq] <;> simp [K]
  have hlock := qknorm_temperature_lock_theorem (T := 2) (d := 1) (le_refl 2) q K
    (τ := 1) (R_q := 1) (R_k := 1) (by norm_num) (by norm_num) hq hK
  have hm_eq : (1 + (((2 : ℕ) : ℝ) - 1) * Real.exp (2 * 1 * 1 / 1))⁻¹ = (1 + Real.exp 2)⁻¹ := by
    norm_num
  have hm_mul : (((2 : ℕ) : ℝ) - 1) * (1 + (((2 : ℕ) : ℝ) - 1) * Real.exp (2 * 1 * 1 / 1))⁻¹ =
      (1 + Real.exp 2)⁻¹ := by
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hm_eq] using hlock.2.1 0
  · simpa only [hm_eq] using hlock.2.1 1
  · simpa only [hm_mul] using hlock.2.2.1
  · simpa only [hm_mul] using hlock.2.2.2

end TheoryLab.NNSubRiemannian
