import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.C06MirrorHessian

/-!
# E01: 2-Layer Nonlinear Network — Activation Curvature `σ''` & Holonomy

Formalizes Tier-2 exploration **E01** from `topics/01_nn_subriemannian/CONJECTURES.md` for
a width-`m`, input-dimension-`d`, `N`-sample 2-layer nonlinear network:
`Φ(a, W)_α = ∑ j : Fin m, a_j * σ(⟪w_j, x_α⟫)`.

1. Explicit parameter-space representation `TwoLayerParam m d = EuclideanSpace ℝ (Fin m ⊕ (Fin m × Fin d))`
   with activation functional `actS`, first-order feature vector `featG`, and curvature matrix
   `curvH` (proportional to `σ''`).
2. Exact smoothness (`twoLayer_contDiffAt`), horizontal gradient field (`twoLayer_horizField_eq`),
   and second-order coupling (`twoLayer_rawCoupling_eq`, `twoLayer_rawCouplingPlus_eq`,
   `twoLayer_rawCouplingMinus_eq`), proving in particular that the unprojected skew coupling
   vanishes identically on all readout coordinates `a_j` (`twoLayer_rawCouplingMinus_a_eq_zero`).
3. **Single-neuron curvature isolation (`oneNeuron_inner_vertCouplingMinus_eq_curv`)**:
   for `m = 1` and `a₀ ≠ 0`, the `σ`–`σ'` cross term cancels identically against every vertical
   vector `v ∈ V_θ`, so 100% of `S_θ⁻` originates from `σ''`.
4. **Zero-curvature vanishing theorem (`oneNeuron_vertCouplingMinus_eq_zero_of_zero_curv`)**:
   for `m = 1`, `a₀ ≠ 0`, arbitrary `d, N`, arbitrary dataset `X`, and any `σ` that is `C²` at the
   sample pre-activations with `σ''(z_α) = 0` for all `α` (linear, affine, ReLU / Leaky ReLU in
   smooth regions), `S_θ⁻(u, v) = 0` identically (hence `P_V[X_u, X_v] = 0` and `⟨S⁺, S⁻⟩ = 0`).
5. **Dead-readout necessity counterexample (`zero_readout_linear_holonomy_counterexample`)**:
   at `a₀ = 0`, even linear `σ = id` has `S⁺(e₀, e₁) = S⁻(e₀, e₁) = (0, (1/2, 0))` and
   `⟨S⁺, S⁻⟩ = 1/4 ≠ 0`, proving `a₀ ≠ 0` is necessary.
6. **Curvature-induced holonomy family (`quadAct_holonomy_family`)**:
   for `σ_c(z) = z + (c / 2) z²` on `m = 1, d = 2, N = 2`, `X = [(1, 0), (1, 1)]`,
   `θ₀ = (1, (0, 1))`, proves the exact closed-form pairing
   `⟨S⁺(e₀, e₁), S⁻(e₀, e₁)⟩ = ((c/2)(1+c/2)((1+c)² - (c/2)(1+c/2))) / ((1+c)² + (1+c/2)²)`,
   which is `0` at `c = 0`, strictly positive for all `c > 0`, and equals `14/13` at `c = 2`
   (infinitesimal NTK holonomy shift `-56/13`).
-/

open scoped BigOperators

namespace TheoryLab.NNSubRiemannian

/-- Parameter space for a width-`m`, input-dim-`d` 2-layer network: `θ = (a, W)`. -/
abbrev TwoLayerParam (m d : ℕ) := EuclideanSpace ℝ (Fin m ⊕ (Fin m × Fin d))

/-- Coordinate projection `θ ↦ θ i` as a continuous linear map. -/
noncomputable def coordCLM {ι : Type*} [Fintype ι] (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

@[simp]
lemma coordCLM_apply {ι : Type*} [Fintype ι] (i : ι) (θ : EuclideanSpace ℝ ι) :
    coordCLM i θ = θ i := rfl

/-- Standard unit basis vector `e_i` of `EuclideanSpace ℝ ι`. -/
def basisVec {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j => if j = i then (1 : ℝ) else 0

lemma inner_basisVec_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (x : EuclideanSpace ℝ ι) :
    inner ℝ (basisVec i) x = x i := by
  simp [basisVec, PiLp.inner_apply, RCLike.inner_apply]

lemma sum_smul_basisVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    ∑ i : ι, x i • basisVec i = x := by
  ext j; simp [basisVec]

/-- Pre-activation linear functional `θ ↦ ⟪w_j, x_α⟫`. -/
noncomputable def preActCLM {m d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (α : Fin N) : TwoLayerParam m d →L[ℝ] ℝ :=
  ∑ k : Fin d, X α k • coordCLM (Sum.inr (j, k))

lemma preActCLM_apply {m d N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin d))
    (j : Fin m) (α : Fin N) (θ : TwoLayerParam m d) :
    preActCLM X j α θ = ∑ k : Fin d, θ (Sum.inr (j, k)) * X α k := by
  simp only [preActCLM, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    coordCLM_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- 2-layer nonlinear network realization map `Φ(a, W)_α = ∑ j, a_j * σ(⟪w_j, x_α⟫)`. -/
noncomputable def twoLayerNet {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (θ : TwoLayerParam m d) :
    EuclideanSpace ℝ (Fin N) :=
  ∑ α : Fin N, (∑ j : Fin m, θ (Sum.inl j) * σ (preActCLM X j α θ)) • stdE α

lemma twoLayerNet_apply {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (θ : TwoLayerParam m d) (α : Fin N) :
    twoLayerNet σ X θ α = ∑ j : Fin m, θ (Sum.inl j) * σ (preActCLM X j α θ) := by
  have h := inner_stdE_left α (twoLayerNet σ X θ)
  rw [← h, twoLayerNet, inner_sum]
  simp only [inner_smul_right, inner_stdE_left]
  rw [Finset.sum_eq_single α]
  · simp [stdE]
  · intro β _ hβ; simp [stdE, hβ.symm]
  · intro hα; exact (hα (Finset.mem_univ α)).elim

/-- Activation functional `s_j(u) = ∑ α, u_α * σ(z_{jα})`. -/
noncomputable def actS {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (θ : TwoLayerParam m d)
    (u : EuclideanSpace ℝ (Fin N)) (j : Fin m) : ℝ :=
  ∑ α : Fin N, u α * σ (preActCLM X j α θ)

/-- First-order feature vector `g_j(u)_k = ∑ α, u_α * σ'(z_{jα}) * x_{αk}`. -/
noncomputable def featG {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (θ : TwoLayerParam m d)
    (u : EuclideanSpace ℝ (Fin N)) (j : Fin m) (k : Fin d) : ℝ :=
  ∑ α : Fin N, u α * deriv σ (preActCLM X j α θ) * X α k

/-- Activation-curvature matrix `H_j(u)_{k k'} = ∑ α, u_α * σ''(z_{jα}) * x_{αk} * x_{αk'}`. -/
noncomputable def curvH {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) (θ : TwoLayerParam m d)
    (u : EuclideanSpace ℝ (Fin N)) (j : Fin m) (k k' : Fin d) : ℝ :=
  ∑ α : Fin N, u α * deriv (deriv σ) (preActCLM X j α θ) * X α k * X α k'

/-- Construct a parameter vector from readout entries `va` and input-weight entries `vw`. -/
def twoLayerVec {m d : ℕ} (va : Fin m → ℝ) (vw : Fin m → Fin d → ℝ) : TwoLayerParam m d :=
  WithLp.toLp 2 fun
    | Sum.inl j => va j
    | Sum.inr (j, k) => vw j k

@[simp]
lemma twoLayerVec_inl {m d : ℕ} (va : Fin m → ℝ) (vw : Fin m → Fin d → ℝ) (j : Fin m) :
    twoLayerVec va vw (Sum.inl j) = va j := rfl

@[simp]
lemma twoLayerVec_inr {m d : ℕ} (va : Fin m → ℝ) (vw : Fin m → Fin d → ℝ)
    (j : Fin m) (k : Fin d) :
    twoLayerVec va vw (Sum.inr (j, k)) = vw j k := rfl

private lemma contDiffAt_finset_sum {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {s : Finset ι} {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contDiffAt_const
  | @insert a s ha ih =>
      have hfun : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasFDerivAt_finset_sum {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Finset ι} {f : ι → E → F} {f' : ι → E →L[ℝ] F} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hasFDerivAt_const (0 : F) x
  | @insert a s ha ih =>
      have hfun : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        funext y; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_deriv_of_contDiffAt2 {σ : ℝ → ℝ} {z : ℝ}
    (hσ : ContDiffAt ℝ 2 σ z) : DifferentiableAt ℝ (deriv σ) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ σ) z :=
    (hσ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp z hfd

/-- `twoLayerNet σ X` is locally `C^n` whenever `σ` is `C^n` at all sample pre-activations. -/
theorem twoLayer_contDiffAt {m d N : ℕ} {n : WithTop ℕ∞} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ n σ (preActCLM X j α θ)) :
    ContDiffAt ℝ n (twoLayerNet σ X) θ := by
  unfold twoLayerNet
  refine contDiffAt_finset_sum fun α _ => ?_
  refine (contDiffAt_finset_sum fun j _ => ?_).smul contDiffAt_const
  exact (coordCLM (Sum.inl j)).contDiff.contDiffAt.mul
    ((hσ j α).comp θ (preActCLM X j α).contDiff.contDiffAt)

/-- Explicit Fréchet derivative of `scalarFun (twoLayerNet σ X) u` at `θ`. -/
lemma hasFDerivAt_twoLayer_scalarFun {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (u : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (scalarFun (twoLayerNet σ X) u)
      (∑ α : Fin N, u α • ∑ j : Fin m,
        (θ (Sum.inl j) • (deriv σ (preActCLM X j α θ) • preActCLM X j α) +
          σ (preActCLM X j α θ) • coordCLM (Sum.inl j))) θ := by
  have hfun : scalarFun (twoLayerNet σ X) u =
      fun x => ∑ α : Fin N, u α * ∑ j : Fin m, coordCLM (Sum.inl j) x * σ (preActCLM X j α x) := by
    funext x
    simp only [scalarFun, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, twoLayerNet_apply,
      coordCLM_apply]
    exact Finset.sum_congr rfl fun α _ => mul_comm _ _
  rw [hfun]
  refine hasFDerivAt_finset_sum fun α _ => ?_
  have hinner : HasFDerivAt
      (fun x => ∑ j : Fin m, coordCLM (Sum.inl j) x * σ (preActCLM X j α x))
      (∑ j : Fin m,
        (θ (Sum.inl j) • (deriv σ (preActCLM X j α θ) • preActCLM X j α) +
          σ (preActCLM X j α θ) • coordCLM (Sum.inl j))) θ := by
    refine hasFDerivAt_finset_sum fun j _ => ?_
    have hcomp := (hσ j α).hasDerivAt.comp_hasFDerivAt θ (preActCLM X j α).hasFDerivAt
    exact (coordCLM (ι := Fin m ⊕ (Fin m × Fin d)) (Sum.inl j)).hasFDerivAt.mul hcomp
  exact hinner.const_mul (u α)

/-- **E01 Horizontal Gradient Field**:
`X_u(θ)_{a_j} = s_j(u)` and `X_u(θ)_{w_{jk}} = a_j * g_j(u)_k`. -/
theorem twoLayer_horizField_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ))
    (u : EuclideanSpace ℝ (Fin N)) :
    horizField (twoLayerNet σ X) u θ =
      twoLayerVec (fun j => actS σ X θ u j)
        (fun j k => θ (Sum.inl j) * featG σ X θ u j k) := by
  have hfd := hasFDerivAt_twoLayer_scalarFun σ X hσ u
  have hgrad : HasGradientAt (scalarFun (twoLayerNet σ X) u)
      (horizField (twoLayerNet σ X) u θ) θ :=
    hfd.differentiableAt.hasGradientAt
  have hfd_grad := hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hL_eq : InnerProductSpace.toDual ℝ (TwoLayerParam m d) (horizField (twoLayerNet σ X) u θ) =
      ∑ α : Fin N, u α • ∑ j : Fin m,
        (θ (Sum.inl j) • (deriv σ (preActCLM X j α θ) • preActCLM X j α) +
          σ (preActCLM X j α θ) • coordCLM (Sum.inl j)) :=
    hfd_grad.unique hfd
  ext idx
  have hev := congrArg (fun L : TwoLayerParam m d →L[ℝ] ℝ => L (basisVec idx)) hL_eq
  dsimp only at hev
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_basisVec_left] at hev
  rw [hev]
  cases idx with
  | inl j0 =>
      simp only [twoLayerVec_inl, actS, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, coordCLM_apply,
        smul_eq_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      have hpre : ∀ j, preActCLM X j α (basisVec (Sum.inl j0)) = 0 := by
        intro j; rw [preActCLM_apply]; simp [basisVec]
      simp_rw [hpre, mul_zero, zero_add]
      rw [Finset.sum_eq_single j0]
      · simp [basisVec]
      · intro j _ hj; simp [basisVec, hj]
      · intro hj; exact (hj (Finset.mem_univ j0)).elim
  | inr jk =>
      rcases jk with ⟨j0, k0⟩
      simp only [twoLayerVec_inr, featG, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, coordCLM_apply,
        smul_eq_mul]
      have hpre : ∀ j α, preActCLM X j α (basisVec (Sum.inr (j0, k0))) =
          if j = j0 then X α k0 else 0 := by
        intro j α; rw [preActCLM_apply]
        by_cases hj : j = j0
        · subst hj; simp [basisVec]
        · simp [basisVec, hj]
      have ha : ∀ j, (basisVec (Sum.inr (j0, k0)) : TwoLayerParam m d) (Sum.inl j) = (0 : ℝ) := by
        intro j; simp [basisVec]
      simp only [hpre, ha, mul_zero, add_zero, mul_ite, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring

/-- **E01 Raw Second-Order Coupling `(∇² h_u) X_v`** (block-diagonal across neurons `j`). -/
theorem twoLayer_rawCoupling_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    rawCoupling (twoLayerNet σ X) θ u v =
      twoLayerVec
        (fun j => θ (Sum.inl j) * ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k)
        (fun j k => actS σ X θ v j * featG σ X θ u j k +
          θ (Sum.inl j) ^ 2 * ∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k') := by
  have hev_diff : ∀ᶠ x in nhds θ, ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α x) := by
    refine Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun α => ?_
    have hcont : Filter.Tendsto (preActCLM X j α) (nhds θ) (nhds (preActCLM X j α θ)) :=
      (preActCLM X j α).continuous.continuousAt.tendsto
    exact hcont.eventually (((hσ j α).eventually (by norm_num)).mono fun z hz =>
      hz.differentiableAt (by norm_num))
  have hev_X : horizField (twoLayerNet σ X) u =ᶠ[nhds θ]
      fun x =>
        (∑ j : Fin m, actS σ X x u j • basisVec (Sum.inl j)) +
        (∑ j : Fin m, ∑ k : Fin d, (coordCLM (Sum.inl j) x * featG σ X x u j k) •
          basisVec (Sum.inr (j, k))) := by
    filter_upwards [hev_diff] with x hx
    rw [twoLayer_horizField_eq σ X hx u]
    have h := (sum_smul_basisVec
      (twoLayerVec (fun j => actS σ X x u j) (fun j k => x (Sum.inl j) * featG σ X x u j k))).symm
    rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hσ_diff : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ) :=
    fun j α => (hσ j α).differentiableAt (by norm_num)
  have hσ'_diff : ∀ j α, DifferentiableAt ℝ (deriv σ) (preActCLM X j α θ) :=
    fun j α => differentiableAt_deriv_of_contDiffAt2 (hσ j α)
  have hS_fd : ∀ j : Fin m, HasFDerivAt (fun x => actS σ X x u j)
      (∑ α : Fin N, u α • (deriv σ (preActCLM X j α θ) • preActCLM X j α)) θ := by
    intro j
    exact hasFDerivAt_finset_sum fun α _ =>
      ((hσ_diff j α).hasDerivAt.comp_hasFDerivAt θ (preActCLM X j α).hasFDerivAt).const_mul (u α)
  have hG_fd : ∀ (j : Fin m) (k : Fin d), HasFDerivAt (fun x => featG σ X x u j k)
      (∑ α : Fin N, (u α * X α k) •
        (deriv (deriv σ) (preActCLM X j α θ) • preActCLM X j α)) θ := by
    intro j k
    have hfun : (fun x => featG σ X x u j k) =
        fun x => ∑ α : Fin N, (u α * X α k) * deriv σ (preActCLM X j α x) := by
      funext x; refine Finset.sum_congr rfl fun α _ => by ring
    rw [hfun]
    exact hasFDerivAt_finset_sum fun α _ =>
      ((hσ'_diff j α).hasDerivAt.comp_hasFDerivAt θ (preActCLM X j α).hasFDerivAt).const_mul
        (u α * X α k)
  let L1 : TwoLayerParam m d →L[ℝ] TwoLayerParam m d :=
    ∑ j : Fin m, (∑ α : Fin N, u α • (deriv σ (preActCLM X j α θ) • preActCLM X j α)).smulRight
      (basisVec (Sum.inl j))
  let L2 : TwoLayerParam m d →L[ℝ] TwoLayerParam m d :=
    ∑ j : Fin m, ∑ k : Fin d,
      (θ (Sum.inl j) • (∑ α : Fin N, (u α * X α k) •
          (deriv (deriv σ) (preActCLM X j α θ) • preActCLM X j α)) +
        featG σ X θ u j k • coordCLM (Sum.inl j)).smulRight
      (basisVec (Sum.inr (j, k)))
  have hfd_rhs : HasFDerivAt
      (fun x =>
        (∑ j : Fin m, actS σ X x u j • basisVec (Sum.inl j)) +
        (∑ j : Fin m, ∑ k : Fin d, (coordCLM (Sum.inl j) x * featG σ X x u j k) •
          basisVec (Sum.inr (j, k))))
      (L1 + L2) θ := by
    refine (hasFDerivAt_finset_sum fun j _ => (hS_fd j).smul_const _).add ?_
    refine hasFDerivAt_finset_sum fun j _ => hasFDerivAt_finset_sum fun k _ => ?_
    exact ((coordCLM (ι := Fin m ⊕ (Fin m × Fin d)) (Sum.inl j)).hasFDerivAt.mul (hG_fd j k)).smul_const _
  unfold rawCoupling
  rw [hev_X.fderiv_eq, hfd_rhs.fderiv, twoLayer_horizField_eq σ X hσ_diff v]
  let δ := twoLayerVec (fun j => actS σ X θ v j)
    (fun j k => θ (Sum.inl j) * featG σ X θ v j k)
  ext idx
  change ((L1 + L2) δ) idx = _
  have hsum_apply : ∀ (T : TwoLayerParam m d), T idx = inner ℝ (basisVec idx) T :=
    fun T => (inner_basisVec_left idx T).symm
  rw [hsum_apply, ContinuousLinearMap.add_apply, inner_add_right]
  cases idx with
  | inl j0 =>
      have hL2 : inner ℝ (basisVec (Sum.inl j0)) (L2 δ) = 0 := by
        simp only [L2, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
          inner_sum, inner_smul_right, inner_basisVec_left]
        simp [basisVec]
      rw [hL2, add_zero]
      simp only [L1, twoLayerVec_inl, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, inner_sum, inner_smul_right, inner_basisVec_left]
      simp only [basisVec, WithLp.ofLp_toLp, Sum.inl.injEq, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hpre_δ : ∀ α, preActCLM X j0 α δ =
          ∑ k : Fin d, (θ (Sum.inl j0) * featG σ X θ v j0 k) * X α k := by
        intro α; rw [preActCLM_apply]; rfl
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hpre_δ]
      calc ∑ α : Fin N, u α * (deriv σ (preActCLM X j0 α θ) *
              ∑ k : Fin d, (θ (Sum.inl j0) * featG σ X θ v j0 k) * X α k)
          = ∑ α : Fin N, ∑ k : Fin d,
              θ (Sum.inl j0) * (u α * deriv σ (preActCLM X j0 α θ) * X α k) *
                featG σ X θ v j0 k := by
              refine Finset.sum_congr rfl fun α _ => ?_
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin d, ∑ α : Fin N,
              θ (Sum.inl j0) * (u α * deriv σ (preActCLM X j0 α θ) * X α k) *
                featG σ X θ v j0 k := Finset.sum_comm
        _ = θ (Sum.inl j0) * ∑ k : Fin d, featG σ X θ u j0 k * featG σ X θ v j0 k := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show featG σ X θ u j0 k =
                ∑ α : Fin N, u α * deriv σ (preActCLM X j0 α θ) * X α k from rfl,
                Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun α _ => by ring
  | inr jk =>
      rcases jk with ⟨j0, k0⟩
      have hL1 : inner ℝ (basisVec (Sum.inr (j0, k0))) (L1 δ) = 0 := by
        simp only [L1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
          inner_sum, inner_smul_right, inner_basisVec_left]
        simp [basisVec]
      rw [hL1, zero_add]
      simp only [L2, twoLayerVec_inr, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, inner_sum, inner_smul_right, inner_basisVec_left]
      have hpick : ∀ (f : Fin m → Fin d → ℝ),
          ∑ j : Fin m, ∑ k : Fin d,
            f j k * (basisVec (Sum.inr (j, k)) : TwoLayerParam m d) (Sum.inr (j0, k0)) =
            f j0 k0 := by
        intro f
        simp only [basisVec, WithLp.ofLp_toLp, Sum.inr.injEq, Prod.mk.injEq, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_eq_single j0]
        · rw [Finset.sum_eq_single k0]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hk; exact (hk (Finset.mem_univ k0)).elim
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj]
        · intro hj; exact (hj (Finset.mem_univ j0)).elim
      rw [hpick]
      have hpre_δ : ∀ α, preActCLM X j0 α δ =
          ∑ k' : Fin d, (θ (Sum.inl j0) * featG σ X θ v j0 k') * X α k' := by
        intro α; rw [preActCLM_apply]; rfl
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.sum_apply, coordCLM_apply, smul_eq_mul, hpre_δ]
      have hδa : δ (Sum.inl j0) = actS σ X θ v j0 := rfl
      rw [hδa]
      have hcurv :
          θ (Sum.inl j0) * ∑ α : Fin N, u α * X α k0 * (deriv (deriv σ) (preActCLM X j0 α θ) *
              ∑ k' : Fin d, θ (Sum.inl j0) * featG σ X θ v j0 k' * X α k') =
            θ (Sum.inl j0) ^ 2 * ∑ k' : Fin d, curvH σ X θ u j0 k0 k' * featG σ X θ v j0 k' := by
        calc θ (Sum.inl j0) * ∑ α : Fin N, u α * X α k0 * (deriv (deriv σ) (preActCLM X j0 α θ) *
                ∑ k' : Fin d, θ (Sum.inl j0) * featG σ X θ v j0 k' * X α k')
            = ∑ α : Fin N, ∑ k' : Fin d,
                θ (Sum.inl j0) ^ 2 *
                  (u α * deriv (deriv σ) (preActCLM X j0 α θ) * X α k0 * X α k') *
                  featG σ X θ v j0 k' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun α _ => ?_
                simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun k' _ => by ring
          _ = ∑ k' : Fin d, ∑ α : Fin N,
                θ (Sum.inl j0) ^ 2 *
                  (u α * deriv (deriv σ) (preActCLM X j0 α θ) * X α k0 * X α k') *
                  featG σ X θ v j0 k' := Finset.sum_comm
          _ = θ (Sum.inl j0) ^ 2 * ∑ k' : Fin d, curvH σ X θ u j0 k0 k' * featG σ X θ v j0 k' := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k' _ => ?_
                rw [curvH, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun α _ => by ring
      rw [hcurv]; ring

/-- Symmetric raw coupling `R⁺(u, v) = (1/2) (R(u, v) + R(v, u))` has explicit readout and
curvature-split weight components. -/
theorem twoLayer_rawCouplingPlus_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    (2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v + rawCoupling (twoLayerNet σ X) θ v u) =
      twoLayerVec
        (fun j => θ (Sum.inl j) * ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k)
        (fun j k =>
          (2⁻¹ : ℝ) * (actS σ X θ v j * featG σ X θ u j k + actS σ X θ u j * featG σ X θ v j k) +
          (2⁻¹ : ℝ) * θ (Sum.inl j) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k' +
             ∑ k' : Fin d, curvH σ X θ v j k k' * featG σ X θ u j k')) := by
  rw [twoLayer_rawCoupling_eq σ X hσ u v, twoLayer_rawCoupling_eq σ X hσ v u]
  ext idx
  cases idx with
  | inl j =>
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, twoLayerVec_inl]
      have hcomm : ∑ k : Fin d, featG σ X θ v j k * featG σ X θ u j k =
          ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hcomm]; ring
  | inr jk =>
      rcases jk with ⟨j, k⟩
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, twoLayerVec_inr]
      ring

/-- Skew raw coupling `R⁻(u, v) = (1/2) (R(u, v) - R(v, u))` vanishes identically on every
readout coordinate `a_j` and isolates the `σ''` curvature term on `w_{jk}`. -/
theorem twoLayer_rawCouplingMinus_eq {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) :
    (2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v - rawCoupling (twoLayerNet σ X) θ v u) =
      twoLayerVec
        (fun _ => 0)
        (fun j k =>
          (2⁻¹ : ℝ) * (actS σ X θ v j * featG σ X θ u j k - actS σ X θ u j * featG σ X θ v j k) +
          (2⁻¹ : ℝ) * θ (Sum.inl j) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u j k k' * featG σ X θ v j k' -
             ∑ k' : Fin d, curvH σ X θ v j k k' * featG σ X θ u j k')) := by
  rw [twoLayer_rawCoupling_eq σ X hσ u v, twoLayer_rawCoupling_eq σ X hσ v u]
  ext idx
  cases idx with
  | inl j =>
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, twoLayerVec_inl]
      have hcomm : ∑ k : Fin d, featG σ X θ v j k * featG σ X θ u j k =
          ∑ k : Fin d, featG σ X θ u j k * featG σ X θ v j k :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hcomm]; ring
  | inr jk =>
      rcases jk with ⟨j, k⟩
      simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, twoLayerVec_inr]
      ring

/-- In particular, the readout (`a_j`) component of the raw skew coupling `R⁻(u, v)` is
identically zero for every width `m`, input dim `d`, dataset `X`, and `C²` activation `σ`. -/
theorem twoLayer_rawCouplingMinus_a_eq_zero {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam m d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (u v : EuclideanSpace ℝ (Fin N)) (j : Fin m) :
    ((2⁻¹ : ℝ) • (rawCoupling (twoLayerNet σ X) θ u v -
      rawCoupling (twoLayerNet σ X) θ v u)) (Sum.inl j) = 0 := by
  rw [twoLayer_rawCouplingMinus_eq σ X hσ u v]; rfl

/-- Helper: `⟪w, S_θ⁻(u, v)⟫ = ⟪w, R_θ⁻(u, v)⟫` for any vertical vector `w ∈ V_θ`. -/
lemma inner_vert_vertCouplingMinus_eq_raw
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (u v : F) {w : E} (hw : w ∈ vertSpace Φ θ) :
    inner ℝ w (vertCouplingMinus Φ θ u v) =
      inner ℝ w ((2⁻¹ : ℝ) • (rawCoupling Φ θ u v - rawCoupling Φ θ v u)) := by
  unfold vertCouplingMinus vertCoupling vertProj
  rw [← map_sub (vertSpace Φ θ).starProjection, ← map_smul (vertSpace Φ θ).starProjection]
  exact inner_vertProj_of_mem Φ θ hw _

/-- **E01 Single-Neuron Curvature Isolation Theorem**:
For `m = 1` and non-zero readout `a₀ ≠ 0`, the `σ`–`σ'` cross term cancels identically against
every vertical vector `w ∈ V_θ`, so 100% of vertical holonomy `S_θ⁻(u, v)` is driven by `σ''`! -/
theorem oneNeuron_inner_vertCouplingMinus_eq_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (u v : EuclideanSpace ℝ (Fin N)) {w : TwoLayerParam 1 d}
    (hw : w ∈ vertSpace (twoLayerNet σ X) θ) :
    inner ℝ w (vertCouplingMinus (twoLayerNet σ X) θ u v) =
      (2⁻¹ : ℝ) * θ (Sum.inl 0) ^ 2 *
        ∑ k : Fin d, w (Sum.inr (0, k)) *
          (∑ k' : Fin d, curvH σ X θ u 0 k k' * featG σ X θ v 0 k' -
           ∑ k' : Fin d, curvH σ X θ v 0 k k' * featG σ X θ u 0 k') := by
  have hΦ_diff : DifferentiableAt ℝ (twoLayerNet σ X) θ :=
    (twoLayer_contDiffAt σ X hσ).differentiableAt (by norm_num)
  have hσ_diff : ∀ j α, DifferentiableAt ℝ σ (preActCLM X j α θ) :=
    fun j α => (hσ j α).differentiableAt (by norm_num)
  have horth : ∀ z : EuclideanSpace ℝ (Fin N),
      θ (Sum.inl 0) * ∑ k : Fin d, w (Sum.inr (0, k)) * featG σ X θ z 0 k =
        -w (Sum.inl 0) * actS σ X θ z 0 := by
    intro z
    have h0 : inner ℝ (horizField (twoLayerNet σ X) z θ) w = 0 := by
      rw [inner_horizField_eq_inner_fderiv z hΦ_diff w]
      have hker : fderiv ℝ (twoLayerNet σ X) θ w = 0 := hw
      rw [hker, inner_zero_right]
    rw [twoLayer_horizField_eq σ X hσ_diff z] at h0
    simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
      RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr] at h0
    have hsum : ∑ k : Fin d, w (Sum.inr (0, k)) * (θ (Sum.inl 0) * featG σ X θ z 0 k) =
        θ (Sum.inl 0) * ∑ k : Fin d, w (Sum.inr (0, k)) * featG σ X θ z 0 k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  rw [inner_vert_vertCouplingMinus_eq_raw _ _ _ _ hw, twoLayer_rawCouplingMinus_eq σ X hσ u v]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
    RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr, zero_mul, zero_add]
  have hcross :
      ∑ k : Fin d,
        ((2⁻¹ : ℝ) * (actS σ X θ v 0 * featG σ X θ u 0 k -
          actS σ X θ u 0 * featG σ X θ v 0 k)) * w (Sum.inr (0, k)) = 0 := by
    have hlin :
        θ (Sum.inl 0) * ∑ k : Fin d,
          ((2⁻¹ : ℝ) * (actS σ X θ v 0 * featG σ X θ u 0 k -
            actS σ X θ u 0 * featG σ X θ v 0 k)) * w (Sum.inr (0, k)) =
          (2⁻¹ : ℝ) * (actS σ X θ v 0 *
              (θ (Sum.inl 0) * ∑ k : Fin d, w (Sum.inr (0, k)) * featG σ X θ u 0 k) -
            actS σ X θ u 0 *
              (θ (Sum.inl 0) * ∑ k : Fin d, w (Sum.inr (0, k)) * featG σ X θ v 0 k)) := by
      simp only [Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    rw [horth u, horth v] at hlin
    have hzero : θ (Sum.inl 0) * ∑ k : Fin d,
        ((2⁻¹ : ℝ) * (actS σ X θ v 0 * featG σ X θ u 0 k -
          actS σ X θ u 0 * featG σ X θ v 0 k)) * w (Sum.inr (0, k)) = 0 := by
      linarith
    exact (mul_eq_zero.mp hzero).resolve_left ha
  have hsplit :
      ∑ k : Fin d,
        ((2⁻¹ : ℝ) * (actS σ X θ v 0 * featG σ X θ u 0 k -
            actS σ X θ u 0 * featG σ X θ v 0 k) +
          (2⁻¹ : ℝ) * θ (Sum.inl 0) ^ 2 *
            (∑ k' : Fin d, curvH σ X θ u 0 k k' * featG σ X θ v 0 k' -
             ∑ k' : Fin d, curvH σ X θ v 0 k k' * featG σ X θ u 0 k')) * w (Sum.inr (0, k)) =
        (∑ k : Fin d,
          ((2⁻¹ : ℝ) * (actS σ X θ v 0 * featG σ X θ u 0 k -
            actS σ X θ u 0 * featG σ X θ v 0 k)) * w (Sum.inr (0, k))) +
        (2⁻¹ : ℝ) * θ (Sum.inl 0) ^ 2 *
          ∑ k : Fin d, w (Sum.inr (0, k)) *
            (∑ k' : Fin d, curvH σ X θ u 0 k k' * featG σ X θ v 0 k' -
             ∑ k' : Fin d, curvH σ X θ v 0 k k' * featG σ X θ u 0 k') := by
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hcross, zero_add]

/-- **E01 Zero-Curvature Holonomy Vanishing Theorem**:
For any 1-neuron 2-layer network with `a₀ ≠ 0`, arbitrary input dimension `d`, arbitrary sample
count `N`, arbitrary dataset `X`, and any activation `σ` that is locally `C²` with `σ''(z_α) = 0`
at every sample (linear, affine, ReLU / Leaky ReLU in smooth regions), `S_θ⁻(u, v) = 0` identically! -/
theorem oneNeuron_vertCouplingMinus_eq_zero_of_zero_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (hcurv0 : ∀ α : Fin N, deriv (deriv σ) (preActCLM X 0 α θ) = 0)
    (u v : EuclideanSpace ℝ (Fin N)) :
    vertCouplingMinus (twoLayerNet σ X) θ u v = 0 := by
  let w := vertCouplingMinus (twoLayerNet σ X) θ u v
  have hw : w ∈ vertSpace (twoLayerNet σ X) θ := by
    unfold w vertCouplingMinus vertCoupling
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (vertProj_mem_vertSpace _ _ _) (vertProj_mem_vertSpace _ _ _))
  have hH0 : ∀ z k k', curvH σ X θ z 0 k k' = 0 := by
    intro z k k'
    simp [curvH, hcurv0]
  have hself : inner ℝ w w = 0 := by
    rw [oneNeuron_inner_vertCouplingMinus_eq_curv σ X hσ ha u v hw]
    simp [hH0]
  exact inner_self_eq_zero.mp hself

/-- Corollary: when `m = 1`, `a₀ ≠ 0`, and `σ''(z_α) = 0`, both the vertical Lie bracket
`P_V[X_u, X_v]` and the 2nd-order holonomy NTK shift `⟪S⁺(p, q), S⁻(u, v)⟫` vanish identically. -/
theorem oneNeuron_holonomy_shift_eq_zero_of_zero_curv {d N : ℕ} (σ : ℝ → ℝ)
    (X : Fin N → EuclideanSpace ℝ (Fin d)) {θ : TwoLayerParam 1 d}
    (hσ : ∀ j α, ContDiffAt ℝ 2 σ (preActCLM X j α θ))
    (ha : θ (Sum.inl 0) ≠ 0)
    (hcurv0 : ∀ α : Fin N, deriv (deriv σ) (preActCLM X 0 α θ) = 0)
    (p q u v : EuclideanSpace ℝ (Fin N)) :
    vertProj (twoLayerNet σ X) θ
      (lieBracket (horizField (twoLayerNet σ X) u) (horizField (twoLayerNet σ X) v) θ) = 0 ∧
    inner ℝ (vertCouplingPlus (twoLayerNet σ X) θ p q)
      (vertCouplingMinus (twoLayerNet σ X) θ u v) = 0 := by
  have hSm := oneNeuron_vertCouplingMinus_eq_zero_of_zero_curv σ X hσ ha hcurv0 u v
  refine ⟨?_, ?_⟩
  · rw [vertProj_lieBracket_horizField, hSm, smul_zero]
  · rw [hSm, inner_zero_right]

/-- Helper for 1-dimensional vertical fiber orthogonal projection. -/
private lemma vertProj_eq_rank1 {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : E → F} {θ v : E} (hv_mem : v ∈ vertSpace Φ θ)
    (hspan : ∀ u ∈ vertSpace Φ θ, ∃ t : ℝ, u = t • v) (w : E) :
    vertProj Φ θ w = (inner ℝ v w / inner ℝ v v) • v := by
  by_cases hv0 : v = 0
  · subst hv0
    have htriv : vertProj Φ θ w = 0 := by
      rcases hspan _ (vertProj_mem_vertSpace Φ θ w) with ⟨t, ht⟩
      simpa only [smul_zero] using ht
    simp [htriv]
  · have hvv_ne : inner ℝ v v ≠ 0 := fun h => hv0 (inner_self_eq_zero.mp h)
    let p := (inner ℝ v w / inner ℝ v v) • v
    have hp_mem : p ∈ vertSpace Φ θ := Submodule.smul_mem _ _ hv_mem
    have hdiff_zero : vertProj Φ θ (w - p) = 0 := by
      have hmem : vertProj Φ θ (w - p) ∈ vertSpace Φ θ := vertProj_mem_vertSpace Φ θ (w - p)
      have horth : ∀ z ∈ vertSpace Φ θ, inner ℝ z (w - p) = 0 := by
        intro z hz
        rcases hspan z hz with ⟨t, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right]
        dsimp only [p]
        rw [inner_smul_right]
        field_simp [hvv_ne]
        ring
      have hself : inner ℝ (vertProj Φ θ (w - p)) (vertProj Φ θ (w - p)) = 0 := by
        rw [inner_vertProj_of_mem Φ θ hmem, horth _ hmem]
      exact inner_self_eq_zero.mp hself
    calc vertProj Φ θ w = vertProj Φ θ (p + (w - p)) := by congr 1; abel
      _ = vertProj Φ θ p + vertProj Φ θ (w - p) := by unfold vertProj; exact map_add _ _ _
      _ = p := by rw [vertProj_eq_self Φ θ hp_mem, hdiff_zero, add_zero]

/-- **Necessity Counterexample for `a₀ ≠ 0`**:
At dead readout `a₀ = 0`, even the linear 1-neuron network (`σ = id`, `σ'' = 0`) has non-zero
`S⁺(e₀, e₁) = S⁻(e₀, e₁) = (0, (1/2, 0))` and `⟪S⁺(e₀, e₁), S⁻(e₀, e₁)⟫ = 1/4 ≠ 0`! -/
theorem zero_readout_linear_holonomy_counterexample :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 0) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet id X
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) = 4⁻¹ := by
  intro X θ₀ Φ
  have hσ : ∀ j α, ContDiffAt ℝ 2 id (preActCLM X j α θ₀) := fun _ _ => contDiffAt_id
  have hΦ_diff : DifferentiableAt ℝ Φ θ₀ := (twoLayer_contDiffAt id X hσ).differentiableAt (by norm_num)
  have hσ_diff : ∀ j α, DifferentiableAt ℝ id (preActCLM X j α θ₀) := fun _ _ => differentiableAt_id
  have hv_mem : twoLayerVec (m := 1) (d := 2) (fun _ => (0 : ℝ))
      (fun _ k => match k with | 0 => 1 | 1 => 0) ∈ vertSpace Φ θ₀ := by
    change fderiv ℝ Φ θ₀ _ = 0
    ext α
    rw [← inner_stdE_left α, ← inner_horizField_eq_inner_fderiv (stdE α) hΦ_diff,
      twoLayer_horizField_eq id X hσ_diff]
    fin_cases α <;>
      simp [θ₀, actS, featG, preActCLM_apply, X, stdE, PiLp.inner_apply, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply]
  have hraw01 : rawCoupling Φ θ₀ (stdE 0) (stdE 1) =
      twoLayerVec (m := 1) (d := 2) (fun _ => 0) (fun _ k => match k with | 0 => 1 | 1 => 0) := by
    rw [twoLayer_rawCoupling_eq id X hσ (stdE 0) (stdE 1)]
    ext idx
    cases idx with
    | inl j => fin_cases j; simp [θ₀]
    | inr jk =>
        rcases jk with ⟨j, k⟩; fin_cases j; fin_cases k <;>
          simp [θ₀, actS, featG, preActCLM_apply, X, stdE, Fin.sum_univ_two]
  have hraw10 : rawCoupling Φ θ₀ (stdE 1) (stdE 0) = 0 := by
    rw [twoLayer_rawCoupling_eq id X hσ (stdE 1) (stdE 0)]
    ext idx
    cases idx with
    | inl j => fin_cases j; simp [θ₀]
    | inr jk =>
        rcases jk with ⟨j, k⟩; fin_cases j; fin_cases k <;>
          simp [θ₀, actS, featG, preActCLM_apply, X, stdE, Fin.sum_univ_two]
  have hS01 : vertCoupling Φ θ₀ (stdE 0) (stdE 1) =
      twoLayerVec (m := 1) (d := 2) (fun _ => 0) (fun _ k => match k with | 0 => 1 | 1 => 0) := by
    rw [vertCoupling, hraw01, vertProj_eq_self Φ θ₀ hv_mem]
  have hS10 : vertCoupling Φ θ₀ (stdE 1) (stdE 0) = 0 := by
    rw [vertCoupling, hraw10, vertProj, map_zero]
  rw [vertCouplingPlus, vertCouplingMinus, hS01, hS10, add_zero, sub_zero,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
    Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr]
  norm_num

/-- Quadratic curvature test activation `σ_c(z) = z + (c / 2) * z²` (`σ_c''(z) = c`). -/
noncomputable def quadAct (c : ℝ) (z : ℝ) : ℝ := z + (c / 2) * z ^ 2

private lemma deriv_quadAct (c : ℝ) : deriv (quadAct c) = fun z => 1 + c * z := by
  funext z
  have h : HasDerivAt (quadAct c) (1 + (c / 2) * (2 * z ^ 1)) z :=
    (hasDerivAt_id z).add (((hasDerivAt_pow 2 z).const_mul (c / 2)))
  have h' : HasDerivAt (quadAct c) (1 + c * z) z := by
    convert h using 1; ring
  exact h'.deriv

private lemma deriv_deriv_quadAct (c : ℝ) (z : ℝ) : deriv (deriv (quadAct c)) z = c := by
  rw [deriv_quadAct c]
  have h : HasDerivAt (fun t : ℝ => 1 + c * t) (0 + c * 1) z :=
    (hasDerivAt_const z 1).add ((hasDerivAt_id z).const_mul c)
  have h' : HasDerivAt (fun t : ℝ => 1 + c * t) c z := by convert h using 1; ring
  exact h'.deriv

/-- **E01 Activation-Curvature Holonomy Family**:
For `σ_c(z) = z + (c / 2) z²` on `m = 1, d = 2, N = 2`, `X = [(1, 0), (1, 1)]`, `θ₀ = (1, (0, 1))`,
proves the exact closed-form holonomy pairing `⟪S⁺(e₀, e₁), S⁻(e₀, e₁)⟫` for ALL `c : ℝ`:
it vanishes at `c = 0`, is strictly positive for ALL `c > 0`, and equals `14/13` at `c = 2`
(infinitesimal NTK holonomy shift `-56/13`). -/
theorem quadAct_holonomy_family (c : ℝ) :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet (quadAct c) X
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) =
      ((c / 2) * (1 + c / 2) * ((1 + c) ^ 2 - (c / 2) * (1 + c / 2))) /
        ((1 + c) ^ 2 + (1 + c / 2) ^ 2) := by
  intro X θ₀ Φ
  have hσ : ∀ j α, ContDiffAt ℝ 2 (quadAct c) (preActCLM X j α θ₀) := by
    intro j α; unfold quadAct
    exact (contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hσ_diff : ∀ j α, DifferentiableAt ℝ (quadAct c) (preActCLM X j α θ₀) :=
    fun j α => (hσ j α).differentiableAt (by norm_num)
  have hΦ_diff : DifferentiableAt ℝ Φ θ₀ :=
    (twoLayer_contDiffAt (quadAct c) X hσ).differentiableAt (by norm_num)
  let v : TwoLayerParam 1 2 :=
    twoLayerVec (fun _ => 1 + c) (fun _ k => match k with | 0 => 0 | 1 => -(1 + c / 2))
  have hz0 : preActCLM X 0 0 θ₀ = 0 := by simp [preActCLM_apply, X, θ₀, Fin.sum_univ_two]
  have hz1 : preActCLM X 0 1 θ₀ = 1 := by simp [preActCLM_apply, X, θ₀, Fin.sum_univ_two]
  have horth_eq : ∀ w : TwoLayerParam 1 2, w ∈ vertSpace Φ θ₀ ↔
      w (Sum.inr (0, 0)) = 0 ∧
      w (Sum.inl 0) * (1 + c / 2) + w (Sum.inr (0, 1)) * (1 + c) = 0 := by
    intro w
    constructor
    · intro hw
      have htest : ∀ α : Fin 2, inner ℝ (horizField Φ (stdE α) θ₀) w = 0 := by
        intro α
        rw [inner_horizField_eq_inner_fderiv (stdE α) hΦ_diff w]
        have hker : fderiv ℝ Φ θ₀ w = 0 := hw
        rw [hker, inner_zero_right]
      have h0 := htest 0
      have h1 := htest 1
      rw [twoLayer_horizField_eq (quadAct c) X hσ_diff] at h0 h1
      simp [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
        actS, featG, deriv_quadAct, quadAct, hz0, hz1, X, stdE, θ₀] at h0 h1
      rw [h0] at h1
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩
      change fderiv ℝ Φ θ₀ w = 0
      ext α
      rw [← inner_stdE_left α, ← inner_horizField_eq_inner_fderiv (stdE α) hΦ_diff,
        twoLayer_horizField_eq (quadAct c) X hσ_diff]
      fin_cases α <;>
        (simp [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
          actS, featG, deriv_quadAct, quadAct, hz0, hz1, X, stdE, θ₀, h0, h1]; try linarith)
  have hv_mem : v ∈ vertSpace Φ θ₀ := (horth_eq v).mpr ⟨rfl, by simp [v]; ring⟩
  have hvv : inner ℝ v v = (1 + c) ^ 2 + (1 + c / 2) ^ 2 := by
    simp only [v, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr]
    ring
  have hvv_pos : 0 < inner ℝ v v := by rw [hvv]; nlinarith [sq_nonneg (c + 6 / 5)]
  have hspan : ∀ u ∈ vertSpace Φ θ₀, ∃ t : ℝ, u = t • v := by
    intro u hu
    rcases (horth_eq u).mp hu with ⟨hu0, hu1⟩
    let D := (1 + c) ^ 2 + (1 + c / 2) ^ 2
    have hD_ne : D ≠ 0 := ne_of_gt (by dsimp only [D]; rw [← hvv]; exact hvv_pos)
    refine ⟨(u (Sum.inl 0) * (1 + c) - u (Sum.inr (0, 1)) * (1 + c / 2)) / D, ?_⟩
    ext idx
    cases idx with
    | inl j =>
        fin_cases j
        simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, v, twoLayerVec_inl]
        rw [div_mul_eq_mul_div, eq_div_iff hD_ne]
        apply sub_eq_zero.mp
        calc u (Sum.inl 0) * D -
              (u (Sum.inl 0) * (1 + c) - u (Sum.inr (0, 1)) * (1 + c / 2)) * (1 + c)
            = (1 + c / 2) * (u (Sum.inl 0) * (1 + c / 2) + u (Sum.inr (0, 1)) * (1 + c)) := by
                dsimp only [D]; ring
          _ = 0 := by rw [hu1, mul_zero]
    | inr jk =>
        rcases jk with ⟨j, k⟩; fin_cases j; fin_cases k
        · simp [hu0, v]
        · simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, v, twoLayerVec_inr]
          rw [div_mul_eq_mul_div, eq_div_iff hD_ne]
          apply sub_eq_zero.mp
          calc u (Sum.inr (0, 1)) * D -
                (u (Sum.inl 0) * (1 + c) - u (Sum.inr (0, 1)) * (1 + c / 2)) * -(1 + c / 2)
              = (1 + c) * (u (Sum.inl 0) * (1 + c / 2) + u (Sum.inr (0, 1)) * (1 + c)) := by
                  dsimp only [D]; ring
            _ = 0 := by rw [hu1, mul_zero]
  have hproj_plus : vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1) =
      (((1 + c) ^ 2 - (c / 2) * (1 + c / 2)) / inner ℝ v v) • v := by
    unfold vertCouplingPlus vertCoupling vertProj
    rw [← map_add (vertSpace Φ θ₀).starProjection, ← map_smul (vertSpace Φ θ₀).starProjection]
    change vertProj Φ θ₀ _ = _
    rw [vertProj_eq_rank1 hv_mem hspan, twoLayer_rawCouplingPlus_eq (quadAct c) X hσ]
    congr 2
    simp only [curvH, deriv_deriv_quadAct]
    simp [v, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
      actS, featG, deriv_quadAct, quadAct, hz0, hz1, X, stdE, θ₀]
    ring
  have hproj_minus : vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1) =
      (((c / 2) * (1 + c / 2)) / inner ℝ v v) • v := by
    unfold vertCouplingMinus vertCoupling vertProj
    rw [← map_sub (vertSpace Φ θ₀).starProjection, ← map_smul (vertSpace Φ θ₀).starProjection]
    change vertProj Φ θ₀ _ = _
    rw [vertProj_eq_rank1 hv_mem hspan, twoLayer_rawCouplingMinus_eq (quadAct c) X hσ]
    congr 2
    simp only [curvH, deriv_deriv_quadAct]
    simp [v, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
      actS, featG, deriv_quadAct, quadAct, hz0, hz1, X, stdE, θ₀]
    ring
  rw [hproj_plus, hproj_minus, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hvv_ne : inner ℝ v v ≠ 0 := ne_of_gt hvv_pos
  rw [show ((1 + c) ^ 2 - c / 2 * (1 + c / 2)) / inner ℝ v v *
      (c / 2 * (1 + c / 2) / inner ℝ v v * inner ℝ v v) =
      (c / 2 * (1 + c / 2) * ((1 + c) ^ 2 - c / 2 * (1 + c / 2))) / inner ℝ v v by
    field_simp [hvv_ne]]
  rw [hvv]

/-- Concrete curvature witness `c = 2` (`σ(z) = z + z²`): `⟪S⁺, S⁻⟫ = 14 / 13` and infinitesimal
NTK holonomy shift `-4 * ⟪S⁺, S⁻⟫ = -56 / 13 ≠ 0`, whereas `c = 0` gives `0` and all `c > 0`
give strictly positive holonomy pairing! -/
theorem quadAct_holonomy_signs :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let p := fun c : ℝ =>
      inner ℝ (vertCouplingPlus (twoLayerNet (quadAct c) X) θ₀ (stdE 0) (stdE 1))
        (vertCouplingMinus (twoLayerNet (quadAct c) X) θ₀ (stdE 0) (stdE 1))
    p 0 = 0 ∧ (∀ c : ℝ, 0 < c → 0 < p c) ∧ p 2 = 14 / 13 := by
  intro X θ₀ p
  refine ⟨?_, ?_, ?_⟩
  · have h := quadAct_holonomy_family 0
    dsimp only at h
    rw [show p 0 = _ from h]; norm_num
  · intro c hc
    have h := quadAct_holonomy_family c
    dsimp only at h
    rw [show p c = _ from h]
    apply div_pos
    · have h1 : 0 < (c / 2) * (1 + c / 2) := by nlinarith
      have h2 : 0 < (1 + c) ^ 2 - (c / 2) * (1 + c / 2) := by nlinarith [sq_nonneg (c + 1)]
      exact mul_pos h1 h2
    · nlinarith [sq_nonneg (c + 6 / 5)]
  · have h := quadAct_holonomy_family 2
    dsimp only at h
    rw [show p 2 = _ from h]; norm_num

end TheoryLab.NNSubRiemannian
