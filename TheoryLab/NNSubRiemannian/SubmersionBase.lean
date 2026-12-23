import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shared Sub-Riemannian Calculus Base (Topics C03–C06)

Defines the general finite-dimensional / complete real Hilbert space realization setup from
`topics/01_nn_subriemannian/FRAMEWORK.md`:
- Scalar test function `scalarFun Φ a θ = ⟪a, Φ θ⟫_ℝ`
- Horizontal gradient vector field `horizField Φ a θ = gradient (scalarFun Φ a) θ`
- 2nd-order kernel / NTK `ntk2 Φ θ a b = ⟪horizField Φ a θ, horizField Φ b θ⟫_ℝ`
- Vertical space `vertSpace Φ θ = ker (fderiv ℝ Φ θ)` and its orthogonal projection `vertProj`
- Vertical second-order coupling tensor
  `vertCoupling Φ θ a b = P_V (D(X_a)(θ)[X_b(θ)])` and its symmetric / skew parts `S⁺`, `S⁻`
- Schwarz Hessian symmetry `inner_fderiv_gradient_symm` deduced from `ContDiffAt ℝ 2`
- Exact adjoint identity `inner_horizField_eq_inner_fderiv` linking `X_a` to `DΦ(θ)* a`.
-/

namespace TheoryLab.NNSubRiemannian

/-- Scalarized output function `h_a(θ) = ⟪a, Φ(θ)⟫_ℝ`. -/
def scalarFun {E F : Type*} [Inner ℝ F] (Φ : E → F) (a : F) (θ : E) : ℝ :=
  inner ℝ a (Φ θ)

/-- Horizontal gradient vector field `X_a(θ) = ∇ h_a(θ) = DΦ(θ)* a`. -/
noncomputable def horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Inner ℝ F] (Φ : E → F) (a : F) (θ : E) : E :=
  gradient (scalarFun Φ a) θ

/-- Second-order kernel (NTK) `K_θ^{(2)}(a, b) = ⟪X_a(θ), X_b(θ)⟫_ℝ`. -/
noncomputable def ntk2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Inner ℝ F] (Φ : E → F) (θ : E) (a b : F) : ℝ :=
  inner ℝ (horizField Φ a θ) (horizField Φ b θ)

/-- Vertical subspace `V_θ = ker DΦ(θ)`. -/
noncomputable def vertSpace
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) : Submodule ℝ E :=
  LinearMap.ker (fderiv ℝ Φ θ).toLinearMap

/-- `vertSpace Φ θ` is always a closed submodule (hence admits a unique orthogonal projection). -/
instance vertSpace_completeSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) : CompleteSpace (vertSpace Φ θ) := by
  haveI : IsClosed (vertSpace Φ θ : Set E) :=
    isClosed_eq (fderiv ℝ Φ θ).continuous continuous_const
  exact IsClosed.completeSpace_coe

/-- Orthogonal projection `P_{V_θ}` onto the vertical subspace `V_θ = ker DΦ(θ)`. -/
noncomputable def vertProj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) (v : E) : E :=
  (vertSpace Φ θ).starProjection v

/-- Raw second-order directional term `(∇² h_a(θ)) X_b(θ) = D(X_a)(θ)[X_b(θ)]`. -/
noncomputable def rawCoupling
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Inner ℝ F] (Φ : E → F) (θ : E) (a b : F) : E :=
  fderiv ℝ (horizField Φ a) θ (horizField Φ b θ)

/-- Vertical second-order coupling tensor `S_θ(a, b) = P_{V_θ}((∇² h_a(θ)) X_b(θ))`. -/
noncomputable def vertCoupling
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b : F) : E :=
  vertProj Φ θ (rawCoupling Φ θ a b)

/-- Symmetric part `S_θ⁺(a, b) = (S_θ(a, b) + S_θ(b, a)) / 2`. -/
noncomputable def vertCouplingPlus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b : F) : E :=
  (2⁻¹ : ℝ) • (vertCoupling Φ θ a b + vertCoupling Φ θ b a)

/-- Skew-symmetric part `S_θ⁻(a, b) = (S_θ(a, b) - S_θ(b, a)) / 2`. -/
noncomputable def vertCouplingMinus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b : F) : E :=
  (2⁻¹ : ℝ) • (vertCoupling Φ θ a b - vertCoupling Φ θ b a)

/-- `vertProj Φ θ v` always belongs to `vertSpace Φ θ`. -/
lemma vertProj_mem_vertSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) (v : E) :
    vertProj Φ θ v ∈ vertSpace Φ θ :=
  Submodule.starProjection_apply_mem (vertSpace Φ θ) v

/-- `vertProj Φ θ` fixes every vector in `vertSpace Φ θ`. -/
lemma vertProj_eq_self
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) {v : E} (hv : v ∈ vertSpace Φ θ) :
    vertProj Φ θ v = v :=
  (Submodule.starProjection_eq_self_iff).mpr hv

/-- Self-adjointness pairing: for any `v ∈ V_θ`, `⟪v, P_{V_θ} w⟫ = ⟪v, w⟫`. -/
lemma inner_vertProj_of_mem
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) {v : E} (hv : v ∈ vertSpace Φ θ) (w : E) :
    inner ℝ v (vertProj Φ θ w) = inner ℝ v w := by
  have hmem : w - vertProj Φ θ w ∈ (vertSpace Φ θ)ᗮ := by
    simp [vertProj]
  have hzero : inner ℝ v (w - vertProj Φ θ w) = 0 :=
    (vertSpace Φ θ).inner_right_of_mem_orthogonal hv hmem
  rw [inner_sub_right] at hzero
  linarith

/-- `scalarFun Φ a` inherits `C^n` smoothness from `Φ`. -/
lemma contDiffAt_scalarFun
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} {n : WithTop ℕ∞} (a : F) (hΦ : ContDiffAt ℝ n Φ θ) :
    ContDiffAt ℝ n (scalarFun Φ a) θ := by
  have hlin : ContDiffAt ℝ n (fun y : F => inner ℝ a y) (Φ θ) :=
    (innerSL ℝ a).contDiff.contDiffAt
  exact hlin.comp θ hΦ

/-- `fderiv` of `scalarFun Φ a` is `v ↦ ⟪a, DΦ(θ)[v]⟫_ℝ`. -/
lemma fderiv_scalarFun_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (a : F) (hΦ : DifferentiableAt ℝ Φ θ) (v : E) :
    fderiv ℝ (scalarFun Φ a) θ v = inner ℝ a (fderiv ℝ Φ θ v) := by
  have hf : HasFDerivAt (scalarFun Φ a) ((innerSL ℝ a).comp (fderiv ℝ Φ θ)) θ :=
    (innerSL ℝ a).hasFDerivAt.comp θ hΦ.hasFDerivAt
  rw [hf.fderiv]
  rfl

/-- Exact adjoint characterization of the horizontal field: `⟪X_a(θ), v⟫ = ⟪a, DΦ(θ)[v]⟫`. -/
lemma inner_horizField_eq_inner_fderiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (a : F) (hΦ : DifferentiableAt ℝ Φ θ) (v : E) :
    inner ℝ (horizField Φ a θ) v = inner ℝ a (fderiv ℝ Φ θ v) := by
  have hscal : DifferentiableAt ℝ (scalarFun Φ a) θ :=
    (innerSL ℝ a).differentiableAt.comp θ hΦ
  have hgrad : HasGradientAt (scalarFun Φ a) (horizField Φ a θ) θ :=
    hscal.hasGradientAt
  have hfd : HasFDerivAt (scalarFun Φ a) (InnerProductSpace.toDual ℝ E (horizField Φ a θ)) θ :=
    hasGradientAt_iff_hasFDerivAt.mp hgrad
  have := congrArg (fun L : E →L[ℝ] ℝ => L v) hfd.fderiv
  simpa only [InnerProductSpace.toDual_apply_apply] using
    this.symm.trans (fderiv_scalarFun_apply a hΦ v)

/-- `horizField Φ a` is differentiable at `θ` whenever `Φ` is `C^2` at `θ`. -/
lemma differentiableAt_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (a : F) (hΦ : ContDiffAt ℝ 2 Φ θ) :
    DifferentiableAt ℝ (horizField Φ a) θ := by
  have hh : ContDiffAt ℝ 2 (scalarFun Φ a) θ := contDiffAt_scalarFun a hΦ
  have hfd : DifferentiableAt ℝ (fderiv ℝ (scalarFun Φ a)) θ :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hcomp : DifferentiableAt ℝ (fun x => L (fderiv ℝ (scalarFun Φ a) x)) θ :=
    L.differentiableAt.comp θ hfd
  exact hcomp

/-- Schwarz symmetry of the Hessian operator `D(∇h)(θ)`:
`⟪w, D(∇h)(θ)[v]⟫ = ⟪v, D(∇h)(θ)[w]⟫` for any `C^2` scalar function `h : E → ℝ`. -/
theorem inner_fderiv_gradient_symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {h : E → ℝ} {θ : E} (hh : ContDiffAt ℝ 2 h θ) (v w : E) :
    inner ℝ w (fderiv ℝ (gradient h) θ v) = inner ℝ v (fderiv ℝ (gradient h) θ w) := by
  have hsymm : IsSymmSndFDerivAt ℝ h θ := hh.isSymmSndFDerivAt (by simp)
  have hfd : DifferentiableAt ℝ (fderiv ℝ h) θ :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (gradient h) (L.comp (fderiv ℝ (fderiv ℝ h) θ)) θ :=
    L.hasFDerivAt.comp θ hfd.hasFDerivAt
  have hval : ∀ x y : E,
      inner ℝ y (fderiv ℝ (gradient h) θ x) = fderiv ℝ (fderiv ℝ h) θ x y := by
    intro x y
    rw [hgrad_fd.fderiv, ContinuousLinearMap.comp_apply, real_inner_comm]
    rw [← InnerProductSpace.toDual_apply_apply]
    change (InnerProductSpace.toDual ℝ E ((InnerProductSpace.toDual ℝ E).symm
      (fderiv ℝ (fderiv ℝ h) θ x))) y = fderiv ℝ (fderiv ℝ h) θ x y
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hval v w, hval w v]
  exact hsymm v w

/-- Symmetry of the Hessian of `h_a = ⟪a, Φ⟫`. -/
lemma inner_fderiv_horizField_symm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (a : F) (hΦ : ContDiffAt ℝ 2 Φ θ) (v w : E) :
    inner ℝ w (fderiv ℝ (horizField Φ a) θ v) = inner ℝ v (fderiv ℝ (horizField Φ a) θ w) :=
  inner_fderiv_gradient_symm (contDiffAt_scalarFun a hΦ) v w

/-- Symmetry of the second-order kernel `K_θ^{(2)}(a, b) = K_θ^{(2)}(b, a)`. -/
lemma ntk2_symm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Inner ℝ F] (Φ : E → F) (θ : E) (a b : F) :
    ntk2 Φ θ a b = ntk2 Φ θ b a :=
  real_inner_comm _ _

end TheoryLab.NNSubRiemannian
