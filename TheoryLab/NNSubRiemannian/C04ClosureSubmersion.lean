import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.InnerProductSpace.PiL2
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C03RadialFiber

/-!
# C04: Proposition 1 — Function-Space Closure / Riemannian Submersion

Formalizes Conjecture **C04** from `topics/01_nn_subriemannian/CONJECTURES.md`:
Let `Φ : E → F` be a `C²` map from a complete real inner product space `E` to a real inner
product space `F` (covering all finite-dimensional `ℝ^P → ℝ^N`).

1. **Exact Lie / directional derivative formula** (`fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus`):
   For every `V ∈ V_θ = ker DΦ(θ)`,
   `(L_V K_θ^{(2)})(a, b) = 2 * ⟪V, S_θ⁺(a, b)⟫_ℝ`.
2. **Infinitesimal closure iff** (`vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero`,
   `forall_vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero`):
   `S_θ⁺(a, b) = 0 ↔ ∀ V ∈ V_θ, (L_V K_θ^{(2)})(a, b) = 0`.
3. **Fiber-curve constancy (→)** (`ntk2_const_along_vertical_curve`):
   If `S_{γ(t)}⁺(a, b) = 0` along a differentiable curve `γ` lying in a fiber `Φ⁻¹({y₀})` over an
   open preconnected interval `s ⊆ ℝ`, then `K_{γ(t)}^{(2)}(a, b)` is constant on `s`.
4. **Local fiber constancy converse (←) under submersion regularity**
   (`exists_fiber_curve_of_surjective_fderiv`,
    `vertCouplingPlus_eq_zero_of_const_on_fiber_of_submersion`,
    `vertCouplingPlus_eq_zero_iff_local_fiber_curves_of_submersion`):
   Using Mathlib's Implicit Function Theorem (`HasStrictFDerivAt.implicitFunction`), when
   `[FiniteDimensional ℝ F]` and `DΦ(θ)` is surjective (regular point / submersion), every
   `V ∈ V_θ` is tangent to a local fiber curve, so local constancy of `K^{(2)}` on `Φ⁻¹({Φ θ})`
   near `θ` forces `S_θ⁺ = 0`.
5. **Function-space output ODE** (`hasDerivAt_scalarFun_horizFlow`):
   Along `θ'(t) = X_{u(t)}(θ(t))`, `d/dt ⟪a, Φ(θ(t))⟫ = K_{θ(t)}^{(2)}(a, u(t))`.
6. **C03 + C04 bridge** (`fderiv_ntk2_rad_eq_neg_two_ntk2W`):
   For 0-homogeneous maps, `L_{V_rad} K_θ^{(2)}(a, b) = -2 K_W^{(2)}(a, b)`.
7. **Positive witness & sharpness counterexample**:
   - `radialSq_submersion_witness`: `Φ(x) = ‖x‖²` on `ℝ² → ℝ` is a regular submersion with
     non-trivial vertical fiber, `S⁺ ≡ 0`, and closed kernel `K^{(2)}(x)(a, b) = 4ab Φ(x)`.
   - `non_submersion_singleton_fiber_counterexample`: `Φ(x₀, x₁) = (x₀ x₁ + x₁², x₀)` on `ℝ² → ℝ²`
     is globally `C²` with singleton fiber `Φ⁻¹({Φ 0}) = {0}` (so `K^{(2)}` is trivially constant
     on the entire fiber!), yet `S⁺_0(e₁, e₂) ≠ 0` — proving submersion regularity is necessary!
-/

namespace TheoryLab.NNSubRiemannian

/-- The NTK function `x ↦ K_x^{(2)}(a, b)` is differentiable at `θ` whenever `Φ` is `C²` at `θ`. -/
lemma differentiableAt_ntk2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F) :
    DifferentiableAt ℝ (fun x => ntk2 Φ x a b) θ :=
  (differentiableAt_horizField a hΦ).inner ℝ (differentiableAt_horizField b hΦ)

/-- General directional derivative of `K_θ^{(2)}(a, b)` along any vector `V : E`
(using Schwarz Hessian symmetry):
`D(K^{(2)}(a, b))(θ)[V] = ⟪V, (∇² h_a) X_b + (∇² h_b) X_a⟫_ℝ`. -/
theorem fderiv_ntk2_apply
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F) (V : E) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ V =
      inner ℝ V (rawCoupling Φ θ a b + rawCoupling Φ θ b a) := by
  have hline : HasDerivAt (fun t : ℝ => θ + t • V) V 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add θ
  have hd1 : HasDerivAt (fun t : ℝ => ntk2 Φ (θ + t • V) a b)
      (fderiv ℝ (fun x => ntk2 Φ x a b) θ V) 0 := by
    have hcomp : HasFDerivAt (fun x => ntk2 Φ x a b) (fderiv ℝ (fun x => ntk2 Φ x a b) θ)
        (θ + (0 : ℝ) • V) := by
      simpa only [zero_smul, add_zero] using (differentiableAt_ntk2 hΦ a b).hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 hline
  have hXa : HasDerivAt (fun t : ℝ => horizField Φ a (θ + t • V))
      (fderiv ℝ (horizField Φ a) θ V) 0 := by
    have hcomp : HasFDerivAt (horizField Φ a) (fderiv ℝ (horizField Φ a) θ)
        (θ + (0 : ℝ) • V) := by
      simpa only [zero_smul, add_zero] using (differentiableAt_horizField a hΦ).hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 hline
  have hXb : HasDerivAt (fun t : ℝ => horizField Φ b (θ + t • V))
      (fderiv ℝ (horizField Φ b) θ V) 0 := by
    have hcomp : HasFDerivAt (horizField Φ b) (fderiv ℝ (horizField Φ b) θ)
        (θ + (0 : ℝ) • V) := by
      simpa only [zero_smul, add_zero] using (differentiableAt_horizField b hΦ).hasFDerivAt
    exact hcomp.comp_hasDerivAt 0 hline
  have hd2 := hXa.inner ℝ hXb
  have heq : fderiv ℝ (fun x => ntk2 Φ x a b) θ V =
      inner ℝ (horizField Φ a θ) (fderiv ℝ (horizField Φ b) θ V) +
      inner ℝ (fderiv ℝ (horizField Φ a) θ V) (horizField Φ b θ) := by
    simpa only [zero_smul, add_zero] using hd1.unique hd2
  rw [heq]
  have h1 : inner ℝ (horizField Φ a θ) (fderiv ℝ (horizField Φ b) θ V) =
      inner ℝ V (rawCoupling Φ θ b a) :=
    inner_fderiv_horizField_symm b hΦ V (horizField Φ a θ)
  have h2 : inner ℝ (fderiv ℝ (horizField Φ a) θ V) (horizField Φ b θ) =
      inner ℝ V (rawCoupling Φ θ a b) := by
    rw [real_inner_comm]
    exact inner_fderiv_horizField_symm a hΦ V (horizField Φ b θ)
  rw [h1, h2, inner_add_right, add_comm]

/-- **C04 Core Identity (Proposition 1)**:
For every vertical vector `V ∈ V_θ = ker DΦ(θ)`,
`(L_V K_θ^{(2)})(a, b) = 2 * ⟪V, S_θ⁺(a, b)⟫_ℝ`. -/
theorem fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F)
    {V : E} (hV : V ∈ vertSpace Φ θ) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 2 * inner ℝ V (vertCouplingPlus Φ θ a b) := by
  rw [fderiv_ntk2_apply hΦ a b V, vertCouplingPlus, inner_smul_right, inner_add_right,
    inner_add_right, vertCoupling, vertCoupling,
    inner_vertProj_of_mem Φ θ hV (rawCoupling Φ θ a b),
    inner_vertProj_of_mem Φ θ hV (rawCoupling Φ θ b a)]
  ring

/-- `S_θ⁺(a, b)` always belongs to the vertical subspace `V_θ`. -/
lemma vertCouplingPlus_mem_vertSpace
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (a b : F) :
    vertCouplingPlus Φ θ a b ∈ vertSpace Φ θ :=
  (vertSpace Φ θ).smul_mem _
    ((vertSpace Φ θ).add_mem
      (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ a b))
      (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ b a)))

/-- **C04 Infinitesimal Equivalence (per pair `a, b`)**:
`S_θ⁺(a, b) = 0 ↔ ∀ V ∈ V_θ, (L_V K_θ^{(2)})(a, b) = 0`. -/
theorem vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b : F) :
    vertCouplingPlus Φ θ a b = 0 ↔
      ∀ V ∈ vertSpace Φ θ, fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 0 := by
  constructor
  · intro hS V hV
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hV, hS, inner_zero_right, mul_zero]
  · intro hall
    have hmem : vertCouplingPlus Φ θ a b ∈ vertSpace Φ θ :=
      vertCouplingPlus_mem_vertSpace Φ θ a b
    have hz := hall (vertCouplingPlus Φ θ a b) hmem
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem] at hz
    have hself : inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ a b) = 0 := by
      linarith
    exact inner_self_eq_zero.mp hself

/-- **C04 Infinitesimal Equivalence (all `a, b : F`)**:
`S_θ⁺ ≡ 0 ↔ ∀ a b, ∀ V ∈ V_θ, (L_V K_θ^{(2)})(a, b) = 0`. -/
theorem forall_vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) :
    (∀ a b : F, vertCouplingPlus Φ θ a b = 0) ↔
      ∀ a b : F, ∀ V ∈ vertSpace Φ θ, fderiv ℝ (fun x => ntk2 Φ x a b) θ V = 0 :=
  ⟨fun h a b => (vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero hΦ a b).mp (h a b),
   fun h a b => (vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero hΦ a b).mpr (h a b)⟩

/-- **C04 Fiber Constancy (→)**:
Along any differentiable curve `γ` lying in a single fiber `Φ(γ(t)) = y₀` on an open preconnected
set `s ⊆ ℝ`, if `Φ` is `C²` and `S_{γ(t)}⁺(a, b) = 0` on `s`, then `K_{γ(t)}^{(2)}(a, b)` is
constant on `s`. -/
theorem ntk2_const_along_vertical_curve
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (γ : ℝ → E) (y₀ a b : F)
    (hγ : ∀ t ∈ s, DifferentiableAt ℝ γ t)
    (hfiber : ∀ t ∈ s, Φ (γ t) = y₀)
    (hΦ : ∀ t ∈ s, ContDiffAt ℝ 2 Φ (γ t))
    (hS : ∀ t ∈ s, vertCouplingPlus Φ (γ t) a b = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ntk2 Φ (γ t₁) a b = ntk2 Φ (γ t₂) a b := by
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => ntk2 Φ (γ τ) a b) 0 t := by
    intro t ht
    have hγt : HasDerivAt γ (deriv γ t) t := (hγ t ht).hasDerivAt
    have hΦ_diff : DifferentiableAt ℝ Φ (γ t) := (hΦ t ht).differentiableAt (by norm_num)
    have hcompΦ : HasDerivAt (fun τ => Φ (γ τ)) (fderiv ℝ Φ (γ t) (deriv γ t)) t :=
      hΦ_diff.hasFDerivAt.comp_hasDerivAt t hγt
    have hev : (fun τ => Φ (γ τ)) =ᶠ[nhds t] (fun _ => y₀) := by
      filter_upwards [hs.mem_nhds ht] with τ hτ
      exact hfiber τ hτ
    have hconstΦ : HasDerivAt (fun τ => Φ (γ τ)) 0 t :=
      (hasDerivAt_const t y₀).congr_of_eventuallyEq hev
    have hVmem : deriv γ t ∈ vertSpace Φ (γ t) := hcompΦ.unique hconstΦ
    have hcompK : HasDerivAt (fun τ => ntk2 Φ (γ τ) a b)
        (fderiv ℝ (fun x => ntk2 Φ x a b) (γ t) (deriv γ t)) t :=
      (differentiableAt_ntk2 (hΦ t ht) a b).hasFDerivAt.comp_hasDerivAt t hγt
    refine hcompK.congr_deriv ?_
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus (hΦ t ht) a b hVmem,
      hS t ht, inner_zero_right, mul_zero]
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

/-- Implicit Function Theorem bridge: at a regular (`C²`, surjective `DΦ(θ)`) point into a
finite-dimensional space `F`, every vertical tangent vector `V ∈ V_θ` is realized as the velocity
at `t = 0` of a local curve `γ` lying inside the fiber `Φ⁻¹({Φ θ})`. -/
theorem exists_fiber_curve_of_surjective_fderiv
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ))
    {V : E} (hV : V ∈ vertSpace Φ θ) :
    ∃ γ : ℝ → E, γ 0 = θ ∧ HasDerivAt γ V 0 ∧ ∀ᶠ t in nhds (0 : ℝ), Φ (γ t) = Φ θ := by
  have hstrict : HasStrictFDerivAt Φ (fderiv ℝ Φ θ) θ :=
    hΦ.hasStrictFDerivAt (by norm_num)
  have hrange : LinearMap.range (fderiv ℝ Φ θ).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  let v : ↥(LinearMap.ker (fderiv ℝ Φ θ).toLinearMap) := ⟨V, hV⟩
  let γ : ℝ → E :=
    fun t => HasStrictFDerivAt.implicitFunction Φ (fderiv ℝ Φ θ) hstrict hrange (Φ θ) (t • v)
  refine ⟨γ, ?_, ?_, ?_⟩
  · dsimp only [γ]
    rw [zero_smul]
    exact hstrict.implicitFunction_apply_image hrange
  · have hφ : HasFDerivAt
        (HasStrictFDerivAt.implicitFunction Φ (fderiv ℝ Φ θ) hstrict hrange (Φ θ))
        (Submodule.subtypeL (LinearMap.ker (fderiv ℝ Φ θ).toLinearMap)) 0 :=
      (hstrict.to_implicitFunction hrange).hasFDerivAt
    have hsm : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hφ0 : HasFDerivAt
        (HasStrictFDerivAt.implicitFunction Φ (fderiv ℝ Φ θ) hstrict hrange (Φ θ))
        (Submodule.subtypeL (LinearMap.ker (fderiv ℝ Φ θ).toLinearMap)) ((0 : ℝ) • v) := by
      simpa only [zero_smul] using hφ
    have hcomp : HasDerivAt γ
        (Submodule.subtypeL (LinearMap.ker (fderiv ℝ Φ θ).toLinearMap) v) 0 :=
      hφ0.comp_hasDerivAt 0 hsm
    exact hcomp
  · have htend : Filter.Tendsto (fun t : ℝ => (Φ θ, t • v)) (nhds (0 : ℝ))
        (nhds (Φ θ, (0 : ↥(LinearMap.ker (fderiv ℝ Φ θ).toLinearMap)))) := by
      have hcont : Continuous (fun t : ℝ => (Φ θ, t • v)) :=
        continuous_const.prodMk (continuous_id.smul continuous_const)
      simpa only [zero_smul] using hcont.tendsto (0 : ℝ)
    exact htend.eventually (hstrict.map_implicitFunction_eq hrange)

/-- **C04 Converse (←) under submersion regularity**:
If `Φ` is `C²` and a submersion (`DΦ(θ)` surjective) at `θ` into a finite-dimensional space `F`,
and `K^{(2)}(·)(a, b)` is locally constant on the fiber `Φ⁻¹({Φ θ})` near `θ`, then
`S_θ⁺(a, b) = 0`. -/
theorem vertCouplingPlus_eq_zero_of_const_on_fiber_of_submersion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E} (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ))
    (hconst : ∀ᶠ x in nhds θ, Φ x = Φ θ → ntk2 Φ x a b = ntk2 Φ θ a b) :
    vertCouplingPlus Φ θ a b = 0 := by
  refine (vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero hΦ a b).mpr ?_
  intro V hV
  rcases exists_fiber_curve_of_surjective_fderiv hΦ hsurj hV with ⟨γ, hγ0, hγd, hγfib⟩
  have hcompK : HasDerivAt (fun t : ℝ => ntk2 Φ (γ t) a b)
      (fderiv ℝ (fun x => ntk2 Φ x a b) θ V) 0 := by
    have hK : HasFDerivAt (fun x => ntk2 Φ x a b) (fderiv ℝ (fun x => ntk2 Φ x a b) θ) (γ 0) := by
      rw [hγ0]; exact (differentiableAt_ntk2 hΦ a b).hasFDerivAt
    exact hK.comp_hasDerivAt 0 hγd
  have hγ_tend : Filter.Tendsto γ (nhds (0 : ℝ)) (nhds θ) := by
    rw [← hγ0]; exact hγd.continuousAt
  have hev : (fun t : ℝ => ntk2 Φ (γ t) a b) =ᶠ[nhds (0 : ℝ)] (fun _ => ntk2 Φ θ a b) := by
    filter_upwards [hγfib, hγ_tend.eventually hconst] with t hft hct
    exact hct hft
  have hconstK : HasDerivAt (fun t : ℝ => ntk2 Φ (γ t) a b) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (ntk2 Φ θ a b)).congr_of_eventuallyEq hev
  exact hcompK.unique hconstK

/-- **C04 Local Submersion Equivalence (Proposition 1)**:
At any regular (`C²`, surjective `DΦ(θ)`) point `θ` into a finite-dimensional space `F`,
`S_θ⁺(a, b) = 0` iff `K^{(2)}(·)(a, b)` has zero first derivative at `t = 0` along every local
fiber curve `γ` (`γ 0 = θ`, differentiable at `0`, `Φ(γ t) = Φ θ` near `0`). -/
theorem vertCouplingPlus_eq_zero_iff_local_fiber_curves_of_submersion
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Φ : E → F} {θ : E} (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ)) :
    vertCouplingPlus Φ θ a b = 0 ↔
      ∀ (γ : ℝ → E), γ 0 = θ → DifferentiableAt ℝ γ 0 →
        (∀ᶠ t in nhds (0 : ℝ), Φ (γ t) = Φ θ) →
        HasDerivAt (fun t => ntk2 Φ (γ t) a b) 0 0 := by
  constructor
  · intro hS γ hγ0 hγd hγfib
    have hΦ_diff : DifferentiableAt ℝ Φ θ := hΦ.differentiableAt (by norm_num)
    have hcompΦ : HasDerivAt (fun t => Φ (γ t)) (fderiv ℝ Φ θ (deriv γ 0)) 0 := by
      have hfd : HasFDerivAt Φ (fderiv ℝ Φ θ) (γ 0) := by
        rw [hγ0]; exact hΦ_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγd.hasDerivAt
    have hconstΦ : HasDerivAt (fun t => Φ (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (Φ θ)).congr_of_eventuallyEq hγfib
    have hVmem : deriv γ 0 ∈ vertSpace Φ θ := hcompΦ.unique hconstΦ
    have hcompK : HasDerivAt (fun t => ntk2 Φ (γ t) a b)
        (fderiv ℝ (fun x => ntk2 Φ x a b) θ (deriv γ 0)) 0 := by
      have hK : HasFDerivAt (fun x => ntk2 Φ x a b) (fderiv ℝ (fun x => ntk2 Φ x a b) θ) (γ 0) := by
        rw [hγ0]; exact (differentiableAt_ntk2 hΦ a b).hasFDerivAt
      exact hK.comp_hasDerivAt 0 hγd.hasDerivAt
    refine hcompK.congr_deriv ?_
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hVmem,
      hS, inner_zero_right, mul_zero]
  · intro hall
    refine (vertCouplingPlus_eq_zero_iff_forall_fderiv_ntk2_eq_zero hΦ a b).mpr ?_
    intro V hV
    rcases exists_fiber_curve_of_surjective_fderiv hΦ hsurj hV with ⟨γ, hγ0, hγd, hγfib⟩
    have hzero := hall γ hγ0 hγd.differentiableAt hγfib
    have hcompK : HasDerivAt (fun t => ntk2 Φ (γ t) a b)
        (fderiv ℝ (fun x => ntk2 Φ x a b) θ V) 0 := by
      have hK : HasFDerivAt (fun x => ntk2 Φ x a b) (fderiv ℝ (fun x => ntk2 Φ x a b) θ) (γ 0) := by
        rw [hγ0]; exact (differentiableAt_ntk2 hΦ a b).hasFDerivAt
      exact hK.comp_hasDerivAt 0 hγd
    exact hcompK.unique hzero

/-- **Function-space evolution equation**:
Along any horizontal gradient flow `θ'(t) = X_u(θ(t))`, the scalarized output evolves strictly
via the NTK: `d/dt ⟪a, Φ(θ(t))⟫ = K_{θ(t)}^{(2)}(a, u)`. -/
theorem hasDerivAt_scalarFun_horizFlow
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} (θ : ℝ → E) (a u : F) (t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hθ : HasDerivAt θ (horizField Φ u (θ t)) t) :
    HasDerivAt (fun τ => scalarFun Φ a (θ τ)) (ntk2 Φ (θ t) a u) t := by
  have hscal : DifferentiableAt ℝ (scalarFun Φ a) (θ t) :=
    (innerSL ℝ a).differentiableAt.comp (θ t) hΦ
  have hcomp := hscal.hasFDerivAt.comp_hasDerivAt t hθ
  refine hcomp.congr_deriv ?_
  rw [fderiv_scalarFun_apply a hΦ, ← inner_horizField_eq_inner_fderiv a hΦ]
  rfl

/-- **C03 + C04 Bridge**: for any 0-homogeneous `C²` map, moving outward along the radial fiber
`V_rad = (W, 0)` changes the NTK at exact rate `L_{V_rad} K_θ^{(2)}(a, b) = -2 K_W^{(2)}(a, b)`. -/
theorem fderiv_ntk2_rad_eq_neg_two_ntk2W
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ (projW θ) = -2 * ntk2W Φ θ a b := by
  have hmem : projW θ ∈ vertSpace Φ θ :=
    euler_zero_homog (hΦ.differentiableAt (by norm_num)) (fun c hc => hhom c hc θ)
  rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem,
    inner_rad_vertCouplingPlus hΦ hhom a b]
  ring

/-! ### Positive Riemannian Submersion Witness & Sharpness Counterexample -/

/-- Squared-norm map `Φ(x) = ‖x‖²` from `ℝ²` to `ℝ` (exact Riemannian submersion on `ℝ² \ {0}`). -/
noncomputable def radialSq (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ x x

/-- Positive witness: `radialSq` has closed NTK `K_x^{(2)}(a, b) = 4ab Φ(x)`, vanishing `S⁺ ≡ 0`
everywhere, non-trivial vertical vector `(0, 1) ∈ V_{(1,0)}`, surjective `DΦ(1, 0)`, and zero
vertical Lie derivative `L_{(0,1)} K^{(2)} = 0`. -/
theorem radialSq_submersion_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let v : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    (∀ x a b, ntk2 radialSq x a b = 4 * a * b * radialSq x) ∧
    (∀ x a b, vertCouplingPlus radialSq x a b = 0) ∧
    (Function.Surjective (fderiv ℝ radialSq θ₀)) ∧
    (v ∈ vertSpace radialSq θ₀ ∧ v ≠ 0) ∧
    (∀ a b, fderiv ℝ (fun x => ntk2 radialSq x a b) θ₀ v = 0) := by
  intro θ₀ v
  have hgrad : ∀ a : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      horizField radialSq a x = (2 * a) • x := by
    intro a x
    have hf : HasFDerivAt radialSq ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x) x := by
      have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y)
          (ContinuousLinearMap.id ℝ _) x := hasFDerivAt_id x
      have hin := hid.inner ℝ hid
      refine hin.congr_fderiv ?_
      ext w
      simp [real_inner_comm, two_mul]
    have hdiff : DifferentiableAt ℝ radialSq x := hf.differentiableAt
    apply ext_inner_right ℝ
    intro w
    rw [inner_horizField_eq_inner_fderiv a hdiff w, hf.fderiv]
    simp [inner_smul_left, RCLike.inner_apply, conj_trivial]
    ring
  have hC2 : ∀ x, ContDiffAt ℝ 2 radialSq x := fun x =>
    (contDiff_id.inner ℝ contDiff_id).contDiffAt
  have hntk : ∀ x a b, ntk2 radialSq x a b = 4 * a * b * radialSq x := by
    intro x a b
    unfold ntk2
    rw [hgrad a x, hgrad b x, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    unfold radialSq
    ring
  have hS : ∀ x a b, vertCouplingPlus radialSq x a b = 0 := by
    intro x a b
    have hraw : ∀ p q : ℝ, rawCoupling radialSq x p q = (4 * p * q) • x := by
      intro p q
      unfold rawCoupling
      have hfun : horizField radialSq p = fun y => (2 * p) • y := funext (hgrad p)
      rw [hfun]
      have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => (2 * p) • y)
          ((2 * p) • ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).const_smul (2 * p)
      rw [hfd.fderiv, hgrad q x]
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      congr 1
      ring
    have hvc : ∀ p q : ℝ, vertCoupling radialSq x p q = 0 := by
      intro p q
      have hmem := vertProj_mem_vertSpace radialSq x (rawCoupling radialSq x p q)
      have hfd_x : HasFDerivAt radialSq ((2 : ℝ) • InnerProductSpace.toDual ℝ _ x) x := by
        have hin := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
        refine hin.congr_fderiv ?_
        ext w; simp [real_inner_comm, two_mul]
      have horth : inner ℝ x (vertCoupling radialSq x p q) = 0 := by
        have hk : fderiv ℝ radialSq x (vertCoupling radialSq x p q) = 0 := hmem
        rw [hfd_x.fderiv] at hk
        simp at hk
        exact hk
      have hself : inner ℝ (vertCoupling radialSq x p q) (vertCoupling radialSq x p q) = 0 := by
        rw [vertCoupling, inner_vertProj_of_mem radialSq x hmem, hraw p q,
          inner_smul_right, real_inner_comm, ← hraw p q]
        exact mul_eq_zero_of_right _ horth
      exact inner_self_eq_zero.mp hself
    unfold vertCouplingPlus
    rw [hvc a b, hvc b a, add_zero, smul_zero]
  have hfd0 : HasFDerivAt radialSq ((2 : ℝ) • InnerProductSpace.toDual ℝ _ θ₀) θ₀ := by
    have hin := (hasFDerivAt_id θ₀).inner ℝ (hasFDerivAt_id θ₀)
    refine hin.congr_fderiv ?_
    ext w; simp [real_inner_comm, two_mul]
  have hsurj : Function.Surjective (fderiv ℝ radialSq θ₀) := by
    intro c
    refine ⟨(c / 2) • θ₀, ?_⟩
    rw [hfd0.fderiv]
    simp only [ContinuousLinearMap.smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, inner_smul_right]
    have hθnorm : inner ℝ θ₀ θ₀ = 1 := by
      simp only [θ₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
      norm_num
    rw [hθnorm]
    ring
  have hv_mem : v ∈ vertSpace radialSq θ₀ := by
    change fderiv ℝ radialSq θ₀ v = 0
    rw [hfd0.fderiv]
    simp [θ₀, v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  have hv_ne : v ≠ 0 := by
    intro h
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) h
    simp [v] at this
  have hL : ∀ a b, fderiv ℝ (fun x => ntk2 radialSq x a b) θ₀ v = 0 := fun a b => by
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus (hC2 θ₀) a b hv_mem,
      hS θ₀ a b, inner_zero_right, mul_zero]
  exact ⟨hntk, hS, hsurj, ⟨hv_mem, hv_ne⟩, hL⟩

/-- Polynomial non-submersion map `Φ(x₀, x₁) = (x₀ x₁ + x₁², x₀)` on `ℝ² → ℝ²`. -/
noncomputable def singularFiberMap (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => match i with
    | 0 => x 0 * x 1 + x 1 ^ 2
    | 1 => x 0

/-- **Sharpness Counterexample**: without submersion regularity (`DΦ(θ)` surjective), the naive
converse "`K^{(2)}` constant on the entire fiber `Φ⁻¹({Φ θ})` ⇒ `S⁺_θ = 0`" is **FALSE**!
For the globally smooth polynomial map `Φ(x₀, x₁) = (x₀ x₁ + x₁², x₀)` at `θ₀ = 0`:
- `Φ⁻¹({Φ 0}) = {0}` (singleton fiber), so `K^{(2)}` is trivially constant on the entire fiber;
- `v = (0, 1) ∈ V_0 = ker DΦ(0)`;
- yet `L_v K^{(2)}(e₁, e₂) = 1 ≠ 0` and hence `S⁺_0(e₁, e₂) ≠ 0`! -/
theorem non_submersion_singleton_fiber_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    (ContDiff ℝ 2 singularFiberMap) ∧
    (∀ x, singularFiberMap x = singularFiberMap 0 → x = 0) ∧
    (∀ x, singularFiberMap x = singularFiberMap 0 →
      ntk2 singularFiberMap x e₁ e₂ = ntk2 singularFiberMap 0 e₁ e₂) ∧
    (e₂ ∈ vertSpace singularFiberMap 0) ∧
    (fderiv ℝ (fun x => ntk2 singularFiberMap x e₁ e₂) 0 e₂ = 1) ∧
    (vertCouplingPlus singularFiberMap 0 e₁ e₂ ≠ 0) := by
  intro e₁ e₂
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 0
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hp0_c : ContDiff ℝ 2 p0 := p0.contDiff
  have hp1_c : ContDiff ℝ 2 p1 := p1.contDiff
  have hf_eq : singularFiberMap = fun x => (p0 x * p1 x + p1 x * p1 x) • e₁ + p0 x • e₂ := by
    funext x; ext i; fin_cases i <;> simp [singularFiberMap, p0, p1, e₁, e₂, sq]
  have hC2 : ContDiff ℝ 2 singularFiberMap := by
    rw [hf_eq]
    exact (((hp0_c.mul hp1_c).add (hp1_c.mul hp1_c)).smul contDiff_const).add
      (hp0_c.smul contDiff_const)
  have hsing : ∀ x, singularFiberMap x = singularFiberMap 0 → x = 0 := by
    intro x hx
    have h0 : x 0 * x 1 + x 1 ^ 2 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) hx
      simpa [singularFiberMap] using this
    have h1 : x 0 = 0 := by
      have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) hx
      simpa [singularFiberMap] using this
    have h1' : x 1 = 0 := by
      rw [h1, zero_mul, zero_add] at h0
      exact sq_eq_zero_iff.mp h0
    ext i; fin_cases i <;> simp [h1, h1']
  have hconst : ∀ x, singularFiberMap x = singularFiberMap 0 →
      ntk2 singularFiberMap x e₁ e₂ = ntk2 singularFiberMap 0 e₁ e₂ :=
    fun x hx => by rw [hsing x hx]
  have hgrad1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      horizField singularFiberMap e₁ x = p1 x • e₁ + (p0 x + 2 * p1 x) • e₂ := by
    intro x
    have hscal : scalarFun singularFiberMap e₁ = fun y => p0 y * p1 y + p1 y * p1 y := by
      funext y
      simp [scalarFun, singularFiberMap, e₁, p0, p1, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, sq]
    have hfd : HasFDerivAt (fun y => p0 y * p1 y + p1 y * p1 y)
        ((p0 x • p1 + p1 x • p0) + (p1 x • p1 + p1 x • p1)) x :=
      (p0.hasFDerivAt.mul p1.hasFDerivAt).add (p1.hasFDerivAt.mul p1.hasFDerivAt)
    have hdiff : DifferentiableAt ℝ singularFiberMap x := hC2.differentiable (by norm_num) x
    apply ext_inner_right ℝ
    intro w
    rw [inner_horizField_eq_inner_fderiv e₁ hdiff w, ← fderiv_scalarFun_apply e₁ hdiff w,
      hscal, hfd.fderiv]
    simp [e₁, e₂, p0, p1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    ring
  have hgrad2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      horizField singularFiberMap e₂ x = e₁ := by
    intro x
    have hscal : scalarFun singularFiberMap e₂ = p0 := by
      funext y
      simp [scalarFun, singularFiberMap, e₂, p0, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two]
    have hdiff : DifferentiableAt ℝ singularFiberMap x := hC2.differentiable (by norm_num) x
    apply ext_inner_right ℝ
    intro w
    rw [inner_horizField_eq_inner_fderiv e₂ hdiff w, ← fderiv_scalarFun_apply e₂ hdiff w,
      hscal, p0.fderiv]
    simp [e₁, p0, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  have hntk : (fun x => ntk2 singularFiberMap x e₁ e₂) = p1 := by
    funext x
    unfold ntk2
    rw [hgrad1 x, hgrad2 x]
    simp [e₁, e₂, p1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  have hL : fderiv ℝ (fun x => ntk2 singularFiberMap x e₁ e₂) 0 e₂ = 1 := by
    rw [hntk, p1.fderiv]
    simp [p1, e₂]
  have hv_mem : e₂ ∈ vertSpace singularFiberMap 0 := by
    change fderiv ℝ singularFiberMap 0 e₂ = 0
    have hfd_f : HasFDerivAt singularFiberMap
        (((p0 0 • p1 + p1 0 • p0) + (p1 0 • p1 + p1 0 • p1)).smulRight e₁ + p0.smulRight e₂) 0 := by
      rw [hf_eq]
      exact (((p0.hasFDerivAt.mul p1.hasFDerivAt).add
        (p1.hasFDerivAt.mul p1.hasFDerivAt)).smul_const e₁).add (p0.hasFDerivAt.smul_const e₂)
    rw [hfd_f.fderiv]
    ext i; fin_cases i <;> simp [p0, p1, e₁, e₂]
  have hS_ne : vertCouplingPlus singularFiberMap 0 e₁ e₂ ≠ 0 := by
    intro hzero
    have heq := fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus
      (hC2.contDiffAt) e₁ e₂ hv_mem
    rw [hL, hzero, inner_zero_right, mul_zero] at heq
    norm_num at heq
  exact ⟨hC2, hsing, hconst, hv_mem, hL, hS_ne⟩

end TheoryLab.NNSubRiemannian
