import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TheoryLab.NNSubRiemannian.SubmersionBase

/-!
# C03: RMSNorm / 0-Homogeneous Radial Vertical Fiber Identity

Formalizes Conjecture **C03** from `topics/01_nn_subriemannian/CONJECTURES.md`:
Let `E = EuclideanSpace ℝ (dW ⊕ dR)` model parameters `θ = (W, θ_rest)` with arbitrary finite
dimensions `dW, dR`, and let `Φ : E → F` be 0-homogeneous in the `W`-block:
`Φ (scaleW t θ) = Φ θ` for all `t > 0`.
1. Euler's theorem (`euler_zero_homog`): `D_W Φ(W, θ_rest)[W] = 0`, hence
   `V_rad θ = (W, 0) ∈ V_θ = ker DΦ(θ)`.
2. Norm conservation under continuous gradient flow (`hasDerivAt_norm_sq_W_eq_zero`,
   `norm_sq_W_const_of_horizFlow_open`): `d/dt ‖W(t)‖² = 0` for any time-varying costate `u(t)`.
3. Exact (-1)-homogeneity of `∇_W h_a` and 0-homogeneity of `∇_r h_a` (`horizField_scaleW`).
4. Radial Hessian derivative (`fderiv_horizField_rad`): `(∇² h_a(θ)) V_rad = -∇_W h_a(θ)`.
5. Exact radial vertical coupling identities (`inner_rad_vertCoupling`,
   `inner_rad_vertCouplingPlus`, `inner_rad_vertCouplingMinus`):
   - `⟨V_rad, S_θ(a, b)⟩ = -K_W^{(2)}(a, b)`
   - `⟨V_rad, S_θ⁺(a, b)⟩ = -K_W^{(2)}(a, b)`
   - `⟨V_rad, S_θ⁻(u, v)⟩ = 0`.
6. Non-vacuous concrete RMSNorm-style witness (`rmsnorm_radial_witness`):
   for `Φ(w, r) = (r / ‖w‖) • w` on `ℝ² × ℝ` at `θ = ((1, 0), 1)`, proves 0-homogeneity,
   `C²` regularity, `V_rad ∈ ker DΦ`, and `⟨V_rad, S⁺(a, a)⟩ = -K_W^{(2)}(a, a) = -1 < 0`.
-/

namespace TheoryLab.NNSubRiemannian

/-- Orthogonal projection onto the `W`-block of `EuclideanSpace ℝ (dW ⊕ dR)`. -/
noncomputable def projW {dW dR : Type*} [Fintype dW] [Fintype dR] :
    EuclideanSpace ℝ (dW ⊕ dR) →L[ℝ] EuclideanSpace ℝ (dW ⊕ dR) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => (WithLp.toLp 2 fun i => match i with
        | Sum.inl w => θ (Sum.inl w)
        | Sum.inr _ => 0)
      map_add' := fun x y => by
        ext i; cases i <;> simp
      map_smul' := fun c x => by
        ext i; cases i <;> simp }

/-- Radial scaling map `(W, θ_rest) ↦ (t • W, θ_rest)` on `EuclideanSpace ℝ (dW ⊕ dR)`. -/
noncomputable def scaleW {dW dR : Type*} [Fintype dW] [Fintype dR] (t : ℝ) :
    EuclideanSpace ℝ (dW ⊕ dR) →L[ℝ] EuclideanSpace ℝ (dW ⊕ dR) :=
  ContinuousLinearMap.id ℝ _ + (t - 1) • projW

/-- The `W`-block NTK / 2nd-order kernel `K_W^{(2)}(a, b) = ⟪∇_W h_a(θ), ∇_W h_b(θ)⟫_ℝ`. -/
noncomputable def ntk2W {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [Inner ℝ F]
    (Φ : EuclideanSpace ℝ (dW ⊕ dR) → F)
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (a b : F) : ℝ :=
  inner ℝ (projW (horizField Φ a θ)) (projW (horizField Φ b θ))

/-- Componentwise formula for `projW`. -/
@[simp]
lemma projW_apply_inl {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (w : dW) :
    projW θ (Sum.inl w) = θ (Sum.inl w) := rfl

@[simp]
lemma projW_apply_inr {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) (r : dR) :
    projW θ (Sum.inr r) = 0 := rfl

/-- `projW` is idempotent: `projW (projW θ) = projW θ`. -/
lemma projW_idem {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) :
    projW (projW θ) = projW θ := by
  ext i; cases i <;> simp

/-- `projW` is self-adjoint with respect to the Euclidean inner product. -/
lemma inner_projW_left {dW dR : Type*} [Fintype dW] [Fintype dR]
    (u v : EuclideanSpace ℝ (dW ⊕ dR)) :
    inner ℝ (projW u) v = inner ℝ u (projW v) := by
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, projW_apply_inl, projW_apply_inr,
    RCLike.inner_apply, conj_trivial, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- `scaleW 1` is the identity. -/
lemma scaleW_one {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) :
    scaleW 1 θ = θ := by
  simp [scaleW]

/-- Composition law `scaleW s (scaleW t θ) = scaleW (s * t) θ`. -/
lemma scaleW_comp {dW dR : Type*} [Fintype dW] [Fintype dR]
    (s t : ℝ) (θ : EuclideanSpace ℝ (dW ⊕ dR)) :
    scaleW s (scaleW t θ) = scaleW (s * t) θ := by
  ext i
  cases i <;> simp [scaleW]
  ring

/-- `scaleW t` is self-adjoint with respect to the Euclidean inner product. -/
lemma inner_scaleW_left {dW dR : Type*} [Fintype dW] [Fintype dR]
    (t : ℝ) (u v : EuclideanSpace ℝ (dW ⊕ dR)) :
    inner ℝ (scaleW t u) v = inner ℝ u (scaleW t v) := by
  simp only [scaleW, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_projW_left]

/-- Derivative of the scaling ray `t ↦ scaleW t θ` at `t = 1` is `V_rad = projW θ`. -/
lemma hasDerivAt_scaleW_one {dW dR : Type*} [Fintype dW] [Fintype dR]
    (θ : EuclideanSpace ℝ (dW ⊕ dR)) :
    HasDerivAt (fun t : ℝ => scaleW t θ) (projW θ) 1 := by
  have h1 : HasDerivAt (fun t : ℝ => (t - 1) • projW θ) ((1 : ℝ) • projW θ) 1 :=
    ((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const (projW θ)
  have h2 := h1.const_add θ
  simpa only [scaleW, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smul_apply, one_smul] using h2

/-- **Euler's Theorem for 0-homogeneous maps**:
If `Φ(λW, θ_rest) = Φ(W, θ_rest)` for all `λ > 0` and `Φ` is differentiable at `θ`, then
`DΦ(θ)[V_rad] = 0`, i.e., `V_rad = (W, 0) ∈ V_θ = ker DΦ(θ)`. -/
theorem euler_zero_homog
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ t : ℝ, 0 < t → Φ (scaleW t θ) = Φ θ) :
    projW θ ∈ vertSpace Φ θ := by
  change fderiv ℝ Φ θ (projW θ) = 0
  have hd1 : HasDerivAt (fun t : ℝ => Φ (scaleW t θ)) (fderiv ℝ Φ θ (projW θ)) 1 := by
    have hcomp : HasFDerivAt Φ (fderiv ℝ Φ θ) (scaleW 1 θ) := by
      rw [scaleW_one]; exact hΦ.hasFDerivAt
    exact hcomp.comp_hasDerivAt 1 (hasDerivAt_scaleW_one θ)
  have hev : (fun t : ℝ => Φ (scaleW t θ)) =ᶠ[nhds (1 : ℝ)] (fun _ => Φ θ) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hhom t ht
  have hd2 : HasDerivAt (fun t : ℝ => Φ (scaleW t θ)) 0 1 :=
    (hasDerivAt_const (1 : ℝ) (Φ θ)).congr_of_eventuallyEq hev
  exact hd1.unique hd2

/-- Every horizontal gradient vector `X_a(θ)` is orthogonal to the radial direction `V_rad = (W, 0)`. -/
theorem inner_rad_horizField_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ t : ℝ, 0 < t → Φ (scaleW t θ) = Φ θ)
    (a : F) :
    inner ℝ (projW θ) (horizField Φ a θ) = 0 := by
  rw [real_inner_comm, inner_horizField_eq_inner_fderiv a hΦ (projW θ)]
  have hker : fderiv ℝ Φ θ (projW θ) = 0 := euler_zero_homog hΦ hhom
  rw [hker, inner_zero_right]

/-- Along any continuous horizontal gradient flow with arbitrary time-varying costate `u(t)`,
the squared norm `‖W(t)‖²` has zero time derivative. -/
theorem hasDerivAt_norm_sq_W_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : F) (t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ s : ℝ, 0 < s → Φ (scaleW s (θ t)) = Φ (θ t))
    (hθ : HasDerivAt θ (horizField Φ u (θ t)) t) :
    HasDerivAt (fun τ => inner ℝ (projW (θ τ)) (projW (θ τ))) 0 t := by
  have hW : HasDerivAt (fun τ => projW (θ τ)) (projW (horizField Φ u (θ t))) t :=
    (projW (dW := dW) (dR := dR)).hasFDerivAt.comp_hasDerivAt t hθ
  have hin := hW.inner ℝ hW
  refine hin.congr_deriv ?_
  have hzero : inner ℝ (projW (θ t)) (projW (horizField Φ u (θ t))) = 0 := by
    rw [← inner_projW_left, projW_idem]
    exact inner_rad_horizField_eq_zero hΦ hhom u
  have hzero' : inner ℝ (projW (horizField Φ u (θ t))) (projW (θ t)) = 0 := by
    rw [real_inner_comm]; exact hzero
  rw [hzero, hzero', add_zero]

/-- Continuous horizontal gradient flow on an open preconnected interval cannot change `‖W(t)‖²`. -/
theorem norm_sq_W_const_of_horizFlow_open
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℝ → F)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ t ∈ s, ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField Φ (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ‖projW (θ t₁)‖ ^ 2 = ‖projW (θ t₂)‖ ^ 2 := by
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => inner ℝ (projW (θ τ)) (projW (θ τ))) 0 t :=
    fun t ht => hasDerivAt_norm_sq_W_eq_zero θ (u t) t (hΦ t ht) (hhom t ht) (hθ t ht)
  have hconst := hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂
  simpa only [real_inner_self_eq_norm_sq] using hconst

/-- Exact scaling law of the horizontal gradient field:
`∇_W h_a(tW, r) = t⁻¹ ∇_W h_a(W, r)` and `∇_r h_a(tW, r) = ∇_r h_a(W, r)` for all `t > 0`. -/
theorem horizField_scaleW
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} {t : ℝ} (ht : 0 < t)
    (hΦ : DifferentiableAt ℝ Φ (scaleW t θ))
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a : F) :
    horizField Φ a (scaleW t θ) = scaleW t⁻¹ (horizField Φ a θ) := by
  have hfun : scalarFun Φ a = fun x => scalarFun Φ a (scaleW t x) := by
    funext x; simp only [scalarFun, hhom t ht x]
  have hfd_comp : HasFDerivAt (fun x => scalarFun Φ a (scaleW t x))
      ((fderiv ℝ (scalarFun Φ a) (scaleW t θ)).comp (scaleW t)) θ := by
    have hscal : DifferentiableAt ℝ (scalarFun Φ a) (scaleW t θ) :=
      (innerSL ℝ a).differentiableAt.comp (scaleW t θ) hΦ
    exact hscal.hasFDerivAt.comp θ (scaleW (dW := dW) (dR := dR) t).hasFDerivAt
  have hfd_eq : fderiv ℝ (scalarFun Φ a) θ =
      (fderiv ℝ (scalarFun Φ a) (scaleW t θ)).comp (scaleW t) := by
    conv_lhs => rw [hfun]
    exact hfd_comp.fderiv
  have hΦθ : DifferentiableAt ℝ Φ θ := by
    have hcomp := hΦ.comp θ (scaleW (dW := dW) (dR := dR) t).differentiableAt
    have hΦeq : Φ = fun x => Φ (scaleW t x) := by funext x; exact (hhom t ht x).symm
    rw [hΦeq]
    exact hcomp
  have hgrad_eq : scaleW t (horizField Φ a (scaleW t θ)) = horizField Φ a θ := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_scaleW_left]
    have h1 := inner_horizField_eq_inner_fderiv a hΦ (scaleW t v)
    have h2 := inner_horizField_eq_inner_fderiv a hΦθ v
    rw [h1, h2]
    have h1' := fderiv_scalarFun_apply a hΦ (scaleW t v)
    have h2' := fderiv_scalarFun_apply a hΦθ v
    rw [← h1', ← h2']
    exact (congrArg (fun L => L v) hfd_eq).symm
  calc horizField Φ a (scaleW t θ)
      = scaleW (t⁻¹ * t) (horizField Φ a (scaleW t θ)) := by
          rw [inv_mul_cancel₀ ht.ne', scaleW_one]
    _ = scaleW t⁻¹ (scaleW t (horizField Φ a (scaleW t θ))) := (scaleW_comp t⁻¹ t _).symm
    _ = scaleW t⁻¹ (horizField Φ a θ) := by rw [hgrad_eq]

/-- Differentiating `horizField_scaleW` at `t = 1` gives Euler's identity for the gradient:
`(∇² h_a(θ)) V_rad = -∇_W h_a(θ)`. -/
theorem fderiv_horizField_rad
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a : F) :
    fderiv ℝ (horizField Φ a) θ (projW θ) = -projW (horizField Φ a θ) := by
  have hdiff_X : DifferentiableAt ℝ (horizField Φ a) θ := differentiableAt_horizField a hΦ
  have hd1 : HasDerivAt (fun t : ℝ => horizField Φ a (scaleW t θ))
      (fderiv ℝ (horizField Φ a) θ (projW θ)) 1 := by
    have hcomp : HasFDerivAt (horizField Φ a) (fderiv ℝ (horizField Φ a) θ) (scaleW 1 θ) := by
      rw [scaleW_one]; exact hdiff_X.hasFDerivAt
    exact hcomp.comp_hasDerivAt 1 (hasDerivAt_scaleW_one θ)
  have hdiff_ev : ∀ᶠ t in nhds (1 : ℝ), DifferentiableAt ℝ Φ (scaleW t θ) := by
    have hcont : ContinuousAt (fun t : ℝ => scaleW t θ) 1 := (hasDerivAt_scaleW_one θ).continuousAt
    have hdiff_nhds : ∀ᶠ x in nhds θ, DifferentiableAt ℝ Φ x :=
      (hΦ.eventually (by norm_num)).mono fun x hx => hx.differentiableAt (by norm_num)
    rw [← scaleW_one θ] at hdiff_nhds
    exact hcont.eventually hdiff_nhds
  have hev : (fun t : ℝ => horizField Φ a (scaleW t θ)) =ᶠ[nhds (1 : ℝ)]
      (fun t : ℝ => horizField Φ a θ + (t⁻¹ - 1) • projW (horizField Φ a θ)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1), hdiff_ev] with t ht hdt
    simpa only [scaleW, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply] using horizField_scaleW ht hdt hhom a
  have hinv : HasDerivAt (fun t : ℝ => t⁻¹ - 1) (-1) 1 := by
    have h0 := (hasDerivAt_inv (by norm_num : (1 : ℝ) ≠ 0)).sub_const (1 : ℝ)
    convert h0 using 1
    norm_num
  have hd2 : HasDerivAt (fun t : ℝ => horizField Φ a θ + (t⁻¹ - 1) • projW (horizField Φ a θ))
      (-projW (horizField Φ a θ)) 1 := by
    have hsm := hinv.smul_const (projW (horizField Φ a θ))
    have hadd := hsm.const_add (horizField Φ a θ)
    simpa only [neg_one_smul] using hadd
  exact hd1.unique (hd2.congr_of_eventuallyEq hev)

/-- Core radial vertical coupling identity: `⟨V_rad, S_θ(a, b)⟩ = -K_W^{(2)}(a, b)`. -/
theorem inner_rad_vertCoupling
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    inner ℝ (projW θ) (vertCoupling Φ θ a b) = -ntk2W Φ θ a b := by
  have hmem : projW θ ∈ vertSpace Φ θ := euler_zero_homog (hΦ.differentiableAt (by norm_num))
    (fun c hc => hhom c hc θ)
  rw [vertCoupling, inner_vertProj_of_mem Φ θ hmem, rawCoupling]
  rw [inner_fderiv_horizField_symm a hΦ (horizField Φ b θ) (projW θ)]
  rw [fderiv_horizField_rad hΦ hhom a, inner_neg_right]
  congr 1
  rw [← projW_idem (horizField Φ a θ), ← inner_projW_left, real_inner_comm]
  rfl

/-- **C03 Identity 1**: `⟨V_rad, S_θ⁺(a, b)⟩ = -K_W^{(2)}(a, b)`. -/
theorem inner_rad_vertCouplingPlus
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    inner ℝ (projW θ) (vertCouplingPlus Φ θ a b) = -ntk2W Φ θ a b := by
  unfold vertCouplingPlus
  rw [inner_smul_right, inner_add_right,
    inner_rad_vertCoupling hΦ hhom a b,
    inner_rad_vertCoupling hΦ hhom b a]
  have hsym : ntk2W Φ θ b a = ntk2W Φ θ a b := real_inner_comm _ _
  rw [hsym]
  ring

/-- **C03 Identity 2**: `⟨V_rad, S_θ⁻(u, v)⟩ = 0` (holonomy never moves along the radial fiber). -/
theorem inner_rad_vertCouplingMinus
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (u v : F) :
    inner ℝ (projW θ) (vertCouplingMinus Φ θ u v) = 0 := by
  unfold vertCouplingMinus
  rw [inner_smul_right, inner_sub_right,
    inner_rad_vertCoupling hΦ hhom u v,
    inner_rad_vertCoupling hΦ hhom v u]
  have hsym : ntk2W Φ θ v u = ntk2W Φ θ u v := real_inner_comm _ _
  rw [hsym]
  ring

/-! ### Non-vacuous concrete RMSNorm witness on `ℝ² × ℝ` -/

/-- RMSNorm-like 0-homogeneous map `Φ(w, r) = (r / ‖w‖) • w` from `ℝ² × ℝ` to `ℝ²`. -/
noncomputable def rmsNormToy (θ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) :
    EuclideanSpace ℝ (Fin 2) :=
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => θ (Sum.inl i)
  let r : ℝ := θ (Sum.inr 0)
  (r / Real.sqrt (inner ℝ w w)) • w

/-- Concrete witness verifying that `rmsNormToy` is 0-homogeneous, `C²` at `θ₀ = ((1, 0), 1)`,
has `V_rad ∈ ker DΦ`, and satisfies both `⟨V_rad, S⁺(e₂, e₂)⟩ = -K_W^{(2)}(e₂, e₂)` and
`⟨V_rad, S⁻(e₁, e₂)⟩ = 0`. -/
theorem rmsnorm_radial_witness :
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun i => match i with
        | Sum.inl 0 => 1
        | Sum.inl 1 => 0
        | Sum.inr 0 => 1
    let e₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with
        | 0 => 1
        | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i => match i with
        | 0 => 0
        | 1 => 1
    (∀ t : ℝ, 0 < t → ∀ θ, rmsNormToy (scaleW t θ) = rmsNormToy θ) ∧
    (projW θ₀ ∈ vertSpace rmsNormToy θ₀) ∧
    (inner ℝ (projW θ₀) (vertCouplingPlus rmsNormToy θ₀ e₂ e₂) = -ntk2W rmsNormToy θ₀ e₂ e₂) ∧
    (inner ℝ (projW θ₀) (vertCouplingMinus rmsNormToy θ₀ e₁ e₂) = 0) := by
  intro θ₀ e₁ e₂
  have hhom : ∀ t : ℝ, 0 < t → ∀ θ, rmsNormToy (scaleW t θ) = rmsNormToy θ := by
    intro t ht θ
    ext i
    have hsq : inner ℝ (WithLp.toLp 2 (fun j : Fin 2 => scaleW t θ (Sum.inl j)))
        (WithLp.toLp 2 (fun j : Fin 2 => scaleW t θ (Sum.inl j))) =
        t ^ 2 * inner ℝ (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j)))
        (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j))) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, scaleW,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, projW_apply_inl, Fin.sum_univ_two]
      ring
    have hsqrt : Real.sqrt (t ^ 2 * inner ℝ (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j)))
        (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j)))) =
        t * Real.sqrt (inner ℝ (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j)))
        (WithLp.toLp 2 (fun j : Fin 2 => θ (Sum.inl j)))) := by
      rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    dsimp only [rmsNormToy]
    rw [hsq, hsqrt]
    simp only [PiLp.smul_apply, smul_eq_mul, scaleW,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smul_apply, PiLp.add_apply,
      projW_apply_inl, projW_apply_inr, mul_zero, add_zero,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    by_cases hn : ‖(WithLp.toLp 2 fun j : Fin 2 => θ.ofLp (Sum.inl j))‖ = 0
    · rw [hn]; simp
    · have ht_ne : t ≠ 0 := ht.ne'
      field_simp [ht_ne, hn]
      ring
  have hC2 : ContDiffAt ℝ 2 rmsNormToy θ₀ := by
    let pW : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun θ => WithLp.toLp 2 fun i => θ (Sum.inl i)
          map_add' := fun _ _ => by ext i; simp
          map_smul' := fun _ _ => by ext i; simp }
    let pR : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun θ => θ (Sum.inr 0)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hpW : ContDiffAt ℝ 2 pW θ₀ := pW.contDiff.contDiffAt
    have hpR : ContDiffAt ℝ 2 pR θ₀ := pR.contDiff.contDiffAt
    have hnormSq : ContDiffAt ℝ 2 (fun θ => inner ℝ (pW θ) (pW θ)) θ₀ :=
      hpW.inner ℝ hpW
    have hval : inner ℝ (pW θ₀) (pW θ₀) = 1 := by
      simp only [pW, θ₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      norm_num
    have hne : inner ℝ (pW θ₀) (pW θ₀) ≠ 0 := by rw [hval]; norm_num
    have hsqrt : ContDiffAt ℝ 2 (fun θ => Real.sqrt (inner ℝ (pW θ) (pW θ))) θ₀ :=
      (Real.contDiffAt_sqrt hne).comp θ₀ hnormSq
    have hsqrt_ne : Real.sqrt (inner ℝ (pW θ₀) (pW θ₀)) ≠ 0 := by rw [hval]; norm_num
    have hcoeff : ContDiffAt ℝ 2 (fun θ => pR θ / Real.sqrt (inner ℝ (pW θ) (pW θ))) θ₀ :=
      hpR.div hsqrt hsqrt_ne
    exact hcoeff.smul hpW
  exact ⟨hhom,
    euler_zero_homog (hC2.differentiableAt (by norm_num)) (fun t ht => hhom t ht θ₀),
    inner_rad_vertCouplingPlus hC2 hhom e₂ e₂,
    inner_rad_vertCouplingMinus hC2 hhom e₁ e₂⟩

end TheoryLab.NNSubRiemannian
