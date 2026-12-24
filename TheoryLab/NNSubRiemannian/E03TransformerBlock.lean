import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.E01TwoLayerNonlinear

/-!
# E03: Full Pre-Norm Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`)

Formalizes Tier-2 exploration **E03** from `topics/01_nn_subriemannian/CONJECTURES.md`:
builds a genuine finite-dimensional multi-token Pre-Norm Transformer block with learnable RMSNorm
scales `(γ₁, γ₂)`, single-head softmax self-attention `(W_Q, W_K, W_V, W_O)` with optional QK-Norm,
SwiGLU MLP `(W_g, W_u, W_d)`, and both residual skip connections:
```
  Z = X + Attn(γ₁ ⊙ RMSNorm(X); W_Q, W_K, W_V, W_O, useQKNorm)
  Y = Z + SwiGLU(γ₂ ⊙ RMSNorm(Z); W_g, W_u, W_d)
```
and proves exactly which components generate **balance conservation / gauge holonomy** versus
**radial scaling / activation-curvature holonomy**:

1. **Residual skip invariance (`horizField_addConst`, `vertCouplingPlus_addConst`,
   `vertCouplingMinus_addConst`)** vs. **post-residual RMSNorm breaking 0-homogeneity
   (`residual_breaks_rmsnorm_radial_homog`)**: a single skip connection leaves `V_θ, K^{(2)}, S⁺, S⁻`
   untouched, while feeding a nonzero residual `x + w` into a subsequent RMSNorm destroys exact
   0-homogeneity in `w` (explaining why Pre-Norm `W_O` lacks a radial fiber whereas QK-Norm has one).
2. **Smooth building blocks**:
   - `rmsNormVec`: exact `ε = 0` 0-homogeneity (`rmsNormVec_scale`) and `C²` away from `0`
     (`contDiffAt_rmsNormVec`).
   - `softmaxVec`: positivity, sum-to-1, global `C²`, exact logit shift invariance
     (`softmaxVec_add_const`), and 2-token sigmoid reduction `softmax2_eq_sigmoid` with
     curvature `σ''(z) = σ(z)(1 - σ(z))(1 - 2σ(z))` (vanishing at uniform attention `z = 0`).
   - `silu`: global `C²`, `silu'(0) = 1/2`, `silu''(0) = 1/2 > 0`, `silu''(1) > 0`, and
     non-0-homogeneity (`silu_not_zero_homog`).
3. **General pullback bilinear conservation (`bilinBlock_imbalance_const_open`)**:
   reusing C01 (`realize_adjoint`, `hasDerivAt_imbalance_entry_eq_zero`), any two disjoint matrix
   blocks `(A, B)` inside an arbitrarily nonlinear network `Φ(θ) = Ψ(B A, θ_rest)` preserve
   `C = A Aᵀ - Bᵀ B` identically along continuous gradient flow with arbitrary time-varying costates.
4. **Full Transformer Block Conservation Laws** (arbitrary `T, d, d_k, d_v, m`, scale `τ`, `γ₁, γ₂`,
   arbitrary input `X`, arbitrary time-varying costate `u(t)`):
   - **OV circuit** (`fullTransformerBlock_OV_imbalance_const`): `W_V W_Vᵀ - W_Oᵀ W_O` conserved for
     both `useQKNorm = false` and `useQKNorm = true`.
   - **QK circuit** (`fullTransformerBlock_QK_imbalance_const`): when `useQKNorm = false`,
     `W_K W_Kᵀ - W_Q W_Qᵀ` is conserved.
   - **SwiGLU per-neuron balance** (`fullTransformerBlock_swiglu_balance_const`): for every hidden
     neuron `j : Fin m`, `‖w_{u,j}‖² - ‖w_{d,j}‖²` is conserved.
5. **Full Transformer Block QK-Norm Radial Fiber Theorems** (when `useQKNorm = true`):
   - `fullTransformerBlock_Q_radial_subriemannian` (and `_K_`): `V_{rad,Q} ∈ V_θ`, continuous norm
     conservation `‖W_Q(t)‖_F² = const`, `⟨V_{rad,Q}, S⁺⟩ = -K_{W_Q}^{(2)}`, `⟨V_{rad,Q}, S⁻⟩ = 0`,
     `L_{V_{rad,Q}} K^{(2)} = -2 K_{W_Q}^{(2)}`, and `⟨V_{rad,Q}, [X_u, X_v]⟩ = 0` (reusing C03–C05!).
6. **Non-vacuous concrete witnesses**:
   - `fullTransformerBlock_Q_radial_witness`: explicit `T=2, d=2, d_k=2, d_v=2, m=1` QK-Norm block
     proving `ContDiffAt ℝ 2`, `ntk2W > 0`, hence `⟨V_{rad,Q}, S⁺⟩ < 0` and `⟨V_{rad,Q}, S⁻⟩ = 0`.
   - `swiglu_gate_silu_holonomy_witness`: reusing E01 (`twoLayerNet silu X`), proves exact
     closed-form SwiGLU SiLU-gate holonomy
     `⟨S⁺(e₀, e₁), S⁻(e₀, e₁)⟩ = p⁴(5 - 3p)(1 - p)(3 - 2p) / (16(g₁² + p²)) > 0` where
     `p = sigmoid 1 ∈ (0, 1)` (no numerical approximation of `exp 1` needed!).
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Residual Skip Connection Invariance & Coordinate Reindexing Helpers -/

section ResidualAndReindex

/-- Adding a constant residual skip `x₀` leaves `fderiv` unchanged. -/
lemma fderiv_addConst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) :
    fderiv ℝ (fun x => x₀ + Φ x) θ = fderiv ℝ Φ θ := by
  exact fderiv_const_add (x := θ) x₀

/-- Adding a constant residual skip `x₀` leaves `horizField` unchanged. -/
theorem horizField_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (a : F) (θ : E) :
    horizField (fun x => x₀ + Φ x) a θ = horizField Φ a θ := by
  unfold horizField gradient scalarFun
  congr 1
  have hfun : (fun x => inner ℝ a (x₀ + Φ x)) =
      fun x => inner ℝ a x₀ + inner ℝ a (Φ x) := by
    funext x; exact inner_add_right a x₀ (Φ x)
  rw [hfun, fderiv_const_add]

/-- Adding a constant residual skip `x₀` leaves `ntk2` unchanged. -/
theorem ntk2_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    ntk2 (fun x => x₀ + Φ x) θ a b = ntk2 Φ θ a b := by
  simp only [ntk2, horizField_addConst]

/-- Adding a constant residual skip `x₀` leaves `vertSpace` unchanged. -/
theorem vertSpace_addConst {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) :
    vertSpace (fun x => x₀ + Φ x) θ = vertSpace Φ θ := by
  simp only [vertSpace, fderiv_addConst]

/-- Adding a constant residual skip `x₀` leaves `vertProj` unchanged. -/
theorem vertProj_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (v : E) :
    vertProj (fun x => x₀ + Φ x) θ v = vertProj Φ θ v := by
  simp only [vertProj, vertSpace_addConst]

/-- Adding a constant residual skip `x₀` leaves `vertCouplingPlus` unchanged. -/
theorem vertCouplingPlus_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    vertCouplingPlus (fun x => x₀ + Φ x) θ a b = vertCouplingPlus Φ θ a b := by
  have hhf : ∀ c : F, horizField (fun x => x₀ + Φ x) c = horizField Φ c := by
    intro c; funext x; exact horizField_addConst x₀ Φ c x
  simp only [vertCouplingPlus, vertCoupling, rawCoupling, vertProj_addConst, hhf]

/-- Adding a constant residual skip `x₀` leaves `vertCouplingMinus` unchanged. -/
theorem vertCouplingMinus_addConst {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x₀ : F) (Φ : E → F) (θ : E) (a b : F) :
    vertCouplingMinus (fun x => x₀ + Φ x) θ a b = vertCouplingMinus Φ θ a b := by
  have hhf : ∀ c : F, horizField (fun x => x₀ + Φ x) c = horizField Φ c := by
    intro c; funext x; exact horizField_addConst x₀ Φ c x
  simp only [vertCouplingMinus, vertCoupling, rawCoupling, vertProj_addConst, hhf]

/-- Reindexing linear isometry equivalence between finite Euclidean spaces. -/
def reindexEucl {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    EuclideanSpace ℝ α ≃ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toFun x := WithLp.toLp 2 fun b => x (e.symm b)
  invFun y := WithLp.toLp 2 fun a => y (e a)
  left_inv x := by ext a; simp
  right_inv y := by ext b; simp
  map_add' x y := by ext b; simp
  map_smul' c x := by ext b; simp
  norm_map' x := by
    have hsq : inner ℝ (WithLp.toLp 2 fun b => x (e.symm b))
        (WithLp.toLp 2 fun b => x (e.symm b)) = inner ℝ x x := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact e.symm.sum_comp fun a => x a * x a
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact hsq

@[simp]
lemma reindexEucl_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (x : EuclideanSpace ℝ α) (b : β) :
    reindexEucl e x b = x (e.symm b) := rfl

@[simp]
lemma reindexEucl_symm_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (y : EuclideanSpace ℝ β) (a : α) :
    (reindexEucl e).symm y a = y (e a) := rfl

/-- `horizField` is equivariant under any linear isometry equivalence `e : E₁ ≃ₗᵢ[ℝ] E₂`. -/
lemma horizField_comp_linearIsometryEquiv
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (Φ : E₂ → F) (a : F) (θ : E₁)
    (hΦ : DifferentiableAt ℝ Φ (e θ)) :
    horizField (fun x => Φ (e x)) a θ = e.symm (horizField Φ a (e θ)) := by
  have he_diff : DifferentiableAt ℝ (fun x => e x) θ :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
  have hcomp_diff : DifferentiableAt ℝ (fun x => Φ (e x)) θ := hΦ.comp θ he_diff
  apply ext_inner_right ℝ
  intro v
  rw [inner_horizField_eq_inner_fderiv a hcomp_diff v]
  have hfd : fderiv ℝ (fun x => Φ (e x)) θ v = fderiv ℝ Φ (e θ) (e v) := by
    have hc : HasFDerivAt (fun x => Φ (e x))
        ((fderiv ℝ Φ (e θ)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) θ :=
      hΦ.hasFDerivAt.comp θ e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hc.fderiv]; rfl
  rw [hfd, ← inner_horizField_eq_inner_fderiv a hΦ (e v)]
  rw [← e.inner_map_map (e.symm (horizField Φ a (e θ))) v, e.apply_symm_apply]

/-- `vertSpace` pulls back cleanly under any linear isometry equivalence. -/
lemma mem_vertSpace_comp_linearIsometryEquiv
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (Φ : E₂ → F) (θ : E₁) (v : E₁)
    (hΦ : DifferentiableAt ℝ Φ (e θ)) :
    v ∈ vertSpace (fun x => Φ (e x)) θ ↔ e v ∈ vertSpace Φ (e θ) := by
  change fderiv ℝ (fun x => Φ (e x)) θ v = 0 ↔ fderiv ℝ Φ (e θ) (e v) = 0
  have hc : HasFDerivAt (fun x => Φ (e x))
      ((fderiv ℝ Φ (e θ)).comp e.toContinuousLinearEquiv.toContinuousLinearMap) θ :=
    hΦ.hasFDerivAt.comp θ e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  rw [hc.fderiv]; rfl

/-- `vertProj` is equivariant under any linear isometry equivalence. -/
lemma vertProj_comp_linearIsometryEquiv
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (Φ : E₂ → F) (θ : E₁) (w : E₁)
    (hΦ : DifferentiableAt ℝ Φ (e θ)) :
    vertProj (fun x => Φ (e x)) θ w = e.symm (vertProj Φ (e θ) (e w)) := by
  have hmem : e.symm (vertProj Φ (e θ) (e w)) ∈ vertSpace (fun x => Φ (e x)) θ := by
    rw [mem_vertSpace_comp_linearIsometryEquiv e Φ θ _ hΦ, e.apply_symm_apply]
    exact vertProj_mem_vertSpace Φ (e θ) (e w)
  have hmem_orth : w - e.symm (vertProj Φ (e θ) (e w)) ∈
      (vertSpace (fun x => Φ (e x)) θ)ᗮ := by
    intro u hu
    rw [mem_vertSpace_comp_linearIsometryEquiv e Φ θ u hΦ] at hu
    rw [← e.inner_map_map u _, map_sub, e.apply_symm_apply]
    have hp : e w - vertProj Φ (e θ) (e w) ∈ (vertSpace Φ (e θ))ᗮ := by
      simp [vertProj]
    exact (vertSpace Φ (e θ)).inner_right_of_mem_orthogonal hu hp
  have hproj_eq : vertProj (fun x => Φ (e x)) θ w =
      e.symm (vertProj Φ (e θ) (e w)) := by
    let q := e.symm (vertProj Φ (e θ) (e w))
    have hdiff_mem : vertProj (fun x => Φ (e x)) θ w - q ∈ vertSpace (fun x => Φ (e x)) θ :=
      Submodule.sub_mem _ (vertProj_mem_vertSpace _ _ _) hmem
    have hdiff_orth : inner ℝ (vertProj (fun x => Φ (e x)) θ w - q)
        (vertProj (fun x => Φ (e x)) θ w - q) = 0 := by
      have h1 : inner ℝ (vertProj (fun x => Φ (e x)) θ w - q) (vertProj (fun x => Φ (e x)) θ w) =
          inner ℝ (vertProj (fun x => Φ (e x)) θ w - q) w :=
        inner_vertProj_of_mem (fun x => Φ (e x)) θ hdiff_mem w
      have h2 : inner ℝ (vertProj (fun x => Φ (e x)) θ w - q) (w - q) = 0 :=
        (vertSpace (fun x => Φ (e x)) θ).inner_right_of_mem_orthogonal hdiff_mem hmem_orth
      rw [inner_sub_right] at h2 ⊢
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_orth)
  exact hproj_eq

/-- `vertCoupling` is equivariant under any linear isometry equivalence. -/
lemma vertCoupling_comp_linearIsometryEquiv
    {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (Φ : E₂ → F) (θ : E₁) (a b : F)
    (hΦ : ContDiffAt ℝ 2 Φ (e θ)) :
    vertCoupling (fun x => Φ (e x)) θ a b = e.symm (vertCoupling Φ (e θ) a b) := by
  have hΦ_diff : DifferentiableAt ℝ Φ (e θ) := hΦ.differentiableAt (by norm_num)
  have hev : horizField (fun x => Φ (e x)) a =ᶠ[nhds θ]
      fun x => e.symm (horizField Φ a (e x)) := by
    have hnhds : ∀ᶠ y in nhds (e θ), DifferentiableAt ℝ Φ y :=
      (hΦ.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
    filter_upwards [e.continuous.continuousAt.eventually hnhds] with x hx
    exact horizField_comp_linearIsometryEquiv e Φ a x hx
  have hX_diff : DifferentiableAt ℝ (horizField Φ a) (e θ) := differentiableAt_horizField a hΦ
  have hfd_eq : fderiv ℝ (horizField (fun x => Φ (e x)) a) θ =
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ (horizField Φ a) (e θ)).comp
          e.toContinuousLinearEquiv.toContinuousLinearMap)) := by
    rw [hev.fderiv_eq]
    have hc1 := hX_diff.hasFDerivAt.comp θ e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hc2 := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp θ hc1
    exact hc2.fderiv
  have hraw : rawCoupling (fun x => Φ (e x)) θ a b = e.symm (rawCoupling Φ (e θ) a b) := by
    unfold rawCoupling
    rw [hfd_eq, horizField_comp_linearIsometryEquiv e Φ b θ hΦ_diff]
    simp [ContinuousLinearMap.comp_apply]
  rw [vertCoupling, hraw, vertProj_comp_linearIsometryEquiv e Φ θ _ hΦ_diff, e.apply_symm_apply]
  rfl

/-- Pullback of the radial fiber theorem (C03 + C04 + C05) through a coordinate reindexing
`e : EuclideanSpace ℝ (dW ⊕ dR) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι`. -/
theorem reindexed_radial_subriemannian
    {dW dR ι : Type*} [Fintype dW] [Fintype dR] [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : EuclideanSpace ℝ (dW ⊕ dR) ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    {Φ : EuclideanSpace ℝ ι → F}
    {θ : EuclideanSpace ℝ ι}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (e (scaleW c (e.symm x))) = Φ x)
    (a b u v : F) :
    let vrad := e (projW (e.symm θ))
    (vrad ∈ vertSpace Φ θ) ∧
    (inner ℝ vrad (vertCouplingPlus Φ θ a b) =
      -ntk2W (fun y => Φ (e y)) (e.symm θ) a b) ∧
    (inner ℝ vrad (vertCouplingMinus Φ θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 Φ x a b) θ vrad =
      -2 * ntk2W (fun y => Φ (e y)) (e.symm θ) a b) ∧
    (inner ℝ vrad (lieBracket (horizField Φ u) (horizField Φ v) θ) = 0) := by
  intro vrad
  let Φ' : EuclideanSpace ℝ (dW ⊕ dR) → F := fun y => Φ (e y)
  let θ' := e.symm θ
  have heθ' : e θ' = θ := e.apply_symm_apply θ
  have hΦ' : ContDiffAt ℝ 2 Φ' θ' := by
    have hΦe : ContDiffAt ℝ 2 Φ (e θ') := by rw [heθ']; exact hΦ
    exact hΦe.comp θ' e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
  have hhom' : ∀ (c : ℝ), 0 < c → ∀ y, Φ' (scaleW c y) = Φ' y := by
    intro c hc y
    have h := hhom c hc (e y)
    simpa only [Φ', e.symm_apply_apply] using h
  have hΦ_diff : DifferentiableAt ℝ Φ θ := hΦ.differentiableAt (by norm_num)
  have hvrad_mem : vrad ∈ vertSpace Φ θ := by
    have h := euler_zero_homog (hΦ'.differentiableAt (by norm_num)) (fun c hc => hhom' c hc θ')
    have h' := (mem_vertSpace_comp_linearIsometryEquiv e Φ θ' (projW θ')
      (by rw [heθ']; exact hΦ_diff)).mp h
    simpa only [heθ'] using h'
  have hplus : inner ℝ vrad (vertCouplingPlus Φ θ a b) = -ntk2W Φ' θ' a b := by
    have h := inner_rad_vertCouplingPlus hΦ' hhom' a b
    have hvc : vertCouplingPlus Φ' θ' a b = e.symm (vertCouplingPlus Φ θ a b) := by
      unfold vertCouplingPlus
      rw [vertCoupling_comp_linearIsometryEquiv e Φ θ' a b (by rw [heθ']; exact hΦ),
        vertCoupling_comp_linearIsometryEquiv e Φ θ' b a (by rw [heθ']; exact hΦ), heθ',
        ← map_add, ← map_smul]
    rw [hvc] at h
    rw [← e.inner_map_map (projW θ') (e.symm (vertCouplingPlus Φ θ a b)),
      e.apply_symm_apply] at h
    exact h
  have hminus : inner ℝ vrad (vertCouplingMinus Φ θ u v) = 0 := by
    have h := inner_rad_vertCouplingMinus hΦ' hhom' u v
    have hvc : vertCouplingMinus Φ' θ' u v = e.symm (vertCouplingMinus Φ θ u v) := by
      unfold vertCouplingMinus
      rw [vertCoupling_comp_linearIsometryEquiv e Φ θ' u v (by rw [heθ']; exact hΦ),
        vertCoupling_comp_linearIsometryEquiv e Φ θ' v u (by rw [heθ']; exact hΦ), heθ',
        ← map_sub, ← map_smul]
    rw [hvc] at h
    rw [← e.inner_map_map (projW θ') (e.symm (vertCouplingMinus Φ θ u v)),
      e.apply_symm_apply] at h
    exact h
  have hntk : fderiv ℝ (fun x => ntk2 Φ x a b) θ vrad = -2 * ntk2W Φ' θ' a b := by
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hvrad_mem, hplus]
    ring
  have hlie : inner ℝ vrad (lieBracket (horizField Φ u) (horizField Φ v) θ) = 0 := by
    rw [inner_vert_lieBracket_horizField Φ θ u v hvrad_mem, hminus, mul_zero]
  exact ⟨hvrad_mem, hplus, hminus, hntk, hlie⟩

end ResidualAndReindex

/-! ### 2. Smooth Transformer Building Blocks (`RMSNorm`, `Softmax`, `Sigmoid`, `SiLU`) -/

section BuildingBlocks

private lemma contDiffAt_finset_sum' {E F ι : Type*}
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

/-- Exact (`ε = 0`) RMSNorm vector map: `RMSNorm(v) = (√d / ‖v‖) • v`. -/
noncomputable def rmsNormVec {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ v v)) • v

/-- Exact global 0-homogeneity of `rmsNormVec` for all `c > 0` (including `v = 0`). -/
theorem rmsNormVec_scale {d : ℕ} {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin d)) :
    rmsNormVec (c • v) = rmsNormVec v := by
  unfold rmsNormVec
  have hsq : inner ℝ (c • v) (c • v) = c ^ 2 * inner ℝ v v := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  by_cases hv : Real.sqrt (inner ℝ v v) = 0
  · simp only [hv, mul_zero, div_zero, zero_smul]
  · rw [smul_smul]
    congr 1
    field_simp [hc.ne', hv]

/-- `rmsNormVec` is `C²` at every nonzero vector `v ≠ 0`. -/
theorem contDiffAt_rmsNormVec {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    ContDiffAt ℝ 2 rmsNormVec v := by
  unfold rmsNormVec
  have hpos : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsq : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x x) v :=
    contDiffAt_id.inner ℝ contDiffAt_id
  have hsqrt : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) => Real.sqrt (inner ℝ x x)) v := by
    have hrt : ContDiffAt ℝ 2 Real.sqrt (inner ℝ v v) := Real.contDiffAt_sqrt (ne_of_gt hpos)
    exact ContDiffAt.comp (g := Real.sqrt) v hrt hsq
  have hcoeff : ContDiffAt ℝ 2
      (fun x : EuclideanSpace ℝ (Fin d) => Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ x x)) v :=
    contDiffAt_const.div hsqrt (ne_of_gt (Real.sqrt_pos.mpr hpos))
  exact hcoeff.smul contDiffAt_id

/-- **Residual Breaks Post-Residual RMSNorm 0-Homogeneity**:
In classical Pre-Norm `RMSNorm(X + Attn)`, a nonzero residual `x` prevents exact radial scaling
invariance of the upstream sublayer `w`. -/
theorem residual_breaks_rmsnorm_radial_homog :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    rmsNormVec (x + (2 : ℝ) • w) ≠ rmsNormVec (x + w) := by
  intro x w h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  unfold rmsNormVec at h0
  have hn1 : inner ℝ (x + w) (x + w) = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [x, w]; norm_num
  have hn2 : inner ℝ (x + (2 : ℝ) • w) (x + (2 : ℝ) • w) = 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [x, w]; norm_num
  rw [hn1, hn2] at h0
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, x, w, zero_add, mul_one] at h0
  have hs2 : Real.sqrt 2 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hs5 : Real.sqrt 5 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have heq : (Real.sqrt 2 / Real.sqrt 5) * 2 = Real.sqrt 2 / Real.sqrt 2 := by
    simpa using h0
  rw [div_self hs2.ne'] at heq
  have hsq : 2 * Real.sqrt 2 = Real.sqrt 5 := by
    have h1 : Real.sqrt 2 * 2 / Real.sqrt 5 = 1 := by
      calc Real.sqrt 2 * 2 / Real.sqrt 5
          = (Real.sqrt 2 / Real.sqrt 5) * 2 := by ring
        _ = 1 := heq
    have h2 := (div_eq_iff hs5.ne').mp h1
    linarith
  have hbad : (2 * Real.sqrt 2) ^ 2 = (Real.sqrt 5) ^ 2 := congrArg (· ^ 2) hsq
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hbad
  norm_num at hbad

/-- Softmax probability vector on `Fin T`. -/
noncomputable def softmaxVec {T : ℕ} (z : Fin T → ℝ) (s : Fin T) : ℝ :=
  Real.exp (z s) / ∑ k : Fin T, Real.exp (z k)

lemma softmaxVec_denom_pos {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) :
    0 < ∑ k : Fin T, Real.exp (z k) := by
  haveI : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  exact Finset.sum_pos (fun k _ => Real.exp_pos (z k)) Finset.univ_nonempty

lemma softmaxVec_pos {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) (s : Fin T) :
    0 < softmaxVec z s :=
  div_pos (Real.exp_pos (z s)) (softmaxVec_denom_pos hT z)

lemma softmaxVec_sum {T : ℕ} (hT : 0 < T) (z : Fin T → ℝ) :
    ∑ s : Fin T, softmaxVec z s = 1 := by
  unfold softmaxVec
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (softmaxVec_denom_pos hT z))

/-- Exact logit shift invariance of softmax (flat vertical fiber for constant logit bias). -/
theorem softmaxVec_add_const {T : ℕ} (z : Fin T → ℝ) (c : ℝ) :
    softmaxVec (fun s => z s + c) = softmaxVec z := by
  funext s
  unfold softmaxVec
  have hnum : Real.exp (z s + c) = Real.exp (z s) * Real.exp c := Real.exp_add _ _
  have hden : ∑ k : Fin T, Real.exp (z k + c) =
      (∑ k : Fin T, Real.exp (z k)) * Real.exp c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Real.exp_add _ _
  rw [hnum, hden]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Standard logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹`. -/
noncomputable def sigmoid (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

lemma sigmoid_pos (z : ℝ) : 0 < sigmoid z :=
  inv_pos.mpr (by linarith [Real.exp_pos (-z)])

lemma sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-z)]

lemma sigmoid_zero : sigmoid 0 = 1 / 2 := by
  unfold sigmoid; norm_num

lemma contDiff_sigmoid {n : WithTop ℕ∞} : ContDiff ℝ n sigmoid := by
  unfold sigmoid
  refine (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun z => ?_
  dsimp only [Function.comp_apply]
  exact ne_of_gt (by linarith [Real.exp_pos (-z)])

lemma hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  unfold sigmoid
  have hd : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-z)) z := by
    have h1 := ((hasDerivAt_neg z).exp).const_add (1 : ℝ)
    simpa only [mul_neg, mul_one] using h1
  have hne : 1 + Real.exp (-z) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-z)])
  refine (hd.inv hne).congr_deriv ?_
  field_simp [hne]
  ring

@[simp]
lemma deriv_sigmoid (z : ℝ) : deriv sigmoid z = sigmoid z * (1 - sigmoid z) :=
  (hasDerivAt_sigmoid z).deriv

/-- Exact second derivative of sigmoid: `σ''(z) = σ(z)(1 - σ(z))(1 - 2σ(z))`. -/
theorem deriv_deriv_sigmoid (z : ℝ) :
    deriv (deriv sigmoid) z = sigmoid z * (1 - sigmoid z) * (1 - 2 * sigmoid z) := by
  have heq : deriv sigmoid = fun x => sigmoid x * (1 - sigmoid x) := funext deriv_sigmoid
  rw [heq]
  have hs := hasDerivAt_sigmoid z
  have hd : HasDerivAt (fun x => sigmoid x * (1 - sigmoid x))
      ((sigmoid z * (1 - sigmoid z)) * (1 - sigmoid z) +
        sigmoid z * (0 - sigmoid z * (1 - sigmoid z))) z :=
    hs.mul ((hasDerivAt_const z (1 : ℝ)).sub hs)
  rw [hd.deriv]
  ring

/-- 2-token softmax reduces exactly to `sigmoid (z 0 - z 1)`. -/
theorem softmax2_eq_sigmoid (z : Fin 2 → ℝ) :
    softmaxVec z 0 = sigmoid (z 0 - z 1) := by
  unfold softmaxVec sigmoid
  rw [Fin.sum_univ_two]
  have he : Real.exp (z 1) = Real.exp (z 0) * Real.exp (-(z 0 - z 1)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have hne : Real.exp (z 0) ≠ 0 := Real.exp_ne_zero _
  have hd : 1 + Real.exp (-(z 0 - z 1)) ≠ 0 :=
    ne_of_gt (by linarith [Real.exp_pos (-(z 0 - z 1))])
  field_simp [hne, hd]

/-- Attention softmax curvature vanishes at uniform attention (`z = 0`) and is strictly negative
for sharpened attention (`z > 0`). -/
theorem sigmoid_curv_uniform_and_sharp :
    deriv (deriv sigmoid) 0 = 0 ∧ (∀ z : ℝ, 0 < z → deriv (deriv sigmoid) z < 0) := by
  constructor
  · rw [deriv_deriv_sigmoid, sigmoid_zero]; norm_num
  · intro z hz
    rw [deriv_deriv_sigmoid]
    have hp : 0 < sigmoid z := sigmoid_pos z
    have hq : 0 < 1 - sigmoid z := by linarith [sigmoid_lt_one z]
    have hhalf : 1 / 2 < sigmoid z := by
      unfold sigmoid
      have hexp : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hpos : 0 < 1 + Real.exp (-z) := by linarith [Real.exp_pos (-z)]
      rw [one_div]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2) hpos).mpr (by linarith)
    have h1 : 0 < sigmoid z * (1 - sigmoid z) := mul_pos hp hq
    have h2 : 1 - 2 * sigmoid z < 0 := by linarith
    exact mul_neg_of_pos_of_neg h1 h2

/-- SiLU / Swish activation `SiLU(z) = z * σ(z)`. -/
noncomputable def silu (z : ℝ) : ℝ := z * sigmoid z

lemma silu_zero : silu 0 = 0 := by simp [silu]

lemma contDiff_silu {n : WithTop ℕ∞} : ContDiff ℝ n silu :=
  contDiff_id.mul contDiff_sigmoid

lemma hasDerivAt_silu (z : ℝ) :
    HasDerivAt silu (sigmoid z + z * (sigmoid z * (1 - sigmoid z))) z := by
  unfold silu
  have hd : HasDerivAt (fun x : ℝ => x * sigmoid x)
      (1 * sigmoid z + z * (sigmoid z * (1 - sigmoid z))) z :=
    (hasDerivAt_id z).mul (hasDerivAt_sigmoid z)
  refine hd.congr_deriv ?_
  ring

lemma deriv_silu_eq (z : ℝ) :
    deriv silu z = sigmoid z + z * (sigmoid z * (1 - sigmoid z)) :=
  (hasDerivAt_silu z).deriv

lemma deriv_silu_zero : deriv silu 0 = 1 / 2 := by
  rw [deriv_silu_eq, sigmoid_zero]; norm_num

/-- Exact second derivative of SiLU: `SiLU''(z) = σ(z)(1 - σ(z))(2 + z(1 - 2σ(z)))`. -/
theorem deriv_deriv_silu_eq (z : ℝ) :
    deriv (deriv silu) z =
      sigmoid z * (1 - sigmoid z) * (2 + z * (1 - 2 * sigmoid z)) := by
  have heq : deriv silu = fun x => sigmoid x + x * (sigmoid x * (1 - sigmoid x)) :=
    funext deriv_silu_eq
  rw [heq]
  have hs := hasDerivAt_sigmoid z
  have h1 : HasDerivAt (fun x => sigmoid x * (1 - sigmoid x))
      ((sigmoid z * (1 - sigmoid z)) * (1 - sigmoid z) +
        sigmoid z * (0 - sigmoid z * (1 - sigmoid z))) z :=
    hs.mul ((hasDerivAt_const z (1 : ℝ)).sub hs)
  have hd : HasDerivAt (fun x => sigmoid x + x * (sigmoid x * (1 - sigmoid x)))
      (sigmoid z * (1 - sigmoid z) +
        (1 * (sigmoid z * (1 - sigmoid z)) +
          z * ((sigmoid z * (1 - sigmoid z)) * (1 - sigmoid z) +
            sigmoid z * (0 - sigmoid z * (1 - sigmoid z))))) z :=
    hs.add ((hasDerivAt_id z).mul h1)
  rw [hd.deriv]
  ring

/-- `SiLU''(0) = 1/2 > 0` (immediate nonzero activation curvature at zero pre-activation). -/
theorem deriv_deriv_silu_zero : deriv (deriv silu) 0 = 1 / 2 := by
  rw [deriv_deriv_silu_eq, sigmoid_zero]; norm_num

/-- `SiLU''(1) > 0` (strict convexity persists across positive pre-activations). -/
theorem deriv_deriv_silu_one_pos : 0 < deriv (deriv silu) 1 := by
  rw [deriv_deriv_silu_eq]
  have hp := sigmoid_pos 1
  have hlt := sigmoid_lt_one 1
  have h1 : 0 < sigmoid 1 * (1 - sigmoid 1) := mul_pos hp (by linarith)
  have h2 : 0 < 2 + 1 * (1 - 2 * sigmoid 1) := by linarith
  exact mul_pos h1 h2

/-- SiLU breaks exact 0-homogeneity (unlike RMSNorm). -/
theorem silu_not_zero_homog : silu (2 * 1) ≠ silu 1 := by
  intro h
  unfold silu at h
  rw [mul_one] at h
  have h1 : sigmoid 1 < sigmoid 2 := by
    unfold sigmoid
    have hexp : Real.exp (-2) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
    exact inv_strictAnti₀ (by linarith [Real.exp_pos (-2)]) (by linarith)
  have hp := sigmoid_pos 1
  linarith

end BuildingBlocks

/-! ### 3. General Pullback Bilinear Balance Conservation (Reusing C01) -/

section BilinearPullback

/-- Extract an `m × n` matrix from `EuclideanSpace ℝ ι` along an index map `idx`. -/
noncomputable def extractMat {ι : Type*} [Fintype ι] {m n : ℕ}
    (idx : Fin m × Fin n → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun p => θ (idx p)
      map_add' := fun _ _ => by ext p; simp
      map_smul' := fun _ _ => by ext p; simp }

/-- Interpret `EuclideanSpace ℝ (Fin m × Fin n)` as a `Matrix (Fin m) (Fin n) ℝ`. -/
def toMat {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => v (i, j)

/-- Interpret a `Matrix (Fin m) (Fin n) ℝ` as `EuclideanSpace ℝ (Fin m × Fin n)`. -/
def ofMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : EuclideanSpace ℝ (Fin m × Fin n) :=
  WithLp.toLp 2 fun p => M p.1 p.2

private lemma eucl_sum_apply {α β : Type*} [Fintype α] (s : Finset β)
    (f : β → EuclideanSpace ℝ α) (q : α) :
    (∑ b ∈ s, f b) q = ∑ b ∈ s, f b q := by
  change coordCLM q (∑ b ∈ s, f b) = ∑ b ∈ s, coordCLM q (f b)
  exact map_sum (coordCLM q) f s

/-- Complement projection zeroing out indices in `range iA ∪ range iB`. -/
noncomputable def zeroAB {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  letI := Classical.decEq ι
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 fun k =>
        if (∃ p, iA p = k) ∨ (∃ q, iB q = k) then 0 else θ k
      map_add' := fun x y => by
        ext k; simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c x => by
        ext k; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

/-- Bilinear matrix-product map `θ ↦ B(θ) * A(θ)` as a smooth map into Euclidean space. -/
noncomputable def bilinProdMap {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (Fin d₂ × Fin d₁) :=
  ofMat (toMat (extractMat iB θ) * toMat (extractMat iA θ))

lemma hasFDerivAt_bilinProdMap {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (θ : EuclideanSpace ℝ ι) :
    HasFDerivAt (bilinProdMap iA iB)
      (LinearMap.toContinuousLinearMap
        { toFun := fun δ => ofMat (dRealize (toMat (extractMat iA θ)) (toMat (extractMat iB θ))
            (toMat (extractMat iA δ)) (toMat (extractMat iB δ)))
          map_add' := fun x y => by
            ext p
            simp only [ofMat, toMat, dRealize, extractMat, Matrix.add_apply, Matrix.mul_apply,
              PiLp.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
              AddHom.coe_mk, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
          map_smul' := fun c x => by
            ext p
            change (∑ k : Fin r, θ (iB (p.1, k)) * (c * x (iA (k, p.2))) +
                ∑ k : Fin r, (c * x (iB (p.1, k))) * θ (iA (k, p.2))) =
              c * (∑ k : Fin r, θ (iB (p.1, k)) * x (iA (k, p.2)) +
                ∑ k : Fin r, x (iB (p.1, k)) * θ (iA (k, p.2)))
            rw [mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring }) θ := by
  have hfun : bilinProdMap iA iB = fun x =>
      ∑ p : Fin d₂ × Fin d₁,
        (∑ k : Fin r, (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) x *
          (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) x) • basisVec p := by
    funext x; ext q
    rw [eucl_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec,
      bilinProdMap, ofMat, toMat, extractMat, Matrix.mul_apply, coordCLM_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp; simp [hp.symm]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  rw [hfun]
  have hsum : HasFDerivAt
      (fun x => ∑ p : Fin d₂ × Fin d₁,
        (∑ k : Fin r, (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) x *
          (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) x) • basisVec p)
      (∑ p : Fin d₂ × Fin d₁,
        (∑ k : Fin r,
          ((coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ •
              (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) +
            (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ •
              (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ))).smulRight (basisVec p)) θ := by
    refine HasFDerivAt.fun_sum fun p _ => ?_
    refine (HasFDerivAt.fun_sum fun k _ => ?_).smul_const (basisVec p)
    have hB : HasFDerivAt (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (coordCLM (iB (p.1, k))) θ := ContinuousLinearMap.hasFDerivAt _
    have hA : HasFDerivAt (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ)
        (coordCLM (iA (k, p.2))) θ := ContinuousLinearMap.hasFDerivAt _
    exact (hB.mul hA).congr_fderiv (by
      ext δ
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul])
  refine hsum.congr_fderiv ?_
  ext δ q
  rw [ContinuousLinearMap.sum_apply, eucl_sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec,
    coordCLM_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ofMat, dRealize, Matrix.add_apply, Matrix.mul_apply, toMat, extractMat]
  rw [Finset.sum_eq_single q]
  · simp only [↓reduceIte, mul_one]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro p _ hp; simp [hp.symm]
  · intro hq; exact (hq (Finset.mem_univ q)).elim

lemma contDiff_bilinProdMap {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι) {n : WithTop ℕ∞} :
    ContDiff ℝ n (bilinProdMap iA iB) := by
  have hfun : bilinProdMap iA iB = fun θ =>
      ∑ p : Fin d₂ × Fin d₁,
        (∑ k : Fin r, (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ *
          (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ) θ) • basisVec p := by
    funext θ; ext q
    rw [eucl_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec,
      bilinProdMap, ofMat, toMat, extractMat, Matrix.mul_apply, coordCLM_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single q]
    · simp
    · intro p _ hp; simp [hp.symm]
    · intro hq; exact (hq (Finset.mem_univ q)).elim
  rw [hfun]
  refine ContDiff.sum fun p _ => ?_
  refine (ContDiff.sum fun k _ => ?_).smul contDiff_const
  exact (coordCLM (iB (p.1, k)) : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff.mul
    (coordCLM (iA (k, p.2)) : EuclideanSpace ℝ ι →L[ℝ] ℝ).contDiff

/-- **Master Bilinear Pullback Adjoint Lemma**:
If `Φ θ = Ψ (B(θ) * A(θ), rest(θ))` for disjoint injective matrix blocks `(A, B)` and any
differentiable downstream map `Ψ` (softmax, RMSNorm, SwiGLU, residual, etc.), then there exists
an exact backpropagated costate `U_eff` such that the horizontal gradient flow of `Φ` on `(A, B)`
is precisely `(Bᵀ U_eff, U_eff Aᵀ)`. -/
theorem horizField_bilinBlock
    {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (hdisj : ∀ p q, iA p ≠ iB q)
    (Φ : EuclideanSpace ℝ ι → F)
    (Ψ : EuclideanSpace ℝ (Fin d₂ × Fin d₁) × EuclideanSpace ℝ ι → F)
    (hfact : ∀ x, Φ x = Ψ (bilinProdMap iA iB x, zeroAB iA iB x))
    (θ : EuclideanSpace ℝ ι) (u : F)
    (hΨ : DifferentiableAt ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ)) :
    ∃ U_eff : Matrix (Fin d₂) (Fin d₁) ℝ,
      (∀ i j, horizField Φ u θ (iA (i, j)) =
        horizStep1 (toMat (extractMat iB θ)) U_eff i j) ∧
      (∀ i j, horizField Φ u θ (iB (i, j)) =
        horizStep2 (toMat (extractMat iA θ)) U_eff i j) := by
  classical
  let A := toMat (extractMat iA θ)
  let B := toMat (extractMat iB θ)
  let L_M : EuclideanSpace ℝ (Fin d₂ × Fin d₁) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp
      ((fderiv ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ)).comp
        (ContinuousLinearMap.inl ℝ _ _))
  let U_eff : Matrix (Fin d₂) (Fin d₁) ℝ := fun i j => L_M (basisVec (i, j))
  have hprod_fd := hasFDerivAt_bilinProdMap iA iB θ
  let L_prod := fderiv ℝ (bilinProdMap iA iB) θ
  have hLprod_eq : L_prod = LinearMap.toContinuousLinearMap
      { toFun := fun δ => ofMat (dRealize A B (toMat (extractMat iA δ)) (toMat (extractMat iB δ)))
        map_add' := fun x y => by
          ext p
          simp only [ofMat, toMat, dRealize, extractMat, Matrix.add_apply, Matrix.mul_apply,
            PiLp.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, ← Finset.sum_add_distrib, A, B]
          exact Finset.sum_congr rfl fun k _ => by ring
        map_smul' := fun c x => by
          ext p
          change (∑ k : Fin r, B p.1 k * (c * x (iA (k, p.2))) +
              ∑ k : Fin r, (c * x (iB (p.1, k))) * A k p.2) =
            c * (∑ k : Fin r, B p.1 k * x (iA (k, p.2)) +
              ∑ k : Fin r, x (iB (p.1, k)) * A k p.2)
          rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring } :=
    hprod_fd.fderiv
  have hprod_fd' : HasFDerivAt (bilinProdMap iA iB) L_prod θ := by
    rw [hLprod_eq]; exact hprod_fd
  have hpair_fd : HasFDerivAt (fun x => (bilinProdMap iA iB x, zeroAB iA iB x))
      (ContinuousLinearMap.prod L_prod (zeroAB iA iB)) θ :=
    hprod_fd'.prodMk (zeroAB iA iB).hasFDerivAt
  have hΦ_fd : HasFDerivAt Φ
      ((fderiv ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ)).comp
        (ContinuousLinearMap.prod L_prod (zeroAB iA iB))) θ := by
    have hfun : Φ = fun x => Ψ (bilinProdMap iA iB x, zeroAB iA iB x) := funext hfact
    rw [hfun]
    exact hΨ.hasFDerivAt.comp θ hpair_fd
  have hpair_eval : ∀ δ : EuclideanSpace ℝ ι, zeroAB iA iB δ = 0 →
      inner ℝ (horizField Φ u θ) δ =
        frobInner (horizStep1 B U_eff) (toMat (extractMat iA δ)) +
        frobInner (horizStep2 A U_eff) (toMat (extractMat iB δ)) := by
    intro δ hδ0
    rw [inner_horizField_eq_inner_fderiv u hΦ_fd.differentiableAt δ, hΦ_fd.fderiv]
    have heq_lm : inner ℝ u ((fderiv ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ))
        (L_prod δ, zeroAB iA iB δ)) = L_M (L_prod δ) := by
      rw [hδ0]; rfl
    change inner ℝ u ((fderiv ℝ Ψ (bilinProdMap iA iB θ, zeroAB iA iB θ))
        (L_prod δ, zeroAB iA iB δ)) = _
    rw [heq_lm]
    have hdecomp : L_M (L_prod δ) =
        frobInner U_eff (dRealize A B (toMat (extractMat iA δ)) (toMat (extractMat iB δ))) := by
      conv_lhs => rw [← sum_smul_basisVec (L_prod δ)]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.transpose_apply, Fintype.sum_prod_type, U_eff]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hLprod_eq]
      simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, ofMat]
      ring
    rw [hdecomp, realize_adjoint A B U_eff]
  refine ⟨U_eff, ?_, ?_⟩
  · intro i j
    let δ : EuclideanSpace ℝ ι := basisVec (iA (i, j))
    have hδ0 : zeroAB iA iB δ = 0 := by
      ext k; simp only [zeroAB, δ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.zero_apply, basisVec]
      by_cases hk : k = iA (i, j)
      · subst hk; simp
      · simp [hk]
    have hA_δ : toMat (extractMat iA δ) = fun i' j' => if (i', j') = (i, j) then 1 else 0 := by
      funext i' j'; simp [toMat, extractMat, δ, basisVec, hiA.eq_iff]
    have hB_δ : toMat (extractMat iB δ) = 0 := by
      funext i' j'
      have hne : iB (i', j') ≠ iA (i, j) := (hdisj (i, j) (i', j')).symm
      simp [toMat, extractMat, δ, basisVec, hne]
    have hval := hpair_eval δ hδ0
    rw [hA_δ, hB_δ] at hval
    have hlhs : inner ℝ (horizField Φ u θ) δ = horizField Φ u θ (iA (i, j)) := by
      rw [real_inner_comm]; exact inner_basisVec_left (iA (i, j)) _
    rw [hlhs] at hval
    refine hval.trans ?_
    simp only [frobInner, Matrix.mul_zero, Matrix.trace_zero, add_zero, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [Prod.mk.injEq, and_self, ↓reduceIte, mul_one]
      · intro i' _ hi'; simp only [Prod.mk.injEq, hi', false_and, ↓reduceIte, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun i' _ => by
        simp only [Prod.mk.injEq, hj', and_false, ↓reduceIte, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro i j
    let δ : EuclideanSpace ℝ ι := basisVec (iB (i, j))
    have hδ0 : zeroAB iA iB δ = 0 := by
      ext k; simp only [zeroAB, δ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.zero_apply, basisVec]
      by_cases hk : k = iB (i, j)
      · subst hk; simp
      · simp [hk]
    have hA_δ : toMat (extractMat iA δ) = 0 := by
      funext i' j'
      have hne : iA (i', j') ≠ iB (i, j) := hdisj (i', j') (i, j)
      simp [toMat, extractMat, δ, basisVec, hne]
    have hB_δ : toMat (extractMat iB δ) = fun i' j' => if (i', j') = (i, j) then 1 else 0 := by
      funext i' j'; simp [toMat, extractMat, δ, basisVec, hiB.eq_iff]
    have hval := hpair_eval δ hδ0
    rw [hA_δ, hB_δ] at hval
    have hlhs : inner ℝ (horizField Φ u θ) δ = horizField Φ u θ (iB (i, j)) := by
      rw [real_inner_comm]; exact inner_basisVec_left (iB (i, j)) _
    rw [hlhs] at hval
    refine hval.trans ?_
    simp only [frobInner, Matrix.mul_zero, Matrix.trace_zero, zero_add, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp only [Prod.mk.injEq, and_self, ↓reduceIte, mul_one]
      · intro i' _ hi'; simp only [Prod.mk.injEq, hi', false_and, ↓reduceIte, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun i' _ => by
        simp only [Prod.mk.injEq, hj', and_false, ↓reduceIte, mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Master Bilinear Pullback Conservation Theorem**:
Along any continuous horizontal gradient flow of `Φ(θ) = Ψ(B(θ) A(θ), rest(θ))` on an open
preconnected interval `s ⊆ ℝ`, with arbitrary time-varying costate `u(t)`, the imbalance matrix
`C = A Aᵀ - Bᵀ B` is strictly constant. -/
theorem bilinBlock_imbalance_const_open
    {ι : Type*} [Fintype ι] {r d₁ d₂ : ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (iA : Fin r × Fin d₁ → ι) (iB : Fin d₂ × Fin r → ι)
    (hiA : Function.Injective iA) (hiB : Function.Injective iB)
    (hdisj : ∀ p q, iA p ≠ iB q)
    (Φ : EuclideanSpace ℝ ι → F)
    (Ψ : EuclideanSpace ℝ (Fin d₂ × Fin d₁) × EuclideanSpace ℝ ι → F)
    (hfact : ∀ x, Φ x = Ψ (bilinProdMap iA iB x, zeroAB iA iB x))
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ ι) (u : ℝ → F)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ Ψ (bilinProdMap iA iB (θ t), zeroAB iA iB (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField Φ (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (toMat (extractMat iA (θ t₁))) (toMat (extractMat iB (θ t₁))) =
      imbalance (toMat (extractMat iA (θ t₂))) (toMat (extractMat iB (θ t₂))) := by
  have hd : ∀ t ∈ s, ∀ i j : Fin r,
      HasDerivAt (fun τ => imbalance (toMat (extractMat iA (θ τ)))
        (toMat (extractMat iB (θ τ))) i j) 0 t := by
    intro t ht i j
    rcases horizField_bilinBlock iA iB hiA hiB hdisj Φ Ψ hfact (θ t) (u t) (hΨ t ht) with
      ⟨U_eff, hA_eq, hB_eq⟩
    refine hasDerivAt_imbalance_entry_eq_zero
      (fun τ => toMat (extractMat iA (θ τ)))
      (fun τ => toMat (extractMat iB (θ τ)))
      U_eff t ?_ ?_ i j
    · intro i' j'
      have hc := (coordCLM (iA (i', j'))).hasFDerivAt.comp_hasDerivAt t (hθ t ht)
      exact hc.congr_deriv (hA_eq i' j')
    · intro i' j'
      have hc := (coordCLM (iB (i', j'))).hasFDerivAt.comp_hasDerivAt t (hθ t ht)
      exact hc.congr_deriv (hB_eq i' j')
  ext i j
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht i j).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht i j).deriv) ht₁ ht₂

end BilinearPullback

/-! ### 4. Full Pre-Norm Transformer Block (`RMSNorm + Attention + SwiGLU + Residual`) -/

section FullTransformerBlock

/-- Parameter index type for a full Pre-Norm Transformer block:
`(γ₁, γ₂)`, `(W_Q, W_K, W_V, W_O)`, and `(W_g, W_u, W_d)`. -/
abbrev BlockIdx (d d_k d_v m : ℕ) :=
  (Fin d ⊕ Fin d) ⊕
  ((Fin d_k × Fin d) ⊕ (Fin d_k × Fin d) ⊕ (Fin d_v × Fin d) ⊕ (Fin d × Fin d_v)) ⊕
  ((Fin m × Fin d) ⊕ (Fin m × Fin d) ⊕ (Fin d × Fin m))

abbrev BlockParam (d d_k d_v m : ℕ) := EuclideanSpace ℝ (BlockIdx d d_k d_v m)
abbrev TokenSeq (T d : ℕ) := EuclideanSpace ℝ (Fin T × Fin d)

-- Index embeddings for each learnable parameter block.
def idxGamma1 {d d_k d_v m : ℕ} (i : Fin d) : BlockIdx d d_k d_v m := Sum.inl (Sum.inl i)
def idxGamma2 {d d_k d_v m : ℕ} (i : Fin d) : BlockIdx d d_k d_v m := Sum.inl (Sum.inr i)
def idxQ {d d_k d_v m : ℕ} (p : Fin d_k × Fin d) : BlockIdx d d_k d_v m := Sum.inr (Sum.inl (Sum.inl p))
def idxK {d d_k d_v m : ℕ} (p : Fin d_k × Fin d) : BlockIdx d d_k d_v m :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl p)))
def idxV {d d_k d_v m : ℕ} (p : Fin d_v × Fin d) : BlockIdx d d_k d_v m :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p))))
def idxO {d d_k d_v m : ℕ} (p : Fin d × Fin d_v) : BlockIdx d d_k d_v m :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr p))))
def idxWg {d d_k d_v m : ℕ} (p : Fin m × Fin d) : BlockIdx d d_k d_v m := Sum.inr (Sum.inr (Sum.inl p))
def idxWu {d d_k d_v m : ℕ} (p : Fin m × Fin d) : BlockIdx d d_k d_v m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
def idxWd {d d_k d_v m : ℕ} (p : Fin d × Fin m) : BlockIdx d d_k d_v m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))

-- Matrix / vector extractors.
def getGamma1 {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Fin d → ℝ := fun i => θ (idxGamma1 i)
def getGamma2 {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Fin d → ℝ := fun i => θ (idxGamma2 i)
def getQ {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin d_k) (Fin d) ℝ :=
  fun i j => θ (idxQ (i, j))
def getK {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin d_k) (Fin d) ℝ :=
  fun i j => θ (idxK (i, j))
def getV {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin d_v) (Fin d) ℝ :=
  fun i j => θ (idxV (i, j))
def getO {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin d) (Fin d_v) ℝ :=
  fun i j => θ (idxO (i, j))
def getWg {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => θ (idxWg (i, j))
def getWu {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin m) (Fin d) ℝ :=
  fun i j => θ (idxWu (i, j))
def getWd {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : Matrix (Fin d) (Fin m) ℝ :=
  fun i j => θ (idxWd (i, j))

/-- Extract token `t` as a vector in `EuclideanSpace ℝ (Fin d)`. -/
def tokenVec {T d : ℕ} (Z : TokenSeq T d) (t : Fin T) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => Z (t, a)

/-- Apply learnable RMSNorm `γ ⊙ RMSNorm(v)`. -/
noncomputable def rmsNormScaled {d : ℕ} (γ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a => γ a * rmsNormVec v a

/-- Apply a matrix `W` to a vector `v ∈ ℝ^d`. -/
def matVec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ∑ j : Fin n, W i j * v j

/-- Apply Pre-RMSNorm Attention sublayer + residual: `Z = X + Attn(γ₁ ⊙ RMSNorm(X))`. -/
noncomputable def attnResidual {T d d_k d_v m : ℕ} (useQKNorm : Bool) (τ : ℝ)
    (X : TokenSeq T d) (θ : BlockParam d d_k d_v m) : TokenSeq T d :=
  let xHat : Fin T → EuclideanSpace ℝ (Fin d) := fun t => rmsNormScaled (getGamma1 θ) (tokenVec X t)
  let qVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun t =>
    if useQKNorm then rmsNormVec (matVec (getQ θ) (xHat t)) else matVec (getQ θ) (xHat t)
  let kVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun s =>
    if useQKNorm then rmsNormVec (matVec (getK θ) (xHat s)) else matVec (getK θ) (xHat s)
  let logits : Fin T → Fin T → ℝ := fun t s => τ * inner ℝ (qVec t) (kVec s)
  let ov : Matrix (Fin d) (Fin d) ℝ := getO θ * getV θ
  WithLp.toLp 2 fun (t, a) =>
    X (t, a) + ∑ s : Fin T, softmaxVec (logits t) s * (∑ b : Fin d, ov a b * xHat s b)

/-- Apply Pre-RMSNorm SwiGLU sublayer + residual: `Y = Z + SwiGLU(γ₂ ⊙ RMSNorm(Z))`. -/
noncomputable def swigluResidual {T d d_k d_v m : ℕ}
    (Z : TokenSeq T d) (θ : BlockParam d d_k d_v m) : TokenSeq T d :=
  let hVec : Fin T → EuclideanSpace ℝ (Fin d) := fun t => rmsNormScaled (getGamma2 θ) (tokenVec Z t)
  WithLp.toLp 2 fun (t, a) =>
    Z (t, a) + ∑ j : Fin m,
      silu (∑ b : Fin d, getWg θ j b * hVec t b) *
      (∑ b : Fin d, getWu θ j b * hVec t b) * getWd θ a j

/-- **Full Pre-Norm Transformer Block**:
`RMSNorm + Self-Attention (optional QK-Norm) + Residual + RMSNorm + SwiGLU + Residual`. -/
noncomputable def fullTransformerBlock {T d d_k d_v m : ℕ} (useQKNorm : Bool) (τ : ℝ)
    (X : TokenSeq T d) (θ : BlockParam d d_k d_v m) : TokenSeq T d :=
  swigluResidual (attnResidual useQKNorm τ X θ) θ

/-! #### 4a. Exact Full-Block Conservation Theorems (`OV`, `QK`, `SwiGLU`) -/

/-- **E03 Theorem 1 (OV Circuit Balance Conservation inside the Full Transformer Block)**:
For arbitrary `T, d, d_k, d_v, m`, either `useQKNorm`, any scale `τ`, any input `X`, and any
time-varying costate `u(t)`, the imbalance matrix `C_{OV} = W_V W_Vᵀ - W_Oᵀ W_O` is strictly
constant along continuous gradient flow. -/
theorem fullTransformerBlock_OV_imbalance_const {T d d_k d_v m : ℕ}
    (useQKNorm : Bool) (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
        let qVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun τ' =>
          if useQKNorm then rmsNormVec (matVec (getQ p.2) (xHat τ'))
          else matVec (getQ p.2) (xHat τ')
        let kVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun σ' =>
          if useQKNorm then rmsNormVec (matVec (getK p.2) (xHat σ'))
          else matVec (getK p.2) (xHat σ')
        let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
          X (τ', a) + ∑ σ' : Fin T,
            softmaxVec (fun k => τ * inner ℝ (qVec τ') (kVec k)) σ' *
            (∑ b : Fin d, toMat p.1 a b * xHat σ' b)
        swigluResidual Z p.2)
      (bilinProdMap idxV idxO (θ t), zeroAB idxV idxO (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock useQKNorm τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (getV (θ t₁)) (getO (θ t₁)) = imbalance (getV (θ t₂)) (getO (θ t₂)) := by
  have hiV : Function.Injective (@idxV d d_k d_v m) := fun p q h => by
    cases h; rfl
  have hiO : Function.Injective (@idxO d d_k d_v m) := fun p q h => by
    cases h; rfl
  have hdisj : ∀ p q, (@idxV d d_k d_v m) p ≠ idxO q := fun _ _ h => by cases h
  let Ψ : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m → TokenSeq T d :=
    fun p =>
      let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
        fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
      let qVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun τ' =>
        if useQKNorm then rmsNormVec (matVec (getQ p.2) (xHat τ'))
        else matVec (getQ p.2) (xHat τ')
      let kVec : Fin T → EuclideanSpace ℝ (Fin d_k) := fun σ' =>
        if useQKNorm then rmsNormVec (matVec (getK p.2) (xHat σ'))
        else matVec (getK p.2) (xHat σ')
      let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
        X (τ', a) + ∑ σ' : Fin T,
          softmaxVec (fun k => τ * inner ℝ (qVec τ') (kVec k)) σ' *
          (∑ b : Fin d, toMat p.1 a b * xHat σ' b)
      swigluResidual Z p.2
  have hfact : ∀ x, fullTransformerBlock useQKNorm τ X x =
      Ψ (bilinProdMap idxV idxO x, zeroAB idxV idxO x) := by
    intro x
    have hg1 : getGamma1 (zeroAB idxV idxO x) = getGamma1 x := by
      funext i; simp [getGamma1, zeroAB, idxGamma1, idxV, idxO]
    have hg2 : getGamma2 (zeroAB idxV idxO x) = getGamma2 x := by
      funext i; simp [getGamma2, zeroAB, idxGamma2, idxV, idxO]
    have hq : getQ (zeroAB idxV idxO x) = getQ x := by
      funext i j; simp [getQ, zeroAB, idxQ, idxV, idxO]
    have hk : getK (zeroAB idxV idxO x) = getK x := by
      funext i j; simp [getK, zeroAB, idxK, idxV, idxO]
    have hwg : getWg (zeroAB idxV idxO x) = getWg x := by
      funext i j; simp [getWg, zeroAB, idxWg, idxV, idxO]
    have hwu : getWu (zeroAB idxV idxO x) = getWu x := by
      funext i j; simp [getWu, zeroAB, idxWu, idxV, idxO]
    have hwd : getWd (zeroAB idxV idxO x) = getWd x := by
      funext i j; simp [getWd, zeroAB, idxWd, idxV, idxO]
    ext ⟨τ', a⟩
    simp only [fullTransformerBlock, swigluResidual, attnResidual, Ψ,
      hg1, hg2, hq, hk, hwg, hwu, hwd, toMat, bilinProdMap, ofMat, extractMat,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    rfl
  exact bilinBlock_imbalance_const_open idxV idxO hiV hiO hdisj
    (fullTransformerBlock useQKNorm τ X) Ψ hfact hs hs' θ u hΨ hθ ht₁ ht₂

/-- **E03 Theorem 2 (QK Circuit Balance Conservation inside the Full Transformer Block)**:
Without QK-Norm (`useQKNorm = false`), logits depend on `(W_Q, W_K)` solely through `W_Qᵀ W_K`,
so `C_{QK} = W_K W_Kᵀ - W_Q W_Qᵀ` is strictly constant along continuous gradient flow for arbitrary
dimensions, input `X`, and time-varying costate `u(t)`. -/
theorem fullTransformerBlock_QK_imbalance_const {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
        let logits : Fin T → Fin T → ℝ := fun τ' σ' =>
          τ * ∑ a : Fin d, ∑ b : Fin d, xHat τ' a * toMat p.1 a b * xHat σ' b
        let ov : Matrix (Fin d) (Fin d) ℝ := getO p.2 * getV p.2
        let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
          X (τ', a) + ∑ σ' : Fin T,
            softmaxVec (logits τ') σ' * (∑ b : Fin d, ov a b * xHat σ' b)
        swigluResidual Z p.2)
      (bilinProdMap idxK (fun p => idxQ (p.2, p.1)) (θ t),
        zeroAB idxK (fun p => idxQ (p.2, p.1)) (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock false τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    getK (θ t₁) * (getK (θ t₁))ᵀ - getQ (θ t₁) * (getQ (θ t₁))ᵀ =
      getK (θ t₂) * (getK (θ t₂))ᵀ - getQ (θ t₂) * (getQ (θ t₂))ᵀ := by
  let iB : Fin d × Fin d_k → BlockIdx d d_k d_v m := fun p => idxQ (p.2, p.1)
  have hiK : Function.Injective (@idxK d d_k d_v m) := fun p q h => by cases h; rfl
  have hiB : Function.Injective iB := fun ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h => by
    simp only [iB] at h; cases h; rfl
  have hdisj : ∀ p q, (@idxK d d_k d_v m) p ≠ iB q := fun _ _ h => by cases h
  let Ψ : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m → TokenSeq T d :=
    fun p =>
      let xHat : Fin T → EuclideanSpace ℝ (Fin d) :=
        fun τ' => rmsNormScaled (getGamma1 p.2) (tokenVec X τ')
      let logits : Fin T → Fin T → ℝ := fun τ' σ' =>
        τ * ∑ a : Fin d, ∑ b : Fin d, xHat τ' a * toMat p.1 a b * xHat σ' b
      let ov : Matrix (Fin d) (Fin d) ℝ := getO p.2 * getV p.2
      let Z : TokenSeq T d := WithLp.toLp 2 fun (τ', a) =>
        X (τ', a) + ∑ σ' : Fin T,
          softmaxVec (logits τ') σ' * (∑ b : Fin d, ov a b * xHat σ' b)
      swigluResidual Z p.2
  have hfact : ∀ x, fullTransformerBlock false τ X x =
      Ψ (bilinProdMap idxK iB x, zeroAB idxK iB x) := by
    intro x
    have hg1 : getGamma1 (zeroAB idxK iB x) = getGamma1 x := by
      funext i; simp [getGamma1, zeroAB, iB, idxGamma1, idxK, idxQ]
    have hg2 : getGamma2 (zeroAB idxK iB x) = getGamma2 x := by
      funext i; simp [getGamma2, zeroAB, iB, idxGamma2, idxK, idxQ]
    have hv : getV (zeroAB idxK iB x) = getV x := by
      funext i j; simp [getV, zeroAB, iB, idxV, idxK, idxQ]
    have ho : getO (zeroAB idxK iB x) = getO x := by
      funext i j; simp [getO, zeroAB, iB, idxO, idxK, idxQ]
    have hwg : getWg (zeroAB idxK iB x) = getWg x := by
      funext i j; simp [getWg, zeroAB, iB, idxWg, idxK, idxQ]
    have hwu : getWu (zeroAB idxK iB x) = getWu x := by
      funext i j; simp [getWu, zeroAB, iB, idxWu, idxK, idxQ]
    have hwd : getWd (zeroAB idxK iB x) = getWd x := by
      funext i j; simp [getWd, zeroAB, iB, idxWd, idxK, idxQ]
    have hlogit : ∀ (τ' σ' : Fin T),
        inner ℝ (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X τ')))
          (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X σ'))) =
        ∑ a : Fin d, ∑ b : Fin d,
          rmsNormScaled (getGamma1 x) (tokenVec X τ') a *
          toMat (bilinProdMap idxK iB x) a b *
          rmsNormScaled (getGamma1 x) (tokenVec X σ') b := by
      intro τ' σ'
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVec,
        toMat, bilinProdMap, ofMat, extractMat, iB, Matrix.mul_apply, getQ, getK,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      calc ∑ k : Fin d_k,
            (∑ b : Fin d, x (idxK (k, b)) * rmsNormScaled (getGamma1 x) (tokenVec X σ') b) *
            (∑ a : Fin d, x (idxQ (k, a)) * rmsNormScaled (getGamma1 x) (tokenVec X τ') a)
          = ∑ k : Fin d_k, ∑ a : Fin d, ∑ b : Fin d,
              rmsNormScaled (getGamma1 x) (tokenVec X τ') a *
              (x (idxQ (k, a)) * x (idxK (k, b))) *
              rmsNormScaled (getGamma1 x) (tokenVec X σ') b := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul_sum, Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin d, ∑ k : Fin d_k, ∑ b : Fin d,
              rmsNormScaled (getGamma1 x) (tokenVec X τ') a *
              (x (idxQ (k, a)) * x (idxK (k, b))) *
              rmsNormScaled (getGamma1 x) (tokenVec X σ') b := Finset.sum_comm
        _ = ∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin d_k,
              rmsNormScaled (getGamma1 x) (tokenVec X τ') a *
              (x (idxQ (k, a)) * x (idxK (k, b))) *
              rmsNormScaled (getGamma1 x) (tokenVec X σ') b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    have hattn_eq : attnResidual false τ X x =
        WithLp.toLp 2 fun q : Fin T × Fin d =>
          X q + ∑ σ' : Fin T,
            softmaxVec (fun k => τ * ∑ a' : Fin d, ∑ b' : Fin d,
              rmsNormScaled (getGamma1 x) (tokenVec X q.1) a' *
              toMat (bilinProdMap idxK iB x) a' b' *
              rmsNormScaled (getGamma1 x) (tokenVec X k) b') σ' *
            (∑ b : Fin d, (getO x * getV x) q.2 b *
              rmsNormScaled (getGamma1 x) (tokenVec X σ') b) := by
      ext ⟨τ', a⟩
      simp only [attnResidual, Bool.false_eq_true, ↓reduceIte]
      have hlog_eq : (fun σ' => τ * inner ℝ
          (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X τ')))
          (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X σ')))) =
          fun σ' => τ * ∑ a' : Fin d, ∑ b' : Fin d,
            rmsNormScaled (getGamma1 x) (tokenVec X τ') a' *
            toMat (bilinProdMap idxK iB x) a' b' *
            rmsNormScaled (getGamma1 x) (tokenVec X σ') b' := by
        funext σ'; rw [hlogit τ' σ']
      simp only [hlog_eq]
    simp only [fullTransformerBlock, Ψ, hattn_eq, hg1, hg2, hv, ho, hwg, hwu, hwd]
    ext ⟨τ', a⟩
    simp only [swigluResidual, tokenVec]
  have hcons := bilinBlock_imbalance_const_open idxK iB hiK hiB hdisj
    (fullTransformerBlock false τ X) Ψ hfact hs hs' θ u hΨ hθ ht₁ ht₂
  have heq_imb : ∀ x : BlockParam d d_k d_v m,
      imbalance (toMat (extractMat idxK x)) (toMat (extractMat iB x)) =
      getK x * (getK x)ᵀ - getQ x * (getQ x)ᵀ := by
    intro x
    have hA : toMat (extractMat idxK x) = getK x := rfl
    have hB : toMat (extractMat iB x) = (getQ x)ᵀ := rfl
    rw [hA, hB, imbalance, Matrix.transpose_transpose]
  rwa [heq_imb (θ t₁), heq_imb (θ t₂)] at hcons

/-- **E03 Theorem 3 (SwiGLU Per-Neuron Balance Conservation inside the Full Transformer Block)**:
For every hidden neuron `j₀ : Fin m`, despite the nonlinear `SiLU` gate and upstream Attention +
RMSNorm + Residual, the scalar energy difference `‖w_{u,j₀}‖² - ‖w_{d,j₀}‖²` is strictly constant
along continuous gradient flow. -/
theorem fullTransformerBlock_swiglu_balance_const {T d d_k d_v m : ℕ}
    (useQKNorm : Bool) (τ : ℝ) (X : TokenSeq T d) (j₀ : Fin m)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΨ : ∀ t ∈ s, DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m =>
        let Z := attnResidual useQKNorm τ X p.2
        let hVec : Fin T → EuclideanSpace ℝ (Fin d) :=
          fun τ' => rmsNormScaled (getGamma2 p.2) (tokenVec Z τ')
        (WithLp.toLp 2 (fun q : Fin T × Fin d =>
          Z q +
          silu (∑ b : Fin d, getWg p.2 j₀ b * hVec q.1 b) *
            (∑ b : Fin d, toMat p.1 q.2 b * hVec q.1 b) +
          ∑ j ∈ Finset.univ.erase j₀,
            silu (∑ b : Fin d, getWg p.2 j b * hVec q.1 b) *
            (∑ b : Fin d, getWu p.2 j b * hVec q.1 b) * getWd p.2 q.2 j) : TokenSeq T d))
      (bilinProdMap (fun p : Fin 1 × Fin d => idxWu (j₀, p.2))
        (fun p : Fin d × Fin 1 => idxWd (p.1, j₀)) (θ t),
        zeroAB (fun p : Fin 1 × Fin d => idxWu (j₀, p.2))
          (fun p : Fin d × Fin 1 => idxWd (p.1, j₀)) (θ t)))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock useQKNorm τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    (∑ b : Fin d, (getWu (θ t₁) j₀ b) ^ 2) - (∑ a : Fin d, (getWd (θ t₁) a j₀) ^ 2) =
      (∑ b : Fin d, (getWu (θ t₂) j₀ b) ^ 2) - (∑ a : Fin d, (getWd (θ t₂) a j₀) ^ 2) := by
  classical
  let iA : Fin 1 × Fin d → BlockIdx d d_k d_v m := fun p => idxWu (j₀, p.2)
  let iB : Fin d × Fin 1 → BlockIdx d d_k d_v m := fun p => idxWd (p.1, j₀)
  have hiA : Function.Injective iA := fun ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h => by
    simp only [iA] at h; cases h; exact Prod.ext (Subsingleton.elim _ _) rfl
  have hiB : Function.Injective iB := fun ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ h => by
    simp only [iB] at h; cases h; exact Prod.ext rfl (Subsingleton.elim _ _)
  have hdisj : ∀ p q, iA p ≠ iB q := fun _ _ h => by cases h
  let Ψ : EuclideanSpace ℝ (Fin d × Fin d) × BlockParam d d_k d_v m → TokenSeq T d :=
    fun p =>
      let Z := attnResidual useQKNorm τ X p.2
      let hVec : Fin T → EuclideanSpace ℝ (Fin d) :=
        fun τ' => rmsNormScaled (getGamma2 p.2) (tokenVec Z τ')
      WithLp.toLp 2 fun q : Fin T × Fin d =>
        Z q +
        silu (∑ b : Fin d, getWg p.2 j₀ b * hVec q.1 b) *
          (∑ b : Fin d, toMat p.1 q.2 b * hVec q.1 b) +
        ∑ j ∈ Finset.univ.erase j₀,
          silu (∑ b : Fin d, getWg p.2 j b * hVec q.1 b) *
          (∑ b : Fin d, getWu p.2 j b * hVec q.1 b) * getWd p.2 q.2 j
  have hfact : ∀ x, fullTransformerBlock useQKNorm τ X x =
      Ψ (bilinProdMap iA iB x, zeroAB iA iB x) := by
    intro x
    have hZ : attnResidual useQKNorm τ X (zeroAB iA iB x) = attnResidual useQKNorm τ X x := by
      have hg1 : getGamma1 (zeroAB iA iB x) = getGamma1 x := by
        funext i; simp [getGamma1, zeroAB, iA, iB, idxGamma1, idxWu, idxWd]
      have hq : getQ (zeroAB iA iB x) = getQ x := by
        funext i j; simp [getQ, zeroAB, iA, iB, idxQ, idxWu, idxWd]
      have hk : getK (zeroAB iA iB x) = getK x := by
        funext i j; simp [getK, zeroAB, iA, iB, idxK, idxWu, idxWd]
      have hv : getV (zeroAB iA iB x) = getV x := by
        funext i j; simp [getV, zeroAB, iA, iB, idxV, idxWu, idxWd]
      have ho : getO (zeroAB iA iB x) = getO x := by
        funext i j; simp [getO, zeroAB, iA, iB, idxO, idxWu, idxWd]
      ext ⟨τ', a⟩; simp only [attnResidual, hg1, hq, hk, hv, ho]
    have hg2 : getGamma2 (zeroAB iA iB x) = getGamma2 x := by
      funext i; simp [getGamma2, zeroAB, iA, iB, idxGamma2, idxWu, idxWd]
    have hwg : getWg (zeroAB iA iB x) = getWg x := by
      funext i j; simp [getWg, zeroAB, iA, iB, idxWg, idxWu, idxWd]
    have hwu_ne : ∀ j ≠ j₀, ∀ b, getWu (zeroAB iA iB x) j b = getWu x j b := by
      intro j hj b; simp [getWu, zeroAB, iA, iB, idxWu, idxWd, hj.symm]
    have hwd_ne : ∀ j ≠ j₀, ∀ a, getWd (zeroAB iA iB x) a j = getWd x a j := by
      intro j hj a; simp [getWd, zeroAB, iA, iB, idxWu, idxWd, hj.symm]
    ext ⟨τ', a⟩
    simp only [fullTransformerBlock, swigluResidual, Ψ, hZ, hg2, hwg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← add_assoc]
    congr 1
    · congr 1
      rw [mul_assoc]
      congr 1
      simp only [toMat, bilinProdMap, ofMat, extractMat, iA, iB, Matrix.mul_apply,
        Fin.sum_univ_one, getWu, getWd, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      have hwu_eq : (∑ b : Fin d, getWu (zeroAB iA iB x) j b *
          rmsNormScaled (getGamma2 x) (tokenVec (attnResidual useQKNorm τ X x) τ') b) =
          ∑ b : Fin d, getWu x j b *
          rmsNormScaled (getGamma2 x) (tokenVec (attnResidual useQKNorm τ X x) τ') b :=
        Finset.sum_congr rfl fun b _ => by rw [hwu_ne j hne b]
      rw [hwu_eq, hwd_ne j hne a]
  have hcons := bilinBlock_imbalance_const_open iA iB hiA hiB hdisj
    (fullTransformerBlock useQKNorm τ X) Ψ hfact hs hs' θ u hΨ hθ ht₁ ht₂
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) hcons
  simpa only [imbalance, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    toMat, extractMat, iA, iB, getWu, getWd, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, sq] using h00

/-! #### 4b. Full-Block QK-Norm Radial Fiber Theorems (Reusing C03 + C04 + C05) -/

/-- Orthogonal split separating `W_Q` from all remaining block parameters. -/
def splitQEquiv (d d_k d_v m : ℕ) :
    ((Fin d_k × Fin d) ⊕
      ((Fin d ⊕ Fin d) ⊕
       ((Fin d_k × Fin d) ⊕ (Fin d_v × Fin d) ⊕ (Fin d × Fin d_v)) ⊕
       ((Fin m × Fin d) ⊕ (Fin m × Fin d) ⊕ (Fin d × Fin m)))) ≃
    BlockIdx d d_k d_v m where
  toFun
    | Sum.inl p => Sum.inr (Sum.inl (Sum.inl p))
    | Sum.inr (Sum.inl g) => Sum.inl g
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl k))) => Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr v))) => Sum.inr (Sum.inl (Sum.inr (Sum.inr v)))
    | Sum.inr (Sum.inr (Sum.inr f)) => Sum.inr (Sum.inr f)
  invFun
    | Sum.inl g => Sum.inr (Sum.inl g)
    | Sum.inr (Sum.inl (Sum.inl p)) => Sum.inl p
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl k))) => Sum.inr (Sum.inr (Sum.inl (Sum.inl k)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr v))) => Sum.inr (Sum.inr (Sum.inl (Sum.inr v)))
    | Sum.inr (Sum.inr f) => Sum.inr (Sum.inr (Sum.inr f))
  left_inv x := by rcases x with p | g | ⟨⟨k | v⟩ | f⟩ <;> rfl
  right_inv y := by rcases y with g | ⟨⟨p | ⟨k | v⟩⟩ | f⟩ <;> rfl

/-- Scale only the `W_Q` block by `c : ℝ`. -/
noncomputable def scaleQ {d d_k d_v m : ℕ} (c : ℝ)
    (θ : BlockParam d d_k d_v m) : BlockParam d d_k d_v m :=
  reindexEucl (splitQEquiv d d_k d_v m) (scaleW c ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ))

/-- Radial vertical direction `V_{rad,Q} = (W_Q, 0)` in `BlockParam`. -/
noncomputable def vradQ {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : BlockParam d d_k d_v m :=
  reindexEucl (splitQEquiv d d_k d_v m) (projW ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ))

/-- Exact global 0-homogeneity of the full QK-Norm Transformer block in `W_Q` (`ε = 0`). -/
theorem fullTransformerBlock_QKNorm_scaleQ {T d d_k d_v m : ℕ} (τ : ℝ) (X : TokenSeq T d)
    {c : ℝ} (hc : 0 < c) (θ : BlockParam d d_k d_v m) :
    fullTransformerBlock true τ X (scaleQ c θ) = fullTransformerBlock true τ X θ := by
  have hg1 : getGamma1 (scaleQ c θ) = getGamma1 θ := by
    funext i; simp [getGamma1, scaleQ, scaleW, splitQEquiv, idxGamma1]
  have hg2 : getGamma2 (scaleQ c θ) = getGamma2 θ := by
    funext i; simp [getGamma2, scaleQ, scaleW, splitQEquiv, idxGamma2]
  have hk : getK (scaleQ c θ) = getK θ := by
    funext i j; simp [getK, scaleQ, scaleW, splitQEquiv, idxK]
  have hv : getV (scaleQ c θ) = getV θ := by
    funext i j; simp [getV, scaleQ, scaleW, splitQEquiv, idxV]
  have ho : getO (scaleQ c θ) = getO θ := by
    funext i j; simp [getO, scaleQ, scaleW, splitQEquiv, idxO]
  have hwg : getWg (scaleQ c θ) = getWg θ := by
    funext i j; simp [getWg, scaleQ, scaleW, splitQEquiv, idxWg]
  have hwu : getWu (scaleQ c θ) = getWu θ := by
    funext i j; simp [getWu, scaleQ, scaleW, splitQEquiv, idxWu]
  have hwd : getWd (scaleQ c θ) = getWd θ := by
    funext i j; simp [getWd, scaleQ, scaleW, splitQEquiv, idxWd]
  have hq : getQ (scaleQ c θ) = c • getQ θ := by
    funext i j; simp [getQ, scaleQ, scaleW, splitQEquiv, idxQ]; ring
  have hattn : attnResidual true τ X (scaleQ c θ) = attnResidual true τ X θ := by
    ext ⟨τ', a⟩
    simp only [attnResidual, ↓reduceIte, hg1, hk, hv, ho, hq]
    have hqnorm : ∀ v : EuclideanSpace ℝ (Fin d),
        rmsNormVec (matVec (c • getQ θ) v) = rmsNormVec (matVec (getQ θ) v) := by
      intro v
      have hmv : matVec (c • getQ θ) v = c • matVec (getQ θ) v := by
        ext i; simp [matVec, Finset.mul_sum, mul_assoc]
      rw [hmv, rmsNormVec_scale hc]
    simp only [hqnorm]
  simp only [fullTransformerBlock, swigluResidual, hattn, hg2, hwg, hwu, hwd]

/-- **E03 Theorem 4 (Full-Block QK-Norm Radial Fiber Package for `W_Q`)**:
Inside the full Pre-Norm Transformer block with QK-Norm (`ε = 0`), at any `C²`-regular point `θ`:
1. `V_{rad,Q} ∈ V_θ = ker DΦ(θ)`;
2. `⟨V_{rad,Q}, S⁺(a, b)⟩ = -K_{W_Q}^{(2)}(a, b)`;
3. `⟨V_{rad,Q}, S⁻(u, v)⟩ = 0` (zero radial holonomy);
4. `L_{V_{rad,Q}} K^{(2)}(a, b) = -2 K_{W_Q}^{(2)}(a, b)` (C03 + C04 radial NTK decay);
5. `⟨V_{rad,Q}, [X_u, X_v]⟩ = 0` (C03 + C05 radial Lie-bracket orthogonality). -/
theorem fullTransformerBlock_Q_radial_subriemannian {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d) {θ : BlockParam d d_k d_v m}
    (hΦ : ContDiffAt ℝ 2 (fullTransformerBlock true τ X) θ)
    (a b u v : TokenSeq T d) :
    (vradQ θ ∈ vertSpace (fullTransformerBlock true τ X) θ) ∧
    (inner ℝ (vradQ θ) (vertCouplingPlus (fullTransformerBlock true τ X) θ a b) =
      -ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitQEquiv d d_k d_v m) y))
        ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradQ θ) (vertCouplingMinus (fullTransformerBlock true τ X) θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 (fullTransformerBlock true τ X) x a b) θ (vradQ θ) =
      -2 * ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitQEquiv d d_k d_v m) y))
        ((reindexEucl (splitQEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradQ θ)
      (lieBracket (horizField (fullTransformerBlock true τ X) u)
        (horizField (fullTransformerBlock true τ X) v) θ) = 0) :=
  reindexed_radial_subriemannian (reindexEucl (splitQEquiv d d_k d_v m)) hΦ
    (fun _ hc x => fullTransformerBlock_QKNorm_scaleQ τ X hc x) a b u v

/-- Continuous gradient flow conserves `‖W_Q(t)‖_F²` identically in a full QK-Norm Transformer block. -/
theorem fullTransformerBlock_Q_norm_const_open {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → BlockParam d d_k d_v m) (u : ℝ → TokenSeq T d)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ (fullTransformerBlock true τ X) (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ (horizField (fullTransformerBlock true τ X) (u t) (θ t)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ‖projW ((reindexEucl (splitQEquiv d d_k d_v m)).symm (θ t₁))‖ ^ 2 =
      ‖projW ((reindexEucl (splitQEquiv d d_k d_v m)).symm (θ t₂))‖ ^ 2 := by
  let e := reindexEucl (splitQEquiv d d_k d_v m)
  have hΦ' : ∀ t ∈ s, DifferentiableAt ℝ (fun y => fullTransformerBlock true τ X (e y)) (e.symm (θ t)) := by
    intro t ht
    have hf : DifferentiableAt ℝ (fullTransformerBlock true τ X) (e (e.symm (θ t))) := by
      rw [e.apply_symm_apply]; exact hΦ t ht
    exact hf.comp (e.symm (θ t)) e.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
  refine norm_sq_W_const_of_horizFlow_open hs hs'
    (fun t => e.symm (θ t)) u hΦ'
    (fun t _ c hc => by
      have h := fullTransformerBlock_QKNorm_scaleQ τ X hc (θ t)
      simpa only [scaleQ, e.symm_apply_apply] using h)
    (fun t ht => by
      have hc := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hθ t ht)
      refine hc.congr_deriv ?_
      rw [horizField_comp_linearIsometryEquiv e (fullTransformerBlock true τ X) (u t) (e.symm (θ t))
        (by rw [e.apply_symm_apply]; exact hΦ t ht), e.apply_symm_apply]
      rfl)
    ht₁ ht₂

/-- Orthogonal split separating `W_K` from all remaining block parameters. -/
def splitKEquiv (d d_k d_v m : ℕ) :
    ((Fin d_k × Fin d) ⊕
      ((Fin d ⊕ Fin d) ⊕
       ((Fin d_k × Fin d) ⊕ (Fin d_v × Fin d) ⊕ (Fin d × Fin d_v)) ⊕
       ((Fin m × Fin d) ⊕ (Fin m × Fin d) ⊕ (Fin d × Fin m)))) ≃
    BlockIdx d d_k d_v m where
  toFun
    | Sum.inl k => Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
    | Sum.inr (Sum.inl g) => Sum.inl g
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl p))) => Sum.inr (Sum.inl (Sum.inl p))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr v))) => Sum.inr (Sum.inl (Sum.inr (Sum.inr v)))
    | Sum.inr (Sum.inr (Sum.inr f)) => Sum.inr (Sum.inr f)
  invFun
    | Sum.inl g => Sum.inr (Sum.inl g)
    | Sum.inr (Sum.inl (Sum.inl p)) => Sum.inr (Sum.inr (Sum.inl (Sum.inl p)))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl k))) => Sum.inl k
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr v))) => Sum.inr (Sum.inr (Sum.inl (Sum.inr v)))
    | Sum.inr (Sum.inr f) => Sum.inr (Sum.inr (Sum.inr f))
  left_inv x := by rcases x with k | g | ⟨⟨p | v⟩ | f⟩ <;> rfl
  right_inv y := by rcases y with g | ⟨⟨p | ⟨k | v⟩⟩ | f⟩ <;> rfl

/-- Scale only the `W_K` block by `c : ℝ`. -/
noncomputable def scaleK {d d_k d_v m : ℕ} (c : ℝ)
    (θ : BlockParam d d_k d_v m) : BlockParam d d_k d_v m :=
  reindexEucl (splitKEquiv d d_k d_v m) (scaleW c ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ))

/-- Radial vertical direction `V_{rad,K} = (W_K, 0)` in `BlockParam`. -/
noncomputable def vradK {d d_k d_v m : ℕ} (θ : BlockParam d d_k d_v m) : BlockParam d d_k d_v m :=
  reindexEucl (splitKEquiv d d_k d_v m) (projW ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ))

/-- Exact global 0-homogeneity of the full QK-Norm Transformer block in `W_K` (`ε = 0`). -/
theorem fullTransformerBlock_QKNorm_scaleK {T d d_k d_v m : ℕ} (τ : ℝ) (X : TokenSeq T d)
    {c : ℝ} (hc : 0 < c) (θ : BlockParam d d_k d_v m) :
    fullTransformerBlock true τ X (scaleK c θ) = fullTransformerBlock true τ X θ := by
  have hg1 : getGamma1 (scaleK c θ) = getGamma1 θ := by
    funext i; simp [getGamma1, scaleK, scaleW, splitKEquiv, idxGamma1]
  have hg2 : getGamma2 (scaleK c θ) = getGamma2 θ := by
    funext i; simp [getGamma2, scaleK, scaleW, splitKEquiv, idxGamma2]
  have hq : getQ (scaleK c θ) = getQ θ := by
    funext i j; simp [getQ, scaleK, scaleW, splitKEquiv, idxQ]
  have hv : getV (scaleK c θ) = getV θ := by
    funext i j; simp [getV, scaleK, scaleW, splitKEquiv, idxV]
  have ho : getO (scaleK c θ) = getO θ := by
    funext i j; simp [getO, scaleK, scaleW, splitKEquiv, idxO]
  have hwg : getWg (scaleK c θ) = getWg θ := by
    funext i j; simp [getWg, scaleK, scaleW, splitKEquiv, idxWg]
  have hwu : getWu (scaleK c θ) = getWu θ := by
    funext i j; simp [getWu, scaleK, scaleW, splitKEquiv, idxWu]
  have hwd : getWd (scaleK c θ) = getWd θ := by
    funext i j; simp [getWd, scaleK, scaleW, splitKEquiv, idxWd]
  have hk : getK (scaleK c θ) = c • getK θ := by
    funext i j; simp [getK, scaleK, scaleW, splitKEquiv, idxK]; ring
  have hattn : attnResidual true τ X (scaleK c θ) = attnResidual true τ X θ := by
    ext ⟨τ', a⟩
    simp only [attnResidual, ↓reduceIte, hg1, hq, hv, ho, hk]
    have hknorm : ∀ v : EuclideanSpace ℝ (Fin d),
        rmsNormVec (matVec (c • getK θ) v) = rmsNormVec (matVec (getK θ) v) := by
      intro v
      have hmv : matVec (c • getK θ) v = c • matVec (getK θ) v := by
        ext i; simp [matVec, Finset.mul_sum, mul_assoc]
      rw [hmv, rmsNormVec_scale hc]
    simp only [hknorm]
  simp only [fullTransformerBlock, swigluResidual, hattn, hg2, hwg, hwu, hwd]

/-- **E03 Theorem 4b (Full-Block QK-Norm Radial Fiber Package for `W_K`)**. -/
theorem fullTransformerBlock_K_radial_subriemannian {T d d_k d_v m : ℕ}
    (τ : ℝ) (X : TokenSeq T d) {θ : BlockParam d d_k d_v m}
    (hΦ : ContDiffAt ℝ 2 (fullTransformerBlock true τ X) θ)
    (a b u v : TokenSeq T d) :
    (vradK θ ∈ vertSpace (fullTransformerBlock true τ X) θ) ∧
    (inner ℝ (vradK θ) (vertCouplingPlus (fullTransformerBlock true τ X) θ a b) =
      -ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitKEquiv d d_k d_v m) y))
        ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradK θ) (vertCouplingMinus (fullTransformerBlock true τ X) θ u v) = 0) ∧
    (fderiv ℝ (fun x => ntk2 (fullTransformerBlock true τ X) x a b) θ (vradK θ) =
      -2 * ntk2W (fun y => fullTransformerBlock true τ X (reindexEucl (splitKEquiv d d_k d_v m) y))
        ((reindexEucl (splitKEquiv d d_k d_v m)).symm θ) a b) ∧
    (inner ℝ (vradK θ)
      (lieBracket (horizField (fullTransformerBlock true τ X) u)
        (horizField (fullTransformerBlock true τ X) v) θ) = 0) :=
  reindexed_radial_subriemannian (reindexEucl (splitKEquiv d d_k d_v m)) hΦ
    (fun _ hc x => fullTransformerBlock_QKNorm_scaleK τ X hc x) a b u v

/-! #### 4c. Non-Vacuous Concrete Witnesses (Full QK-Norm Block & SwiGLU SiLU Holonomy) -/

private lemma contDiffAt_rmsNormScaled {d d_k d_v m : ℕ} {γ : BlockParam d d_k d_v m → Fin d → ℝ}
    {v : BlockParam d d_k d_v m → EuclideanSpace ℝ (Fin d)}
    {θ : BlockParam d d_k d_v m}
    (hγ : ∀ a, ContDiffAt ℝ 2 (fun x => γ x a) θ)
    (hv : ContDiffAt ℝ 2 v θ) (hne : v θ ≠ 0) :
    ContDiffAt ℝ 2 (fun x => rmsNormScaled (γ x) (v x)) θ := by
  have hfun : (fun x => rmsNormScaled (γ x) (v x)) =
      fun x => ∑ a : Fin d, (γ x a * rmsNormVec (v x) a) • basisVec a := by
    funext x; ext a
    rw [eucl_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec, rmsNormScaled]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  rw [hfun]
  refine contDiffAt_finset_sum' fun a _ => ?_
  have hr : ContDiffAt ℝ 2 (fun x => rmsNormVec (v x) a) θ :=
    (coordCLM a).contDiff.contDiffAt.comp θ ((contDiffAt_rmsNormVec hne).comp θ hv)
  exact ((hγ a).mul hr).smul contDiffAt_const

private lemma contDiffAt_matVec_block {d m' n' : ℕ} {d_k d_v m : ℕ}
    (idx : Fin m' × Fin n' → BlockIdx d d_k d_v m)
    {v : BlockParam d d_k d_v m → EuclideanSpace ℝ (Fin n')}
    {θ : BlockParam d d_k d_v m}
    (hv : ContDiffAt ℝ 2 v θ) :
    ContDiffAt ℝ 2 (fun x => matVec (fun i j => x (idx (i, j))) (v x)) θ := by
  have hfun : (fun x => matVec (fun i j => x (idx (i, j))) (v x)) =
      fun x => ∑ i : Fin m', (∑ j : Fin n', x (idx (i, j)) * v x j) • basisVec i := by
    funext x; ext i
    rw [eucl_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, basisVec, matVec]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hfun]
  refine contDiffAt_finset_sum' fun i _ => ?_
  refine (contDiffAt_finset_sum' fun j _ => ?_).smul contDiffAt_const
  exact (coordCLM (idx (i, j))).contDiff.contDiffAt.mul
    ((coordCLM j).contDiff.contDiffAt.comp θ hv)

/-- **Non-vacuous concrete witness on a full `T=2, d=2, d_k=2, d_v=2, m=1` QK-Norm Transformer
block**: proves `ContDiffAt ℝ 2`, `ntk2W > 0`, strict radial NTK decay
`L_{V_{rad,Q}} K^{(2)} < 0`, strict radial coupling `⟨V_{rad,Q}, S⁺⟩ < 0`, and zero radial
holonomy `⟨V_{rad,Q}, S⁻⟩ = 0`. -/
theorem fullTransformerBlock_Q_radial_witness :
    let X : TokenSeq 2 2 := WithLp.toLp 2 fun (t, a) => if t = a then 1 else 0
    let θ₀ : BlockParam 2 2 2 1 := WithLp.toLp 2 fun idx =>
      match idx with
      | Sum.inl (Sum.inl _) => 1
      | Sum.inl (Sum.inr _) => 1
      | Sum.inr (Sum.inl (Sum.inl (i, j))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl (i, j)))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, j))))) => if i = j then 1 else 0
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (i, j))))) => if i = j then 1 else 0
      | Sum.inr (Sum.inr (Sum.inl (_, j))) => if j = 0 then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, j)))) => if j = 0 then 1 else 0
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, _)))) => if i = 0 then 1 else 0
    let Φ := fullTransformerBlock true 1 X
    let e01 : TokenSeq 2 2 := basisVec (0, 1)
    let e := reindexEucl (splitQEquiv 2 2 2 1)
    (vradQ θ₀ ∈ vertSpace Φ θ₀) ∧
    (0 < ntk2W (fun y => Φ (e y)) (e.symm θ₀) e01 e01) ∧
    (inner ℝ (vradQ θ₀) (vertCouplingPlus Φ θ₀ e01 e01) < 0) ∧
    (inner ℝ (vradQ θ₀) (vertCouplingMinus Φ θ₀ e01 e01) = 0) ∧
    (fderiv ℝ (fun x => ntk2 Φ x e01 e01) θ₀ (vradQ θ₀) < 0) := by
  intro X θ₀ Φ e01 e
  have hX_ne : ∀ t : Fin 2, tokenVec X t ≠ 0 := by
    intro t ht
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v t) ht
    simp [tokenVec, X] at h
  have hnormX : ∀ t : Fin 2, rmsNormScaled (getGamma1 θ₀) (tokenVec X t) =
      WithLp.toLp 2 fun a : Fin 2 => if t = a then Real.sqrt 2 else 0 := by
    intro t; ext a
    have hsq : inner ℝ (tokenVec X t) (tokenVec X t) = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      fin_cases t <;> simp [tokenVec, X]
    change getGamma1 θ₀ a * ((Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ (tokenVec X t) (tokenVec X t))) *
      tokenVec X t a) = if t = a then Real.sqrt 2 else 0
    rw [hsq, Real.sqrt_one, div_one]
    simp only [getGamma1, idxGamma1, θ₀, one_mul, tokenVec, X]
    by_cases hta : t = a <;> simp [hta]
  have hmvQ_eq : ∀ t : Fin 2, matVec (getQ θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t)) =
      WithLp.toLp 2 fun a : Fin 2 => if t = a then Real.sqrt 2 else 0 := by
    intro t; rw [hnormX t]; ext i
    fin_cases t <;> fin_cases i <;>
      simp [matVec, getQ, idxQ, θ₀]
  have hmvK_eq : ∀ t : Fin 2, matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t)) =
      WithLp.toLp 2 fun a : Fin 2 => if t = a then Real.sqrt 2 else 0 := by
    intro t; rw [hnormX t]; ext i
    fin_cases t <;> fin_cases i <;>
      simp [matVec, getK, idxK, θ₀]
  have hmvQ_ne : ∀ t : Fin 2, matVec (getQ θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t)) ≠ 0 := by
    intro t ht
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v t) ht
    rw [hmvQ_eq t] at h; simp at h
  have hmvK_ne : ∀ t : Fin 2, matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t)) ≠ 0 := by
    intro t ht
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v t) ht
    rw [hmvK_eq t] at h; simp at h
  have hZ_ne : ∀ t : Fin 2, tokenVec (attnResidual true 1 X θ₀) t ≠ 0 := by
    intro t ht
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v t) ht
    have htok_eq : ∀ s : Fin 2, (WithLp.toLp 2 fun a => X.ofLp (s, a)) = tokenVec X s := fun _ => rfl
    change X (t, t) + ∑ s : Fin 2,
      softmaxVec (fun k => 1 * inner ℝ
        (rmsNormVec (matVec (getQ θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t))))
        (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X k))))) s *
      (∑ b : Fin 2, (getO θ₀ * getV θ₀) t b * rmsNormScaled (getGamma1 θ₀) (tokenVec X s) b) = 0 at h
    have hsum_nn : 0 ≤ ∑ s : Fin 2,
        softmaxVec (fun k => 1 * inner ℝ
          (rmsNormVec (matVec (getQ θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X t))))
          (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X k))))) s *
        (∑ b : Fin 2, (getO θ₀ * getV θ₀) t b * rmsNormScaled (getGamma1 θ₀) (tokenVec X s) b) := by
      refine Finset.sum_nonneg fun s _ => mul_nonneg (softmaxVec_pos (by norm_num) _ s).le ?_
      rw [hnormX s]
      refine Finset.sum_nonneg fun b _ => ?_
      have hov : 0 ≤ (getO θ₀ * getV θ₀) t b := by
        fin_cases t <;> fin_cases b <;>
          simp [getO, getV, idxO, idxV, θ₀, Matrix.mul_apply]
      exact mul_nonneg hov (by change 0 ≤ if s = b then Real.sqrt 2 else 0; split_ifs <;> positivity)
    have hXt : X (t, t) = 1 := by simp [X]
    linarith
  have hxHat_c2 : ∀ t : Fin 2,
      ContDiffAt ℝ 2 (fun x : BlockParam 2 2 2 1 => rmsNormScaled (getGamma1 x) (tokenVec X t)) θ₀ :=
    fun t => contDiffAt_rmsNormScaled (fun a => (coordCLM (idxGamma1 a)).contDiff.contDiffAt)
      contDiffAt_const (hX_ne t)
  have hq_c2 : ∀ t : Fin 2, ContDiffAt ℝ 2
      (fun x : BlockParam 2 2 2 1 =>
        rmsNormVec (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X t)))) θ₀ := by
    intro t
    change ContDiffAt ℝ 2 (rmsNormVec ∘ fun x : BlockParam 2 2 2 1 =>
      matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X t))) θ₀
    exact (contDiffAt_rmsNormVec (hmvQ_ne t)).comp θ₀ (contDiffAt_matVec_block idxQ (hxHat_c2 t))
  have hk_c2 : ∀ t : Fin 2, ContDiffAt ℝ 2
      (fun x : BlockParam 2 2 2 1 =>
        rmsNormVec (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X t)))) θ₀ := by
    intro t
    change ContDiffAt ℝ 2 (rmsNormVec ∘ fun x : BlockParam 2 2 2 1 =>
      matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X t))) θ₀
    exact (contDiffAt_rmsNormVec (hmvK_ne t)).comp θ₀ (contDiffAt_matVec_block idxK (hxHat_c2 t))
  have hattn_c2 : ContDiffAt ℝ 2 (attnResidual true 1 X) θ₀ := by
    have hfun : attnResidual true 1 X = fun x : BlockParam 2 2 2 1 =>
        ∑ p : Fin 2 × Fin 2,
          (X p + ∑ s : Fin 2,
            softmaxVec (fun k => 1 * inner ℝ
              (rmsNormVec (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X p.1))))
              (rmsNormVec (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X k))))) s *
            (∑ b : Fin 2, (getO x * getV x) p.2 b *
              rmsNormScaled (getGamma1 x) (tokenVec X s) b)) • basisVec p := by
      funext x; ext q
      rw [eucl_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, basisVec, attnResidual, ↓reduceIte]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp; simp [hp.symm]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [hfun]
    refine contDiffAt_finset_sum' fun ⟨t, a⟩ _ => ?_
    refine (contDiffAt_const.add (contDiffAt_finset_sum' fun s _ => ?_)).smul contDiffAt_const
    have hlog_c2 : ∀ k : Fin 2, ContDiffAt ℝ 2
        (fun x : BlockParam 2 2 2 1 =>
          1 * inner ℝ
            (rmsNormVec (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X t))))
            (rmsNormVec (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X k))))) θ₀ :=
      fun k => contDiffAt_const.mul ((hq_c2 t).inner ℝ (hk_c2 k))
    have hsm_c2 : ContDiffAt ℝ 2
        (fun x : BlockParam 2 2 2 1 =>
          softmaxVec (fun k => 1 * inner ℝ
            (rmsNormVec (matVec (getQ x) (rmsNormScaled (getGamma1 x) (tokenVec X t))))
            (rmsNormVec (matVec (getK x) (rmsNormScaled (getGamma1 x) (tokenVec X k))))) s) θ₀ := by
      unfold softmaxVec
      refine (Real.contDiff_exp.contDiffAt.comp θ₀ (hlog_c2 s)).div
        (contDiffAt_finset_sum' fun k _ => Real.contDiff_exp.contDiffAt.comp θ₀ (hlog_c2 k)) ?_
      exact ne_of_gt (softmaxVec_denom_pos (by norm_num) _)
    have hov_c2 : ContDiffAt ℝ 2
        (fun x : BlockParam 2 2 2 1 =>
          ∑ b : Fin 2, (getO x * getV x) a b *
            rmsNormScaled (getGamma1 x) (tokenVec X s) b) θ₀ := by
      refine contDiffAt_finset_sum' fun b _ => ?_
      have hmat : ContDiffAt ℝ 2 (fun x : BlockParam 2 2 2 1 => (getO x * getV x) a b) θ₀ := by
        simp only [Matrix.mul_apply, getO, getV]
        exact contDiffAt_finset_sum' fun r _ =>
          (coordCLM (idxO (a, r))).contDiff.contDiffAt.mul
            (coordCLM (idxV (r, b))).contDiff.contDiffAt
      exact hmat.mul ((coordCLM b).contDiff.contDiffAt.comp θ₀ (hxHat_c2 s))
    exact hsm_c2.mul hov_c2
  have hC2 : ContDiffAt ℝ 2 Φ θ₀ := by
    have htokZ : ∀ t : Fin 2,
        ContDiffAt ℝ 2 (fun x => tokenVec (attnResidual true 1 X x) t) θ₀ := by
      intro t
      have hfun : (fun x : BlockParam 2 2 2 1 => tokenVec (attnResidual true 1 X x) t) =
          fun x : BlockParam 2 2 2 1 => ∑ a : Fin 2, (attnResidual true 1 X x (t, a)) • basisVec a := by
        funext x; ext a
        rw [eucl_sum_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, basisVec, tokenVec]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hfun]
      exact contDiffAt_finset_sum' fun a _ =>
        ((coordCLM (t, a)).contDiff.contDiffAt.comp θ₀ hattn_c2).smul contDiffAt_const
    have hh_c2 : ∀ t : Fin 2, ContDiffAt ℝ 2
        (fun x => rmsNormScaled (getGamma2 x) (tokenVec (attnResidual true 1 X x) t)) θ₀ :=
      fun t => contDiffAt_rmsNormScaled (fun a => (coordCLM (idxGamma2 a)).contDiff.contDiffAt)
        (htokZ t) (hZ_ne t)
    have hfun : Φ = fun x =>
        ∑ p : Fin 2 × Fin 2,
          (attnResidual true 1 X x p + ∑ j : Fin 1,
            silu (∑ b : Fin 2, getWg x j b *
              rmsNormScaled (getGamma2 x) (tokenVec (attnResidual true 1 X x) p.1) b) *
            (∑ b : Fin 2, getWu x j b *
              rmsNormScaled (getGamma2 x) (tokenVec (attnResidual true 1 X x) p.1) b) *
            getWd x p.2 j) • basisVec p := by
      funext x; ext q
      rw [eucl_sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, basisVec,
        Φ, fullTransformerBlock, swigluResidual]
      rw [Finset.sum_eq_single q]
      · simp
      · intro p _ hp; simp [hp.symm]
      · intro hq; exact (hq (Finset.mem_univ q)).elim
    rw [hfun]
    refine contDiffAt_finset_sum' fun ⟨t, a⟩ _ => ?_
    refine (((coordCLM (t, a)).contDiff.contDiffAt.comp θ₀ hattn_c2).add
      (contDiffAt_finset_sum' fun j _ => ?_)).smul contDiffAt_const
    have hg : ContDiffAt ℝ 2
        (fun x => ∑ b : Fin 2, getWg x j b *
          rmsNormScaled (getGamma2 x) (tokenVec (attnResidual true 1 X x) t) b) θ₀ :=
      contDiffAt_finset_sum' fun b _ =>
        (coordCLM (idxWg (j, b))).contDiff.contDiffAt.mul
          ((coordCLM b).contDiff.contDiffAt.comp θ₀ (hh_c2 t))
    have hu : ContDiffAt ℝ 2
        (fun x => ∑ b : Fin 2, getWu x j b *
          rmsNormScaled (getGamma2 x) (tokenVec (attnResidual true 1 X x) t) b) θ₀ :=
      contDiffAt_finset_sum' fun b _ =>
        (coordCLM (idxWu (j, b))).contDiff.contDiffAt.mul
          ((coordCLM b).contDiff.contDiffAt.comp θ₀ (hh_c2 t))
    exact ((contDiff_silu.contDiffAt.comp θ₀ hg).mul hu).mul
      (coordCLM (idxWd (a, j))).contDiff.contDiffAt
  have hpkg := fullTransformerBlock_Q_radial_subriemannian 1 X hC2 e01 e01 e01 e01
  -- Prove non-vanishing directional derivative along δQ = E_{1, 0} on output coordinate (0, 1).
  have hntk_pos : 0 < ntk2W (fun y => Φ (e y)) (e.symm θ₀) e01 e01 := by
    classical
    let δ : BlockParam 2 2 2 1 := basisVec (idxQ (1, 0))
    have hcurve : ∀ ε : ℝ, Φ (θ₀ + ε • δ) (0, 1) =
        Real.sqrt 2 * sigmoid (2 * ε / Real.sqrt (1 + ε ^ 2) - 2 / Real.sqrt (1 + ε ^ 2)) := by
      intro ε
      have hθe_g1 : getGamma1 (θ₀ + ε • δ) = getGamma1 θ₀ := by
        funext i; simp [getGamma1, δ, basisVec, idxGamma1, idxQ]
      have hθe_k : getK (θ₀ + ε • δ) = getK θ₀ := by
        funext i j; simp [getK, δ, basisVec, idxK, idxQ]
      have hθe_v : getV (θ₀ + ε • δ) = getV θ₀ := by
        funext i j; simp [getV, δ, basisVec, idxV, idxQ]
      have hθe_o : getO (θ₀ + ε • δ) = getO θ₀ := by
        funext i j; simp [getO, δ, basisVec, idxO, idxQ]
      have hθe_wd : getWd (θ₀ + ε • δ) 1 0 = 0 := by
        simp [getWd, δ, basisVec, idxWd, idxQ, θ₀]
      have hq0 : matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0)) =
          WithLp.toLp 2 fun i : Fin 2 => match i with | 0 => Real.sqrt 2 | 1 => ε * Real.sqrt 2 := by
        rw [hnormX 0]; ext i; fin_cases i <;>
          simp [matVec, getQ, δ, basisVec, idxQ, θ₀, Fin.sum_univ_two]
      have hk0 : rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))) =
          WithLp.toLp 2 fun i : Fin 2 => match i with | 0 => Real.sqrt 2 | 1 => 0 := by
        rw [hmvK_eq 0]; ext i
        have hsq : inner ℝ (WithLp.toLp 2 fun a : Fin 2 => if (0 : Fin 2) = a then Real.sqrt 2 else 0)
            (WithLp.toLp 2 fun a : Fin 2 => if (0 : Fin 2) = a then Real.sqrt 2 else 0) = 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hdiv : Real.sqrt (2 : ℝ) / Real.sqrt 2 = 1 :=
          div_self (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
        fin_cases i <;> simp only [rmsNormVec, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, hsq, hdiv, one_mul] <;> simp
      have hk1 : rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 1))) =
          WithLp.toLp 2 fun i : Fin 2 => match i with | 0 => 0 | 1 => Real.sqrt 2 := by
        rw [hmvK_eq 1]; ext i
        have hsq : inner ℝ (WithLp.toLp 2 fun a : Fin 2 => if (1 : Fin 2) = a then Real.sqrt 2 else 0)
            (WithLp.toLp 2 fun a : Fin 2 => if (1 : Fin 2) = a then Real.sqrt 2 else 0) = 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_two]
          simp [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hdiv : Real.sqrt (2 : ℝ) / Real.sqrt 2 = 1 :=
          div_self (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
        fin_cases i <;> simp only [rmsNormVec, PiLp.smul_apply, smul_eq_mul, Nat.cast_ofNat, hsq, hdiv, one_mul] <;> simp
      have hq0_sq : inner ℝ (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0)))
          (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))) =
          2 * (1 + ε ^ 2) := by
        rw [hq0]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith [hs2]
      have hq0_norm : rmsNormVec (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))) =
          WithLp.toLp 2 fun i : Fin 2 => match i with
            | 0 => Real.sqrt 2 / Real.sqrt (1 + ε ^ 2)
            | 1 => ε * Real.sqrt 2 / Real.sqrt (1 + ε ^ 2) := by
        unfold rmsNormVec
        rw [hq0_sq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hq0]
        ext i
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        have hsr : Real.sqrt (1 + ε ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hs2, hsr]
      have hsm_eq : softmaxVec (fun k => 1 * inner ℝ
          (rmsNormVec (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))))
          (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X k))))) 1 =
          sigmoid (2 * ε / Real.sqrt (1 + ε ^ 2) - 2 / Real.sqrt (1 + ε ^ 2)) := by
        let z : Fin 2 → ℝ := fun k => 1 * inner ℝ
          (rmsNormVec (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))))
          (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X k))))
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hz0 : z 0 = 2 / Real.sqrt (1 + ε ^ 2) := by
          dsimp only [z]; rw [hq0_norm, hk0]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
            zero_mul, add_zero, one_mul]
          rw [show Real.sqrt 2 * (Real.sqrt 2 / Real.sqrt (1 + ε ^ 2)) =
            (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt (1 + ε ^ 2) by ring, hs2]
        have hz1 : z 1 = 2 * ε / Real.sqrt (1 + ε ^ 2) := by
          dsimp only [z]; rw [hq0_norm, hk1]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
            zero_mul, zero_add, one_mul]
          rw [show Real.sqrt 2 * (ε * Real.sqrt 2 / Real.sqrt (1 + ε ^ 2)) =
            ε * (Real.sqrt 2 * Real.sqrt 2) / Real.sqrt (1 + ε ^ 2) by ring, hs2]
          ring
        have hswap : softmaxVec z 1 = softmaxVec (fun i : Fin 2 => z (1 - i)) 0 := by
          unfold softmaxVec
          simp only [Fin.sum_univ_two, show (1 : Fin 2) - 0 = 1 by decide,
            show (1 : Fin 2) - 1 = 0 by decide]
          rw [add_comm (Real.exp (z 0))]
        rw [hswap, softmax2_eq_sigmoid]
        simp only [show (1 : Fin 2) - 0 = 1 by decide, show (1 : Fin 2) - 1 = 0 by decide, hz0, hz1]
      simp only [Φ, fullTransformerBlock, swigluResidual, Fin.sum_univ_one, hθe_wd, mul_zero,
        add_zero, attnResidual, ↓reduceIte, hθe_g1, hθe_k, hθe_v, hθe_o]
      have hX01 : X (0, 1) = 0 := by simp [X]
      rw [hX01, zero_add, Fin.sum_univ_two]
      rw [show (fun s => 1 * inner ℝ
        (rmsNormVec (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))))
        (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X s))))) =
        (fun k => 1 * inner ℝ
        (rmsNormVec (matVec (getQ (θ₀ + ε • δ)) (rmsNormScaled (getGamma1 θ₀) (tokenVec X 0))))
        (rmsNormVec (matVec (getK θ₀) (rmsNormScaled (getGamma1 θ₀) (tokenVec X k))))) from rfl]
      rw [hsm_eq]
      have ht0 : ∑ b : Fin 2, (getO θ₀ * getV θ₀) 1 b *
          rmsNormScaled (getGamma1 θ₀) (tokenVec X 0) b = 0 := by
        rw [hnormX 0]
        simp [getO, getV, idxO, idxV, θ₀, Matrix.mul_apply, Fin.sum_univ_two]
      have ht1 : ∑ b : Fin 2, (getO θ₀ * getV θ₀) 1 b *
          rmsNormScaled (getGamma1 θ₀) (tokenVec X 1) b = Real.sqrt 2 := by
        rw [hnormX 1]
        simp [getO, getV, idxO, idxV, θ₀, Matrix.mul_apply, Fin.sum_univ_two]
      rw [ht0, ht1, mul_zero, zero_add, mul_comm]
    have hline_deriv : HasDerivAt (fun ε : ℝ => Φ (θ₀ + ε • δ) (0, 1))
        (inner ℝ (horizField Φ e01 θ₀) δ) 0 := by
      have hdiff : DifferentiableAt ℝ Φ θ₀ := hC2.differentiableAt (by norm_num)
      have hcomp := (innerSL ℝ e01).hasFDerivAt.comp θ₀ hdiff.hasFDerivAt
      have hpath : HasDerivAt (fun ε : ℝ => θ₀ + ε • δ) δ 0 := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add θ₀
      have hfun : (fun ε : ℝ => Φ (θ₀ + ε • δ) (0, 1)) =
          fun ε : ℝ => inner ℝ e01 (Φ (θ₀ + ε • δ)) := by
        funext ε; exact (inner_basisVec_left (0, 1) _).symm
      rw [hfun]
      have hcomp' : HasFDerivAt (fun x => inner ℝ e01 (Φ x))
          ((innerSL ℝ e01).comp (fderiv ℝ Φ θ₀)) (θ₀ + (0 : ℝ) • δ) := by
        simpa only [zero_smul, add_zero] using hcomp
      have hd := hcomp'.comp_hasDerivAt (0 : ℝ) hpath
      refine hd.congr_deriv ?_
      change inner ℝ e01 (fderiv ℝ Φ θ₀ δ) = inner ℝ (horizField Φ e01 θ₀) δ
      exact (inner_horizField_eq_inner_fderiv e01 hdiff δ).symm
    have hrhs_deriv : HasDerivAt
        (fun ε : ℝ => Real.sqrt 2 *
          sigmoid (2 * ε / Real.sqrt (1 + ε ^ 2) - 2 / Real.sqrt (1 + ε ^ 2)))
        (Real.sqrt 2 * (sigmoid (-2) * (1 - sigmoid (-2)) * 2)) 0 := by
      have hsq : HasDerivAt (fun ε : ℝ => 1 + ε ^ 2) 0 0 := by
        have h := ((hasDerivAt_pow 2 (0 : ℝ))).const_add 1
        simpa using h
      have hrt : HasDerivAt (fun ε : ℝ => Real.sqrt (1 + ε ^ 2)) 0 0 := by
        have h := hsq.sqrt (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)
        simpa using h
      have h1 : HasDerivAt (fun ε : ℝ => 2 * ε / Real.sqrt (1 + ε ^ 2)) 2 0 := by
        have hnum : HasDerivAt (fun ε : ℝ => 2 * ε) 2 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
        have h := hnum.div hrt (by norm_num : Real.sqrt (1 + 0 ^ 2) ≠ 0)
        simpa using h
      have h2 : HasDerivAt (fun ε : ℝ => 2 / Real.sqrt (1 + ε ^ 2)) 0 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hrt
          (by norm_num : Real.sqrt (1 + 0 ^ 2) ≠ 0)
        simpa using h
      have harg := h1.sub h2
      have hs0 : HasDerivAt sigmoid (sigmoid (-2) * (1 - sigmoid (-2)))
          (((fun ε : ℝ => 2 * ε / Real.sqrt (1 + ε ^ 2)) -
            fun ε : ℝ => 2 / Real.sqrt (1 + ε ^ 2)) 0) := by
        simpa using hasDerivAt_sigmoid (-2)
      have hs := hs0.comp (0 : ℝ) harg
      have hm := hs.const_mul (Real.sqrt 2)
      refine hm.congr_deriv ?_
      ring
    have hval_eq : inner ℝ (horizField Φ e01 θ₀) δ =
        Real.sqrt 2 * (sigmoid (-2) * (1 - sigmoid (-2)) * 2) := by
      have heq_f : (fun ε : ℝ => Φ (θ₀ + ε • δ) (0, 1)) =
          fun ε : ℝ => Real.sqrt 2 *
            sigmoid (2 * ε / Real.sqrt (1 + ε ^ 2) - 2 / Real.sqrt (1 + ε ^ 2)) :=
        funext hcurve
      rw [heq_f] at hline_deriv
      exact hline_deriv.unique hrhs_deriv
    have hne0 : inner ℝ (horizField Φ e01 θ₀) δ ≠ 0 := by
      rw [hval_eq]
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hp := sigmoid_pos (-2)
      have hlt := sigmoid_lt_one (-2)
      exact ne_of_gt (mul_pos hs2 (mul_pos (mul_pos hp (by linarith)) (by norm_num)))
    have hproj_eq : projW (horizField (fun y => Φ (e y)) e01 (e.symm θ₀)) (Sum.inl (1, 0)) =
        inner ℝ (horizField Φ e01 θ₀) δ := by
      rw [projW_apply_inl, horizField_comp_linearIsometryEquiv e Φ e01 (e.symm θ₀)
        (by rw [e.apply_symm_apply]; exact hC2.differentiableAt (by norm_num)),
        e.apply_symm_apply, reindexEucl_symm_apply]
      change horizField Φ e01 θ₀ (idxQ (1, 0)) = inner ℝ (horizField Φ e01 θ₀) (basisVec (idxQ (1, 0)))
      rw [real_inner_comm, inner_basisVec_left]
    have hpw_ne : projW (horizField (fun y => Φ (e y)) e01 (e.symm θ₀)) ≠ 0 := by
      intro hz
      have h := congrArg (fun v => v (Sum.inl (1, 0))) hz
      dsimp only at h
      rw [hproj_eq] at h
      exact hne0 h
    unfold ntk2W
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hpw_ne)
  exact ⟨hpkg.1, hntk_pos, by linarith [hpkg.2.1], hpkg.2.2.1, by linarith [hpkg.2.2.2.1]⟩

private lemma vertProj_eq_rank1' {E F : Type*}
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
    let q := (inner ℝ v w / inner ℝ v v) • v
    have hq_mem : q ∈ vertSpace Φ θ := Submodule.smul_mem _ _ hv_mem
    have hdiff_mem : vertProj Φ θ w - q ∈ vertSpace Φ θ :=
      Submodule.sub_mem _ (vertProj_mem_vertSpace Φ θ w) hq_mem
    have hdiff_zero : inner ℝ (vertProj Φ θ w - q) (vertProj Φ θ w - q) = 0 := by
      have h1 := inner_vertProj_of_mem Φ θ hdiff_mem w
      rcases hspan _ hdiff_mem with ⟨t, ht⟩
      have h2 : inner ℝ (vertProj Φ θ w - q) (w - q) = 0 := by
        rw [ht, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
        dsimp only [q]
        rw [inner_smul_right]
        field_simp [hvv_ne]
        ring
      rw [inner_sub_right] at h2 ⊢
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff_zero)

/-- **SwiGLU SiLU-Gate Curvature Holonomy Witness**:
Reusing E01 (`twoLayerNet silu X`), for a single SwiGLU gate slice (`m = 1, d = 2, N = 2`,
`X = [(1, 0), (1, 1)]`, `θ₀ = (w_d = 1, w_g = (0, 1))`), `SiLU''` drives strictly positive
holonomy pairing:
`⟨S⁺(e₀, e₁), S⁻(e₀, e₁)⟩ = p⁴ (5 - 3p)(1 - p)(3 - 2p) / (16 (g₁² + p²)) > 0`,
where `p = sigmoid 1 ∈ (0, 1)` and `g₁ = p (2 - p)`. -/
theorem swiglu_gate_silu_holonomy_witness :
    let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun α =>
      match α with
      | 0 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
      | 1 => WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 1
    let θ₀ : TwoLayerParam 1 2 :=
      twoLayerVec (fun _ => 1) (fun _ k => match k with | 0 => 0 | 1 => 1)
    let Φ := twoLayerNet silu X
    let p := sigmoid 1
    let g₁ := p * (2 - p)
    inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) =
      (p ^ 4 * (5 - 3 * p) * (1 - p) * (3 - 2 * p)) / (16 * (g₁ ^ 2 + p ^ 2)) ∧
    0 < inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) ∧
    vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1) ≠ 0 := by
  intro X θ₀ Φ p g₁
  have hσ : ∀ j α, ContDiffAt ℝ 2 silu (preActCLM X j α θ₀) :=
    fun _ _ => contDiff_silu.contDiffAt
  have hσ_diff : ∀ j α, DifferentiableAt ℝ silu (preActCLM X j α θ₀) :=
    fun j α => (hσ j α).differentiableAt (by norm_num)
  have hΦ_diff : DifferentiableAt ℝ Φ θ₀ :=
    (twoLayer_contDiffAt silu X hσ).differentiableAt (by norm_num)
  have hz0 : preActCLM X 0 0 θ₀ = 0 := by simp [preActCLM_apply, X, θ₀, Fin.sum_univ_two]
  have hz1 : preActCLM X 0 1 θ₀ = 1 := by simp [preActCLM_apply, X, θ₀, Fin.sum_univ_two]
  have hg1_eq : deriv silu 1 = g₁ := by rw [deriv_silu_eq]; dsimp only [g₁, p]; ring
  have hc1_eq : deriv (deriv silu) 1 = p * (1 - p) * (3 - 2 * p) := by
    rw [deriv_deriv_silu_eq]; dsimp only [p]; ring
  have hp_pos : 0 < p := sigmoid_pos 1
  have hp_lt : p < 1 := sigmoid_lt_one 1
  have hg1_pos : 0 < g₁ := by dsimp only [g₁]; nlinarith
  let v : TwoLayerParam 1 2 :=
    twoLayerVec (fun _ => g₁) (fun _ k => match k with | 0 => 0 | 1 => -p)
  have horth_eq : ∀ w : TwoLayerParam 1 2, w ∈ vertSpace Φ θ₀ ↔
      w (Sum.inr (0, 0)) = 0 ∧ w (Sum.inl 0) * p + w (Sum.inr (0, 1)) * g₁ = 0 := by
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
      rw [twoLayer_horizField_eq silu X hσ_diff] at h0 h1
      simp [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
        actS, featG, deriv_silu_zero, hg1_eq, hz0, hz1, X, stdE, θ₀, silu] at h0 h1
      rw [h0] at h1
      exact ⟨h0, by linarith⟩
    · rintro ⟨h0, h1⟩
      change fderiv ℝ Φ θ₀ w = 0
      ext α
      rw [← inner_stdE_left α, ← inner_horizField_eq_inner_fderiv (stdE α) hΦ_diff,
        twoLayer_horizField_eq silu X hσ_diff]
      fin_cases α <;>
        (simp [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
          Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
          actS, featG, deriv_silu_zero, hg1_eq, hz0, hz1, X, stdE, θ₀, silu, p, h0, h1];
          try linarith)
  have hv_mem : v ∈ vertSpace Φ θ₀ := (horth_eq v).mpr ⟨rfl, by simp [v]; ring⟩
  have hvv : inner ℝ v v = g₁ ^ 2 + p ^ 2 := by
    simp only [v, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, twoLayerVec_inl, twoLayerVec_inr]
    ring
  have hvv_pos : 0 < inner ℝ v v := by rw [hvv]; positivity
  have hspan : ∀ w ∈ vertSpace Φ θ₀, ∃ t : ℝ, w = t • v := by
    intro w hw
    rcases (horth_eq w).mp hw with ⟨hw0, hw1⟩
    let D := g₁ ^ 2 + p ^ 2
    have hD_ne : D ≠ 0 := ne_of_gt (by dsimp only [D]; positivity)
    refine ⟨(w (Sum.inl 0) * g₁ - w (Sum.inr (0, 1)) * p) / D, ?_⟩
    ext idx
    cases idx with
    | inl j =>
        fin_cases j
        simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, v, twoLayerVec_inl]
        rw [div_mul_eq_mul_div, eq_div_iff hD_ne]
        apply sub_eq_zero.mp
        calc w (Sum.inl 0) * D - (w (Sum.inl 0) * g₁ - w (Sum.inr (0, 1)) * p) * g₁
            = p * (w (Sum.inl 0) * p + w (Sum.inr (0, 1)) * g₁) := by dsimp only [D]; ring
          _ = 0 := by rw [hw1, mul_zero]
    | inr jk =>
        rcases jk with ⟨j, k⟩; fin_cases j; fin_cases k
        · simp [hw0, v]
        · simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul, v, twoLayerVec_inr]
          rw [div_mul_eq_mul_div, eq_div_iff hD_ne]
          apply sub_eq_zero.mp
          calc w (Sum.inr (0, 1)) * D - (w (Sum.inl 0) * g₁ - w (Sum.inr (0, 1)) * p) * (-p)
              = g₁ * (w (Sum.inl 0) * p + w (Sum.inr (0, 1)) * g₁) := by dsimp only [D]; ring
            _ = 0 := by rw [hw1, mul_zero]
  have hproj_plus : vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1) =
      ((p ^ 2 * (5 - 3 * p) / 4) / inner ℝ v v) • v := by
    unfold vertCouplingPlus vertCoupling vertProj
    rw [← map_add (vertSpace Φ θ₀).starProjection, ← map_smul (vertSpace Φ θ₀).starProjection]
    change vertProj Φ θ₀ _ = _
    rw [vertProj_eq_rank1' hv_mem hspan, twoLayer_rawCouplingPlus_eq silu X hσ]
    congr 2
    simp only [curvH, deriv_deriv_silu_zero, hc1_eq]
    simp [v, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
      actS, featG, silu_zero, deriv_silu_zero, hg1_eq, hz0, hz1, X, stdE, θ₀, silu, p]
    rw [hc1_eq]; dsimp only [g₁, p]; ring
  have hproj_minus : vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1) =
      ((p ^ 2 * (1 - p) * (3 - 2 * p) / 4) / inner ℝ v v) • v := by
    unfold vertCouplingMinus vertCoupling vertProj
    rw [← map_sub (vertSpace Φ θ₀).starProjection, ← map_smul (vertSpace Φ θ₀).starProjection]
    change vertProj Φ θ₀ _ = _
    rw [vertProj_eq_rank1' hv_mem hspan, twoLayer_rawCouplingMinus_eq silu X hσ]
    congr 2
    simp only [curvH, deriv_deriv_silu_zero, hc1_eq]
    simp [v, PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, RCLike.inner_apply, twoLayerVec_inl, twoLayerVec_inr,
      actS, featG, silu_zero, deriv_silu_zero, hg1_eq, hz0, hz1, X, stdE, θ₀, silu, p]
    rw [hc1_eq]; dsimp only [p]; ring
  have hpair : inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) =
      (p ^ 4 * (5 - 3 * p) * (1 - p) * (3 - 2 * p)) / (16 * (g₁ ^ 2 + p ^ 2)) := by
    rw [hproj_plus, hproj_minus, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hne : inner ℝ v v ≠ 0 := ne_of_gt hvv_pos
    field_simp [hne]
    rw [hvv]; ring
  have hpos : 0 < inner ℝ (vertCouplingPlus Φ θ₀ (stdE 0) (stdE 1))
      (vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1)) := by
    rw [hpair]
    refine div_pos ?_ (by positivity)
    have h1 : 0 < p ^ 4 := by positivity
    have h2 : 0 < 5 - 3 * p := by linarith
    have h3 : 0 < 1 - p := by linarith
    have h4 : 0 < 3 - 2 * p := by linarith
    positivity
  have hminus_ne : vertCouplingMinus Φ θ₀ (stdE 0) (stdE 1) ≠ 0 := by
    intro hz
    rw [hz, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hpair, hpos, hminus_ne⟩

end FullTransformerBlock

end TheoryLab.NNSubRiemannian
