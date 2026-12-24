import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.E03TransformerBlock

/-!
# E04: Real-Training Symmetry Breaking — Weight Decay, Differential LR, Rotational Equilibrium & `ε > 0` RMSNorm

Formalizes Tier-2 exploration **E04** from `topics/01_nn_subriemannian/CONJECTURES.md`, resolving
the four practical gaps flagged across C01, C03, E02, and E03:

1. **Matrix Factorization `W₂ W₁` + Weight Decay & Differential Learning Rates (C01 + WD / LR)**:
   - `hasDerivAt_imbalance_weightDecay`: along `Ẇ₁ = W₂ᵀ U - λ W₁`, `Ẇ₂ = U W₁ᵀ - λ W₂`,
     `Ċ = -2λ C` (arbitrary finite dims, arbitrary `λ : ℝ`, arbitrary `U`).
   - `imbalance_exp_decay_weightDecay_open`: on any open preconnected `s ⊆ ℝ`,
     `C(t) = exp(-2λ(t - t₀)) • C(t₀)`.
   - `matrix_wd_step_imbalance`: exact discrete SGD+WD step
     `C' = (1 - ηλ)² C + η² (W₂ᵀ U Uᵀ W₂ - W₁ Uᵀ U W₁ᵀ)` (the cross term cancels identically!).
   - `hasDerivAt_rescaledImbalance_eq_zero` & `rescaledImbalance_const_diffLR_open`:
     under differential learning rates `η₁, η₂`, `C_η = η₂ W₁ W₁ᵀ - η₁ W₂ᵀ W₂` is strictly conserved.
   - `hasDerivAt_imbalance_diffLR` & `diffLR_breaks_imbalance_2x2`: unweighted `C` drifts by
     `(η₁ - η₂)(W₂ᵀ U W₁ᵀ + W₁ Uᵀ W₂)`, strictly nonzero on `W₁ = W₂ = U = I₂`, `η₁ = 2, η₂ = 1`.
2. **0-Homogeneous RMSNorm + Decoupled Weight Decay & Rotational Equilibrium (C03 + E02 + WD)**:
   - `hasDerivAt_norm_sq_W_weightDecay` & `norm_sq_W_exp_decay_open`: along
     `θ̇ = X_{u(t)}(θ) - λ_W projW(θ) - λ_R (θ - projW(θ))`, `d/dt ‖W‖² = -2 λ_W ‖W‖²` and
     `‖W(t)‖² = exp(-2 λ_W (t - t₀)) ‖W(t₀)‖²`, decoupled from loss `u(t)`.
   - `norm_sq_W_sgd_wd_step`: exact discrete SGD+WD norm recursion
     `‖W'‖² = (1 - ηλ)² ‖W‖² + η² K_W^{(2)}(u, u)` (reusing C03 orthogonality).
   - `ntk2W_scaleW`: exact `(-2)`-homogeneity `K_W^{(2)}(scaleW r θ₀)(u, u) = r⁻² K_W^{(2)}(θ₀)(u, u)`.
   - `rotational_equilibrium_exact` & `rotational_equilibrium_scaling_bounds`: exact equilibrium radius
     `r_* = (η c / (λ(2 - ηλ)))^{1/4}` with exact fixed-point iff, strict restoring monotonicity on
     both sides (`r < r_* → ‖W'‖ > ‖W‖`, `r > r_* → ‖W'‖ < ‖W‖`), and `(ηc / (2λ)) ≤ r_*⁴ ≤ (ηc / λ)`.
   - `expected_rotational_equilibrium_exact`: mini-batch expectation generalization.
   - `rmsnormToy_rotational_equilibrium_witness`: concrete witness on C03's `rmsNormToy` (`c = 1`).
3. **Smooth `ε > 0` RMSNorm Radial Leakage & `ε → 0⁺` Recovery of C03**:
   - `rmsNormEps`: standard `√d / √(‖v‖² + dε) • v = v / √(‖v‖²/d + ε)`.
   - `contDiff_rmsNormEps`: globally `C^∞` (including `v = 0`) for `d > 0, ε > 0`.
   - `fderiv_rmsNormEps_rad`: exact radial derivative `(dε / (‖v‖² + dε)) • rmsNormEps ε v`.
   - `rmsNormEps_leakage_bounds` & `tendsto_rmsNormEps_leakage_zero` & `tendsto_rmsNormEps_zero`:
     strict `0 < α ≤ 1`, `α ≤ dε / ‖v‖²`, `α → 0` and `rmsNormEps ε v → rmsNormVec v` as `ε → 0⁺`.
   - `inner_rad_horizField_rmsNormEps` & `hasDerivAt_norm_sq_W_rmsNormEps`: exact pullback radial
     leakage law for arbitrary downstream maps `Ψ(rmsNormEps ε W, r)`.
   - `rmsNormEps_radial_leakage_witness`: concrete `d = 2, ε > 0` witness proving
     `⟨V_rad, X_u(w)⟩ = (2ε / (1 + 2ε)) * (√2 / √(1 + 2ε)) > 0` (breaking exact C03 orthogonality)
     and converging to `0` as `ε → 0⁺`.
-/

open scoped BigOperators Matrix
open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Matrix Factorization `W₂ W₁`: Weight Decay & Differential Learning Rates -/

section MatrixWDAndDiffLR

/-- Rescaled imbalance matrix `C_{η₁, η₂} = η₂ W₁ W₁ᵀ - η₁ W₂ᵀ W₂` for differential learning rates. -/
def rescaledImbalance {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (η₁ η₂ : R) (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) : Matrix r r R :=
  η₂ • (W₁ * W₁ᵀ) - η₁ • (W₂ᵀ * W₂)

/-- Along gradient flow with isotropic weight decay `λ`, every entry of `C = W₁ W₁ᵀ - W₂ᵀ W₂`
satisfies the exact linear ODE `Ċ_{ij} = -2λ C_{ij}` (arbitrary dims, no rank assumption). -/
theorem hasDerivAt_imbalance_weightDecay
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (lam t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j - lam * W₁ t i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j - lam * W₂ t i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) (-2 * lam * imbalance (W₁ t) (W₂ t) i j) t := by
  let dW₁ : Matrix r d_in ℝ := horizStep1 (W₂ t) U - lam • W₁ t
  let dW₂ : Matrix d_out r ℝ := horizStep2 (W₁ t) U - lam • W₂ t
  have h1 : HasDerivAt (fun τ => (W₁ τ * (W₁ τ)ᵀ) i j)
      ((dW₁ * (W₁ t)ᵀ + W₁ t * dW₁ᵀ) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_in)) fun k _ =>
      (hW₁ i k).mul (hW₁ j k)
    refine hsum.congr_deriv ?_
    simp only [dW₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt (fun τ => ((W₂ τ)ᵀ * W₂ τ) i j)
      ((dW₂ᵀ * W₂ t + (W₂ t)ᵀ * dW₂) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_out)) fun k _ =>
      (hW₂ k i).mul (hW₂ k j)
    refine hsum.congr_deriv ?_
    simp only [dW₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine (h1.sub h2).congr_deriv ?_
  have halg : (dW₁ * (W₁ t)ᵀ + W₁ t * dW₁ᵀ) - (dW₂ᵀ * W₂ t + (W₂ t)ᵀ * dW₂) =
      (-2 * lam) • imbalance (W₁ t) (W₂ t) := by
    have hc01 := imbalance_tangent_deriv_eq_zero (W₁ t) (W₂ t) U
    simp only [dW₁, dW₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, imbalance]
    ext a b
    have h0 := congrArg (fun M : Matrix r r ℝ => M a b) hc01
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at h0 ⊢
    linarith
  have h := congrArg (fun M : Matrix r r ℝ => M i j) halg
  simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- Exact exponential balancing under isotropic weight decay on any open preconnected `s ⊆ ℝ`:
`C(t) = exp(-2λ(t - t₀)) • C(t₀)` for arbitrary time-varying costates `U(t)`. -/
theorem imbalance_exp_decay_weightDecay_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (lam : ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j - lam * W₂ t i j) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    imbalance (W₁ t) (W₂ t) = Real.exp (-2 * lam * (t - t₀)) • imbalance (W₁ t₀) (W₂ t₀) := by
  ext i j
  let g : ℝ → ℝ := fun τ => Real.exp (2 * lam * τ) * imbalance (W₁ τ) (W₂ τ) i j
  have hgd : ∀ τ ∈ s, HasDerivAt g 0 τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * lam * x))
        (Real.exp (2 * lam * τ) * (2 * lam)) τ := by
      have hlin : HasDerivAt (fun x : ℝ => 2 * lam * x) (2 * lam) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * lam)
      exact hlin.exp
    have hC := hasDerivAt_imbalance_weightDecay W₁ W₂ (U τ) lam τ (hW₁ τ hτ) (hW₂ τ hτ) i j
    refine (hexp.mul hC).congr_deriv ?_
    ring
  have hconst : g t = g t₀ :=
    hs.is_const_of_deriv_eq_zero hs'
      (fun τ hτ => (hgd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hgd τ hτ).deriv) ht ht₀
  dsimp only [g] at hconst
  have hmul := congrArg (fun x => Real.exp (-2 * lam * t) * x) hconst
  have hL : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hR : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t₀) = Real.exp (-2 * lam * (t - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Matrix.smul_apply, smul_eq_mul]
  calc imbalance (W₁ t) (W₂ t) i j
      = 1 * imbalance (W₁ t) (W₂ t) i j := (one_mul _).symm
    _ = (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t)) * imbalance (W₁ t) (W₂ t) i j := by
        rw [hL]
    _ = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t) * imbalance (W₁ t) (W₂ t) i j) := by
        ring
    _ = Real.exp (-2 * lam * t) * (Real.exp (2 * lam * t₀) * imbalance (W₁ t₀) (W₂ t₀) i j) := hmul
    _ = (Real.exp (-2 * lam * t) * Real.exp (2 * lam * t₀)) * imbalance (W₁ t₀) (W₂ t₀) i j := by
        ring
    _ = Real.exp (-2 * lam * (t - t₀)) * imbalance (W₁ t₀) (W₂ t₀) i j := by rw [hR]

/-- Under positive weight decay `λ > 0`, the Frobenius energy `‖C(t)‖_F²` contracts strictly
exponentially by `exp(-4λ(t - t₀))` whenever `C(t₀) ≠ 0`, and stays `0` if initially balanced. -/
theorem imbalance_frob_sq_decay_weightDecay
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) {lam : ℝ}
    (hW₁ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j - lam * W₁ t i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j,
      HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j - lam * W₂ t i j) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    frobInner (imbalance (W₁ t) (W₂ t)) (imbalance (W₁ t) (W₂ t)) =
      Real.exp (-4 * lam * (t - t₀)) *
        frobInner (imbalance (W₁ t₀) (W₂ t₀)) (imbalance (W₁ t₀) (W₂ t₀)) := by
  rw [imbalance_exp_decay_weightDecay_open hs hs' W₁ W₂ U lam hW₁ hW₂ ht₀ ht]
  unfold frobInner
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Real.exp_add]
  congr 1; ring

/-- Exact discrete SGD + decoupled weight decay step for `W₂ W₁`: the `O(η(1-ηλ))` cross term
cancels identically via C01, leaving pure contraction `(1 - ηλ)² C` plus `O(η²)` covariance drift. -/
theorem matrix_wd_step_imbalance
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) (U : Matrix d_out d_in ℝ) (η lam : ℝ) :
    let W₁' := (1 - η * lam) • W₁ + η • horizStep1 W₂ U
    let W₂' := (1 - η * lam) • W₂ + η • horizStep2 W₁ U
    imbalance W₁' W₂' =
      (1 - η * lam) ^ 2 • imbalance W₁ W₂ +
        η ^ 2 • (W₂ᵀ * (U * Uᵀ) * W₂ - W₁ * (Uᵀ * U) * W₁ᵀ) := by
  intro W₁' W₂'
  simp only [W₁', W₂', imbalance, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  unfold horizStep1 horizStep2
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, smul_eq_mul]
  ring

/-- Under differential learning rates `(η₁, η₂)`, the rescaled imbalance
`C_{η₁,η₂} = η₂ W₁ W₁ᵀ - η₁ W₂ᵀ W₂` has exact derivative `0` at every point. -/
theorem hasDerivAt_rescaledImbalance_eq_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (η₁ η₂ t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => rescaledImbalance η₁ η₂ (W₁ τ) (W₂ τ) i j) 0 t := by
  let dW₁ : Matrix r d_in ℝ := η₁ • horizStep1 (W₂ t) U
  let dW₂ : Matrix d_out r ℝ := η₂ • horizStep2 (W₁ t) U
  have h1 : HasDerivAt (fun τ => η₂ * (W₁ τ * (W₁ τ)ᵀ) i j)
      (η₂ * (dW₁ * (W₁ t)ᵀ + W₁ t * dW₁ᵀ) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_in)) fun k _ =>
      (hW₁ i k).mul (hW₁ j k)
    refine (hsum.const_mul η₂).congr_deriv ?_
    simp only [dW₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt (fun τ => η₁ * ((W₂ τ)ᵀ * W₂ τ) i j)
      (η₁ * (dW₂ᵀ * W₂ t + (W₂ t)ᵀ * dW₂) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_out)) fun k _ =>
      (hW₂ k i).mul (hW₂ k j)
    refine (hsum.const_mul η₁).congr_deriv ?_
    simp only [dW₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine (h1.sub h2).congr_deriv ?_
  simp only [dW₁, dW₂, horizStep1, horizStep2, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Conservation of `rescaledImbalance η₁ η₂` on any open preconnected interval `s ⊆ ℝ`. -/
theorem rescaledImbalance_const_diffLR_open
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (η₁ η₂ : ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) (U t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    rescaledImbalance η₁ η₂ (W₁ t₁) (W₂ t₁) = rescaledImbalance η₁ η₂ (W₁ t₂) (W₂ t₂) := by
  ext i j
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => rescaledImbalance η₁ η₂ (W₁ τ) (W₂ τ) i j) 0 t :=
    fun t ht => hasDerivAt_rescaledImbalance_eq_zero W₁ W₂ (U t) η₁ η₂ t (hW₁ t ht) (hW₂ t ht) i j
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) ht₁ ht₂

/-- Exact drift of the unweighted imbalance `C = W₁ W₁ᵀ - W₂ᵀ W₂` under differential learning rates:
`Ċ = (η₁ - η₂)(W₂ᵀ U W₁ᵀ + W₁ Uᵀ W₂)`. -/
theorem hasDerivAt_imbalance_diffLR
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (η₁ η₂ t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (η₁ * horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (η₂ * horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j)
      ((η₁ - η₂) * (((W₂ t)ᵀ * U * (W₁ t)ᵀ + W₁ t * Uᵀ * W₂ t) i j)) t := by
  let dW₁ : Matrix r d_in ℝ := η₁ • horizStep1 (W₂ t) U
  let dW₂ : Matrix d_out r ℝ := η₂ • horizStep2 (W₁ t) U
  have h1 : HasDerivAt (fun τ => (W₁ τ * (W₁ τ)ᵀ) i j)
      ((dW₁ * (W₁ t)ᵀ + W₁ t * dW₁ᵀ) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_in)) fun k _ =>
      (hW₁ i k).mul (hW₁ j k)
    refine hsum.congr_deriv ?_
    simp only [dW₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  have h2 : HasDerivAt (fun τ => ((W₂ τ)ᵀ * W₂ τ) i j)
      ((dW₂ᵀ * W₂ t + (W₂ t)ᵀ * dW₂) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_out)) fun k _ =>
      (hW₂ k i).mul (hW₂ k j)
    refine hsum.congr_deriv ?_
    simp only [dW₂, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
  refine (h1.sub h2).congr_deriv ?_
  simp only [dW₁, dW₂, horizStep1, horizStep2, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Concrete `2×2` counterexample: with `W₁ = W₂ = U = I₂`, `η₁ = 2, η₂ = 1`, exact initial
balance `C(0) = 0` is immediately broken (`Ċ(0) = 2 I₂ ≠ 0`), while `C_{2,1}` has zero derivative. -/
theorem diffLR_breaks_imbalance_2x2 :
    let W₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 + 2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W₂ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t => (1 + t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    imbalance (W₁ 0) (W₂ 0) = 0 ∧
    (∀ i j, HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j)
      ((2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0) ∧
    (∀ i j, HasDerivAt (fun τ => rescaledImbalance 2 1 (W₁ τ) (W₂ τ) i j) 0 0) ∧
    deriv (fun τ => imbalance (W₁ τ) (W₂ τ) 0 0) 0 = 2 := by
  intro W₁ W₂
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (2 * horizStep1 (W₂ 0) U i j) 0 := by
    intro i j
    have hd : HasDerivAt (fun τ : ℝ => (1 + 2 * τ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
        (2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ => 1 + 2 * τ) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1
      simpa using hlin.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    refine hd.congr_deriv ?_
    simp [W₂, U, horizStep1]
  have hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (1 * horizStep2 (W₁ 0) U i j) 0 := by
    intro i j
    have hd : HasDerivAt (fun τ : ℝ => (1 + τ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
        (1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
      have hlin : HasDerivAt (fun τ : ℝ => 1 + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using hlin.mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    refine hd.congr_deriv ?_
    simp [W₁, U, horizStep2]
  have hinit : imbalance (W₁ 0) (W₂ 0) = 0 := by
    simp [W₁, W₂, imbalance]
  have hdrift : ∀ i j, HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j)
      ((2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
    intro i j
    have hd := hasDerivAt_imbalance_diffLR W₁ W₂ U 2 1 0 hW₁ hW₂ i j
    refine hd.congr_deriv ?_
    simp [W₁, W₂, U]
    ring
  have hres : ∀ i j, HasDerivAt (fun τ => rescaledImbalance 2 1 (W₁ τ) (W₂ τ) i j) 0 0 :=
    hasDerivAt_rescaledImbalance_eq_zero W₁ W₂ U 2 1 0 hW₁ hW₂
  have h00 : deriv (fun τ => imbalance (W₁ τ) (W₂ τ) 0 0) 0 = 2 := by
    simpa using (hdrift 0 0).deriv
  exact ⟨hinit, hdrift, hres, h00⟩

end MatrixWDAndDiffLR

/-! ### 2. 0-Homogeneous RMSNorm + Decoupled Weight Decay & Rotational Equilibrium -/

section RotationalEquilibrium

/-- Along continuous gradient flow with decoupled weight decay `(λ_W, λ_R)`,
`d/dt ‖W(t)‖² = -2 λ_W ‖W(t)‖²`, completely decoupled from the loss costate `u(t)`. -/
theorem hasDerivAt_norm_sq_W_weightDecay
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : F) (lamW lamR t : ℝ)
    (hΦ : DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : HasDerivAt θ
      (horizField Φ u (θ t) - lamW • projW (θ t) - lamR • (θ t - projW (θ t))) t) :
    HasDerivAt (fun τ => inner ℝ (projW (θ τ)) (projW (θ τ)))
      (-2 * lamW * inner ℝ (projW (θ t)) (projW (θ t))) t := by
  have hW : HasDerivAt (fun τ => projW (θ τ))
      (projW (horizField Φ u (θ t) - lamW • projW (θ t) - lamR • (θ t - projW (θ t)))) t :=
    (projW (dW := dW) (dR := dR)).hasFDerivAt.comp_hasDerivAt t hθ
  have hproj_eq : projW (horizField Φ u (θ t) - lamW • projW (θ t) -
      lamR • (θ t - projW (θ t))) =
      projW (horizField Φ u (θ t)) - lamW • projW (θ t) := by
    simp only [map_sub, map_smul, projW_idem, sub_self, smul_zero, sub_zero]
  rw [hproj_eq] at hW
  refine (hW.inner ℝ hW).congr_deriv ?_
  have horth : inner ℝ (projW (θ t)) (projW (horizField Φ u (θ t))) = 0 := by
    rw [← inner_projW_left, projW_idem]
    exact inner_rad_horizField_eq_zero hΦ hhom u
  have horth' : inner ℝ (projW (horizField Φ u (θ t))) (projW (θ t)) = 0 := by
    rw [real_inner_comm]; exact horth
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth']
  ring

/-- Exact continuous exponential norm decay `‖W(t)‖² = exp(-2λ_W(t - t₀)) ‖W(t₀)‖²` for any
0-homogeneous map under decoupled weight decay on an open preconnected interval `s ⊆ ℝ`. -/
theorem norm_sq_W_exp_decay_open
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (θ : ℝ → EuclideanSpace ℝ (dW ⊕ dR)) (u : ℝ → F) (lamW lamR : ℝ)
    (hΦ : ∀ t ∈ s, DifferentiableAt ℝ Φ (θ t))
    (hhom : ∀ t ∈ s, ∀ c : ℝ, 0 < c → Φ (scaleW c (θ t)) = Φ (θ t))
    (hθ : ∀ t ∈ s, HasDerivAt θ
      (horizField Φ (u t) (θ t) - lamW • projW (θ t) - lamR • (θ t - projW (θ t))) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    ‖projW (θ t)‖ ^ 2 = Real.exp (-2 * lamW * (t - t₀)) * ‖projW (θ t₀)‖ ^ 2 := by
  let g : ℝ → ℝ := fun τ => Real.exp (2 * lamW * τ) * inner ℝ (projW (θ τ)) (projW (θ τ))
  have hgd : ∀ τ ∈ s, HasDerivAt g 0 τ := by
    intro τ hτ
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (2 * lamW * x))
        (Real.exp (2 * lamW * τ) * (2 * lamW)) τ := by
      have hlin : HasDerivAt (fun x : ℝ => 2 * lamW * x) (2 * lamW) τ := by
        simpa using (hasDerivAt_id τ).const_mul (2 * lamW)
      exact hlin.exp
    have hn := hasDerivAt_norm_sq_W_weightDecay θ (u τ) lamW lamR τ (hΦ τ hτ) (hhom τ hτ) (hθ τ hτ)
    refine (hexp.mul hn).congr_deriv ?_
    ring
  have hconst : g t = g t₀ :=
    hs.is_const_of_deriv_eq_zero hs'
      (fun τ hτ => (hgd τ hτ).differentiableAt.differentiableWithinAt)
      (fun τ hτ => (hgd τ hτ).deriv) ht ht₀
  dsimp only [g] at hconst
  simp only [real_inner_self_eq_norm_sq] at hconst
  have hmul := congrArg (fun x => Real.exp (-2 * lamW * t) * x) hconst
  have hL : Real.exp (-2 * lamW * t) * Real.exp (2 * lamW * t) = 1 := by
    rw [← Real.exp_add]; simp
  have hR : Real.exp (-2 * lamW * t) * Real.exp (2 * lamW * t₀) = Real.exp (-2 * lamW * (t - t₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖projW (θ t)‖ ^ 2
      = (Real.exp (-2 * lamW * t) * Real.exp (2 * lamW * t)) * ‖projW (θ t)‖ ^ 2 := by
          rw [hL, one_mul]
    _ = Real.exp (-2 * lamW * t) * (Real.exp (2 * lamW * t) * ‖projW (θ t)‖ ^ 2) := by ring
    _ = Real.exp (-2 * lamW * t) * (Real.exp (2 * lamW * t₀) * ‖projW (θ t₀)‖ ^ 2) := hmul
    _ = (Real.exp (-2 * lamW * t) * Real.exp (2 * lamW * t₀)) * ‖projW (θ t₀)‖ ^ 2 := by ring
    _ = Real.exp (-2 * lamW * (t - t₀)) * ‖projW (θ t₀)‖ ^ 2 := by rw [hR]

/-- Exact discrete SGD + decoupled weight decay norm recursion for any 0-homogeneous map:
`‖W'‖² = (1 - ηλ)² ‖W‖² + η² K_W^{(2)}(u, u)` (exact Pythagorean identity via C03). -/
theorem norm_sq_W_sgd_wd_step
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) (η lam : ℝ)
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ c : ℝ, 0 < c → Φ (scaleW c θ) = Φ θ) :
    ‖projW (θ + η • horizField Φ u θ - (η * lam) • projW θ)‖ ^ 2 =
      (1 - η * lam) ^ 2 * ‖projW θ‖ ^ 2 + η ^ 2 * ntk2W Φ θ u u := by
  have hproj : projW (θ + η • horizField Φ u θ - (η * lam) • projW θ) =
      (1 - η * lam) • projW θ + η • projW (horizField Φ u θ) := by
    simp only [map_sub, map_add, map_smul, projW_idem, sub_smul, one_smul]
    abel
  rw [hproj, ← real_inner_self_eq_norm_sq]
  have horth : inner ℝ (projW θ) (projW (horizField Φ u θ)) = 0 := by
    rw [← inner_projW_left, projW_idem]
    exact inner_rad_horizField_eq_zero hΦ hhom u
  have horth' : inner ℝ (projW (horizField Φ u θ)) (projW θ) = 0 := by
    rw [real_inner_comm]; exact horth
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth', mul_zero, add_zero, zero_add]
  unfold ntk2W
  rw [real_inner_self_eq_norm_sq]
  ring

/-- Exact `(-2)`-homogeneity of the block-NTK `K_W^{(2)}`: scaling `W` by `r > 0` scales
`K_W^{(2)}(u, u)` by `r⁻²`. -/
theorem ntk2W_scaleW
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)} {r : ℝ} (hr : 0 < r)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (a b : F) :
    ntk2W Φ (scaleW r θ) a b = r⁻¹ ^ 2 * ntk2W Φ θ a b := by
  unfold ntk2W
  rw [horizField_scaleW hr hΦ hhom a, horizField_scaleW hr hΦ hhom b]
  have hp : ∀ v : EuclideanSpace ℝ (dW ⊕ dR), projW (scaleW r⁻¹ v) = r⁻¹ • projW v := by
    intro v; ext x
    cases x with
    | inl i => simp [projW, scaleW]; ring
    | inr j => simp [projW, scaleW]
  rw [hp, hp, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- Exact equilibrium radius `r_* = (η c / (λ (2 - ηλ)))^{1/4}` (written via `√√` so no `rpow`
coercions leak). -/
noncomputable def rotEqRadius (η lam c : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))

/-- `rotEqRadius` agrees identically with `(η c / (λ (2 - ηλ)))^(1/4)` for nonnegative arguments. -/
theorem rotEqRadius_eq_rpow {η lam c : ℝ} (h : 0 ≤ η * c / (lam * (2 - η * lam))) :
    rotEqRadius η lam c = (η * c / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 4) := by
  unfold rotEqRadius
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h]
  norm_num

/-- **Rotational Equilibrium Theorem (Kosson et al. exact law from C03 + E02)**:
For any 0-homogeneous map `Φ`, reference point `θ₀` with `‖W₀‖ = 1`, `c = K_W^{(2)}(θ₀)(u, u) > 0`,
and step parameters `η > 0, λ > 0, ηλ < 2`:
along the ray `θ_r = scaleW r θ₀` (`r > 0`), one discrete SGD+WD step gives `W'_r` satisfying:
1. `‖W'_r‖² = ‖W_r‖² ↔ r = r_*` (unique equilibrium radius);
2. `0 < r < r_* → ‖W'_r‖² > ‖W_r‖²` (strict outward expansion below equilibrium);
3. `r > r_* → ‖W'_r‖² < ‖W_r‖²` (strict inward contraction above equilibrium). -/
theorem rotational_equilibrium_exact
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (u : F) {η lam r : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hc : 0 < ntk2W Φ θ₀ u u) :
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField Φ u θr - (η * lam) • projW θr)
    let rstar := rotEqRadius η lam (ntk2W Φ θ₀ u u)
    (‖W'‖ ^ 2 = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < ‖W'‖ ^ 2) ∧
    (rstar < r → ‖W'‖ ^ 2 < ‖projW θr‖ ^ 2) := by
  intro θr W' rstar
  set c := ntk2W Φ θ₀ u u with hc_def
  have hWr_norm : ‖projW θr‖ = r := by
    have hp : projW θr = r • projW θ₀ := by
      ext x
      cases x with
      | inl i => simp [θr, projW, scaleW]; ring
      | inr j => simp [θr, projW, scaleW]
    rw [hp, norm_smul, Real.norm_of_nonneg hr.le, hW₀, mul_one]
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam (by linarith)
  have hfrac_pos : 0 < η * c / (lam * (2 - η * lam)) := div_pos (mul_pos hη hc) hden_pos
  have hrstar_pos : 0 < rstar := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hfrac_pos)
  have hrstar4 : rstar ^ 4 = η * c / (lam * (2 - η * lam)) := by
    dsimp only [rstar, rotEqRadius]
    have hsq1 : (Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 2 =
        Real.sqrt (η * c / (lam * (2 - η * lam))) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc (Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 4
        = ((Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (η * c / (lam * (2 - η * lam)))) ^ 2 := by rw [hsq1]
      _ = η * c / (lam * (2 - η * lam)) := Real.sq_sqrt hfrac_pos.le
  have hdiff : ‖W'‖ ^ 2 - ‖projW θr‖ ^ 2 =
      (η * lam * (2 - η * lam) / r ^ 2) * (rstar ^ 4 - r ^ 4) := by
    have hstep := norm_sq_W_sgd_wd_step (Φ := Φ) (θ := θr) u η lam hΦ (fun s hs => hhom s hs θr)
    rw [show W' = projW (θr + η • horizField Φ u θr - (η * lam) • projW θr) from rfl,
      hstep, ntk2W_scaleW hr hΦ hhom u u, ← hc_def, hWr_norm, hrstar4]
    have hr_ne : r ≠ 0 := hr.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h2_ne : 2 - η * lam ≠ 0 := by linarith
    field_simp [hr_ne, hlam_ne, h2_ne]
    ring
  have hfac_pos : 0 < η * lam * (2 - η * lam) / r ^ 2 :=
    div_pos (mul_pos (mul_pos hη hlam) (by linarith)) (sq_pos_of_pos hr)
  have hpow4_iff : r = rstar ↔ rstar ^ 4 = r ^ 4 := by
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : r ^ 4 < rstar ^ 4 := pow_lt_pow_left₀ hlt hr.le (by norm_num)
        linarith
      · have : rstar ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt hrstar_pos.le (by norm_num)
        linarith
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : rstar ^ 4 - r ^ 4 = 0 := by nlinarith [hdiff, heq, hfac_pos]
      exact hpow4_iff.mpr (by linarith)
    · intro heq
      have h0 : rstar ^ 4 = r ^ 4 := hpow4_iff.mp heq
      nlinarith [hdiff, h0]
  · intro hlt
    have h4 : r ^ 4 < rstar ^ 4 := pow_lt_pow_left₀ hlt hr.le (by norm_num)
    have hp : 0 < (η * lam * (2 - η * lam) / r ^ 2) * (rstar ^ 4 - r ^ 4) :=
      mul_pos hfac_pos (by linarith)
    linarith [hdiff, hp]
  · intro hgt
    have h4 : rstar ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt hrstar_pos.le (by norm_num)
    have hn : (η * lam * (2 - η * lam) / r ^ 2) * (rstar ^ 4 - r ^ 4) < 0 :=
      mul_neg_of_pos_of_neg hfac_pos (by linarith)
    linarith [hdiff, hn]

/-- Quarter-power scaling law bounds: for `0 < ηλ ≤ 1`, `ηc / (2λ) ≤ r_*⁴ ≤ ηc / λ`. -/
theorem rotational_equilibrium_scaling_bounds {η lam c : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1) (hc : 0 < c) :
    η * c / (2 * lam) ≤ (rotEqRadius η lam c) ^ 4 ∧
      (rotEqRadius η lam c) ^ 4 ≤ η * c / lam := by
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam (by linarith)
  have hfrac_pos : 0 < η * c / (lam * (2 - η * lam)) := div_pos (mul_pos hη hc) hden_pos
  have hr4 : (rotEqRadius η lam c) ^ 4 = η * c / (lam * (2 - η * lam)) := by
    unfold rotEqRadius
    have hsq1 : (Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 2 =
        Real.sqrt (η * c / (lam * (2 - η * lam))) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc (Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 4
        = ((Real.sqrt (Real.sqrt (η * c / (lam * (2 - η * lam))))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (η * c / (lam * (2 - η * lam)))) ^ 2 := by rw [hsq1]
      _ = η * c / (lam * (2 - η * lam)) := Real.sq_sqrt hfrac_pos.le
  rw [hr4]
  constructor
  · exact div_le_div_of_nonneg_left (mul_pos hη hc).le hden_pos (by nlinarith [mul_pos hη hlam])
  · exact div_le_div_of_nonneg_left (mul_pos hη hc).le hlam (by nlinarith [hηlam, hlam])

/-- Mini-batch expected rotational equilibrium theorem: averaging over costates `u_i` with weights
`p_i` replaces `c` with `c_eff = ∑ p_i K_W^{(2)}(θ₀)(u_i, u_i)`. -/
theorem expected_rotational_equilibrium_exact
    {dW dR ι : Type*} [Fintype dW] [Fintype dR] [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ₀ : EuclideanSpace ℝ (dW ⊕ dR)} (p : ι → ℝ) (u : ι → F) {η lam r : ℝ}
    (hp_sum : ∑ i : ι, p i = 1)
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r)
    (hW₀ : ‖projW θ₀‖ = 1)
    (hΦ : DifferentiableAt ℝ Φ (scaleW r θ₀))
    (hhom : ∀ c : ℝ, 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (hc : 0 < ∑ i : ι, p i * ntk2W Φ θ₀ (u i) (u i)) :
    let θr := scaleW r θ₀
    let expNormSq := ∑ i : ι, p i *
      ‖projW (θr + η • horizField Φ (u i) θr - (η * lam) • projW θr)‖ ^ 2
    let rstar := rotEqRadius η lam (∑ i : ι, p i * ntk2W Φ θ₀ (u i) (u i))
    (expNormSq = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < expNormSq) ∧
    (rstar < r → expNormSq < ‖projW θr‖ ^ 2) := by
  intro θr expNormSq rstar
  set ceff := ∑ i : ι, p i * ntk2W Φ θ₀ (u i) (u i) with hceff_def
  have hWr_norm : ‖projW θr‖ = r := by
    have hp : projW θr = r • projW θ₀ := by
      ext x
      cases x with
      | inl i => simp [θr, projW, scaleW]; ring
      | inr j => simp [θr, projW, scaleW]
    rw [hp, norm_smul, Real.norm_of_nonneg hr.le, hW₀, mul_one]
  have hexp_eq : expNormSq = (1 - η * lam) ^ 2 * ‖projW θr‖ ^ 2 + η ^ 2 * (r⁻¹ ^ 2 * ceff) := by
    dsimp only [expNormSq]
    have hstep : ∀ i : ι,
        p i * ‖projW (θr + η • horizField Φ (u i) θr - (η * lam) • projW θr)‖ ^ 2 =
        p i * ((1 - η * lam) ^ 2 * ‖projW θr‖ ^ 2) +
          p i * (η ^ 2 * (r⁻¹ ^ 2 * ntk2W Φ θ₀ (u i) (u i))) := by
      intro i
      rw [norm_sq_W_sgd_wd_step (Φ := Φ) (θ := θr) (u i) η lam hΦ (fun s hs => hhom s hs θr),
        ntk2W_scaleW hr hΦ hhom (u i) (u i)]
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    congr 1
    calc ∑ i : ι, p i * (η ^ 2 * (r⁻¹ ^ 2 * ntk2W Φ θ₀ (u i) (u i)))
        = ∑ i : ι, (η ^ 2 * r⁻¹ ^ 2) * (p i * ntk2W Φ θ₀ (u i) (u i)) :=
            Finset.sum_congr rfl fun i _ => by ring
      _ = (η ^ 2 * r⁻¹ ^ 2) * ceff := by rw [← Finset.mul_sum, ← hceff_def]
      _ = η ^ 2 * (r⁻¹ ^ 2 * ceff) := by ring
  have hden_pos : 0 < lam * (2 - η * lam) := mul_pos hlam (by linarith)
  have hfrac_pos : 0 < η * ceff / (lam * (2 - η * lam)) := div_pos (mul_pos hη hc) hden_pos
  have hrstar_pos : 0 < rstar := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hfrac_pos)
  have hrstar4 : rstar ^ 4 = η * ceff / (lam * (2 - η * lam)) := by
    dsimp only [rstar, rotEqRadius]
    have hsq1 : (Real.sqrt (Real.sqrt (η * ceff / (lam * (2 - η * lam))))) ^ 2 =
        Real.sqrt (η * ceff / (lam * (2 - η * lam))) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    calc (Real.sqrt (Real.sqrt (η * ceff / (lam * (2 - η * lam))))) ^ 4
        = ((Real.sqrt (Real.sqrt (η * ceff / (lam * (2 - η * lam))))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (η * ceff / (lam * (2 - η * lam)))) ^ 2 := by rw [hsq1]
      _ = η * ceff / (lam * (2 - η * lam)) := Real.sq_sqrt hfrac_pos.le
  have hdiff : expNormSq - ‖projW θr‖ ^ 2 =
      (η * lam * (2 - η * lam) / r ^ 2) * (rstar ^ 4 - r ^ 4) := by
    rw [hexp_eq, hWr_norm, hrstar4]
    have hr_ne : r ≠ 0 := hr.ne'
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have h2_ne : 2 - η * lam ≠ 0 := by linarith
    field_simp [hr_ne, hlam_ne, h2_ne]
    ring
  have hfac_pos : 0 < η * lam * (2 - η * lam) / r ^ 2 :=
    div_pos (mul_pos (mul_pos hη hlam) (by linarith)) (sq_pos_of_pos hr)
  have hpow4_iff : r = rstar ↔ rstar ^ 4 = r ^ 4 := by
    constructor
    · intro h; rw [h]
    · intro h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : r ^ 4 < rstar ^ 4 := pow_lt_pow_left₀ hlt hr.le (by norm_num)
        linarith
      · have : rstar ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt hrstar_pos.le (by norm_num)
        linarith
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro heq
      have h0 : rstar ^ 4 - r ^ 4 = 0 := by nlinarith [hdiff, heq, hfac_pos]
      exact hpow4_iff.mpr (by linarith)
    · intro heq
      have h0 : rstar ^ 4 = r ^ 4 := hpow4_iff.mp heq
      nlinarith [hdiff, h0]
  · intro hlt
    have h4 : r ^ 4 < rstar ^ 4 := pow_lt_pow_left₀ hlt hr.le (by norm_num)
    linarith [hdiff, mul_pos hfac_pos (by linarith : 0 < rstar ^ 4 - r ^ 4)]
  · intro hgt
    have h4 : rstar ^ 4 < r ^ 4 := pow_lt_pow_left₀ hgt hrstar_pos.le (by norm_num)
    linarith [hdiff, mul_neg_of_pos_of_neg hfac_pos (by linarith : rstar ^ 4 - r ^ 4 < 0)]

/-- Concrete rotational equilibrium witness on C03's `rmsNormToy` (`θ₀ = ((1, 0), 1)`, `u = e₂`):
since `K_W^{(2)}(θ₀)(e₂, e₂) = 1`, the unique equilibrium radius is `r_* = (η / (λ(2 - ηλ)))^{1/4}`. -/
theorem rmsnormToy_rotational_equilibrium_witness {η lam r : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) (hr : 0 < r) :
    let θ₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) :=
      WithLp.toLp 2 fun x => match x with
        | Sum.inl 0 => 1 | Sum.inl 1 => 0 | Sum.inr 0 => 1
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let θr := scaleW r θ₀
    let W' := projW (θr + η • horizField rmsNormToy e₂ θr - (η * lam) • projW θr)
    let rstar := rotEqRadius η lam 1
    ntk2W rmsNormToy θ₀ e₂ e₂ = 1 ∧
    (‖W'‖ ^ 2 = ‖projW θr‖ ^ 2 ↔ r = rstar) ∧
    (r < rstar → ‖projW θr‖ ^ 2 < ‖W'‖ ^ 2) ∧
    (rstar < r → ‖W'‖ ^ 2 < ‖projW θr‖ ^ 2) := by
  intro θ₀ e₂ θr W' rstar
  have hsc_inl : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)) (i : Fin 2),
      scaleW c x (Sum.inl i) = c * x (Sum.inl i) := by
    intro c x i; simp [scaleW, projW]; ring
  have hsc_inr : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1)),
      scaleW c x (Sum.inr 0) = x (Sum.inr 0) := by
    intro c x; simp [scaleW, projW]
  have hhom : ∀ c : ℝ, 0 < c → ∀ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      rmsNormToy (scaleW c x) = rmsNormToy x := by
    intro c hc x
    ext i
    simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, hsc_inl, hsc_inr]
    have hsum : (c * x (Sum.inl 0)) * (c * x (Sum.inl 0)) +
        (c * x (Sum.inl 1)) * (c * x (Sum.inl 1)) =
        c ^ 2 * (x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 1) * x (Sum.inl 1)) := by ring
    rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    by_cases hs : Real.sqrt (x (Sum.inl 0) * x (Sum.inl 0) + x (Sum.inl 1) * x (Sum.inl 1)) = 0
    · simp [hs]
    · field_simp [hc.ne', hs]
  have hdiff_at : ∀ x : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1),
      0 < x (Sum.inl 0) ^ 2 + x (Sum.inl 1) ^ 2 → DifferentiableAt ℝ rmsNormToy x := by
    intro x hpos
    have hcoord_diff : ∀ k : Fin 2 ⊕ Fin 1,
        DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y k) x := fun k =>
      (LinearMap.toContinuousLinearMap
        { toFun := fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }).differentiableAt
    have hc0 := hcoord_diff (Sum.inl 0)
    have hc1 := hcoord_diff (Sum.inl 1)
    have hcr := hcoord_diff (Sum.inr 0)
    have hsq : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2) x :=
      (hc0.pow 2).add (hc1.pow 2)
    have hrt : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
          Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) x :=
      hsq.sqrt hpos.ne'
    have hcoef : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
          y (Sum.inr 0) / Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) x := by
      have hinv : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) =>
            (Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2))⁻¹) x :=
        (hasDerivAt_inv (Real.sqrt_pos.mpr hpos).ne').differentiableAt.comp x hrt
      simpa only [div_eq_mul_inv] using hcr.mul hinv
    have hcoord : ∀ i : Fin 2, DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => rmsNormToy y i) x := by
      intro i
      have hfn : (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 1) => rmsNormToy y i) =
          fun y => (y (Sum.inr 0) / Real.sqrt (y (Sum.inl 0) ^ 2 + y (Sum.inl 1) ^ 2)) *
            y (Sum.inl i) := by
        funext y
        simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, ← sq]
      rw [hfn]
      fin_cases i
      · exact hcoef.mul hc0
      · exact hcoef.mul hc1
    exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp
      x (differentiableAt_pi.mpr hcoord)
  have hθ₀_pos : 0 < θ₀ (Sum.inl 0) ^ 2 + θ₀ (Sum.inl 1) ^ 2 := by simp [θ₀]
  have hθr_pos : 0 < θr (Sum.inl 0) ^ 2 + θr (Sum.inl 1) ^ 2 := by
    simp only [θr, hsc_inl, θ₀]
    positivity
  have hdiff0 := hdiff_at θ₀ hθ₀_pos
  have hdiffr := hdiff_at θr hθr_pos
  have hgrad0 : horizField rmsNormToy e₂ θ₀ =
      WithLp.toLp 2 fun x : Fin 2 ⊕ Fin 1 => match x with | Sum.inl 1 => 1 | _ => 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_horizField_eq_inner_fderiv e₂ hdiff0 v]
    have hcurve : HasDerivAt (fun t : ℝ => rmsNormToy (θ₀ + t • v) 1)
        (inner ℝ e₂ (fderiv ℝ rmsNormToy θ₀ v)) 0 := by
      have hcomp := (innerSL ℝ e₂).hasFDerivAt.comp θ₀ hdiff0.hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ => θ₀ + t • v) v 0 := by
        simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ₀
      have hfun : (fun t : ℝ => rmsNormToy (θ₀ + t • v) 1) =
          fun t : ℝ => inner ℝ e₂ (rmsNormToy (θ₀ + t • v)) := by
        funext t
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e₂]
      rw [hfun]
      have hcomp' : HasFDerivAt (fun x => inner ℝ e₂ (rmsNormToy x))
          ((innerSL ℝ e₂).comp (fderiv ℝ rmsNormToy θ₀)) (θ₀ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hcomp
      exact hcomp'.comp_hasDerivAt 0 hpath
    have hdirect : HasDerivAt (fun t : ℝ => rmsNormToy (θ₀ + t • v) 1) (v (Sum.inl 1)) 0 := by
      have hfun : (fun t : ℝ => rmsNormToy (θ₀ + t • v) 1) =
          fun t : ℝ => ((1 + t * v (Sum.inr 0)) /
            Real.sqrt ((1 + t * v (Sum.inl 0)) ^ 2 + (t * v (Sum.inl 1)) ^ 2)) *
            (t * v (Sum.inl 1)) := by
        funext t
        simp only [rmsNormToy, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
          RCLike.inner_apply, conj_trivial, PiLp.add_apply, θ₀, zero_add]
        congr 2; congr 1; ring
      rw [hfun]
      have hsq : HasDerivAt
          (fun t : ℝ => (1 + t * v (Sum.inl 0)) ^ 2 + (t * v (Sum.inl 1)) ^ 2)
          (2 * v (Sum.inl 0)) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => 1 + t * v (Sum.inl 0)) (v (Sum.inl 0)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inl 0))).const_add 1
        have h1 : HasDerivAt (fun t : ℝ => t * v (Sum.inl 1)) (v (Sum.inl 1)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inl 1))
        refine ((h0.pow 2).add (h1.pow 2)).congr_deriv ?_; ring
      have hrt := hsq.sqrt (by norm_num : (1 + (0 : ℝ) * v (Sum.inl 0)) ^ 2 + ((0 : ℝ) * v (Sum.inl 1)) ^ 2 ≠ 0)
      have hnum : HasDerivAt (fun t : ℝ => 1 + t * v (Sum.inr 0)) (v (Sum.inr 0)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inr 0))).const_add 1
      have hcoef := hnum.div hrt (by norm_num : Real.sqrt ((1 + (0 : ℝ) * v (Sum.inl 0)) ^ 2 + ((0 : ℝ) * v (Sum.inl 1)) ^ 2) ≠ 0)
      have ht : HasDerivAt (fun t : ℝ => t * v (Sum.inl 1)) (v (Sum.inl 1)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v (Sum.inl 1))
      refine (hcoef.mul ht).congr_deriv ?_; norm_num
    rw [hcurve.unique hdirect]
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp
  have hntk1 : ntk2W rmsNormToy θ₀ e₂ e₂ = 1 := by
    unfold ntk2W
    rw [hgrad0, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [projW]
  have hW₀ : ‖projW θ₀‖ = 1 := by
    have hsq : ‖projW θ₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      simp [projW, θ₀]
    nlinarith [norm_nonneg (projW θ₀), hsq]
  have heq := rotational_equilibrium_exact (Φ := rmsNormToy) (θ₀ := θ₀) e₂ hη hlam hηlam hr hW₀
    hdiffr hhom (by rw [hntk1]; norm_num)
  rw [hntk1] at heq
  exact ⟨hntk1, heq⟩

end RotationalEquilibrium

/-! ### 3. Smooth `ε > 0` RMSNorm Radial Leakage & `ε → 0⁺` Recovery of C03 -/

section RMSNormEpsLeakage

/-- Standard numerically-stabilized RMSNorm (`ε > 0`):
`RMSNorm_ε(v) = (√d / √(‖v‖² + dε)) • v = v / √(‖v‖²/d + ε)`. -/
noncomputable def rmsNormEps {d : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt (d : ℝ) / Real.sqrt (inner ℝ v v + (d : ℝ) * ε)) • v

/-- Exact radial leakage factor `α_ε(v) = dε / (‖v‖² + dε)`. -/
noncomputable def rmsNormEpsLeakage {d : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((d : ℝ) * ε) / (inner ℝ v v + (d : ℝ) * ε)

/-- For `d > 0, ε > 0`, `rmsNormEps ε` is globally `C²` (even at the origin `v = 0`). -/
theorem contDiff_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε) :
    ContDiff ℝ 2 (rmsNormEps (d := d) ε) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  unfold rmsNormEps
  have hpos : 0 < inner ℝ v v + (d : ℝ) * ε := by
    have hnn : 0 ≤ inner ℝ v v := real_inner_self_nonneg
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    nlinarith
  have hsq : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) => inner ℝ x x + (d : ℝ) * ε) v :=
    (contDiffAt_id.inner ℝ contDiffAt_id).add contDiffAt_const
  have hrt : ContDiffAt ℝ 2
      (fun x : EuclideanSpace ℝ (Fin d) => Real.sqrt (inner ℝ x x + (d : ℝ) * ε)) v :=
    ContDiffAt.comp (g := Real.sqrt) v (Real.contDiffAt_sqrt hpos.ne') hsq
  exact (contDiffAt_const.div hrt (Real.sqrt_pos.mpr hpos).ne').smul contDiffAt_id

/-- Exact radial derivative of `rmsNormEps`:
`D(RMSNorm_ε)(v)[v] = (dε / (‖v‖² + dε)) • RMSNorm_ε(v)`. -/
theorem fderiv_rmsNormEps_rad {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (rmsNormEps (d := d) ε) v v = rmsNormEpsLeakage ε v • rmsNormEps ε v := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_pos : 0 < inner ℝ v v + (d : ℝ) * ε := by
    have hnn : 0 ≤ inner ℝ v v := real_inner_self_nonneg
    nlinarith
  have hdiff : DifferentiableAt ℝ (rmsNormEps (d := d) ε) v :=
    (contDiff_rmsNormEps hd hε).contDiffAt.differentiableAt (by norm_num)
  have hd1 : HasDerivAt (fun t : ℝ => rmsNormEps ε (t • v))
      (fderiv ℝ (rmsNormEps ε) v v) 1 := by
    have hpath : HasDerivAt (fun t : ℝ => t • v) v 1 := by
      simpa only [one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const v
    have hcomp : HasFDerivAt (rmsNormEps ε) (fderiv ℝ (rmsNormEps ε) v) ((1 : ℝ) • v) := by
      rw [one_smul]; exact hdiff.hasFDerivAt
    exact hcomp.comp_hasDerivAt 1 hpath
  have hd2 : HasDerivAt (fun t : ℝ => rmsNormEps ε (t • v))
      (rmsNormEpsLeakage ε v • rmsNormEps ε v) 1 := by
    have hfun : (fun t : ℝ => rmsNormEps ε (t • v)) =
        fun t : ℝ => ((Real.sqrt (d : ℝ) / Real.sqrt (t ^ 2 * inner ℝ v v + (d : ℝ) * ε)) * t) • v := by
      funext t
      unfold rmsNormEps
      rw [smul_smul]
      congr 2
      have hsq : inner ℝ (t • v) (t • v) = t ^ 2 * inner ℝ v v := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      rw [hsq]
    rw [hfun]
    have hinner : HasDerivAt (fun t : ℝ => t ^ 2 * inner ℝ v v + (d : ℝ) * ε)
        (2 * inner ℝ v v) 1 := by
      refine (((hasDerivAt_pow 2 (1 : ℝ)).mul_const (inner ℝ v v)).add_const ((d : ℝ) * ε)).congr_deriv ?_
      ring
    have hrt := hinner.sqrt (by simpa only [one_pow, one_mul] using hden_pos.ne')
    have hcoef := (hasDerivAt_const (1 : ℝ) (Real.sqrt (d : ℝ))).div hrt
      (by simpa only [one_pow, one_mul] using (Real.sqrt_pos.mpr hden_pos).ne')
    have hprod := (hcoef.mul (hasDerivAt_id (1 : ℝ))).smul_const v
    refine hprod.congr_deriv ?_
    unfold rmsNormEpsLeakage rmsNormEps
    rw [smul_smul]
    congr 1
    set s := inner ℝ v v
    have hsq_rt : Real.sqrt (s + (d : ℝ) * ε) ^ 2 = s + (d : ℝ) * ε := Real.sq_sqrt hden_pos.le
    have hrt_ne : Real.sqrt (s + (d : ℝ) * ε) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
    have hden_ne : s + (d : ℝ) * ε ≠ 0 := hden_pos.ne'
    simp only [Pi.div_apply, id_eq, one_pow, one_mul, mul_one, zero_mul, zero_sub]
    field_simp [hrt_ne, hden_ne]
    simp only [hsq_rt]
    ring
  exact hd1.unique hd2

/-- Strict bounds on the radial leakage factor: `0 < α_ε(v) ≤ 1`, `α_ε(0) = 1`, and for `v ≠ 0`,
`α_ε(v) ≤ dε / ‖v‖²` (exact `O(ε / ‖v‖²)` decay). -/
theorem rmsNormEps_leakage_bounds {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 < rmsNormEpsLeakage ε v ∧
    rmsNormEpsLeakage ε v ≤ 1 ∧
    rmsNormEpsLeakage ε (0 : EuclideanSpace ℝ (Fin d)) = 1 ∧
    (v ≠ 0 → rmsNormEpsLeakage ε v ≤ (d : ℝ) * ε / ‖v‖ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hde_pos : 0 < (d : ℝ) * ε := mul_pos hd_pos hε
  have hnn : 0 ≤ inner ℝ v v := real_inner_self_nonneg
  have hden_pos : 0 < inner ℝ v v + (d : ℝ) * ε := by linarith
  refine ⟨div_pos hde_pos hden_pos, ?_, ?_, ?_⟩
  · exact (div_le_one hden_pos).mpr (by linarith)
  · unfold rmsNormEpsLeakage; rw [inner_zero_left, zero_add, div_self hde_pos.ne']
  · intro hv
    unfold rmsNormEpsLeakage
    rw [real_inner_self_eq_norm_sq]
    have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact div_le_div_of_nonneg_left hde_pos.le hnv (by linarith)

/-- Exact `ε → 0⁺` limit: for any nonzero `v ≠ 0`, the leakage vanishes and `RMSNorm_ε(v) → RMSNorm(v)`. -/
theorem tendsto_rmsNormEps_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    Tendsto (fun ε : ℝ => rmsNormEpsLeakage (d := d) ε v) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Tendsto (fun ε : ℝ => rmsNormEps ε v) (nhdsWithin 0 (Set.Ioi 0)) (nhds (rmsNormVec v)) := by
  have hpos : 0 < inner ℝ v v := by
    rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)
  constructor
  · have hcont : ContinuousAt (fun ε : ℝ => rmsNormEpsLeakage (d := d) ε v) 0 := by
      unfold rmsNormEpsLeakage
      refine (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) ?_
      simpa using hpos.ne'
    have h0 : rmsNormEpsLeakage (d := d) 0 v = 0 := by simp [rmsNormEpsLeakage]
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt (fun ε : ℝ => rmsNormEps ε v) 0 := by
      unfold rmsNormEps
      have hden : ContinuousAt (fun ε : ℝ => Real.sqrt (inner ℝ v v + (d : ℝ) * ε)) 0 :=
        Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      exact (continuousAt_const.div hden (by simpa using (Real.sqrt_pos.mpr hpos).ne')).smul
        continuousAt_const
    have h0 : rmsNormEps 0 v = rmsNormVec v := by simp [rmsNormEps, rmsNormVec]
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Block-wise `RMSNorm_ε` leaving `dR` untouched. -/
noncomputable def rmsNormEpsBlock {d : ℕ} {dR : Type*} [Fintype dR] (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin d ⊕ dR)) : EuclideanSpace ℝ (Fin d ⊕ dR) :=
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => θ (Sum.inl i)
  let wn := rmsNormEps ε w
  WithLp.toLp 2 fun x => match x with | Sum.inl i => wn i | Sum.inr j => θ (Sum.inr j)

/-- Exact pullback radial leakage law for any downstream map `Φ(θ) = Ψ(RMSNorm_ε(W), r)`:
`⟨V_rad, X_u(θ)⟩ = (dε / (‖W‖² + dε)) * ⟨projW (RMSNorm_ε(θ)), horizField Ψ u (RMSNorm_ε(θ))⟩`,
quantifying the exact `O(dε / ‖W‖²)` violation of C03 orthogonality and norm conservation. -/
theorem inner_rad_horizField_rmsNormEps
    {d : ℕ} {dR : Type*} [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin d ⊕ dR) → F}
    {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {θ : EuclideanSpace ℝ (Fin d ⊕ dR)}
    (hΨ : DifferentiableAt ℝ Ψ (rmsNormEpsBlock ε θ))
    (u : F) :
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => θ (Sum.inl i)
    inner ℝ (projW θ) (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u θ) =
      rmsNormEpsLeakage ε w *
        inner ℝ (projW (rmsNormEpsBlock ε θ)) (horizField Ψ u (rmsNormEpsBlock ε θ)) := by
  intro w
  let extW : EuclideanSpace ℝ (Fin d ⊕ dR) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 fun i => x (Sum.inl i)
        map_add' := fun x y => by ext i; rfl
        map_smul' := fun c x => by ext i; rfl }
  let inlCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ dR) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 fun x => match x with | Sum.inl i => v i | Sum.inr _ => 0
        map_add' := fun x y => by ext k; cases k <;> simp
        map_smul' := fun c x => by ext k; cases k <;> simp }
  let inrCLM : EuclideanSpace ℝ (Fin d ⊕ dR) →L[ℝ] EuclideanSpace ℝ (Fin d ⊕ dR) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => WithLp.toLp 2 fun k => match k with | Sum.inl _ => 0 | Sum.inr j => x (Sum.inr j)
        map_add' := fun x y => by ext k; cases k <;> simp
        map_smul' := fun c x => by ext k; cases k <;> simp }
  have hblk_eq : rmsNormEpsBlock (dR := dR) ε =
      fun x => inlCLM (rmsNormEps ε (extW x)) + inrCLM x := by
    funext x; ext k; cases k <;> simp [rmsNormEpsBlock, inlCLM, inrCLM, extW]
  have hblk_diff : DifferentiableAt ℝ (rmsNormEpsBlock (dR := dR) ε) θ := by
    rw [hblk_eq]
    have hcomp : DifferentiableAt ℝ (fun x => rmsNormEps ε (extW x)) θ :=
      ((contDiff_rmsNormEps hd hε).contDiffAt.differentiableAt (by norm_num)).comp θ extW.differentiableAt
    exact (inlCLM.differentiableAt.comp θ hcomp).add inrCLM.differentiableAt
  have hΦ_diff : DifferentiableAt ℝ (fun x => Ψ (rmsNormEpsBlock ε x)) θ :=
    hΨ.comp θ hblk_diff
  have hrad_blk : fderiv ℝ (rmsNormEpsBlock (dR := dR) ε) θ (projW θ) =
      rmsNormEpsLeakage ε w • projW (rmsNormEpsBlock ε θ) := by
    rw [hblk_eq]
    have hrad_in : HasFDerivAt (fun x => rmsNormEps ε (extW x))
        ((fderiv ℝ (rmsNormEps ε) (extW θ)).comp extW) θ :=
      ((contDiff_rmsNormEps hd hε).contDiffAt.differentiableAt (by norm_num)).hasFDerivAt.comp θ
        extW.hasFDerivAt
    have hfd := (inlCLM.hasFDerivAt.comp θ hrad_in).add inrCLM.hasFDerivAt
    have hfderiv_eq : fderiv ℝ (fun x => inlCLM (rmsNormEps ε (extW x)) + inrCLM x) θ =
        inlCLM.comp ((fderiv ℝ (rmsNormEps ε) (extW θ)).comp extW) + inrCLM := hfd.fderiv
    rw [hfderiv_eq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    have hext_p : extW (projW θ) = w := by ext i; simp [extW, projW, w]
    have hinr_p : inrCLM (projW θ) = 0 := by ext k; cases k <;> simp [inrCLM, projW]
    rw [hext_p, hinr_p, add_zero, show extW θ = w from rfl, fderiv_rmsNormEps_rad hd hε w,
      map_smul]
    congr 1
    ext k; cases k <;> simp [inlCLM, inrCLM, projW, w]
  rw [real_inner_comm, inner_horizField_eq_inner_fderiv u hΦ_diff (projW θ)]
  have hchain : fderiv ℝ (fun x => Ψ (rmsNormEpsBlock ε x)) θ (projW θ) =
      fderiv ℝ Ψ (rmsNormEpsBlock ε θ) (fderiv ℝ (rmsNormEpsBlock ε) θ (projW θ)) := by
    have hc := hΨ.hasFDerivAt.comp θ hblk_diff.hasFDerivAt
    change (fderiv ℝ (Ψ ∘ rmsNormEpsBlock ε) θ) (projW θ) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  rw [hchain, hrad_blk, map_smul, inner_smul_right,
    ← inner_horizField_eq_inner_fderiv u hΨ (projW (rmsNormEpsBlock ε θ)), real_inner_comm]

/-- Exact time derivative of `‖W(t)‖²` along continuous gradient flow of `Ψ(RMSNorm_ε(W), r)`:
`d/dt ‖W(t)‖² = 2 α_ε(W(t)) ⟨W_norm(t), ∇_{W_norm} h_{u(t)}⟩`. -/
theorem hasDerivAt_norm_sq_W_rmsNormEps
    {d : ℕ} {dR : Type*} [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ψ : EuclideanSpace ℝ (Fin d ⊕ dR) → F}
    {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (θ : ℝ → EuclideanSpace ℝ (Fin d ⊕ dR)) (u : F) (t : ℝ)
    (hΨ : DifferentiableAt ℝ Ψ (rmsNormEpsBlock ε (θ t)))
    (hθ : HasDerivAt θ (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t)) t) :
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => θ t (Sum.inl i)
    HasDerivAt (fun τ => ‖projW (θ τ)‖ ^ 2)
      (2 * rmsNormEpsLeakage ε w *
        inner ℝ (projW (rmsNormEpsBlock ε (θ t))) (horizField Ψ u (rmsNormEpsBlock ε (θ t)))) t := by
  intro w
  have hW : HasDerivAt (fun τ => projW (θ τ))
      (projW (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t))) t :=
    (projW (dW := Fin d) (dR := dR)).hasFDerivAt.comp_hasDerivAt t hθ
  have hfun : (fun τ => ‖projW (θ τ)‖ ^ 2) =
      fun τ => inner ℝ (projW (θ τ)) (projW (θ τ)) := by
    funext τ; exact (real_inner_self_eq_norm_sq _).symm
  rw [hfun]
  refine (hW.inner ℝ hW).congr_deriv ?_
  have hleak := inner_rad_horizField_rmsNormEps (Ψ := Ψ) hd hε hΨ u
  have heq : inner ℝ (projW (θ t))
      (projW (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t))) =
      inner ℝ (projW (θ t)) (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t)) := by
    rw [← inner_projW_left, projW_idem]
  have heq' : inner ℝ (projW (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t)))
      (projW (θ t)) =
      inner ℝ (projW (θ t)) (horizField (fun x => Ψ (rmsNormEpsBlock ε x)) u (θ t)) := by
    rw [real_inner_comm]; exact heq
  rw [heq, heq', hleak]
  ring

/-- Concrete non-vacuous `ε > 0` RMSNorm radial leakage witness (`d = 2`, `w = (1, 0)`, `u = (1, 0)`):
for every `ε > 0`, `⟨V_rad, X_u(w)⟩ = (2ε / (1 + 2ε)) * (√2 / √(1 + 2ε)) > 0` (strictly breaking C03),
and converges to `0` as `ε → 0⁺`. -/
theorem rmsNormEps_radial_leakage_witness :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    (∀ ε : ℝ, 0 < ε →
      inner ℝ w (horizField (rmsNormEps ε) w w) =
        (2 * ε / (1 + 2 * ε)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) ∧
      0 < inner ℝ w (horizField (rmsNormEps ε) w w)) ∧
    Tendsto (fun ε : ℝ => inner ℝ w (horizField (rmsNormEps ε) w w))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  intro w
  have hw_sq : inner ℝ w w = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [w]
  have hval : ∀ ε : ℝ, 0 < ε →
      inner ℝ w (horizField (rmsNormEps ε) w w) =
        (2 * ε / (1 + 2 * ε)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) := by
    intro ε hε
    have hdiff : DifferentiableAt ℝ (rmsNormEps (d := 2) ε) w :=
      (contDiff_rmsNormEps (by norm_num) hε).contDiffAt.differentiableAt (by norm_num)
    rw [real_inner_comm, inner_horizField_eq_inner_fderiv w hdiff w,
      fderiv_rmsNormEps_rad (by norm_num) hε w, inner_smul_right]
    unfold rmsNormEpsLeakage rmsNormEps
    rw [inner_smul_right, hw_sq]
    norm_num
  refine ⟨fun ε hε => ?_, ?_⟩
  · refine ⟨hval ε hε, ?_⟩
    rw [hval ε hε]
    positivity
  · have hev : (fun ε : ℝ => inner ℝ w (horizField (rmsNormEps ε) w w)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun ε : ℝ => (2 * ε / (1 + 2 * ε)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hval ε hε
    refine Tendsto.congr' hev.symm ?_
    have hcont : ContinuousAt
        (fun ε : ℝ => (2 * ε / (1 + 2 * ε)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * ε))) 0 := by
      have h1 : ContinuousAt (fun ε : ℝ => 2 * ε / (1 + 2 * ε)) 0 :=
        (continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
      have h2 : ContinuousAt (fun ε : ℝ => Real.sqrt 2 / Real.sqrt (1 + 2 * ε)) 0 :=
        continuousAt_const.div
          (Real.continuous_sqrt.continuousAt.comp
            (continuousAt_const.add (continuousAt_const.mul continuousAt_id)))
          (by norm_num)
      exact h1.mul h2
    have h0 : (2 * (0 : ℝ) / (1 + 2 * 0)) * (Real.sqrt 2 / Real.sqrt (1 + 2 * 0)) = 0 := by
      norm_num
    simpa only [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds

end RMSNormEpsLeakage

end TheoryLab.NNSubRiemannian
