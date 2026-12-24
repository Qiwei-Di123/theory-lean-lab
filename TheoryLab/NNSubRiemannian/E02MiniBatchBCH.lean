import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Module
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.E01TwoLayerNonlinear

/-!
# E02: Discrete SGD & Mini-Batch Baker–Campbell–Hausdorff (BCH) Vertical Drift

Formalizes Tier-2 exploration **E02** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. **2-Step BCH & K-Batch Discrete Euler Epoch Expansion**:
   - `bchStep2_hasTaylor2At`: Exact 2nd-order BCH expansion of `flowStep2 Y t ∘ flowStep2 X t`,
     whose deviation from `flowStep2 (X + Y) t` is `+(t² / 2) • [X, Y]`.
   - `eulerEpoch_hasTaylor2At`: Exact 2nd-order expansion of `K` sequential discrete Euler steps
     `θ_{k} = θ_{k-1} + t • Y_k(θ_{k-1})` over any finite list `Ys : List (E → E)` of vector fields
     differentiable at `θ`.
   - `eulerDrift_eq_pairBrackets_sub_diagSecond`: Exact BCH + IGR splitting
     `2 • eulerCross Ys θ - D(∑ Y_i)[∑ Y_i] = ∑_{i < j} [Y_i, Y_j] - ∑_i D Y_i[Y_i]`.
   - `pairBrackets_reverse` & `eulerDrift_avg_reverse`: Reversing the batch order flips every
     pairwise Lie bracket (`∑_{i < j} [Y_i, Y_j] → -∑_{i < j} [Y_i, Y_j]`), so symmetric /
     random-order averaging **cancels 100% of the mean `S⁻` Lie-bracket drift** while preserving
     100% of the `-S⁺` discrete Euler implicit-gradient-regularization (IGR) drift!
2. **Mean–Covariance Decomposition & Vertical Mini-Batch SGD Drift**:
   - `expected_bilinear_decomp`: For any bilinear form `B`, weights `∑ p_i = 1`, mean `ū = ∑ p_i • u_i`,
     and centered noise `ξ_i = u_i - ū`: `∑ p_i • B(u_i, u_i) = B(ū, ū) + ∑ p_i • B(ξ_i, ξ_i)`.
   - `sgdVertDrift_eq_mean_add_cov`: Effective vertical drift
     `V_SGD = -(η / 2) • (S⁺(ū, ū) + ∑ p_i • S⁺(ξ_i, ξ_i))`.
   - `vertProj_eulerDrift_horizField`: Fixed cyclic epoch vertical drift equals
     `-2 • sumPairSMinus - sumDiagSPlus`.
   - **C03 + E02 (RMSNorm Radial Expansion)**: `inner_rad_sgdVertDrift` proves
     `⟪V_rad, V_SGD⟫ = (η / 2) * (K_W^{(2)}(ū, ū) + ∑ p_i * K_W^{(2)}(ξ_i, ξ_i)) ≥ 0`,
     and `expected_norm_sq_W_eulerStep` proves the exact single-step discrete norm-squared increment
     `∑ p_i * (‖W'‖² - ‖W‖²) = η² * (K_W^{(2)}(ū, ū) + ∑ p_i * K_W^{(2)}(ξ_i, ξ_i))`.
   - **C04 + E02 (NTK Implicit Drift & Covariance Monotonicity)**: `fderiv_ntk2_sgdVertDrift` and
     `noise_ntk2_self_drift_nonpos` (`-η * ∑ p_i * ‖S⁺(ξ_i, ξ_i)‖² ≤ 0`).
   - **C05 + E02 (Fixed-Order 2-Batch BCH Holonomy Shift)**: `fderiv_ntk2_bch2_vertHolonomy` gives
     `-2 * ⟪S⁺(a, b), S⁻(u, v)⟫` (exact half of the 4-step commutator loop in C05).
3. **C01 + E02 Matrix Factorization `W₂ W₁` Finite-Dimensional Algebra**:
   - `matrix_sgd_imbalance_step`: Exact single-step identity
     `C(W₁ + η W₂ᵀ U, W₂ + η U W₁ᵀ) - C(W₁, W₂) = η² (W₂ᵀ (U Uᵀ) W₂ - W₁ (Uᵀ U) W₁ᵀ)`.
   - `matrix_sgd_imbalance_expected`: Exact mini-batch covariance decomposition into full-batch
     drift plus `η² (W₂ᵀ Σ_L W₂ - W₁ Σ_R W₁ᵀ)` where `Σ_L = 𝔼[Ξ Ξᵀ]`, `Σ_R = 𝔼[Ξᵀ Ξ]`.
   - `matrix_sgd_noise_breaks_balance_2x2`: Concrete `2×2` witness starting at exact balance
     `C = 0` (`W₁ = W₂ = I₂`) AND zero full-batch gradient (`Ū = 0`), where pure mini-batch noise
     drives `𝔼[C' - C] = η² • diag(1, -1) ≠ 0` for all `η ≠ 0`.
4. **2-Batch Cyclic Order Witness (`bch_two_batch_order_witness`)**:
   On `Φ(x, y, z) = (x + y z, y)` at `θ₀ = 0`, `(e₀, e₁)` produces vertical BCH drift
   `(0, 0, -1/2)`, `(e₁, e₀)` produces `(0, 0, +1/2)`, and averaging cancels to `0`.
-/

open scoped BigOperators Matrix

namespace TheoryLab.NNSubRiemannian

/-! ### Part 1: 2-Step BCH & K-Batch Discrete Euler Epoch Expansions -/

/-- One discrete Euler step along vector field `Y` with step size `t`. -/
def eulerStep {E : Type*} [Add E] [SMul ℝ E] (Y : E → E) (t : ℝ) (θ : E) : E :=
  θ + t • Y θ

/-- Sequential execution of a finite list of discrete Euler steps `Ys = [Y₀, ..., Y_{K-1}]`. -/
def eulerEpoch {E : Type*} [Add E] [SMul ℝ E] : List (E → E) → ℝ → E → E
  | [], _, θ => θ
  | Y :: rest, t, θ => eulerEpoch rest t (eulerStep Y t θ)

/-- Pointwise sum of a list of vector fields. -/
def sumFields {E : Type*} [AddCommMonoid E] : List (E → E) → E → E
  | [], _ => 0
  | Y :: rest, x => Y x + sumFields rest x

/-- Ordered cross-derivative sum `∑_{i < j} D(Y_j)(θ)[Y_i(θ)]`. -/
noncomputable def eulerCross {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (E → E) → E → E
  | [], _ => 0
  | Y :: rest, θ => eulerCross rest θ + fderiv ℝ (sumFields rest) θ (Y θ)

/-- Ordered pairwise Lie-bracket sum `∑_{i < j} [Y_i, Y_j](θ)`. -/
noncomputable def pairBrackets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (E → E) → E → E
  | [], _ => 0
  | Y :: rest, θ => pairBrackets rest θ + lieBracket Y (sumFields rest) θ

/-- Diagonal second-order sum `∑_i D(Y_i)(θ)[Y_i(θ)]` (discrete Euler IGR term). -/
noncomputable def diagSecond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    List (E → E) → E → E
  | [], _ => 0
  | Y :: rest, θ => fderiv ℝ Y θ (Y θ) + diagSecond rest θ

/-- Second-order deviation coefficient of `eulerEpoch Ys t θ` from `flowStep2 (sumFields Ys) t θ`. -/
noncomputable def eulerDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) (θ : E) : E :=
  (2 : ℝ) • eulerCross Ys θ - fderiv ℝ (sumFields Ys) θ (sumFields Ys θ)

private lemma tendsto_inv_smul_of_isLittleO'
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f =o[nhdsWithin (0 : ℝ) {0}ᶜ] (fun t : ℝ => t)) :
    Filter.Tendsto (fun t : ℝ => t⁻¹ • f t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.bound (half_pos hε), self_mem_nhdsWithin] with t ht ht0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, norm_inv]
  have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  calc ‖t‖⁻¹ * ‖f t‖ ≤ ‖t‖⁻¹ * (ε / 2 * ‖t‖) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- **Exact 2-step BCH Taylor expansion**:
`flowStep2 Y t (flowStep2 X t θ) = θ + t(X + Y) + (t²/2)(D(X+Y)[X+Y] + [X, Y]) + o(t²)`. -/
theorem bchStep2_hasTaylor2At
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : E → E} {θ : E}
    (hX : ContDiffAt ℝ 1 X θ) (hY : ContDiffAt ℝ 1 Y θ) :
    HasTaylor2At (fun t => flowStep2 Y t (flowStep2 X t θ)) θ
      (X θ + Y θ)
      (fderiv ℝ (fun x => X x + Y x) θ (X θ + Y θ) + lieBracket X Y θ) := by
  have h0 : HasTaylor2At (fun _ : ℝ => θ) θ 0 0 := ⟨rfl, by simp, by simp⟩
  have h1 := h0.flowStep2_comp 1 hX
  have h2 := h1.flowStep2_comp 1 hY
  have hfd_add : fderiv ℝ (fun x => X x + Y x) θ = fderiv ℝ X θ + fderiv ℝ Y θ :=
    ((hX.differentiableAt (by norm_num)).hasFDerivAt.add
      (hY.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hfun : (fun t => flowStep2 Y t (flowStep2 X t θ)) =
      fun t => flowStep2 Y (1 * t) (flowStep2 X (1 * t) θ) := by
    funext t; simp
  rw [hfun]
  convert h2 using 1
  · simp
  · rw [hfd_add]
    simp only [lieBracket, ContinuousLinearMap.add_apply, map_add, map_zero, zero_add,
      one_pow, one_smul, mul_one]
    module

/-- Composing a discrete Euler step `eulerStep Z t` onto a `HasTaylor2At` curve requires only
`DifferentiableAt ℝ Z θ`. -/
theorem HasTaylor2At.eulerStep_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {Z : E → E} {θ v w : E}
    (hF : HasTaylor2At F θ v w)
    (hZ : DifferentiableAt ℝ Z θ) :
    HasTaylor2At (fun t => eulerStep Z t (F t)) θ
      (v + Z θ) (w + (2 : ℝ) • fderiv ℝ Z θ v) := by
  have hF_tend : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds θ) := hF.tendsto_nhdsWithin
  have hZ_cont : ContinuousAt Z θ := hZ.continuousAt
  refine ⟨by simp [eulerStep, hF.1], ?_, ?_⟩
  · have heq : (fun t : ℝ => t⁻¹ • (eulerStep Z t (F t) - θ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => t⁻¹ • (F t - θ) + Z (F t)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [eulerStep]
      rw [show F t + t • Z (F t) - θ = (F t - θ) + t • Z (F t) by abel,
        smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul]
    exact Filter.Tendsto.congr' heq.symm (hF.2.1.add (hZ_cont.tendsto.comp hF_tend))
  · have hZ_taylor : Filter.Tendsto (fun t : ℝ => t⁻¹ • (Z (F t) - Z θ))
        (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Z θ v)) := by
      have hbigO : (fun t : ℝ => F t - θ) =O[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t) := by
        refine Asymptotics.isBigO_iff.mpr ⟨‖v‖ + 1, ?_⟩
        filter_upwards [hF.2.1.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖)),
          self_mem_nhdsWithin] with t ht ht0
        rw [norm_smul, norm_inv] at ht
        have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        calc ‖F t - θ‖ = ‖t‖ * (‖t‖⁻¹ * ‖F t - θ‖) := by field_simp [hpos.ne']
          _ ≤ ‖t‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left ht.le hpos.le
          _ = (‖v‖ + 1) * ‖t‖ := mul_comm _ _
      have hlo : (fun t : ℝ => Z (F t) - Z θ - fderiv ℝ Z θ (F t - θ))
          =o[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t) :=
        (hZ.hasFDerivAt.isLittleO.comp_tendsto hF_tend).trans_isBigO hbigO
      have hrem := tendsto_inv_smul_of_isLittleO' hlo
      have hlin : Filter.Tendsto (fun t : ℝ => fderiv ℝ Z θ (t⁻¹ • (F t - θ)))
          (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Z θ v)) :=
        ((fderiv ℝ Z θ).continuous.tendsto v).comp hF.2.1
      have hsum := hrem.add hlin
      rw [zero_add] at hsum
      refine hsum.congr fun t => ?_
      rw [map_smul, ← smul_add, sub_add_cancel]
    have heq : (fun t : ℝ => (t ^ 2)⁻¹ • (eulerStep Z t (F t) - θ - t • (v + Z θ)))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => (t ^ 2)⁻¹ • (F t - θ - t • v) + t⁻¹ • (Z (F t) - Z θ)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [eulerStep]
      have hsplit : F t + t • Z (F t) - θ - t • (v + Z θ) =
          (F t - θ - t • v) + t • (Z (F t) - Z θ) := by
        simp only [smul_add, smul_sub]; abel
      rw [hsplit, smul_add, smul_smul]
      have ht_ne : t ≠ 0 := ht0
      rw [show (t ^ 2)⁻¹ * t = t⁻¹ by field_simp [ht_ne]]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hval : (2⁻¹ : ℝ) • (w + (2 : ℝ) • fderiv ℝ Z θ v) =
        (2⁻¹ : ℝ) • w + fderiv ℝ Z θ v := by
      rw [smul_add, smul_smul]; norm_num
    rw [hval]
    exact hF.2.2.add hZ_taylor

lemma differentiableAt_sumFields {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ys : List (E → E)} {θ : E} (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    DifferentiableAt ℝ (sumFields Ys) θ := by
  induction Ys with
  | nil => exact differentiableAt_const 0
  | cons Y rest ih =>
      have hY : DifferentiableAt ℝ Y θ := hYs Y (List.mem_cons_self ..)
      have hrest : DifferentiableAt ℝ (sumFields rest) θ :=
        ih fun Z hZ => hYs Z (List.mem_cons_of_mem Y hZ)
      exact hY.add hrest

private lemma eulerEpoch_hasTaylor2At_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {F : ℝ → E} {θ v w : E}
    (hF : HasTaylor2At F θ v w)
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    HasTaylor2At (fun t => eulerEpoch Ys t (F t)) θ
      (v + sumFields Ys θ)
      (w + (2 : ℝ) • fderiv ℝ (sumFields Ys) θ v + (2 : ℝ) • eulerCross Ys θ) := by
  induction Ys generalizing F v w with
  | nil =>
      simpa only [eulerEpoch, sumFields, eulerCross, add_zero, fderiv_const_apply,
        ContinuousLinearMap.zero_apply, smul_zero] using hF
  | cons Y rest ih =>
      have hY : DifferentiableAt ℝ Y θ := hYs Y (List.mem_cons_self ..)
      have hrest_diff : ∀ Z ∈ rest, DifferentiableAt ℝ Z θ :=
        fun Z hZ => hYs Z (List.mem_cons_of_mem Y hZ)
      have hF' := hF.eulerStep_comp hY
      have hres := ih hF' hrest_diff
      have hfd_cons : fderiv ℝ (sumFields (Y :: rest)) θ =
          fderiv ℝ Y θ + fderiv ℝ (sumFields rest) θ :=
        (hY.hasFDerivAt.add (differentiableAt_sumFields hrest_diff).hasFDerivAt).fderiv
      convert hres using 1
      · simp only [sumFields]; abel
      · simp only [eulerCross, hfd_cons, ContinuousLinearMap.add_apply, map_add]
        module

/-- **Exact K-batch discrete Euler epoch Taylor expansion**:
`eulerEpoch Ys t θ = θ + t • (∑ Y_i) θ + (t² / 2) • (2 • ∑_{i < j} DY_j[Y_i]) + o(t²)`. -/
theorem eulerEpoch_hasTaylor2At
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    HasTaylor2At (fun t => eulerEpoch Ys t θ) θ
      (sumFields Ys θ) ((2 : ℝ) • eulerCross Ys θ) := by
  have h0 : HasTaylor2At (fun _ : ℝ => θ) θ 0 0 := ⟨rfl, by simp, by simp⟩
  simpa only [zero_add, map_zero, smul_zero] using eulerEpoch_hasTaylor2At_aux Ys h0 hYs

/-- Skew-symmetry of the Lie bracket: `[X, Y](θ) = -[Y, X](θ)`. -/
lemma lieBracket_anticomm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (θ : E) :
    lieBracket X Y θ = -lieBracket Y X θ := by
  simp only [lieBracket]; abel

lemma lieBracket_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y Z : E → E} {θ : E}
    (hY : DifferentiableAt ℝ Y θ) (hZ : DifferentiableAt ℝ Z θ) :
    lieBracket X (fun x => Y x + Z x) θ = lieBracket X Y θ + lieBracket X Z θ := by
  have hfd : fderiv ℝ (fun x => Y x + Z x) θ = fderiv ℝ Y θ + fderiv ℝ Z θ :=
    (hY.hasFDerivAt.add hZ.hasFDerivAt).fderiv
  simp only [lieBracket, hfd, ContinuousLinearMap.add_apply, map_add]
  abel

lemma lieBracket_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y Z : E → E} {θ : E}
    (hX : DifferentiableAt ℝ X θ) (hY : DifferentiableAt ℝ Y θ) :
    lieBracket (fun x => X x + Y x) Z θ = lieBracket X Z θ + lieBracket Y Z θ := by
  have hfd : fderiv ℝ (fun x => X x + Y x) θ = fderiv ℝ X θ + fderiv ℝ Y θ :=
    (hX.hasFDerivAt.add hY.hasFDerivAt).fderiv
  simp only [lieBracket, hfd, ContinuousLinearMap.add_apply, map_add]
  abel

/-- **Exact BCH + Euler IGR Decomposition (arbitrary epoch length `K`)**:
`2 • ∑_{i < j} DY_j[Y_i] - D(∑ Y_i)[∑ Y_i] = ∑_{i < j} [Y_i, Y_j] - ∑_i DY_i[Y_i]`. -/
theorem eulerDrift_eq_pairBrackets_sub_diagSecond
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    eulerDrift Ys θ = pairBrackets Ys θ - diagSecond Ys θ := by
  induction Ys with
  | nil =>
      simp [eulerDrift, eulerCross, sumFields, pairBrackets, diagSecond]
  | cons Y rest ih =>
      have hY : DifferentiableAt ℝ Y θ := hYs Y (List.mem_cons_self ..)
      have hrest_diff : ∀ Z ∈ rest, DifferentiableAt ℝ Z θ :=
        fun Z hZ => hYs Z (List.mem_cons_of_mem Y hZ)
      have hS : DifferentiableAt ℝ (sumFields rest) θ := differentiableAt_sumFields hrest_diff
      have ih' := ih hrest_diff
      have hfd_cons : fderiv ℝ (fun x => Y x + sumFields rest x) θ =
          fderiv ℝ Y θ + fderiv ℝ (sumFields rest) θ :=
        (hY.hasFDerivAt.add hS.hasFDerivAt).fderiv
      unfold eulerDrift at ih' ⊢
      simp only [eulerCross, sumFields, pairBrackets, diagSecond, lieBracket, hfd_cons,
        ContinuousLinearMap.add_apply, map_add]
      rw [show (2 : ℝ) • (eulerCross rest θ + fderiv ℝ (sumFields rest) θ (Y θ)) -
            (fderiv ℝ Y θ (Y θ) + fderiv ℝ (sumFields rest) θ (Y θ) +
              (fderiv ℝ Y θ (sumFields rest θ) + fderiv ℝ (sumFields rest) θ (sumFields rest θ)))
          = ((2 : ℝ) • eulerCross rest θ - fderiv ℝ (sumFields rest) θ (sumFields rest θ)) +
            (fderiv ℝ (sumFields rest) θ (Y θ) - fderiv ℝ Y θ (sumFields rest θ)) -
            fderiv ℝ Y θ (Y θ) by module]
      rw [ih']
      abel

private lemma sumFields_append {E : Type*} [AddCommMonoid E]
    (A B : List (E → E)) :
    sumFields (A ++ B) = fun x => sumFields A x + sumFields B x := by
  induction A with
  | nil => funext x; simp [sumFields]
  | cons Y rest ih =>
      funext x
      simp only [List.cons_append, sumFields, ih, add_assoc]

private lemma sumFields_reverse {E : Type*} [AddCommMonoid E]
    (Ys : List (E → E)) :
    sumFields Ys.reverse = sumFields Ys := by
  induction Ys with
  | nil => rfl
  | cons Y rest ih =>
      rw [List.reverse_cons, sumFields_append, ih]
      funext x
      simp only [sumFields, add_zero, add_comm]

private lemma pairBrackets_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : List (E → E)) {θ : E}
    (hA : ∀ Y ∈ A, DifferentiableAt ℝ Y θ)
    (hB : ∀ Y ∈ B, DifferentiableAt ℝ Y θ) :
    pairBrackets (A ++ B) θ =
      pairBrackets A θ + pairBrackets B θ + lieBracket (sumFields A) (sumFields B) θ := by
  induction A with
  | nil =>
      simp only [List.nil_append, pairBrackets, sumFields, zero_add]
      have h0 : fderiv ℝ (fun _ : E => (0 : E)) θ = 0 := by simp
      simp only [lieBracket, h0, map_zero, ContinuousLinearMap.zero_apply, sub_self, add_zero]
  | cons Y rest ih =>
      have hY : DifferentiableAt ℝ Y θ := hA Y (List.mem_cons_self ..)
      have hrest : ∀ Z ∈ rest, DifferentiableAt ℝ Z θ :=
        fun Z hZ => hA Z (List.mem_cons_of_mem Y hZ)
      have hSR : DifferentiableAt ℝ (sumFields rest) θ := differentiableAt_sumFields hrest
      have hSB : DifferentiableAt ℝ (sumFields B) θ := differentiableAt_sumFields hB
      simp only [List.cons_append, pairBrackets, sumFields_append]
      rw [ih hrest, lieBracket_add_right hSR hSB,
        show sumFields (Y :: rest) = fun x => Y x + sumFields rest x from rfl,
        lieBracket_add_left (X := Y) (Y := sumFields rest) hY hSR]
      abel

/-- **Exact reverse-order Lie-bracket sign flip**:
reversing an epoch flips the sign of `∑_{i < j} [Y_i, Y_j]`. -/
theorem pairBrackets_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    pairBrackets Ys.reverse θ = -pairBrackets Ys θ := by
  induction Ys with
  | nil => simp [pairBrackets]
  | cons Y rest ih =>
      have hY : DifferentiableAt ℝ Y θ := hYs Y (List.mem_cons_self ..)
      have hrest : ∀ Z ∈ rest, DifferentiableAt ℝ Z θ :=
        fun Z hZ => hYs Z (List.mem_cons_of_mem Y hZ)
      have hrev : ∀ Z ∈ rest.reverse, DifferentiableAt ℝ Z θ :=
        fun Z hZ => hrest Z (List.mem_reverse.mp hZ)
      have hsing : ∀ Z ∈ ([Y] : List (E → E)), DifferentiableAt ℝ Z θ := by
        intro Z hZ; rw [List.mem_singleton.mp hZ]; exact hY
      rw [List.reverse_cons, pairBrackets_append rest.reverse [Y] hrev hsing, ih hrest]
      have hsing_pb : pairBrackets [Y] θ = 0 := by
        simp [pairBrackets, sumFields, lieBracket]
      have hsing_sf : sumFields [Y] = Y := by
        funext x; simp [sumFields]
      rw [hsing_pb, add_zero, hsing_sf, sumFields_reverse,
        lieBracket_anticomm (sumFields rest) Y θ]
      simp only [pairBrackets]
      abel

private lemma diagSecond_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : List (E → E)) (θ : E) :
    diagSecond (A ++ B) θ = diagSecond A θ + diagSecond B θ := by
  induction A with
  | nil => simp [diagSecond]
  | cons Y rest ih =>
      simp only [List.cons_append, diagSecond, ih, add_assoc]

private lemma diagSecond_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) (θ : E) :
    diagSecond Ys.reverse θ = diagSecond Ys θ := by
  induction Ys with
  | nil => rfl
  | cons Y rest ih =>
      rw [List.reverse_cons, diagSecond_append, ih]
      simp only [diagSecond, zero_add, add_comm]

/-- **Random-Order / Symmetric Epoch Cancellation Theorem**:
averaging a forward epoch `Ys` and its reversed epoch `Ys.reverse` cancels 100% of the pairwise
Lie-bracket BCH drift while leaving the exact discrete Euler IGR drift `-(1/2) • ∑_i D Y_i[Y_i]`. -/
theorem eulerDrift_avg_reverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ys : List (E → E)) {θ : E}
    (hYs : ∀ Y ∈ Ys, DifferentiableAt ℝ Y θ) :
    (2⁻¹ : ℝ) • (eulerDrift Ys θ + eulerDrift Ys.reverse θ) = -diagSecond Ys θ := by
  have hrev : ∀ Z ∈ Ys.reverse, DifferentiableAt ℝ Z θ :=
    fun Z hZ => hYs Z (List.mem_reverse.mp hZ)
  rw [eulerDrift_eq_pairBrackets_sub_diagSecond Ys hYs,
    eulerDrift_eq_pairBrackets_sub_diagSecond Ys.reverse hrev,
    pairBrackets_reverse Ys hYs, diagSecond_reverse Ys θ]
  module

/-! ### Part 2: Mean–Covariance Decomposition & Vertical Mini-Batch SGD Drift -/

/-- **Universal Mean–Covariance (Bias–Variance) Decomposition** for any bilinear map `B`:
if `∑ p_i = 1`, `ū = ∑ p_i • u_i`, and `ξ_i = u_i - ū`, then
`∑ p_i • B(u_i, u_i) = B(ū, ū) + ∑ p_i • B(ξ_i, ξ_i)`. -/
theorem expected_bilinear_decomp
    {ι F G : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F]
    [AddCommGroup G] [Module ℝ G]
    (B : F →ₗ[ℝ] F →ₗ[ℝ] G)
    (p : ι → ℝ) (hp : ∑ i : ι, p i = 1)
    (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    ∑ i : ι, p i • B (u i) (u i) = B ubar ubar + ∑ i : ι, p i • B (ξ i) (ξ i) := by
  intro ubar ξ
  have hξ_sum : ∑ i : ι, p i • ξ i = 0 := by
    simp only [ξ, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp, one_smul]
    exact sub_self ubar
  have hcross1 : ∑ i : ι, p i • B ubar (ξ i) = 0 := by
    have h : ∑ i : ι, p i • B ubar (ξ i) = B ubar (∑ i : ι, p i • ξ i) := by
      simp only [map_sum, map_smul]
    rw [h, hξ_sum, map_zero]
  have hcross2 : ∑ i : ι, p i • B (ξ i) ubar = 0 := by
    have h : ∑ i : ι, p i • B (ξ i) ubar = B (∑ i : ι, p i • ξ i) ubar := by
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [h, hξ_sum, map_zero, LinearMap.zero_apply]
  have hconst : ∑ i : ι, p i • B ubar ubar = B ubar ubar := by
    rw [← Finset.sum_smul, hp, one_smul]
  calc ∑ i : ι, p i • B (u i) (u i)
      = ∑ i : ι, p i • B (ubar + ξ i) (ubar + ξ i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h : u i = ubar + ξ i := by simp [ξ]
          rw [h]
    _ = ∑ i : ι, (p i • B ubar ubar + p i • B ubar (ξ i) +
          p i • B (ξ i) ubar + p i • B (ξ i) (ξ i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [map_add, LinearMap.add_apply, smul_add]
          abel
    _ = (∑ i : ι, p i • B ubar ubar) + (∑ i : ι, p i • B ubar (ξ i)) +
          (∑ i : ι, p i • B (ξ i) ubar) + (∑ i : ι, p i • B (ξ i) (ξ i)) := by
          simp only [Finset.sum_add_distrib]
    _ = B ubar ubar + ∑ i : ι, p i • B (ξ i) (ξ i) := by
          rw [hconst, hcross1, hcross2, add_zero, add_zero]

private lemma horizField_add_costate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (a b : F) :
    horizField Φ (a + b) θ = horizField Φ a θ + horizField Φ b θ := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_horizField_eq_inner_fderiv (a + b) hΦ v,
    inner_horizField_eq_inner_fderiv a hΦ v,
    inner_horizField_eq_inner_fderiv b hΦ v, inner_add_left]

private lemma horizField_smul_costate
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (c : ℝ) (a : F) :
    horizField Φ (c • a) θ = c • horizField Φ a θ := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_smul_left, RCLike.conj_to_real,
    inner_horizField_eq_inner_fderiv (c • a) hΦ v,
    inner_horizField_eq_inner_fderiv a hΦ v,
    inner_smul_left, RCLike.conj_to_real]

private lemma rawCoupling_add_left
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a₁ a₂ b : F) :
    rawCoupling Φ θ (a₁ + a₂) b = rawCoupling Φ θ a₁ b + rawCoupling Φ θ a₂ b := by
  have hev : horizField Φ (a₁ + a₂) =ᶠ[nhds θ] fun x => horizField Φ a₁ x + horizField Φ a₂ x := by
    filter_upwards [(hΦ.eventually (by norm_num))] with x hx
    exact horizField_add_costate (hx.differentiableAt (by norm_num)) a₁ a₂
  unfold rawCoupling
  have hfd : HasFDerivAt (fun x => horizField Φ a₁ x + horizField Φ a₂ x)
      (fderiv ℝ (horizField Φ a₁) θ + fderiv ℝ (horizField Φ a₂) θ) θ :=
    (differentiableAt_horizField a₁ hΦ).hasFDerivAt.add
      (differentiableAt_horizField a₂ hΦ).hasFDerivAt
  rw [hev.fderiv_eq, hfd.fderiv]
  rfl

private lemma rawCoupling_smul_left
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (c : ℝ) (a b : F) :
    rawCoupling Φ θ (c • a) b = c • rawCoupling Φ θ a b := by
  have hev : horizField Φ (c • a) =ᶠ[nhds θ] fun x => c • horizField Φ a x := by
    filter_upwards [(hΦ.eventually (by norm_num))] with x hx
    exact horizField_smul_costate (hx.differentiableAt (by norm_num)) c a
  unfold rawCoupling
  have hfd : HasFDerivAt (fun x => c • horizField Φ a x)
      (c • fderiv ℝ (horizField Φ a) θ) θ :=
    (differentiableAt_horizField a hΦ).hasFDerivAt.const_smul c
  rw [hev.fderiv_eq, hfd.fderiv]
  rfl

/-- `vertCouplingPlus Φ θ` packaged as a bilinear map `F →ₗ[ℝ] F →ₗ[ℝ] E` when `Φ` is `C²` at `θ`. -/
noncomputable def vertCouplingPlusBilin
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) : F →ₗ[ℝ] F →ₗ[ℝ] E :=
  have hΦ_diff : DifferentiableAt ℝ Φ θ := hΦ.differentiableAt (by norm_num)
  { toFun := fun a =>
      { toFun := fun b => vertCouplingPlus Φ θ a b
        map_add' := fun b₁ b₂ => by
          unfold vertCouplingPlus vertCoupling vertProj
          rw [show rawCoupling Φ θ a (b₁ + b₂) = rawCoupling Φ θ a b₁ + rawCoupling Φ θ a b₂ by
              unfold rawCoupling; rw [horizField_add_costate hΦ_diff b₁ b₂, map_add],
            map_add, rawCoupling_add_left hΦ b₁ b₂ a, map_add]
          simp only [smul_add]; abel
        map_smul' := fun c b => by
          unfold vertCouplingPlus vertCoupling vertProj
          simp only [RingHom.id_apply]
          rw [show rawCoupling Φ θ a (c • b) = c • rawCoupling Φ θ a b by
              unfold rawCoupling; rw [horizField_smul_costate hΦ_diff c b, map_smul],
            map_smul, rawCoupling_smul_left hΦ c b a, map_smul]
          module }
    map_add' := fun a₁ a₂ => by
      ext b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      unfold vertCouplingPlus vertCoupling vertProj
      rw [rawCoupling_add_left hΦ a₁ a₂ b, map_add,
        show rawCoupling Φ θ b (a₁ + a₂) = rawCoupling Φ θ b a₁ + rawCoupling Φ θ b a₂ by
          unfold rawCoupling; rw [horizField_add_costate hΦ_diff a₁ a₂, map_add],
        map_add]
      simp only [smul_add]; abel
    map_smul' := fun c a => by
      ext b
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
      unfold vertCouplingPlus vertCoupling vertProj
      rw [rawCoupling_smul_left hΦ c a b, map_smul,
        show rawCoupling Φ θ b (c • a) = c • rawCoupling Φ θ b a by
          unfold rawCoupling; rw [horizField_smul_costate hΦ_diff c a, map_smul],
        map_smul]
      module }

/-- Effective vertical drift of mini-batch discrete SGD (after random-order cancellation of
pairwise Lie brackets): `V_SGD = -(η / 2) • ∑ p_i • S_θ⁺(u_i, u_i)`. -/
noncomputable def sgdVertDrift
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (η : ℝ) (p : ι → ℝ) (u : ι → F) : E :=
  -(η / 2) • ∑ i : ι, p i • vertCouplingPlus Φ θ (u i) (u i)

/-- **E02 Effective Vertical Mini-Batch SGD Drift Decomposition**:
`V_SGD = -(η / 2) • (S⁺(ū, ū) + ∑ p_i • S⁺(ξ_i, ξ_i))`. -/
theorem sgdVertDrift_eq_mean_add_cov
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    sgdVertDrift Φ θ η p u =
      -(η / 2) • (vertCouplingPlus Φ θ ubar ubar +
        ∑ i : ι, p i • vertCouplingPlus Φ θ (ξ i) (ξ i)) := by
  intro ubar ξ
  unfold sgdVertDrift
  congr 1
  exact expected_bilinear_decomp (vertCouplingPlusBilin hΦ) p hp u

/-- Sum of pairwise `S_θ⁻(u_i, u_j)` over `i < j` for a list of costates. -/
noncomputable def sumPairSMinus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) : List F → E
  | [] => 0
  | u :: rest => sumPairSMinus Φ θ rest + vertCouplingMinus Φ θ u rest.sum

/-- Sum of diagonal `S_θ⁺(u_i, u_i)` over a list of costates. -/
noncomputable def sumDiagSPlus
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) : List F → E
  | [] => 0
  | u :: rest => vertCouplingPlus Φ θ u u + sumDiagSPlus Φ θ rest

private lemma sumFields_map_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : DifferentiableAt ℝ Φ θ) (us : List F) :
    sumFields (us.map (horizField Φ)) θ = horizField Φ us.sum θ := by
  induction us with
  | nil =>
      simp only [List.map_nil, sumFields, List.sum_nil]
      apply ext_inner_right ℝ
      intro v
      rw [inner_zero_left, inner_horizField_eq_inner_fderiv 0 hΦ v, inner_zero_left]
  | cons u rest ih =>
      simp only [List.map_cons, sumFields, List.sum_cons, ih,
        horizField_add_costate hΦ u rest.sum]

private lemma vertProj_diagSecond_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Φ : E → F) (θ : E) (us : List F) :
    vertProj Φ θ (diagSecond (us.map (horizField Φ)) θ) = sumDiagSPlus Φ θ us := by
  induction us with
  | nil => simp [diagSecond, sumDiagSPlus, vertProj]
  | cons u rest ih =>
      simp only [List.map_cons, diagSecond, sumDiagSPlus, vertProj, map_add]
      rw [show (vertSpace Φ θ).starProjection (diagSecond (rest.map (horizField Φ)) θ) =
          sumDiagSPlus Φ θ rest from ih]
      congr 1
      unfold vertCouplingPlus vertCoupling vertProj rawCoupling
      rw [← map_add (vertSpace Φ θ).starProjection, ← map_smul (vertSpace Φ θ).starProjection]
      congr 1
      rw [← two_smul ℝ _, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

private lemma vertProj_pairBrackets_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (us : List F) :
    vertProj Φ θ (pairBrackets (us.map (horizField Φ)) θ) =
      -(2 : ℝ) • sumPairSMinus Φ θ us := by
  induction us with
  | nil => simp [pairBrackets, sumPairSMinus, vertProj]
  | cons u rest ih =>
      simp only [List.map_cons, pairBrackets, sumPairSMinus, vertProj, map_add]
      rw [show (vertSpace Φ θ).starProjection (pairBrackets (rest.map (horizField Φ)) θ) =
          -(2 : ℝ) • sumPairSMinus Φ θ rest from ih]
      have hev : sumFields (rest.map (horizField Φ)) =ᶠ[nhds θ] horizField Φ rest.sum := by
        filter_upwards [(hΦ.eventually (by norm_num))] with x hx
        exact sumFields_map_horizField (hx.differentiableAt (by norm_num)) rest
      have hlb : lieBracket (horizField Φ u) (sumFields (rest.map (horizField Φ))) θ =
          lieBracket (horizField Φ u) (horizField Φ rest.sum) θ := by
        unfold lieBracket
        rw [hev.fderiv_eq, hev.eq_of_nhds]
      rw [hlb, show (vertSpace Φ θ).starProjection
          (lieBracket (horizField Φ u) (horizField Φ rest.sum) θ) =
          -(2 : ℝ) • vertCouplingMinus Φ θ u rest.sum from
        vertProj_lieBracket_horizField Φ θ u rest.sum]
      module

/-- **Exact Vertical Projection of Fixed-Order Cyclic Mini-Batch Epoch Drift**:
`P_V(eulerDrift) = -2 • ∑_{i < j} S⁻(u_i, u_j) - ∑_i S⁺(u_i, u_i)`. -/
theorem vertProj_eulerDrift_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (us : List F) :
    vertProj Φ θ (eulerDrift (us.map (horizField Φ)) θ) =
      -(2 : ℝ) • sumPairSMinus Φ θ us - sumDiagSPlus Φ θ us := by
  have hdiff : ∀ Y ∈ us.map (horizField Φ), DifferentiableAt ℝ Y θ := by
    intro Y hY
    rcases List.mem_map.mp hY with ⟨u, _, rfl⟩
    exact differentiableAt_horizField u hΦ
  rw [eulerDrift_eq_pairBrackets_sub_diagSecond _ hdiff]
  unfold vertProj
  rw [map_sub (vertSpace Φ θ).starProjection]
  change vertProj Φ θ (pairBrackets (us.map (horizField Φ)) θ) -
    vertProj Φ θ (diagSecond (us.map (horizField Φ)) θ) = _
  rw [vertProj_pairBrackets_horizField hΦ us, vertProj_diagSecond_horizField Φ θ us]

/-- **C03 + E02 (RMSNorm Radial Expansion under Mini-Batch SGD Drift)**:
For any 0-homogeneous `C²` map, `⟪V_rad, V_SGD⟫ = (η/2)(K_W^{(2)}(ū, ū) + ∑ p_i K_W^{(2)}(ξ_i, ξ_i))`. -/
theorem inner_rad_sgdVertDrift
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    inner ℝ (projW θ) (sgdVertDrift Φ θ η p u) =
      (η / 2) * (ntk2W Φ θ ubar ubar + ∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i)) := by
  intro ubar ξ
  rw [sgdVertDrift_eq_mean_add_cov hΦ η p hp u, inner_smul_right, inner_add_right, inner_sum]
  rw [inner_rad_vertCouplingPlus hΦ hhom ubar ubar]
  have hsum : ∑ i : ι, inner ℝ (projW θ) (p i • vertCouplingPlus Φ θ (ξ i) (ξ i)) =
      -∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_rad_vertCouplingPlus hΦ hhom (ξ i) (ξ i)]
    ring
  rw [hsum]
  ring

/-- Non-negativity: for `η ≥ 0` and probability weights `p_i ≥ 0`, mini-batch SGD drift always has
non-negative radial component (expanding `‖W‖²`!). -/
theorem inner_rad_sgdVertDrift_nonneg
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    {η : ℝ} (hη : 0 ≤ η) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i : ι, p i = 1)
    (u : ι → F) :
    0 ≤ inner ℝ (projW θ) (sgdVertDrift Φ θ η p u) := by
  rw [inner_rad_sgdVertDrift hΦ hhom η p hp u]
  apply mul_nonneg (div_nonneg hη (by norm_num))
  apply add_nonneg
  · exact real_inner_self_nonneg
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) real_inner_self_nonneg

/-- **Exact single-step discrete norm-squared increment for 0-homogeneous networks (RMSNorm)**:
`‖W + η X_W(u)‖² - ‖W‖² = η² * K_W^{(2)}(u, u)`. -/
theorem norm_sq_W_eulerStep_horizField
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → Φ (scaleW c θ) = Φ θ)
    (η : ℝ) (u : F) :
    ‖projW (eulerStep (horizField Φ u) η θ)‖ ^ 2 - ‖projW θ‖ ^ 2 =
      η ^ 2 * ntk2W Φ θ u u := by
  have hmem : projW θ ∈ vertSpace Φ θ := euler_zero_homog hΦ hhom
  have horth : inner ℝ (projW θ) (projW (horizField Φ u θ)) = 0 := by
    rw [← inner_projW_left, projW_idem, real_inner_comm,
      inner_horizField_eq_inner_fderiv u hΦ (projW θ)]
    have hker : fderiv ℝ Φ θ (projW θ) = 0 := hmem
    rw [hker, inner_zero_right]
  have hlin : projW (eulerStep (horizField Φ u) η θ) =
      projW θ + η • projW (horizField Φ u θ) := by
    simp only [eulerStep, map_add, map_smul]
  have horth' : inner ℝ (projW (horizField Φ u θ)) (projW θ) = 0 := by
    rw [real_inner_comm, horth]
  rw [hlin, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, horth, horth']
  unfold ntk2W
  ring

/-- Expected discrete norm-squared increment decomposes into mean + mini-batch covariance:
`∑ p_i (‖W'_i‖² - ‖W‖²) = η² (K_W^{(2)}(ū, ū) + ∑ p_i K_W^{(2)}(ξ_i, ξ_i))`. -/
theorem expected_norm_sq_W_eulerStep
    {ι dW dR : Type*} [Fintype ι] [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → Φ (scaleW c θ) = Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    ∑ i : ι, p i * (‖projW (eulerStep (horizField Φ (u i)) η θ)‖ ^ 2 - ‖projW θ‖ ^ 2) =
      η ^ 2 * (ntk2W Φ θ ubar ubar + ∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i)) := by
  intro ubar ξ
  let hB : F →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
    { toFun := fun a =>
        { toFun := fun b => ntk2W Φ θ a b
          map_add' := fun b₁ b₂ => by
            unfold ntk2W; rw [horizField_add_costate hΦ b₁ b₂, map_add, inner_add_right]
          map_smul' := fun c b => by
            unfold ntk2W
            rw [horizField_smul_costate hΦ c b, map_smul, inner_smul_right]
            rfl }
      map_add' := fun a₁ a₂ => by
        ext b; unfold ntk2W; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [horizField_add_costate hΦ a₁ a₂, map_add, inner_add_left]
      map_smul' := fun c a => by
        ext b; unfold ntk2W; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply]
        rw [horizField_smul_costate hΦ c a, map_smul, inner_smul_left, RCLike.conj_to_real]
        rfl }
  have hdecomp := expected_bilinear_decomp hB p hp u
  simp only [smul_eq_mul, hB, LinearMap.coe_mk, AddHom.coe_mk] at hdecomp
  calc ∑ i : ι, p i * (‖projW (eulerStep (horizField Φ (u i)) η θ)‖ ^ 2 - ‖projW θ‖ ^ 2)
      = ∑ i : ι, p i * (η ^ 2 * ntk2W Φ θ (u i) (u i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_sq_W_eulerStep_horizField hΦ hhom η (u i)]
    _ = η ^ 2 * ∑ i : ι, p i * ntk2W Φ θ (u i) (u i) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ = η ^ 2 * (ntk2W Φ θ ubar ubar + ∑ i : ι, p i * ntk2W Φ θ (ξ i) (ξ i)) := by
          rw [hdecomp]

/-- **C04 + E02 (NTK Implicit Drift under Mini-Batch SGD Vertical Drift)**:
`L_{V_SGD} K^{(2)}(a, b) = -η (⟪S⁺(a, b), S⁺(ū, ū)⟫ + ∑ p_i ⟪S⁺(a, b), S⁺(ξ_i, ξ_i)⟫)`. -/
theorem fderiv_ntk2_sgdVertDrift
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1) (u : ι → F) (a b : F) :
    let ubar : F := ∑ i : ι, p i • u i
    let ξ : ι → F := fun i => u i - ubar
    fderiv ℝ (fun x => ntk2 Φ x a b) θ (sgdVertDrift Φ θ η p u) =
      -η * (inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ ubar ubar) +
        ∑ i : ι, p i * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ (ξ i) (ξ i))) := by
  intro ubar ξ
  have hS_mem : ∀ x y : F, vertCouplingPlus Φ θ x y ∈ vertSpace Φ θ := fun x y => by
    unfold vertCouplingPlus vertCoupling
    exact Submodule.smul_mem _ _ (Submodule.add_mem _
      (vertProj_mem_vertSpace Φ θ _) (vertProj_mem_vertSpace Φ θ _))
  have hV_mem : sgdVertDrift Φ θ η p u ∈ vertSpace Φ θ :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hS_mem (u i) (u i)))
  rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hV_mem,
    sgdVertDrift_eq_mean_add_cov hΦ η p hp u,
    inner_smul_left, RCLike.conj_to_real, inner_add_left,
    real_inner_comm (vertCouplingPlus Φ θ ubar ubar) (vertCouplingPlus Φ θ a b)]
  have hsum : inner ℝ (∑ i : ι, p i • vertCouplingPlus Φ θ (ξ i) (ξ i))
        (vertCouplingPlus Φ θ a b) =
      ∑ i : ι, p i * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingPlus Φ θ (ξ i) (ξ i)) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real,
      real_inner_comm (vertCouplingPlus Φ θ (ξ i) (ξ i)) (vertCouplingPlus Φ θ a b)]
  rw [hsum]
  ring

/-- **Noise-Induced NTK Self-Drift Non-Positivity**:
Along each noise direction `V_i = -(η/2) S⁺(ξ_i, ξ_i)`, the expected self-NTK drift is
`-η ∑ p_i ‖S⁺(ξ_i, ξ_i)‖² ≤ 0`. -/
theorem noise_ntk2_self_drift_nonpos
    {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ)
    {η : ℝ} (hη : 0 ≤ η) {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (ξ : ι → F) :
    (∑ i : ι, p i * fderiv ℝ (fun x => ntk2 Φ x (ξ i) (ξ i)) θ
      (-(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i))) =
      -η * ∑ i : ι, p i * ‖vertCouplingPlus Φ θ (ξ i) (ξ i)‖ ^ 2 ∧
    (∑ i : ι, p i * fderiv ℝ (fun x => ntk2 Φ x (ξ i) (ξ i)) θ
      (-(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i))) ≤ 0 := by
  have heq : (∑ i : ι, p i * fderiv ℝ (fun x => ntk2 Φ x (ξ i) (ξ i)) θ
      (-(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i))) =
      -η * ∑ i : ι, p i * ‖vertCouplingPlus Φ θ (ξ i) (ξ i)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : -(η / 2) • vertCouplingPlus Φ θ (ξ i) (ξ i) ∈ vertSpace Φ θ := by
      unfold vertCouplingPlus vertCoupling
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.add_mem _
        (vertProj_mem_vertSpace Φ θ _) (vertProj_mem_vertSpace Φ θ _)))
    rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ (ξ i) (ξ i) hmem,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnonneg : 0 ≤ ∑ i : ι, p i * ‖vertCouplingPlus Φ θ (ξ i) (ξ i)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp0 i) (sq_nonneg _)
  nlinarith

/-- **C05 + E02 (Fixed-Order 2-Batch BCH NTK Holonomy Shift)**:
The vertical BCH term `(1/2) P_V[X_u, X_v] = -S⁻(u, v)` shifts `K^{(2)}(a, b)` by
`-2 * ⟪S⁺(a, b), S⁻(u, v)⟫` (exact half of the 4-step commutator loop in C05). -/
theorem fderiv_ntk2_bch2_vertHolonomy
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      ((2⁻¹ : ℝ) • vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)) =
      -2 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v) := by
  have h := fderiv_ntk2_vertHolonomy hΦ (2⁻¹ : ℝ) a b u v
  linarith

/-! ### Part 3: Matrix Factorization `W₂ W₁` Discrete Mini-Batch SGD Imbalance Drift (C01 + E02) -/

/-- **Exact Discrete GD Imbalance Drift Identity for `Φ(W₁, W₂) = W₂ W₁`**:
While continuous gradient flow preserves `C = W₁ W₁ᵀ - W₂ᵀ W₂` (`C01`), a discrete Euler step of
size `η` shifts `C` by exactly `η² • (W₂ᵀ (U Uᵀ) W₂ - W₁ (Uᵀ U) W₁ᵀ)` over any commutative ring. -/
theorem matrix_sgd_imbalance_step
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R) (η : R) :
    imbalance (W₁ + η • horizStep1 W₂ U) (W₂ + η • horizStep2 W₁ U) - imbalance W₁ W₂ =
      (η ^ 2) • (W₂ᵀ * (U * Uᵀ) * W₂ - W₁ * (Uᵀ * U) * W₁ᵀ) := by
  unfold imbalance horizStep1 horizStep2
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, sq]
  module

/-- **Exact Mini-Batch Covariance Imbalance Drift for `Φ(W₁, W₂) = W₂ W₁`**:
With `Ū = ∑ p_i • U_i`, `Ξ_i = U_i - Ū`, left covariance `Σ_L = ∑ p_i • (Ξ_i Ξ_iᵀ)`, and right
covariance `Σ_R = ∑ p_i • (Ξ_iᵀ Ξ_i)`, expected imbalance drift splits cleanly into full-batch
discrete drift plus pure mini-batch covariance drift `η² (W₂ᵀ Σ_L W₂ - W₁ Σ_R W₁ᵀ)`. -/
theorem matrix_sgd_imbalance_expected
    {ι d_in r d_out : Type*}
    [Fintype ι] [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (η : ℝ) (p : ι → ℝ) (hp : ∑ i : ι, p i = 1)
    (U : ι → Matrix d_out d_in ℝ) :
    let Ubar : Matrix d_out d_in ℝ := ∑ i : ι, p i • U i
    let Ξ : ι → Matrix d_out d_in ℝ := fun i => U i - Ubar
    let covL : Matrix d_out d_out ℝ := ∑ i : ι, p i • (Ξ i * (Ξ i)ᵀ)
    let covR : Matrix d_in d_in ℝ := ∑ i : ι, p i • ((Ξ i)ᵀ * Ξ i)
    ∑ i : ι, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i)) (W₂ + η • horizStep2 W₁ (U i)) -
        imbalance W₁ W₂) =
      (η ^ 2) • ((W₂ᵀ * (Ubar * Ubarᵀ) * W₂ - W₁ * (Ubarᵀ * Ubar) * W₁ᵀ) +
        (W₂ᵀ * covL * W₂ - W₁ * covR * W₁ᵀ)) := by
  intro Ubar Ξ covL covR
  let BL : Matrix d_out d_in ℝ →ₗ[ℝ] Matrix d_out d_in ℝ →ₗ[ℝ] Matrix r r ℝ :=
    { toFun := fun A =>
        { toFun := fun B => W₂ᵀ * (A * Bᵀ) * W₂
          map_add' := fun B₁ B₂ => by
            simp only [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c B => by
            simp only [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
      map_add' := fun A₁ A₂ => by
        ext i j; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun c A => by
        ext i j; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul] }
  let BR : Matrix d_out d_in ℝ →ₗ[ℝ] Matrix d_out d_in ℝ →ₗ[ℝ] Matrix r r ℝ :=
    { toFun := fun A =>
        { toFun := fun B => W₁ * (Aᵀ * B) * W₁ᵀ
          map_add' := fun B₁ B₂ => by
            simp only [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c B => by
            simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
      map_add' := fun A₁ A₂ => by
        ext i j; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      map_smul' := fun c A => by
        ext i j; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] }
  have hL : ∑ i : ι, p i • (W₂ᵀ * (U i * (U i)ᵀ) * W₂) =
      W₂ᵀ * (Ubar * Ubarᵀ) * W₂ + W₂ᵀ * covL * W₂ := by
    have h := expected_bilinear_decomp BL p hp U
    have hcovL : ∑ i : ι, p i • (W₂ᵀ * (Ξ i * (Ξ i)ᵀ) * W₂) = W₂ᵀ * covL * W₂ := by
      simp only [covL, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hcovL]
    exact h
  have hR : ∑ i : ι, p i • (W₁ * ((U i)ᵀ * U i) * W₁ᵀ) =
      W₁ * (Ubarᵀ * Ubar) * W₁ᵀ + W₁ * covR * W₁ᵀ := by
    have h := expected_bilinear_decomp BR p hp U
    have hcovR : ∑ i : ι, p i • (W₁ * ((Ξ i)ᵀ * Ξ i) * W₁ᵀ) = W₁ * covR * W₁ᵀ := by
      simp only [covR, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [← hcovR]
    exact h
  calc ∑ i : ι, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i))
            (W₂ + η • horizStep2 W₁ (U i)) - imbalance W₁ W₂)
      = ∑ i : ι, p i • ((η ^ 2) • (W₂ᵀ * (U i * (U i)ᵀ) * W₂ - W₁ * ((U i)ᵀ * U i) * W₁ᵀ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [matrix_sgd_imbalance_step W₁ W₂ (U i) η]
    _ = (η ^ 2) • ∑ i : ι, p i • (W₂ᵀ * (U i * (U i)ᵀ) * W₂ - W₁ * ((U i)ᵀ * U i) * W₁ᵀ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => by rw [smul_comm]
    _ = (η ^ 2) • ((∑ i : ι, p i • (W₂ᵀ * (U i * (U i)ᵀ) * W₂)) -
          (∑ i : ι, p i • (W₁ * ((U i)ᵀ * U i) * W₁ᵀ))) := by
          congr 1; simp only [smul_sub, Finset.sum_sub_distrib]
    _ = (η ^ 2) • ((W₂ᵀ * (Ubar * Ubarᵀ) * W₂ - W₁ * (Ubarᵀ * Ubar) * W₁ᵀ) +
          (W₂ᵀ * covL * W₂ - W₁ * covR * W₁ᵀ)) := by
          rw [hL, hR]; congr 1; abel

/-- **2×2 Stationary-Point Symmetry-Breaking Witness**:
At balanced weights `W₁ = W₂ = I₂` (`C = 0`) and zero full-batch gradient (`Ū = 0`, with
`U₀ = E₀₁`, `U₁ = -E₀₁`, `p₀ = p₁ = 1/2`), pure mini-batch noise covariance drives
`𝔼[C' - C] = η² • diag(1, -1) ≠ 0` for every `η ≠ 0`! -/
theorem matrix_sgd_noise_breaks_balance_2x2 (η : ℝ) :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let p : Fin 2 → ℝ := fun _ => 2⁻¹
    let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun i =>
      Matrix.of fun r c => if r = 0 ∧ c = 1 then (if i = 0 then (1 : ℝ) else -1) else 0
    let target : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r c => if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then -1 else 0
    imbalance W₁ W₂ = 0 ∧
    (∑ i : Fin 2, p i • U i) = 0 ∧
    (∑ i : Fin 2, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i)) (W₂ + η • horizStep2 W₁ (U i)) -
        imbalance W₁ W₂)) = (η ^ 2) • target ∧
    (η ≠ 0 → (η ^ 2) • target ≠ 0) := by
  intro W₁ W₂ p U target
  have hp : ∑ i : Fin 2, p i = 1 := by simp [p]
  have hC0 : imbalance W₁ W₂ = 0 := by simp [imbalance, W₁, W₂]
  have hUbar : (∑ i : Fin 2, p i • U i) = 0 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [p, U, Fin.sum_univ_two]
  have hdrift : (∑ i : Fin 2, p i • (imbalance (W₁ + η • horizStep1 W₂ (U i))
        (W₂ + η • horizStep2 W₁ (U i)) - imbalance W₁ W₂)) = (η ^ 2) • target := by
    rw [matrix_sgd_imbalance_expected W₁ W₂ η p hp U]
    dsimp only
    rw [hUbar]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [W₁, W₂, p, U, target, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring
  refine ⟨hC0, hUbar, hdrift, ?_⟩
  intro hη hzero
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hzero
  simp only [Matrix.smul_apply, smul_eq_mul, target, Matrix.of_apply, and_self, ↓reduceIte,
    mul_one, Matrix.zero_apply] at h00
  exact hη (eq_zero_of_pow_eq_zero h00)

/-! ### Part 4: 2-Batch Cyclic Order BCH Witness on `ℝ³ → ℝ²` -/

/-- **2-Batch Cyclic BCH Order Witness** on `Φ(x, y, z) = (x + y z, y)` at `θ₀ = 0`:
forward order `(e₀, e₁)` has vertical BCH drift `(1/2) P_V[X_{e₀}, X_{e₁}] = (0, 0, -1/2)`,
reversed order `(e₁, e₀)` gives `(0, 0, +1/2)`, and averaging cancels identically to `0`. -/
theorem bch_two_batch_order_witness :
    let Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun θ =>
      (θ 0 + θ 1 * θ 2) • stdE 0 + θ 1 • stdE 1
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let d01 := (2⁻¹ : ℝ) • vertProj Φ θ₀ (lieBracket (horizField Φ (stdE 0)) (horizField Φ (stdE 1)) θ₀)
    let d10 := (2⁻¹ : ℝ) • vertProj Φ θ₀ (lieBracket (horizField Φ (stdE 1)) (horizField Φ (stdE 0)) θ₀)
    d01 2 = -(2⁻¹ : ℝ) ∧ d10 2 = (2⁻¹ : ℝ) ∧ d01 + d10 = 0 := by
  intro Φ θ₀ d01 d10
  have hX0 : horizField Φ (stdE 0) = fun θ =>
      WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => θ 2 | 2 => θ 1 := by
    funext θ
    have hscal : scalarFun Φ (stdE 0) = fun x : EuclideanSpace ℝ (Fin 3) => x 0 + x 1 * x 2 := by
      funext x
      simp only [scalarFun, Φ, inner_add_right, inner_smul_right, stdE, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      norm_num
    have hfd : HasFDerivAt (scalarFun Φ (stdE 0))
        (coordCLM (ι := Fin 3) 0 + θ 2 • coordCLM (ι := Fin 3) 1 + θ 1 • coordCLM (ι := Fin 3) 2) θ := by
      rw [hscal]
      have h0 := (coordCLM (ι := Fin 3) 0).hasFDerivAt (x := θ)
      have h1 := (coordCLM (ι := Fin 3) 1).hasFDerivAt (x := θ)
      have h2 := (coordCLM (ι := Fin 3) 2).hasFDerivAt (x := θ)
      convert h0.add (h1.mul h2) using 1
      ext v
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        coordCLM_apply, smul_eq_mul]
      ring
    have hgrad : HasGradientAt (scalarFun Φ (stdE 0)) (horizField Φ (stdE 0) θ) θ :=
      hfd.differentiableAt.hasGradientAt
    have heq := (hasGradientAt_iff_hasFDerivAt.mp hgrad).unique hfd
    ext i
    have hi := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (basisVec i)) heq
    dsimp only at hi
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_basisVec_left] at hi
    rw [hi]
    fin_cases i <;> simp [basisVec]
  have hX1 : horizField Φ (stdE 1) = fun _ =>
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0 := by
    funext θ
    have hscal : scalarFun Φ (stdE 1) = fun x : EuclideanSpace ℝ (Fin 3) => x 1 := by
      funext x
      simp only [scalarFun, Φ, inner_add_right, inner_smul_right, stdE, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      norm_num
    have hfd : HasFDerivAt (scalarFun Φ (stdE 1)) (coordCLM (ι := Fin 3) 1) θ := by
      rw [hscal]; exact (coordCLM (ι := Fin 3) 1).hasFDerivAt
    have hgrad : HasGradientAt (scalarFun Φ (stdE 1)) (horizField Φ (stdE 1) θ) θ :=
      hfd.differentiableAt.hasGradientAt
    have heq := (hasGradientAt_iff_hasFDerivAt.mp hgrad).unique hfd
    ext i
    have hi := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (basisVec i)) heq
    dsimp only at hi
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, inner_basisVec_left] at hi
    rw [hi]
    fin_cases i <;> simp [basisVec]
  have hΦ_diff : DifferentiableAt ℝ Φ θ₀ := by
    have h0 := (coordCLM (ι := Fin 3) 0).differentiableAt (x := θ₀)
    have h1 := (coordCLM (ι := Fin 3) 1).differentiableAt (x := θ₀)
    have h2 := (coordCLM (ι := Fin 3) 2).differentiableAt (x := θ₀)
    exact ((h0.add (h1.mul h2)).smul_const (stdE (0 : Fin 2))).add (h1.smul_const (stdE (1 : Fin 2)))
  let v : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => -1
  have hlie01 : lieBracket (horizField Φ (stdE 0)) (horizField Φ (stdE 1)) θ₀ = v := by
    unfold lieBracket
    rw [hX0, hX1]
    have hfd1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) =>
        (WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => (0 : ℝ) | 1 => 1 | 2 => 0 :
          EuclideanSpace ℝ (Fin 3))) θ₀ = 0 :=
      (hasFDerivAt_const _ θ₀).fderiv
    have hX0_eq : (fun θ : EuclideanSpace ℝ (Fin 3) =>
        (WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => (1 : ℝ) | 1 => θ 2 | 2 => θ 1 :
          EuclideanSpace ℝ (Fin 3))) =
        fun θ => basisVec (0 : Fin 3) + coordCLM (ι := Fin 3) 2 θ • basisVec (1 : Fin 3) +
          coordCLM (ι := Fin 3) 1 θ • basisVec (2 : Fin 3) := by
      funext θ; ext i; fin_cases i <;> simp [basisVec]
    have hfd0 : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 3) =>
        (WithLp.toLp 2 fun i : Fin 3 => match i with | 0 => (1 : ℝ) | 1 => θ 2 | 2 => θ 1 :
          EuclideanSpace ℝ (Fin 3)))
        ((coordCLM (ι := Fin 3) 2).smulRight (basisVec (1 : Fin 3)) +
          (coordCLM (ι := Fin 3) 1).smulRight (basisVec (2 : Fin 3))) θ₀ := by
      rw [hX0_eq]
      have h1 := ((coordCLM (ι := Fin 3) 2).hasFDerivAt (x := θ₀)).smul_const (basisVec (1 : Fin 3))
      have h2 := ((coordCLM (ι := Fin 3) 1).hasFDerivAt (x := θ₀)).smul_const (basisVec (2 : Fin 3))
      simpa only [zero_add] using
        ((hasFDerivAt_const (basisVec (0 : Fin 3)) θ₀).add h1).add h2
    rw [hfd1, hfd0.fderiv]
    ext i; fin_cases i <;> simp [v, basisVec]
  have hv_mem : v ∈ vertSpace Φ θ₀ := by
    change fderiv ℝ Φ θ₀ v = 0
    ext α
    rw [← inner_stdE_left α, ← inner_horizField_eq_inner_fderiv (stdE α) hΦ_diff]
    fin_cases α
    · change inner ℝ (horizField Φ (stdE 0) θ₀) v = (0 : EuclideanSpace ℝ (Fin 2)) 0
      rw [hX0]; simp [v, θ₀, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
    · change inner ℝ (horizField Φ (stdE 1) θ₀) v = (0 : EuclideanSpace ℝ (Fin 2)) 1
      rw [hX1]; simp [v, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  have hd01 : d01 = (2⁻¹ : ℝ) • v := by
    dsimp only [d01]
    rw [hlie01, vertProj_eq_self Φ θ₀ hv_mem]
  have hd10 : d10 = -d01 := by
    dsimp only [d01, d10]
    rw [lieBracket_anticomm]
    unfold vertProj
    rw [map_neg, smul_neg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd01]; simp [v]
  · rw [hd10, hd01]; simp [v]
  · rw [hd10, add_neg_cancel]

end TheoryLab.NNSubRiemannian
