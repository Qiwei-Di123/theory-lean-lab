import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C03RadialFiber
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion

/-!
# C05: Proposition 2 — Horizontal Curvature & Infinitesimal Holonomy Shift

Formalizes Conjecture **C05** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. Defines the canonical differential-geometry Lie bracket
   `lieBracket X Y θ = D(Y)(θ)[X(θ)] - D(X)(θ)[Y(θ)]` and verifies via Schwarz symmetry
   that it acts as `[X, Y] f = X(Y f) - Y(X f)` (`lieBracket_scalar_action`).
2. Proves the exact vertical curvature identity (`vertProj_lieBracket_horizField`):
   `P_{V_θ}[X_u, X_v] = -2 • S_θ⁻(u, v)` (confirming exact sign `-` and factor `2`, consistent
   with `C02LyapunovHolonomy.lean`).
3. Proves the exact infinitesimal NTK holonomy shift formula (`fderiv_ntk2_vertHolonomy`):
   for `Δ_V θ = δA • P_{V_θ}[X_u, X_v]`,
   `(L_{Δ_V θ} K_θ^{(2)})(a, b) = -4 * δA * ⟪S_θ⁺(a, b), S_θ⁻(u, v)⟫_ℝ`.
   Also proves the full uncorrected Lie-bracket decomposition (`fderiv_ntk2_lieBracket_decomp`)
   showing the horizontal residual `P_{H_θ}[X_u, X_v]` that must be cancelled to close the loop
   in function space.
4. Proves the rigorous 2nd-order Taylor expansion of the 4-segment control loop
   `commLoop2 X_u X_v t θ = flowStep2 X_v (-t) (flowStep2 X_u (-t) (flowStep2 X_v t (flowStep2 X_u t θ)))`
   requiring only `ContDiffAt ℝ 2 Φ θ` (`hasTaylor2At_commLoop2`), and for the function-space-closed
   loop `closedLoop2 Φ u v t θ = commLoop2 X_u X_v t θ - t² • P_H[X_u, X_v]`:
   - output closure to `o(t²)` (`tendsto_output_closedLoop2`),
   - vertical holonomy displacement `t⁻² • (closedLoop2 - θ) → -2 • S⁻(u, v)` (`hasTaylor2At_closedLoop2`),
   - exact NTK shift limit `t⁻² * (K^{(2)}(closedLoop2) - K^{(2)}(θ)) → -4 * ⟪S⁺, S⁻⟫`
     (`tendsto_ntk2_closedLoop2`).
5. Proves the C03 + C05 radial orthogonality corollary (`inner_rad_lieBracket_eq_zero`):
   for 0-homogeneous maps, `⟪V_rad, [X_u, X_v]⟫ = 0`.
6. Exhibits a non-trivial concrete witness (`holonomy_shift_witness`) on `ℝ³ → ℝ²` with
   `Φ(x, y, z) = (x + y z, y)` at `θ₀ = 0`: proves `P_V[X_{e₁}, X_{e₂}] = (0, 0, -1) = -2 S⁻`,
   `S⁺(e₁, e₂) = S⁻(e₁, e₂) = (0, 0, 1/2) ≠ 0`, `⟨S⁺, S⁻⟩ = 1/4`, exact holonomy shift `-δA`
   (both infinitesimally and at finite amplitude!), and exact closed-loop NTK limit `-1`.
-/

namespace TheoryLab.NNSubRiemannian

/-- Canonical Lie bracket of vector fields `[X, Y](θ) = D(Y)(θ)[X(θ)] - D(X)(θ)[Y(θ)]`. -/
noncomputable def lieBracket {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (θ : E) : E :=
  fderiv ℝ Y θ (X θ) - fderiv ℝ X θ (Y θ)

/-- Orthogonal projection `P_{H_θ} = I - P_{V_θ}` onto the horizontal subspace `H_θ = V_θ⊥`. -/
noncomputable def horizProj
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : E → F) (θ : E) (v : E) : E :=
  v - vertProj Φ θ v

/-- Sign-convention sanity check: for any `C²` scalar test function `f : E → ℝ` and vector fields
`X, Y` differentiable at `θ`, `lieBracket X Y` satisfies `[X, Y] f = X(Y f) - Y(X f)`. -/
theorem lieBracket_scalar_action
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {X Y : E → E} {θ : E}
    (hf : ContDiffAt ℝ 2 f θ)
    (hX : DifferentiableAt ℝ X θ) (hY : DifferentiableAt ℝ Y θ) :
    fderiv ℝ (fun x => fderiv ℝ f x (Y x)) θ (X θ) -
      fderiv ℝ (fun x => fderiv ℝ f x (X x)) θ (Y θ) =
      fderiv ℝ f θ (lieBracket X Y θ) := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : IsSymmSndFDerivAt ℝ f θ := hf.isSymmSndFDerivAt (by simp)
  have hcomp : ∀ (Z : E → E), DifferentiableAt ℝ Z θ → ∀ (v : E),
      fderiv ℝ (fun x => fderiv ℝ f x (Z x)) θ v =
        fderiv ℝ (fderiv ℝ f) θ v (Z θ) + fderiv ℝ f θ (fderiv ℝ Z θ v) := by
    intro Z hZ v
    have hline : HasDerivAt (fun t : ℝ => θ + t • v) v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hleft_diff : DifferentiableAt ℝ (fun x => fderiv ℝ f x (Z x)) θ :=
      hfd.clm_apply hZ
    have hd1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (θ + t • v) (Z (θ + t • v)))
        (fderiv ℝ (fun x => fderiv ℝ f x (Z x)) θ v) 0 := by
      have hc : HasFDerivAt (fun x => fderiv ℝ f x (Z x))
          (fderiv ℝ (fun x => fderiv ℝ f x (Z x)) θ) (θ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hleft_diff.hasFDerivAt
      exact hc.comp_hasDerivAt 0 hline
    have hF1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (θ + t • v))
        (fderiv ℝ (fderiv ℝ f) θ v) 0 := by
      have hc : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) θ) (θ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hfd.hasFDerivAt
      exact hc.comp_hasDerivAt 0 hline
    have hZ1 : HasDerivAt (fun t : ℝ => Z (θ + t • v)) (fderiv ℝ Z θ v) 0 := by
      have hc : HasFDerivAt Z (fderiv ℝ Z θ) (θ + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hZ.hasFDerivAt
      exact hc.comp_hasDerivAt 0 hline
    have hd2 := hF1.clm_apply hZ1
    have heq : fderiv ℝ (fun x => fderiv ℝ f x (Z x)) θ v =
        fderiv ℝ (fderiv ℝ f) θ v (Z θ) + fderiv ℝ f θ (fderiv ℝ Z θ v) := by
      simpa only [zero_smul, add_zero] using hd1.unique hd2
    exact heq
  rw [hcomp Y hY (X θ), hcomp X hX (Y θ), hsymm (X θ) (Y θ)]
  simp only [lieBracket, map_sub]
  ring

/-- **C05 Core Identity 1 (Proposition 2 — Vertical Curvature)**:
`P_{V_θ}[X_u, X_v] = -2 • S_θ⁻(u, v)`. -/
theorem vertProj_lieBracket_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (u v : F) :
    vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -(2 : ℝ) • vertCouplingMinus Φ θ u v := by
  unfold vertProj lieBracket vertCouplingMinus vertCoupling rawCoupling
  rw [map_sub (vertSpace Φ θ).starProjection]
  rw [smul_smul]
  norm_num
  abel

/-- Pairing of any vertical vector `w ∈ V_θ` with `[X_u, X_v]` equals `-2 ⟪w, S_θ⁻(u, v)⟫`. -/
theorem inner_vert_lieBracket_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (θ : E) (u v : F) {w : E} (hw : w ∈ vertSpace Φ θ) :
    inner ℝ w (lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -2 * inner ℝ w (vertCouplingMinus Φ θ u v) := by
  rw [← inner_vertProj_of_mem Φ θ hw, vertProj_lieBracket_horizField]
  simp only [inner_smul_right]

/-- **C05 Core Identity 2 (Proposition 2 — Infinitesimal Holonomy NTK Shift)**:
For a vertical holonomy displacement `Δ_V θ = δA • P_{V_θ}[X_u, X_v]`,
`(L_{Δ_V θ} K_θ^{(2)})(a, b) = -4 * δA * ⟪S_θ⁺(a, b), S_θ⁻(u, v)⟫_ℝ`. -/
theorem fderiv_ntk2_vertHolonomy
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (δA : ℝ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      (δA • vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)) =
      -4 * δA * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v) := by
  have hmem : δA • vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ) ∈
      vertSpace Φ θ :=
    (vertSpace Φ θ).smul_mem δA (vertProj_mem_vertSpace Φ θ _)
  rw [fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem,
    vertProj_lieBracket_horizField]
  simp only [inner_smul_left, RCLike.conj_to_real]
  rw [real_inner_comm (vertCouplingMinus Φ θ u v) (vertCouplingPlus Φ θ a b)]
  ring

/-- Full uncorrected Lie-bracket derivative decomposition:
`L_{δA • [X_u, X_v]} K^{(2)}(a, b) = -4 δA ⟪S⁺(a, b), S⁻(u, v)⟫ + δA L_{P_H[X_u, X_v]} K^{(2)}(a, b)`.
This explicitly isolates the horizontal return term `P_H[X_u, X_v]` that must be subtracted to
close the control loop in function space. -/
theorem fderiv_ntk2_lieBracket_decomp
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (δA : ℝ) (a b u v : F) :
    fderiv ℝ (fun x => ntk2 Φ x a b) θ
      (δA • lieBracket (horizField Φ u) (horizField Φ v) θ) =
      -4 * δA * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v) +
        δA * fderiv ℝ (fun x => ntk2 Φ x a b) θ
          (horizProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)) := by
  have hsplit : lieBracket (horizField Φ u) (horizField Φ v) θ =
      vertProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ) +
      horizProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ) := by
    simp only [horizProj, add_sub_cancel]
  conv_lhs => rw [hsplit]
  rw [smul_add, map_add, fderiv_ntk2_vertHolonomy hΦ δA a b u v, map_smul, smul_eq_mul]

/-- **C03 + C05 Corollary**: for any 0-homogeneous `C²` map, the horizontal Lie bracket
`[X_u, X_v]` is strictly orthogonal to the radial vertical direction `V_rad = (W, 0)`. -/
theorem inner_rad_lieBracket_eq_zero
    {dW dR : Type*} [Fintype dW] [Fintype dR]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : EuclideanSpace ℝ (dW ⊕ dR) → F}
    {θ : EuclideanSpace ℝ (dW ⊕ dR)}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hhom : ∀ (c : ℝ), 0 < c → ∀ x, Φ (scaleW c x) = Φ x)
    (u v : F) :
    inner ℝ (projW θ) (lieBracket (horizField Φ u) (horizField Φ v) θ) = 0 := by
  have hmem : projW θ ∈ vertSpace Φ θ :=
    euler_zero_homog (hΦ.differentiableAt (by norm_num)) (fun c hc => hhom c hc θ)
  rw [inner_vert_lieBracket_horizField Φ θ u v hmem,
    inner_rad_vertCouplingMinus hΦ hhom u v, mul_zero]

/-! ### Rigorous 2nd-Order Taylor Expansion of the 4-Segment Control Loop -/

/-- Second-order flow step `θ ↦ θ + t • X(θ) + (t² / 2) • D(X)(θ)[X(θ)]`, agreeing with any
exact ODE flow of a `C¹` vector field `X` up to `o(t²)`. -/
noncomputable def flowStep2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : E → E) (t : ℝ) (θ : E) : E :=
  θ + t • X θ + (t ^ 2 / 2) • fderiv ℝ X θ (X θ)

/-- Four-segment commutator loop `φ_{-t}^Y ∘ φ_{-t}^X ∘ φ_{t}^Y ∘ φ_{t}^X(θ)` (2nd-order flow). -/
noncomputable def commLoop2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X Y : E → E) (t : ℝ) (θ : E) : E :=
  flowStep2 Y (-t) (flowStep2 X (-t) (flowStep2 Y t (flowStep2 X t θ)))

/-- Function-space-closed commutator loop subtracting the horizontal displacement
`t² • P_{H_θ}[X_u, X_v](θ)`. -/
noncomputable def closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Inner ℝ F]
    (Φ : E → F) (u v : F) (t : ℝ) (θ : E) : E :=
  commLoop2 (horizField Φ u) (horizField Φ v) t θ -
    t ^ 2 • horizProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)

/-- Second-order Peano Taylor expansion `γ(t) = θ + t • v + (t² / 2) • w + o(t²)` at `t = 0`. -/
def HasTaylor2At {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → E) (θ v w : E) : Prop :=
  γ 0 = θ ∧
  Filter.Tendsto (fun t : ℝ => t⁻¹ • (γ t - θ)) (nhdsWithin 0 {0}ᶜ) (nhds v) ∧
  Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (γ t - θ - t • v))
    (nhdsWithin 0 {0}ᶜ) (nhds ((2⁻¹ : ℝ) • w))

/-- `HasTaylor2At` implies continuity at `t = 0` along `nhdsWithin 0 {0}ᶜ`. -/
lemma HasTaylor2At.tendsto_nhdsWithin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {θ v w : E} (hγ : HasTaylor2At γ θ v w) :
    Filter.Tendsto γ (nhdsWithin 0 {0}ᶜ) (nhds θ) := by
  have ht : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hmul : Filter.Tendsto (fun t : ℝ => t • (t⁻¹ • (γ t - θ)))
      (nhdsWithin 0 {0}ᶜ) (nhds ((0 : ℝ) • v)) := ht.smul hγ.2.1
  rw [zero_smul] at hmul
  have heq : (fun t : ℝ => t • (t⁻¹ • (γ t - θ))) =ᶠ[nhdsWithin 0 {0}ᶜ] (fun t => γ t - θ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht0
    rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hsub : Filter.Tendsto (fun t => γ t - θ) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    hmul.congr' heq
  simpa only [sub_add_cancel, zero_add] using hsub.add_const θ

/-- Helper: if `f(t) = o(t)` in norm on `nhdsWithin 0 {0}ᶜ`, then `t⁻¹ • f(t) → 0`. -/
private lemma tendsto_inv_smul_of_isLittleO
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

/-- Helper: if `f(t) = o(t²)` on `nhdsWithin 0 {0}ᶜ`, then `(t²)⁻¹ • f(t) → 0`. -/
private lemma tendsto_inv_sq_smul_of_isLittleO
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : f =o[nhdsWithin (0 : ℝ) {0}ᶜ] (fun t : ℝ => t ^ 2)) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • f t) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hf.bound (half_pos hε), self_mem_nhdsWithin] with t ht ht0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul, norm_inv]
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hpos : 0 < ‖t ^ 2‖ := norm_pos_iff.mpr ht2
  calc ‖t ^ 2‖⁻¹ * ‖f t‖ ≤ ‖t ^ 2‖⁻¹ * (ε / 2 * ‖t ^ 2‖) :=
        mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hpos.le)
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- Chain rule for `HasTaylor2At` step: composing `flowStep2 Z (s * t)` onto a `HasTaylor2At` curve
requires only `ContDiffAt ℝ 1 Z θ` (no `C²` needed on `Z`, so only `C²` on `Φ`!). -/
theorem HasTaylor2At.flowStep2_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} {Z : E → E} {θ v w : E} (s : ℝ)
    (hF : HasTaylor2At F θ v w)
    (hZ : ContDiffAt ℝ 1 Z θ) :
    HasTaylor2At (fun t => flowStep2 Z (s * t) (F t))
      θ (v + s • Z θ) (w + (2 * s) • fderiv ℝ Z θ v + s ^ 2 • fderiv ℝ Z θ (Z θ)) := by
  have hF_tend : Filter.Tendsto F (nhdsWithin 0 {0}ᶜ) (nhds θ) := hF.tendsto_nhdsWithin
  have hZ_diff : DifferentiableAt ℝ Z θ := hZ.differentiableAt (by norm_num)
  have hZ_cont : ContinuousAt Z θ := hZ.continuousAt
  have hDZ_cont : ContinuousAt (fderiv ℝ Z) θ :=
    (hZ.continuousAt_fderiv (by norm_num))
  have hterm_DZ : Filter.Tendsto (fun t => fderiv ℝ Z (F t) (Z (F t)))
      (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Z θ (Z θ))) :=
    (hDZ_cont.clm_apply hZ_cont).tendsto.comp hF_tend
  have ht_tend : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  refine ⟨by simp [flowStep2, hF.1], ?_, ?_⟩
  · -- First-order limit
    have heq : (fun t : ℝ => t⁻¹ • (flowStep2 Z (s * t) (F t) - θ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => t⁻¹ • (F t - θ) + s • Z (F t) +
          (s ^ 2 / 2 * t) • fderiv ℝ Z (F t) (Z (F t))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [flowStep2]
      have h1 : t⁻¹ • (F t + (s * t) • Z (F t) + ((s * t) ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t)) - θ)
          = t⁻¹ • (F t - θ) + (t⁻¹ * (s * t)) • Z (F t) +
            (t⁻¹ * ((s * t) ^ 2 / 2)) • fderiv ℝ Z (F t) (Z (F t)) := by
        rw [show F t + (s * t) • Z (F t) + ((s * t) ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t)) - θ =
            (F t - θ) + (s * t) • Z (F t) + ((s * t) ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t)) by abel]
        simp only [smul_add, smul_smul]
      have ht_ne : t ≠ 0 := ht0
      rw [h1, show t⁻¹ * (s * t) = s by field_simp [ht_ne],
        show t⁻¹ * ((s * t) ^ 2 / 2) = s ^ 2 / 2 * t by field_simp [ht_ne]]
    refine Filter.Tendsto.congr' heq.symm ?_
    have h1 := hF.2.1.add ((hZ_cont.tendsto.comp hF_tend).const_smul s)
    have h2 : Filter.Tendsto (fun t : ℝ => (s ^ 2 / 2 * t) • fderiv ℝ Z (F t) (Z (F t)))
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      simpa only [mul_zero, zero_smul] using (ht_tend.const_mul (s ^ 2 / 2)).smul hterm_DZ
    simpa only [add_zero] using h1.add h2
  · -- Second-order limit
    have hZ_taylor : Filter.Tendsto (fun t : ℝ => t⁻¹ • (Z (F t) - Z θ))
        (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Z θ v)) := by
      have hbigO : (fun t : ℝ => F t - θ) =O[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t) := by
        refine Asymptotics.isBigO_iff.mpr ⟨‖v‖ + 1, ?_⟩
        have hnorm : Filter.Tendsto (fun t : ℝ => ‖t⁻¹ • (F t - θ)‖)
            (nhdsWithin 0 {0}ᶜ) (nhds ‖v‖) := hF.2.1.norm
        filter_upwards [hnorm.eventually (gt_mem_nhds (lt_add_one ‖v‖)), self_mem_nhdsWithin]
          with t ht ht0
        rw [norm_smul, norm_inv] at ht
        have hpos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
        calc ‖F t - θ‖ = ‖t‖ * (‖t‖⁻¹ * ‖F t - θ‖) := by field_simp [hpos.ne']
          _ ≤ ‖t‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left ht.le hpos.le
          _ = (‖v‖ + 1) * ‖t‖ := mul_comm _ _
      have hlo : (fun t : ℝ => Z (F t) - Z θ - fderiv ℝ Z θ (F t - θ))
          =o[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t) :=
        (hZ_diff.hasFDerivAt.isLittleO.comp_tendsto hF_tend).trans_isBigO hbigO
      have hrem := tendsto_inv_smul_of_isLittleO hlo
      have hlin : Filter.Tendsto (fun t : ℝ => fderiv ℝ Z θ (t⁻¹ • (F t - θ)))
          (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ Z θ v)) :=
        ((fderiv ℝ Z θ).continuous.tendsto v).comp hF.2.1
      have hsum := hrem.add hlin
      rw [zero_add] at hsum
      refine hsum.congr fun t => ?_
      rw [map_smul, ← smul_add, sub_add_cancel]
    have heq : (fun t : ℝ => (t ^ 2)⁻¹ • (flowStep2 Z (s * t) (F t) - θ - t • (v + s • Z θ)))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => (t ^ 2)⁻¹ • (F t - θ - t • v) +
          s • (t⁻¹ • (Z (F t) - Z θ)) +
          (s ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [flowStep2]
      have hsplit : F t + (s * t) • Z (F t) + ((s * t) ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t)) -
            θ - t • (v + s • Z θ) =
          (F t - θ - t • v) + (s * t) • (Z (F t) - Z θ) +
            ((s * t) ^ 2 / 2) • fderiv ℝ Z (F t) (Z (F t)) := by
        simp only [smul_add, smul_sub, smul_smul, mul_comm s t]
        abel
      rw [hsplit]
      simp only [smul_add, smul_smul]
      have ht_ne : t ≠ 0 := ht0
      rw [show (t ^ 2)⁻¹ * (s * t) = s * t⁻¹ by field_simp [ht_ne],
        show (t ^ 2)⁻¹ * ((s * t) ^ 2 / 2) = s ^ 2 / 2 by field_simp [ht_ne]]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hlim := (hF.2.2.add (hZ_taylor.const_smul s)).add (hterm_DZ.const_smul (s ^ 2 / 2))
    have hval : (2⁻¹ : ℝ) • (w + (2 * s) • fderiv ℝ Z θ v + s ^ 2 • fderiv ℝ Z θ (Z θ)) =
        (2⁻¹ : ℝ) • w + s • fderiv ℝ Z θ v + (s ^ 2 / 2) • fderiv ℝ Z θ (Z θ) := by
      simp only [smul_add, smul_smul]
      rw [show (2⁻¹ : ℝ) * (2 * s) = s by ring, show (2⁻¹ : ℝ) * s ^ 2 = s ^ 2 / 2 by ring]
    rw [hval]
    exact hlim

/-- **Rigorous 2nd-order Taylor expansion of the 4-segment loop**:
for any two vector fields `X, Y` that are `C¹` at `θ`,
`commLoop2 X Y t θ = θ + t² • [X, Y](θ) + o(t²)`. -/
theorem hasTaylor2At_commLoop2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : E → E} {θ : E}
    (hX : ContDiffAt ℝ 1 X θ) (hY : ContDiffAt ℝ 1 Y θ) :
    HasTaylor2At (fun t => commLoop2 X Y t θ) θ 0 ((2 : ℝ) • lieBracket X Y θ) := by
  have h0 : HasTaylor2At (fun _ : ℝ => θ) θ 0 0 :=
    ⟨rfl, by simp, by simp⟩
  have h1 := h0.flowStep2_comp 1 hX
  have h2 := h1.flowStep2_comp 1 hY
  have h3 := h2.flowStep2_comp (-1) hX
  have h4 := h3.flowStep2_comp (-1) hY
  have hfun : (fun t => commLoop2 X Y t θ) =
      fun t => flowStep2 Y (-1 * t) (flowStep2 X (-1 * t)
        (flowStep2 Y (1 * t) (flowStep2 X (1 * t) θ))) := by
    funext t; simp [commLoop2]
  rw [hfun]
  convert h4 using 1
  · simp
  · simp [lieBracket, map_add, map_zero]; module

/-- Composing a differentiable map `G` onto a `HasTaylor2At γ θ 0 w` curve yields the exact
quadratic limit `t⁻² • (G (γ t) - G θ) → (2⁻¹ : ℝ) • DG(θ)[w]`. -/
theorem HasTaylor2At.tendsto_comp_fderiv
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : ℝ → E} {f : E → G} {θ w : E}
    (hγ : HasTaylor2At γ θ 0 w) (hf : DifferentiableAt ℝ f θ) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (f (γ t) - f θ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((2⁻¹ : ℝ) • fderiv ℝ f θ w)) := by
  have hγ_tend : Filter.Tendsto γ (nhdsWithin 0 {0}ᶜ) (nhds θ) := hγ.tendsto_nhdsWithin
  have hq : Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (γ t - θ))
      (nhdsWithin 0 {0}ᶜ) (nhds ((2⁻¹ : ℝ) • w)) := by
    simpa only [smul_zero, sub_zero] using hγ.2.2
  have hbigO : (fun t : ℝ => γ t - θ) =O[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖(2⁻¹ : ℝ) • w‖ + 1, ?_⟩
    filter_upwards [hq.norm.eventually (gt_mem_nhds (lt_add_one ‖(2⁻¹ : ℝ) • w‖)),
      self_mem_nhdsWithin] with t ht ht0
    rw [norm_smul, norm_inv] at ht
    have hpos : 0 < ‖t ^ 2‖ := norm_pos_iff.mpr (pow_ne_zero 2 ht0)
    calc ‖γ t - θ‖ = ‖t ^ 2‖ * (‖t ^ 2‖⁻¹ * ‖γ t - θ‖) := by field_simp [hpos.ne']
      _ ≤ ‖t ^ 2‖ * (‖(2⁻¹ : ℝ) • w‖ + 1) := mul_le_mul_of_nonneg_left ht.le hpos.le
      _ = (‖(2⁻¹ : ℝ) • w‖ + 1) * ‖t ^ 2‖ := mul_comm _ _
  have hlo : (fun t : ℝ => f (γ t) - f θ - fderiv ℝ f θ (γ t - θ))
      =o[nhdsWithin 0 {0}ᶜ] (fun t : ℝ => t ^ 2) :=
    (hf.hasFDerivAt.isLittleO.comp_tendsto hγ_tend).trans_isBigO hbigO
  have hrem := tendsto_inv_sq_smul_of_isLittleO hlo
  have hlin : Filter.Tendsto (fun t : ℝ => fderiv ℝ f θ ((t ^ 2)⁻¹ • (γ t - θ)))
      (nhdsWithin 0 {0}ᶜ) (nhds (fderiv ℝ f θ ((2⁻¹ : ℝ) • w))) :=
    ((fderiv ℝ f θ).continuous.tendsto _).comp hq
  have hsum := hrem.add hlin
  rw [zero_add, map_smul] at hsum
  refine hsum.congr fun t => ?_
  rw [map_smul, ← smul_add, sub_add_cancel]

/-- `horizField Φ a` is `C¹` at `θ` whenever `Φ` is `C²` at `θ`. -/
lemma contDiffAt_horizField
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (a : F) (hΦ : ContDiffAt ℝ 2 Φ θ) :
    ContDiffAt ℝ 1 (horizField Φ a) θ := by
  have hh : ContDiffAt ℝ 2 (scalarFun Φ a) θ := contDiffAt_scalarFun a hΦ
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (scalarFun Φ a)) θ :=
    hh.fderiv_right (m := 1) (by norm_num)
  let L : (E →L[ℝ] ℝ) →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp θ hfd

/-- `closedLoop2 Φ u v t θ = θ + t² • (-2 • S_θ⁻(u, v)) + o(t²)`. -/
theorem hasTaylor2At_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (u v : F) :
    HasTaylor2At (fun t => closedLoop2 Φ u v t θ) θ 0
      ((-4 : ℝ) • vertCouplingMinus Φ θ u v) := by
  have hc := hasTaylor2At_commLoop2 (contDiffAt_horizField u hΦ) (contDiffAt_horizField v hΦ)
  set H := horizProj Φ θ (lieBracket (horizField Φ u) (horizField Φ v) θ)
  set L := lieBracket (horizField Φ u) (horizField Φ v) θ
  have ht_tend : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  refine ⟨by simp [closedLoop2, hc.1], ?_, ?_⟩
  · have heq : (fun t : ℝ => t⁻¹ • (closedLoop2 Φ u v t θ - θ)) =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => t⁻¹ • (commLoop2 (horizField Φ u) (horizField Φ v) t θ - θ) - t • H) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [closedLoop2, H]
      rw [show commLoop2 (horizField Φ u) (horizField Φ v) t θ - t ^ 2 • H - θ =
          (commLoop2 (horizField Φ u) (horizField Φ v) t θ - θ) - t ^ 2 • H by abel]
      have ht_ne : t ≠ 0 := ht0
      rw [smul_sub, smul_smul, show t⁻¹ * t ^ 2 = t by field_simp [ht_ne]]
    refine Filter.Tendsto.congr' heq.symm ?_
    simpa only [zero_smul, sub_zero] using hc.2.1.sub (ht_tend.smul_const H)
  · have heq : (fun t : ℝ => (t ^ 2)⁻¹ • (closedLoop2 Φ u v t θ - θ - t • (0 : E)))
        =ᶠ[nhdsWithin 0 {0}ᶜ]
        (fun t => (t ^ 2)⁻¹ • (commLoop2 (horizField Φ u) (horizField Φ v) t θ - θ - t • (0 : E)) - H) := by
      filter_upwards [self_mem_nhdsWithin] with t ht0
      simp only [closedLoop2, smul_zero, sub_zero, H]
      rw [show commLoop2 (horizField Φ u) (horizField Φ v) t θ - t ^ 2 • H - θ =
          (commLoop2 (horizField Φ u) (horizField Φ v) t θ - θ) - t ^ 2 • H by abel]
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 ht0), one_smul]
    refine Filter.Tendsto.congr' heq.symm ?_
    have hlim := hc.2.2.sub_const H
    have hsub : L - H = -(2 : ℝ) • vertCouplingMinus Φ θ u v := by
      have : L - H = vertProj Φ θ L := by
        dsimp only [H, L, horizProj]
        abel
      rw [this]
      exact vertProj_lieBracket_horizField Φ θ u v
    have hval : (2⁻¹ : ℝ) • ((-4 : ℝ) • vertCouplingMinus Φ θ u v) =
        (2⁻¹ : ℝ) • ((2 : ℝ) • L) - H := by
      calc (2⁻¹ : ℝ) • ((-4 : ℝ) • vertCouplingMinus Φ θ u v)
          = -(2 : ℝ) • vertCouplingMinus Φ θ u v := by
              rw [smul_smul]; norm_num
        _ = L - H := hsub.symm
        _ = (2⁻¹ : ℝ) • ((2 : ℝ) • L) - H := by
              rw [smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]
    rw [hval]
    exact hlim

/-- **Function-space closure of `closedLoop2` to `o(t²)`**:
`t⁻² • (Φ(closedLoop2 Φ u v t θ) - Φ θ) → 0`. -/
theorem tendsto_output_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (u v : F) :
    Filter.Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • (Φ (closedLoop2 Φ u v t θ) - Φ θ))
      (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have h := (hasTaylor2At_closedLoop2 hΦ u v).tendsto_comp_fderiv
    (hΦ.differentiableAt (by norm_num))
  have hmem : vertCouplingMinus Φ θ u v ∈ vertSpace Φ θ :=
    (vertSpace Φ θ).smul_mem _
      ((vertSpace Φ θ).sub_mem
        (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ u v))
        (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ v u)))
  have hker : fderiv ℝ Φ θ (vertCouplingMinus Φ θ u v) = 0 := hmem
  simpa only [map_smul, hker, smul_zero] using h

/-- **C05 Main Loop Theorem (Proposition 2 — NTK Holonomy Shift Limit)**:
Along the function-space-closed 2nd-order control loop of area `δA = t²`,
`t⁻² * (K^{(2)}(closedLoop2 Φ u v t θ)(a, b) - K^{(2)}(θ)(a, b)) → -4 * ⟪S_θ⁺(a, b), S_θ⁻(u, v)⟫_ℝ`. -/
theorem tendsto_ntk2_closedLoop2
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ : E → F} {θ : E} (hΦ : ContDiffAt ℝ 2 Φ θ) (a b u v : F) :
    Filter.Tendsto
      (fun t : ℝ => (t ^ 2)⁻¹ * (ntk2 Φ (closedLoop2 Φ u v t θ) a b - ntk2 Φ θ a b))
      (nhdsWithin 0 {0}ᶜ)
      (nhds (-4 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v))) := by
  have h := (hasTaylor2At_closedLoop2 hΦ u v).tendsto_comp_fderiv
    (differentiableAt_ntk2 hΦ a b)
  have hmem : vertCouplingMinus Φ θ u v ∈ vertSpace Φ θ :=
    (vertSpace Φ θ).smul_mem _
      ((vertSpace Φ θ).sub_mem
        (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ u v))
        (vertProj_mem_vertSpace Φ θ (rawCoupling Φ θ v u)))
  have hval : -4 * inner ℝ (vertCouplingPlus Φ θ a b) (vertCouplingMinus Φ θ u v) =
      (2⁻¹ : ℝ) • fderiv ℝ (fun x => ntk2 Φ x a b) θ
        ((-4 : ℝ) • vertCouplingMinus Φ θ u v) := by
    rw [map_smul, fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ a b hmem,
      smul_eq_mul, smul_eq_mul,
      real_inner_comm (vertCouplingMinus Φ θ u v) (vertCouplingPlus Φ θ a b)]
    ring
  rw [hval]
  exact h

/-! ### Non-Zero Concrete Holonomy Witness on `ℝ³ → ℝ²` -/

/-- Simple quadratic map `Φ(x, y, z) = (x + y * z, y)` from `ℝ³` to `ℝ²` exhibiting strictly
non-zero holonomy shift `⟨S⁺, S⁻⟩ = 1/4`. -/
noncomputable def holonomyToy (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => match i with
    | 0 => θ 0 + θ 1 * θ 2
    | 1 => θ 1

/-- **Non-vacuous concrete witness** for C05 at `θ₀ = (0, 0, 0)`:
1. `Φ` is globally `C²`;
2. `S⁺(e₁, e₂) = (0, 0, 1/2) ≠ 0` and `S⁻(e₁, e₂) = (0, 0, 1/2) ≠ 0`;
3. `P_V[X_{e₁}, X_{e₂}](0) = (0, 0, -1) = -2 S⁻(e₁, e₂)`;
4. `⟪S⁺(e₁, e₂), S⁻(e₁, e₂)⟫ = 1/4` and the infinitesimal holonomy shift is `-δA`;
5. Even at finite amplitude `δA`, `K^{(2)}(0, 0, -δA)(e₁, e₂) - K^{(2)}(0, 0, 0)(e₁, e₂) = -δA`,
   matching the closed-loop limit `-1`. -/
theorem holonomy_shift_witness :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1
    let v₃ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
    (ContDiff ℝ 2 holonomyToy) ∧
    (vertCouplingPlus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃) ∧
    (vertCouplingMinus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃) ∧
    (vertProj holonomyToy 0 (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0) =
      -v₃) ∧
    (inner ℝ (vertCouplingPlus holonomyToy 0 e₁ e₂) (vertCouplingMinus holonomyToy 0 e₁ e₂) = 4⁻¹) ∧
    (∀ δA : ℝ,
      fderiv ℝ (fun x => ntk2 holonomyToy x e₁ e₂) 0
        (δA • vertProj holonomyToy 0
          (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0)) = -δA) ∧
    (∀ δA : ℝ, ntk2 holonomyToy ((-δA) • v₃) e₁ e₂ - ntk2 holonomyToy 0 e₁ e₂ = -δA) := by
  intro e₁ e₂ v₃
  let b₀ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
  let b₁ : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hf_eq : holonomyToy = fun x => (p0 x + p1 x * p2 x) • e₁ + p1 x • e₂ := by
    funext x; ext i; fin_cases i <;> simp [holonomyToy, p0, p1, p2, e₁, e₂]
  have hC2 : ContDiff ℝ 2 holonomyToy := by
    rw [hf_eq]
    exact ((p0.contDiff.add (p1.contDiff.mul p2.contDiff)).smul contDiff_const).add
      (p1.contDiff.smul contDiff_const)
  have hgrad1 : ∀ x, horizField holonomyToy e₁ x = b₀ + p2 x • b₁ + p1 x • v₃ := by
    intro x
    have hscal : scalarFun holonomyToy e₁ = fun y => p0 y + p1 y * p2 y := by
      funext y
      simp only [scalarFun, holonomyToy, e₁, p0, p1, p2, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hfd : HasFDerivAt (fun y => p0 y + p1 y * p2 y)
        (p0 + (p1 x • p2 + p2 x • p1)) x :=
      p0.hasFDerivAt.add (p1.hasFDerivAt.mul p2.hasFDerivAt)
    have hdiff := hC2.differentiable (by norm_num) x
    apply ext_inner_right ℝ
    intro w
    rw [inner_horizField_eq_inner_fderiv e₁ hdiff w, ← fderiv_scalarFun_apply e₁ hdiff w,
      hscal, hfd.fderiv]
    simp only [b₀, b₁, v₃, p0, p1, p2, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.inner_apply, PiLp.add_apply,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hgrad2 : ∀ x, horizField holonomyToy e₂ x = b₁ := by
    intro x
    have hscal : scalarFun holonomyToy e₂ = p1 := by
      funext y
      simp only [scalarFun, holonomyToy, e₂, p1, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Fin.sum_univ_two, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk]
      ring
    have hdiff := hC2.differentiable (by norm_num) x
    apply ext_inner_right ℝ
    intro w
    rw [inner_horizField_eq_inner_fderiv e₂ hdiff w, ← fderiv_scalarFun_apply e₂ hdiff w,
      hscal, p1.fderiv]
    simp only [b₁, p1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hv3_mem : v₃ ∈ vertSpace holonomyToy 0 := by
    change fderiv ℝ holonomyToy 0 v₃ = 0
    have hfd_f : HasFDerivAt holonomyToy
        ((p0 + (p1 0 • p2 + p2 0 • p1)).smulRight e₁ + p1.smulRight e₂) 0 := by
      rw [hf_eq]
      exact (p0.hasFDerivAt.add (p1.hasFDerivAt.mul p2.hasFDerivAt)).smul_const e₁ |>.add
        (p1.hasFDerivAt.smul_const e₂)
    rw [hfd_f.fderiv]
    ext i; fin_cases i <;> simp [p0, p1, p2, e₁, e₂, v₃]
  have hraw12 : rawCoupling holonomyToy 0 e₁ e₂ = v₃ := by
    unfold rawCoupling
    have hfun : horizField holonomyToy e₁ = fun y => b₀ + p2 y • b₁ + p1 y • v₃ := funext hgrad1
    rw [hfun]
    have hfd : HasFDerivAt (fun y => b₀ + p2 y • b₁ + p1 y • v₃)
        (p2.smulRight b₁ + p1.smulRight v₃) 0 :=
      ((hasFDerivAt_const b₀ 0).add (p2.hasFDerivAt.smul_const b₁)).add
        (p1.hasFDerivAt.smul_const v₃) |>.congr_fderiv (by simp)
    rw [hfd.fderiv, hgrad2 0]
    ext i; fin_cases i <;> simp [p1, p2, b₁, v₃]
  have hraw21 : rawCoupling holonomyToy 0 e₂ e₁ = 0 := by
    unfold rawCoupling
    have hfun : horizField holonomyToy e₂ = fun _ => b₁ := funext hgrad2
    rw [hfun, (hasFDerivAt_const b₁ 0).fderiv]
    simp
  have hS12 : vertCoupling holonomyToy 0 e₁ e₂ = v₃ := by
    rw [vertCoupling, hraw12, vertProj_eq_self holonomyToy 0 hv3_mem]
  have hS21 : vertCoupling holonomyToy 0 e₂ e₁ = 0 := by
    rw [vertCoupling, hraw21, vertProj, map_zero]
  have hSp : vertCouplingPlus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃ := by
    simp [vertCouplingPlus, hS12, hS21]
  have hSm : vertCouplingMinus holonomyToy 0 e₁ e₂ = (2⁻¹ : ℝ) • v₃ := by
    simp [vertCouplingMinus, hS12, hS21]
  have hPV : vertProj holonomyToy 0
      (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0) = -v₃ := by
    rw [vertProj_lieBracket_horizField, hSm, smul_smul]
    norm_num
  have hv3_norm : inner ℝ v₃ v₃ = 1 := by
    simp only [v₃, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
    norm_num
  have hpair : inner ℝ (vertCouplingPlus holonomyToy 0 e₁ e₂)
      (vertCouplingMinus holonomyToy 0 e₁ e₂) = 4⁻¹ := by
    rw [hSp, hSm, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv3_norm]
    norm_num
  have hinf : ∀ δA : ℝ,
      fderiv ℝ (fun x => ntk2 holonomyToy x e₁ e₂) 0
        (δA • vertProj holonomyToy 0
          (lieBracket (horizField holonomyToy e₁) (horizField holonomyToy e₂) 0)) = -δA := by
    intro δA
    rw [fderiv_ntk2_vertHolonomy hC2.contDiffAt δA e₁ e₂ e₁ e₂, hpair]
    ring
  have hntk_eval : ∀ x, ntk2 holonomyToy x e₁ e₂ = x 2 := by
    intro x
    unfold ntk2
    rw [hgrad1 x, hgrad2 x]
    simp only [b₀, b₁, v₃, p2, PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hfin : ∀ δA : ℝ,
      ntk2 holonomyToy ((-δA) • v₃) e₁ e₂ - ntk2 holonomyToy 0 e₁ e₂ = -δA := by
    intro δA
    rw [hntk_eval, hntk_eval]
    simp [v₃]
  exact ⟨hC2, hSp, hSm, hPV, hpair, hinf, hfin⟩

end TheoryLab.NNSubRiemannian
