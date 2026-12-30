import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O40SelfConsistentEpsRMSNormWD

/-!
# A39 (`A-3` | `A06 × A36 × O40`):
# Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Gradient-Vanishing Dichotomy & Curse of Depth

Advances `FRAMEWORK.md` **`A-3`** (*"open: nonlinear trained `tanh`/Transformer Pre-Norm vs.
Post-Norm trajectories with real `ε > 0` `RMSNorm`"*), directly reusing `E04` (`rmsNormEps`,
`rmsNormEpsLeakage`, `contDiff_rmsNormEps`) and `O40` (`rmsNormEpsDeriv`,
`rmsNormEps_fderiv_exact`, `rmsNormEps_fderiv_selfAdjoint`, `rmsNormEps_pullback_split`):

1. **Exact `RMSNorm_ε` Operator Norm & Two-Mode Spectrum**
   (`rmsNormEps_norm_sq_eq`, `rmsNormEpsDeriv_norm_le`, `rmsNormEpsDerivCLM_opNorm_le`,
   `rmsNormEpsDeriv_radial_and_perp`, `hasFDerivAt_rmsNormEps`):
   - `‖rn v‖² = d ‖v‖² / (‖v‖² + dε) < d` for ALL `v : E` (incl. `v = 0`);
   - Sharp operator-norm bound `‖D(rn)(v)‖_op ≤ √d / √(‖v‖² + dε)` for ALL `v : E`;
   - Exact radial eigenvalue `μ_rad = (dε / (‖v‖² + dε)) * μ_perp` strictly below tangential
     eigenvalue `μ_perp = √d / √(‖v‖² + dε)` whenever `v ≠ 0`.

2. **Post-Norm `RMSNorm_ε` Forward Invariant & Exact Zero-Branch Radial Collapse**
   (`postNormEps_forward_invariant`, `postNormEps_zero_branch_exact`):
   - Whenever `‖x₀‖² ≥ (1 - ε) d`, `⟨x_ℓ, F_ℓ x_ℓ⟩ ≥ 0`, and `‖F_ℓ x_ℓ‖² ≥ b² d`, every layer
     satisfies `(1 - ε) d ≤ ‖x_ℓ‖² < d` and `‖x_ℓ + α • F_ℓ x_ℓ‖² + dε ≥ (1 + α² b²) d`!
   - Even with `F_ℓ ≡ 0` (zero residual branches) and `u₀ = 1`, exact geometric series
     `1 / u_L = ∑_{k=0}^L ε^k`: for `0 < ε < 1`, tangential product stays `≥ √(1 - ε)` while the
     radial derivative product collapses exponentially as `≤ ε^L → 0`; for `ε ≥ 1`, signal `u_L → 0`.

3. **Post-Norm Exponential Jacobian & Early-Layer Parameter-Gradient Vanishing**
   (`hasFDerivAt_postNormEpsState`, `postNormEps_jacobian_exp_vanishing`,
   `postNormEps_param_grad_vanishing`):
   - Exact `HasFDerivAt` chain rule for `postNormEpsState`;
   - Both forward and adjoint Jacobians obey
     `‖J_{ℓ→L}^{post}‖_op ≤ ((1 + α L_F) / √(1 + α² b²))^{L - ℓ}`, giving exponential decay whenever
     `1 + α L_F < √(1 + α² b²)`;
   - Direct early-vs-late parameter-gradient vanishing bound on `⟨g_L, x_L(θ_ℓ)⟩` for arbitrary
     differentiable parameterized blocks `F_ℓ(θ_ℓ, x)`.

4. **Pre-Norm `RMSNorm_ε` Forward Growth, `1/√ℓ` Curse of Depth & `α = 1/L` Uniform Conditioning**
   (`preNormEps_forward_growth_and_damping`, `hasFDerivAt_preNormEpsState`,
   `preNormEps_jacobian_two_sided_bounds`, `preNormEps_inv_depth_uniform_conditioning`):
   - Linear upper bound `‖h_ℓ‖ ≤ ‖x₀‖ + ℓ α B √d` and exact Pythagorean growth
     `‖x₀‖² + ℓ α² b² d ≤ ‖h_ℓ‖² ≤ ‖x₀‖² + ℓ α² B² d` under orthogonal branches;
   - Exact `1/√(u₀ + ℓ α² b² + ε)` `RMSNorm_ε` Jacobian damping (`Θ(1/√ℓ)` for `α = 1`);
   - Two-sided forward AND adjoint Jacobian conditioning `∏ (1 - γ_k) ≤ ‖J_{ℓ→L}^{pre} v‖/‖v‖ ≤ ∏ (1 + γ_k)`;
   - For `α = 1/L` and `γ = L_F / √(c₀ + ε) < 1`, uniform-in-depth `[1 - γ, e^γ]` conditioning
     across ALL `L ≥ 1` and ALL `0 ≤ ℓ ≤ L` (plus `[(1-γ)/e^γ, e^γ/(1-γ)]` adjoint balance).

5. **Concrete Nonlinear Separations & Quantitative Witness**
   (`preNormEps_unscaled_skew_damping`, `tanhShift_post_vs_pre_dichotomy`,
   `a39_pre_post_rmsnorm_witness`):
   - Unscaled `α = 1` skew-orthogonal Pre-Norm on `ℝ²`: `u_ℓ ≥ 1 + ℓ / (1 + ε)` and
     `‖D(rn)(h_ℓ)‖_op ≤ 1 / √(1 + ℓ / (1 + ε) + ε)` for ALL `ℓ`;
   - Genuine nonlinear `F(z) = (1, 1) + (1/8) • tanhVec z` on `ℝ²` (`ε = 1/4`, `x₀ = (1, 1)`):
     Post-Norm (`α = 1`) decays as `(4/5)^L → 0` while Pre-Norm (`α = 1/L`) stays uniformly inside
     `[7/8, e^{1/8}] ⊆ [7/8, 6/5]` for ALL `L ≥ 1` and ALL `0 ≤ ℓ ≤ L`!
-/

open scoped BigOperators
open Real Filter Topology
open TheoryLab.NNSubRiemannian TheoryLab.NNSubRiemannian.O40

namespace TheoryLab.NNSubRiemannian.A39PrePostNorm

/-! ### 1. Exact `RMSNorm_ε` Operator Norm & Two-Mode Spectrum -/

/-- Exact squared norm identity and strict upper bound `‖RMSNorm_ε(v)‖² < d`. -/
theorem rmsNormEps_norm_sq_eq {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEps ε v‖ ^ 2 = ((d : ℝ) * ‖v‖ ^ 2) / (‖v‖ ^ 2 + (d : ℝ) * ε) ∧
    ‖rmsNormEps ε v‖ ^ 2 < (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_pos : 0 < ‖v‖ ^ 2 + (d : ℝ) * ε := by positivity
  have heq : ‖rmsNormEps ε v‖ ^ 2 = ((d : ℝ) * ‖v‖ ^ 2) / (‖v‖ ^ 2 + (d : ℝ) * ε) := by
    unfold rmsNormEps
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), mul_pow, div_pow,
      Real.sq_sqrt hd_pos.le, Real.sq_sqrt hs_pos.le]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, div_lt_iff₀ hs_pos]
  have hd_eps : 0 < (d : ℝ) * ((d : ℝ) * ε) := mul_pos hd_pos (mul_pos hd_pos hε)
  linarith

/-- Continuous linear map packaging `O40.rmsNormEpsDeriv ε v`. -/
noncomputable def rmsNormEpsDerivCLM {d : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  let s := inner ℝ v v + (d : ℝ) * ε
  (Real.sqrt (d : ℝ) / Real.sqrt s) •
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - (s⁻¹ • innerSL ℝ v).smulRight v)

@[simp]
lemma rmsNormEpsDerivCLM_apply {d : ℕ} (ε : ℝ) (v h : EuclideanSpace ℝ (Fin d)) :
    rmsNormEpsDerivCLM ε v h = rmsNormEpsDeriv ε v h := by
  unfold rmsNormEpsDerivCLM rmsNormEpsDeriv
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul, inv_mul_eq_div]

/-- Sharp Fréchet derivative of `rmsNormEps ε` bundled as `HasFDerivAt` (including `v = 0`). -/
theorem hasFDerivAt_rmsNormEps {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rmsNormEps (d := d) ε) (rmsNormEpsDerivCLM ε v) v := by
  have hdiff : DifferentiableAt ℝ (rmsNormEps (d := d) ε) v :=
    (contDiff_rmsNormEps hd hε).contDiffAt.differentiableAt (by norm_num)
  have hf : fderiv ℝ (rmsNormEps (d := d) ε) v = rmsNormEpsDerivCLM ε v := by
    ext h
    rw [rmsNormEps_fderiv_exact hd hε v h, rmsNormEpsDerivCLM_apply]
  rw [← hf]
  exact hdiff.hasFDerivAt

/-- Universal sharp norm bound `‖D(RMSNorm_ε)(v)[h]‖ ≤ (√d / √(‖v‖² + dε)) ‖h‖` (incl. `v = 0`). -/
theorem rmsNormEpsDeriv_norm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v h : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDeriv ε v h‖ ≤ (Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε)) * ‖h‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set s := ‖v‖ ^ 2 + (d : ℝ) * ε
  have hs_pos : 0 < s := by positivity
  have hsq : ‖rmsNormEpsDeriv ε v h‖ ^ 2 ≤ ((Real.sqrt (d : ℝ) / Real.sqrt s) * ‖h‖) ^ 2 := by
    by_cases hv : v = 0
    · subst hv
      have hs0 : s = (d : ℝ) * ε := by simp [s]
      unfold rmsNormEpsDeriv
      simp only [inner_zero_left, zero_add, zero_div, zero_smul, sub_zero,
        norm_smul, Real.norm_eq_abs, hs0]
      rw [abs_of_nonneg (by positivity)]
    · have hsplit := (rmsNormEps_pullback_split hd hε hv h).2.1
      set vHat := ‖v‖⁻¹ • v
      set a := inner ℝ vHat h
      set hPerp := h - a • vHat
      set α := rmsNormEpsLeakage ε v
      have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hvHat_inner : inner ℝ vHat vHat = 1 := by
        dsimp only [vHat]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp [hr_pos.ne']
      have hperp_sq : ‖hPerp‖ ^ 2 = ‖h‖ ^ 2 - a ^ 2 := by
        rw [← real_inner_self_eq_norm_sq hPerp]
        dsimp only [hPerp]
        have hc : inner ℝ h vHat = a := real_inner_comm _ _
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, hvHat_inner, hc, real_inner_self_eq_norm_sq]
        have ha_eq : inner ℝ vHat h = a := rfl
        rw [ha_eq]; ring
      have hα_le : α ^ 2 ≤ 1 := by
        dsimp only [α, rmsNormEpsLeakage]
        rw [real_inner_self_eq_norm_sq]
        have h0 : 0 ≤ (d : ℝ) * ε / s := by positivity
        have h1 : (d : ℝ) * ε / s ≤ 1 := by
          rw [div_le_one hs_pos]; dsimp only [s]; nlinarith [sq_nonneg ‖v‖]
        nlinarith
      calc ‖rmsNormEpsDeriv ε v h‖ ^ 2
          = ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + α ^ 2 * a ^ 2) := hsplit
        _ ≤ ((d : ℝ) / s) * (‖hPerp‖ ^ 2 + 1 * a ^ 2) := by
              gcongr
        _ = ((d : ℝ) / s) * ‖h‖ ^ 2 := by rw [hperp_sq]; ring
        _ = ((Real.sqrt (d : ℝ) / Real.sqrt s) * ‖h‖) ^ 2 := by
              rw [mul_pow, div_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt hs_pos.le]
  have hrhs_nn : 0 ≤ (Real.sqrt (d : ℝ) / Real.sqrt s) * ‖h‖ := by positivity
  nlinarith [norm_nonneg (rmsNormEpsDeriv ε v h)]

/-- Operator-norm bound on `rmsNormEpsDerivCLM ε v` for ALL `v : E`. -/
theorem rmsNormEpsDerivCLM_opNorm_le {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖rmsNormEpsDerivCLM ε v‖ ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [rmsNormEpsDerivCLM_apply]
  exact rmsNormEpsDeriv_norm_le hd hε v h

/-- Exact two-mode spectrum of `D(RMSNorm_ε)(v)`: radial eigenvalue `μ_rad = α_ε μ_perp` vs.
tangential eigenvalue `μ_perp = √d / √(‖v‖² + dε)`, with strict gap `μ_rad < μ_perp` for `v ≠ 0`. -/
theorem rmsNormEpsDeriv_radial_and_perp {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (v : EuclideanSpace ℝ (Fin d)) :
    let s := ‖v‖ ^ 2 + (d : ℝ) * ε
    let μPerp := Real.sqrt (d : ℝ) / Real.sqrt s
    let μRad := rmsNormEpsLeakage ε v * μPerp
    (rmsNormEpsDeriv ε v v = μRad • v) ∧
    (∀ h : EuclideanSpace ℝ (Fin d), inner ℝ v h = 0 → rmsNormEpsDeriv ε v h = μPerp • h) ∧
    (v ≠ 0 → 0 < μRad ∧ μRad < μPerp) := by
  intro s μPerp μRad
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hs_pos : 0 < s := by positivity
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  refine ⟨?_, ?_, ?_⟩
  · unfold rmsNormEpsDeriv
    dsimp only [μRad, μPerp, rmsNormEpsLeakage, s]
    rw [hvv]
    have h1 : v - (‖v‖ ^ 2 / (‖v‖ ^ 2 + (d : ℝ) * ε)) • v =
        ((d : ℝ) * ε / (‖v‖ ^ 2 + (d : ℝ) * ε)) • v := by
      have : (1 - ‖v‖ ^ 2 / (‖v‖ ^ 2 + (d : ℝ) * ε)) =
          (d : ℝ) * ε / (‖v‖ ^ 2 + (d : ℝ) * ε) := by
        field_simp [hs_pos.ne']; ring
      rw [← this, sub_smul, one_smul]
    rw [h1, smul_smul]; ring_nf
  · intro h hvh
    unfold rmsNormEpsDeriv
    dsimp only [μPerp, s]
    rw [hvv, hvh, zero_div, zero_smul, sub_zero]
  · intro hv
    have hμp : 0 < μPerp := by positivity
    have hα_pos : 0 < rmsNormEpsLeakage ε v := by
      unfold rmsNormEpsLeakage; rw [hvv]; positivity
    have hα_lt : rmsNormEpsLeakage ε v < 1 := by
      unfold rmsNormEpsLeakage; rw [hvv, div_lt_one hs_pos]
      have : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      linarith
    exact ⟨mul_pos hα_pos hμp, by nlinarith⟩

/-- Exact self-adjointness of `rmsNormEpsDerivCLM`: its Hilbert-space adjoint equals itself. -/
lemma rmsNormEpsDerivCLM_adjoint {d : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousLinearMap.adjoint (rmsNormEpsDerivCLM ε v) = rmsNormEpsDerivCLM ε v := by
  apply ContinuousLinearMap.ext; intro h₁
  refine ext_inner_right ℝ fun h₂ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, rmsNormEpsDerivCLM_apply,
    rmsNormEpsDerivCLM_apply, rmsNormEps_fderiv_selfAdjoint]

/-! ### 2. Post-Norm `RMSNorm_ε` Forward Invariant & Zero-Branch Radial Collapse -/

/-- `L`-layer Post-Norm `RMSNorm_ε` forward pass: `x_{ℓ+1} = rn(x_ℓ + α • F_ℓ x_ℓ)`. -/
noncomputable def postNormEpsState {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | ℓ + 1 =>
      let x := postNormEpsState ε α F x₀ ℓ
      rmsNormEps ε (x + α • F ℓ x)

/-- `L`-layer Pre-Norm `RMSNorm_ε` forward pass: `h_{ℓ+1} = h_ℓ + α • F_ℓ (rn h_ℓ)`. -/
noncomputable def preNormEpsState {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | ℓ + 1 =>
      let h := preNormEpsState ε α F x₀ ℓ
      h + α • F ℓ (rmsNormEps ε h)

/-- **Post-Norm Forward Invariant & Contraction Denominator Bound**:
For ALL `d > 0, ε > 0, α ≥ 0, b ≥ 0`, if `‖x₀‖² ≥ (1 - ε) d` and every branch satisfies
`⟨x_ℓ, F_ℓ x_ℓ⟩ ≥ 0` and `‖F_ℓ x_ℓ‖² ≥ b² d`, then for ALL `ℓ : ℕ`:
1. `(1 - ε) d ≤ ‖x_ℓ‖²` (and `‖x_ℓ‖² < d` for all `ℓ ≥ 1`);
2. `‖x_ℓ + α • F_ℓ x_ℓ‖² + dε ≥ (1 + α² b²) d`. -/
theorem postNormEps_forward_invariant {d : ℕ} {ε α b : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hx₀ : (1 - ε) * (d : ℝ) ≤ ‖x₀‖ ^ 2)
    (halign : ∀ ℓ, 0 ≤ inner ℝ (postNormEpsState ε α F x₀ ℓ)
      (F ℓ (postNormEpsState ε α F x₀ ℓ)))
    (hα : 0 ≤ α)
    (hnorm : ∀ ℓ, b ^ 2 * (d : ℝ) ≤ ‖F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2) :
    ∀ ℓ : ℕ,
      (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
      (1 ≤ ℓ → ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 < (d : ℝ)) ∧
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2 +
          (d : ℝ) * ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hden_of : ∀ ℓ, (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 →
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)‖ ^ 2 +
          (d : ℝ) * ε := by
    intro ℓ hlo
    set x := postNormEpsState ε α F x₀ ℓ
    set y := F ℓ x
    have hpyth : ‖x + α • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * α * inner ℝ x y + α ^ 2 * ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (x + α • y)]
      have hc : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hc, real_inner_self_eq_norm_sq]
      ring
    have ha : 0 ≤ inner ℝ x y := halign ℓ
    have hn : b ^ 2 * (d : ℝ) ≤ ‖y‖ ^ 2 := hnorm ℓ
    nlinarith [sq_nonneg α]
  have hlo_all : ∀ ℓ, (1 - ε) * (d : ℝ) ≤ ‖postNormEpsState ε α F x₀ ℓ‖ ^ 2 := by
    intro ℓ
    induction ℓ with
    | zero => exact hx₀
    | succ ℓ ih =>
        set y := postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)
        have hden : (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤ ‖y‖ ^ 2 + (d : ℝ) * ε := hden_of ℓ ih
        have hs_pos : 0 < ‖y‖ ^ 2 + (d : ℝ) * ε := by positivity
        have hstep := (rmsNormEps_norm_sq_eq hd hε y).1
        change (1 - ε) * (d : ℝ) ≤ ‖rmsNormEps ε y‖ ^ 2
        rw [hstep, le_div_iff₀ hs_pos]
        have hgap : (1 - ε) * (‖y‖ ^ 2 + (d : ℝ) * ε) ≤ ‖y‖ ^ 2 := by
          have : ‖y‖ ^ 2 - (1 - ε) * (‖y‖ ^ 2 + (d : ℝ) * ε) =
              ε * (‖y‖ ^ 2 + (d : ℝ) * ε - (d : ℝ)) := by ring
          have h1 : (d : ℝ) ≤ ‖y‖ ^ 2 + (d : ℝ) * ε := by nlinarith [sq_nonneg (α * b)]
          nlinarith
        nlinarith
  intro ℓ
  refine ⟨hlo_all ℓ, ?_, hden_of ℓ (hlo_all ℓ)⟩
  intro hℓ1
  cases ℓ with
  | zero => omega
  | succ k =>
      exact (rmsNormEps_norm_sq_eq hd hε _).2

/-- **Exact Post-Norm Zero-Branch Behavior (`F_ℓ ≡ 0`, `u₀ = 1`)**:
With zero residual branches, `u_ℓ = ‖x_ℓ‖² / d` obeys the exact geometric series
`1 / u_L = ∑_{k=0}^L ε^k`:
- `0 < ε < 1`: `u_L = (1 - ε) / (1 - ε^{L+1}) > 1 - ε` (tangential signal survives), yet the
  radial derivative eigenvalue product `∏_{k=0}^{L-1} μ_rad(x_k)` is `≤ ε^L → 0`!
- `ε = 1`: `u_L = 1 / (L + 1) → 0`.
- `ε > 1`: `u_L ≤ ε^{-L} → 0` (complete forward collapse). -/
theorem postNormEps_zero_branch_exact {d : ℕ} {ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hx₀ : ‖x₀‖ ^ 2 = (d : ℝ)) :
    let F0 : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ => 0
    let u : ℕ → ℝ := fun ℓ => ‖postNormEpsState ε 1 F0 x₀ ℓ‖ ^ 2 / (d : ℝ)
    (∀ L : ℕ, 0 < u L ∧ (u L)⁻¹ = ∑ k ∈ Finset.range (L + 1), ε ^ k) ∧
    (ε < 1 → ∀ L : ℕ,
      u L = (1 - ε) / (1 - ε ^ (L + 1)) ∧
      ∏ k ∈ Finset.range L,
        (rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
          (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε))) ≤
        ε ^ L) ∧
    (ε = 1 → ∀ L : ℕ, u L = 1 / ((L : ℝ) + 1)) ∧
    (1 < ε → ∀ L : ℕ, u L ≤ (ε⁻¹) ^ L) := by
  intro F0 u
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrec : ∀ L : ℕ, 0 < u L ∧ (u L)⁻¹ = ∑ k ∈ Finset.range (L + 1), ε ^ k := by
    intro L
    induction L with
    | zero =>
        have hu0 : u 0 = 1 := by simp [u, postNormEpsState, hx₀, hd_pos.ne']
        rw [hu0]; simp
    | succ L ih =>
        have hstep_sq : ‖postNormEpsState ε 1 F0 x₀ (L + 1)‖ ^ 2 =
            ((d : ℝ) * ‖postNormEpsState ε 1 F0 x₀ L‖ ^ 2) /
              (‖postNormEpsState ε 1 F0 x₀ L‖ ^ 2 + (d : ℝ) * ε) := by
          change ‖rmsNormEps ε (postNormEpsState ε 1 F0 x₀ L + (1 : ℝ) • 0)‖ ^ 2 = _
          simp only [smul_zero, add_zero]
          exact (rmsNormEps_norm_sq_eq hd hε _).1
        have huL_eq : ‖postNormEpsState ε 1 F0 x₀ L‖ ^ 2 = (d : ℝ) * u L := by
          dsimp only [u]; field_simp [hd_pos.ne']
        have hden_pos : 0 < u L + ε := by linarith [ih.1]
        have hstep_u : u (L + 1) = u L / (u L + ε) := by
          have : u (L + 1) = ‖postNormEpsState ε 1 F0 x₀ (L + 1)‖ ^ 2 / (d : ℝ) := rfl
          rw [this, hstep_sq, huL_eq]
          field_simp [hd_pos.ne', hden_pos.ne']
        have hu_pos : 0 < u (L + 1) := by rw [hstep_u]; exact div_pos ih.1 hden_pos
        refine ⟨hu_pos, ?_⟩
        have hinv_step : (u (L + 1))⁻¹ = 1 + ε * (u L)⁻¹ := by
          rw [hstep_u]; field_simp [ih.1.ne', hden_pos.ne']
        rw [hinv_step, ih.2, Finset.sum_range_succ' (fun k => ε ^ k) (L + 1), pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
  refine ⟨hrec, ?_, ?_, ?_⟩
  · intro hε1 L
    have hgeom : ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), ε ^ k) = (1 - ε ^ (m + 1)) / (1 - ε) := by
      intro m
      have h := geom_sum_mul ε (m + 1)
      have hne : 1 - ε ≠ 0 := by linarith
      have h1 : (∑ k ∈ Finset.range (m + 1), ε ^ k) * (1 - ε) = 1 - ε ^ (m + 1) := by linarith
      rw [eq_div_iff hne]; exact h1
    have hu_eq : u L = (1 - ε) / (1 - ε ^ (L + 1)) := by
      have hinv := (hrec L).2
      rw [hgeom L] at hinv
      rw [show u L = ((u L)⁻¹)⁻¹ from (inv_inv _).symm, hinv, inv_div]
    refine ⟨hu_eq, ?_⟩
    have hterm : ∀ k : ℕ,
        rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
          (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε)) ≤
        ε := by
      intro k
      have hk_pos : 0 < u k := (hrec k).1
      have hsum_ge : ∑ j ∈ Finset.range (k + 1), ε ^ j ≤ (1 - ε)⁻¹ := by
        rw [hgeom k]
        have : 0 ≤ ε ^ (k + 1) := pow_nonneg hε.le _
        rw [div_le_iff₀ (by linarith : 0 < 1 - ε)]
        have hne : 1 - ε ≠ 0 := by linarith
        field_simp [hne]; linarith
      have huk_ge : 1 - ε ≤ u k := by
        have hinv_le : (u k)⁻¹ ≤ (1 - ε)⁻¹ := by rw [(hrec k).2]; exact hsum_ge
        exact (inv_le_inv₀ hk_pos (by linarith)).mp hinv_le
      have hden_ge : (d : ℝ) ≤ ‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε := by
        have : ‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 = (d : ℝ) * u k := by
          dsimp only [u]; field_simp [hd_pos.ne']
        nlinarith
      have hden_pos : 0 < ‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε := by positivity
      unfold rmsNormEpsLeakage
      rw [real_inner_self_eq_norm_sq]
      have hα_le : (d : ℝ) * ε / (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε) ≤ ε := by
        rw [div_le_iff₀ hden_pos]; nlinarith
      have hμ_le : Real.sqrt (d : ℝ) /
          Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr hden_pos)]
        exact Real.sqrt_le_sqrt hden_ge
      calc (d : ℝ) * ε / (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε) *
              (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε))
          ≤ ε * 1 := mul_le_mul hα_le hμ_le (by positivity) hε.le
        _ = ε := mul_one ε
    calc ∏ k ∈ Finset.range L,
            (rmsNormEpsLeakage ε (postNormEpsState ε 1 F0 x₀ k) *
              (Real.sqrt (d : ℝ) / Real.sqrt (‖postNormEpsState ε 1 F0 x₀ k‖ ^ 2 + (d : ℝ) * ε)))
        ≤ ∏ _k ∈ Finset.range L, ε := by
            refine Finset.prod_le_prod (fun k _ => ?_) (fun k _ => hterm k)
            unfold rmsNormEpsLeakage; rw [real_inner_self_eq_norm_sq]; positivity
      _ = ε ^ L := by simp
  · intro hε1 L
    subst hε1
    have hinv := (hrec L).2
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at hinv
    rw [show u L = ((u L)⁻¹)⁻¹ from (inv_inv _).symm, hinv, one_div]
  · intro hε1 L
    have hinv_ge : ε ^ L ≤ (u L)⁻¹ := by
      rw [(hrec L).2]
      exact Finset.single_le_sum (fun k _ => pow_nonneg hε.le k)
        (Finset.mem_range.mpr (Nat.lt_succ_self L))
    rw [show (ε⁻¹) ^ L = (ε ^ L)⁻¹ from by rw [inv_pow]]
    have h := (inv_le_inv₀ (inv_pos.mpr (hrec L).1) (pow_pos hε L)).mpr hinv_ge
    rwa [inv_inv] at h

/-! ### 3. Post-Norm Exact Chain Rule, Jacobian Decay & Early-Layer Gradient Vanishing -/

/-- Exact `L`-layer Post-Norm forward Jacobian from layer `ℓ` to layer `ℓ + n` evaluated at `x`. -/
noncomputable def postNormEpsJac {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ℓ : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  | 0, _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  | n + 1, x =>
      let y := x + α • F ℓ x
      let step := (rmsNormEpsDerivCLM ε y).comp
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • DF ℓ x)
      (postNormEpsJac ε α F DF (ℓ + 1) n (rmsNormEps ε y)).comp step

/-- `L`-layer Post-Norm map starting from layer `ℓ` for `n` layers. -/
noncomputable def postNormEpsFlow {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℓ : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, x => x
  | n + 1, x => postNormEpsFlow ε α F (ℓ + 1) n (rmsNormEps ε (x + α • F ℓ x))

lemma postNormEpsFlow_zero_eq_state {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ L ℓ : ℕ, postNormEpsFlow ε α F ℓ L (postNormEpsState ε α F x₀ ℓ) =
      postNormEpsState ε α F x₀ (ℓ + L) := by
  intro L
  induction L with
  | zero => intro ℓ; simp [postNormEpsFlow]
  | succ L ih =>
      intro ℓ
      simp only [postNormEpsFlow]
      have h1 : rmsNormEps ε (postNormEpsState ε α F x₀ ℓ + α • F ℓ (postNormEpsState ε α F x₀ ℓ)) =
          postNormEpsState ε α F x₀ (ℓ + 1) := rfl
      rw [h1, ih (ℓ + 1), show ℓ + 1 + L = ℓ + (L + 1) by omega]

/-- Exact `HasFDerivAt` chain rule for `postNormEpsFlow`. -/
theorem hasFDerivAt_postNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (postNormEpsFlow ε α F ℓ n) (postNormEpsJac ε α F DF ℓ n x) x := by
  intro n
  induction n with
  | zero =>
      intro ℓ x
      simpa [postNormEpsFlow, postNormEpsJac] using hasFDerivAt_id x
  | succ n ih =>
      intro ℓ x
      have hres : HasFDerivAt (fun z => z + α • F ℓ z)
          (ContinuousLinearMap.id ℝ _ + α • DF ℓ x) x :=
        (hasFDerivAt_id x).add ((hDF ℓ x).const_smul α)
      have hstep := (hasFDerivAt_rmsNormEps hd hε (x + α • F ℓ x)).comp x hres
      exact (ih (ℓ + 1) (rmsNormEps ε (x + α • F ℓ x))).comp x hstep

/-- **Post-Norm Exponential Jacobian Vanishing (Forward & Adjoint)**:
If every pre-norm state `y_k = x_k + α • F_k x_k` along layers `ℓ ≤ k < ℓ + n` satisfies
`‖y_k‖² + dε ≥ (1 + α² b²) d` and `‖DF_k x_k‖_op ≤ L_F`, then both `J` and `J†` satisfy
`‖J‖_op ≤ ((1 + α L_F) / √(1 + α² b²))^n`. -/
theorem postNormEps_jacobian_exp_vanishing {d : ℕ} {ε α b L_F : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k < n,
        (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
          ‖postNormEpsFlow ε α F ℓ k x + α • F (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ^ 2 +
            (d : ℝ) * ε) →
      (∀ k < n, ‖DF (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ≤ L_F) →
      let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
      ‖postNormEpsJac ε α F DF ℓ n x‖ ≤ q ^ n ∧
      ‖ContinuousLinearMap.adjoint (postNormEpsJac ε α F DF ℓ n x)‖ ≤ q ^ n := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hq_nn : 0 ≤ (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2) := by positivity
  have hmain : ∀ (n ℓ : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      (∀ k < n,
        (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
          ‖postNormEpsFlow ε α F ℓ k x + α • F (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ^ 2 +
            (d : ℝ) * ε) →
      (∀ k < n, ‖DF (ℓ + k) (postNormEpsFlow ε α F ℓ k x)‖ ≤ L_F) →
      ‖postNormEpsJac ε α F DF ℓ n x‖ ≤ ((1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)) ^ n := by
    intro n
    induction n with
    | zero =>
        intro ℓ x _ _
        simp only [postNormEpsJac, pow_zero]
        exact ContinuousLinearMap.norm_id_le
    | succ n ih =>
        intro ℓ x hden hlip
        set y := x + α • F ℓ x
        set x1 := rmsNormEps ε y
        have hden0 : (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤ ‖y‖ ^ 2 + (d : ℝ) * ε := by
          simpa [postNormEpsFlow, y] using hden 0 (Nat.zero_lt_succ n)
        have hlip0 : ‖DF ℓ x‖ ≤ L_F := by
          simpa [postNormEpsFlow] using hlip 0 (Nat.zero_lt_succ n)
        have hflow_shift : ∀ k, postNormEpsFlow ε α F (ℓ + 1) k x1 =
            postNormEpsFlow ε α F ℓ (k + 1) x := fun _ => rfl
        have hih := ih (ℓ + 1) x1
          (fun k hk => by
            have := hden (k + 1) (Nat.succ_lt_succ hk)
            rw [hflow_shift, show (ℓ + 1) + k = ℓ + (k + 1) by omega]; exact this)
          (fun k hk => by
            have := hlip (k + 1) (Nat.succ_lt_succ hk)
            rw [hflow_shift, show (ℓ + 1) + k = ℓ + (k + 1) by omega]; exact this)
        have hnorm_rn : ‖rmsNormEpsDerivCLM ε y‖ ≤ 1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
          calc ‖rmsNormEpsDerivCLM ε y‖
              ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖y‖ ^ 2 + (d : ℝ) * ε) :=
                  rmsNormEpsDerivCLM_opNorm_le hd hε y
            _ ≤ Real.sqrt (d : ℝ) / Real.sqrt ((1 + α ^ 2 * b ^ 2) * (d : ℝ)) := by
                  have : 0 < Real.sqrt ((1 + α ^ 2 * b ^ 2) * (d : ℝ)) := by positivity
                  exact div_le_div_of_nonneg_left (by positivity) this (Real.sqrt_le_sqrt hden0)
            _ = 1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
                  rw [Real.sqrt_mul (by positivity) (d : ℝ)]
                  field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
                    (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + α ^ 2 * b ^ 2)).ne']
        have hnorm_res : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • DF ℓ x‖ ≤
            1 + α * L_F := by
          calc ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • DF ℓ x‖
              ≤ ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ + ‖α • DF ℓ x‖ :=
                  norm_add_le _ _
            _ ≤ 1 + α * L_F := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
                  have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ)
                    (E := EuclideanSpace ℝ (Fin d))
                  nlinarith
        have hstep_le : ‖(rmsNormEpsDerivCLM ε y).comp
            (ContinuousLinearMap.id ℝ _ + α • DF ℓ x)‖ ≤
            (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
          calc ‖(rmsNormEpsDerivCLM ε y).comp (ContinuousLinearMap.id ℝ _ + α • DF ℓ x)‖
              ≤ ‖rmsNormEpsDerivCLM ε y‖ *
                  ‖ContinuousLinearMap.id ℝ _ + α • DF ℓ x‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * (1 + α * L_F) :=
                  mul_le_mul hnorm_rn hnorm_res (norm_nonneg _) (by positivity)
            _ = (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2) := by ring
        change ‖(postNormEpsJac ε α F DF (ℓ + 1) n x1).comp
          ((rmsNormEpsDerivCLM ε y).comp (ContinuousLinearMap.id ℝ _ + α • DF ℓ x))‖ ≤ _
        calc ‖(postNormEpsJac ε α F DF (ℓ + 1) n x1).comp
                ((rmsNormEpsDerivCLM ε y).comp (ContinuousLinearMap.id ℝ _ + α • DF ℓ x))‖
            ≤ ‖postNormEpsJac ε α F DF (ℓ + 1) n x1‖ *
                ‖(rmsNormEpsDerivCLM ε y).comp (ContinuousLinearMap.id ℝ _ + α • DF ℓ x)‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ((1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)) ^ n *
                ((1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)) :=
                mul_le_mul hih hstep_le (norm_nonneg _) (pow_nonneg hq_nn n)
          _ = ((1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)) ^ (n + 1) := (pow_succ _ n).symm
  intro n ℓ x hden hlip
  have h1 := hmain n ℓ x hden hlip
  refine ⟨h1, ?_⟩
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact h1

/-- **Post-Norm Early-vs-Late Parameter-Gradient Vanishing**:
For a layer `ℓ < L` with output objective `φ(δ) = ⟨g_L, postNormEpsFlow (ℓ+1) (L-ℓ-1) (rn(x_ℓ + α • (F_ℓ x_ℓ + δ)))⟩`,
the gradient norm w.r.t. the layer-`ℓ` branch output `δ` (and hence any parameterized update `θ_ℓ`
with `‖D_θ F_ℓ‖_op ≤ M_ℓ`) decays exponentially with depth-from-top `L - 1 - ℓ` as
`((1 + α L_F) / √(1 + α² b²))^{L - 1 - ℓ}`! -/
theorem postNormEps_param_grad_vanishing {d : ℕ} {ε α b L_F : ℝ} {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k x, HasFDerivAt (F k) (DF k x) x)
    (x₀ gL : EuclideanSpace ℝ (Fin d)) (ℓ L : ℕ) (hℓL : ℓ < L)
    (Bℓ : P → EuclideanSpace ℝ (Fin d)) (DBℓ : P →L[ℝ] EuclideanSpace ℝ (Fin d)) (θ₀ : P)
    (hB : HasFDerivAt Bℓ DBℓ θ₀)
    (hB_eq : Bℓ θ₀ = F ℓ (postNormEpsState ε α F x₀ ℓ))
    (hden : ∀ k, ℓ ≤ k → k < L →
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ k, ℓ < k → k < L → ‖DF k (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let xℓ := postNormEpsState ε α F x₀ ℓ
    let obj : P → ℝ := fun θ =>
      inner ℝ gL (postNormEpsFlow ε α F (ℓ + 1) (L - 1 - ℓ) (rmsNormEps ε (xℓ + α • Bℓ θ)))
    let gradCLM := (innerSL ℝ gL).comp
      ((postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
        ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ)))
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    HasFDerivAt obj gradCLM θ₀ ∧
    ‖gradCLM‖ ≤ q ^ (L - 1 - ℓ) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖DBℓ‖ * ‖gL‖ := by
  intro xℓ obj gradCLM q
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : HasFDerivAt (fun θ => xℓ + α • Bℓ θ) (α • DBℓ) θ₀ := by
    simpa only [zero_add] using (hasFDerivAt_const xℓ θ₀).add (hB.const_smul α)
  have h2 : HasFDerivAt (fun θ => rmsNormEps ε (xℓ + α • Bℓ θ))
      ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ)) θ₀ := by
    have hr := hasFDerivAt_rmsNormEps hd hε (xℓ + α • Bℓ θ₀)
    have hc := hr.comp θ₀ h1
    rwa [hB_eq] at hc
  have hxℓ1 : rmsNormEps ε (xℓ + α • Bℓ θ₀) = postNormEpsState ε α F x₀ (ℓ + 1) := by
    rw [hB_eq]; rfl
  have h3 : HasFDerivAt
      (fun θ => postNormEpsFlow ε α F (ℓ + 1) (L - 1 - ℓ) (rmsNormEps ε (xℓ + α • Bℓ θ)))
      ((postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
        ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ))) θ₀ := by
    have hf := hasFDerivAt_postNormEpsState (α := α) hd hε F DF hDF (L - 1 - ℓ) (ℓ + 1)
      (postNormEpsState ε α F x₀ (ℓ + 1))
    rw [← hxℓ1] at hf
    exact hf.comp θ₀ h2
  have hobj : HasFDerivAt obj gradCLM θ₀ := (innerSL ℝ gL).hasFDerivAt.comp θ₀ h3
  have hJ := (postNormEps_jacobian_exp_vanishing hd hε hα hLF F DF (L - 1 - ℓ) (ℓ + 1)
    (postNormEpsState ε α F x₀ (ℓ + 1))
    (fun k hk => by
      rw [postNormEpsFlow_zero_eq_state]
      exact hden (ℓ + 1 + k) (by omega) (by omega))
    (fun k hk => by
      rw [postNormEpsFlow_zero_eq_state]
      exact hlip (ℓ + 1 + k) (by omega) (by omega))).1
  have hnorm_rn : ‖rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)‖ ≤
      1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
    have hden0 := hden ℓ le_rfl hℓL
    calc ‖rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)‖
        ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖xℓ + α • F ℓ xℓ‖ ^ 2 + (d : ℝ) * ε) :=
            rmsNormEpsDerivCLM_opNorm_le hd hε _
      _ ≤ Real.sqrt (d : ℝ) / Real.sqrt ((1 + α ^ 2 * b ^ 2) * (d : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden0)
      _ = 1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
            rw [Real.sqrt_mul (by positivity) (d : ℝ)]
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
              (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + α ^ 2 * b ^ 2)).ne']
  have hinner_norm : ‖innerSL ℝ gL‖ ≤ ‖gL‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg gL) fun v => ?_
    simpa [innerSL_apply_apply] using abs_real_inner_le_norm gL v
  refine ⟨hobj, ?_⟩
  have hq_nn : 0 ≤ q := by positivity
  calc ‖gradCLM‖
      ≤ ‖innerSL ℝ gL‖ *
          ‖(postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))).comp
            ((rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)).comp (α • DBℓ))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖gL‖ * (‖postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) (postNormEpsState ε α F x₀ (ℓ + 1))‖ *
          (‖rmsNormEpsDerivCLM ε (xℓ + α • F ℓ xℓ)‖ * ‖α • DBℓ‖)) := by
          gcongr
          calc ‖(postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) _).comp
                  ((rmsNormEpsDerivCLM ε _).comp (α • DBℓ))‖
              ≤ ‖postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) _‖ *
                  ‖(rmsNormEpsDerivCLM ε _).comp (α • DBℓ)‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖postNormEpsJac ε α F DF (ℓ + 1) (L - 1 - ℓ) _‖ *
                  (‖rmsNormEpsDerivCLM ε _‖ * ‖α • DBℓ‖) := by
                  gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖gL‖ * (q ^ (L - 1 - ℓ) * ((1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * (α * ‖DBℓ‖))) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
          gcongr
    _ = q ^ (L - 1 - ℓ) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖DBℓ‖ * ‖gL‖ := by ring

/-! ### 4. Pre-Norm `RMSNorm_ε` Forward Growth, `1/√ℓ` Curse of Depth & Uniform Conditioning -/

/-- **Pre-Norm Forward Growth & Exact `1/√ℓ` `RMSNorm_ε` Damping**:
1. General upper bound `‖h_ℓ‖ ≤ ‖x₀‖ + ℓ α B √d` whenever `‖F_k(rn h_k)‖ ≤ B √d`.
2. Under orthogonal branches `⟨h_k, F_k(rn h_k)⟩ = 0` with `b √d ≤ ‖F_k(rn h_k)‖ ≤ B √d`:
   - Pythagorean variance growth `‖x₀‖² + ℓ α² b² d ≤ ‖h_ℓ‖² ≤ ‖x₀‖² + ℓ α² B² d`;
   - Exact `RMSNorm_ε` Jacobian damping `‖D(rn)(h_ℓ)‖_op ≤ 1 / √(‖x₀‖²/d + ℓ α² b² + ε)`. -/
theorem preNormEps_forward_growth_and_damping {d : ℕ} {ε α b B : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hb : 0 ≤ b) (_hB : 0 ≤ B)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ((∀ k, ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ, ‖preNormEpsState ε α F x₀ ℓ‖ ≤ ‖x₀‖ + (ℓ : ℝ) * α * B * Real.sqrt (d : ℝ)) ∧
    ((∀ k, inner ℝ (preNormEpsState ε α F x₀ k)
        (F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))) = 0) →
      (∀ k, b * Real.sqrt (d : ℝ) ≤ ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ∧
        ‖F k (rmsNormEps ε (preNormEpsState ε α F x₀ k))‖ ≤ B * Real.sqrt (d : ℝ)) →
      ∀ ℓ : ℕ,
        ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ∧
        ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ) ∧
        ‖rmsNormEpsDerivCLM ε (preNormEpsState ε α F x₀ ℓ)‖ ≤
          1 / Real.sqrt (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_⟩
  · intro hbd ℓ
    induction ℓ with
    | zero => simp [preNormEpsState]
    | succ ℓ ih =>
        change ‖preNormEpsState ε α F x₀ ℓ + α • F ℓ (rmsNormEps ε (preNormEpsState ε α F x₀ ℓ))‖ ≤ _
        calc ‖preNormEpsState ε α F x₀ ℓ + α • F ℓ (rmsNormEps ε (preNormEpsState ε α F x₀ ℓ))‖
            ≤ ‖preNormEpsState ε α F x₀ ℓ‖ +
                α * ‖F ℓ (rmsNormEps ε (preNormEpsState ε α F x₀ ℓ))‖ := by
                simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] using
                  norm_add_le (preNormEpsState ε α F x₀ ℓ)
                    (α • F ℓ (rmsNormEps ε (preNormEpsState ε α F x₀ ℓ)))
          _ ≤ (‖x₀‖ + (ℓ : ℝ) * α * B * Real.sqrt (d : ℝ)) + α * (B * Real.sqrt (d : ℝ)) := by
                nlinarith [hbd ℓ]
          _ = ‖x₀‖ + ((ℓ + 1 : ℕ) : ℝ) * α * B * Real.sqrt (d : ℝ) := by push_cast; ring
  · intro horth hbd ℓ
    have hpyth_all : ∀ k : ℕ,
        ‖x₀‖ ^ 2 + (k : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖preNormEpsState ε α F x₀ k‖ ^ 2 ∧
        ‖preNormEpsState ε α F x₀ k‖ ^ 2 ≤ ‖x₀‖ ^ 2 + (k : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ) := by
      intro k
      induction k with
      | zero => simp [preNormEpsState]
      | succ k ih =>
          set h := preNormEpsState ε α F x₀ k
          set y := F k (rmsNormEps ε h)
          have hk_orth : inner ℝ h y = 0 := horth k
          have hpyth : ‖h + α • y‖ ^ 2 = ‖h‖ ^ 2 + α ^ 2 * ‖y‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq (h + α • y)]
            have hc : inner ℝ y h = inner ℝ h y := real_inner_comm _ _
            simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
              RCLike.conj_to_real, hc, hk_orth, real_inner_self_eq_norm_sq]
            ring
          have hlo_y : b ^ 2 * (d : ℝ) ≤ ‖y‖ ^ 2 := by
            have := (hbd k).1
            have := pow_le_pow_left₀ (by positivity) this 2
            rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
          have hhi_y : ‖y‖ ^ 2 ≤ B ^ 2 * (d : ℝ) := by
            have := (hbd k).2
            have := pow_le_pow_left₀ (norm_nonneg y) this 2
            rwa [mul_pow, Real.sq_sqrt hd_pos.le] at this
          change ‖x₀‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) ≤ ‖h + α • y‖ ^ 2 ∧
            ‖h + α • y‖ ^ 2 ≤ ‖x₀‖ ^ 2 + ((k + 1 : ℕ) : ℝ) * α ^ 2 * B ^ 2 * (d : ℝ)
          rw [hpyth]; push_cast
          constructor <;> nlinarith [sq_nonneg α, ih.1, ih.2]
    refine ⟨(hpyth_all ℓ).1, (hpyth_all ℓ).2, ?_⟩
    have hden_ge : (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε) * (d : ℝ) ≤
        ‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 + (d : ℝ) * ε := by
      have heq : (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε) * (d : ℝ) =
          ‖x₀‖ ^ 2 + (ℓ : ℝ) * α ^ 2 * b ^ 2 * (d : ℝ) + (d : ℝ) * ε := by
        field_simp [hd_pos.ne']
      rw [heq]; linarith [(hpyth_all ℓ).1]
    have hpos_u : 0 < ‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε := by positivity
    calc ‖rmsNormEpsDerivCLM ε (preNormEpsState ε α F x₀ ℓ)‖
        ≤ Real.sqrt (d : ℝ) / Real.sqrt (‖preNormEpsState ε α F x₀ ℓ‖ ^ 2 + (d : ℝ) * ε) :=
            rmsNormEpsDerivCLM_opNorm_le hd hε _
      _ ≤ Real.sqrt (d : ℝ) /
            Real.sqrt ((‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε) * (d : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden_ge)
      _ = 1 / Real.sqrt (‖x₀‖ ^ 2 / (d : ℝ) + (ℓ : ℝ) * α ^ 2 * b ^ 2 + ε) := by
            rw [Real.sqrt_mul hpos_u.le (d : ℝ)]
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr hpos_u).ne']

/-- `n`-layer Pre-Norm map starting at layer `ℓ`. -/
noncomputable def preNormEpsFlow {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ℓ : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0, h => h
  | n + 1, h => preNormEpsFlow ε α F (ℓ + 1) n (h + α • F ℓ (rmsNormEps ε h))

/-- Exact `n`-layer Pre-Norm Jacobian from layer `ℓ` to layer `ℓ + n`. -/
noncomputable def preNormEpsJac {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (ℓ : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  | 0, _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  | n + 1, h =>
      let branch := (DF ℓ (rmsNormEps ε h)).comp (rmsNormEpsDerivCLM ε h)
      let step := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • branch
      (preNormEpsJac ε α F DF (ℓ + 1) n (h + α • F ℓ (rmsNormEps ε h))).comp step

lemma preNormEpsFlow_zero_eq_state {d : ℕ} (ε α : ℝ)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ L ℓ : ℕ, preNormEpsFlow ε α F ℓ L (preNormEpsState ε α F x₀ ℓ) =
      preNormEpsState ε α F x₀ (ℓ + L) := by
  intro L
  induction L with
  | zero => intro ℓ; simp [preNormEpsFlow]
  | succ L ih =>
      intro ℓ
      simp only [preNormEpsFlow]
      have h1 : preNormEpsState ε α F x₀ ℓ + α • F ℓ (rmsNormEps ε (preNormEpsState ε α F x₀ ℓ)) =
          preNormEpsState ε α F x₀ (ℓ + 1) := rfl
      rw [h1, ih (ℓ + 1), show ℓ + 1 + L = ℓ + (L + 1) by omega]

/-- Exact `HasFDerivAt` chain rule for `preNormEpsFlow`. -/
theorem hasFDerivAt_preNormEpsState {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hDF : ∀ k z, HasFDerivAt (F k) (DF k z) z) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (preNormEpsFlow ε α F ℓ n) (preNormEpsJac ε α F DF ℓ n h) h := by
  intro n
  induction n with
  | zero =>
      intro ℓ h
      simpa [preNormEpsFlow, preNormEpsJac] using hasFDerivAt_id h
  | succ n ih =>
      intro ℓ h
      have hbr := (hDF ℓ (rmsNormEps ε h)).comp h (hasFDerivAt_rmsNormEps hd hε h)
      have hstep := (hasFDerivAt_id h).add (hbr.const_smul α)
      exact (ih (ℓ + 1) (h + α • F ℓ (rmsNormEps ε h))).comp h hstep

/-- **Pre-Norm Two-Sided Forward & Adjoint Jacobian Conditioning**:
If each step `k ∈ [ℓ, ℓ + n)` has `‖α • DF_k(rn h_k) ∘ D(rn)(h_k)‖_op ≤ γ_k` with `0 ≤ γ_k ≤ 1`,
then for ALL `v : E`:
`(∏_{k=0}^{n-1} (1 - γ_k)) ‖v‖ ≤ ‖J v‖ ≤ (∏_{k=0}^{n-1} (1 + γ_k)) ‖v‖`
AND the exact same two-sided bounds hold for the backward adjoint `J† v`! -/
theorem preNormEps_jacobian_two_sided_bounds {d : ℕ} {ε α : ℝ} (hd : 0 < d) (hε : 0 < ε)
    (hα : 0 ≤ α)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (γ : ℕ → ℝ) :
    ∀ (n ℓ : ℕ) (h : EuclideanSpace ℝ (Fin d)),
      (∀ k < n, 0 ≤ γ (ℓ + k) ∧ γ (ℓ + k) ≤ 1) →
      (∀ k < n,
        α * ‖DF (ℓ + k) (rmsNormEps ε (preNormEpsFlow ε α F ℓ k h))‖ *
          (Real.sqrt (d : ℝ) /
            Real.sqrt (‖preNormEpsFlow ε α F ℓ k h‖ ^ 2 + (d : ℝ) * ε)) ≤ γ (ℓ + k)) →
      let J := preNormEpsJac ε α F DF ℓ n h
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖J v‖ ∧
        ‖J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (∏ k ∈ Finset.range n, (1 - γ (ℓ + k))) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + k))) * ‖v‖) := by
  intro n
  induction n with
  | zero =>
      intro ℓ h _ _
      refine ⟨fun v => ?_, fun v => ?_⟩ <;>
        simp [preNormEpsJac]
  | succ n ih =>
      intro ℓ h hγ hbd
      set h1 := h + α • F ℓ (rmsNormEps ε h)
      set branch := (DF ℓ (rmsNormEps ε h)).comp (rmsNormEpsDerivCLM ε h)
      set step := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) + α • branch
      set J1 := preNormEpsJac ε α F DF (ℓ + 1) n h1
      have hγ0 : 0 ≤ γ ℓ ∧ γ ℓ ≤ 1 := by simpa using hγ 0 (Nat.zero_lt_succ n)
      have hbr_le : ‖α • branch‖ ≤ γ ℓ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
        calc α * ‖branch‖
            ≤ α * (‖DF ℓ (rmsNormEps ε h)‖ * ‖rmsNormEpsDerivCLM ε h‖) := by
                gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ α * (‖DF ℓ (rmsNormEps ε h)‖ *
                (Real.sqrt (d : ℝ) / Real.sqrt (‖h‖ ^ 2 + (d : ℝ) * ε))) := by
                gcongr; exact rmsNormEpsDerivCLM_opNorm_le hd hε h
          _ = α * ‖DF ℓ (rmsNormEps ε h)‖ *
                (Real.sqrt (d : ℝ) / Real.sqrt (‖h‖ ^ 2 + (d : ℝ) * ε)) := by ring
          _ ≤ γ ℓ := by simpa [preNormEpsFlow] using hbd 0 (Nat.zero_lt_succ n)
      have hih := ih (ℓ + 1) h1
        (fun k hk => by
          have := hγ (k + 1) (Nat.succ_lt_succ hk)
          rwa [show ℓ + (k + 1) = (ℓ + 1) + k by omega] at this)
        (fun k hk => by
          have := hbd (k + 1) (Nat.succ_lt_succ hk)
          rw [show ℓ + (k + 1) = (ℓ + 1) + k by omega] at this
          exact this)
      have hprod_lo : ∏ k ∈ Finset.range (n + 1), (1 - γ (ℓ + k)) =
          (∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * (1 - γ ℓ) := by
        rw [Finset.prod_range_succ' (fun k => 1 - γ (ℓ + k)) n, add_zero]
        congr 1; refine Finset.prod_congr rfl fun k _ => ?_
        rw [show ℓ + (k + 1) = ℓ + 1 + k by omega]
      have hprod_hi : ∏ k ∈ Finset.range (n + 1), (1 + γ (ℓ + k)) =
          (∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * (1 + γ ℓ) := by
        rw [Finset.prod_range_succ' (fun k => 1 + γ (ℓ + k)) n, add_zero]
        congr 1; refine Finset.prod_congr rfl fun k _ => ?_
        rw [show ℓ + (k + 1) = ℓ + 1 + k by omega]
      have hP1_lo_nn : 0 ≤ ∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k)) :=
        Finset.prod_nonneg fun k hk => by
          have hk' : k < n := Finset.mem_range.mp hk
          have := (hγ (k + 1) (by omega)).2
          rw [show ℓ + (k + 1) = ℓ + 1 + k by omega] at this; linarith
      have hP1_hi_nn : 0 ≤ ∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k)) :=
        Finset.prod_nonneg fun k hk => by
          have hk' : k < n := Finset.mem_range.mp hk
          have := (hγ (k + 1) (by omega)).1
          rw [show ℓ + (k + 1) = ℓ + 1 + k by omega] at this; linarith
      have hstep_bds : ∀ (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
          ‖T‖ ≤ γ ℓ → ∀ v : EuclideanSpace ℝ (Fin d),
          (1 - γ ℓ) * ‖v‖ ≤ ‖v + T v‖ ∧ ‖v + T v‖ ≤ (1 + γ ℓ) * ‖v‖ := by
        intro T hT v
        have hTv : ‖T v‖ ≤ γ ℓ * ‖v‖ := le_trans (T.le_opNorm v) (by gcongr)
        constructor
        · have hsub : ‖v‖ - ‖T v‖ ≤ ‖v + T v‖ := by
            have hn := norm_sub_le (v + T v) (T v)
            rw [add_sub_cancel_right] at hn; linarith
          linarith
        · linarith [norm_add_le v (T v)]
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have hs := hstep_bds (α • branch) hbr_le v
        have hj := hih.1 (step v)
        change _ ≤ ‖J1 (step v)‖ ∧ ‖J1 (step v)‖ ≤ _
        have hstep_eq : step v = v + (α • branch) v := rfl
        rw [hstep_eq] at hj
        rw [hprod_lo, hprod_hi]
        constructor
        · calc (∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * (1 - γ ℓ) * ‖v‖
              = (∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * ((1 - γ ℓ) * ‖v‖) := by ring
            _ ≤ (∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * ‖v + (α • branch) v‖ :=
                mul_le_mul_of_nonneg_left hs.1 hP1_lo_nn
            _ ≤ ‖J1 (v + (α • branch) v)‖ := hj.1
        · calc ‖J1 (v + (α • branch) v)‖
              ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * ‖v + (α • branch) v‖ := hj.2
            _ ≤ (∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * ((1 + γ ℓ) * ‖v‖) :=
                mul_le_mul_of_nonneg_left hs.2 hP1_hi_nn
            _ = (∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * (1 + γ ℓ) * ‖v‖ := by ring
      · -- Adjoint reverses composition order: (J1 ∘ step)† = step† ∘ J1†
        have hadj_comp : ContinuousLinearMap.adjoint (J1.comp step) =
            (ContinuousLinearMap.adjoint step).comp (ContinuousLinearMap.adjoint J1) :=
          ContinuousLinearMap.adjoint_comp J1 step
        have hadj_step : ContinuousLinearMap.adjoint step =
            ContinuousLinearMap.id ℝ _ + ContinuousLinearMap.adjoint (α • branch) := by
          simp [step, map_add]
        have hadj_norm : ‖ContinuousLinearMap.adjoint (α • branch)‖ ≤ γ ℓ := by
          rwa [ContinuousLinearMap.adjoint.norm_map]
        have hs := hstep_bds (ContinuousLinearMap.adjoint (α • branch)) hadj_norm
          (ContinuousLinearMap.adjoint J1 v)
        have hj := hih.2 v
        change _ ≤ ‖ContinuousLinearMap.adjoint (J1.comp step) v‖ ∧
          ‖ContinuousLinearMap.adjoint (J1.comp step) v‖ ≤ _
        rw [hadj_comp, ContinuousLinearMap.comp_apply, hadj_step]
        change _ ≤ ‖ContinuousLinearMap.adjoint J1 v +
            ContinuousLinearMap.adjoint (α • branch) (ContinuousLinearMap.adjoint J1 v)‖ ∧
          ‖ContinuousLinearMap.adjoint J1 v +
            ContinuousLinearMap.adjoint (α • branch) (ContinuousLinearMap.adjoint J1 v)‖ ≤ _
        rw [hprod_lo, hprod_hi]
        constructor
        · calc (∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * (1 - γ ℓ) * ‖v‖
              = (1 - γ ℓ) * ((∏ k ∈ Finset.range n, (1 - γ (ℓ + 1 + k))) * ‖v‖) := by ring
            _ ≤ (1 - γ ℓ) * ‖ContinuousLinearMap.adjoint J1 v‖ :=
                mul_le_mul_of_nonneg_left hj.1 (by linarith [hγ0.2])
            _ ≤ _ := hs.1
        · calc _
              ≤ (1 + γ ℓ) * ‖ContinuousLinearMap.adjoint J1 v‖ := hs.2
            _ ≤ (1 + γ ℓ) * ((∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * ‖v‖) :=
                mul_le_mul_of_nonneg_left hj.2 (by linarith [hγ0.1])
            _ = (∏ k ∈ Finset.range n, (1 + γ (ℓ + 1 + k))) * (1 + γ ℓ) * ‖v‖ := by ring

/-- **Pre-Norm `α = 1/L` Uniform-in-Depth Conditioning**:
For ANY depth `L ≥ 1`, `d > 0`, `ε > 0`, `c₀ > 0`, `0 ≤ L_F`, let `α = 1 / L` and
`γ = L_F / √(c₀ + ε)`. Whenever `γ < 1`, every layer `k < L` has `‖h_k‖² ≥ c₀ d` and
`‖DF_k(rn h_k)‖_op ≤ L_F`, BOTH the forward Jacobian `J_{ℓ→L}` and its adjoint `J_{ℓ→L}†` satisfy
the **`L`-independent** conditioning law for ALL `0 ≤ ℓ ≤ L` and ALL `v : E`:
`(1 - γ) ‖v‖ ≤ ‖J_{ℓ→L} v‖ ≤ e^γ ‖v‖`. -/
theorem preNormEps_inv_depth_uniform_conditioning {d L : ℕ} {ε c₀ L_F : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hc₀ : 0 < c₀) (hLF : 0 ≤ L_F)
    (F : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (DF : ℕ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hγ_lt : L_F / Real.sqrt (c₀ + ε) < 1)
    (hnorm_lo : ∀ k < L, c₀ * (d : ℝ) ≤ ‖preNormEpsState ε (1 / (L : ℝ)) F x₀ k‖ ^ 2)
    (hlip : ∀ k < L, ‖DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))‖ ≤ L_F) :
    let γ := L_F / Real.sqrt (c₀ + ε)
    ∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : EuclideanSpace ℝ (Fin d), (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖) := by
  intro γ ℓ hℓ J
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hγ_nn : 0 ≤ γ := by positivity
  have hstep_bd : ∀ k < L - ℓ,
      (1 / (L : ℝ)) *
        ‖DF (ℓ + k) (rmsNormEps ε (preNormEpsFlow ε (1 / (L : ℝ)) F ℓ k
          (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)))‖ *
        (Real.sqrt (d : ℝ) /
          Real.sqrt (‖preNormEpsFlow ε (1 / (L : ℝ)) F ℓ k
            (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)‖ ^ 2 + (d : ℝ) * ε)) ≤
      γ / (L : ℝ) := by
    intro k hk
    rw [preNormEpsFlow_zero_eq_state]
    have hlt : ℓ + k < L := by omega
    have hlo_k := hnorm_lo (ℓ + k) hlt
    have hlip_k := hlip (ℓ + k) hlt
    have hden_ge : (c₀ + ε) * (d : ℝ) ≤
        ‖preNormEpsState ε (1 / (L : ℝ)) F x₀ (ℓ + k)‖ ^ 2 + (d : ℝ) * ε := by linarith
    have hrn_le : Real.sqrt (d : ℝ) /
        Real.sqrt (‖preNormEpsState ε (1 / (L : ℝ)) F x₀ (ℓ + k)‖ ^ 2 + (d : ℝ) * ε) ≤
        1 / Real.sqrt (c₀ + ε) := by
      calc Real.sqrt (d : ℝ) / _
          ≤ Real.sqrt (d : ℝ) / Real.sqrt ((c₀ + ε) * (d : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden_ge)
        _ = 1 / Real.sqrt (c₀ + ε) := by
              rw [Real.sqrt_mul (by positivity) (d : ℝ)]
              field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
                (Real.sqrt_pos.mpr (by positivity : 0 < c₀ + ε)).ne']
    calc (1 / (L : ℝ)) * ‖DF (ℓ + k) _‖ * (Real.sqrt (d : ℝ) / _)
        ≤ (1 / (L : ℝ)) * L_F * (1 / Real.sqrt (c₀ + ε)) := by gcongr
      _ = γ / (L : ℝ) := by dsimp only [γ]; ring
  have hγL_le1 : γ / (L : ℝ) ≤ 1 := by
    have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    rw [div_le_one hL_pos]; linarith
  have hbds := preNormEps_jacobian_two_sided_bounds hd hε (by positivity) F DF
    (fun _ => γ / (L : ℝ)) (L - ℓ) ℓ (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
    (fun _ _ => ⟨by positivity, hγL_le1⟩) hstep_bd
  have hlo_prod : 1 - γ ≤ ∏ _k ∈ Finset.range (L - ℓ), (1 - γ / (L : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(γ / (L : ℝ))) (L - ℓ)
    have hsub : 1 + ((L - ℓ : ℕ) : ℝ) * -(γ / (L : ℝ)) ≥ 1 - γ := by
      have : ((L - ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L ℓ
      have : ((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ)) ≤ γ := by
        calc ((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ))
            ≤ (L : ℝ) * (γ / (L : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
          _ = γ := by field_simp [hL_pos.ne']
      linarith
    rw [show 1 - γ / (L : ℝ) = 1 + -(γ / (L : ℝ)) by ring]
    linarith
  have hhi_prod : ∏ _k ∈ Finset.range (L - ℓ), (1 + γ / (L : ℝ)) ≤ Real.exp γ := by
    rw [Finset.prod_const, Finset.card_range]
    have hstep := Real.add_one_le_exp (γ / (L : ℝ))
    calc (1 + γ / (L : ℝ)) ^ (L - ℓ)
        ≤ (Real.exp (γ / (L : ℝ))) ^ (L - ℓ) :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = Real.exp (((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp γ := by
            apply Real.exp_le_exp.mpr
            have : ((L - ℓ : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L ℓ
            calc ((L - ℓ : ℕ) : ℝ) * (γ / (L : ℝ))
                ≤ (L : ℝ) * (γ / (L : ℝ)) := mul_le_mul_of_nonneg_right this (by positivity)
              _ = γ := by field_simp [hL_pos.ne']
  refine ⟨fun v => ?_, fun v => ?_⟩
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo_prod (norm_nonneg v)) (hbds.1 v).1,
      le_trans (hbds.1 v).2 (mul_le_mul_of_nonneg_right hhi_prod (norm_nonneg v))⟩
  · exact ⟨le_trans (mul_le_mul_of_nonneg_right hlo_prod (norm_nonneg v)) (hbds.2 v).1,
      le_trans (hbds.2 v).2 (mul_le_mul_of_nonneg_right hhi_prod (norm_nonneg v))⟩

/-! ### 5. Concrete Nonlinear Separations & Quantitative Witness -/

/-- Skew `90°` rotation `J(z₀, z₁) = (z₁, -z₀)` on `ℝ²`. -/
noncomputable def skew2 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z 1, -z 0]

/-- **Unscaled Pre-Norm (`α = 1`) Exact `1/√ℓ` Curse-of-Depth Law**:
For `h_{k+1} = h_k + skew2(rn h_k)` on `ℝ²` starting from `‖h₀‖² = 2` (`u₀ = 1`),
`u_ℓ = ‖h_ℓ‖² / 2` grows linearly as `u_ℓ ≥ 1 + ℓ / (1 + ε)` and the `RMSNorm_ε` Jacobian decays
as `‖D(rn)(h_ℓ)‖_op ≤ 1 / √(1 + ℓ / (1 + ε) + ε)` for ALL `ℓ : ℕ`! -/
theorem preNormEps_unscaled_skew_damping {ε : ℝ} (hε : 0 < ε)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (hx₀ : ‖x₀‖ ^ 2 = 2) :
    ∀ ℓ : ℕ,
      1 + (ℓ : ℝ) / (1 + ε) ≤ ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 / 2 ∧
      ‖rmsNormEpsDerivCLM ε (preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ)‖ ≤
        1 / Real.sqrt (1 + (ℓ : ℝ) / (1 + ε) + ε) := by
  have hskew_orth : ∀ z : EuclideanSpace ℝ (Fin 2), inner ℝ z (skew2 z) = 0 := fun z => by
    simp only [PiLp.inner_apply, skew2, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hskew_norm_sq : ∀ z : EuclideanSpace ℝ (Fin 2), ‖skew2 z‖ ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [← real_inner_self_eq_norm_sq (skew2 z), ← real_inner_self_eq_norm_sq z]
    simp only [PiLp.inner_apply, skew2, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
    ring
  have hu_ge : ∀ ℓ : ℕ, 1 + (ℓ : ℝ) / (1 + ε) ≤
      ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 / 2 := by
    intro ℓ
    induction ℓ with
    | zero => simp [preNormEpsState, hx₀]
    | succ ℓ ih =>
        set h := preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ
        have horth : inner ℝ h (skew2 (rmsNormEps ε h)) = 0 := by
          unfold rmsNormEps
          have hlin : ∀ c : ℝ, skew2 (c • h) = c • skew2 h := fun c => by
            ext i; fin_cases i <;> simp [skew2]
          rw [hlin, inner_smul_right, hskew_orth, mul_zero]
        have hstep : ‖h + (1 : ℝ) • skew2 (rmsNormEps ε h)‖ ^ 2 =
            ‖h‖ ^ 2 + ‖rmsNormEps ε h‖ ^ 2 := by
          rw [one_smul, ← real_inner_self_eq_norm_sq (h + skew2 (rmsNormEps ε h))]
          have hc : inner ℝ (skew2 (rmsNormEps ε h)) h = inner ℝ h (skew2 (rmsNormEps ε h)) :=
            real_inner_comm _ _
          simp only [inner_add_left, inner_add_right, hc, horth,
            real_inner_self_eq_norm_sq, hskew_norm_sq]
          ring
        have hrn := (rmsNormEps_norm_sq_eq (d := 2) (by decide) hε h).1
        have hhh_ge : (2 : ℝ) ≤ ‖h‖ ^ 2 := by
          have : 0 ≤ (ℓ : ℝ) / (1 + ε) := by positivity
          linarith
        have hinc : 1 / (1 + ε) ≤ ‖rmsNormEps ε h‖ ^ 2 / 2 := by
          rw [hrn]
          push_cast
          have hs_pos : 0 < ‖h‖ ^ 2 + 2 * ε := by positivity
          rw [div_div, div_le_div_iff₀ (by positivity : 0 < 1 + ε) (by positivity)]
          nlinarith
        change 1 + ((ℓ + 1 : ℕ) : ℝ) / (1 + ε) ≤ ‖h + (1 : ℝ) • skew2 (rmsNormEps ε h)‖ ^ 2 / 2
        rw [hstep]; push_cast
        have : 1 + ((ℓ : ℝ) + 1) / (1 + ε) = (1 + (ℓ : ℝ) / (1 + ε)) + 1 / (1 + ε) := by ring
        linarith
  intro ℓ
  refine ⟨hu_ge ℓ, ?_⟩
  have hden_ge : (1 + (ℓ : ℝ) / (1 + ε) + ε) * 2 ≤
      ‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 + 2 * ε := by
    linarith [hu_ge ℓ]
  have hpos : 0 < 1 + (ℓ : ℝ) / (1 + ε) + ε := by positivity
  calc ‖rmsNormEpsDerivCLM ε (preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ)‖
      ≤ Real.sqrt 2 / Real.sqrt (‖preNormEpsState ε 1 (fun _ => skew2) x₀ ℓ‖ ^ 2 + 2 * ε) := by
          simpa using rmsNormEpsDerivCLM_opNorm_le (d := 2) (by decide) hε _
    _ ≤ Real.sqrt 2 / Real.sqrt ((1 + (ℓ : ℝ) / (1 + ε) + ε) * 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden_ge)
    _ = 1 / Real.sqrt (1 + (ℓ : ℝ) / (1 + ε) + ε) := by
          rw [Real.sqrt_mul hpos.le 2]
          field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
            (Real.sqrt_pos.mpr hpos).ne']

/-- Coordinatewise `tanh` on `ℝ²` written via `innerSL` for clean `HasFDerivAt`. -/
noncomputable def tanhVec2 (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.tanh (z 0), Real.tanh (z 1)]

/-- Exact diagonal Fréchet derivative of `tanhVec2`. -/
noncomputable def tanhVec2Deriv (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  ((Real.cosh (z 0) ^ 2)⁻¹ • innerSL ℝ e0).smulRight e0 +
    ((Real.cosh (z 1) ^ 2)⁻¹ • innerSL ℝ e1).smulRight e1

lemma hasFDerivAt_tanhVec2 (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt tanhVec2 (tanhVec2Deriv z) z := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have htanhd : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := fun t => by
    have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
      (Real.cosh_pos t).ne').congr_deriv ?_
    have hch := Real.cosh_sq_sub_sinh_sq t
    field_simp [(Real.cosh_pos t).ne']; linarith
  have hc0 : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ e0 x = x 0 := fun x => by
    simp [PiLp.inner_apply, e0, Fin.sum_univ_two]
  have hc1 : ∀ x : EuclideanSpace ℝ (Fin 2), inner ℝ e1 x = x 1 := fun x => by
    simp [PiLp.inner_apply, e1, Fin.sum_univ_two]
  have hfun : tanhVec2 = fun x =>
      Real.tanh (inner ℝ e0 x) • e0 + Real.tanh (inner ℝ e1 x) • e1 := by
    funext x; ext i; fin_cases i <;> simp [tanhVec2, e0, e1, hc0, hc1]
  rw [hfun]
  have hd0 : HasFDerivAt (fun x => Real.tanh (inner ℝ e0 x) • e0)
      (((Real.cosh (z 0) ^ 2)⁻¹ • innerSL ℝ e0).smulRight e0) z := by
    have h := (htanhd (inner ℝ e0 z)).comp_hasFDerivAt z (innerSL ℝ e0).hasFDerivAt
    rw [hc0 z] at h
    exact h.smul_const e0
  have hd1 : HasFDerivAt (fun x => Real.tanh (inner ℝ e1 x) • e1)
      (((Real.cosh (z 1) ^ 2)⁻¹ • innerSL ℝ e1).smulRight e1) z := by
    have h := (htanhd (inner ℝ e1 z)).comp_hasFDerivAt z (innerSL ℝ e1).hasFDerivAt
    rw [hc1 z] at h
    exact h.smul_const e1
  exact hd0.add hd1

lemma tanhVec2Deriv_opNorm_le_one (z : EuclideanSpace ℝ (Fin 2)) :
    ‖tanhVec2Deriv z‖ ≤ 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hb0 : 0 ≤ (Real.cosh (z 0) ^ 2)⁻¹ ∧ (Real.cosh (z 0) ^ 2)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.mpr (sq_nonneg _), inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh (z 0)])⟩
  have hb1 : 0 ≤ (Real.cosh (z 1) ^ 2)⁻¹ ∧ (Real.cosh (z 1) ^ 2)⁻¹ ≤ 1 :=
    ⟨inv_nonneg.mpr (sq_nonneg _), inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh (z 1)])⟩
  have hsq : ‖tanhVec2Deriv z v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (tanhVec2Deriv z v), ← real_inner_self_eq_norm_sq v]
    simp only [tanhVec2Deriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, RCLike.conj_to_real, PiLp.add_apply, PiLp.smul_apply]
    have h0 : ((Real.cosh (z 0) ^ 2)⁻¹) ^ 2 * v 0 ^ 2 ≤ v 0 ^ 2 := by
      have : (Real.cosh (z 0) ^ 2)⁻¹ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (v 0)]
    have h1 : ((Real.cosh (z 1) ^ 2)⁻¹) ^ 2 * v 1 ^ 2 ≤ v 1 ^ 2 := by
      have : (Real.cosh (z 1) ^ 2)⁻¹ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (v 1)]
    nlinarith [h0, h1]
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
  nlinarith [norm_nonneg (tanhVec2Deriv z v)]

/-- **Concrete Nonlinear `tanh` Pre-Norm vs. Post-Norm Dichotomy**:
On `ℝ²` (`d = 2, ε = 1/4, x₀ = (1, 1)`) with the genuine nonlinear block
`F(z) = (1, 1) + (1/8) • tanhVec2 z`:
1. **Post-Norm (`α = 1`)** suffers exponential Jacobian collapse `‖J_{ℓ→L}^{post}‖_op ≤ (4/5)^{L - ℓ}`
   for ALL `ℓ ≤ L` (and exact `HasFDerivAt` everywhere);
2. **Pre-Norm (`α = 1/L`)** keeps uniform-in-depth two-sided forward AND adjoint conditioning
   `(7/8) ‖v‖ ≤ ‖J_{ℓ→L}^{pre} v‖ ≤ (6/5) ‖v‖` for ALL `L ≥ 1`, ALL `0 ≤ ℓ ≤ L`, and ALL `v`! -/
theorem tanhShift_post_vs_pre_dichotomy :
    let F : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DF : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ z => (1 / 8 : ℝ) • tanhVec2Deriv z
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (∀ k z, HasFDerivAt (F k) (DF k z) z) ∧
    (∀ L : ℕ,
      ‖postNormEpsJac (1 / 4) 1 F DF 0 L x₀‖ ≤ (4 / 5 : ℝ) ^ L ∧
      ‖ContinuousLinearMap.adjoint (postNormEpsJac (1 / 4) 1 F DF 0 L x₀)‖ ≤ (4 / 5 : ℝ) ^ L) ∧
    (∀ (L : ℕ) (_hL : 0 < L) (ℓ : ℕ) (_hℓ : ℓ ≤ L),
      let J := preNormEpsJac (1 / 4) (1 / (L : ℝ)) F DF ℓ (L - ℓ)
        (preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : EuclideanSpace ℝ (Fin 2), (7 / 8 : ℝ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ (6 / 5 : ℝ) * ‖v‖) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        (7 / 8 : ℝ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ (6 / 5 : ℝ) * ‖v‖)) := by
  intro F DF x₀
  have hDF : ∀ k z, HasFDerivAt (F k) (DF k z) z := fun _ z => by
    simpa only [zero_add] using
      (hasFDerivAt_const (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2)) z).add
        ((hasFDerivAt_tanhVec2 z).const_smul (1 / 8 : ℝ))
  have hDF_norm : ∀ k z, ‖DF k z‖ ≤ 1 / 8 := fun _ z => by
    dsimp only [DF]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [tanhVec2Deriv_opNorm_le_one z]
  have htanh_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.tanh t := fun t ht => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos t).le
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
    norm_num
  have hF0_val : ∀ z : EuclideanSpace ℝ (Fin 2), F 0 z 0 = 1 + (1 / 8 : ℝ) * Real.tanh (z 0) :=
    fun z => by simp [F, tanhVec2]
  have hF1_val : ∀ z : EuclideanSpace ℝ (Fin 2), F 0 z 1 = 1 + (1 / 8 : ℝ) * Real.tanh (z 1) :=
    fun z => by simp [F, tanhVec2]
  have hpost_nonneg : ∀ ℓ : ℕ,
      0 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ 0 ∧ 0 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ 1 := by
    intro ℓ
    induction ℓ with
    | zero => simp [postNormEpsState, x₀]
    | succ ℓ ih =>
        set x := postNormEpsState (1 / 4) 1 F x₀ ℓ
        have hfac : 0 ≤ Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ (x + (1 : ℝ) • F ℓ x)
            (x + (1 : ℝ) • F ℓ x) + (2 : ℝ) * (1 / 4 : ℝ)) := by positivity
        change 0 ≤ rmsNormEps (1 / 4) (x + (1 : ℝ) • F ℓ x) 0 ∧
          0 ≤ rmsNormEps (1 / 4) (x + (1 : ℝ) • F ℓ x) 1
        unfold rmsNormEps
        have h0 : 0 ≤ (x + (1 : ℝ) • F ℓ x) 0 := by
          simp only [one_smul, PiLp.add_apply]
          have : F ℓ x 0 = 1 + (1 / 8 : ℝ) * Real.tanh (x 0) := hF0_val x
          linarith [ih.1, htanh_nn (x 0) ih.1]
        have h1 : 0 ≤ (x + (1 : ℝ) • F ℓ x) 1 := by
          simp only [one_smul, PiLp.add_apply]
          have : F ℓ x 1 = 1 + (1 / 8 : ℝ) * Real.tanh (x 1) := hF1_val x
          linarith [ih.2, htanh_nn (x 1) ih.2]
        exact ⟨mul_nonneg hfac h0, mul_nonneg hfac h1⟩
  have hpost_inv := postNormEps_forward_invariant (d := 2) (ε := 1 / 4) (α := 1) (b := 1)
    (by decide) (by norm_num) F x₀
    (by rw [hx₀_sq]; norm_num)
    (fun ℓ => by
      have hp := hpost_nonneg ℓ
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
      have hf0 : F ℓ (postNormEpsState (1 / 4) 1 F x₀ ℓ) 0 =
          1 + (1 / 8 : ℝ) * Real.tanh (postNormEpsState (1 / 4) 1 F x₀ ℓ 0) := hF0_val _
      have hf1 : F ℓ (postNormEpsState (1 / 4) 1 F x₀ ℓ) 1 =
          1 + (1 / 8 : ℝ) * Real.tanh (postNormEpsState (1 / 4) 1 F x₀ ℓ 1) := hF1_val _
      rw [hf0, hf1]
      nlinarith [htanh_nn _ hp.1, htanh_nn _ hp.2])
    (by norm_num)
    (fun ℓ => by
      have hp := hpost_nonneg ℓ
      rw [← real_inner_self_eq_norm_sq]
      simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
      have hf0 : F ℓ (postNormEpsState (1 / 4) 1 F x₀ ℓ) 0 =
          1 + (1 / 8 : ℝ) * Real.tanh (postNormEpsState (1 / 4) 1 F x₀ ℓ 0) := hF0_val _
      have hf1 : F ℓ (postNormEpsState (1 / 4) 1 F x₀ ℓ) 1 =
          1 + (1 / 8 : ℝ) * Real.tanh (postNormEpsState (1 / 4) 1 F x₀ ℓ 1) := hF1_val _
      rw [hf0, hf1]
      nlinarith [htanh_nn _ hp.1, htanh_nn _ hp.2])
  have hq_le : (1 + (1 : ℝ) * (1 / 8)) / Real.sqrt (1 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) ≤ 4 / 5 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 + 1 ^ 2 * 1 ^ 2))]
    have hsq : ((1 + (1 : ℝ) * (1 / 8)) : ℝ) ^ 2 ≤
        ((4 / 5 : ℝ) * Real.sqrt (1 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)]
  refine ⟨hDF, ?_, ?_⟩
  · intro L
    have hj := postNormEps_jacobian_exp_vanishing (d := 2) (ε := 1 / 4) (α := 1) (b := 1)
      (L_F := 1 / 8) (by decide) (by norm_num) (by norm_num) (by norm_num) F DF L 0 x₀
      (fun k _ => by
        have hflow : postNormEpsFlow (1 / 4) 1 F 0 k x₀ = postNormEpsState (1 / 4) 1 F x₀ k := by
          simpa [postNormEpsState] using postNormEpsFlow_zero_eq_state (1 / 4) 1 F x₀ k 0
        rw [hflow, zero_add]
        exact (hpost_inv k).2.2)
      (fun k _ => hDF_norm _ _)
    have hp : ((1 + (1 : ℝ) * (1 / 8)) / Real.sqrt (1 + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2)) ^ L ≤
        (4 / 5 : ℝ) ^ L := pow_le_pow_left₀ (by positivity) hq_le L
    exact ⟨le_trans hj.1 hp, le_trans hj.2 hp⟩
  · intro L hL ℓ hℓ J
    have hpre_nonneg : ∀ k : ℕ,
        0 ≤ preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ k 0 ∧
        0 ≤ preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ k 1 := by
      intro k
      induction k with
      | zero => simp [preNormEpsState, x₀]
      | succ k ih =>
          set h := preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ k
          have hfac : 0 ≤ Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ h h + (2 : ℝ) * (1 / 4 : ℝ)) := by
            positivity
          have hrn0 : 0 ≤ rmsNormEps (1 / 4) h 0 := mul_nonneg hfac ih.1
          have hrn1 : 0 ≤ rmsNormEps (1 / 4) h 1 := mul_nonneg hfac ih.2
          have hα_nn : 0 ≤ 1 / (L : ℝ) := by positivity
          change 0 ≤ h 0 + (1 / (L : ℝ)) * F k (rmsNormEps (1 / 4) h) 0 ∧
            0 ≤ h 1 + (1 / (L : ℝ)) * F k (rmsNormEps (1 / 4) h) 1
          have hf0 : F k (rmsNormEps (1 / 4) h) 0 =
              1 + (1 / 8 : ℝ) * Real.tanh (rmsNormEps (1 / 4) h 0) := hF0_val _
          have hf1 : F k (rmsNormEps (1 / 4) h) 1 =
              1 + (1 / 8 : ℝ) * Real.tanh (rmsNormEps (1 / 4) h 1) := hF1_val _
          rw [hf0, hf1]
          exact ⟨by nlinarith [htanh_nn _ hrn0, ih.1], by nlinarith [htanh_nn _ hrn1, ih.2]⟩
    have hpre_lo : ∀ k < L, (1 : ℝ) * (2 : ℝ) ≤ ‖preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ k‖ ^ 2 := by
      intro k _
      induction k with
      | zero => rw [preNormEpsState, hx₀_sq]; norm_num
      | succ k ih =>
          set h := preNormEpsState (1 / 4) (1 / (L : ℝ)) F x₀ k
          have hp := hpre_nonneg k
          have hfac : 0 ≤ Real.sqrt (2 : ℝ) / Real.sqrt (inner ℝ h h + (2 : ℝ) * (1 / 4 : ℝ)) := by
            positivity
          have hrn0 : 0 ≤ rmsNormEps (1 / 4) h 0 := mul_nonneg hfac hp.1
          have hrn1 : 0 ≤ rmsNormEps (1 / 4) h 1 := mul_nonneg hfac hp.2
          have hα_nn : 0 ≤ 1 / (L : ℝ) := by positivity
          have hf0 : F k (rmsNormEps (1 / 4) h) 0 =
              1 + (1 / 8 : ℝ) * Real.tanh (rmsNormEps (1 / 4) h 0) := hF0_val _
          have hf1 : F k (rmsNormEps (1 / 4) h) 1 =
              1 + (1 / 8 : ℝ) * Real.tanh (rmsNormEps (1 / 4) h 1) := hF1_val _
          have h0_ge : h 0 ≤ (h + (1 / (L : ℝ)) • F k (rmsNormEps (1 / 4) h)) 0 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hf0]
            nlinarith [htanh_nn _ hrn0]
          have h1_ge : h 1 ≤ (h + (1 / (L : ℝ)) • F k (rmsNormEps (1 / 4) h)) 1 := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hf1]
            nlinarith [htanh_nn _ hrn1]
          have hmono : ‖h‖ ^ 2 ≤ ‖h + (1 / (L : ℝ)) • F k (rmsNormEps (1 / 4) h)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real]
            nlinarith [hp.1, hp.2]
          exact le_trans (ih (by omega)) hmono
    have hγ_le : (1 / 8 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 4) ≤ 1 / 8 := by
      exact div_le_self (by norm_num) (by
        have : (1 : ℝ) ≤ Real.sqrt (1 + 1 / 4) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        exact this)
    have hγ_lt : (1 / 8 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 4) < 1 := by linarith
    have hexp_le : Real.exp ((1 / 8 : ℝ) / Real.sqrt ((1 : ℝ) + 1 / 4)) ≤ 6 / 5 := by
      have h1 : Real.exp ((1 / 8 : ℝ) / Real.sqrt (1 + 1 / 4)) ≤ Real.exp (1 / 8 : ℝ) :=
        Real.exp_le_exp.mpr hγ_le
      have h2 : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have h3 : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
        rw [Real.exp_neg] at h2
        have hpos := Real.exp_pos (1 / 8 : ℝ)
        have hinv := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 7 / 8) hpos).mp h2
        norm_num at hinv
        exact hinv
      linarith
    have hcond := preNormEps_inv_depth_uniform_conditioning (d := 2) (L := L)
      (ε := 1 / 4) (c₀ := 1) (L_F := 1 / 8)
      (by decide) hL (by norm_num) (by norm_num) (by norm_num) F DF x₀ hγ_lt
      hpre_lo (fun k _ => hDF_norm _ _) ℓ hℓ
    exact ⟨fun v => ⟨by nlinarith [norm_nonneg v, (hcond.1 v).1],
        by nlinarith [norm_nonneg v, (hcond.1 v).2]⟩,
      fun v => ⟨by nlinarith [norm_nonneg v, (hcond.2 v).1],
        by nlinarith [norm_nonneg v, (hcond.2 v).2]⟩⟩

/-- **Concrete Quantitative Witness (`L = 100`, `d = 2`)**:
1. Zero-branch Post-Norm (`ε = 1/2, L = 10`): `u_{10} > 1/2` yet radial derivative product `≤ 1/1024`;
2. Unscaled skew Pre-Norm (`ε = 1/4, ℓ = 100`): `‖D(rn)(h_{100})‖_op ≤ 1/9`;
3. Nonlinear `tanh` stack (`ε = 1/4, L = 100`): Post-Norm (`α = 1`) `‖J_{0→100}‖_op < 10^{-9}` vs.
   Pre-Norm (`α = 1/100`) `7/8 ≤ ‖J_{ℓ→100} v‖ / ‖v‖ ≤ 6/5` for ALL `0 ≤ ℓ ≤ 100`! -/
theorem a39_pre_post_rmsnorm_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let F0 : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ _ => 0
    let Ftanh : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z => WithLp.toLp 2 ![1, 1] + (1 / 8 : ℝ) • tanhVec2 z
    let DFtanh : ℕ → EuclideanSpace ℝ (Fin 2) →
        (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ z => (1 / 8 : ℝ) • tanhVec2Deriv z
    (1 / 2 < ‖postNormEpsState (1 / 2) 1 F0 x₀ 10‖ ^ 2 / 2 ∧
      ∏ k ∈ Finset.range 10,
        (rmsNormEpsLeakage (1 / 2) (postNormEpsState (1 / 2) 1 F0 x₀ k) *
          (Real.sqrt 2 / Real.sqrt (‖postNormEpsState (1 / 2) 1 F0 x₀ k‖ ^ 2 + 2 * (1 / 2)))) ≤
        1 / 1024) ∧
    (‖rmsNormEpsDerivCLM (1 / 4) (preNormEpsState (1 / 4) 1 (fun _ => skew2) x₀ 100)‖ ≤ 1 / 9) ∧
    (‖postNormEpsJac (1 / 4) 1 Ftanh DFtanh 0 100 x₀‖ < (1 : ℝ) / 10 ^ 9 ∧
      ∀ ℓ ≤ 100, ∀ v : EuclideanSpace ℝ (Fin 2),
        (7 / 8 : ℝ) * ‖v‖ ≤
          ‖preNormEpsJac (1 / 4) (1 / 100) Ftanh DFtanh ℓ (100 - ℓ)
            (preNormEpsState (1 / 4) (1 / 100) Ftanh x₀ ℓ) v‖ ∧
        ‖preNormEpsJac (1 / 4) (1 / 100) Ftanh DFtanh ℓ (100 - ℓ)
            (preNormEpsState (1 / 4) (1 / 100) Ftanh x₀ ℓ) v‖ ≤ (6 / 5 : ℝ) * ‖v‖) := by
  intro x₀ F0 Ftanh DFtanh
  have hx₀_sq : ‖x₀‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [x₀, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]
    norm_num
  have hz := (postNormEps_zero_branch_exact (d := 2) (ε := 1 / 2) (by decide) (by norm_num)
    x₀ hx₀_sq).2.1 (by norm_num) 10
  have hsk := (preNormEps_unscaled_skew_damping (ε := 1 / 4) (by norm_num) x₀ hx₀_sq 100).2
  have hdi := tanhShift_post_vs_pre_dichotomy
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · have h1 : ‖postNormEpsState (1 / 2) 1 F0 x₀ 10‖ ^ 2 / (2 : ℝ) =
        (1 - 1 / 2) / (1 - (1 / 2) ^ (10 + 1)) := by
      simpa only [Nat.cast_ofNat] using hz.1
    rw [h1]; norm_num
  · have h2 : ∏ k ∈ Finset.range 10,
        rmsNormEpsLeakage (1 / 2) (postNormEpsState (1 / 2) 1 F0 x₀ k) *
          (Real.sqrt 2 / Real.sqrt (‖postNormEpsState (1 / 2) 1 F0 x₀ k‖ ^ 2 + 2 * (1 / 2))) ≤
        (1 / 2 : ℝ) ^ 10 := by
      simpa only [Nat.cast_ofNat] using hz.2
    norm_num at h2 ⊢
    exact h2
  · calc ‖rmsNormEpsDerivCLM (1 / 4) _‖
        ≤ 1 / Real.sqrt (1 + (100 : ℝ) / (1 + 1 / 4) + 1 / 4) := hsk
      _ ≤ 1 / 9 := by
          have : (9 : ℝ) ≤ Real.sqrt (1 + (100 : ℝ) / (1 + 1 / 4) + 1 / 4) := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
            exact Real.sqrt_le_sqrt (by norm_num)
          exact one_div_le_one_div_of_le (by norm_num) this
  · calc ‖postNormEpsJac (1 / 4) 1 Ftanh DFtanh 0 100 x₀‖
        ≤ (4 / 5 : ℝ) ^ 100 := (hdi.2.1 100).1
      _ < (1 : ℝ) / 10 ^ 9 := by norm_num
  · intro ℓ hℓ v
    have := (hdi.2.2 100 (by decide) ℓ hℓ).1 v
    norm_num at this
    exact this

end TheoryLab.NNSubRiemannian.A39PrePostNorm
