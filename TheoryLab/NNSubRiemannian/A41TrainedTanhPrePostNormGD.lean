import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A39PrePostRMSNormEpsDichotomy
import TheoryLab.NNSubRiemannian.M31NonlinearNFAClosureControl

/-!
# A41 (`A-3` | `A39 × M31`):
# Trained Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Finite-Step GD Trajectories

Closes the core open gap of `FRAMEWORK.md` **`A-3`** (*"open: nonlinear trained zero-bias
`tanh`/Transformer Pre-Norm vs. Post-Norm GD trajectories beyond `δ ≤ 1/40`"*), directly reusing
`A39` (`rmsNormEps_norm_sq_eq`, `rmsNormEpsDerivCLM`, `hasFDerivAt_rmsNormEps`,
`rmsNormEpsDerivCLM_opNorm_le`, `rmsNormEpsDerivCLM_adjoint`, `postNormEpsState`, `preNormEpsState`,
`postNormEps_param_grad_vanishing`, `preNormEps_inv_depth_uniform_conditioning`) and `M31`
(`frobNorm_sq_eq_sum`, `frobInner_le_mul_frobNorm`):

1. **Arbitrary-Dimension Zero-Bias `tanhVec` & Full-Matrix `matCLM` API**:
   - `tanhVec`, `tanhVecDeriv`, `hasFDerivAt_tanhVec`, `tanhVecDeriv_opNorm_le_one`,
     `norm_tanhVec_le_norm`, `norm_tanhVec_le_sqrt_d`, `norm_tanhVec_ge_of_abs_le`,
     `tanh_taylor_rem_le` (`|tanh(a + δ) - tanh(a) - sech²(a) δ| ≤ δ²`).
   - `matCLM`, `matCLM_opNorm_le_frobNorm`, `outerVec`, `frobNorm_outerVec`,
     `inner_matCLM_eq_frobInner`.
   - Algebraic `RMSNorm_ε` Lipschitz & quadratic Taylor remainder bounds
     (`norm_rmsNormEps_sub_le_two`, `norm_rmsNormEps_taylor_rem_le` — zero 2nd derivatives!).
2. **Post-Norm `RMSNorm_ε` + Zero-Bias `tanh` Trained GD Exponential Freezing**:
   - `postNorm_tanh_gd_early_layer_freezing`: exact
     rank-1 layer gradient formula & cumulative multi-step GD motion collapse
     `frobNorm (W_T ℓ - W_0 ℓ) ≤ η T q^{L - 1 - ℓ} (α / √(1 + α² b²)) √d (√d + ‖y*‖)`
     along any trajectory staying in the conditioning invariant.
   - `postNorm_tanh_saturated_ball_freezing`: **zero-bias** `tanh` saturation (`s = 20, ε = 1/4,
     α = 1, d = 2, x₀ = (1, 1)`) automatically discharges the forward invariant and strict
     contraction `q ≤ 19/20 < 1` on the entire large ball `‖W_t ℓ - 20 • I₂‖_F ≤ 1/2`
     (**20× larger than `A36`'s `δ ≤ 1/40`!**) for ALL depths `L ≥ 1` and ALL `T : ℕ`, with `(19/20)^{L-1}` layer-0 motion decay in `a41_trained_tanh_pre_post_witness`.
3. **Pre-Norm `RMSNorm_ε` (`α = 1/L`) + Zero-Bias `tanh` Uniform Conditioning & Global GD**:
   - `preNorm_tanh_ball_conditioning_and_balance`: for ALL `d ≥ 1`, ALL `L ≥ 1`, ALL `ε > 0`,
     ALL `‖x₀‖ ≥ √d`, and ALL `W` in `‖W ℓ‖_F ≤ R` (`γ = R / √((1-R)² + ε) < 1`):
     two-sided forward/adjoint Jacobian `[1 - γ, e^γ]`, `L`-independent gradient balance across
     all layers, and exact PL lower bound `∑ ‖∇_{W_ℓ} L‖_F² ≥ (2 μ₀ / L) L(W)`.
   - `preNorm_tanh_global_gd_convergence`: end-to-end **multi-step discrete GD** from `W₀ = 0`
     with depth-scaled step `η = η₀ L` and `L`-independent target radius `‖x₀ - y*‖ ≤ r₀(d, ε, R)`:
     simultaneously proves automatic ball confinement `‖W_t ℓ‖_F ≤ R` (zero projection/WD!),
     uniform `[1 - γ, e^γ]` conditioning, and `L`-independent geometric convergence
     `L(W_t) ≤ (1 - η₀ μ₀)^t L(W₀)` for ALL `t : ℕ`, ALL `d ≥ 1`, and ALL `L ≥ 1`!
4. **Concrete Witness (`a41_trained_tanh_pre_post_witness`)**:
   - `d = 2, ε = 1/4, x₀ = (1, 1)` contrasting Post-Norm (`q ≤ 19/20 < 1` on `ρ = 1/2`) vs.
     Pre-Norm (`R = 2/5, γ = 4/√61 < 4/7`, global geometric GD from `W₀ = 0`) for ALL `L ≥ 1`.

**Transparent scope note**: Pre-Norm global convergence requires the residual radius `‖x₀ - y*‖ ≤ r₀`
so the unconstrained trajectory stays inside `‖W_t ℓ‖_F ≤ R` (and scales `η = η₀ L` to match
`α = 1/L`); Post-Norm saturation freezing is proved for `d = 2` on the ball `ρ = 1/2` around
`20 • I₂` (for general `d`, `postNorm_tanh_gd_early_layer_freezing` holds whenever the coordinate
or norm invariant is maintained). Multi-token self-attention Transformer blocks remain open.
-/

open scoped BigOperators Matrix
open Real
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A39PrePostNorm

namespace TheoryLab.NNSubRiemannian.A41TrainedPrePost

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Arbitrary-Dimension Zero-Bias `tanhVec` & `matCLM` API -/

lemma hasDerivAt_tanh' (t : ℝ) : HasDerivAt Real.tanh ((Real.cosh t ^ 2)⁻¹) t := by
  have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
    (Real.cosh_pos t).ne').congr_deriv ?_
  have hch := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

lemma sech_sq_eq_one_sub_tanh_sq (t : ℝ) :
    (Real.cosh t ^ 2)⁻¹ = 1 - Real.tanh t ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hch := Real.cosh_sq_sub_sinh_sq t
  field_simp [(Real.cosh_pos t).ne']; linarith

lemma abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
    div_le_one (Real.cosh_pos t)]
  have hsq : Real.sinh t ^ 2 ≤ Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (Real.cosh_pos t).le] at hsr

lemma abs_tanh_le_abs (t : ℝ) : |Real.tanh t| ≤ |t| := by
  have hpos : ∀ u : ℝ, 0 ≤ u → Real.tanh u ≤ u := fun u hu => by
    let g := fun s => s - Real.tanh s
    have hgd : ∀ s, HasDerivAt g (1 - (Real.cosh s ^ 2)⁻¹) s := fun s =>
      (hasDerivAt_id s).sub (hasDerivAt_tanh' s)
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hgd s).continuousAt.continuousWithinAt)
        (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
        (fun s _ => by
          rw [(hgd s).deriv]
          have h1 : (Real.cosh s ^ 2)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh s])
          linarith)
    have h := hmono (Set.left_mem_Ici) hu hu
    dsimp only [g] at h; rw [Real.tanh_zero] at h; linarith
  have hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.tanh u := fun u hu => by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hnn t ht), abs_of_nonneg ht]; exact hpos t ht
  · have h1 := hpos (-t) (by linarith)
    have h2 := hnn (-t) (by linarith)
    rw [Real.tanh_neg] at h1 h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ht]; linarith

lemma abs_tanh_ge_div_cosh {t M : ℝ} (ht : |t| ≤ M) :
    |t| / Real.cosh M ≤ |Real.tanh t| := by
  have hM_nn : 0 ≤ M := (abs_nonneg t).trans ht
  have hpos : ∀ u : ℝ, 0 ≤ u → u ≤ M → u / Real.cosh M ≤ Real.tanh u := fun u hu hle => by
    have hsinh_ge : u ≤ Real.sinh u := by
      let g := fun s => Real.sinh s - s
      have hgd : ∀ s, HasDerivAt g (Real.cosh s - 1) s := fun s =>
        (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ => (hgd s).continuousAt.continuousWithinAt)
          (fun s _ => (hgd s).differentiableAt.differentiableWithinAt)
          (fun s _ => by rw [(hgd s).deriv]; linarith [Real.one_le_cosh s])
      have h := hmono Set.left_mem_Ici hu hu
      dsimp only [g] at h; rw [Real.sinh_zero] at h; linarith
    have hcosh_le : Real.cosh u ≤ Real.cosh M := by
      rw [Real.cosh_le_cosh, abs_of_nonneg hu, abs_of_nonneg hM_nn]; exact hle
    rw [Real.tanh_eq_sinh_div_cosh]
    exact (div_le_div_of_nonneg_left hu (Real.cosh_pos u) hcosh_le).trans
      (div_le_div_of_nonneg_right hsinh_ge (Real.cosh_pos u).le)
  rcases le_total 0 t with h | h
  · have hle : t ≤ M := by rwa [abs_of_nonneg h] at ht
    have h1 := hpos t h hle
    have hnn : 0 ≤ Real.tanh t := le_trans (div_nonneg h (Real.cosh_pos M).le) h1
    rw [abs_of_nonneg h, abs_of_nonneg hnn]; exact h1
  · have hle : -t ≤ M := by rwa [abs_of_nonpos h] at ht
    have h1 := hpos (-t) (by linarith) hle
    rw [Real.tanh_neg] at h1
    have hnp : Real.tanh t ≤ 0 := by linarith [div_nonneg (show 0 ≤ -t by linarith) (Real.cosh_pos M).le]
    rw [abs_of_nonpos h, abs_of_nonpos hnp]; exact h1

/-- Quadratic Taylor remainder for `tanh`: `|tanh(a + δ) - tanh(a) - sech²(a) δ| ≤ δ²`. -/
lemma tanh_taylor_rem_le (a δ : ℝ) :
    |Real.tanh (a + δ) - Real.tanh a - (Real.cosh a ^ 2)⁻¹ * δ| ≤ δ ^ 2 := by
  have hsech_lip : ∀ t : ℝ, |(Real.cosh (a + t) ^ 2)⁻¹ - (Real.cosh a ^ 2)⁻¹| ≤ 2 * |t| := fun t => by
    let f := fun x => (Real.cosh x ^ 2)⁻¹
    have hfd : ∀ x, HasDerivAt f (-2 * Real.tanh x * (Real.cosh x ^ 2)⁻¹) x := fun x => by
      have h1 : HasDerivAt (fun u => Real.cosh u ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
        convert (hasDerivAt_pow 2 (Real.cosh x)).comp x (Real.hasDerivAt_cosh x) using 1; ring
      have h2 := h1.inv (by positivity : Real.cosh x ^ 2 ≠ 0)
      convert h2 using 1
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']
    have hbd : ∀ x, |-2 * Real.tanh x * (Real.cosh x ^ 2)⁻¹| ≤ 2 := fun x => by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))]
      have h1 := abs_tanh_le_one x
      have h2 : (Real.cosh x ^ 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])
      have hprod : |Real.tanh x| * (Real.cosh x ^ 2)⁻¹ ≤ 1 := by
        calc |Real.tanh x| * (Real.cosh x ^ 2)⁻¹ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (by positivity) (by norm_num)
          _ = 1 := one_mul 1
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun x => -2 * Real.tanh x * (Real.cosh x ^ 2)⁻¹)
      (s := Set.univ) (x := a) (y := a + t) (C := 2)
      (fun x _ => (hfd x).hasDerivWithinAt)
      (fun x _ => by simpa only [Real.norm_eq_abs] using hbd x)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have haux : ∀ u : ℝ, 0 ≤ u →
      |Real.tanh (a + u) - Real.tanh a - (Real.cosh a ^ 2)⁻¹ * u| ≤ u ^ 2 := fun u hu => by
    let r := fun t => Real.tanh (a + t) - Real.tanh a - (Real.cosh a ^ 2)⁻¹ * t
    have hrd : ∀ t, HasDerivAt r ((Real.cosh (a + t) ^ 2)⁻¹ - (Real.cosh a ^ 2)⁻¹) t := fun t => by
      have h1 : HasDerivAt (fun s => Real.tanh (a + s)) ((Real.cosh (a + t) ^ 2)⁻¹) t := by
        simpa only [mul_one] using (hasDerivAt_tanh' (a + t)).comp t ((hasDerivAt_id t).const_add a)
      have h2 : HasDerivAt (fun s => (Real.cosh a ^ 2)⁻¹ * s) ((Real.cosh a ^ 2)⁻¹) t := by
        simpa only [mul_one] using (hasDerivAt_id t).const_mul ((Real.cosh a ^ 2)⁻¹)
      exact (h1.sub_const _).sub h2
    have hup : r u ≤ u ^ 2 := by
      let g := fun t => t ^ 2 - r t
      have hgd : ∀ t, HasDerivAt g (2 * t - ((Real.cosh (a + t) ^ 2)⁻¹ - (Real.cosh a ^ 2)⁻¹)) t :=
        fun t => by
          have hp : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
            convert hasDerivAt_pow 2 t using 1; norm_num
          exact hp.sub (hrd t)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hgd t).deriv]
            have := (abs_le.mp (hsech_lip t)).2
            rw [abs_of_pos ht] at this; linarith)
      have h := hmono Set.left_mem_Ici hu hu
      dsimp only [g, r] at h; simp at h; linarith
    have hlo : -(u ^ 2) ≤ r u := by
      let g := fun t => t ^ 2 + r t
      have hgd : ∀ t, HasDerivAt g (2 * t + ((Real.cosh (a + t) ^ 2)⁻¹ - (Real.cosh a ^ 2)⁻¹)) t :=
        fun t => by
          have hp : HasDerivAt (fun s => s ^ 2) (2 * t) t := by
            convert hasDerivAt_pow 2 t using 1; norm_num
          exact hp.add (hrd t)
      have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hgd t).deriv]
            have := (abs_le.mp (hsech_lip t)).1
            rw [abs_of_pos ht] at this; linarith)
      have h := hmono Set.left_mem_Ici hu hu
      dsimp only [g, r] at h; simp at h; linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  rcases le_total 0 δ with hδ | hδ
  · exact haux δ hδ
  · have h := haux (-δ) (by linarith)
    -- Apply to `-a` and `-δ` instead!
    have hneg : |Real.tanh (-a + -δ) - Real.tanh (-a) - (Real.cosh (-a) ^ 2)⁻¹ * (-δ)| ≤ (-δ) ^ 2 := by
      let r := fun t => Real.tanh (-a + t) - Real.tanh (-a) - (Real.cosh (-a) ^ 2)⁻¹ * t
      have hrd : ∀ t, HasDerivAt r ((Real.cosh (-a + t) ^ 2)⁻¹ - (Real.cosh (-a) ^ 2)⁻¹) t := fun t => by
        have h1 : HasDerivAt (fun s => Real.tanh (-a + s)) ((Real.cosh (-a + t) ^ 2)⁻¹) t := by
          simpa only [mul_one] using (hasDerivAt_tanh' (-a + t)).comp t ((hasDerivAt_id t).const_add (-a))
        have h2 : HasDerivAt (fun s => (Real.cosh (-a) ^ 2)⁻¹ * s) ((Real.cosh (-a) ^ 2)⁻¹) t := by
          simpa only [mul_one] using (hasDerivAt_id t).const_mul ((Real.cosh (-a) ^ 2)⁻¹)
        exact (h1.sub_const _).sub h2
      have hlip' : ∀ t : ℝ, |(Real.cosh (-a + t) ^ 2)⁻¹ - (Real.cosh (-a) ^ 2)⁻¹| ≤ 2 * |t| := fun t => by
        let f := fun x => (Real.cosh x ^ 2)⁻¹
        have hfd : ∀ x, HasDerivAt f (-2 * Real.tanh x * (Real.cosh x ^ 2)⁻¹) x := fun x => by
          have h1 : HasDerivAt (fun u => Real.cosh u ^ 2) (2 * Real.cosh x * Real.sinh x) x := by
            convert (hasDerivAt_pow 2 (Real.cosh x)).comp x (Real.hasDerivAt_cosh x) using 1; ring
          convert h1.inv (by positivity : Real.cosh x ^ 2 ≠ 0) using 1
          rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos x).ne']
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := f) (f' := fun x => -2 * Real.tanh x * (Real.cosh x ^ 2)⁻¹)
          (s := Set.univ) (x := -a) (y := -a + t) (C := 2)
          (fun x _ => (hfd x).hasDerivWithinAt)
          (fun x _ => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos x)))]
            have h1 := abs_tanh_le_one x
            have h2 : (Real.cosh x ^ 2)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh x])
            linarith [mul_le_mul h1 h2 (by positivity) (by norm_num)])
          convex_univ (Set.mem_univ _) (Set.mem_univ _)
        simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
      have hup : r (-δ) ≤ (-δ) ^ 2 := by
        let g := fun t => t ^ 2 - r t
        have hgd : ∀ t, HasDerivAt g (2 * t - ((Real.cosh (-a + t) ^ 2)⁻¹ - (Real.cosh (-a) ^ 2)⁻¹)) t :=
          fun t => (show HasDerivAt (fun s => s ^ 2) (2 * t) t by
            convert hasDerivAt_pow 2 t using 1; norm_num).sub (hrd t)
        have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht; rw [(hgd t).deriv]
            have := (abs_le.mp (hlip' t)).2; rw [abs_of_pos ht] at this; linarith)
        have hh := hmono Set.left_mem_Ici (show 0 ≤ -δ by linarith) (show 0 ≤ -δ by linarith)
        dsimp only [g, r] at hh; simp only [add_zero, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hh
        linarith
      have hlo : -((-δ) ^ 2) ≤ r (-δ) := by
        let g := fun t => t ^ 2 + r t
        have hgd : ∀ t, HasDerivAt g (2 * t + ((Real.cosh (-a + t) ^ 2)⁻¹ - (Real.cosh (-a) ^ 2)⁻¹)) t :=
          fun t => (show HasDerivAt (fun s => s ^ 2) (2 * t) t by
            convert hasDerivAt_pow 2 t using 1; norm_num).add (hrd t)
        have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hgd t).continuousAt.continuousWithinAt)
          (fun t _ => (hgd t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht; rw [(hgd t).deriv]
            have := (abs_le.mp (hlip' t)).1; rw [abs_of_pos ht] at this; linarith)
        have hh := hmono Set.left_mem_Ici (show 0 ≤ -δ by linarith) (show 0 ≤ -δ by linarith)
        dsimp only [g, r] at hh; simp only [add_zero, sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hh
        linarith
      exact abs_le.mpr ⟨hlo, hup⟩
    have heq : Real.tanh (-a + -δ) - Real.tanh (-a) - (Real.cosh (-a) ^ 2)⁻¹ * (-δ) =
        -(Real.tanh (a + δ) - Real.tanh a - (Real.cosh a ^ 2)⁻¹ * δ) := by
      rw [show -a + -δ = -(a + δ) by ring, Real.tanh_neg, Real.tanh_neg, Real.cosh_neg]; ring
    rw [heq, abs_neg, neg_sq] at hneg
    exact hneg

/-- Coordinatewise zero-bias `tanh` on `ℝ^d`. -/
noncomputable def tanhVec {d : ℕ} (z : Euc d) : Euc d :=
  WithLp.toLp 2 fun i => Real.tanh (z i)

/-- Standard basis vector `e_i` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdBasis {d : ℕ} (i : Fin d) : Euc d :=
  EuclideanSpace.single i 1

lemma inner_stdBasis {d : ℕ} (i : Fin d) (x : Euc d) : inner ℝ (stdBasis i) x = x i := by
  simp [stdBasis, PiLp.inner_apply, EuclideanSpace.single_apply]

/-- Exact diagonal Fréchet derivative of `tanhVec`. -/
noncomputable def tanhVecDeriv {d : ℕ} (z : Euc d) : Euc d →L[ℝ] Euc d :=
  ∑ i : Fin d, ((Real.cosh (z i) ^ 2)⁻¹ • innerSL ℝ (stdBasis i)).smulRight (stdBasis i)

lemma tanhVecDeriv_apply {d : ℕ} (z v : Euc d) (i : Fin d) :
    tanhVecDeriv z v i = (Real.cosh (z i) ^ 2)⁻¹ * v i := by
  simp [tanhVecDeriv, inner_stdBasis]
  simp [stdBasis, EuclideanSpace.single_apply, Pi.single_apply]

/-- Exact Fréchet derivative of arbitrary-dimension `tanhVec`. -/
theorem hasFDerivAt_tanhVec {d : ℕ} (z : Euc d) :
    HasFDerivAt tanhVec (tanhVecDeriv z) z := by
  have hfun : tanhVec (d := d) = fun x => ∑ i : Fin d, Real.tanh (inner ℝ (stdBasis i) x) • stdBasis i := by
    funext x; ext j
    simp [tanhVec, inner_stdBasis]
    simp [stdBasis, EuclideanSpace.single_apply, Pi.single_apply]
  rw [hfun]
  have hd : ∀ i : Fin d,
      HasFDerivAt (fun x : Euc d => Real.tanh (inner ℝ (stdBasis i) x) • stdBasis i)
        (((Real.cosh (z i) ^ 2)⁻¹ • innerSL ℝ (stdBasis i)).smulRight (stdBasis i)) z := fun i => by
    have h := (hasDerivAt_tanh' (inner ℝ (stdBasis i) z)).comp_hasFDerivAt z
      (innerSL ℝ (stdBasis i)).hasFDerivAt
    rw [inner_stdBasis i z] at h
    exact h.smul_const (stdBasis i)
  exact HasFDerivAt.fun_sum fun i _ => hd i

/-- `‖tanhVecDeriv z‖_op ≤ 1` for ALL `d : ℕ` and ALL `z : ℝ^d`. -/
theorem tanhVecDeriv_opNorm_le_one {d : ℕ} (z : Euc d) :
    ‖tanhVecDeriv z‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hsq : ‖tanhVecDeriv z v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tanhVecDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    have h1 : (Real.cosh (z i) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh (z i)])
    have h0 : 0 ≤ (Real.cosh (z i) ^ 2)⁻¹ := by positivity
    have h2 : (Real.cosh (z i) ^ 2)⁻¹ ^ 2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) h2
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr

lemma norm_tanhVec_le_norm {d : ℕ} (z : Euc d) : ‖tanhVec z‖ ≤ ‖z‖ := by
  have hsq : ‖tanhVec z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_tanh_le_abs (z i)) 2
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr

lemma norm_tanhVec_le_sqrt_d {d : ℕ} (z : Euc d) : ‖tanhVec z‖ ≤ Real.sqrt (d : ℝ) := by
  have hsq : ‖tanhVec z‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖tanhVec z i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
          have := abs_tanh_le_one (z i)
          nlinarith [abs_nonneg (Real.tanh (z i))]
      _ = (d : ℝ) := by simp
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hsr

lemma norm_tanhVec_ge_of_norm_le {d : ℕ} (z : Euc d) {M : ℝ} (hM : ‖z‖ ≤ M) :
    ‖z‖ / Real.cosh M ≤ ‖tanhVec z‖ := by
  have hsq : (‖z‖ / Real.cosh M) ^ 2 ≤ ‖tanhVec z‖ ^ 2 := by
    rw [div_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_le : |z i| ≤ M := by
      have h1 : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖z j‖) (Finset.mem_univ i)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.norm_eq_abs] at h2
      exact h2.trans hM
    simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (Real.cosh_pos M).le)
      (abs_tanh_ge_div_cosh hi_le) 2
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (div_nonneg (norm_nonneg z) (Real.cosh_pos M).le),
    Real.sqrt_sq (norm_nonneg _)] at hsr

lemma norm_tanhVec_taylor_rem_le {d : ℕ} (z w : Euc d) :
    ‖tanhVec (z + w) - tanhVec z - tanhVecDeriv z w‖ ≤ ‖w‖ ^ 2 := by
  have hsq : ‖tanhVec (z + w) - tanhVec z - tanhVecDeriv z w‖ ^ 2 ≤ (‖w‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hpt : ∀ i : Fin d, ‖(tanhVec (z + w) - tanhVec z - tanhVecDeriv z w) i‖ ^ 2 ≤ ‖w i‖ ^ 4 := by
      intro i
      rw [PiLp.sub_apply, PiLp.sub_apply, tanhVecDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs]
      simp only [tanhVec, WithLp.ofLp_toLp, PiLp.add_apply]
      have h := tanh_taylor_rem_le (z i) (w i)
      have hsq1 : |Real.tanh (z i + w i) - Real.tanh (z i) - (Real.cosh (z i) ^ 2)⁻¹ * w i| ^ 2 ≤
          (w i ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [← sq_abs (w i)] at hsq1
      linarith
    calc ∑ i : Fin d, ‖(tanhVec (z + w) - tanhVec z - tanhVecDeriv z w) i‖ ^ 2
        ≤ ∑ i : Fin d, ‖w i‖ ^ 4 := Finset.sum_le_sum fun i _ => hpt i
      _ ≤ (∑ i : Fin d, ‖w i‖ ^ 2) ^ 2 := by
          have : ∀ i : Fin d, ‖w i‖ ^ 4 = (‖w i‖ ^ 2) ^ 2 := fun i => by ring
          simp_rw [this]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => sq_nonneg ‖w i‖
      _ = (‖w‖ ^ 2) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_nonneg _)] at hsr

/-- Continuous linear map induced by a `d × d` real matrix `W`. -/
noncomputable def matCLM {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) : Euc d →L[ℝ] Euc d :=
  ∑ i : Fin d, ∑ j : Fin d, (W i j • innerSL ℝ (stdBasis j)).smulRight (stdBasis i)

lemma matCLM_apply {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (v : Euc d) (i : Fin d) :
    matCLM W v i = ∑ j : Fin d, W i j * v j := by
  simp [matCLM, inner_stdBasis]
  simp [stdBasis, EuclideanSpace.single_apply, Pi.single_apply]

lemma matCLM_zero {d : ℕ} : matCLM (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  ext v i; simp [matCLM_apply]

lemma matCLM_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B := by
  ext v i; simp [matCLM_apply, add_mul, Finset.sum_add_distrib]

lemma matCLM_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matCLM (A - B) = matCLM A - matCLM B := by
  ext v i; simp [matCLM_apply, sub_mul, Finset.sum_sub_distrib]

lemma matCLM_smul {d : ℕ} (s : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    matCLM (s • W) = s • matCLM W := by
  ext v i; simp [matCLM_apply, Finset.mul_sum, mul_assoc]

lemma matCLM_one {d : ℕ} : matCLM (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ (Euc d) := by
  ext v i; simp [matCLM_apply, Matrix.one_apply]

/-- Rank-1 outer product matrix `u vᵀ`. -/
noncomputable def outerVec {d : ℕ} (u v : Euc d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => u i * v j

lemma frobNorm_outerVec {d : ℕ} (u v : Euc d) : frobNorm (outerVec u v) = ‖u‖ * ‖v‖ := by
  have hsq : frobNorm (outerVec u v) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [M31.frobNorm_sq_eq_sum, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [outerVec, Matrix.of_apply, Real.norm_eq_abs, sq_abs]; ring
  have hsr := Real.sqrt_le_sqrt hsq.le
  have hsr2 := Real.sqrt_le_sqrt hsq.ge
  rw [Real.sqrt_sq (frobNorm_nonneg _), Real.sqrt_sq (by positivity)] at hsr hsr2
  exact le_antisymm hsr hsr2

lemma inner_matCLM_eq_frobInner {d : ℕ} (u : Euc d) (W : Matrix (Fin d) (Fin d) ℝ) (v : Euc d) :
    inner ℝ u (matCLM W v) = frobInner (outerVec u v) W := by
  rw [PiLp.inner_apply, frobInner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matCLM_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [outerVec, Matrix.of_apply]; ring

/-- Operator norm bound `‖matCLM W‖_op ≤ frobNorm W`. -/
theorem matCLM_opNorm_le_frobNorm {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) :
    ‖matCLM W‖ ≤ frobNorm W := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg W) fun v => ?_
  have hsq : ‖matCLM W v‖ ^ 2 ≤ (frobNorm W * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, M31.frobNorm_sq_eq_sum, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [matCLM_apply, Real.norm_eq_abs, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j => W i j) (fun j => v j)
    simpa only [Real.norm_eq_abs, sq_abs] using hcs
  have hsr := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (frobNorm_nonneg W) (norm_nonneg v))] at hsr

/-! ### 2. Algebraic `RMSNorm_ε` Lipschitz & Quadratic Taylor Remainder Bounds -/

/-- Self-contained `2 / √(c₀ + ε)` Lipschitz bound for `rmsNormEps` (zero segment-crossing issues). -/
theorem norm_rmsNormEps_sub_le_two {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h‖ ≤ (2 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set r0 := Real.sqrt (‖h‖ ^ 2 / (d : ℝ) + ε)
  set r1 := Real.sqrt (‖h'‖ ^ 2 / (d : ℝ) + ε)
  have hlo : Real.sqrt (c₀ + ε) ≤ r0 ∧ Real.sqrt (c₀ + ε) ≤ r1 :=
    ⟨Real.sqrt_le_sqrt (by linarith [(le_div_iff₀ hd_pos).mpr hh]),
     Real.sqrt_le_sqrt (by linarith [(le_div_iff₀ hd_pos).mpr hh'])⟩
  have hr_pos : 0 < Real.sqrt (c₀ + ε) := Real.sqrt_pos.mpr (by linarith)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le hr_pos hlo.1
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr_pos hlo.2
  have hrn_eq : ∀ v : Euc d, rmsNormEps ε v = (Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε))⁻¹ • v := fun v => by
    dsimp only [rmsNormEps]
    rw [real_inner_self_eq_norm_sq]
    have hs : Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε) = Real.sqrt (d : ℝ) * Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) := by
      rw [← Real.sqrt_mul hd_pos.le]; congr 1; field_simp [hd_pos.ne']
    rw [hs, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]
  have hdiff : rmsNormEps ε h' - rmsNormEps ε h = r1⁻¹ • (h' - h) + (r1⁻¹ - r0⁻¹) • h := by
    rw [hrn_eq h', hrn_eq h]; simp only [smul_sub, sub_smul]; abel
  have hnorm_le_r : ∀ v : Euc d, ‖v‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) := fun v => by
    have hsq : (‖v‖ / Real.sqrt (d : ℝ)) ^ 2 ≤ Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity)]; linarith [hε]
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
    exact (div_le_iff₀' (Real.sqrt_pos.mpr hd_pos)).mp hsr
  have hrad_diff : |r1 - r0| ≤ ‖h' - h‖ / Real.sqrt (d : ℝ) := by
    have hsq : r1 ^ 2 - r0 ^ 2 = (‖h'‖ ^ 2 - ‖h‖ ^ 2) / (d : ℝ) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hsum_pos : 0 < r1 + r0 := by linarith
    have hratio : (‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0)) ≤ 1 / Real.sqrt (d : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hd_pos hsum_pos) (Real.sqrt_pos.mpr hd_pos), one_mul]
      calc (‖h'‖ + ‖h‖) * Real.sqrt (d : ℝ)
          ≤ (Real.sqrt (d : ℝ) * (r1 + r0)) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [hnorm_le_r h', hnorm_le_r h]) (by positivity)
        _ = (d : ℝ) * (r1 + r0) := by
            have := Real.mul_self_sqrt hd_pos.le
            calc (Real.sqrt (d : ℝ) * (r1 + r0)) * Real.sqrt (d : ℝ)
                = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (r1 + r0) := by ring
              _ = (d : ℝ) * (r1 + r0) := by rw [this]
    have heq : r1 - r0 = (‖h'‖ - ‖h‖) * ((‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0))) := by
      field_simp [hd_pos.ne', hsum_pos.ne']
      have h1 : (r1 ^ 2 - r0 ^ 2) * (d : ℝ) = ‖h'‖ ^ 2 - ‖h‖ ^ 2 := by
        rw [hsq]; field_simp [hd_pos.ne']
      linarith
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg (add_nonneg (norm_nonneg h') (norm_nonneg h)) (mul_pos hd_pos hsum_pos).le)]
    calc |‖h'‖ - ‖h‖| * ((‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0)))
        ≤ ‖h' - h‖ * (1 / Real.sqrt (d : ℝ)) :=
          mul_le_mul (abs_norm_sub_norm_le h' h) hratio (div_nonneg (by positivity) (by positivity)) (norm_nonneg _)
      _ = ‖h' - h‖ / Real.sqrt (d : ℝ) := by ring
  have h1 : ‖r1⁻¹ • (h' - h)‖ ≤ (1 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr1_pos), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr_pos hlo.2) (norm_nonneg _)
  have h2 : ‖(r1⁻¹ - r0⁻¹) • h‖ ≤ (1 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      show r1⁻¹ - r0⁻¹ = -(r1 - r0) / (r1 * r0) by field_simp [hr0_pos.ne', hr1_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos (mul_pos hr1_pos hr0_pos)]
    calc |r1 - r0| / (r1 * r0) * ‖h‖
        ≤ (‖h' - h‖ / Real.sqrt (d : ℝ)) / (r1 * r0) * (Real.sqrt (d : ℝ) * r0) :=
          mul_le_mul (div_le_div_of_nonneg_right hrad_diff (by positivity)) (hnorm_le_r h)
            (norm_nonneg _) (by positivity)
      _ = ‖h' - h‖ / r1 := by
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hr0_pos.ne', hr1_pos.ne']
      _ ≤ (1 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := by
          rw [one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hr_pos hlo.2
  rw [hdiff]
  calc ‖r1⁻¹ • (h' - h) + (r1⁻¹ - r0⁻¹) • h‖
      ≤ ‖r1⁻¹ • (h' - h)‖ + ‖(r1⁻¹ - r0⁻¹) • h‖ := norm_add_le _ _
    _ ≤ (1 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ + (1 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := add_le_add h1 h2
    _ = (2 / Real.sqrt (c₀ + ε)) * ‖h' - h‖ := by ring

set_option maxHeartbeats 400000 in
/-- Exact algebraic quadratic Taylor remainder bound for `rmsNormEps` (zero 2nd derivatives!):
`‖rn ε h' - rn ε h - D(rn ε)(h)(h' - h)‖ ≤ (3 / ((c₀ + ε) √d)) * ‖h' - h‖²`. -/
theorem norm_rmsNormEps_taylor_rem_le {d : ℕ} {ε c₀ : ℝ} (hd : 0 < d) (hε : 0 < ε) (hc₀ : 0 < c₀)
    {h h' : Euc d} (hh : c₀ * (d : ℝ) ≤ ‖h‖ ^ 2) (hh' : c₀ * (d : ℝ) ≤ ‖h'‖ ^ 2) :
    ‖rmsNormEps ε h' - rmsNormEps ε h - rmsNormEpsDerivCLM ε h (h' - h)‖ ≤
      (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖h' - h‖ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let w := h' - h
  set r0 := Real.sqrt (‖h‖ ^ 2 / (d : ℝ) + ε)
  set r1 := Real.sqrt (‖h'‖ ^ 2 / (d : ℝ) + ε)
  have hlo : Real.sqrt (c₀ + ε) ≤ r0 ∧ Real.sqrt (c₀ + ε) ≤ r1 :=
    ⟨Real.sqrt_le_sqrt (by linarith [(le_div_iff₀ hd_pos).mpr hh]),
     Real.sqrt_le_sqrt (by linarith [(le_div_iff₀ hd_pos).mpr hh'])⟩
  have hr_pos : 0 < Real.sqrt (c₀ + ε) := Real.sqrt_pos.mpr (by linarith)
  have hr0_pos : 0 < r0 := lt_of_lt_of_le hr_pos hlo.1
  have hr1_pos : 0 < r1 := lt_of_lt_of_le hr_pos hlo.2
  have hnorm_le_r : ∀ v : Euc d, ‖v‖ ≤ Real.sqrt (d : ℝ) * Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) := fun v => by
    have hsq : (‖v‖ / Real.sqrt (d : ℝ)) ^ 2 ≤ Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hd_pos.le, Real.sq_sqrt (by positivity)]; linarith [hε]
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.sqrt_nonneg _)] at hsr
    exact (div_le_iff₀' (Real.sqrt_pos.mpr hd_pos)).mp hsr
  have hrn_eq : ∀ v : Euc d, rmsNormEps ε v = (Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε))⁻¹ • v := fun v => by
    dsimp only [rmsNormEps]
    rw [real_inner_self_eq_norm_sq]
    have hs : Real.sqrt (‖v‖ ^ 2 + (d : ℝ) * ε) = Real.sqrt (d : ℝ) * Real.sqrt (‖v‖ ^ 2 / (d : ℝ) + ε) := by
      rw [← Real.sqrt_mul hd_pos.le]; congr 1; field_simp [hd_pos.ne']
    rw [hs, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd_pos).ne', one_mul]
  set δr : ℝ := r1 - r0
  set r0' : ℝ := inner ℝ h w / ((d : ℝ) * r0)
  have hderiv_eq : rmsNormEpsDerivCLM ε h w = r0⁻¹ • w - (r0' / r0 ^ 2) • h := by
    rw [rmsNormEpsDerivCLM_apply]
    dsimp only [O40.rmsNormEpsDeriv, r0']
    rw [real_inner_self_eq_norm_sq]
    have hs : Real.sqrt (‖h‖ ^ 2 + (d : ℝ) * ε) = Real.sqrt (d : ℝ) * r0 := by
      rw [← Real.sqrt_mul hd_pos.le]; congr 1; field_simp [hd_pos.ne']
    have hden_eq : ‖h‖ ^ 2 + (d : ℝ) * ε = (d : ℝ) * r0 ^ 2 := by
      rw [show r0 ^ 2 = ‖h‖ ^ 2 / (d : ℝ) + ε from Real.sq_sqrt (by positivity)]
      field_simp [hd_pos.ne']
    rw [hs, hden_eq]
    ext i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hd_pos.ne', hr0_pos.ne']
  have hrem_eq : rmsNormEps ε h' - rmsNormEps ε h - rmsNormEpsDerivCLM ε h w =
      (-(δr / (r1 * r0))) • w + ((r0' - δr) / r0 ^ 2 + δr ^ 2 / (r1 * r0 ^ 2)) • h := by
    have hrn0 : rmsNormEps ε h = r0⁻¹ • h := hrn_eq h
    have hrn1 : rmsNormEps ε h' = r1⁻¹ • h' := hrn_eq h'
    rw [hrn1, hrn0, hderiv_eq, show h' = h + w by dsimp only [w]; abel]
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, δr]
    field_simp [hr0_pos.ne', hr1_pos.ne']
    ring
  have hsum_pos : 0 < r1 + r0 := by linarith
  have hδr_le : |δr| ≤ ‖w‖ / Real.sqrt (d : ℝ) := by
    have hsq : r1 ^ 2 - r0 ^ 2 = (‖h'‖ ^ 2 - ‖h‖ ^ 2) / (d : ℝ) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have hratio : (‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0)) ≤ 1 / Real.sqrt (d : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hd_pos hsum_pos) (Real.sqrt_pos.mpr hd_pos), one_mul]
      calc (‖h'‖ + ‖h‖) * Real.sqrt (d : ℝ)
          ≤ (Real.sqrt (d : ℝ) * (r1 + r0)) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [hnorm_le_r h', hnorm_le_r h]) (by positivity)
        _ = (d : ℝ) * (r1 + r0) := by
            have hsd := Real.mul_self_sqrt hd_pos.le
            calc (Real.sqrt (d : ℝ) * (r1 + r0)) * Real.sqrt (d : ℝ)
                = (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * (r1 + r0) := by ring
              _ = (d : ℝ) * (r1 + r0) := by rw [hsd]
    have heq : δr = (‖h'‖ - ‖h‖) * ((‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0))) := by
      dsimp only [δr]; field_simp [hd_pos.ne', hsum_pos.ne']
      have h1 : (r1 ^ 2 - r0 ^ 2) * (d : ℝ) = ‖h'‖ ^ 2 - ‖h‖ ^ 2 := by
        rw [hsq]; field_simp [hd_pos.ne']
      linarith
    have hpos_rat : 0 ≤ (‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0)) :=
      div_nonneg (by positivity) (by positivity)
    rw [heq, abs_mul, abs_of_nonneg hpos_rat]
    calc |‖h'‖ - ‖h‖| * ((‖h'‖ + ‖h‖) / ((d : ℝ) * (r1 + r0)))
        ≤ ‖w‖ * (1 / Real.sqrt (d : ℝ)) :=
          mul_le_mul (abs_norm_sub_norm_le h' h) hratio hpos_rat (norm_nonneg _)
      _ = ‖w‖ / Real.sqrt (d : ℝ) := by ring
  have hnorm_sq_diff : ‖h'‖ ^ 2 - ‖h‖ ^ 2 = 2 * inner ℝ h w + ‖w‖ ^ 2 := by
    rw [show h' = h + w by dsimp only [w]; abel, norm_add_sq_real]; ring
  have hδr_sub_r0' : r0' - δr =
      (inner ℝ h w * δr) / ((d : ℝ) * r0 * (r1 + r0)) - ‖w‖ ^ 2 / ((d : ℝ) * (r1 + r0)) := by
    have hsq : r1 ^ 2 - r0 ^ 2 = (2 * inner ℝ h w + ‖w‖ ^ 2) / (d : ℝ) := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hnorm_sq_diff]; ring
    have hδr_eq : δr = (2 * inner ℝ h w + ‖w‖ ^ 2) / ((d : ℝ) * (r1 + r0)) := by
      dsimp only [δr]; field_simp [hd_pos.ne', hsum_pos.ne']
      have h1 : (r1 ^ 2 - r0 ^ 2) * (d : ℝ) = 2 * inner ℝ h w + ‖w‖ ^ 2 := by
        rw [hsq]; field_simp [hd_pos.ne']
      linarith
    have hr12 : (d : ℝ) * (r1 ^ 2 - r0 ^ 2) = 2 * inner ℝ h w + ‖w‖ ^ 2 := by
      rw [hsq]; field_simp [hd_pos.ne']
    dsimp only [r0']
    rw [hδr_eq]
    field_simp [hd_pos.ne', hr0_pos.ne', hsum_pos.ne']
    nlinarith [hr12]
  have hT1 : ‖(-(δr / (r1 * r0))) • w‖ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (mul_pos hr1_pos hr0_pos)]
    have hprod_ge : c₀ + ε ≤ r1 * r0 := by
      calc c₀ + ε = Real.sqrt (c₀ + ε) * Real.sqrt (c₀ + ε) := (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ r1 * r0 := mul_le_mul hlo.2 hlo.1 hr_pos.le hr1_pos.le
    calc |δr| / (r1 * r0) * ‖w‖
        ≤ (‖w‖ / Real.sqrt (d : ℝ)) / (c₀ + ε) * ‖w‖ :=
          mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hδr_le (by linarith) hprod_ge) (norm_nonneg _)
      _ = (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (show 0 < c₀ + ε by linarith).ne']
  have hT2 : ‖((r0' - δr) / r0 ^ 2) • h‖ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hr0_pos)]
    have hsum_ge : 2 * Real.sqrt (c₀ + ε) ≤ r1 + r0 := by linarith [hlo.1, hlo.2]
    have hinner_bd : |inner ℝ h w| ≤ ‖h‖ * ‖w‖ := abs_real_inner_le_norm h w
    have hden_p : 0 < (d : ℝ) * r0 * (r1 + r0) := mul_pos (mul_pos hd_pos hr0_pos) hsum_pos
    have h1 : |(inner ℝ h w * δr) / ((d : ℝ) * r0 * (r1 + r0))| ≤
        ‖w‖ ^ 2 / (2 * (d : ℝ) * Real.sqrt (c₀ + ε)) := by
      rw [abs_div, abs_of_pos hden_p, abs_mul]
      calc |inner ℝ h w| * |δr| / ((d : ℝ) * r0 * (r1 + r0))
          ≤ (‖h‖ * ‖w‖) * (‖w‖ / Real.sqrt (d : ℝ)) / ((d : ℝ) * r0 * (r1 + r0)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hinner_bd hδr_le (abs_nonneg _) (by positivity)) hden_p.le
        _ ≤ (Real.sqrt (d : ℝ) * r0 * ‖w‖) * (‖w‖ / Real.sqrt (d : ℝ)) / ((d : ℝ) * r0 * (r1 + r0)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hnorm_le_r h) (norm_nonneg w)) (by positivity))
              hden_p.le
        _ = ‖w‖ ^ 2 / ((d : ℝ) * (r1 + r0)) := by
            field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hd_pos.ne', hr0_pos.ne', hsum_pos.ne']
        _ ≤ ‖w‖ ^ 2 / (2 * (d : ℝ) * Real.sqrt (c₀ + ε)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have h2 : |‖w‖ ^ 2 / ((d : ℝ) * (r1 + r0))| ≤ ‖w‖ ^ 2 / (2 * (d : ℝ) * Real.sqrt (c₀ + ε)) := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hd_pos hsum_pos).le)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)
    have hsub_le : |r0' - δr| ≤ ‖w‖ ^ 2 / ((d : ℝ) * Real.sqrt (c₀ + ε)) := by
      rw [hδr_sub_r0']
      have := abs_sub ((inner ℝ h w * δr) / ((d : ℝ) * r0 * (r1 + r0)))
        (‖w‖ ^ 2 / ((d : ℝ) * (r1 + r0)))
      have hhalf : ‖w‖ ^ 2 / (2 * (d : ℝ) * Real.sqrt (c₀ + ε)) +
          ‖w‖ ^ 2 / (2 * (d : ℝ) * Real.sqrt (c₀ + ε)) =
          ‖w‖ ^ 2 / ((d : ℝ) * Real.sqrt (c₀ + ε)) := by ring
      linarith
    calc |r0' - δr| / r0 ^ 2 * ‖h‖
        ≤ (‖w‖ ^ 2 / ((d : ℝ) * Real.sqrt (c₀ + ε))) / r0 ^ 2 * (Real.sqrt (d : ℝ) * r0) :=
          mul_le_mul (div_le_div_of_nonneg_right hsub_le (sq_nonneg _)) (hnorm_le_r h)
            (norm_nonneg _) (by positivity)
      _ = ‖w‖ ^ 2 / (Real.sqrt (d : ℝ) * Real.sqrt (c₀ + ε) * r0) := by
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hd_pos.ne', hr0_pos.ne', hr_pos.ne']
          rw [show Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) from Real.sq_sqrt hd_pos.le]
      _ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
          rw [one_div, inv_mul_eq_div]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          have hsq : c₀ + ε ≤ Real.sqrt (c₀ + ε) * r0 := by
            calc c₀ + ε = Real.sqrt (c₀ + ε) * Real.sqrt (c₀ + ε) :=
                  (Real.mul_self_sqrt (by linarith)).symm
              _ ≤ Real.sqrt (c₀ + ε) * r0 := mul_le_mul_of_nonneg_left hlo.1 hr_pos.le
          have := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg (d : ℝ))
          linarith
  have hT3 : ‖(δr ^ 2 / (r1 * r0 ^ 2)) • h‖ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hδ2 : δr ^ 2 ≤ ‖w‖ ^ 2 / (d : ℝ) := by
      have := pow_le_pow_left₀ (abs_nonneg δr) hδr_le 2
      rwa [sq_abs, div_pow, Real.sq_sqrt hd_pos.le] at this
    have hprod_ge : c₀ + ε ≤ r1 * r0 := by
      calc c₀ + ε = Real.sqrt (c₀ + ε) * Real.sqrt (c₀ + ε) := (Real.mul_self_sqrt (by linarith)).symm
        _ ≤ r1 * r0 := mul_le_mul hlo.2 hlo.1 hr_pos.le hr1_pos.le
    calc δr ^ 2 / (r1 * r0 ^ 2) * ‖h‖
        ≤ (‖w‖ ^ 2 / (d : ℝ)) / (r1 * r0 ^ 2) * (Real.sqrt (d : ℝ) * r0) :=
          mul_le_mul (div_le_div_of_nonneg_right hδ2 (by positivity)) (hnorm_le_r h)
            (norm_nonneg _) (by positivity)
      _ = ‖w‖ ^ 2 / (Real.sqrt (d : ℝ) * (r1 * r0)) := by
          field_simp [(Real.sqrt_pos.mpr hd_pos).ne', hd_pos.ne', hr0_pos.ne', hr1_pos.ne']
          rw [show Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) from Real.sq_sqrt hd_pos.le]
      _ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by
          rw [one_div, inv_mul_eq_div]
          refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
          have := mul_le_mul_of_nonneg_left hprod_ge (Real.sqrt_nonneg (d : ℝ))
          linarith
  rw [hrem_eq, add_smul]
  calc ‖(-(δr / (r1 * r0))) • w + (((r0' - δr) / r0 ^ 2) • h + (δr ^ 2 / (r1 * r0 ^ 2)) • h)‖
      ≤ ‖(-(δr / (r1 * r0))) • w‖ + (‖((r0' - δr) / r0 ^ 2) • h‖ + ‖(δr ^ 2 / (r1 * r0 ^ 2)) • h‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 +
          ((1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 +
            (1 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2) :=
        add_le_add hT1 (add_le_add hT2 hT3)
    _ = (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖w‖ ^ 2 := by ring

/-! ### 3. Post-Norm `RMSNorm_ε` + Zero-Bias `tanh` Trained GD Exponential Freezing -/

/-- Layer block `F(W, z) = W tanhVec(z)` (zero bias, full `d × d` matrix `W`). -/
noncomputable def tanhBlock {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (z : Euc d) : Euc d :=
  matCLM W (tanhVec z)

/-- Exact state derivative `D_z (W tanhVec)(z) = W ∘ D(tanhVec)(z)`. -/
noncomputable def tanhBlockDeriv {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (z : Euc d) :
    Euc d →L[ℝ] Euc d :=
  (matCLM W).comp (tanhVecDeriv z)

lemma hasFDerivAt_tanhBlock {d : ℕ} (W : Matrix (Fin d) (Fin d) ℝ) (z : Euc d) :
    HasFDerivAt (tanhBlock W) (tanhBlockDeriv W z) z :=
  (matCLM W).hasFDerivAt.comp z (hasFDerivAt_tanhVec z)

/-- Post-Norm `RMSNorm_ε` + zero-bias `tanh` residual state at layer `ℓ`. -/
noncomputable def postNormTanhState {d L : ℕ} (ε α : ℝ) (x₀ : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (ℓ : ℕ) : Euc d :=
  postNormEpsState ε α (fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0) x₀ ℓ

/-- MSE loss `(1/2) ‖x_L - y*‖²` of the Post-Norm zero-bias `tanh` network. -/
noncomputable def postNormTanhLoss {d L : ℕ} (ε α : ℝ) (x₀ yStar : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖postNormTanhState ε α x₀ W L - yStar‖ ^ 2

/-- Exact layer-`ℓ` rank-1 matrix gradient `∇_{W_ℓ} postNormTanhLoss`. -/
noncomputable def postNormTanhGrad {d L : ℕ} (ε α : ℝ) (x₀ yStar : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (ℓ : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
  let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
  let xℓ := postNormEpsState ε α F x₀ ℓ.val
  let xL := postNormEpsState ε α F x₀ L
  let J := postNormEpsJac ε α F DF (ℓ.val + 1) (L - 1 - ℓ.val)
    (postNormEpsState ε α F x₀ (ℓ.val + 1))
  let u := ContinuousLinearMap.adjoint (rmsNormEpsDerivCLM ε (xℓ + α • F ℓ.val xℓ))
    (ContinuousLinearMap.adjoint J (xL - yStar))
  α • outerVec u (tanhVec xℓ)

/-- Discrete GD trajectory on Post-Norm zero-bias `tanh` network. -/
noncomputable def postNormTanhGD {d L : ℕ} (ε α η : ℝ) (x₀ yStar : Euc d)
    (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ
  | 0 => W₀
  | t + 1 => fun ℓ =>
      postNormTanhGD ε α η x₀ yStar W₀ t ℓ -
        η • postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ

/-- Exponential early-layer freezing along ANY finite-step GD
trajectory of a Post-Norm `RMSNorm_ε` + zero-bias `tanh` network staying in the forward invariant. -/
theorem postNorm_tanh_gd_early_layer_freezing {d L T : ℕ} {ε α b L_F η : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (hα : 0 ≤ α) (hLF : 0 ≤ L_F) (hη : 0 ≤ η)
    (x₀ yStar : Euc d) (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hden : ∀ t < T, ∀ k < L,
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      (1 + α ^ 2 * b ^ 2) * (d : ℝ) ≤
        ‖postNormEpsState ε α F x₀ k + α • F k (postNormEpsState ε α F x₀ k)‖ ^ 2 + (d : ℝ) * ε)
    (hlip : ∀ t < T, ∀ k (hk : k < L),
      let Wt := postNormTanhGD ε α η x₀ yStar W₀ t
      let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
      ‖tanhBlockDeriv (Wt ⟨k, hk⟩) (postNormEpsState ε α F x₀ k)‖ ≤ L_F) :
    let q := (1 + α * L_F) / Real.sqrt (1 + α ^ 2 * b ^ 2)
    ∀ ℓ : Fin L,
      (∀ t < T,
        frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ) ≤
          q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + ‖yStar‖)) ∧
      frobNorm (postNormTanhGD ε α η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
        η * (T : ℝ) * q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) *
          Real.sqrt (d : ℝ) * (Real.sqrt (d : ℝ) + ‖yStar‖) := by
  intro q ℓ
  have hgrad_bd : ∀ t < T,
      frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ t) ℓ) ≤
        q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
          (Real.sqrt (d : ℝ) + ‖yStar‖) := by
    intro t ht
    set Wt := postNormTanhGD ε α η x₀ yStar W₀ t
    let F := fun j => if hj : j < L then tanhBlock (Wt ⟨j, hj⟩) else fun _ => 0
    let DF := fun j z => if hj : j < L then tanhBlockDeriv (Wt ⟨j, hj⟩) z else 0
    have hDF : ∀ j z, HasFDerivAt (F j) (DF j z) z := fun j z => by
      dsimp only [F, DF]; split_ifs with hj
      · exact hasFDerivAt_tanhBlock (Wt ⟨j, hj⟩) z
      · exact hasFDerivAt_const 0 z
    let xℓ := postNormEpsState ε α F x₀ ℓ.val
    let xL := postNormEpsState ε α F x₀ L
    let gL := xL - yStar
    let J := postNormEpsJac ε α F DF (ℓ.val + 1) (L - 1 - ℓ.val)
      (postNormEpsState ε α F x₀ (ℓ.val + 1))
    let u := ContinuousLinearMap.adjoint (rmsNormEpsDerivCLM ε (xℓ + α • F ℓ.val xℓ))
      (ContinuousLinearMap.adjoint J gL)
    have hxL_le : ‖xL‖ ≤ Real.sqrt (d : ℝ) := by
      have hL_pos : 0 < L := Nat.zero_lt_of_lt ℓ.isLt
      have hxL_rn : xL = rmsNormEps ε (postNormEpsState ε α F x₀ (L - 1) +
          α • F (L - 1) (postNormEpsState ε α F x₀ (L - 1))) := by
        dsimp only [xL]
        conv_lhs => rw [show L = (L - 1) + 1 by omega]
        rfl
      rw [hxL_rn]
      have hsq := (rmsNormEps_norm_sq_eq hd hε
        (postNormEpsState ε α F x₀ (L - 1) +
          α • F (L - 1) (postNormEpsState ε α F x₀ (L - 1)))).2.le
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
    have hgL_le : ‖gL‖ ≤ Real.sqrt (d : ℝ) + ‖yStar‖ :=
      (norm_sub_le xL yStar).trans (add_le_add_left hxL_le _)
    have hu_le : ‖u‖ ≤ q ^ (L - 1 - ℓ.val) * (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖gL‖ := by
      have hden_ℓ := hden t ht ℓ.val ℓ.isLt
      have hrn_op : ‖ContinuousLinearMap.adjoint (rmsNormEpsDerivCLM ε (xℓ + α • F ℓ.val xℓ))‖ ≤
          1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
        rw [LinearIsometryEquiv.norm_map]
        refine (rmsNormEpsDerivCLM_opNorm_le hd hε _).trans ?_
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        calc Real.sqrt (d : ℝ) / Real.sqrt (‖xℓ + α • F ℓ.val xℓ‖ ^ 2 + (d : ℝ) * ε)
            ≤ Real.sqrt (d : ℝ) / Real.sqrt ((1 + α ^ 2 * b ^ 2) * (d : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden_ℓ)
          _ = 1 / Real.sqrt (1 + α ^ 2 * b ^ 2) := by
              rw [Real.sqrt_mul (by positivity) (d : ℝ)]
              field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
                (Real.sqrt_pos.mpr (by positivity : 0 < 1 + α ^ 2 * b ^ 2)).ne']
      have hJ_op : ‖ContinuousLinearMap.adjoint J‖ ≤ q ^ (L - 1 - ℓ.val) := by
        rw [LinearIsometryEquiv.norm_map]
        exact (postNormEps_jacobian_exp_vanishing hd hε hα hLF F DF
          (L - 1 - ℓ.val) (ℓ.val + 1) (postNormEpsState ε α F x₀ (ℓ.val + 1))
          (fun k hk => by
            rw [postNormEpsFlow_zero_eq_state ε α F x₀ k (ℓ.val + 1)]
            exact hden t ht (ℓ.val + 1 + k) (by omega))
          (fun k hk => by
            rw [postNormEpsFlow_zero_eq_state ε α F x₀ k (ℓ.val + 1)]
            have hlt' : ℓ.val + 1 + k < L := by omega
            simpa only [DF, dif_pos hlt'] using hlip t ht (ℓ.val + 1 + k) hlt')).1
      calc ‖u‖ ≤ ‖ContinuousLinearMap.adjoint (rmsNormEpsDerivCLM ε (xℓ + α • F ℓ.val xℓ))‖ *
              ‖ContinuousLinearMap.adjoint J gL‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * (‖ContinuousLinearMap.adjoint J‖ * ‖gL‖) := by
            refine mul_le_mul hrn_op (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) (by positivity)
        _ ≤ (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * (q ^ (L - 1 - ℓ.val) * ‖gL‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ_op (norm_nonneg _)) (by positivity)
        _ = q ^ (L - 1 - ℓ.val) * (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖gL‖ := by ring
    dsimp only [postNormTanhGrad]
    rw [frobNorm_smul, abs_of_nonneg hα, frobNorm_outerVec]
    have hv_le := norm_tanhVec_le_sqrt_d xℓ
    calc α * (‖u‖ * ‖tanhVec xℓ‖)
        ≤ α * ((q ^ (L - 1 - ℓ.val) * (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) * ‖gL‖) *
            Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hu_le hv_le (norm_nonneg _) (by positivity)) hα
      _ ≤ α * ((q ^ (L - 1 - ℓ.val) * (1 / Real.sqrt (1 + α ^ 2 * b ^ 2)) *
            (Real.sqrt (d : ℝ) + ‖yStar‖)) * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgL_le (by positivity)) (by positivity)) hα
      _ = q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
            (Real.sqrt (d : ℝ) + ‖yStar‖) := by ring
  refine ⟨hgrad_bd, ?_⟩
  set C : ℝ := q ^ (L - 1 - ℓ.val) * (α / Real.sqrt (1 + α ^ 2 * b ^ 2)) * Real.sqrt (d : ℝ) *
    (Real.sqrt (d : ℝ) + ‖yStar‖)
  have hwalk : ∀ m ≤ T, frobNorm (postNormTanhGD ε α η x₀ yStar W₀ m ℓ - W₀ ℓ) ≤ η * (m : ℝ) * C := by
    intro m hm
    induction m with
    | zero => simp [postNormTanhGD, frobNorm, frobInner_eq_sum]
    | succ k ih =>
      have hstep_eq : postNormTanhGD ε α η x₀ yStar W₀ (k + 1) ℓ - W₀ ℓ =
          (postNormTanhGD ε α η x₀ yStar W₀ k ℓ - W₀ ℓ) +
            (-η) • postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ k) ℓ := by
        dsimp only [postNormTanhGD]; ext a c; simp [sub_eq_add_neg]; ring
      rw [hstep_eq]
      calc frobNorm _ ≤ frobNorm (postNormTanhGD ε α η x₀ yStar W₀ k ℓ - W₀ ℓ) +
              frobNorm ((-η) • postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ k) ℓ) :=
            frobNorm_add_le _ _
        _ = frobNorm (postNormTanhGD ε α η x₀ yStar W₀ k ℓ - W₀ ℓ) +
              η * frobNorm (postNormTanhGrad ε α x₀ yStar (postNormTanhGD ε α η x₀ yStar W₀ k) ℓ) := by
            rw [frobNorm_smul, abs_neg, abs_of_nonneg hη]
        _ ≤ η * (k : ℝ) * C + η * C :=
            add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (hgrad_bd k (by omega)) hη)
        _ = η * ((k + 1 : ℕ) : ℝ) * C := by push_cast; ring
  simpa only [C, mul_assoc] using hwalk T le_rfl

/-- Elementary rational bounds on `Real.tanh` on `[4/5, 6/5]` (proved from `Real.exp_one_gt_d9/lt_d9`). -/
lemma tanh_bounds_four_fifths_six_fifths :
    (33 : ℝ) / 50 < Real.tanh (4 / 5) ∧ Real.tanh (6 / 5) < (17 : ℝ) / 20 := by
  have he_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlo : (33 : ℝ) / 50 < Real.tanh (4 / 5) := by
    have he85 : (4.9 : ℝ) < Real.exp (8 / 5) := by
      have hp : Real.exp (8 / 5) ^ 5 = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h1 : (4.9 : ℝ) ^ 5 < (2.71 : ℝ) ^ 8 := by norm_num
      have h2 : (2.71 : ℝ) ^ 8 < Real.exp 1 ^ 8 := pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      have hlt : (4.9 : ℝ) ^ 5 < Real.exp (8 / 5) ^ 5 := by linarith
      exact lt_of_pow_lt_pow_left₀ 5 (Real.exp_pos _).le hlt
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hrew : (Real.exp (4 / 5) - Real.exp (-(4 / 5))) / 2 /
        ((Real.exp (4 / 5) + Real.exp (-(4 / 5))) / 2) =
        (Real.exp (8 / 5) - 1) / (Real.exp (8 / 5) + 1) := by
      have hne : Real.exp (4 / 5) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : Real.exp (8 / 5) = Real.exp (4 / 5) * Real.exp (4 / 5) := by
        rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, h2]; field_simp [hne]
    rw [hrew, lt_div_iff₀ (by linarith [Real.exp_pos (8 / 5)])]; linarith
  have hhi : Real.tanh (6 / 5) < (17 : ℝ) / 20 := by
    have he125 : Real.exp (12 / 5) < (12 : ℝ) := by
      have hp : Real.exp (12 / 5) ^ 5 = Real.exp 1 ^ 12 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have h1 : Real.exp 1 ^ 12 < (2.72 : ℝ) ^ 12 := pow_lt_pow_left₀ he_hi (Real.exp_pos _).le (by norm_num)
      have h2 : (2.72 : ℝ) ^ 12 < (12 : ℝ) ^ 5 := by norm_num
      have hlt : Real.exp (12 / 5) ^ 5 < (12 : ℝ) ^ 5 := by linarith
      exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hlt
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hrew : (Real.exp (6 / 5) - Real.exp (-(6 / 5))) / 2 /
        ((Real.exp (6 / 5) + Real.exp (-(6 / 5))) / 2) =
        (Real.exp (12 / 5) - 1) / (Real.exp (12 / 5) + 1) := by
      have hne : Real.exp (6 / 5) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : Real.exp (12 / 5) = Real.exp (6 / 5) * Real.exp (6 / 5) := by
        rw [← Real.exp_add]; norm_num
      rw [Real.exp_neg, h2]; field_simp [hne]
    rw [hrew, div_lt_iff₀ (by linarith [Real.exp_pos (12 / 5)])]; linarith
  exact ⟨hlo, hhi⟩

/-- **Zero-Bias `tanh` Post-Norm Saturation Freezing on Large Ball (`ρ = 1/2`, 20× `A36`'s `1/40`!)**:
For `d = 2, ε = 1/4, α = 1, x₀ = (1, 1)`, ANY depth `L ≥ 1`, and ANY weights staying inside
`‖W ℓ - 20 • I₂‖_F ≤ 1/2`:
1. Every layer state stays inside `[4/5, 6/5]²` (zero bias, pure `tanh` saturation!);
2. Every layer obeys `(1 + 13.3²)·2 ≤ ‖z_k‖² + 2·(1/4)` and `‖DF_k‖_op ≤ 11.58`, giving
   **strict exponential decay factor `q ≤ 19/20 < 1`** across ALL depths `L ≥ 1`! -/
private lemma postNorm_tanh_saturated_step (x : Euc 2) (A : Matrix (Fin 2) (Fin 2) ℝ)
    (hx : ∀ i : Fin 2, (4 : ℝ) / 5 ≤ x i ∧ x i ≤ 6 / 5)
    (hA : frobNorm (A - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    (∀ i : Fin 2, (4 : ℝ) / 5 ≤ rmsNormEps (1 / 4) (x + tanhBlock A x) i ∧
      rmsNormEps (1 / 4) (x + tanhBlock A x) i ≤ (6 : ℝ) / 5) ∧
    (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤ ‖x + tanhBlock A x‖ ^ 2 + 2 * (1 / 4) ∧
    ‖tanhBlockDeriv A x‖ ≤ (1158 : ℝ) / 100 := by
  have htb := tanh_bounds_four_fifths_six_fifths
  have htanh_mono : Monotone Real.tanh := by
    refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_tanh' t).differentiableAt) fun t => ?_
    rw [(hasDerivAt_tanh' t).deriv]; positivity
  have htv_bd : ∀ i : Fin 2, (33 : ℝ) / 50 ≤ Real.tanh (x i) ∧ Real.tanh (x i) ≤ (17 : ℝ) / 20 :=
    fun i => ⟨htb.1.le.trans (htanh_mono (hx i).1), (htanh_mono (hx i).2).trans htb.2.le⟩
  have htv_norm : ‖tanhVec x‖ ≤ Real.sqrt 2 * (17 / 20) := by
    have hsq : ‖tanhVec x‖ ^ 2 ≤ (Real.sqrt 2 * (17 / 20)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
      simp only [tanhVec, WithLp.ofLp_toLp, Real.norm_eq_abs]
      have h0 := htv_bd 0; have h1 := htv_bd 1
      rw [abs_of_nonneg (by linarith [h0.1]), abs_of_nonneg (by linarith [h1.1])]
      nlinarith [h0.2, h1.2]
    have hsr := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
  let Δ := A - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hΔ_bd : ∀ i : Fin 2, |matCLM Δ (tanhVec x) i| ≤ (61 : ℝ) / 100 := fun i => by
    have h1 : ‖matCLM Δ (tanhVec x) i‖ ≤ ‖matCLM Δ (tanhVec x)‖ := by
      have hs : ‖matCLM Δ (tanhVec x) i‖ ^ 2 ≤ ‖matCLM Δ (tanhVec x)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖matCLM Δ (tanhVec x) j‖) (Finset.mem_univ i)
      have hsr := Real.sqrt_le_sqrt hs
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsr
    have h2 := (ContinuousLinearMap.le_opNorm (matCLM Δ) (tanhVec x)).trans
      (mul_le_mul (matCLM_opNorm_le_frobNorm Δ) htv_norm (norm_nonneg _) (frobNorm_nonneg Δ))
    have h3 : frobNorm Δ * (Real.sqrt 2 * (17 / 20)) ≤ (1 / 2) * (Real.sqrt 2 * (17 / 20)) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    have hsq2 : Real.sqrt 2 ≤ (142 : ℝ) / 100 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ ((142 : ℝ) / 100) ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    rw [Real.norm_eq_abs] at h1
    linarith [h1.trans (h2.trans h3), hsq2]
  have hz_bd : ∀ i : Fin 2, (1339 : ℝ) / 100 ≤ (x + tanhBlock A x) i ∧
      (x + tanhBlock A x) i ≤ (1881 : ℝ) / 100 := fun i => by
    have hA_eq : A = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Δ := by
      dsimp only [Δ]; abel
    have hbl : tanhBlock A x i = 20 * Real.tanh (x i) + matCLM Δ (tanhVec x) i := by
      dsimp only [tanhBlock]
      rw [hA_eq, matCLM_add, matCLM_smul, matCLM_one]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tanhVec]
    rw [PiLp.add_apply, hbl]
    have hd := abs_le.mp (hΔ_bd i)
    have hxi := hx i
    have htvi := htv_bd i
    exact ⟨by linarith [hxi.1, htvi.1, hd.1], by linarith [hxi.2, htvi.2, hd.2]⟩
  have hrms_bd : ∀ i : Fin 2, (4 : ℝ) / 5 ≤ rmsNormEps (1 / 4) (x + tanhBlock A x) i ∧
      rmsNormEps (1 / 4) (x + tanhBlock A x) i ≤ (6 : ℝ) / 5 := fun i => by
    set z := x + tanhBlock A x
    have hz0 := hz_bd 0; have hz1 := hz_bd 1
    have hden_eq : ‖z‖ ^ 2 + (2 : ℝ) * (1 / 4) = z 0 ^ 2 + z 1 ^ 2 + 1 / 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    have hrn_i : rmsNormEps (1 / 4) z i =
        Real.sqrt 2 * z i / Real.sqrt (‖z‖ ^ 2 + (2 : ℝ) * (1 / 4)) := by
      dsimp only [rmsNormEps]; rw [real_inner_self_eq_norm_sq, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hrn_i, hden_eq]
    have hden_pos : 0 < z 0 ^ 2 + z 1 ^ 2 + 1 / 2 := by nlinarith
    have hsp : 0 < Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + 1 / 2) := Real.sqrt_pos.mpr hden_pos
    have h0l : (1339 / 100 : ℝ) ^ 2 ≤ z 0 ^ 2 := pow_le_pow_left₀ (by norm_num) hz0.1 2
    have h0h : z 0 ^ 2 ≤ (1881 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hz0.1]) hz0.2 2
    have h1l : (1339 / 100 : ℝ) ^ 2 ≤ z 1 ^ 2 := pow_le_pow_left₀ (by norm_num) hz1.1 2
    have h1h : z 1 ^ 2 ≤ (1881 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hz1.1]) hz1.2 2
    have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hsq_lo : ((4 : ℝ) / 5) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + 1 / 2) ≤ 2 * z i ^ 2 := by
      rcases hi_cases with rfl | rfl <;> linarith
    have hsq_hi : 2 * z i ^ 2 ≤ ((6 : ℝ) / 5) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + 1 / 2) := by
      rcases hi_cases with rfl | rfl <;> linarith
    have hz_i_nn : 0 ≤ z i := by linarith [(hz_bd i).1]
    constructor
    · rw [le_div_iff₀ hsp]
      have hsr := Real.sqrt_le_sqrt hsq_lo
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hz_i_nn] at hsr
      exact hsr
    · rw [div_le_iff₀ hsp]
      have hsr := Real.sqrt_le_sqrt hsq_hi
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by norm_num), Real.sqrt_sq hz_i_nn] at hsr
      exact hsr
  have hden_ge : (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤ ‖x + tanhBlock A x‖ ^ 2 + 2 * (1 / 4) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 := (hz_bd 0).1; have h1 := (hz_bd 1).1
    nlinarith
  have hDF_le : ‖tanhBlockDeriv A x‖ ≤ (1158 : ℝ) / 100 := by
    have hA_op : ‖matCLM A‖ ≤ (205 : ℝ) / 10 := by
      have hA_eq : A = (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Δ := by
        dsimp only [Δ]; abel
      rw [hA_eq, matCLM_add, matCLM_smul, matCLM_one]
      have hI : ‖(20 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 20 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
        have : ‖ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
        linarith
      exact (norm_add_le _ _).trans (by linarith [matCLM_opNorm_le_frobNorm Δ])
    have htvd_op : ‖tanhVecDeriv x‖ ≤ (5644 : ℝ) / 10000 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have hsq : ‖tanhVecDeriv x v‖ ^ 2 ≤ ((5644 / 10000 : ℝ) * ‖v‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [tanhVecDeriv_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
          sech_sq_eq_one_sub_tanh_sq]
        have hlo := (htv_bd i).1
        have hhi := (htv_bd i).2
        have hs_bd : 0 ≤ 1 - Real.tanh (x i) ^ 2 ∧ 1 - Real.tanh (x i) ^ 2 ≤ (5644 : ℝ) / 10000 :=
          ⟨by nlinarith, by nlinarith⟩
        have hs_sq : (1 - Real.tanh (x i) ^ 2) ^ 2 ≤ ((5644 : ℝ) / 10000) ^ 2 :=
          pow_le_pow_left₀ hs_bd.1 hs_bd.2 2
        exact mul_le_mul_of_nonneg_right hs_sq (sq_nonneg (v i))
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsr
    calc ‖tanhBlockDeriv A x‖ ≤ ‖matCLM A‖ * ‖tanhVecDeriv x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (205 / 10 : ℝ) * (5644 / 10000 : ℝ) :=
          mul_le_mul hA_op htvd_op (norm_nonneg _) (by norm_num)
      _ ≤ (1158 : ℝ) / 100 := by norm_num
  exact ⟨hrms_bd, hden_ge, hDF_le⟩

theorem postNorm_tanh_saturated_ball_freezing {L : ℕ}
    (W : Fin L → Matrix (Fin 2) (Fin 2) ℝ)
    (hball : ∀ ℓ : Fin L, frobNorm (W ℓ - (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    (∀ ℓ ≤ L, ∀ i : Fin 2,
      (4 : ℝ) / 5 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ i ∧
      postNormEpsState (1 / 4) 1 F x₀ ℓ i ≤ (6 : ℝ) / 5) ∧
    (∀ k (hk : k < L),
      (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤
        ‖postNormEpsState (1 / 4) 1 F x₀ k + F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 + 2 * (1 / 4) ∧
      ‖tanhBlockDeriv (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100) ∧
    (1 + (1158 : ℝ) / 100) / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2) ≤ (19 : ℝ) / 20 := by
  intro x₀ F
  have hstep := postNorm_tanh_saturated_step
  have hinv : ∀ ℓ ≤ L, ∀ i : Fin 2,
      (4 : ℝ) / 5 ≤ postNormEpsState (1 / 4) 1 F x₀ ℓ i ∧
      postNormEpsState (1 / 4) 1 F x₀ ℓ i ≤ (6 : ℝ) / 5 := by
    intro ℓ hℓ
    induction ℓ with
    | zero =>
      intro i; fin_cases i <;> norm_num [postNormEpsState, x₀]
    | succ k ih =>
      have hk : k < L := by omega
      have hst : postNormEpsState (1 / 4) 1 F x₀ (k + 1) =
          rmsNormEps (1 / 4) (postNormEpsState (1 / 4) 1 F x₀ k +
            tanhBlock (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)) := by
        simp [postNormEpsState, F, hk]
      rw [hst]
      exact (hstep _ (W ⟨k, hk⟩) (ih (by omega)) (hball ⟨k, hk⟩)).1
  have hcond : ∀ k (hk : k < L),
      (1 + (133 / 10 : ℝ) ^ 2) * 2 ≤
        ‖postNormEpsState (1 / 4) 1 F x₀ k + F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 + 2 * (1 / 4) ∧
      ‖tanhBlockDeriv (W ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100 := by
    intro k hk
    have hs := hstep (postNormEpsState (1 / 4) 1 F x₀ k) (W ⟨k, hk⟩) (hinv k hk.le) (hball ⟨k, hk⟩)
    exact ⟨by simpa only [F, dif_pos hk] using hs.2.1, hs.2.2⟩
  have hq : (1 + (1158 : ℝ) / 100) / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2) ≤ (19 : ℝ) / 20 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : ((1 + (1158 : ℝ) / 100) / ((19 : ℝ) / 20)) ^ 2 ≤ 1 + (133 / 10 : ℝ) ^ 2 := by norm_num
    have hsr := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num)] at hsr
    linarith
  exact ⟨hinv, hcond, hq⟩

/-! ### 4. Pre-Norm `RMSNorm_ε` (`α = 1/L`) + Zero-Bias `tanh` Uniform Conditioning & Global GD -/

/-- Pre-Norm `RMSNorm_ε` (`α = 1/L`) + zero-bias `tanh` residual state at layer `ℓ`. -/
noncomputable def preNormTanhState {d L : ℕ} (ε : ℝ) (x₀ : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (ℓ : ℕ) : Euc d :=
  preNormEpsState ε (1 / (L : ℝ))
    (fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0) x₀ ℓ

/-- MSE loss `(1/2) ‖h_L - y*‖²` of the Pre-Norm zero-bias `tanh` network. -/
noncomputable def preNormTanhLoss {d L : ℕ} (ε : ℝ) (x₀ yStar : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖preNormTanhState ε x₀ W L - yStar‖ ^ 2

/-- Exact layer-`ℓ` rank-1 matrix gradient `∇_{W_ℓ} preNormTanhLoss`. -/
noncomputable def preNormTanhGrad {d L : ℕ} (ε : ℝ) (x₀ yStar : Euc d)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (ℓ : Fin L) : Matrix (Fin d) (Fin d) ℝ :=
  let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
  let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
  let hℓ := preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ.val
  let hL := preNormEpsState ε (1 / (L : ℝ)) F x₀ L
  let J := preNormEpsJac ε (1 / (L : ℝ)) F DF (ℓ.val + 1) (L - 1 - ℓ.val)
    (preNormEpsState ε (1 / (L : ℝ)) F x₀ (ℓ.val + 1))
  let u := ContinuousLinearMap.adjoint J (hL - yStar)
  (1 / (L : ℝ)) • outerVec u (tanhVec (rmsNormEps ε hℓ))

/-- Discrete GD trajectory on Pre-Norm zero-bias `tanh` network. -/
noncomputable def preNormTanhGD {d L : ℕ} (ε η : ℝ) (x₀ yStar : Euc d)
    (W₀ : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℕ → Fin L → Matrix (Fin d) (Fin d) ℝ
  | 0 => W₀
  | t + 1 => fun ℓ =>
      preNormTanhGD ε η x₀ yStar W₀ t ℓ -
        η • preNormTanhGrad ε x₀ yStar (preNormTanhGD ε η x₀ yStar W₀ t) ℓ

/-- Uniform-in-depth forward/adjoint conditioning, `L`-independent gradient balance, and PL
inequality for Pre-Norm `RMSNorm_ε` (`α = 1/L`) + zero-bias `tanh` on ALL of `{‖W ℓ‖_F ≤ R}`
(arbitrary `d ≥ 1`, `L ≥ 1`, `ε > 0`, `‖x₀‖ ≥ √d`). -/
theorem preNorm_tanh_ball_conditioning_and_balance {d L : ℕ} {ε R : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let mv := Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
    (∀ ℓ ≤ L, (1 - R) * Real.sqrt (d : ℝ) ≤ ‖preNormTanhState ε x₀ W ℓ‖) ∧
    (∀ ℓ ≤ L,
      let J := preNormEpsJac ε (1 / (L : ℝ)) F DF ℓ (L - ℓ) (preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ)
      (∀ v : Euc d, (1 - γ) * ‖v‖ ≤ ‖J v‖ ∧ ‖J v‖ ≤ Real.exp γ * ‖v‖) ∧
      (∀ v : Euc d,
        (1 - γ) * ‖v‖ ≤ ‖ContinuousLinearMap.adjoint J v‖ ∧
        ‖ContinuousLinearMap.adjoint J v‖ ≤ Real.exp γ * ‖v‖)) ∧
    (∀ ℓ : Fin L,
      ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ ≤
        frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ∧
      frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ≤
        (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖) ∧
    (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W ≤
      ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2 := by
  intro γ mv F DF
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0_pos : 0 < (1 - R) ^ 2 := by nlinarith
  have hnorm_step_bd : ∀ k < L, ∀ v : Euc d,
      ‖(1 / (L : ℝ)) • F k (rmsNormEps ε v)‖ ≤ (R / (L : ℝ)) * Real.sqrt (d : ℝ) := by
    intro k hk v
    simp only [F, dif_pos hk, tanhBlock, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hL_pos)]
    calc (1 / (L : ℝ)) * ‖matCLM (W ⟨k, hk⟩) (tanhVec (rmsNormEps ε v))‖
        ≤ (1 / (L : ℝ)) * (‖matCLM (W ⟨k, hk⟩)‖ * ‖tanhVec (rmsNormEps ε v)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ ≤ (1 / (L : ℝ)) * (R * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW ⟨k, hk⟩))
              (norm_tanhVec_le_sqrt_d _) (norm_nonneg _) hR_pos.le) (by positivity)
      _ = (R / (L : ℝ)) * Real.sqrt (d : ℝ) := by ring
  have hnorm_lo : ∀ ℓ ≤ L, (1 - R) * Real.sqrt (d : ℝ) ≤ ‖preNormTanhState ε x₀ W ℓ‖ := by
    have hdrift : ∀ ℓ ≤ L, ‖preNormTanhState ε x₀ W ℓ - x₀‖ ≤
        ((ℓ : ℝ) / (L : ℝ)) * R * Real.sqrt (d : ℝ) := by
      intro ℓ hℓ
      induction ℓ with
      | zero => simp [preNormTanhState, preNormEpsState]
      | succ k ih =>
        have hk : k < L := by omega
        have hst : preNormTanhState ε x₀ W (k + 1) - x₀ =
            (preNormTanhState ε x₀ W k - x₀) +
              (1 / (L : ℝ)) • F k (rmsNormEps ε (preNormTanhState ε x₀ W k)) := by
          dsimp only [preNormTanhState, preNormEpsState, F]; abel
        rw [hst]
        calc ‖_ + _‖ ≤ ‖preNormTanhState ε x₀ W k - x₀‖ +
                ‖(1 / (L : ℝ)) • F k (rmsNormEps ε (preNormTanhState ε x₀ W k))‖ := norm_add_le _ _
          _ ≤ ((k : ℝ) / (L : ℝ)) * R * Real.sqrt (d : ℝ) + (R / (L : ℝ)) * Real.sqrt (d : ℝ) :=
              add_le_add (ih hk.le) (hnorm_step_bd k hk _)
          _ = (((k + 1 : ℕ) : ℝ) / (L : ℝ)) * R * Real.sqrt (d : ℝ) := by push_cast; ring
    intro ℓ hℓ
    have hℓ_le : (ℓ : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one hL_pos]; exact_mod_cast hℓ
    have h1 := hdrift ℓ hℓ
    have h2 : ((ℓ : ℝ) / (L : ℝ)) * R * Real.sqrt (d : ℝ) ≤ R * Real.sqrt (d : ℝ) := by
      calc ((ℓ : ℝ) / (L : ℝ)) * R * Real.sqrt (d : ℝ)
          ≤ 1 * R * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hℓ_le hR_pos.le) (Real.sqrt_nonneg _)
        _ = R * Real.sqrt (d : ℝ) := by ring
    have htri : ‖x₀‖ - ‖preNormTanhState ε x₀ W ℓ - x₀‖ ≤ ‖preNormTanhState ε x₀ W ℓ‖ := by
      have := norm_sub_norm_le x₀ (x₀ - preNormTanhState ε x₀ W ℓ)
      rw [sub_sub_cancel, norm_sub_rev] at this; exact this
    linarith
  have hDF_lip : ∀ k < L, ‖DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))‖ ≤ R := by
    intro k hk
    simp only [DF, dif_pos hk, tanhBlockDeriv]
    calc ‖(matCLM (W ⟨k, hk⟩)).comp (tanhVecDeriv _)‖
        ≤ ‖matCLM (W ⟨k, hk⟩)‖ * ‖tanhVecDeriv _‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ R * 1 := mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW ⟨k, hk⟩))
            (tanhVecDeriv_opNorm_le_one _) (norm_nonneg _) hR_pos.le
      _ = R := mul_one R
  have hcond := preNormEps_inv_depth_uniform_conditioning hd hL hε hc0_pos hR_pos.le F DF x₀
    hγ_lt (fun k hk => by
      have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hnorm_lo k hk.le) 2
      rw [mul_pow, Real.sq_sqrt hd_pos.le] at this; exact this) hDF_lip
  have hgrad_bd : ∀ ℓ : Fin L,
      ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ ≤
        frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ∧
      frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ≤
        (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖preNormTanhState ε x₀ W L - yStar‖ := by
    intro ℓ
    let hℓ := preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ.val
    let r := preNormTanhState ε x₀ W L - yStar
    let J := preNormEpsJac ε (1 / (L : ℝ)) F DF (ℓ.val + 1) (L - 1 - ℓ.val)
      (preNormEpsState ε (1 / (L : ℝ)) F x₀ (ℓ.val + 1))
    have hsub_eq : L - (ℓ.val + 1) = L - 1 - ℓ.val := by omega
    have hJ_adj := (hcond (ℓ.val + 1) (by omega)).2 r
    rw [hsub_eq] at hJ_adj
    have hrn_norm_lo : Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) * Real.sqrt (d : ℝ) ≤
        ‖rmsNormEps ε hℓ‖ := by
      have hsq : (Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) * Real.sqrt (d : ℝ)) ^ 2 ≤
          ‖rmsNormEps ε hℓ‖ ^ 2 := by
        rw [(rmsNormEps_norm_sq_eq hd hε hℓ).1, mul_pow,
          Real.sq_sqrt (div_nonneg hc0_pos.le (by linarith)), Real.sq_sqrt hd_pos.le]
        have hh_sq : (1 - R) ^ 2 * (d : ℝ) ≤ ‖hℓ‖ ^ 2 := by
          have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hnorm_lo ℓ.val ℓ.isLt.le) 2
          rw [mul_pow, Real.sq_sqrt hd_pos.le] at this; exact this
        have hden_p : 0 < ‖hℓ‖ ^ 2 + (d : ℝ) * ε := by positivity
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) hden_p]
        have hmul := mul_le_mul_of_nonneg_left hh_sq (mul_nonneg hd_pos.le hε.le)
        linarith
      have hsr := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)] at hsr
    have hmv_nn : 0 ≤ mv := by dsimp only [mv]; positivity
    have hv_lo : mv * Real.sqrt (d : ℝ) ≤ ‖tanhVec (rmsNormEps ε hℓ)‖ := by
      have hle_sd : ‖rmsNormEps ε hℓ‖ ≤ Real.sqrt (d : ℝ) := by
        have hsr := Real.sqrt_le_sqrt (rmsNormEps_norm_sq_eq hd hε hℓ).2.le
        rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
      have htv := norm_tanhVec_ge_of_norm_le (rmsNormEps ε hℓ) hle_sd
      calc mv * Real.sqrt (d : ℝ)
          = (Real.sqrt ((1 - R) ^ 2 / ((1 - R) ^ 2 + ε)) * Real.sqrt (d : ℝ)) /
              Real.cosh (Real.sqrt (d : ℝ)) := by dsimp only [mv]; ring
        _ ≤ ‖rmsNormEps ε hℓ‖ / Real.cosh (Real.sqrt (d : ℝ)) :=
            div_le_div_of_nonneg_right hrn_norm_lo (Real.cosh_pos _).le
        _ ≤ ‖tanhVec (rmsNormEps ε hℓ)‖ := htv
    have hv_hi : ‖tanhVec (rmsNormEps ε hℓ)‖ ≤ Real.sqrt (d : ℝ) := norm_tanhVec_le_sqrt_d _
    have hgn : frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) =
        (1 / (L : ℝ)) * (‖ContinuousLinearMap.adjoint J r‖ * ‖tanhVec (rmsNormEps ε hℓ)‖) := by
      dsimp only [preNormTanhGrad, hℓ, r, J, F, DF, preNormTanhState]
      rw [frobNorm_smul, abs_of_pos (div_pos one_pos hL_pos), frobNorm_outerVec]
    rw [hgn]
    have hγ_nn : 0 ≤ 1 - γ := by dsimp only [γ]; linarith [hγ_lt]
    constructor
    · calc ((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖r‖
          = (1 / (L : ℝ)) * (((1 - γ) * ‖r‖) * (mv * Real.sqrt (d : ℝ))) := by ring
        _ ≤ (1 / (L : ℝ)) * (‖ContinuousLinearMap.adjoint J r‖ * ‖tanhVec (rmsNormEps ε hℓ)‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hJ_adj.1 hv_lo (by positivity) (norm_nonneg _)) (by positivity)
    · calc (1 / (L : ℝ)) * (‖ContinuousLinearMap.adjoint J r‖ * ‖tanhVec (rmsNormEps ε hℓ)‖)
          ≤ (1 / (L : ℝ)) * ((Real.exp γ * ‖r‖) * Real.sqrt (d : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hJ_adj.2 hv_hi (norm_nonneg _) (by positivity)) (by positivity)
        _ = (Real.exp γ * Real.sqrt (d : ℝ) / (L : ℝ)) * ‖r‖ := by ring
  have hpl : (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W ≤
      ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2 := by
    calc (2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) * preNormTanhLoss ε x₀ yStar W
        = (L : ℝ) * (((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) *
            ‖preNormTanhState ε x₀ W L - yStar‖) ^ 2 := by
          dsimp only [preNormTanhLoss]
          have h1 : (((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) *
              ‖preNormTanhState ε x₀ W L - yStar‖) ^ 2 =
              ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ) ^ 2 *
                ‖preNormTanhState ε x₀ W L - yStar‖ ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
          rw [h1]; field_simp [hL_pos.ne']
      _ = ∑ _ℓ : Fin L, (((1 - γ) * mv * Real.sqrt (d : ℝ) / (L : ℝ)) *
            ‖preNormTanhState ε x₀ W L - yStar‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2 :=
          Finset.sum_le_sum fun ℓ _ => pow_le_pow_left₀ (by
            have hγ_nn : 0 ≤ 1 - γ := by dsimp only [γ]; linarith [hγ_lt]
            have hmv_nn : 0 ≤ mv := by dsimp only [mv]; positivity
            positivity) (hgrad_bd ℓ).1 2
  exact ⟨hnorm_lo, hcond, hgrad_bd, hpl⟩

private noncomputable def preNormLinSeq {d L : ℕ} (ε : ℝ) (x₀ : Euc d)
    (W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℕ → Euc d
  | 0 => 0
  | k + 1 =>
      let F := fun j => if hj : j < L then tanhBlock (W ⟨j, hj⟩) else fun _ => 0
      let DF := fun j z => if hj : j < L then tanhBlockDeriv (W ⟨j, hj⟩) z else 0
      let hkState := preNormEpsState ε (1 / (L : ℝ)) F x₀ k
      (ContinuousLinearMap.id ℝ (Euc d) + (1 / (L : ℝ)) •
        ((DF k (rmsNormEps ε hkState)).comp (rmsNormEpsDerivCLM ε hkState)))
        (preNormLinSeq ε x₀ W ΔW k) +
      if hk : k < L then
        (1 / (L : ℝ)) • matCLM (ΔW ⟨k, hk⟩) (tanhVec (rmsNormEps ε hkState))
      else 0

/-- **Exact Linearization Identity**: `⟨h_L - y*, lin_L⟩ = ∑_ℓ ⟨∇_{W_ℓ} L(W), ΔW_ℓ⟩_F`. -/
private lemma inner_lin_eq_sum_frobInner_grad {d L : ℕ} (ε : ℝ) (x₀ yStar : Euc d)
    (W ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    inner ℝ (preNormTanhState ε x₀ W L - yStar) (preNormLinSeq ε x₀ W ΔW L) =
      ∑ ℓ : Fin L, frobInner (preNormTanhGrad ε x₀ yStar W ℓ) (ΔW ℓ) := by
  let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
  let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
  let stepCLM (k : ℕ) : Euc d →L[ℝ] Euc d :=
    ContinuousLinearMap.id ℝ (Euc d) + (1 / (L : ℝ)) •
      ((DF k (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k))).comp
        (rmsNormEpsDerivCLM ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k)))
  have hjac_comp : ∀ m s : ℕ,
      preNormEpsJac ε (1 / (L : ℝ)) F DF m (s + 1) (preNormEpsState ε (1 / (L : ℝ)) F x₀ m) =
        (stepCLM (m + s)).comp
          (preNormEpsJac ε (1 / (L : ℝ)) F DF m s (preNormEpsState ε (1 / (L : ℝ)) F x₀ m)) := by
    intro m s
    induction s generalizing m with
    | zero =>
      dsimp only [preNormEpsJac, stepCLM]
      rw [Nat.add_zero]
      ext v; simp
    | succ s ih =>
      have h1 : preNormEpsState ε (1 / (L : ℝ)) F x₀ m +
          (1 / (L : ℝ)) • F m (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ m)) =
          preNormEpsState ε (1 / (L : ℝ)) F x₀ (m + 1) := rfl
      change (preNormEpsJac ε (1 / (L : ℝ)) F DF (m + 1) (s + 1)
          (preNormEpsState ε (1 / (L : ℝ)) F x₀ m +
            (1 / (L : ℝ)) • F m (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ m)))).comp
          (stepCLM m) =
        (stepCLM (m + (s + 1))).comp
          ((preNormEpsJac ε (1 / (L : ℝ)) F DF (m + 1) s
            (preNormEpsState ε (1 / (L : ℝ)) F x₀ m +
              (1 / (L : ℝ)) • F m (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ m)))).comp
            (stepCLM m))
      rw [h1, ih (m + 1), show m + 1 + s = m + (s + 1) by omega, ContinuousLinearMap.comp_assoc]
  have hlin_sum : ∀ m ≤ L,
      preNormLinSeq ε x₀ W ΔW m = ∑ k : Fin L,
        if k.val < m then
          preNormEpsJac ε (1 / (L : ℝ)) F DF (k.val + 1) (m - 1 - k.val)
            (preNormEpsState ε (1 / (L : ℝ)) F x₀ (k.val + 1))
            ((1 / (L : ℝ)) • matCLM (ΔW k)
              (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k.val))))
        else 0 := by
    intro m hm
    induction m with
    | zero => simp [preNormLinSeq]
    | succ s ih =>
      have hs : s < L := by omega
      have hsucc : preNormLinSeq ε x₀ W ΔW (s + 1) =
          stepCLM s (preNormLinSeq ε x₀ W ΔW s) +
            (1 / (L : ℝ)) • matCLM (ΔW ⟨s, hs⟩)
              (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ s))) := by
        simp only [preNormLinSeq, dif_pos hs, stepCLM, F, DF]
      rw [hsucc, ih hs.le, map_sum]
      have hterm : ∀ k : Fin L,
          stepCLM s (if k.val < s then
            preNormEpsJac ε (1 / (L : ℝ)) F DF (k.val + 1) (s - 1 - k.val)
              (preNormEpsState ε (1 / (L : ℝ)) F x₀ (k.val + 1))
              ((1 / (L : ℝ)) • matCLM (ΔW k)
                (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k.val))))
          else 0) +
          (if k = ⟨s, hs⟩ then
            (1 / (L : ℝ)) • matCLM (ΔW k)
              (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k.val)))
          else 0) =
          if k.val < s + 1 then
            preNormEpsJac ε (1 / (L : ℝ)) F DF (k.val + 1) (s - k.val)
              (preNormEpsState ε (1 / (L : ℝ)) F x₀ (k.val + 1))
              ((1 / (L : ℝ)) • matCLM (ΔW k)
                (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k.val))))
          else 0 := fun k => by
        by_cases hlt : k.val < s
        · have hne : k ≠ ⟨s, hs⟩ := fun h => absurd (congrArg Fin.val h) (Nat.ne_of_lt hlt)
          have hlt' : k.val < s + 1 := by omega
          rw [if_pos hlt, if_neg hne, add_zero, if_pos hlt']
          have h1 : s - k.val = (s - 1 - k.val) + 1 := by omega
          have h2 : (k.val + 1) + (s - 1 - k.val) = s := by omega
          rw [h1, hjac_comp (k.val + 1) (s - 1 - k.val), h2]; rfl
        · by_cases heq : k = ⟨s, hs⟩
          · subst heq; simp [preNormEpsJac]
          · have hlt' : ¬ k.val < s + 1 := by
              have : k.val ≠ s := fun h => heq (Fin.ext h); omega
            simp [hlt, heq, hlt']
      have hite : (1 / (L : ℝ)) • matCLM (ΔW ⟨s, hs⟩)
            (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ s))) =
          ∑ k : Fin L, if k = ⟨s, hs⟩ then
            (1 / (L : ℝ)) • matCLM (ΔW k)
              (tanhVec (rmsNormEps ε (preNormEpsState ε (1 / (L : ℝ)) F x₀ k.val)))
          else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ (⟨s, hs⟩ : Fin L)]; simp
      rw [hite, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hterm k
  rw [hlin_sum L le_rfl, inner_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [if_pos ℓ.isLt, ← ContinuousLinearMap.adjoint_inner_left]
  dsimp only [preNormTanhGrad]
  rw [inner_smul_right, inner_matCLM_eq_frobInner]
  simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  dsimp only [F, DF, preNormTanhState]
  refine Finset.sum_congr rfl fun p _ => by ring

set_option maxHeartbeats 600000 in
/-- **End-to-End Global Geometric GD Convergence for Pre-Norm `RMSNorm_ε` (`α = 1/L`) +
Zero-Bias `tanh` (ALL `d ≥ 1`, ALL `L ≥ 1`, ALL `t : ℕ`, NO Projection or Weight Decay!)**:
Starting from `W₀ = 0` with depth-scaled learning rate `η = η₀ * L` and `L`-independent target
residual `‖x₀ - y*‖ ≤ r₀(d, ε, R)`:
1. Every iterate stays strictly inside `‖W_t ℓ‖_F ≤ R` for ALL `t : ℕ` and ALL `ℓ < L`;
2. Loss converges geometrically at an **`L`-independent** rate `(1 - η₀ μ₀)^t` for ALL `t : ℕ`! -/
theorem preNorm_tanh_global_gd_convergence {d L : ℕ} {ε R η₀ : ℝ}
    (hd : 0 < d) (hL : 0 < L) (hε : 0 < ε) (hR_pos : 0 < R) (hR_lt : R < 1)
    (hγ_lt : R / Real.sqrt ((1 - R) ^ 2 + ε) < 1)
    (x₀ yStar : Euc d) (hx₀_lo : Real.sqrt (d : ℝ) ≤ ‖x₀‖)
    (hη₀_pos : 0 < η₀)
    (hη₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Lφ := 2 / Real.sqrt (c₀ + ε)
      let Kφ := 4 / (c₀ + ε) + 3 / ((c₀ + ε) * Real.sqrt (d : ℝ))
      let K1 := Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) + R * Kφ * Real.exp (4 * γ) * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      let Cpos := (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
        2 * Real.exp γ * K1 * Cs ^ 2
      η₀ * Cs ≤ 1 ∧ η₀ ≤ μ₀ / Cpos ∧ η₀ * μ₀ ≤ 1)
    (hr₀_le :
      let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
      let c₀ := (1 - R) ^ 2
      let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
      let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
      let Cs := Real.exp γ * Real.sqrt (d : ℝ)
      ‖x₀ - yStar‖ ≤ 1 ∧ (2 * Cs / μ₀) * ‖x₀ - yStar‖ ≤ R) :
    let γ := R / Real.sqrt ((1 - R) ^ 2 + ε)
    let c₀ := (1 - R) ^ 2
    let mv := Real.sqrt (c₀ / (c₀ + ε)) / Real.cosh (Real.sqrt (d : ℝ))
    let μ₀ := ((1 - γ) * mv) ^ 2 * (d : ℝ)
    let Wt := preNormTanhGD ε (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
    ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ R) ∧
      (∀ ℓ : Fin L,
        frobNorm (Wt t ℓ) ≤
          (2 * Real.exp γ * Real.sqrt (d : ℝ) / μ₀) * ‖x₀ - yStar‖) ∧
      preNormTanhLoss ε x₀ yStar (Wt t) ≤
        (1 - η₀ * μ₀) ^ t * preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0) := by
  intro γ c₀ mv μ₀ Wt
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hc0_pos : 0 < c₀ := by dsimp only [c₀]; nlinarith
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
  have hmv_pos : 0 < mv := by dsimp only [mv]; positivity
  have h1γ_pos : 0 < 1 - γ := by dsimp only [γ]; linarith
  have hμ₀_pos : 0 < μ₀ := by dsimp only [μ₀]; positivity
  set Lφ : ℝ := 2 / Real.sqrt (c₀ + ε)
  set Kφ : ℝ := 4 / (c₀ + ε) + 3 / ((c₀ + ε) * Real.sqrt (d : ℝ))
  set K1 : ℝ := Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) + R * Kφ * Real.exp (4 * γ) * (d : ℝ)
  set Cs : ℝ := Real.exp γ * Real.sqrt (d : ℝ)
  set Cpos : ℝ := (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
    2 * Real.exp γ * K1 * Cs ^ 2
  have hCpos_pos : 0 < Cpos := by positivity
  have hW0_state : ∀ ℓ : ℕ,
      preNormTanhState ε x₀ (fun _ : Fin L => (0 : Matrix (Fin d) (Fin d) ℝ)) ℓ = x₀ := by
    intro ℓ
    induction ℓ with
    | zero => rfl
    | succ k ih =>
      change preNormTanhState ε x₀ (fun _ : Fin L => (0 : Matrix (Fin d) (Fin d) ℝ)) k +
          (1 / (L : ℝ)) • (if hk : k < L then tanhBlock (0 : Matrix (Fin d) (Fin d) ℝ) else fun _ => 0)
            (rmsNormEps ε (preNormTanhState ε x₀ (fun _ : Fin L => (0 : Matrix (Fin d) (Fin d) ℝ)) k)) = x₀
      rw [ih]; split_ifs <;> simp [tanhBlock, matCLM_zero]
  have hW0_loss : preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0) = (1 / 2 : ℝ) * ‖x₀ - yStar‖ ^ 2 := by
    simp [preNormTanhLoss, hW0_state L]
  have hpow_gen : ∀ (c : ℝ), 0 ≤ c → ∀ k ≤ L, (1 + c / (L : ℝ)) ^ k ≤ Real.exp c :=
    fun c hc k hk => by
      have h1 : 1 + c / (L : ℝ) ≤ Real.exp (c / (L : ℝ)) := by
        linarith [Real.add_one_le_exp (c / (L : ℝ))]
      calc (1 + c / (L : ℝ)) ^ k
          ≤ (Real.exp (c / (L : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) / (L : ℝ) * c) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp c := Real.exp_le_exp.mpr (by
            have hk_le : (k : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hk)
            nlinarith)
  have htv_lip : ∀ z z' : Euc d, ‖tanhVec z' - tanhVec z‖ ≤ ‖z' - z‖ := fun z z' => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := tanhVec) (f' := tanhVecDeriv) (s := Set.univ) (C := 1)
      (fun u _ => (hasFDerivAt_tanhVec u).hasFDerivWithinAt)
      (fun u _ => tanhVecDeriv_opNorm_le_one u)
      convex_univ (Set.mem_univ z) (Set.mem_univ z')
    simpa only [one_mul] using hmvt
  have h1step : ∀ (W : Fin L → Matrix (Fin d) (Fin d) ℝ),
      (∀ ℓ : Fin L, frobNorm (W ℓ) ≤ R) →
      ‖preNormTanhState ε x₀ W L - yStar‖ ≤ 1 →
      (let W' := fun ℓ => W ℓ - (η₀ * (L : ℝ)) • preNormTanhGrad ε x₀ yStar W ℓ
       (∀ ℓ : Fin L, frobNorm (W' ℓ) ≤ R) →
       preNormTanhLoss ε x₀ yStar W' ≤ (1 - η₀ * μ₀) * preNormTanhLoss ε x₀ yStar W) := by
    intro W hW hr1 W' hW'
    have hbal := preNorm_tanh_ball_conditioning_and_balance hd hL hε hR_pos hR_lt hγ_lt
      x₀ yStar hx₀_lo W hW
    have hbal' := preNorm_tanh_ball_conditioning_and_balance hd hL hε hR_pos hR_lt hγ_lt
      x₀ yStar hx₀_lo W' hW'
    let ΔW : Fin L → Matrix (Fin d) (Fin d) ℝ :=
      fun ℓ => -(η₀ * (L : ℝ)) • preNormTanhGrad ε x₀ yStar W ℓ
    let r := preNormTanhState ε x₀ W L - yStar
    set s : ℝ := η₀ * Cs * ‖r‖
    have hΔW_le : ∀ ℓ : Fin L, frobNorm (ΔW ℓ) ≤ s := fun ℓ => by
      dsimp only [ΔW]
      rw [frobNorm_smul, abs_neg, abs_of_pos (mul_pos hη₀_pos hL_pos)]
      calc η₀ * (L : ℝ) * frobNorm (preNormTanhGrad ε x₀ yStar W ℓ)
          ≤ η₀ * (L : ℝ) * ((Cs / (L : ℝ)) * ‖r‖) :=
            mul_le_mul_of_nonneg_left (hbal.2.2.1 ℓ).2 (by positivity)
        _ = s := by dsimp only [s]; field_simp [hL_pos.ne']
    have hs_nn : 0 ≤ s := by positivity
    have hs_le1 : s ≤ 1 := by
      calc s = (η₀ * Cs) * ‖r‖ := rfl
        _ ≤ 1 * 1 := mul_le_mul hη₀_le.1 hr1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    let F := fun k => if hk : k < L then tanhBlock (W ⟨k, hk⟩) else fun _ => 0
    let DF := fun k z => if hk : k < L then tanhBlockDeriv (W ⟨k, hk⟩) z else 0
    let F' := fun k => if hk : k < L then tanhBlock (W' ⟨k, hk⟩) else fun _ => 0
    let h := fun ℓ => preNormEpsState ε (1 / (L : ℝ)) F x₀ ℓ
    let h' := fun ℓ => preNormEpsState ε (1 / (L : ℝ)) F' x₀ ℓ
    let dseq := fun ℓ => h' ℓ - h ℓ
    let lin : ℕ → Euc d := preNormLinSeq ε x₀ W ΔW
    let eseq := fun ℓ => dseq ℓ - lin ℓ
    have hnorm_sq_h : ∀ k ≤ L, c₀ * (d : ℝ) ≤ ‖h k‖ ^ 2 ∧ c₀ * (d : ℝ) ≤ ‖h' k‖ ^ 2 := fun k hk => by
      constructor
      · have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hbal.1 k hk) 2
        rw [mul_pow, Real.sq_sqrt hd_pos.le] at this; exact this
      · have := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (hbal'.1 k hk) 2
        rw [mul_pow, Real.sq_sqrt hd_pos.le] at this; exact this
    have hd_bd : ∀ ℓ ≤ L, ‖dseq ℓ‖ ≤ Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s := by
      have hrec : ∀ k ≤ L, ‖dseq k‖ ≤ (1 + 2 * γ / (L : ℝ)) ^ k *
          (((k : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s) := by
        intro k hk
        induction k with
        | zero => simp [dseq, h, h', preNormEpsState]
        | succ m ih =>
          have hm : m < L := by omega
          have hW_eq : W' ⟨m, hm⟩ = W ⟨m, hm⟩ + ΔW ⟨m, hm⟩ := by
            dsimp only [W', ΔW]; ext a c; simp [sub_eq_add_neg]
          have hstep_d : dseq (m + 1) = dseq m + (1 / (L : ℝ)) •
              (matCLM (ΔW ⟨m, hm⟩) (tanhVec (rmsNormEps ε (h' m))) +
               matCLM (W ⟨m, hm⟩) (tanhVec (rmsNormEps ε (h' m)) - tanhVec (rmsNormEps ε (h m)))) := by
            dsimp only [dseq, h, h', preNormEpsState, F, F']
            simp only [dif_pos hm, tanhBlock]
            rw [hW_eq, matCLM_add, ContinuousLinearMap.add_apply, map_sub]
            simp only [smul_add, smul_sub]; abel
          have h1 : ‖matCLM (ΔW ⟨m, hm⟩) (tanhVec (rmsNormEps ε (h' m)))‖ ≤
              Real.sqrt (d : ℝ) * s := by
            calc _ ≤ ‖matCLM (ΔW ⟨m, hm⟩)‖ * ‖tanhVec (rmsNormEps ε (h' m))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ s * Real.sqrt (d : ℝ) :=
                  mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hΔW_le ⟨m, hm⟩))
                    (norm_tanhVec_le_sqrt_d _) (norm_nonneg _) hs_nn
              _ = Real.sqrt (d : ℝ) * s := mul_comm _ _
          have h2 : ‖matCLM (W ⟨m, hm⟩) (tanhVec (rmsNormEps ε (h' m)) -
              tanhVec (rmsNormEps ε (h m)))‖ ≤ 2 * γ * ‖dseq m‖ := by
            have hrn := norm_rmsNormEps_sub_le_two hd hε hc0_pos (hnorm_sq_h m hm.le).1 (hnorm_sq_h m hm.le).2
            calc _ ≤ ‖matCLM (W ⟨m, hm⟩)‖ * ‖tanhVec (rmsNormEps ε (h' m)) - tanhVec (rmsNormEps ε (h m))‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ R * (Lφ * ‖dseq m‖) :=
                  mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW ⟨m, hm⟩))
                    ((htv_lip _ _).trans hrn) (norm_nonneg _) hR_pos.le
              _ = 2 * γ * ‖dseq m‖ := by dsimp only [Lφ, γ, c₀]; ring
          have hstep_n : ‖dseq (m + 1)‖ ≤ (1 + 2 * γ / (L : ℝ)) * ‖dseq m‖ +
              (1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s) := by
            rw [hstep_d]
            calc ‖dseq m + _‖ ≤ ‖dseq m‖ + ‖(1 / (L : ℝ)) • _‖ := norm_add_le _ _
              _ = ‖dseq m‖ + (1 / (L : ℝ)) * ‖_ + _‖ := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)]
              _ ≤ ‖dseq m‖ + (1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s + 2 * γ * ‖dseq m‖) :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left
                    ((norm_add_le _ _).trans (add_le_add h1 h2)) (by positivity))
              _ = (1 + 2 * γ / (L : ℝ)) * ‖dseq m‖ + (1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s) := by ring
          have h1_le_pow : (1 : ℝ) ≤ (1 + 2 * γ / (L : ℝ)) ^ (m + 1) :=
            one_le_pow₀ (by linarith [show 0 ≤ 2 * γ / (L : ℝ) by positivity])
          calc ‖dseq (m + 1)‖
              ≤ (1 + 2 * γ / (L : ℝ)) * ((1 + 2 * γ / (L : ℝ)) ^ m *
                  (((m : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s)) +
                  (1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s) :=
                hstep_n.trans (add_le_add
                  (mul_le_mul_of_nonneg_left (ih hm.le) (by positivity)) le_rfl)
            _ = (1 + 2 * γ / (L : ℝ)) ^ (m + 1) * (((m : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s) +
                  1 * ((1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s)) := by rw [pow_succ']; ring
            _ ≤ (1 + 2 * γ / (L : ℝ)) ^ (m + 1) * (((m : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s) +
                  (1 + 2 * γ / (L : ℝ)) ^ (m + 1) * ((1 / (L : ℝ)) * (Real.sqrt (d : ℝ) * s)) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_right h1_le_pow (by positivity))
            _ = (1 + 2 * γ / (L : ℝ)) ^ (m + 1) *
                  ((((m + 1 : ℕ) : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s) := by push_cast; ring
      intro ℓ hℓ
      have hℓ_le : (ℓ : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast hℓ)
      calc ‖dseq ℓ‖ ≤ (1 + 2 * γ / (L : ℝ)) ^ ℓ * (((ℓ : ℝ) / (L : ℝ)) * Real.sqrt (d : ℝ) * s) := hrec ℓ hℓ
        _ ≤ Real.exp (2 * γ) * (1 * Real.sqrt (d : ℝ) * s) :=
            mul_le_mul (hpow_gen (2 * γ) (by positivity) ℓ hℓ)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓ_le (by positivity)) hs_nn)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s := by ring
    have he_bd : ‖eseq L‖ ≤ Real.exp γ * K1 * s ^ 2 := by
      have hrec : ∀ k ≤ L, ‖eseq k‖ ≤ (1 + γ / (L : ℝ)) ^ k * (((k : ℝ) / (L : ℝ)) * K1 * s ^ 2) := by
        intro k hk
        induction k with
        | zero =>
          change ‖(h' 0 - h 0) - preNormLinSeq ε x₀ W ΔW 0‖ ≤ _
          simp [h, h', preNormEpsState, preNormLinSeq]
        | succ m ih =>
          have hm : m < L := by omega
          have hW_eq : W' ⟨m, hm⟩ = W ⟨m, hm⟩ + ΔW ⟨m, hm⟩ := by
            dsimp only [W', ΔW]; ext a c; simp [sub_eq_add_neg]
          let zm := rmsNormEps ε (h m)
          let zm' := rmsNormEps ε (h' m)
          let lz := rmsNormEpsDerivCLM ε (h m) (dseq m)
          let stepCLM := ContinuousLinearMap.id ℝ (Euc d) + (1 / (L : ℝ)) •
            ((DF m zm).comp (rmsNormEpsDerivCLM ε (h m)))
          have hstep_e : eseq (m + 1) = stepCLM (eseq m) +
              (1 / (L : ℝ)) • matCLM (ΔW ⟨m, hm⟩) (tanhVec zm' - tanhVec zm) +
              (1 / (L : ℝ)) • matCLM (W ⟨m, hm⟩) (tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz) := by
            have hlin_s : lin (m + 1) = stepCLM (lin m) +
                (1 / (L : ℝ)) • matCLM (ΔW ⟨m, hm⟩) (tanhVec zm) := by
              simp only [lin, preNormLinSeq, dif_pos hm, stepCLM, F, DF, h, zm]
            have hd_s : dseq (m + 1) = dseq m + (1 / (L : ℝ)) •
                (tanhBlock (W' ⟨m, hm⟩) zm' - tanhBlock (W ⟨m, hm⟩) zm) := by
              dsimp only [dseq, h, h', preNormEpsState, F, F', zm, zm']
              simp only [dif_pos hm, smul_sub]; abel
            change dseq (m + 1) - lin (m + 1) = _
            rw [hd_s, hlin_s]
            dsimp only [stepCLM, eseq, DF, tanhBlock, tanhBlockDeriv, lz]
            simp only [dif_pos hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
              ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_sub, smul_sub]
            rw [hW_eq, matCLM_add, ContinuousLinearMap.add_apply, smul_add]; abel
          have hstep_op : ‖stepCLM‖ ≤ 1 + γ / (L : ℝ) := by
            have hDF_le : ‖DF m zm‖ ≤ R := by
              simp only [DF, dif_pos hm, tanhBlockDeriv]
              calc _ ≤ ‖matCLM (W ⟨m, hm⟩)‖ * ‖tanhVecDeriv zm‖ := ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ R * 1 := mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW ⟨m, hm⟩))
                      (tanhVecDeriv_opNorm_le_one _) (norm_nonneg _) hR_pos.le
                _ = R := mul_one R
            have hrn_op : ‖rmsNormEpsDerivCLM ε (h m)‖ ≤ 1 / Real.sqrt (c₀ + ε) := by
              refine (rmsNormEpsDerivCLM_opNorm_le hd hε (h m)).trans ?_
              have hden : (c₀ + ε) * (d : ℝ) ≤ ‖h m‖ ^ 2 + (d : ℝ) * ε := by
                linarith [(hnorm_sq_h m hm.le).1]
              calc Real.sqrt (d : ℝ) / Real.sqrt (‖h m‖ ^ 2 + (d : ℝ) * ε)
                  ≤ Real.sqrt (d : ℝ) / Real.sqrt ((c₀ + ε) * (d : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hden)
                _ = 1 / Real.sqrt (c₀ + ε) := by
                    rw [Real.sqrt_mul (by linarith) (d : ℝ)]
                    field_simp [(Real.sqrt_pos.mpr hd_pos).ne',
                      (Real.sqrt_pos.mpr (by linarith : 0 < c₀ + ε)).ne']
            have hI : ‖ContinuousLinearMap.id ℝ (Euc d)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
            calc ‖stepCLM‖ ≤ ‖ContinuousLinearMap.id ℝ (Euc d)‖ +
                    (1 / (L : ℝ)) * (‖DF m zm‖ * ‖rmsNormEpsDerivCLM ε (h m)‖) := by
                  dsimp only [stepCLM]
                  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)]
                  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (by positivity)
              _ ≤ 1 + (1 / (L : ℝ)) * (R * (1 / Real.sqrt (c₀ + ε))) :=
                  add_le_add hI (mul_le_mul_of_nonneg_left
                    (mul_le_mul hDF_le hrn_op (norm_nonneg _) hR_pos.le) (by positivity))
              _ = 1 + γ / (L : ℝ) := by dsimp only [γ, c₀]; ring
          have hdm := hd_bd m hm.le
          have hrn_lip := norm_rmsNormEps_sub_le_two hd hε hc0_pos (hnorm_sq_h m hm.le).1 (hnorm_sq_h m hm.le).2
          have hE1 : ‖matCLM (ΔW ⟨m, hm⟩) (tanhVec zm' - tanhVec zm)‖ ≤
              Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s ^ 2 := by
            calc _ ≤ ‖matCLM (ΔW ⟨m, hm⟩)‖ * ‖tanhVec zm' - tanhVec zm‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ s * (Lφ * ‖dseq m‖) :=
                  mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hΔW_le ⟨m, hm⟩))
                    ((htv_lip zm zm').trans hrn_lip) (norm_nonneg _) hs_nn
              _ ≤ s * (Lφ * (Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdm (by positivity)) hs_nn
              _ = Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s ^ 2 := by ring
          have hE2 : ‖matCLM (W ⟨m, hm⟩) (tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz)‖ ≤
              R * Kφ * Real.exp (4 * γ) * (d : ℝ) * s ^ 2 := by
            have hrem_split : tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz =
                (tanhVec (zm + (zm' - zm)) - tanhVec zm - tanhVecDeriv zm (zm' - zm)) +
                tanhVecDeriv zm (zm' - zm - lz) := by
              simp only [add_sub_cancel, map_sub]; abel
            have htv_rem : ‖tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz‖ ≤ Kφ * ‖dseq m‖ ^ 2 := by
              rw [hrem_split]
              have hA := norm_tanhVec_taylor_rem_le zm (zm' - zm)
              have hB : ‖zm' - zm‖ ^ 2 ≤ (4 / (c₀ + ε)) * ‖dseq m‖ ^ 2 := by
                have := pow_le_pow_left₀ (norm_nonneg _) hrn_lip 2
                have hsq : Lφ ^ 2 = 4 / (c₀ + ε) := by
                  dsimp only [Lφ]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
                rwa [mul_pow, hsq] at this
              have hC := (ContinuousLinearMap.le_opNorm (tanhVecDeriv zm) (zm' - zm - lz)).trans
                (mul_le_mul_of_nonneg_right (tanhVecDeriv_opNorm_le_one zm) (norm_nonneg _))
              have hD := norm_rmsNormEps_taylor_rem_le hd hε hc0_pos (hnorm_sq_h m hm.le).1 (hnorm_sq_h m hm.le).2
              calc ‖_ + _‖ ≤ ‖tanhVec (zm + (zm' - zm)) - tanhVec zm - tanhVecDeriv zm (zm' - zm)‖ +
                      ‖tanhVecDeriv zm (zm' - zm - lz)‖ := norm_add_le _ _
                _ ≤ ‖zm' - zm‖ ^ 2 + ‖zm' - zm - lz‖ := add_le_add hA (by linarith)
                _ ≤ (4 / (c₀ + ε)) * ‖dseq m‖ ^ 2 +
                      (3 / ((c₀ + ε) * Real.sqrt (d : ℝ))) * ‖dseq m‖ ^ 2 := add_le_add hB hD
                _ = Kφ * ‖dseq m‖ ^ 2 := by dsimp only [Kφ]; ring
            have hdm_sq : ‖dseq m‖ ^ 2 ≤ Real.exp (4 * γ) * (d : ℝ) * s ^ 2 := by
              have := pow_le_pow_left₀ (norm_nonneg _) hdm 2
              have he4 : Real.exp (2 * γ) ^ 2 = Real.exp (4 * γ) := by
                rw [sq, ← Real.exp_add]; congr 1; ring
              rw [mul_pow, mul_pow, he4, Real.sq_sqrt hd_pos.le] at this; exact this
            calc _ ≤ ‖matCLM (W ⟨m, hm⟩)‖ * ‖tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ R * (Kφ * ‖dseq m‖ ^ 2) :=
                  mul_le_mul ((matCLM_opNorm_le_frobNorm _).trans (hW ⟨m, hm⟩))
                    htv_rem (norm_nonneg _) hR_pos.le
              _ ≤ R * (Kφ * (Real.exp (4 * γ) * (d : ℝ) * s ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdm_sq (by positivity)) hR_pos.le
              _ = R * Kφ * Real.exp (4 * γ) * (d : ℝ) * s ^ 2 := by ring
          have h1_le_pow : (1 : ℝ) ≤ (1 + γ / (L : ℝ)) ^ (m + 1) :=
            one_le_pow₀ (by linarith [show 0 ≤ γ / (L : ℝ) by positivity])
          rw [hstep_e]
          calc ‖stepCLM (eseq m) + _ + _‖
              ≤ ‖stepCLM (eseq m)‖ + ((1 / (L : ℝ)) * (K1 * s ^ 2)) := by
                have htri := (norm_add_le
                  (stepCLM (eseq m) + (1 / (L : ℝ)) • matCLM (ΔW ⟨m, hm⟩) (tanhVec zm' - tanhVec zm))
                  ((1 / (L : ℝ)) • matCLM (W ⟨m, hm⟩) (tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz))).trans
                  (add_le_add (norm_add_le (stepCLM (eseq m))
                    ((1 / (L : ℝ)) • matCLM (ΔW ⟨m, hm⟩) (tanhVec zm' - tanhVec zm))) le_rfl)
                simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL_pos)] at htri
                have hsum : (1 / (L : ℝ)) * ‖matCLM (ΔW ⟨m, hm⟩) (tanhVec zm' - tanhVec zm)‖ +
                    (1 / (L : ℝ)) * ‖matCLM (W ⟨m, hm⟩) (tanhVec zm' - tanhVec zm - tanhVecDeriv zm lz)‖ ≤
                    (1 / (L : ℝ)) * (K1 * s ^ 2) := by
                  have hK : K1 * s ^ 2 = Lφ * Real.exp (2 * γ) * Real.sqrt (d : ℝ) * s ^ 2 +
                      R * Kφ * Real.exp (4 * γ) * (d : ℝ) * s ^ 2 := by dsimp only [K1]; ring
                  rw [hK]; linarith [mul_le_mul_of_nonneg_left (add_le_add hE1 hE2) (by positivity : 0 ≤ 1 / (L : ℝ))]
                linarith
            _ ≤ (1 + γ / (L : ℝ)) * ‖eseq m‖ + (1 / (L : ℝ)) * (K1 * s ^ 2) :=
                add_le_add ((ContinuousLinearMap.le_opNorm stepCLM _).trans
                  (mul_le_mul_of_nonneg_right hstep_op (norm_nonneg _))) le_rfl
            _ ≤ (1 + γ / (L : ℝ)) * ((1 + γ / (L : ℝ)) ^ m * (((m : ℝ) / (L : ℝ)) * K1 * s ^ 2)) +
                  (1 + γ / (L : ℝ)) ^ (m + 1) * ((1 / (L : ℝ)) * K1 * s ^ 2) :=
                add_le_add (mul_le_mul_of_nonneg_left (ih hm.le) (by positivity))
                  (by have := mul_le_mul_of_nonneg_right h1_le_pow (show 0 ≤ (1 / (L : ℝ)) * K1 * s ^ 2 by positivity); linarith)
            _ = (1 + γ / (L : ℝ)) ^ (m + 1) * ((((m + 1 : ℕ) : ℝ) / (L : ℝ)) * K1 * s ^ 2) := by
                rw [pow_succ']; push_cast; ring
      have hL_pow := hpow_gen γ hγ_nn L le_rfl
      calc ‖eseq L‖ ≤ (1 + γ / (L : ℝ)) ^ L * (((L : ℝ) / (L : ℝ)) * K1 * s ^ 2) := hrec L le_rfl
        _ = (1 + γ / (L : ℝ)) ^ L * (K1 * s ^ 2) := by rw [div_self hL_pos.ne', one_mul]
        _ ≤ Real.exp γ * (K1 * s ^ 2) := mul_le_mul_of_nonneg_right hL_pow (by positivity)
        _ = Real.exp γ * K1 * s ^ 2 := by ring
    have hd_L_norm : ‖dseq L‖ ≤ (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) * s := by
      have h1 := hd_bd L le_rfl
      have hnn : 0 ≤ Real.exp γ * K1 * s := by positivity
      linarith
    have hinner_lin : inner ℝ r (lin L) = -(η₀ * (L : ℝ)) * ∑ ℓ : Fin L, frobNorm (preNormTanhGrad ε x₀ yStar W ℓ) ^ 2 := by
      rw [inner_lin_eq_sum_frobInner_grad ε x₀ yStar W ΔW, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      dsimp only [ΔW]
      rw [frobNorm_sq, frobInner_eq_sum, frobInner_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by simp only [Matrix.smul_apply, smul_eq_mul]; ring
    have hloss_exp : preNormTanhLoss ε x₀ yStar W' =
        preNormTanhLoss ε x₀ yStar W + inner ℝ r (lin L) + inner ℝ r (eseq L) +
          (1 / 2 : ℝ) * ‖dseq L‖ ^ 2 := by
      dsimp only [preNormTanhLoss, r, dseq, eseq, h, h', preNormTanhState]
      rw [show preNormEpsState ε (1 / (L : ℝ)) F' x₀ L - yStar =
          (preNormEpsState ε (1 / (L : ℝ)) F x₀ L - yStar) +
            (preNormEpsState ε (1 / (L : ℝ)) F' x₀ L - preNormEpsState ε (1 / (L : ℝ)) F x₀ L) by abel,
        norm_add_sq_real]
      have hlin_split : inner ℝ (preNormEpsState ε (1 / (L : ℝ)) F x₀ L - yStar)
            (preNormEpsState ε (1 / (L : ℝ)) F' x₀ L - preNormEpsState ε (1 / (L : ℝ)) F x₀ L) =
          inner ℝ (preNormEpsState ε (1 / (L : ℝ)) F x₀ L - yStar) (lin L) +
          inner ℝ (preNormEpsState ε (1 / (L : ℝ)) F x₀ L - yStar)
            (preNormEpsState ε (1 / (L : ℝ)) F' x₀ L - preNormEpsState ε (1 / (L : ℝ)) F x₀ L - lin L) := by
        rw [← inner_add_right, add_sub_cancel]
      rw [hlin_split]; ring
    have hneg_term : inner ℝ r (lin L) ≤ -2 * η₀ * μ₀ * preNormTanhLoss ε x₀ yStar W := by
      rw [hinner_lin]
      have hpl := hbal.2.2.2
      have := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ η₀ * (L : ℝ))
      have hsimp : η₀ * (L : ℝ) * ((2 * ((1 - γ) * mv) ^ 2 * (d : ℝ) / (L : ℝ)) *
          preNormTanhLoss ε x₀ yStar W) = 2 * η₀ * μ₀ * preNormTanhLoss ε x₀ yStar W := by
        dsimp only [μ₀]; field_simp [hL_pos.ne']
      linarith
    have hpos_term : inner ℝ r (eseq L) + (1 / 2 : ℝ) * ‖dseq L‖ ^ 2 ≤
        η₀ ^ 2 * Cpos * preNormTanhLoss ε x₀ yStar W := by
      have hE_in : inner ℝ r (eseq L) ≤ ‖r‖ * (Real.exp γ * K1 * s ^ 2) :=
        (real_inner_le_norm r (eseq L)).trans (mul_le_mul_of_nonneg_left he_bd (norm_nonneg r))
      have hE_in' : ‖r‖ * (Real.exp γ * K1 * s ^ 2) ≤ Real.exp γ * K1 * Cs ^ 2 * η₀ ^ 2 * ‖r‖ ^ 2 := by
        have h1 : ‖r‖ * s ^ 2 ≤ s ^ 2 := mul_le_of_le_one_left (sq_nonneg s) hr1
        have h2 : s ^ 2 = Cs ^ 2 * η₀ ^ 2 * ‖r‖ ^ 2 := by dsimp only [s]; ring
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.exp γ * K1)
        rw [h2] at this; linarith
      have hd_sq : (1 / 2 : ℝ) * ‖dseq L‖ ^ 2 ≤
          (1 / 2 : ℝ) * ((Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 *
            η₀ ^ 2 * ‖r‖ ^ 2) := by
        have := pow_le_pow_left₀ (norm_nonneg _) hd_L_norm 2
        have h2 : ((Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) * s) ^ 2 =
            (Real.exp (2 * γ) * Real.sqrt (d : ℝ) + Real.exp γ * K1) ^ 2 * Cs ^ 2 *
              η₀ ^ 2 * ‖r‖ ^ 2 := by dsimp only [s]; ring
        linarith
      have hL_eq : preNormTanhLoss ε x₀ yStar W = (1 / 2 : ℝ) * ‖r‖ ^ 2 := rfl
      dsimp only [Cpos]
      rw [hL_eq]; linarith
    have hη_Cpos : η₀ ^ 2 * Cpos ≤ η₀ * μ₀ := by
      have h := mul_le_mul_of_nonneg_left hη₀_le.2.1 hη₀_pos.le
      have h2 := mul_le_mul_of_nonneg_right h hCpos_pos.le
      have hs1 : η₀ * (μ₀ / Cpos) * Cpos = η₀ * μ₀ := by field_simp [hCpos_pos.ne']
      linarith
    have hL_nn : 0 ≤ preNormTanhLoss ε x₀ yStar W := by dsimp only [preNormTanhLoss]; positivity
    rw [hloss_exp]
    have := mul_le_mul_of_nonneg_right hη_Cpos hL_nn
    linarith
  -- Induction on `t : ℕ` proving simultaneous ball invariance + geometric loss decay!
  have hind : ∀ t : ℕ,
      (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ (2 * Cs / μ₀) * ‖x₀ - yStar‖ * (1 - (1 - η₀ * μ₀ / 2) ^ t)) ∧
      preNormTanhLoss ε x₀ yStar (Wt t) ≤ (1 - η₀ * μ₀) ^ t * preNormTanhLoss ε x₀ yStar (fun _ : Fin L => 0) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun ℓ => ?_, by simp [Wt, preNormTanhGD]⟩
      simp [Wt, preNormTanhGD, frobNorm, frobInner_eq_sum]
    | succ k ih =>
      have hWk_ball : ∀ ℓ : Fin L, frobNorm (Wt k ℓ) ≤ R := fun ℓ => by
        have h1 := (ih.1 ℓ).trans
          (mul_le_of_le_one_right (by positivity)
            (by linarith [pow_nonneg (show 0 ≤ 1 - η₀ * μ₀ / 2 by linarith [hη₀_le.2.2]) k]))
        exact h1.trans hr₀_le.2
      have hrt_le : ‖preNormTanhState ε x₀ (Wt k) L - yStar‖ ≤ (1 - η₀ * μ₀ / 2) ^ k * ‖x₀ - yStar‖ := by
        have hsq : ‖preNormTanhState ε x₀ (Wt k) L - yStar‖ ^ 2 ≤
            ((1 - η₀ * μ₀ / 2) ^ k * ‖x₀ - yStar‖) ^ 2 := by
          have h1 : (1 - η₀ * μ₀) ≤ (1 - η₀ * μ₀ / 2) ^ 2 := by nlinarith [sq_nonneg (η₀ * μ₀)]
          have h2 : (1 - η₀ * μ₀) ^ k ≤ ((1 - η₀ * μ₀ / 2) ^ k) ^ 2 := by
            rw [← pow_mul, mul_comm k 2, pow_mul]
            exact pow_le_pow_left₀ (by linarith [hη₀_le.2.2]) h1 k
          have hloss_k := ih.2
          rw [hW0_loss] at hloss_k
          dsimp only [preNormTanhLoss] at hloss_k
          rw [mul_pow]
          have := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x₀ - yStar‖)
          linarith
        have hsr := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _),
          Real.sqrt_sq (mul_nonneg (pow_nonneg (by linarith [hη₀_le.2.2]) k) (norm_nonneg _))] at hsr
      have hrt_le1 : ‖preNormTanhState ε x₀ (Wt k) L - yStar‖ ≤ 1 :=
        hrt_le.trans ((mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (by linarith [hη₀_le.2.2]) (by linarith [mul_pos hη₀_pos hμ₀_pos]))).trans hr₀_le.1)
      have hbal_k := preNorm_tanh_ball_conditioning_and_balance hd hL hε hR_pos hR_lt hγ_lt
        x₀ yStar hx₀_lo (Wt k) hWk_ball
      have hWk1_dist : ∀ ℓ : Fin L,
          frobNorm (Wt (k + 1) ℓ) ≤ (2 * Cs / μ₀) * ‖x₀ - yStar‖ * (1 - (1 - η₀ * μ₀ / 2) ^ (k + 1)) := by
        intro ℓ
        have hstep_eq : Wt (k + 1) ℓ = Wt k ℓ + (-(η₀ * (L : ℝ))) • preNormTanhGrad ε x₀ yStar (Wt k) ℓ := by
          dsimp only [Wt, preNormTanhGD]; ext a c; simp [sub_eq_add_neg]
        have hgrad_k : η₀ * (L : ℝ) * frobNorm (preNormTanhGrad ε x₀ yStar (Wt k) ℓ) ≤
            η₀ * Cs * ((1 - η₀ * μ₀ / 2) ^ k * ‖x₀ - yStar‖) := by
          calc η₀ * (L : ℝ) * frobNorm (preNormTanhGrad ε x₀ yStar (Wt k) ℓ)
              ≤ η₀ * (L : ℝ) * ((Cs / (L : ℝ)) * ‖preNormTanhState ε x₀ (Wt k) L - yStar‖) :=
                mul_le_mul_of_nonneg_left (hbal_k.2.2.1 ℓ).2 (by positivity)
            _ = η₀ * Cs * ‖preNormTanhState ε x₀ (Wt k) L - yStar‖ := by field_simp [hL_pos.ne']
            _ ≤ η₀ * Cs * ((1 - η₀ * μ₀ / 2) ^ k * ‖x₀ - yStar‖) :=
                mul_le_mul_of_nonneg_left hrt_le (by positivity)
        rw [hstep_eq]
        calc frobNorm _ ≤ frobNorm (Wt k ℓ) +
                frobNorm ((-(η₀ * (L : ℝ))) • preNormTanhGrad ε x₀ yStar (Wt k) ℓ) := frobNorm_add_le _ _
          _ = frobNorm (Wt k ℓ) + η₀ * (L : ℝ) * frobNorm (preNormTanhGrad ε x₀ yStar (Wt k) ℓ) := by
              rw [frobNorm_smul, abs_neg, abs_of_pos (mul_pos hη₀_pos hL_pos)]
          _ ≤ (2 * Cs / μ₀) * ‖x₀ - yStar‖ * (1 - (1 - η₀ * μ₀ / 2) ^ k) +
                η₀ * Cs * ((1 - η₀ * μ₀ / 2) ^ k * ‖x₀ - yStar‖) := add_le_add (ih.1 ℓ) hgrad_k
          _ = (2 * Cs / μ₀) * ‖x₀ - yStar‖ * (1 - (1 - η₀ * μ₀ / 2) ^ (k + 1)) := by
              rw [pow_succ]; field_simp [hμ₀_pos.ne']; ring
      have hWk1_ball : ∀ ℓ : Fin L, frobNorm (Wt (k + 1) ℓ) ≤ R := fun ℓ =>
        (hWk1_dist ℓ).trans
          ((mul_le_of_le_one_right (by positivity)
            (by linarith [pow_nonneg (show 0 ≤ 1 - η₀ * μ₀ / 2 by linarith [hη₀_le.2.2]) (k + 1)])).trans hr₀_le.2)
      have hloss_k1 := (h1step (Wt k) hWk_ball hrt_le1 hWk1_ball).trans
        (mul_le_mul_of_nonneg_left ih.2 (by linarith [hη₀_le.2.2]))
      refine ⟨hWk1_dist, ?_⟩
      rwa [← mul_assoc, ← pow_succ'] at hloss_k1
  intro t
  have hd_t : ∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ (2 * Cs / μ₀) * ‖x₀ - yStar‖ := fun ℓ =>
    ((hind t).1 ℓ).trans (mul_le_of_le_one_right (by positivity)
      (by linarith [pow_nonneg (show 0 ≤ 1 - η₀ * μ₀ / 2 by linarith [hη₀_le.2.2]) t]))
  exact ⟨fun ℓ => (hd_t ℓ).trans hr₀_le.2, by simpa only [Cs, mul_assoc] using hd_t, (hind t).2⟩

/-! ### 5. Concrete Witness (`d = 2, ε = 1/4, x₀ = (1, 1)`, ALL Depths `L ≥ 1`) -/

/-- **Concrete Zero-Bias `tanh` + Real `RMSNorm_ε` Pre-Norm vs. Post-Norm Trained GD Dichotomy**:
On `ℝ²` (`d = 2, ε = 1/4, x₀ = (1, 1)`) for **ALL depths `L ≥ 1`**:
1. **Post-Norm (`α = 1, s = 20, ρ = 1/2`)**: on the large ball `‖W_t ℓ - 20 • I₂‖_F ≤ 1/2`
   (20× larger than `A36`'s `δ ≤ 1/40`!), zero-bias `tanh` saturation freezes early layers
   exponentially at rate `q ≤ 19/20 < 1` along any `T`-step GD trajectory;
2. **Pre-Norm (`α = 1/L, R = 2/5`)**: satisfies `γ = (2/5) / √(61/100) < 4/7 < 1`, maintains
   uniform `[3/7, e^{4/7}]` forward/adjoint conditioning across all `L` layers, and converges
   globally geometrically from `W₀ = 0` inside `‖W_t ℓ‖_F ≤ 2/5` for ALL `t : ℕ` and ALL `L ≥ 1`! -/
theorem a41_trained_tanh_pre_post_witness :
    let x₀ : Euc 2 := WithLp.toLp 2 ![1, 1]
    (∀ (L T : ℕ) (η : ℝ) (yStar : Euc 2) (W₀ : Fin L → Matrix (Fin 2) (Fin 2) ℝ),
      0 ≤ η →
      (∀ t < T, ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t ℓ -
          (20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2) →
      ∀ ℓ : Fin L,
        frobNorm (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ T ℓ - W₀ ℓ) ≤
          η * (T : ℝ) * ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) ∧
    ((2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4) < 4 / 7) ∧
    (∀ (L : ℕ), 0 < L →
      ∃ (η₀ r₀ : ℝ), 0 < η₀ ∧ 0 < r₀ ∧
        ∀ yStar : Euc 2, ‖x₀ - yStar‖ ≤ r₀ →
          let γ := (2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4)
          let c₀ := (1 - (2 / 5 : ℝ)) ^ 2
          let mv := Real.sqrt (c₀ / (c₀ + 1 / 4)) / Real.cosh (Real.sqrt 2)
          let μ₀ := ((1 - γ) * mv) ^ 2 * 2
          let Wt := preNormTanhGD (1 / 4) (η₀ * (L : ℝ)) x₀ yStar (fun _ => 0)
          ∀ t : ℕ,
            (∀ ℓ : Fin L, frobNorm (Wt t ℓ) ≤ 2 / 5) ∧
            preNormTanhLoss (1 / 4) x₀ yStar (Wt t) ≤
              (1 - η₀ * μ₀) ^ t * preNormTanhLoss (1 / 4) x₀ yStar (fun _ : Fin L => 0)) := by
  intro x₀
  refine ⟨?_, ?_, ?_⟩
  · intro L T η yStar W₀ hη hstay ℓ
    have hball_t : ∀ t < T,
        let Wt := postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t
        let F := fun k => if hk : k < L then tanhBlock (Wt ⟨k, hk⟩) else fun _ => 0
        (∀ k (hk : k < L),
          (1 + 1 ^ 2 * (133 / 10 : ℝ) ^ 2) * (2 : ℝ) ≤
            ‖postNormEpsState (1 / 4) 1 F x₀ k + (1 : ℝ) • F k (postNormEpsState (1 / 4) 1 F x₀ k)‖ ^ 2 +
              (2 : ℝ) * (1 / 4) ∧
          ‖tanhBlockDeriv (Wt ⟨k, hk⟩) (postNormEpsState (1 / 4) 1 F x₀ k)‖ ≤ (1158 : ℝ) / 100) := by
      intro t ht
      have hs := (postNorm_tanh_saturated_ball_freezing
        (postNormTanhGD (1 / 4) 1 η x₀ yStar W₀ t) (hstay t ht)).2.1
      simpa only [one_pow, one_mul, one_smul] using hs
    have hfr := (postNorm_tanh_gd_early_layer_freezing (d := 2) (L := L) (T := T)
      (ε := 1 / 4) (α := 1) (b := 133 / 10) (L_F := 1158 / 100) (η := η)
      (by omega) (by norm_num) (by norm_num) (by norm_num) hη x₀ yStar W₀
      (fun t ht k hk => (hball_t t ht k hk).1)
      (fun t ht k hk => (hball_t t ht k hk).2) ℓ).2
    have hq_le : (1 + 1 * ((1158 : ℝ) / 100)) / Real.sqrt (1 + 1 ^ 2 * (133 / 10 : ℝ) ^ 2) ≤ 19 / 20 := by
      have hsq : ((1 + (1158 : ℝ) / 100) / ((19 : ℝ) / 20)) ^ 2 ≤ 1 + (133 / 10 : ℝ) ^ 2 := by norm_num
      have hsr := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by norm_num)] at hsr
      simp only [one_pow, one_mul]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hq_le (L - 1 - ℓ.val)
    refine hfr.trans ?_
    have hcoef_nn : 0 ≤ η * (T : ℝ) * (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) *
        Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖) := by positivity
    calc η * (T : ℝ) * ((1 + 1 * (1158 / 100 : ℝ)) / Real.sqrt (1 + 1 ^ 2 * (133 / 10 : ℝ) ^ 2)) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + 1 ^ 2 * (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)
        = (η * (T : ℝ) * (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) *
            ((1 + 1 * (1158 / 100 : ℝ)) / Real.sqrt (1 + 1 ^ 2 * (133 / 10 : ℝ) ^ 2)) ^ (L - 1 - ℓ.val) := by
          simp only [one_pow, one_mul]; ring
      _ ≤ (η * (T : ℝ) * (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖)) *
            ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) :=
          mul_le_mul_of_nonneg_left hpow hcoef_nn
      _ = η * (T : ℝ) * ((19 : ℝ) / 20) ^ (L - 1 - ℓ.val) *
            (1 / Real.sqrt (1 + (133 / 10 : ℝ) ^ 2)) * Real.sqrt 2 * (Real.sqrt 2 + ‖yStar‖) := by ring
  · rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (((2 : ℝ) / 5) / (4 / 7)) ^ 2 < (1 - (2 : ℝ) / 5) ^ 2 + 1 / 4 := by norm_num
    have hsr := Real.sqrt_lt_sqrt (by norm_num) hsq
    rw [Real.sqrt_sq (by norm_num)] at hsr
    linarith
  · intro L hL
    let γ : ℝ := (2 / 5 : ℝ) / Real.sqrt ((1 - (2 / 5 : ℝ)) ^ 2 + 1 / 4)
    let c₀ : ℝ := (1 - (2 / 5 : ℝ)) ^ 2
    let mv : ℝ := Real.sqrt (c₀ / (c₀ + 1 / 4)) / Real.cosh (Real.sqrt 2)
    let μ₀ : ℝ := ((1 - γ) * mv) ^ 2 * 2
    let Lφ : ℝ := 2 / Real.sqrt (c₀ + 1 / 4)
    let Kφ : ℝ := 4 / (c₀ + 1 / 4) + 3 / ((c₀ + 1 / 4) * Real.sqrt 2)
    let K1 : ℝ := Lφ * Real.exp (2 * γ) * Real.sqrt 2 + (2 / 5 : ℝ) * Kφ * Real.exp (4 * γ) * 2
    let Cs : ℝ := Real.exp γ * Real.sqrt 2
    let Cpos : ℝ := (Real.exp (2 * γ) * Real.sqrt 2 + Real.exp γ * K1) ^ 2 * Cs ^ 2 +
      2 * Real.exp γ * K1 * Cs ^ 2
    have hγ_lt : γ < 1 := by
      have : γ < 4 / 7 := by
        dsimp only [γ]
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq : (((2 : ℝ) / 5) / (4 / 7)) ^ 2 < (1 - (2 : ℝ) / 5) ^ 2 + 1 / 4 := by norm_num
        have hsr := Real.sqrt_lt_sqrt (by norm_num) hsq
        rw [Real.sqrt_sq (by norm_num)] at hsr; linarith
      linarith
    have hc0_pos : 0 < c₀ := by dsimp only [c₀]; norm_num
    have hmv_pos : 0 < mv := by dsimp only [mv]; positivity
    have hμ₀_pos : 0 < μ₀ := by
      dsimp only [μ₀]
      have h1 : 0 < 1 - γ := by linarith
      positivity
    have hCs_pos : 0 < Cs := by dsimp only [Cs]; positivity
    have hCpos_pos : 0 < Cpos := by dsimp only [Cpos]; positivity
    let η₀ : ℝ := min (1 / Cs) (min (μ₀ / Cpos) (1 / μ₀))
    let r₀ : ℝ := min 1 ((2 / 5 : ℝ) / (2 * Cs / μ₀))
    refine ⟨η₀, r₀, by positivity, by positivity, fun yStar hy => ?_⟩
    have hx₀_lo : Real.sqrt 2 ≤ ‖x₀‖ := by
      have hsq : ‖x₀‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [x₀]
      have hsr := Real.sqrt_le_sqrt hsq.ge
      rwa [Real.sqrt_sq (norm_nonneg _)] at hsr
    have hη_bd : η₀ * Cs ≤ 1 ∧ η₀ ≤ μ₀ / Cpos ∧ η₀ * μ₀ ≤ 1 := by
      refine ⟨?_, ?_, ?_⟩
      · calc η₀ * Cs ≤ (1 / Cs) * Cs := mul_le_mul_of_nonneg_right (min_le_left _ _) hCs_pos.le
          _ = 1 := one_div_mul_cancel hCs_pos.ne'
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · calc η₀ * μ₀ ≤ (1 / μ₀) * μ₀ :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hμ₀_pos.le
          _ = 1 := one_div_mul_cancel hμ₀_pos.ne'
    have hr_bd : ‖x₀ - yStar‖ ≤ 1 ∧ (2 * Cs / μ₀) * ‖x₀ - yStar‖ ≤ 2 / 5 := by
      refine ⟨hy.trans (min_le_left _ _), ?_⟩
      calc (2 * Cs / μ₀) * ‖x₀ - yStar‖
          ≤ (2 * Cs / μ₀) * ((2 / 5 : ℝ) / (2 * Cs / μ₀)) :=
            mul_le_mul_of_nonneg_left (hy.trans (min_le_right _ _)) (by positivity)
        _ = 2 / 5 := mul_div_cancel₀ _ (by positivity)
    have hres := preNorm_tanh_global_gd_convergence (d := 2) (L := L) (ε := 1 / 4) (R := 2 / 5)
      (η₀ := η₀) (by omega) hL (by norm_num) (by norm_num) (by norm_num) hγ_lt
      x₀ yStar hx₀_lo (by positivity) hη_bd hr_bd
    exact fun t => ⟨(hres t).1, (hres t).2.2⟩

end TheoryLab.NNSubRiemannian.A41TrainedPrePost
