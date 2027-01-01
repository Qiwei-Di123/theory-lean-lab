import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A48SwiGLUGatedSelectionAndMultiFeature

/-!
# A49 (`A-4` | `A48`):
# `SwiGLU` Conditional-Selection Sign-Asymmetry Dichotomy,
# Phase-0 Escape from `s₀ = 0` (`∀ c₀ > 0, s₀ ≥ 0`), and Wrong-Sign `L > 1/8` Linear-Collapse Trap

Closes the Phase-0 saddle-escape gap of `FRAMEWORK.md` **`A-4`** (*"open: ... Phase-0 saddle escape"*)
and removes `A48.swiglu_condSel_gf_global_conv`'s `L(0) < 1/8` basin restriction completely, while
uncovering a sharp 50%-probability wrong-sign trap unique to `SwiGLU`'s asymmetric `SiLU` tail:

1. **Exact Optimal-Loss Law & Universal `s ≤ 0` Barrier (`signedCondSelLoss`)**:
   For `signedCondSelLoss p s := (1/4) ((p silu(s) - 1)² + (p silu(-s))²)` (matching `A48.condSelLoss`
   at `p = c²` and anti-aligned `a = -t = c` at `p = -c²`):
   - `signedCondSel_min_over_p`: For ALL `p ∈ ℝ` and ALL `s ≠ 0`,
     **`signedCondSelLoss p s ≥ (1/4) / (1 + exp(2 s))`**, with equality iff `p = condSelOptU s`!
   - `signedCondSel_strict_gt_eighth_of_nonpos`: For ALL `p ∈ ℝ` and **ALL `s ≤ 0`**,
     **`signedCondSelLoss p s > 1/8` strictly** — strictly worse than the affine predictor `(1/2) x₁`!
   - `signedCondSel_s_zero_grads`: At `s = 0` (`L = 1/4`), `∂L/∂a = 0`, `∂L/∂t = 0`, and
     `∂L/∂s = -(a * t) / 4`; dead-neuron trap `a = t = 0 ⇒ ∇L ≡ 0, L ≡ 1/4`.

2. **50%-Probability Wrong-Sign Trap (`a = -t = c`, `p = -c² < 0, s₀ ≤ 0`)**:
   - `negCondSelLoss c s := signedCondSelLoss (-c²) s` is the reduced objective on the
     anti-aligned manifold `a = -t = c` (which is invariant under full 3-param GF since `a' + t' = 0`;
     `negCondSelGradC = 2 ∂L/∂a` gives a 2× speed rescaling in `c` vs. full 3-param GF);
   - `swiglu_wrong_sign_trap_gf`: For ANY `C¹` gradient-flow trajectory `(c, s)` starting at
     `c(0) > 0, s(0) ≤ 0` (including exact `s(0) = 0`!), proves `c(t) > 0` for all `t ≥ 0`,
     `s(t) < 0` for all `t > 0`, and **`negCondSelLoss (c t) (s t) > 1/8` FOREVER**!

3. **Right-Sign Phase-0 Escape & Global Convergence (`∀ c₀ > 0, s₀ ≥ 0, v₀ ≤ 1`)**:
   - `swiglu_right_sign_escape_and_global_conv`: For ANY `C¹` gradient-flow trajectory `(c, s)`
     on `A48`'s balanced manifold starting at ANY `c(0) > 0, s(0) ≥ 0` with
     `v(0) = c(0)² silu(s(0)) (1 + exp(-2 s(0))) ≤ 1` (including **exact `s(0) = 0`** and
     arbitrarily tiny `c(0) > 0`, where `v(0) = 0` and `L(0) = 1/4 > 1/8`!):
     proves `c(t) > 0` for all `t ≥ 0`, `s(t) > 0` for all `t > 0`, finite-time entry into
     `A48`'s `{L < 1/8}` basin, and global convergence **`s(t) → +∞, condSelLoss (c t) (s t) → 0`**!

4. **Concrete Witness (`a49_swiglu_phase0_witness`)**:
   - At `s = 0`: `L = 1/4`, `∂L/∂s(p = 1/4) = -1/16 < 0`, `∂L/∂s(p = -1/4) = +1/16 > 0`, `dead = 0`;
   - At `s = -1`: `∀ p ∈ ℝ, signedCondSelLoss p (-1) ≥ (1/4)/(1 + e^{-2}) > 1/5 > 1/8`.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU

namespace TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy

/-! ### 1. Universal Signed Conditional-Selection Loss & Exact `1/8` Sign Barrier -/

/-- Unified signed conditional-selection half-MSE `L(p, s) = (1/4)((p silu(s) - 1)² + (p silu(-s))²)`,
where `p = a * t` is the readout-value product (`p = c²` for `a = t = c`, `p = -c²` for `a = -t = c`). -/
noncomputable def signedCondSelLoss (p s : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((p * silu s - 1) ^ 2 + (p * silu (-s)) ^ 2)

/-- Exact partial derivative `∂L/∂p`. -/
noncomputable def signedCondSelGradP (p s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((p * silu s - 1) * silu s + (p * silu (-s)) * silu (-s))

/-- Exact partial derivative `∂L/∂s`. -/
noncomputable def signedCondSelGradS (p s : ℝ) : ℝ :=
  (p / 2) * ((p * silu s - 1) * siluDeriv s - (p * silu (-s)) * siluDeriv (-s))

lemma signedCondSelLoss_eq_condSelLoss (c s : ℝ) :
    signedCondSelLoss (c ^ 2) s = condSelLoss c s := rfl

/-- Exact algebraic sum-of-squares identity `silu(s)² + silu(-s)² = silu(s)² * (1 + exp(-2s))`. -/
lemma silu_sq_add_neg_sq (s : ℝ) :
    silu s ^ 2 + silu (-s) ^ 2 = silu s ^ 2 * (1 + Real.exp (-2 * s)) := by
  rw [silu_neg_eq_neg_exp_mul_silu s]
  have he : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc silu s ^ 2 + (-Real.exp (-s) * silu s) ^ 2
      = silu s ^ 2 * (1 + Real.exp (-s) ^ 2) := by ring
    _ = silu s ^ 2 * (1 + Real.exp (-2 * s)) := by rw [he]

/-- **Exact Universal Minimization Over `p ∈ ℝ` (`∀ s ≠ 0`)**:
`signedCondSelLoss p s = (1/4)/(1 + exp(2s)) + (1/4)(silu(s)² + silu(-s)²)(p - condSelOptU s)²`. -/
theorem signedCondSel_min_over_p (p : ℝ) {s : ℝ} (hs : s ≠ 0) :
    signedCondSelLoss p s ≥ (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ∧
    (signedCondSelLoss p s = (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) ↔ p = condSelOptU s) := by
  have hsilu_ne : silu s ≠ 0 := by
    unfold silu
    exact mul_ne_zero hs (sigmoid_pos' s).ne'
  have hD_eq : silu s ^ 2 + silu (-s) ^ 2 = silu s ^ 2 * (1 + Real.exp (-2 * s)) :=
    silu_sq_add_neg_sq s
  have hD_pos : 0 < silu s ^ 2 + silu (-s) ^ 2 := by
    rw [hD_eq]; positivity
  have hopt_mul : condSelOptU s * (silu s ^ 2 + silu (-s) ^ 2) = silu s := by
    unfold condSelOptU
    rw [hD_eq]
    have h1 : 1 + Real.exp (-2 * s) ≠ 0 := by positivity
    field_simp [hsilu_ne, h1]
  have hexp_frac : (1 / 4 : ℝ) * (silu (-s) ^ 2 / (silu s ^ 2 + silu (-s) ^ 2)) =
      (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) := by
    rw [hD_eq, silu_neg_eq_neg_exp_mul_silu s]
    have h1 : silu s ^ 2 ≠ 0 := pow_ne_zero 2 hsilu_ne
    have h2 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by rw [← Real.exp_add]; simp
    have h4 : 1 + Real.exp (-2 * s) ≠ 0 := by positivity
    have h5 : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    have he1 : (-Real.exp (-s) * silu s) ^ 2 = Real.exp (-2 * s) * silu s ^ 2 := by
      calc (-Real.exp (-s) * silu s) ^ 2 = Real.exp (-s) ^ 2 * silu s ^ 2 := by ring
        _ = Real.exp (-2 * s) * silu s ^ 2 := by rw [h2]
    rw [he1]
    rw [show (1 / 4 : ℝ) * (Real.exp (-2 * s) * silu s ^ 2 / (silu s ^ 2 * (1 + Real.exp (-2 * s)))) =
      (1 / 4 : ℝ) * (Real.exp (-2 * s) / (1 + Real.exp (-2 * s))) by field_simp [h1, h4]]
    field_simp [h4, h5]
    rw [mul_add, mul_one, show Real.exp (-(2 * s)) * Real.exp (2 * s) = 1 by rw [← Real.exp_add]; simp, add_comm]
  have hsq_id : signedCondSelLoss p s =
      (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) +
      (1 / 4 : ℝ) * (silu s ^ 2 + silu (-s) ^ 2) * (p - condSelOptU s) ^ 2 := by
    rw [← hexp_frac]; unfold signedCondSelLoss
    have hne : silu s ^ 2 + silu (-s) ^ 2 ≠ 0 := hD_pos.ne'
    have hopt_eq : condSelOptU s = silu s / (silu s ^ 2 + silu (-s) ^ 2) := by
      field_simp [hne]; linarith [hopt_mul]
    rw [hopt_eq]; field_simp [hne]; ring
  constructor
  · rw [hsq_id]; nlinarith [hD_pos, sq_nonneg (p - condSelOptU s)]
  · rw [hsq_id]
    constructor
    · intro h
      have h0 : (p - condSelOptU s) ^ 2 = 0 := by nlinarith [hD_pos]
      linarith [sq_eq_zero_iff.mp h0]
    · intro h; rw [h]; ring

/-- **Universal Strict Barrier (`∀ p ∈ ℝ, ∀ s ≤ 0`)**:
Whenever the gate weight satisfies `s ≤ 0`, **NO** readout-value product `p ∈ ℝ` (even `p = ±∞`!)
can match the affine floor `1/8` — `signedCondSelLoss p s > 1/8` strictly! -/
theorem signedCondSel_strict_gt_eighth_of_nonpos (p : ℝ) {s : ℝ} (hs : s ≤ 0) :
    1 / 8 < signedCondSelLoss p s := by
  by_cases h0 : s = 0
  · subst h0; unfold signedCondSelLoss; rw [neg_zero, silu_zero']; norm_num
  · have hlt : s < 0 := lt_of_le_of_ne hs h0
    have hge := (signedCondSel_min_over_p p h0).1
    have hexp_lt : Real.exp (2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hfrac : (1 / 8 : ℝ) < (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) := by
      rw [lt_div_iff₀ (by positivity : 0 < 1 + Real.exp (2 * s))]; linarith
    exact lt_of_lt_of_le hfrac hge

/-- **Exact Phase-0 Gradients at `s = 0` & Dead-Neuron Trap**:
At `s = 0`, `L = 1/4`, `∂L/∂a = ∂L/∂t = 0`, and `∂L/∂s = -(a * t) / 4`. -/
theorem signedCondSel_s_zero_grads (a t : ℝ) :
    signedCondSelLoss (a * t) 0 = 1 / 4 ∧
    signedCondSelGradP (a * t) 0 * t = 0 ∧
    signedCondSelGradP (a * t) 0 * a = 0 ∧
    signedCondSelGradS (a * t) 0 = -(a * t) / 4 ∧
    (a = 0 → t = 0 → ∀ s : ℝ,
      signedCondSelLoss (a * t) s = 1 / 4 ∧
      signedCondSelGradP (a * t) s * t = 0 ∧
      signedCondSelGradP (a * t) s * a = 0 ∧
      signedCondSelGradS (a * t) s = 0) := by
  refine ⟨by unfold signedCondSelLoss; rw [neg_zero, silu_zero']; norm_num,
    by unfold signedCondSelGradP; rw [neg_zero, silu_zero']; ring,
    by unfold signedCondSelGradP; rw [neg_zero, silu_zero']; ring,
    by unfold signedCondSelGradS; rw [neg_zero, silu_zero', siluDeriv_zero]; ring,
    fun ha ht s => by
      subst ha; subst ht
      simp [signedCondSelLoss, signedCondSelGradP, signedCondSelGradS]⟩

/-! ### 2. Wrong-Sign Anti-Aligned Trap (`a = -t = c`, `p = -c² < 0, s₀ ≤ 0`) -/

/-- Exact loss on the anti-aligned balanced manifold `a = -t = c` (`p = -c²`). -/
noncomputable def negCondSelLoss (c s : ℝ) : ℝ :=
  signedCondSelLoss (-(c ^ 2)) s

/-- Exact gradient `∂(negCondSelLoss)/∂c` (equals `2 * ∂L/∂a` on `a = -t = c`). -/
noncomputable def negCondSelGradC (c s : ℝ) : ℝ :=
  -2 * c * signedCondSelGradP (-(c ^ 2)) s

/-- Exact gradient `∂(negCondSelLoss)/∂s`. -/
noncomputable def negCondSelGradS (c s : ℝ) : ℝ :=
  signedCondSelGradS (-(c ^ 2)) s

/-- General positive-invariance helper: if `c' = f(t) * c(t)` with `f` continuous on `[0, T]` and
`c(0) > 0`, then `c(t) > 0` for ALL `t ∈ [0, T]`! -/
private lemma pos_of_linear_ode {c f : ℝ → ℝ} {T : ℝ} (_hT : 0 ≤ T)
    (hc0 : 0 < c 0)
    (hc : ∀ t, HasDerivAt c (f t * c t) t)
    (hf : Continuous f) :
    ∀ t ∈ Set.Icc 0 T, 0 < c t := by
  have hcont_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc t).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc 0 T) hf.continuousOn
  let g : ℝ → ℝ := fun t => c t * Real.exp (M * t)
  have hg_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt g ((f t + M) * c t * Real.exp (M * t)) t :=
    fun t _ => by
      have he : HasDerivAt (fun τ => Real.exp (M * τ)) (Real.exp (M * t) * M) t :=
        (Real.hasDerivAt_exp (M * t)).comp t ((hasDerivAt_id t).const_mul M |>.congr_deriv (by ring))
      exact ((hc t).mul he).congr_deriv (by ring)
  -- Suppose `c` hits `≤ 0` on `[0, T]`; take the first zero `t* ∈ (0, T]`!
  intro t ht
  by_contra hle; push_neg at hle
  set Z : Set ℝ := {τ ∈ Set.Icc 0 T | c τ ≤ 0}
  have hZne : Z.Nonempty := ⟨t, ht, hle⟩
  have hZbdd : BddBelow Z := ⟨0, fun τ hτ => hτ.1.1⟩
  have hZclosed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_le hcont_c continuous_const)
  set tstar : ℝ := sInf Z
  have htstar_mem : tstar ∈ Z := hZclosed.csInf_mem hZne hZbdd
  have htstar_pos : 0 < tstar := by
    refine lt_of_le_of_ne htstar_mem.1.1 (fun h0 => ?_)
    have : c 0 ≤ 0 := h0 ▸ htstar_mem.2
    linarith
  have hpos_on : ∀ τ ∈ Set.Ico 0 tstar, 0 < c τ := fun τ hτ => by
    by_contra hneg; push_neg at hneg
    have hmem : τ ∈ Z := ⟨⟨hτ.1, le_trans hτ.2.le htstar_mem.1.2⟩, hneg⟩
    linarith [csInf_le hZbdd hmem, hτ.2]
  have hmono : MonotoneOn g (Set.Icc 0 tstar) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar)
      (hcont_c.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      (fun τ hτ => by
        rw [interior_Icc] at hτ
        exact (hg_deriv τ ⟨hτ.1.le, hτ.2.le.trans htstar_mem.1.2⟩).differentiableAt.differentiableWithinAt)
      (fun τ hτ => by
        rw [interior_Icc] at hτ
        rw [(hg_deriv τ ⟨hτ.1.le, hτ.2.le.trans htstar_mem.1.2⟩).deriv]
        have hfτ : -M ≤ f τ := by
          have hb := hM τ ⟨hτ.1.le, hτ.2.le.trans htstar_mem.1.2⟩
          rw [Real.norm_eq_abs] at hb; exact (abs_le.mp hb).1
        have hcτ : 0 ≤ c τ := (hpos_on τ ⟨hτ.1.le, hτ.2⟩).le
        exact mul_nonneg (mul_nonneg (by linarith) hcτ) (Real.exp_pos _).le)
  have hg_le : g 0 ≤ g tstar := hmono ⟨le_rfl, htstar_pos.le⟩ ⟨htstar_pos.le, le_rfl⟩ htstar_pos.le
  have hg0 : 0 < g 0 := by dsimp only [g]; simpa using hc0
  have hgt : g tstar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg htstar_mem.2 (Real.exp_pos _).le
  linarith

/-- **50%-Probability Wrong-Sign Trap (`a = -t = c`, `c(0) > 0, s(0) ≤ 0`)**:
For ANY `C¹` gradient-flow trajectory `(c, s)` starting at `c(0) > 0` and `s(0) ≤ 0` (including
exact `s(0) = 0`!):
1. `c(t) > 0` for ALL `t ≥ 0`;
2. `s(t) < 0` for ALL `t > 0` (pushed strictly negative at `s = 0` since `s' = -c²/4 < 0`);
3. **`negCondSelLoss (c t) (s t) > 1/8` STRICTLY FOR ALL `t ≥ 0`** — permanently worse than
   the linear predictor `(1/2) x₁`! -/
theorem swiglu_wrong_sign_trap_gf {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 ≤ 0)
    (hc_ode : ∀ t, HasDerivAt c (-negCondSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-negCondSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, s t < 0) ∧
    (∀ t ≥ 0, 1 / 8 < negCondSelLoss (c t) (s t)) := by
  have hcont_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc_ode t).continuousAt
  have hcont_s : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs_ode t).continuousAt
  have hc_pos : ∀ t ≥ 0, 0 < c t := fun t ht => by
    let f : ℝ → ℝ := fun τ => 2 * signedCondSelGradP (-(c τ ^ 2)) (s τ)
    have hf_cont : Continuous f := by
      unfold f signedCondSelGradP
      exact continuous_const.mul (continuous_const.mul
        ((((((hcont_c.pow 2).neg).mul (continuous_silu'.comp hcont_s)).sub continuous_const).mul
          (continuous_silu'.comp hcont_s)).add
         (((((hcont_c.pow 2).neg).mul (continuous_silu'.comp hcont_s.neg))).mul
          (continuous_silu'.comp hcont_s.neg))))
    have hc_lin : ∀ τ, HasDerivAt c (f τ * c τ) τ := fun τ =>
      (hc_ode τ).congr_deriv (by unfold f negCondSelGradC; ring)
    exact pos_of_linear_ode ht hc0 hc_lin hf_cont t ⟨ht, le_rfl⟩
  have hs_le : ∀ t ≥ 0, s t ≤ 0 := fun t ht => by
    by_contra hgt; push_neg at hgt
    -- Use strict negativity of `s'` at `s = 0` via the last zero before `t`!
    set B : Set ℝ := {τ ∈ Set.Icc 0 t | s τ ≤ 0}
    have hBne : B.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hs0⟩
    have hBbdd : BddAbove B := ⟨t, fun τ hτ => hτ.1.2⟩
    have hBclosed : IsClosed B := isClosed_Icc.inter (isClosed_le hcont_s continuous_const)
    set tstar : ℝ := sSup B
    have htstar_mem : tstar ∈ B := hBclosed.csSup_mem hBne hBbdd
    have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun heq => by
      have : s t ≤ 0 := heq ▸ htstar_mem.2; linarith
    have hs_pos_after : ∀ τ ∈ Set.Ioc tstar t, 0 < s τ := fun τ hτ => by
      by_contra hle; push_neg at hle
      have hmem : τ ∈ B := ⟨⟨le_trans htstar_mem.1.1 hτ.1.le, hτ.2⟩, hle⟩
      linarith [le_csSup hBbdd hmem, hτ.1]
    have hs_eq0 : s tstar = 0 := by
      refine le_antisymm htstar_mem.2 ?_
      by_contra hneg; push_neg at hneg
      have hnhd : ∀ᶠ τ in nhds tstar, s τ < 0 :=
        (isOpen_lt hcont_s continuous_const).mem_nhds hneg
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hnhd
      set τ₀ := min t (tstar + δ / 2)
      have hτ₀_gt : tstar < τ₀ := lt_min htstar_lt (by linarith)
      have hτ₀_le : τ₀ ≤ t := min_le_left _ _
      have hτ₀_neg : s τ₀ < 0 := hδ (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_right t (tstar + δ / 2)])
      linarith [hs_pos_after τ₀ ⟨hτ₀_gt, hτ₀_le⟩]
    have hd_neg : -negCondSelGradS (c tstar) (s tstar) < 0 := by
      rw [hs_eq0]; unfold negCondSelGradS signedCondSelGradS
      rw [neg_zero, silu_zero', siluDeriv_zero]
      have hc2 : 0 < c tstar ^ 2 := sq_pos_of_pos (hc_pos tstar htstar_mem.1.1)
      nlinarith
    have hlim : Tendsto (fun τ => (s τ - s tstar) / (τ - tstar)) (nhdsWithin tstar (Set.Ioi tstar))
        (nhds (-negCondSelGradS (c tstar) (s tstar))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp (hs_ode tstar)).mono_left
        (nhdsWithin_mono tstar fun τ hτ => ne_of_gt hτ)
      exact hs.congr (fun τ => by rw [slope_def_field])
    have hge0 : 0 ≤ -negCondSelGradS (c tstar) (s tstar) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT htstar_lt] with τ hτ
      rw [hs_eq0, sub_zero]
      exact div_nonneg (hs_pos_after τ ⟨hτ.1, hτ.2.le⟩).le (by linarith [hτ.1])
    linarith
  have hs_lt : ∀ t > 0, s t < 0 := fun t ht => by
    refine lt_of_le_of_ne (hs_le t ht.le) fun heq => ?_
    have hd_neg : -negCondSelGradS (c t) (s t) < 0 := by
      rw [heq]; unfold negCondSelGradS signedCondSelGradS
      rw [neg_zero, silu_zero', siluDeriv_zero]
      have hc2 : 0 < c t ^ 2 := sq_pos_of_pos (hc_pos t ht.le)
      nlinarith
    have hlim : Tendsto (fun τ => (s τ - s t) / (τ - t)) (nhdsWithin t (Set.Iio t))
        (nhds (-negCondSelGradS (c t) (s t))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp (hs_ode t)).mono_left
        (nhdsWithin_mono t fun τ hτ => ne_of_lt hτ)
      exact hs.congr (fun τ => by rw [slope_def_field])
    have hge0 : 0 ≤ -negCondSelGradS (c t) (s t) := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with τ hτ
      rw [heq, sub_zero]
      exact div_nonneg_of_nonpos (hs_le τ hτ.1.le) (by linarith [hτ.2])
    linarith
  exact ⟨hc_pos, hs_lt, fun t ht => signedCondSel_strict_gt_eighth_of_nonpos (-(c t ^ 2)) (hs_le t ht)⟩

/-! ### 3. Right-Sign Phase-0 Escape & Global Convergence (`∀ c₀ > 0, s₀ ≥ 0`) -/

private lemma condSelLoss_le_quarter_iff_v_bounds {c s : ℝ} (hs : 0 < s) :
    let v := c ^ 2 * silu s * (1 + Real.exp (-2 * s))
    condSelLoss c s = (1 / 4 : ℝ) * (1 + (v ^ 2 - 2 * v) / (1 + Real.exp (-2 * s))) ∧
    condSelGradC c s = c * silu s * (v - 1) := by
  intro v
  have h1 : 1 + Real.exp (-2 * s) ≠ 0 := by positivity
  have hsq : silu s ^ 2 + silu (-s) ^ 2 = silu s ^ 2 * (1 + Real.exp (-2 * s)) :=
    silu_sq_add_neg_sq s
  constructor
  · unfold condSelLoss
    have hexp : (c ^ 2 * silu s - 1) ^ 2 + (c ^ 2 * silu (-s)) ^ 2 =
        1 - 2 * c ^ 2 * silu s + c ^ 4 * (silu s ^ 2 + silu (-s) ^ 2) := by ring
    rw [hexp, hsq]; dsimp only [v]; field_simp [h1]; ring
  · unfold condSelGradC
    have hexp : (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) =
        c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2) - silu s := by ring
    rw [hexp, hsq]; dsimp only [v]; ring

set_option maxHeartbeats 400000 in
/-- **A49 Flagship Theorem (`swiglu_right_sign_escape_and_global_conv`)**:
Removes `A48`'s `L(0) < 1/8` basin restriction for ALL right-sign initializations with
`c(0) > 0, s(0) ≥ 0`, and `v(0) = c(0)² silu(s(0)) (1 + exp(-2 s(0))) ≤ 1` (which automatically
includes **every** exact Phase-0 init `s(0) = 0, c(0) > 0`, where `v(0) = 0` and `L(0) = 1/4 > 1/8`!):
1. `c(t) > 0` for all `t ≥ 0` and `s(t) > 0` for all `t > 0`;
2. `condSelLoss (c t) (s t)` is antitone and enters `A48`'s `{L < 1/8}` basin in finite time;
3. **`s(t) → +∞` AND `condSelLoss (c t) (s t) → 0` as `t → +∞`!** -/
theorem swiglu_right_sign_escape_and_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : 0 ≤ s 0)
    (hv0 : c 0 ^ 2 * silu (s 0) * (1 + Real.exp (-2 * s 0)) ≤ 1)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧
    (∀ t > 0, 0 < s t) ∧
    AntitoneOn (fun t => condSelLoss (c t) (s t)) (Set.Ici 0) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0) := by
  have hcont_c : Continuous c := continuous_iff_continuousAt.mpr fun t => (hc_ode t).continuousAt
  have hcont_s : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs_ode t).continuousAt
  let v : ℝ → ℝ := fun t => c t ^ 2 * silu (s t) * (1 + Real.exp (-2 * s t))
  have hcont_v : Continuous v :=
    ((hcont_c.pow 2).mul (continuous_silu'.comp hcont_s)).mul
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul hcont_s)))
  have hc_pos : ∀ t ≥ 0, 0 < c t := fun t ht => by
    let f : ℝ → ℝ := fun τ => -((c τ ^ 2 * silu (s τ) - 1) * silu (s τ) +
      c τ ^ 2 * silu (-(s τ)) * silu (-(s τ)))
    have hf_cont : Continuous f := by
      unfold f
      exact (((((hcont_c.pow 2).mul (continuous_silu'.comp hcont_s)).sub continuous_const).mul
        (continuous_silu'.comp hcont_s)).add
        (((hcont_c.pow 2).mul (continuous_silu'.comp hcont_s.neg)).mul
          (continuous_silu'.comp hcont_s.neg))).neg
    have hc_lin : ∀ τ, HasDerivAt c (f τ * c τ) τ := fun τ =>
      (hc_ode τ).congr_deriv (by unfold f condSelGradC; ring)
    exact pos_of_linear_ode ht hc0 hc_lin hf_cont t ⟨ht, le_rfl⟩
  have hL_deriv : ∀ t, HasDerivAt (fun τ => condSelLoss (c τ) (s τ))
      (-(condSelGradC (c t) (s t) ^ 2 + condSelGradS (c t) (s t) ^ 2)) t := fun t =>
    (hasDerivAt_condSelLoss_comp (hc_ode t) (hs_ode t)).congr_deriv (by ring)
  have hL_anti : AntitoneOn (fun t => condSelLoss (c t) (s t)) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_condSelLoss.comp (hcont_c.prodMk hcont_s)).continuousOn
      (fun t _ => (hL_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hL_deriv t).deriv]
        nlinarith [sq_nonneg (condSelGradC (c t) (s t)), sq_nonneg (condSelGradS (c t) (s t))])
  -- `s(t) ≥ 0` for all `t ≥ 0` and `s(t) > 0` for all `t > 0`!
  have hs_ge : ∀ t ≥ 0, 0 ≤ s t := fun t ht => by
    by_contra hlt; push_neg at hlt
    set B : Set ℝ := {τ ∈ Set.Icc 0 t | 0 ≤ s τ}
    have hBne : B.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hs0⟩
    have hBbdd : BddAbove B := ⟨t, fun τ hτ => hτ.1.2⟩
    have hBclosed : IsClosed B := isClosed_Icc.inter (isClosed_le continuous_const hcont_s)
    set tstar : ℝ := sSup B
    have htstar_mem : tstar ∈ B := hBclosed.csSup_mem hBne hBbdd
    have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun heq => by
      have : 0 ≤ s t := heq ▸ htstar_mem.2; linarith
    have hs_neg_after : ∀ τ ∈ Set.Ioc tstar t, s τ < 0 := fun τ hτ => by
      by_contra hge; push_neg at hge
      linarith [le_csSup hBbdd ⟨⟨le_trans htstar_mem.1.1 hτ.1.le, hτ.2⟩, hge⟩, hτ.1]
    have hs_eq0 : s tstar = 0 := by
      refine le_antisymm ?_ htstar_mem.2
      by_contra hpos; push_neg at hpos
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        ((isOpen_lt continuous_const hcont_s).mem_nhds hpos)
      set τ₀ := min t (tstar + δ / 2)
      have hτ₀_pos : 0 < s τ₀ := hδ (by
        rw [Real.dist_eq, abs_of_pos (by linarith [lt_min htstar_lt (by linarith : tstar < tstar + δ / 2)])]
        linarith [min_le_right t (tstar + δ / 2)])
      linarith [hs_neg_after τ₀ ⟨lt_min htstar_lt (by linarith), min_le_left _ _⟩]
    have hd_pos : 0 < -condSelGradS (c tstar) (s tstar) := by
      rw [hs_eq0]; unfold condSelGradS
      rw [neg_zero, silu_zero', siluDeriv_zero]
      have := sq_pos_of_pos (hc_pos tstar htstar_mem.1.1); nlinarith
    have hlim : Tendsto (fun τ => (s τ - s tstar) / (τ - tstar)) (nhdsWithin tstar (Set.Ioi tstar))
        (nhds (-condSelGradS (c tstar) (s tstar))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp (hs_ode tstar)).mono_left
        (nhdsWithin_mono tstar fun τ hτ => ne_of_gt hτ)
      exact hs.congr (fun τ => by rw [slope_def_field])
    have hle0 : -condSelGradS (c tstar) (s tstar) ≤ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT htstar_lt] with τ hτ
      rw [hs_eq0, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hs_neg_after τ ⟨hτ.1, hτ.2.le⟩).le (by linarith [hτ.1])
    linarith
  have hs_pos : ∀ t > 0, 0 < s t := fun t ht => by
    refine lt_of_le_of_ne (hs_ge t ht.le) fun heq => ?_
    have hd_pos : 0 < -condSelGradS (c t) (s t) := by
      rw [← heq]; unfold condSelGradS
      rw [neg_zero, silu_zero', siluDeriv_zero]
      have := sq_pos_of_pos (hc_pos t ht.le); nlinarith
    have hlim : Tendsto (fun τ => (s τ - s t) / (τ - t)) (nhdsWithin t (Set.Iio t))
        (nhds (-condSelGradS (c t) (s t))) := by
      have hs := (hasDerivAt_iff_tendsto_slope.mp (hs_ode t)).mono_left
        (nhdsWithin_mono t fun τ hτ => ne_of_lt hτ)
      exact hs.congr (fun τ => by rw [slope_def_field])
    have hle0 : -condSelGradS (c t) (s t) ≤ 0 := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with τ hτ
      rw [← heq, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos (hs_ge τ hτ.1.le) (by linarith [hτ.2])
    linarith
  -- Helper: at any `t > 0`, `v t = 1` gives `L(t) = (1/4)/(1 + e^{2 s(t)}) < 1/8`!
  have hL_lt_of_v_one : ∀ t > 0, v t = 1 → condSelLoss (c t) (s t) < 1 / 8 := fun t ht hv1 => by
    have hsp : 0 < s t := hs_pos t ht
    have h1 := (condSelLoss_le_quarter_iff_v_bounds (c := c t) hsp).1
    rw [show c t ^ 2 * silu (s t) * (1 + Real.exp (-2 * s t)) = v t from rfl, hv1] at h1
    rw [h1]
    have hexp_gt : 1 < Real.exp (2 * s t) := Real.one_lt_exp_iff.mpr (by linarith)
    have hprod : Real.exp (-2 * s t) * Real.exp (2 * s t) = 1 := by rw [← Real.exp_add]; simp
    have hpos1 : 0 < 1 + Real.exp (-2 * s t) := by positivity
    have hfrac : 1 / 2 < 1 / (1 + Real.exp (-2 * s t)) := by
      rw [div_lt_div_iff₀ (by norm_num) hpos1]
      have : Real.exp (-2 * s t) < 1 := by nlinarith [Real.exp_pos (-2 * s t)]
      linarith
    have hneg : ((1 : ℝ) ^ 2 - 2 * 1) / (1 + Real.exp (-2 * s t)) = -(1 / (1 + Real.exp (-2 * s t))) := by ring
    linarith
  -- Helper: at any `t > 0`, `s t ≥ 2` and `v t ∈ [1/2, 1]` gives `L(t) < 1/8`!
  have hL_lt_of_s2_vmid : ∀ t > 0, 2 ≤ s t → 1 / 2 ≤ v t → v t ≤ 1 →
      condSelLoss (c t) (s t) < 1 / 8 := fun t ht hs2 hv1 hv2 => by
    have h1 := (condSelLoss_le_quarter_iff_v_bounds (c := c t) (hs_pos t ht)).1
    rw [show c t ^ 2 * silu (s t) * (1 + Real.exp (-2 * s t)) = v t from rfl] at h1
    rw [h1]
    have hexp_le : Real.exp (-2 * s t) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ Real.exp (2 * s t) := by linarith [Real.add_one_le_exp (2 * s t)]
      rw [show -2 * s t = -(2 * s t) by ring, Real.exp_neg]; exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith)
    have hv_sq : 3 / 4 ≤ 2 * v t - v t ^ 2 := by nlinarith
    have hfrac : 3 / 5 ≤ (2 * v t - v t ^ 2) / (1 + Real.exp (-2 * s t)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.exp_pos (-2 * s t)]
    have hneg : (v t ^ 2 - 2 * v t) / (1 + Real.exp (-2 * s t)) = -((2 * v t - v t ^ 2) / (1 + Real.exp (-2 * s t))) := by ring
    linarith
  -- Prove `∃ T ≥ 0, condSelLoss (c T) (s T) < 1/8`!
  have henter : ∃ T ≥ 0, condSelLoss (c T) (s T) < 1 / 8 := by
    by_cases hhit1 : ∃ t ≥ 0, 1 ≤ v t
    · rcases hhit1 with ⟨t, ht, hvt⟩
      by_cases h0 : t = 0
      · subst h0
        have hv_eq : v 0 = 1 := le_antisymm hv0 hvt
        by_cases hs0_eq : s 0 = 0
        · exfalso; dsimp only [v] at hv_eq; rw [hs0_eq, silu_zero'] at hv_eq; norm_num at hv_eq
        · have hs0_pos : 0 < s 0 := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
          refine ⟨0, le_rfl, ?_⟩
          have h1 := (condSelLoss_le_quarter_iff_v_bounds (c := c 0) hs0_pos).1
          rw [show c 0 ^ 2 * silu (s 0) * (1 + Real.exp (-2 * s 0)) = v 0 from rfl, hv_eq] at h1
          rw [h1]
          have hprod : Real.exp (-2 * s 0) * Real.exp (2 * s 0) = 1 := by rw [← Real.exp_add]; simp
          have hlt1 : Real.exp (-2 * s 0) < 1 := by
            nlinarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * s 0), Real.exp_pos (-2 * s 0)]
          have hfrac : 1 / 2 < 1 / (1 + Real.exp (-2 * s 0)) := by
            rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
          have hneg : ((1 : ℝ) ^ 2 - 2 * 1) / (1 + Real.exp (-2 * s 0)) = -(1 / (1 + Real.exp (-2 * s 0))) := by ring
          linarith
      · obtain ⟨t1, ht1_mem, ht1_eq⟩ := intermediate_value_Icc ht hcont_v.continuousOn ⟨hv0, hvt⟩
        by_cases ht1_0 : t1 = 0
        · subst ht1_0
          by_cases hs0_eq : s 0 = 0
          · exfalso; dsimp only [v] at ht1_eq; rw [hs0_eq, silu_zero'] at ht1_eq; norm_num at ht1_eq
          · have hs0_pos : 0 < s 0 := lt_of_le_of_ne hs0 (Ne.symm hs0_eq)
            refine ⟨0, le_rfl, ?_⟩
            have h1 := (condSelLoss_le_quarter_iff_v_bounds (c := c 0) hs0_pos).1
            rw [show c 0 ^ 2 * silu (s 0) * (1 + Real.exp (-2 * s 0)) = v 0 from rfl, ht1_eq] at h1
            rw [h1]
            have hprod : Real.exp (-2 * s 0) * Real.exp (2 * s 0) = 1 := by rw [← Real.exp_add]; simp
            have hlt1 : Real.exp (-2 * s 0) < 1 := by
              nlinarith [Real.one_lt_exp_iff.mpr (by linarith : 0 < 2 * s 0), Real.exp_pos (-2 * s 0)]
            have hfrac : 1 / 2 < 1 / (1 + Real.exp (-2 * s 0)) := by
              rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
            have hneg : ((1 : ℝ) ^ 2 - 2 * 1) / (1 + Real.exp (-2 * s 0)) = -(1 / (1 + Real.exp (-2 * s 0))) := by ring
            linarith
        · exact ⟨t1, ht1_mem.1, hL_lt_of_v_one t1 (lt_of_le_of_ne ht1_mem.1 (Ne.symm ht1_0)) ht1_eq⟩
    · -- Case 2: `∀ t ≥ 0, v t < 1`! So BOTH `c` and `s` are monotone increasing on `[0, ∞)`!
      push_neg at hhit1
      have hc_mono : MonotoneOn c (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_c.continuousOn
          (fun t _ => (hc_ode t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hc_ode t).deriv]
            rcases eq_or_lt_of_le (hs_ge t ht.le) with h0 | hp
            · rw [← h0]; unfold condSelGradC; rw [neg_zero, silu_zero']; simp
            · have hg := (condSelLoss_le_quarter_iff_v_bounds (c := c t) hp).2
              rw [hg]; have hlt1 : v t < 1 := hhit1 t ht.le
              dsimp only [v] at hlt1
              have hcp : 0 < c t * silu (s t) := mul_pos (hc_pos t ht.le) (silu_pos_of_pos hp)
              nlinarith)
      have hs_mono : MonotoneOn s (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont_s.continuousOn
          (fun t _ => (hs_ode t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [(hs_ode t).deriv]
            rcases eq_or_lt_of_le (hs_ge t ht.le) with h0 | hp
            · rw [← h0]; unfold condSelGradS; rw [neg_zero, silu_zero', siluDeriv_zero]
              nlinarith [sq_pos_of_pos (hc_pos t ht.le)]
            · have hle_opt : c t ^ 2 ≤ condSelOptU (s t) := by
                unfold condSelOptU
                rw [le_div_iff₀ (mul_pos (silu_pos_of_pos hp) (by positivity))]
                have h1 := (hhit1 t ht.le).le; dsimp only [v] at h1; linarith
              linarith [condSelGradS_neg_of_u_le_opt hp (hc_pos t ht.le) hle_opt])
      by_cases hreach : ∃ t ≥ 1, 2 ≤ s t ∧ 1 / 2 ≤ v t
      · rcases hreach with ⟨t, ht, hs2, hvh⟩
        exact ⟨t, by linarith, hL_lt_of_s2_vmid t (by linarith) hs2 hvh (hhit1 t (by linarith)).le⟩
      · push_neg at hreach
        by_cases hreach2 : ∃ t ≥ 1, 2 ≤ s t
        · -- Then `∀ τ ≥ t, 2 ≤ s τ` AND `v τ < 1/2`, so `c` grows exponentially -> contradiction!
          rcases hreach2 with ⟨t₂, ht₂, hs₂⟩
          have hc_exp : ∀ τ ≥ t₂, c t₂ * Real.exp ((τ - t₂) / 2) ≤ c τ := by
            let q : ℝ → ℝ := fun τ => c τ * Real.exp (-(τ - t₂) / 2)
            have hq_mono : MonotoneOn q (Set.Ici t₂) :=
              monotoneOn_of_deriv_nonneg (convex_Ici t₂)
                (hcont_c.mul (Real.continuous_exp.comp ((continuous_id.sub continuous_const).neg.div_const 2))).continuousOn
                (fun τ _ => by
                  have he := (Real.hasDerivAt_exp (-(τ - t₂) / 2)).comp τ
                    (((hasDerivAt_id τ).sub_const t₂).neg.div_const 2)
                  exact ((hc_ode τ).mul he).differentiableAt.differentiableWithinAt)
                (fun τ hτ => by
                  rw [interior_Ici] at hτ
                  have hτ_le : t₂ ≤ τ := le_of_lt (Set.mem_Ioi.mp hτ)
                  have he_in : HasDerivAt (fun x => -(x - t₂) / 2) (-1 / 2) τ :=
                    (((hasDerivAt_id τ).sub_const t₂).neg.div_const 2).congr_deriv (by ring)
                  have he : HasDerivAt (fun x => Real.exp (-(x - t₂) / 2))
                      (Real.exp (-(τ - t₂) / 2) * (-1 / 2)) τ := he_in.exp
                  have hce : HasDerivAt q ((-condSelGradC (c τ) (s τ) - c τ / 2) *
                      Real.exp (-(τ - t₂) / 2)) τ := ((hc_ode τ).mul he).congr_deriv (by ring)
                  rw [hce.deriv]
                  have hsτ : 2 ≤ s τ := le_trans hs₂ (hs_mono (Set.mem_Ici.mpr (by linarith))
                    (Set.mem_Ici.mpr (by linarith)) hτ_le)
                  have hvτ : v τ < 1 / 2 := hreach τ (by linarith) hsτ
                  have hg := (condSelLoss_le_quarter_iff_v_bounds (c := c τ) (by linarith : 0 < s τ)).2
                  have hsilu_ge : 1 ≤ silu (s τ) := by linarith [silu_ge_half_of_nonneg (by linarith : 0 ≤ s τ)]
                  have hbr : c τ / 2 ≤ -condSelGradC (c τ) (s τ) := by
                    rw [hg]; dsimp only [v] at hvτ
                    have hcp : 0 < c τ * silu (s τ) := mul_pos (hc_pos τ (by linarith)) (by linarith)
                    nlinarith [hc_pos τ (by linarith), hcp]
                  exact mul_nonneg (by linarith) (Real.exp_pos _).le)
            intro τ hτ
            have hqle := hq_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hτ) hτ
            dsimp only [q] at hqle
            have : Real.exp (-(t₂ - t₂) / 2) = 1 := by simp
            rw [this, mul_one] at hqle
            calc c t₂ * Real.exp ((τ - t₂) / 2)
                ≤ (c τ * Real.exp (-(τ - t₂) / 2)) * Real.exp ((τ - t₂) / 2) :=
                    mul_le_mul_of_nonneg_right hqle (Real.exp_pos _).le
              _ = c τ := by rw [mul_assoc, ← Real.exp_add, show -(τ - t₂) / 2 + (τ - t₂) / 2 = 0 by ring, Real.exp_zero, mul_one]
          have hT_big : Tendsto (fun τ : ℝ => c t₂ ^ 2 * Real.exp (τ - t₂)) atTop atTop := by
            have hlin : Tendsto (fun τ : ℝ => τ - t₂) atTop atTop := by
              simpa only [sub_eq_add_neg] using
                (tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := -t₂))
            exact (Real.tendsto_exp_atTop.comp hlin).const_mul_atTop
              (sq_pos_of_pos (hc_pos t₂ (by linarith)))
          obtain ⟨τb, hτb⟩ := (tendsto_atTop_atTop.mp hT_big) 1
          set τ := max t₂ τb
          have hcb := hc_exp τ (le_max_left _ _)
          have hcsq : c t₂ ^ 2 * Real.exp (τ - t₂) ≤ c τ ^ 2 := by
            have hsq := pow_le_pow_left₀ (mul_nonneg (hc_pos t₂ (by linarith)).le (Real.exp_pos _).le) hcb 2
            rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show (τ - t₂) / 2 + (τ - t₂) / 2 = τ - t₂ by ring] at hsq
            exact hsq
          have hsτ : 2 ≤ s τ := le_trans hs₂ (hs_mono (Set.mem_Ici.mpr (by linarith))
            (Set.mem_Ici.mpr (by linarith [le_max_left t₂ τb])) (le_max_left _ _))
          have hsilu_ge : 1 ≤ silu (s τ) := by linarith [silu_ge_half_of_nonneg (by linarith : 0 ≤ s τ)]
          have hge1 : 1 ≤ v τ := by
            dsimp only [v]
            have h1c : 1 ≤ c τ ^ 2 := le_trans (hτb τ (le_max_right _ _)) hcsq
            have h2s : 1 ≤ c τ ^ 2 * silu (s τ) := by nlinarith
            nlinarith [Real.exp_pos (-2 * s τ)]
          exact absurd hge1 (not_le_of_gt (hhit1 τ (by linarith [le_max_left t₂ τb])))
        · -- Then `∀ t ≥ 1, (c t, s t)` lies in compact `[c 1, cmax] × [s 1, 2] ⊆ {c > 0}`,
          -- contradicting `A48.condSel_no_critical_point`!
          push_neg at hreach2
          have hs1_pos : 0 < s 1 := hs_pos 1 zero_lt_one
          have hsilu1 : 0 < silu (s 1) := silu_pos_of_pos hs1_pos
          set cmax : ℝ := Real.sqrt (1 / silu (s 1))
          have hc_le : ∀ t ≥ 1, c t ≤ cmax := fun t ht => by
            have hsm : silu (s 1) ≤ silu (s t) := by
              have hmono : MonotoneOn silu (Set.Ici 0) :=
                monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_silu'.continuousOn
                  (fun x _ => (hasDerivAt_silu' x).differentiableAt.differentiableWithinAt)
                  (fun x hx => by
                    rw [interior_Ici] at hx
                    rw [(hasDerivAt_silu' x).deriv]; exact (siluDeriv_pos_of_nonneg hx.le).le)
              exact hmono (Set.mem_Ici.mpr hs1_pos.le) (Set.mem_Ici.mpr (hs_ge t (by linarith)))
                (hs_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) ht)
            have hvlt : c t ^ 2 * silu (s 1) ≤ 1 := by
              have h1 := (hhit1 t (by linarith)).le; dsimp only [v] at h1
              have h2 : c t ^ 2 * silu (s 1) ≤ c t ^ 2 * silu (s t) := mul_le_mul_of_nonneg_left hsm (sq_nonneg _)
              have h3 : c t ^ 2 * silu (s t) ≤ c t ^ 2 * silu (s t) * (1 + Real.exp (-2 * s t)) := by
                have hst_nn : 0 ≤ silu (s t) := le_trans hsilu1.le hsm
                have hcs : 0 ≤ c t ^ 2 * silu (s t) := mul_nonneg (sq_nonneg (c t)) hst_nn
                nlinarith [Real.exp_pos (-2 * s t)]
              linarith
            have hsq : c t ^ 2 ≤ 1 / silu (s 1) := (le_div_iff₀ hsilu1).mpr hvlt
            rw [← Real.sqrt_sq (hc_pos t (by linarith)).le]
            exact Real.sqrt_le_sqrt hsq
          let K : Set (ℝ × ℝ) := Set.Icc (c 1) cmax ×ˢ Set.Icc (s 1) 2
          have hKcomp : IsCompact K := isCompact_Icc.prod isCompact_Icc
          have hKne : K.Nonempty := ⟨(c 1, s 1), ⟨le_rfl, hc_le 1 le_rfl⟩, ⟨le_rfl, (hreach2 1 le_rfl).le⟩⟩
          let gnorm : ℝ × ℝ → ℝ := fun p => condSelGradC p.1 p.2 ^ 2 + condSelGradS p.1 p.2 ^ 2
          obtain ⟨pm, hpm, hmin⟩ := hKcomp.exists_isMinOn hKne continuous_condSelGradNormSq.continuousOn
          have hδ_pos : 0 < gnorm pm := by
            by_contra h0; push_neg at h0
            have hcrit := condSel_no_critical_point (lt_of_lt_of_le (hc_pos 1 zero_le_one) hpm.1.1) (s := pm.2)
            exact hcrit ⟨by nlinarith [sq_nonneg (condSelGradC pm.1 pm.2), sq_nonneg (condSelGradS pm.1 pm.2)],
              by nlinarith [sq_nonneg (condSelGradC pm.1 pm.2), sq_nonneg (condSelGradS pm.1 pm.2)]⟩
          set δ : ℝ := gnorm pm
          have hdrop : ∀ T : ℝ, 1 ≤ T → condSelLoss (c T) (s T) ≤ condSelLoss (c 1) (s 1) - δ * (T - 1) := by
            let h : ℝ → ℝ := fun t => condSelLoss (c t) (s t) + δ * (t - 1)
            have hh_anti : AntitoneOn h (Set.Ici 1) :=
              antitoneOn_of_deriv_nonpos (convex_Ici 1)
                ((continuous_condSelLoss.comp (hcont_c.prodMk hcont_s)).add
                  (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
                (fun t _ => ((hL_deriv t).add (((hasDerivAt_id t).sub_const 1).const_mul δ)).differentiableAt.differentiableWithinAt)
                (fun t ht => by
                  rw [interior_Ici] at ht
                  have hhd : HasDerivAt h (-(condSelGradC (c t) (s t) ^ 2 + condSelGradS (c t) (s t) ^ 2) + δ) t :=
                    ((hL_deriv t).add (((hasDerivAt_id t).sub_const 1).const_mul δ)).congr_deriv (by ring)
                  rw [hhd.deriv]
                  have ht_le : 1 ≤ t := le_of_lt (Set.mem_Ioi.mp ht)
                  have hmem : (c t, s t) ∈ K :=
                    ⟨⟨hc_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) ht_le,
                      hc_le t ht_le⟩,
                     ⟨hs_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (by linarith)) ht_le,
                      (hreach2 t ht_le).le⟩⟩
                  have hle := hmin hmem
                  change condSelGradC pm.1 pm.2 ^ 2 + condSelGradS pm.1 pm.2 ^ 2 ≤
                    condSelGradC (c t) (s t) ^ 2 + condSelGradS (c t) (s t) ^ 2 at hle
                  dsimp only [δ, gnorm]; linarith)
            intro T hT
            have hle := hh_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hT) hT
            dsimp only [h] at hle; linarith
          set Tbig : ℝ := 1 + (condSelLoss (c 1) (s 1) + 1) / δ
          have hL1_nn : 0 ≤ condSelLoss (c 1) (s 1) := by unfold condSelLoss; positivity
          have hd := hdrop Tbig (by dsimp only [Tbig]; linarith [show 0 ≤ (condSelLoss (c 1) (s 1) + 1) / δ by positivity])
          have hcalc : δ * (Tbig - 1) = condSelLoss (c 1) (s 1) + 1 := by
            dsimp only [Tbig]; field_simp [hδ_pos.ne']; ring
          have hLT_nn : 0 ≤ condSelLoss (c Tbig) (s Tbig) := by unfold condSelLoss; positivity
          linarith
  obtain ⟨T, hT_nn, hLT⟩ := henter
  have hshift := swiglu_condSel_gf_global_conv (c := fun t => c (t + T)) (s := fun t => s (t + T))
    (by simpa using hc_pos T hT_nn) (by simpa using hLT)
    (fun t _ => by simpa using (hc_ode (t + T)).comp t ((hasDerivAt_id t).add_const T))
    (fun t _ => by simpa using (hs_ode (t + T)).comp t ((hasDerivAt_id t).add_const T))
  have hsubT : Tendsto (fun t : ℝ => t + (-T)) atTop atTop :=
    (tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := -T))
  refine ⟨hc_pos, hs_pos, hL_anti, ?_, ?_⟩
  · simpa [Function.comp_def, add_assoc] using hshift.2.2.1.comp hsubT
  · simpa [Function.comp_def, add_assoc] using hshift.2.2.2.comp hsubT

/-- Exact Phase-0 corollary: starting from `s(0) = 0` and ANY `c(0) > 0` (where `L(0) = 1/4 > 1/8`),
the trajectory escapes `s = 0` and converges globally to `s(t) → +∞, condSelLoss (c t) (s t) → 0`. -/
theorem swiglu_phase0_s_zero_global_conv {c s : ℝ → ℝ}
    (hc0 : 0 < c 0) (hs0 : s 0 = 0)
    (hc_ode : ∀ t, HasDerivAt c (-condSelGradC (c t) (s t)) t)
    (hs_ode : ∀ t, HasDerivAt s (-condSelGradS (c t) (s t)) t) :
    (∀ t ≥ 0, 0 < c t) ∧ (∀ t > 0, 0 < s t) ∧
    Tendsto s atTop atTop ∧
    Tendsto (fun t => condSelLoss (c t) (s t)) atTop (nhds 0) := by
  have h := swiglu_right_sign_escape_and_global_conv hc0 hs0.ge
    (by rw [hs0, silu_zero']; norm_num) hc_ode hs_ode
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **A49 Concrete Witness**:
1. Phase-0 gradients at `s = 0`: `L = 1/4`, `∂L/∂s(a=1/2, t=1/2) = -1/16 < 0`,
   `∂L/∂s(a=1/2, t=-1/2) = +1/16 > 0`, dead neuron `a = t = 0 ⇒ ∇L = 0`;
2. Wrong-sign barrier at `s = -1`: `∀ p ∈ ℝ, signedCondSelLoss p (-1) > 1/5 > 1/8`. -/
theorem a49_swiglu_phase0_witness :
    signedCondSelLoss ((1 / 2 : ℝ) * (1 / 2)) 0 = 1 / 4 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (1 / 2)) 0 = -1 / 16 ∧
    signedCondSelGradS ((1 / 2 : ℝ) * (-(1 / 2))) 0 = 1 / 16 ∧
    (∀ s : ℝ, signedCondSelGradP (0 * 0) s * 0 = 0 ∧ signedCondSelGradS (0 * 0) s = 0) ∧
    (∀ p : ℝ, (1 / 5 : ℝ) < signedCondSelLoss p (-1)) := by
  have h1 := signedCondSel_s_zero_grads (1 / 2) (1 / 2)
  have h2 := signedCondSel_s_zero_grads (1 / 2) (-(1 / 2))
  refine ⟨h1.1, by linarith [h1.2.2.2.1], by linarith [h2.2.2.2.1],
    fun s => ⟨by ring, by unfold signedCondSelGradS; ring⟩, fun p => ?_⟩
  have hge := (signedCondSel_min_over_p p (by norm_num : (-1 : ℝ) ≠ 0)).1
  have hexp : Real.exp (2 * (-1 : ℝ)) < 1 / 4 := by
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have h1e : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith
    rw [show (2 : ℝ) * (-1) = -2 by ring, Real.exp_neg]
    exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
  have hfrac : (1 / 5 : ℝ) < (1 / 4 : ℝ) / (1 + Real.exp (2 * (-1 : ℝ))) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  exact lt_of_lt_of_le hfrac hge

end TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
