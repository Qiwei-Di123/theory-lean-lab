import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoSCycle

/-!
# A57 (`A-4` | `A53 × A54 × A55 × A56`):
# Unconditional Coupled 2D `SwiGLU` Ridge-Tube Invariance & Finite-Time Progressive Sharpening
# Past `3 / 4 < η * silu s_T` (Discharging `A55`'s Trajectory Assumption!)

Closes the explicit conditional gap in `A55.condSel_crosses_threshold_of_le_optU`
(*"assumes `∀ t, c_t² ≤ condSelOptU s_t` along the trajectory"*):

1. **Exact `α'(s)/α(s)` Formula & Ratio Bounds (`condSelAlphaDeriv_div_eq`,
   `condSelAlphaDeriv_div_le`, `condSelAlpha_ratio_le`, `silu_ge_nine_tenths`)**:
   - Exact identity for ALL `s > 0`:
     `α'(s) / α(s) = 1 / s + exp (-s) / (1 + exp (-s)) - 2 * exp (-2 * s) / (1 + exp (-2 * s))`.
   - Elementary global upper bound `α'(s) / α(s) ≤ 3 / (2 * s)` for ALL `s > 0`
     (via `e^s ≥ 1 + s + s²/2 ≥ 2 s`).
   - MVT log-derivative ratio bound: for ALL `1 ≤ s ≤ s'` with `3 * (s' - s) ≤ s`,
     `α(s') / α(s) ≤ exp (3 * (s' - s) / (2 * s)) ≤ 1 + 3 * (s' - s) / s`.
   - For ALL `s ≥ 3`: `exp s ≥ 19`, `silu s ≥ (9 / 10) * s`, `1 / (1 + exp (2 * s)) ≤ 1 / 300`.

2. **Two-Sided Exponentially Tight Forward-Invariant Ridge Tube (`condSelTubeRadius`,
   `condSelTube_step`, `condSelTube_invariant`)**:
   Define `condSelTubeRadius s := 1 / (2 * (1 + Real.exp (2 * s)))`.
   For **ALL `η > 0`** (NO small-`η` restriction beyond `η * silu s ≤ 3 / 4`!),
   **ALL `s ≥ 3`**, and **ALL `c > 0`** with **`|c² * condSelAlpha s - 1| ≤ condSelTubeRadius s`**:
   Let `(c₁, s₁) = condSelGDStep η (c, s)`. Then:
   - `c₁ > 0` and `s₁ > s ≥ 3`;
   - `η / (8 * (1 + exp (2 * s))) ≤ s₁ - s ≤ (3 / 4) * η / (1 + exp (2 * s))`;
   - `condSelGradS c s ≤ -1 / (8 * (1 + exp (2 * s))) < 0`;
   - **`|c₁² * condSelAlpha s₁ - 1| ≤ condSelTubeRadius s₁`** (exact 2-sided invariance,
     completely absorbing `O(η)` readout overshoot!).

3. **Unconditional Finite-Time Progressive Sharpening (`condSel_uncond_crosses_three_quarters_eos`)**:
   For **ALL `η > 0`** and **ALL `(c₀, s₀)`** with `c₀ > 0`, `s₀ ≥ 3`, and
   `|c₀² * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀` (ZERO trajectory assumption `∀ t, c_t² ≤ optU s_t`!),
   with explicit step bound `T_max := Nat.ceil ((max s₀ (1 / η) - s₀) * 8 * (1 + exp (2 * max s₀ (1 / η))) / η) + 1`,
   proves `∃ T ≤ T_max, 3 / 4 < η * silu ((condSelGDStep η)^[T] (c₀, s₀)).2` while maintaining strict
   gate climb (`condSelGradS < 0`) and exact ridge-tube tracking at every step `t < T`!

4. **Concrete Witness (`a57_swiglu_uncond_eos_witness`)**:
   On the exact optimal ridge at `s₀ = 3` (`c₀ = √(condSelOptU 3)`) for **every** `0 < η ≤ 1 / 4`
   (including `η = 1/4` where `η * silu 3 < 3/4` and `η = 1/100`), coupled 2D discrete GD
   unconditionally crosses `3 / 4 < η * silu s_T` in explicit finite time while staying inside the
   exponentially tight ridge tube `|c_t² * α(s_t) - 1| ≤ 1 / (2 (1 + e^{2 s_t}))` at every step `t < T`.
-/

open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoS

namespace TheoryLab.NNSubRiemannian.A57SwiGLUUncondEoS

/-! ### 1. Exact `α'(s)/α(s)` Formula & Elementary Exponential Bounds -/

/-- Exact logarithmic derivative of `condSelAlpha s = silu s * (1 + exp (-2 * s))` for `s > 0`. -/
theorem condSelAlphaDeriv_div_eq {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s =
      1 / s + Real.exp (-s) / (1 + Real.exp (-s)) -
        2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) := by
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs
  have h1 : 0 < 1 + Real.exp (-s) := by positivity
  have h2 : 0 < 1 + Real.exp (-2 * s) := by positivity
  have hsig : sigmoid s = (1 + Real.exp (-s))⁻¹ := rfl
  have hsd : siluDeriv s = sigmoid s * (1 + s * (Real.exp (-s) * sigmoid s)) := by
    unfold siluDeriv
    have h1m : 1 - sigmoid s = Real.exp (-s) * sigmoid s := by
      rw [hsig]; field_simp [h1.ne']; ring
    rw [h1m]
  unfold condSelAlphaDeriv condSelAlpha
  rw [hsd]
  unfold silu
  rw [hsig]
  field_simp [hs.ne', h1.ne', h2.ne']

/-- Universal upper bound `α'(s) / α(s) ≤ 3 / (2 * s)` for ALL `s > 0`. -/
theorem condSelAlphaDeriv_div_le {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 3 / (2 * s) := by
  rw [condSelAlphaDeriv_div_eq hs]
  have hterm2_nn : 0 ≤ 2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) := by positivity
  have hexp_ge : 2 * s ≤ Real.exp s := by
    have hsum := Real.sum_le_exp_of_nonneg hs.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    nlinarith [sq_nonneg (s - 1)]
  have hterm1_le : Real.exp (-s) / (1 + Real.exp (-s)) ≤ 1 / (2 * s) := by
    have heq : Real.exp (-s) / (1 + Real.exp (-s)) = 1 / (1 + Real.exp s) := by
      rw [Real.exp_neg]
      have hpos : 0 < Real.exp s := Real.exp_pos s
      field_simp [hpos.ne', (show 0 < 1 + (Real.exp s)⁻¹ by positivity).ne',
        (show 0 < 1 + Real.exp s by positivity).ne']
      ring
    rw [heq]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsum : 1 / s + 1 / (2 * s) = 3 / (2 * s) := by field_simp [hs.ne']; ring
  linarith

/-- Elementary bound `exp u ≤ 1 + 2 * u` for `0 ≤ u ≤ 1 / 2`. -/
private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hinv : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ hpos h1
  have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
    rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
  exact hinv.trans h2

/-- MVT logarithmic-derivative bound: for `1 ≤ s ≤ s'`,
`α(s') / α(s) ≤ exp (3 * (s' - s) / (2 * s))`, and when `3 * (s' - s) ≤ s`,
`α(s') / α(s) ≤ 1 + 3 * (s' - s) / s`. -/
theorem condSelAlpha_ratio_le {s s' : ℝ} (hs : 1 ≤ s) (hss : s ≤ s') :
    condSelAlpha s' / condSelAlpha s ≤ Real.exp (3 * (s' - s) / (2 * s)) ∧
    (3 * (s' - s) ≤ s → condSelAlpha s' / condSelAlpha s ≤ 1 + 3 * (s' - s) / s) := by
  have hs_pos : 0 < s := by linarith
  let g : ℝ → ℝ := fun t => Real.log (condSelAlpha t) - (3 / (2 * s)) * t
  have hderiv : ∀ t ∈ Set.Icc s s',
      HasDerivAt g (condSelAlphaDeriv t / condSelAlpha t - 3 / (2 * s)) t := fun t ht => by
    have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht.1
    have hlog := (hasDerivAt_condSelAlpha t).log (condSelAlpha_pos ht_pos).ne'
    have hlin := ((hasDerivAt_id t).const_mul (3 / (2 * s))).congr_deriv (mul_one _)
    exact hlog.sub hlin
  have hanti : AntitoneOn g (Set.Icc s s') := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s s')
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht_mem := interior_subset ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs_pos ht_mem.1
    rw [(hderiv t ht_mem).deriv]
    have h1 := condSelAlphaDeriv_div_le ht_pos
    have h2 : 3 / (2 * t) ≤ 3 / (2 * s) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [ht_mem.1])
    linarith
  have hlog_le : Real.log (condSelAlpha s') - Real.log (condSelAlpha s) ≤
      3 * (s' - s) / (2 * s) := by
    have h := hanti ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
    dsimp only [g] at h
    have : (3 / (2 * s)) * (s' - s) = 3 * (s' - s) / (2 * s) := by ring
    linarith
  have hαs : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hαs' : 0 < condSelAlpha s' := condSelAlpha_pos (by linarith)
  have hrat : condSelAlpha s' / condSelAlpha s ≤ Real.exp (3 * (s' - s) / (2 * s)) := by
    rw [← Real.log_div hαs'.ne' hαs.ne'] at hlog_le
    calc condSelAlpha s' / condSelAlpha s
        = Real.exp (Real.log (condSelAlpha s' / condSelAlpha s)) :=
            (Real.exp_log (div_pos hαs' hαs)).symm
      _ ≤ Real.exp (3 * (s' - s) / (2 * s)) := Real.exp_le_exp.mpr hlog_le
  refine ⟨hrat, fun hsmall => ?_⟩
  have hu0 : 0 ≤ 3 * (s' - s) / (2 * s) := div_nonneg (by linarith) (by linarith)
  have hu1 : 3 * (s' - s) / (2 * s) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have he := exp_le_one_add_two_mul hu0 hu1
  have hrew : 1 + 2 * (3 * (s' - s) / (2 * s)) = 1 + 3 * (s' - s) / s := by
    field_simp [hs_pos.ne']
  exact hrat.trans (by rwa [hrew] at he)

/-- Elementary `s ≥ 3` bounds: `exp s ≥ 19`, `silu s ≥ (9 / 10) * s`, and
`1 / (1 + exp (2 * s)) ≤ 1 / 300`. -/
lemma exp_silu_bounds_ge_three {s : ℝ} (hs : 3 ≤ s) :
    (19 : ℝ) ≤ Real.exp s ∧
    (9 / 10 : ℝ) * s ≤ silu s ∧
    1 / (1 + Real.exp (2 * s)) ≤ 1 / 300 := by
  have he1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3 : (19 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 : (2.71 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := by nlinarith
    have h3 : (2.71 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by nlinarith
    linarith
  have hes : (19 : ℝ) ≤ Real.exp s := he3.trans (Real.exp_le_exp.mpr hs)
  have hsig : (9 / 10 : ℝ) ≤ sigmoid s := by
    unfold sigmoid
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp s := Real.exp_pos s
    have heq : (1 + (Real.exp s)⁻¹)⁻¹ = Real.exp s / (1 + Real.exp s) := by
      field_simp [hpos.ne', (show 0 < 1 + (Real.exp s)⁻¹ by positivity).ne',
        (show 0 < 1 + Real.exp s by positivity).ne']
      ring
    rw [heq, le_div_iff₀ (by linarith)]
    linarith
  have hsilu : (9 / 10 : ℝ) * s ≤ silu s := by
    unfold silu; nlinarith
  have he2s : (361 : ℝ) ≤ Real.exp (2 * s) := by
    have : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith
  have hq : 1 / (1 + Real.exp (2 * s)) ≤ 1 / 300 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact ⟨hes, hsilu, hq⟩

/-! ### 2. Forward-Invariant Two-Sided Ridge Tube `|y - 1| ≤ 1 / (2 (1 + e^{2s}))` -/

/-- Exponentially tight two-sided readout ridge tube radius `B(s) = 1 / (2 (1 + exp (2 * s)))`. -/
noncomputable def condSelTubeRadius (s : ℝ) : ℝ :=
  1 / (2 * (1 + Real.exp (2 * s)))

lemma condSelTubeRadius_pos (s : ℝ) : 0 < condSelTubeRadius s := by
  unfold condSelTubeRadius; positivity

lemma condSelTubeRadius_antitone : Antitone condSelTubeRadius := fun s₁ s₂ h => by
  unfold condSelTubeRadius
  exact one_div_le_one_div_of_le (by positivity)
    (by linarith [Real.exp_le_exp.mpr (show 2 * s₁ ≤ 2 * s₂ by linarith)])

private lemma condSelTubeRadius_drop_le {s s₁ : ℝ} (_hs : 3 ≤ s) (hss : s ≤ s₁)
    (hstep : s₁ - s ≤ 1 / 4) :
    condSelTubeRadius s - condSelTubeRadius s₁ ≤ 2 * (s₁ - s) / (1 + Real.exp (2 * s)) := by
  have he1 : 0 < 1 + Real.exp (2 * s) := by positivity
  have he2 : 0 < 1 + Real.exp (2 * s₁) := by positivity
  have hexp_diff : Real.exp (2 * s₁) - Real.exp (2 * s) ≤ 4 * (s₁ - s) * Real.exp (2 * s) := by
    have hmul : Real.exp (2 * s₁) - Real.exp (2 * s) =
        Real.exp (2 * s) * (Real.exp (2 * (s₁ - s)) - 1) := by
      rw [mul_sub, mul_one, ← Real.exp_add, show 2 * s + 2 * (s₁ - s) = 2 * s₁ by ring]
    have he := exp_le_one_add_two_mul (by linarith : 0 ≤ 2 * (s₁ - s)) (by linarith)
    rw [hmul]; nlinarith [Real.exp_pos (2 * s)]
  have hsub : condSelTubeRadius s - condSelTubeRadius s₁ =
      (Real.exp (2 * s₁) - Real.exp (2 * s)) /
        (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * s₁))) := by
    unfold condSelTubeRadius; field_simp [he1.ne', he2.ne']; ring
  rw [hsub]
  have hnum : (Real.exp (2 * s₁) - Real.exp (2 * s)) /
      (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * s₁))) ≤
      (4 * (s₁ - s) * Real.exp (2 * s)) /
        (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * s₁))) :=
    div_le_div_of_nonneg_right hexp_diff (by positivity)
  have hfac : Real.exp (2 * s) ≤ 1 + Real.exp (2 * s₁) := by
    linarith [Real.exp_le_exp.mpr (show 2 * s ≤ 2 * s₁ by linarith)]
  have hden : (4 * (s₁ - s) * Real.exp (2 * s)) /
      (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * s₁))) ≤
      2 * (s₁ - s) / (1 + Real.exp (2 * s)) := by
    rw [div_le_div_iff₀ (by positivity) he1]
    nlinarith [mul_nonneg (show 0 ≤ s₁ - s by linarith) he1.le]
  exact hnum.trans hden

set_option maxHeartbeats 400000 in
/-- **A57 Theorem 1 (`condSelTube_step`)**: Exact one-step invariance and strict gate-climb
bound for coupled 2D `SwiGLU` discrete GD inside `|c² α(s) - 1| ≤ condSelTubeRadius s` for ALL
`η > 0` with `η * silu s ≤ 3 / 4` and ALL `s ≥ 3` (zero small-`η` restriction!). -/
theorem condSelTube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 3 ≤ s) (hz_hi : η * silu s ≤ 3 / 4)
    (htube : |c ^ 2 * condSelAlpha s - 1| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1| ≤ condSelTubeRadius p₁.2 := by
  intro p₁ q
  have hs_pos : 0 < s := by linarith
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hb := exp_silu_bounds_ge_three hs
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_le : q ≤ 1 / 300 := hb.2.2
  have hsilu_pos : 0 < silu s := by nlinarith [hb.2.1]
  set z : ℝ := η * silu s
  have hz_pos : 0 < z := mul_pos hη hsilu_pos
  set y : ℝ := c ^ 2 * condSelAlpha s
  have hy_abs : |y - 1| ≤ q / 2 := by
    have : condSelTubeRadius s = q / 2 := by
      dsimp only [condSelTubeRadius, q]; rw [div_div, mul_comm]
    rwa [this] at htube
  have hy_lo : 1 - q / 2 ≤ y := by linarith [(abs_le.mp hy_abs).1]
  have hy_hi : y ≤ 1 + q / 2 := by linarith [(abs_le.mp hy_abs).2]
  have hy_pos : 0 < y := by linarith
  -- Step 1: exact `condSelGradS` two-sided bounds
  have hgs_eq := condSelGradS_eq_of_y c s hs_pos
  have hE_eq : Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 =
      (1 / (1 + Real.exp (-2 * s))) * q := by
    dsimp only [q]
    have hneg : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
      rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
    rw [hneg]
    have hpos : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
    field_simp [hpos.ne', (show 0 < 1 + (Real.exp (2 * s))⁻¹ by positivity).ne',
      (show 0 < 1 + Real.exp (2 * s) by positivity).ne']
    ring
  have hαd_pos : 0 < condSelAlphaDeriv s / condSelAlpha s :=
    div_pos (condSelAlphaDeriv_pos hs_pos) hα_pos
  have hαd_le : condSelAlphaDeriv s / condSelAlpha s ≤ 1 / 2 :=
    (condSelAlphaDeriv_div_le hs_pos).trans
      (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hy_prod_abs : |y * (y - 1)| ≤ (3 / 5 : ℝ) * q := by
    rw [abs_mul, abs_of_pos hy_pos]
    have hy_le : y ≤ 6 / 5 := by linarith
    exact (mul_le_mul hy_le hy_abs (abs_nonneg _) (by norm_num)).trans (by linarith)
  have hterm_abs : |y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)| ≤ (3 / 10 : ℝ) * q := by
    rw [abs_mul, abs_of_pos hαd_pos]
    exact (mul_le_mul hy_prod_abs hαd_le hαd_pos.le (by positivity)).trans (by linarith)
  have hinv_lo : (1 / 2 : ℝ) ≤ 1 / (1 + Real.exp (-2 * s)) := by
    have : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinv_hi : 1 / (1 + Real.exp (-2 * s)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.exp_pos (-2 * s)]) (by positivity)
  have hinv_pos : 0 < 1 / (1 + Real.exp (-2 * s)) := by positivity
  have hbrack_lo : -(3 / 2 : ℝ) * q ≤
      q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
    have h1 : -q ≤ q * ((y - 1) ^ 2 - 1) := by
      have : -1 ≤ (y - 1) ^ 2 - 1 := by linarith [sq_nonneg (y - 1)]
      exact (mul_le_mul_of_nonneg_left this hq_pos.le).trans_eq' (by ring)
    linarith [(abs_le.mp hterm_abs).1]
  have hbrack_hi :
      q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) ≤
        -(1 / 2 : ℝ) * q := by
    have hsq_le : (y - 1) ^ 2 ≤ (q / 2) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos (half_pos hq_pos)])
    have hq_sq : (q / 2) ^ 2 ≤ 1 / 5 := by
      rw [sq]
      exact (mul_self_le_mul_self (by linarith only [hq_pos]) (show q / 2 ≤ 1 / 600 by linarith only [hq_le])).trans (by norm_num)
    have h1 : q * ((y - 1) ^ 2 - 1) ≤ -(4 / 5 : ℝ) * q :=
      (mul_le_mul_of_nonneg_left (show (y - 1) ^ 2 - 1 ≤ -(4 / 5 : ℝ) by linarith) hq_pos.le).trans_eq (by ring)
    linarith [(abs_le.mp hterm_abs).2]
  have hgs_fac : condSelGradS c s =
      (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
        (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) := by
    dsimp only [y] at hgs_eq ⊢
    rw [hgs_eq, hE_eq]; ring
  have hgs_hi : condSelGradS c s ≤ -q / 8 := by
    rw [hgs_fac]
    have h1 := mul_le_mul_of_nonneg_left hbrack_hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hinv_pos.le)
    have h2 : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * (-(1 / 2 : ℝ) * q) ≤ -q / 8 := by
      have := mul_le_mul_of_nonneg_right hinv_lo hq_pos.le
      linarith
    exact h1.trans h2
  have hgs_lo : -(3 / 4 : ℝ) * q ≤ condSelGradS c s := by
    rw [hgs_fac]
    have h1 := mul_le_mul_of_nonneg_left hbrack_lo (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hinv_pos.le)
    have h2 : -(3 / 4 : ℝ) * q ≤ (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * (-(3 / 2 : ℝ) * q) := by
      have := mul_le_mul_of_nonneg_right hinv_hi hq_pos.le
      linarith
    exact h2.trans h1
  -- Step 2: `p₁` step bounds
  have hs1_sub_lo : η * q / 8 ≤ p₁.2 - s := by
    have hm := mul_le_mul_of_nonneg_left hgs_hi hη.le
    dsimp only [p₁, condSelGDStep]; linarith only [hm]
  have hs1_sub_hi : p₁.2 - s ≤ (3 / 4 : ℝ) * η * q := by
    have hm := mul_le_mul_of_nonneg_left hgs_lo hη.le
    dsimp only [p₁, condSelGDStep]; linarith only [hm]
  have hs1_gt : s < p₁.2 := by linarith only [hs1_sub_lo, mul_pos hη hq_pos]
  have hc1_pos : 0 < p₁.1 := by
    dsimp only [p₁, condSelGDStep]
    rw [condSelGradC_exact_factor]
    have hfac : 0 < 1 - z * (y - 1) := by
      have hm := mul_le_mul_of_nonneg_left (abs_le.mp hy_abs).2 hz_pos.le
      have hq' : z * (q / 2) ≤ (3 / 4 : ℝ) * (1 / 600) := by
        exact mul_le_mul hz_hi (by linarith only [hq_le]) (by linarith only [hq_pos]) (by norm_num)
      linarith only [hm, hq']
    have heq : c - η * (c * silu s * (y - 1)) = c * (1 - z * (y - 1)) := by dsimp only [z]; ring
    rw [heq]; exact mul_pos hc hfac
  -- Step 3: `α(s₁) / α(s)` and `B(s₁)` bounds
  have hη_le : η ≤ (10 / 9 : ℝ) * z / s := by
    rw [le_div_iff₀ hs_pos]
    have hm := mul_le_mul_of_nonneg_left hb.2.1 hη.le
    dsimp only [z]; linarith only [hm]
  have hds_zq : p₁.2 - s ≤ (5 / 6 : ℝ) * z * q / s := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 3 / 4)) hq_pos.le
    have h2 : (3 / 4 : ℝ) * ((10 / 9 : ℝ) * z / s) * q = (5 / 6 : ℝ) * z * q / s := by ring
    linarith only [hs1_sub_hi, h1, h2]
  have hzq_le : z * q ≤ (3 / 4 : ℝ) * (1 / 300) :=
    mul_le_mul hz_hi hq_le hq_pos.le (by norm_num)
  have hds_small : 3 * (p₁.2 - s) ≤ s := by
    have h1 : (5 / 6 : ℝ) * z * q / s ≤ (5 / 6 : ℝ) * ((3 / 4) * (1 / 300)) / 3 :=
      div_le_div₀ (by positivity) (by linarith only [hzq_le]) (by norm_num) hs
    linarith only [hds_zq, h1, hs]
  have hrat_zq : condSelAlpha p₁.2 / condSelAlpha s ≤ 1 + (5 / 18 : ℝ) * z * q := by
    have hr := (condSelAlpha_ratio_le (by linarith only [hs] : 1 ≤ s) hs1_gt.le).2 hds_small
    have h1 : 3 * (p₁.2 - s) / s ≤ (5 / 2 : ℝ) * z * q / s ^ 2 := by
      rw [div_le_div_iff₀ hs_pos (sq_pos_of_pos hs_pos)]
      have hds' : (p₁.2 - s) * s ≤ (5 / 6 : ℝ) * z * q := (le_div_iff₀ hs_pos).mp hds_zq
      have hm := mul_le_mul_of_nonneg_right hds' hs_pos.le
      linarith only [hm]
    have h2 : (5 / 2 : ℝ) * z * q / s ^ 2 ≤ (5 / 18 : ℝ) * z * q := by
      rw [div_le_iff₀ (sq_pos_of_pos hs_pos)]
      have hs2 : (9 : ℝ) ≤ s ^ 2 := by nlinarith only [hs]
      have hm := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ (5 / 18 : ℝ) * z * q by positivity)
      linarith only [hm]
    linarith only [hr, h1, h2]
  have hrat_hi : condSelAlpha p₁.2 / condSelAlpha s ≤ 1 + (5 / 24 : ℝ) * q := by
    have hm := mul_le_mul_of_nonneg_right hz_hi hq_pos.le
    linarith only [hrat_zq, hm]
  have hrat_lo : 1 ≤ condSelAlpha p₁.2 / condSelAlpha s := by
    have hmono : MonotoneOn condSelAlpha (Set.Icc s p₁.2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc s p₁.2)
        (fun t _ => (hasDerivAt_condSelAlpha t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_condSelAlpha t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hasDerivAt_condSelAlpha t).deriv]
          exact (condSelAlphaDeriv_pos (by linarith [(interior_subset ht).1])).le)
    exact (one_le_div hα_pos).mpr (hmono ⟨le_rfl, hs1_gt.le⟩ ⟨hs1_gt.le, le_rfl⟩ hs1_gt.le)
  have hdrop : condSelTubeRadius s - condSelTubeRadius p₁.2 ≤ (1 / 100 : ℝ) * z * q := by
    have hds_step : p₁.2 - s ≤ 1 / 4 := by
      have : (5 / 6 : ℝ) * z * q / s ≤ (5 / 6 : ℝ) * ((3 / 4) * (1 / 300)) / 3 :=
        div_le_div₀ (by positivity) (by linarith only [hzq_le]) (by norm_num) hs
      linarith only [hds_zq, this]
    have hd := condSelTubeRadius_drop_le hs hs1_gt.le hds_step
    have hds_le_zq : p₁.2 - s ≤ (5 / 18 : ℝ) * z * q := by
      have : (5 / 6 : ℝ) * z * q / s ≤ (5 / 6 : ℝ) * z * q / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
      linarith only [hds_zq, this]
    have : 2 * (p₁.2 - s) / (1 + Real.exp (2 * s)) ≤ (1 / 100 : ℝ) * z * q := by
      have hrew : 2 * (p₁.2 - s) / (1 + Real.exp (2 * s)) = 2 * (p₁.2 - s) * q := by
        dsimp only [q]; ring
      rw [hrew]
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hds_le_zq (by norm_num : (0 : ℝ) ≤ 2)) hq_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hq_le (show 0 ≤ (5 / 9 : ℝ) * z * q by positivity)
      linarith only [hm1, hm2, mul_nonneg hz_pos.le hq_pos.le]
    exact hd.trans this
  have hBs_eq : condSelTubeRadius s = q / 2 := by
    dsimp only [condSelTubeRadius, q]; rw [div_div, mul_comm]
  have hB1_zq : q / 2 - (1 / 100 : ℝ) * z * q ≤ condSelTubeRadius p₁.2 := by
    linarith only [hdrop, hBs_eq]
  have hB1_lo : (49 / 100 : ℝ) * q ≤ condSelTubeRadius p₁.2 := by
    have hm := mul_le_mul_of_nonneg_right hz_hi hq_pos.le
    linarith only [hB1_zq, hm, hq_pos]
  -- Step 4: exact factorization `y₁ = y * (1 - z * (y - 1))² * (α(s₁) / α(s))`
  set r : ℝ := condSelAlpha p₁.2 / condSelAlpha s
  have hy1_eq : p₁.1 ^ 2 * condSelAlpha p₁.2 = y * (1 - z * (y - 1)) ^ 2 * r := by
    have hc1_eq : p₁.1 = c * (1 - z * (y - 1)) := by
      dsimp only [p₁, condSelGDStep, z, y]
      rw [condSelGradC_exact_factor]; ring
    rw [hc1_eq]
    dsimp only [y, r]
    field_simp [hα_pos.ne']
  have hg_nn : 0 ≤ y * (1 - z * (y - 1)) ^ 2 := mul_nonneg hy_pos.le (sq_nonneg _)
  -- Step 5: prove `|y₁ - 1| ≤ condSelTubeRadius p₁.2` by splitting on `y ≥ 1` vs `y < 1`
  have habs_y1 : |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1| ≤ condSelTubeRadius p₁.2 := by
    rw [hy1_eq, abs_le]
    rcases le_or_gt 1 y with hy1 | hy1
    · set d : ℝ := y - 1
      have hd0 : 0 ≤ d := by linarith
      have hd1 : d ≤ q / 2 := by linarith
      have hg_eq : y * (1 - z * (y - 1)) ^ 2 =
          1 + (1 - 2 * z) * d - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3 := by
        have : y = 1 + d := by dsimp only [d]; ring
        rw [this, show 1 + d - 1 = d by ring]; ring
      have hg_hi : y * (1 - z * (y - 1)) ^ 2 ≤ 1 + d - (3 / 2 : ℝ) * z * d := by
        rw [hg_eq]
        have h1 : z ^ 2 * d ^ 3 ≤ (1 / 2 : ℝ) * z * d := by
          have hd2 : d ^ 2 ≤ 1 / 2 := by
            have : d ≤ 1 / 2 := by linarith only [hd1, hq_le]
            nlinarith only [hd0, this]
          have hzd : z * d ^ 2 ≤ 1 / 2 := by nlinarith only [hz_pos, hz_hi, hd2]
          have hm := mul_le_mul_of_nonneg_right hzd (mul_nonneg hz_pos.le hd0)
          linarith only [hm]
        have h2 : 0 ≤ z * (2 - z) * d ^ 2 :=
          mul_nonneg (mul_nonneg hz_pos.le (by linarith only [hz_hi])) (sq_nonneg d)
        linarith only [h1, h2]
      have hg_lo : 1 - (1 / 2 : ℝ) * d - 2 * d ^ 2 ≤ y * (1 - z * (y - 1)) ^ 2 := by
        rw [hg_eq]
        have h1 : -(1 / 2 : ℝ) * d ≤ (1 - 2 * z) * d :=
          mul_le_mul_of_nonneg_right (by linarith only [hz_hi]) hd0
        have h2 : z * (2 - z) * d ^ 2 ≤ 2 * d ^ 2 := by
          have hz2 : z * (2 - z) ≤ 2 := by nlinarith only [hz_pos, hz_hi]
          exact mul_le_mul_of_nonneg_right hz2 (sq_nonneg d)
        have h3 : 0 ≤ z ^ 2 * d ^ 3 := by positivity
        linarith only [h1, h2, h3]
      constructor
      · have hlo : 1 - (1 / 2 : ℝ) * d - 2 * d ^ 2 ≤ y * (1 - z * (y - 1)) ^ 2 * r := by
          have hm := mul_le_mul_of_nonneg_left hrat_lo hg_nn
          linarith only [hg_lo, hm]
        have hd2 : d ^ 2 ≤ q ^ 2 / 4 := by
          nlinarith only [hd0, hd1]
        have hq2 : q ^ 2 ≤ q / 300 := by
          nlinarith only [hq_pos, hq_le]
        linarith only [hlo, hd1, hd2, hq2, hB1_lo, hq_pos]
      · have hg_pos_bd : 0 ≤ 1 + d - (3 / 2 : ℝ) * z * d := by
          have hm := mul_le_mul_of_nonneg_right hz_hi hd0
          linarith only [hd0, hd1, hq_le, hm]
        have hprod : y * (1 - z * (y - 1)) ^ 2 * r ≤
            (1 + d - (3 / 2 : ℝ) * z * d) * (1 + (5 / 18 : ℝ) * z * q) :=
          (mul_le_mul_of_nonneg_right hg_hi (by linarith only [hrat_lo])).trans
            (mul_le_mul_of_nonneg_left hrat_zq hg_pos_bd)
        have hexp_hi : (1 + d - (3 / 2 : ℝ) * z * d) * (1 + (5 / 18 : ℝ) * z * q) =
            1 + (5 / 18 : ℝ) * z * q +
              d * (1 - (3 / 2 : ℝ) * z + (5 / 18 : ℝ) * z * q - (5 / 12 : ℝ) * z ^ 2 * q) := by
          ring
        have hlin_hi :
            1 + (5 / 18 : ℝ) * z * q +
              d * (1 - (3 / 2 : ℝ) * z + (5 / 18 : ℝ) * z * q - (5 / 12 : ℝ) * z ^ 2 * q) ≤
            1 + q / 2 - (1 / 100 : ℝ) * z * q := by
          set sl : ℝ := 1 - (3 / 2 : ℝ) * z + (5 / 18 : ℝ) * z * q - (5 / 12 : ℝ) * z ^ 2 * q
          rcases le_or_gt sl 0 with hsl | hsl
          · have h1 : d * sl ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd0 hsl
            have hm := mul_le_mul_of_nonneg_right hz_hi hq_pos.le
            linarith only [h1, hm, hq_pos]
          · have h1 : d * sl ≤ (q / 2) * sl := mul_le_mul_of_nonneg_right hd1 hsl.le
            have h2 : (5 / 18 : ℝ) * z * q + (q / 2) * sl ≤ q / 2 - (1 / 100 : ℝ) * z * q := by
              dsimp only [sl]
              have hz2 : 0 ≤ z ^ 2 * q ^ 2 := by positivity
              have hq2 : z * q ^ 2 ≤ z * q / 300 := by
                have hm := mul_le_mul_of_nonneg_left hq_le (mul_nonneg hz_pos.le hq_pos.le)
                linarith only [hm]
              linarith only [hz2, hq2, mul_nonneg hz_pos.le hq_pos.le]
            linarith only [h1, h2]
        linarith only [hprod, hexp_hi, hlin_hi, hB1_zq]
    · set e : ℝ := 1 - y
      have he0 : 0 < e := by linarith only [hy1]
      have he1 : e ≤ q / 2 := by linarith only [hy_lo]
      have hg_eq : y * (1 - z * (y - 1)) ^ 2 =
          1 + (2 * z - 1) * e + z * (z - 2) * e ^ 2 - z ^ 2 * e ^ 3 := by
        have : y = 1 - e := by dsimp only [e]; ring
        rw [this, show 1 - e - 1 = -e by ring]; ring
      have hg_hi : y * (1 - z * (y - 1)) ^ 2 ≤ 1 + q / 4 := by
        rw [hg_eq]
        have h1 : (2 * z - 1) * e ≤ q / 4 := by
          have h2z : 2 * z - 1 ≤ 1 / 2 := by linarith only [hz_hi]
          exact (mul_le_mul_of_nonneg_right h2z he0.le).trans (by linarith only [he1])
        have h2 : z * (z - 2) * e ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hz_pos.le (by linarith only [hz_hi])) (sq_nonneg e)
        have h3 : 0 ≤ z ^ 2 * e ^ 3 := by positivity
        linarith only [h1, h2, h3]
      have hg_lo : 1 - (1 - z) * e ≤ y * (1 - z * (y - 1)) ^ 2 := by
        rw [hg_eq]
        have h1 : -2 * z * e ^ 2 ≤ z * (z - 2) * e ^ 2 := by
          have hz2 : -2 * z ≤ z * (z - 2) := by nlinarith only [hz_pos]
          exact mul_le_mul_of_nonneg_right hz2 (sq_nonneg e)
        have h2 : z ^ 2 * e ^ 3 ≤ z * e ^ 3 := by
          have hz2 : z ^ 2 ≤ z := by nlinarith only [hz_pos, hz_hi]
          exact mul_le_mul_of_nonneg_right hz2 (pow_nonneg he0.le 3)
        have h3 : 2 * z * e ^ 2 + z * e ^ 3 ≤ z * e := by
          have he_bd : 2 * e + e ^ 2 ≤ 1 := by
            have he_s : e ≤ 1 / 600 := by linarith only [he1, hq_le]
            nlinarith only [he0, he_s]
          have hm := mul_le_mul_of_nonneg_left he_bd (mul_nonneg hz_pos.le he0.le)
          linarith only [hm]
        linarith only [h1, h2, h3]
      constructor
      · have hlo : 1 - (1 - z) * e ≤ y * (1 - z * (y - 1)) ^ 2 * r := by
          have hm := mul_le_mul_of_nonneg_left hrat_lo hg_nn
          linarith only [hg_lo, hm]
        have h1 : 1 - (1 - z) * (q / 2) ≤ 1 - (1 - z) * e := by
          have hm := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 1 - z by linarith only [hz_hi])
          linarith only [hm]
        linarith only [hlo, h1, hB1_zq, mul_nonneg hz_pos.le hq_pos.le]
      · have hprod : y * (1 - z * (y - 1)) ^ 2 * r ≤ (1 + q / 4) * (1 + (5 / 24 : ℝ) * q) :=
          (mul_le_mul_of_nonneg_right hg_hi (by linarith only [hrat_lo])).trans
            (mul_le_mul_of_nonneg_left hrat_hi (by positivity))
        have hq2 : q ^ 2 ≤ q / 300 := by nlinarith only [hq_pos, hq_le]
        linarith only [hprod, hq2, hB1_lo, hq_pos]
  exact ⟨hc1_pos, hs1_gt, hgs_hi, hs1_sub_lo, hs1_sub_hi, habs_y1⟩

/-- Inductive preservation of the ridge tube along `condSelGDStep η` while `η * silu s_t ≤ 3 / 4`. -/
theorem condSelTube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t, η * silu ((condSelGDStep η)^[j] (c₀, s₀)).2 ≤ 3 / 4) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧ |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 := by
  intro t
  induction t with
  | zero => intro _; exact ⟨hc₀, le_rfl, htube₀⟩
  | succ t ih =>
    intro hlt
    have hprev := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    have hstep := condSelTube_step hη hprev.1 (hs₀.trans hprev.2.1)
      (hlt t (Nat.lt_succ_self t)) hprev.2.2
    rw [Function.iterate_succ_apply']
    exact ⟨hstep.1, hprev.2.1.trans hstep.2.1.le, hstep.2.2.2.2.2⟩

/-! ### 3. Unconditional Finite-Time Progressive Sharpening Past `3 / 4 < η * silu s_T` -/

/-- **A57 Theorem 2 (`condSel_uncond_crosses_three_quarters_eos`)**:
Completely discharges `A55.condSel_crosses_threshold_of_le_optU`'s trajectory assumption!
For **ALL `η > 0`** and **ALL `(c₀, s₀)`** with `c₀ > 0`, `s₀ ≥ 3`, and
`|c₀² * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀`, coupled 2D `SwiGLU` discrete GD
**unconditionally** crosses **`3 / 4 < η * silu s_T`** within the explicit step bound
`T_max = ⌈(s_hi - s₀) * 8 * (1 + exp (2 * s_hi)) / η⌉₊ + 1` (`s_hi = max s₀ (1 / η)`),
while staying inside the ridge tube with strictly negative gate gradient at every step `t < T`! -/
theorem condSel_uncond_crosses_three_quarters_eos {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 3 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (1 / η)
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, s₀)).2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2)))) := by
  intro sHi TMax
  have hbelow_implies_lt : ∀ s : ℝ, 3 ≤ s → η * silu s ≤ 3 / 4 → s < sHi := fun s hs hle => by
    have hb := (exp_silu_bounds_ge_three hs).2.1
    have h1 : (9 / 10 : ℝ) * η * s ≤ 3 / 4 := by nlinarith
    have h2 : s < 1 / η := by
      rw [lt_div_iff₀ hη]; nlinarith
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  by_contra hno
  push_neg at hno
  have hall : ∀ t ≤ TMax, η * silu ((condSelGDStep η)^[t] (c₀, s₀)).2 ≤ 3 / 4 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      by_contra hgt
      push_neg at hgt
      have hbad := hno t ht hgt
      rcases hbad with ⟨j, hj, hconj⟩
      have hinv := condSelTube_invariant hη hc₀ hs₀ htube₀ j
        (fun i hi => ih i (lt_trans hi hj) (by omega))
      have hstep := condSelTube_step hη hinv.1 (hs₀.trans hinv.2.1)
        (ih j hj (by omega)) hinv.2.2
      have hgs_le := hstep.2.2.1
      have hrew : -(1 / (1 + Real.exp (2 * ((condSelGDStep η)^[j] (c₀, s₀)).2))) / 8 =
          -1 / (8 * (1 + Real.exp (2 * ((condSelGDStep η)^[j] (c₀, s₀)).2))) := by
        rw [neg_div, div_div, mul_comm (1 + _), ← neg_div]
      dsimp only at hconj
      exact hconj ⟨hinv.1, hinv.2.1, hinv.2.2, by rwa [hrew] at hgs_le⟩
  have hstep_lb : ∀ t < TMax,
      η / (8 * (1 + Real.exp (2 * sHi))) ≤
        ((condSelGDStep η)^[t + 1] (c₀, s₀)).2 - ((condSelGDStep η)^[t] (c₀, s₀)).2 := by
    intro t ht
    have hinv := condSelTube_invariant hη hc₀ hs₀ htube₀ t
      (fun j hj => hall j (by omega))
    have hst := condSelTube_step hη hinv.1 (hs₀.trans hinv.2.1) (hall t ht.le) hinv.2.2
    have hlt_hi : ((condSelGDStep η)^[t] (c₀, s₀)).2 < sHi :=
      hbelow_implies_lt _ (hs₀.trans hinv.2.1) (hall t ht.le)
    have hden_le : 8 * (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2)) ≤
        8 * (1 + Real.exp (2 * sHi)) := by
      linarith [Real.exp_le_exp.mpr (show 2 * ((condSelGDStep η)^[t] (c₀, s₀)).2 ≤ 2 * sHi by linarith)]
    have hmono : η / (8 * (1 + Real.exp (2 * sHi))) ≤
        η / (8 * (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2))) :=
      div_le_div_of_nonneg_left hη.le (by positivity) hden_le
    rw [Function.iterate_succ_apply']
    have heq : η * (1 / (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2))) / 8 =
        η / (8 * (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2))) := by
      rw [mul_one_div, div_div, mul_comm]
    exact hmono.trans (by linarith [hst.2.2.2.1, heq])
  have htele : ∀ k ≤ TMax,
      s₀ + (k : ℝ) * (η / (8 * (1 + Real.exp (2 * sHi)))) ≤
        ((condSelGDStep η)^[k] (c₀, s₀)).2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega), hstep_lb k (by omega)]
  have hfin := htele TMax le_rfl
  have hinvT := condSelTube_invariant hη hc₀ hs₀ htube₀ TMax (fun j hj => hall j hj.le)
  have hltT : ((condSelGDStep η)^[TMax] (c₀, s₀)).2 < sHi :=
    hbelow_implies_lt _ (hs₀.trans hinvT.2.1) (hall TMax le_rfl)
  set step := η / (8 * (1 + Real.exp (2 * sHi)))
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hceil : (sHi - s₀) / step ≤ (Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) : ℝ) := by
    have heq : (sHi - s₀) / step = (sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η := by
      dsimp only [step]; field_simp [hη.ne', (show 0 < 1 + Real.exp (2 * sHi) by positivity).ne']
    rw [heq]; exact Nat.le_ceil _
  have hT_gt : (sHi - s₀) / step < (TMax : ℝ) := by
    dsimp only [TMax]; rw [Nat.cast_add, Nat.cast_one]; linarith
  have hprod : sHi - s₀ < (TMax : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hT_gt
  linarith

/-! ### 4. Concrete Witness (`a57_swiglu_uncond_eos_witness`) -/

/-- **A57 Witness (`a57_swiglu_uncond_eos_witness`)**:
Starting on the exact optimal readout ridge at `s₀ = 3` (`c₀ = √(condSelOptU 3)`) for **EVERY**
step size `0 < η ≤ 1 / 4` (e.g., `η = 1/4` and `η = 1/100`, both strictly starting below `3 / 4`),
unconstrained coupled 2D `SwiGLU` discrete GD unconditionally crosses **`3 / 4 < η * silu s_T`** in
explicit finite time while tracking the exponentially tight ridge tube
`|c_t² * α(s_t) - 1| ≤ 1 / (2 (1 + e^{2 s_t}))` at every step `t < T`! -/
theorem a57_swiglu_uncond_eos_witness :
    let c₀ := Real.sqrt (condSelOptU 3)
    (∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      η * silu 3 < 3 / 4 ∧
      ∃ T : ℕ,
        (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[T] (c₀, 3)).2 ∧
        (∀ t < T,
          let pt := (condSelGDStep η)^[t] (c₀, 3)
          |pt.1 ^ 2 * condSelAlpha pt.2 - 1| ≤ condSelTubeRadius pt.2 ∧
          condSelGradS pt.1 pt.2 < 0)) := by
  intro c₀ η hη hη_hi
  have hopt_pos : 0 < condSelOptU 3 := by
    rw [show condSelOptU 3 = (condSelAlpha 3)⁻¹ by rw [condSelAlpha_eq_inv_optU (by norm_num), inv_inv]]
    exact inv_pos.mpr (condSelAlpha_pos (by norm_num))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hopt_pos
  have htube₀ : |c₀ ^ 2 * condSelAlpha 3 - 1| ≤ condSelTubeRadius 3 := by
    have hsq : c₀ ^ 2 = condSelOptU 3 := Real.sq_sqrt hopt_pos.le
    rw [hsq, condSelAlpha_eq_inv_optU (by norm_num : (0 : ℝ) < 3), mul_inv_cancel₀ hopt_pos.ne',
      sub_self, abs_zero]
    exact (condSelTubeRadius_pos 3).le
  have hsilu3_lt : silu 3 < 3 := by
    unfold silu; nlinarith [sigmoid_lt_one' 3]
  have hstart : η * silu 3 < 3 / 4 := by nlinarith
  rcases condSel_uncond_crosses_three_quarters_eos hη hc₀_pos (by norm_num) htube₀ with
    ⟨T, _, hcross, htrack⟩
  refine ⟨hstart, T, hcross, fun t ht => ?_⟩
  have h := htrack t ht
  exact ⟨h.2.2.1, lt_of_le_of_lt h.2.2.2 (by
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

end TheoryLab.NNSubRiemannian.A57SwiGLUUncondEoS
