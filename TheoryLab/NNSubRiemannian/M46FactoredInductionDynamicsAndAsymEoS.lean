import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M45CoupledDistractorAndAsymEoS

/-!
# M46 (`M-5` | `M44 × M45 × C01 × E12 × O-2`):
# Factored Conflicting-Target Induction-Head Dynamics (`C01` Hyperbola, `E12` Arcsinh ODE,
# `Θ(log(1/r₀))` Balanced Saddle Delay vs. `O(1/|c|)` Unbalanced Escape),
# Exported `O(1/(t+1)²)` Margin KL Rate & Sharp Asymmetric `p ≠ r` Period-2 EoS `iff`

Closes the open dynamical and EoS gaps in `FRAMEWORK.md` **`M-5`** left by `M44` and `M45`:

1. **Exported `O(1/(t+1)²)` Margin KL Rate (closing `M45` Role 3 disclosure (a))**:
   - `dupLogitCE_sub_entropy_le_sq`: `dupLogitCE p r δ - binEntropy π ≤ (1/8) (δ - log(p/r))²`
     for all `p, r > 0, δ ∈ ℝ`.
   - `dupDistractor2D_gd_margin_kl_inv_t_sq`: Directly chains `M45.dupDistractor2D_gd_global_conv_and_rate`
     to export `∃ C > 0, ∀ t, dupLogitCE p r (a₁ t - a₂ t) - binEntropy π ≤ C / (t + 1)²`
     for ALL `p, r, M > 0, 0 < η ≤ 2, (a₁₀, a₂₀) ∈ ℝ²`.

2. **Sharp Global Asymmetric `p ≠ r` Period-2 EoS Orbit `iff` (`η_c = 2 / (π(1 - π))`)**:
   - `logit_diff_gt_secant`: Strict convexity inequality
     `2 t / (π (1 - π)) < log((π + t)/(1 - π - t)) - log((π - t)/(1 - π + t))`
     for all `0 < π < 1` and `0 < t < min π (1 - π)`.
   - `dupLogitCE_asym_period2_iff`: For ALL `p, r > 0` (`π = p / (p + r)`) and ALL `η > 0`,
     `dupLogitGDStep p r η` admits a non-trivial period-2 orbit
     `∃ δ₁ δ₂, δ₁ ≠ δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁` **IF AND ONLY IF `η > 2 / (π (1 - π))`**,
     and when `η > 2 / (π (1 - π))` there exists an exact orbit `δ₁ < log(p/r) < δ₂`
     with strictly suboptimal loss at both points!
   - `dupLogitCE_no_period2_two_step_toward_star`: Whenever `0 < η ≤ 2 / (π (1 - π))`,
     `δ > δ* → g (g δ) < δ` and `δ < δ* → δ < g (g δ)`.

3. **Factored `(α, w)` Conflicting-Target Induction-Head Gradient Flow (`C01 × E12` Bridge)**:
   For `L(α, w) = dupLogitCE p r (α * w)` with `c = α(0)² - w(0)²` and `δ(t) = α(t) w(t)`:
   - `factoredDup_delta_ode`: Exact `E12` arcsinh mirror-descent ODE
     `δ'(t) = -√(c² + 4 δ(t)²) * (σ(δ(t)) - π)` along ANY `C¹` gradient-flow trajectory!
   - `factoredDup_gf_global_conv`: For ALL `p > r > 0`, `α(0) ≥ 0, w(0) ≥ 0`, `(α(0), w(0)) ≠ (0, 0)`
     (including `w(0) = 0` or `α(0) = 0`!), proves nonnegative quadrant invariance, monotone
     convergence of `δ(t)` to `δ* = log(p/r)`, explicit exponential decay
     `(δ(t) - δ*)² ≤ (δ(0) - δ*)² exp(-2 κ m_B t)`, convergence of `(α(t), w(t))` to the unique
     positive hyperbola intersection `(α*, w*)`, and `L(α(t), w(t)) → binEntropy π`.
   - `factoredDup_balanced_log_escape`: Exact **two-sided `Θ(log(1 / r₀))` saddle-escape delay**
     for balanced `α(0) = w(0) = r₀` with `0 < r₀² < δ*/2`:
     `δ(t) ≥ δ*/2 → t ≥ (2 / δ*) log((δ* - r₀²) / r₀²)`, and at
     `T = (1 / (2 π (1 - π) δ*)) log((δ* - r₀²) / r₀²)` we have `δ(T) ≥ δ*/2`.
   - `factoredDup_unbalanced_const_escape`: **Zero-saddle `O(1 / |c|)` escape** for unbalanced
     `c = α(0)² - w(0)² ≠ 0` (`0 ≤ δ(0) < δ*/2`, even `w(0) = 0`!):
     `δ(T) ≥ δ*/2` at `T = δ* / (2 |c| (π - σ(δ*/2)))` (independent of `w(0) → 0`!), plus
     `δ* - δ(t) ≤ (δ* - δ(0)) exp(-|c| π (1 - π) t)` for all `t ≥ 0`.

4. **Factored Discrete GD: Imbalance Law, Global Convergence & Sharp `1/(δ* π(1-π))` EoS**:
   - `factoredDup_discrete_imbalance_step`: Exact cross-term cancellation
     `(α')² - (w')² = (1 - η² (σ(α w) - π)²) (α² - w²)`, exact balanced invariance, and strict
     monotone contraction when `0 < |η (σ(α w) - π)| < 1` and `α² ≠ w²`.
   - `factoredDup_balanced_eos_instability`: For ALL `p > r > 0` (`δ* = log(p/r) > 0`),
     `f(√δ*) = √δ*`, `f'(√δ*) = 1 - 2 η δ* π (1 - π) < -1` iff `η > 1 / (δ* π (1 - π))`,
     with exact threshold ratio `η_c^factored / η_c^unfactored = 1 / (2 δ*)`.
   - `factoredDup_balanced_gd_global_conv`: For ALL `p > r > 0`, `r₀ > 0`, and
     `0 < η ≤ 1 / (1 + max δ* r₀² / 2)`, proves monotone global convergence `r_t → √δ*`,
     `δ_t → δ*`, and `L(r_t, r_t) → binEntropy π`.

5. **Concrete Witness (`m46_factored_induction_and_asym_eos_witness`)**:
   - `p = 3, r = 1, M = 2, η = 1, a⁰ = (-2, 0)`: exported `O(1/(t+1)²)` margin KL rate;
   - `p = 3, r = 1` (`η_c = 32/3`): `η = 11` has exact distinct period-2 orbit `δ₁ < log 3 < δ₂`,
     while `η = 10` has NO non-trivial period-2 orbit anywhere in `ℝ`;
   - Balanced `c = 0, r₀ = 1/10` (`Θ(log 100)` delay) vs. unbalanced `α₀ = 1, w₀ = 0` (`O(1)` escape);
   - Factored discrete GD at `p = 3, r = 1`: `r₀ = 1/2, η = 1/4` converges to `(√log 3, √log 3)`,
     while `η = 6 < 32/3` is already strictly EoS-unstable for the factored head!
   - Discrete imbalance contraction: `α₀ = 2, w₀ = 1, η = 1, p = 3, r = 1` gives `0 < |C₁| < |C₀| = 3`.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M45CoupledDistractor

namespace TheoryLab.NNSubRiemannian.M46FactoredInd

/-! ### 0. Shared Sigmoid Identities & Helper Lemmas -/

private lemma selSigmoid_eq_at_log {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    selSigmoid (Real.log (p / r)) = p / (p + r) := by
  have hpr : 0 < p + r := by linarith
  unfold selSigmoid
  rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
  field_simp [hp.ne', hr.ne', hpr.ne']

private lemma selSigmoid_deriv_bound_Icc {a b x : ℝ} (ha : 0 ≤ a) (hx : x ∈ Set.Icc a b) :
    selSigmoid b * (1 - selSigmoid b) ≤ selSigmoid x * (1 - selSigmoid x) ∧
    selSigmoid x * (1 - selSigmoid x) ≤ 1 / 4 := by
  have h0_le : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
  have hmono : ∀ u v : ℝ, u ≤ v → selSigmoid u ≤ selSigmoid v := fun u v huv => by
    unfold selSigmoid
    exact one_div_le_one_div_of_le (by positivity)
      (by linarith [Real.exp_le_exp.mpr (show -v ≤ -u by linarith)])
  have h12 : 1 / 2 ≤ selSigmoid x := by rw [← h0_le]; exact hmono 0 x (le_trans ha hx.1)
  have hxb : selSigmoid x ≤ selSigmoid b := hmono x b hx.2
  have hb1 : selSigmoid b < 1 := (selSigmoid_bounds b).2
  constructor <;> nlinarith [sq_nonneg (selSigmoid x - 1 / 2)]

private lemma selSigmoid_sub_bounds_on_Icc {a b u v : ℝ} (ha : 0 ≤ a) (huv : u ≤ v)
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    selSigmoid b * (1 - selSigmoid b) * (v - u) ≤ selSigmoid v - selSigmoid u ∧
    selSigmoid v - selSigmoid u ≤ (1 / 4 : ℝ) * (v - u) := by
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope selSigmoid
      (fun x => selSigmoid x * (1 - selSigmoid x)) hlt
      (fun x _ => (hasDerivAt_selSigmoid x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_selSigmoid x)
    have hcmem : c ∈ Set.Icc a b := ⟨le_trans hu.1 hc.1.le, le_trans hc.2.le hv.2⟩
    obtain ⟨hlo, hhi⟩ := selSigmoid_deriv_bound_Icc ha hcmem
    rw [hslope] at hlo hhi
    exact ⟨(le_div_iff₀ (sub_pos.mpr hlt)).mp hlo, (div_le_iff₀ (sub_pos.mpr hlt)).mp hhi⟩

private lemma hasDerivAt_posPartSq (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 x := Iio_mem_nhds hx
    have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem hmem fun t ht => by
        rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [max_self, mul_zero]
    simp only [zero_add, sub_zero, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    have hnn : 0 ≤ max 0 h := le_max_left 0 h
    nlinarith [sq_abs h]
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 x := Ioi_mem_nhds hx
    have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun t => t ^ 2 :=
      Filter.eventually_of_mem hmem fun t ht => by
        rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by ring)).congr_of_eventuallyEq hev

/-! ### 1. Exported `O(1/(t+1)²)` Margin KL Rate (Closing `M45` Disclosure (a)) -/

/-- Exact `(1/4)`-smoothness quadratic upper bound around the Bayes minimizer `δ* = log(p/r)`. -/
theorem dupLogitCE_sub_entropy_le_sq {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    dupLogitCE p r δ - binEntropy π ≤ (1 / 8 : ℝ) * (δ - δs) ^ 2 := by
  intro π δs
  have hsm := dupLogitCE_smooth_step hp hr δs δ
  have hsig : selSigmoid δs = π := selSigmoid_eq_at_log hp hr
  have hmin : dupLogitCE p r δs = binEntropy π :=
    (dupLogitCE_eq_entropy_add_kl hp hr δs).2.mpr rfl
  rw [hsig, hmin] at hsm
  linarith

/-- **Exported `O(1 / (t + 1)²)` Margin KL Rate (`M45` Gap Closure)**:
For ALL `p, r, M > 0, 0 < η ≤ 2, (a₁₀, a₂₀) ∈ ℝ²`, the relative-margin KL excess risk
`dupLogitCE p r (a₁ t - a₂ t) - binEntropy π` decays as `O(1 / (t + 1)²)`. -/
theorem dupDistractor2D_gd_margin_kl_inv_t_sq {p r M η : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (hη0 : 0 < η) (hη2 : η ≤ 2) (a₁₀ a₂₀ : ℝ) :
    let π := p / (p + r)
    let st := fun t : ℕ => (dupDist2DStep p r M η)^[t] (a₁₀, a₂₀)
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
      dupLogitCE p r ((st t).1 - (st t).2) - binEntropy π ≤ C / ((t : ℝ) + 1) ^ 2 := by
  intro π st
  have hc := dupDistractor2D_gd_global_conv_and_rate hp hr hM hη0 hη2 a₁₀ a₂₀
  obtain ⟨C, hC, hbd⟩ := hc.2.2.2.2.2.2.2.2.1
  refine ⟨C ^ 2 / 8, by positivity, fun t => ?_⟩
  have hkl := dupLogitCE_sub_entropy_le_sq hp hr ((st t).1 - (st t).2)
  have hδ := (hbd t).1
  have hsq : ((st t).1 - (st t).2 - Real.log (p / r)) ^ 2 ≤ (C / ((t : ℝ) + 1)) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg ((st t).1 - (st t).2 - Real.log (p / r))]) hδ
  calc dupLogitCE p r ((st t).1 - (st t).2) - binEntropy π
      ≤ (1 / 8 : ℝ) * ((st t).1 - (st t).2 - Real.log (p / r)) ^ 2 := hkl
    _ ≤ (1 / 8 : ℝ) * (C / ((t : ℝ) + 1)) ^ 2 := by linarith
    _ = C ^ 2 / 8 / ((t : ℝ) + 1) ^ 2 := by ring

/-! ### 2. Sharp Global Asymmetric `p ≠ r` Period-2 EoS Orbit `iff` -/

/-- Strict convexity secant inequality for the logit function `u ↦ log(u / (1 - u))`:
for all `0 < π < 1` and `0 < t < min π (1 - π)`,
`2 t / (π (1 - π)) < log((π + t)/(1 - π - t)) - log((π - t)/(1 - π + t))`. -/
lemma logit_diff_gt_secant {π t : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1)
    (ht0 : 0 < t) (ht_hi : t < min π (1 - π)) :
    2 * t / (π * (1 - π)) <
      Real.log ((π + t) / (1 - π - t)) - Real.log ((π - t) / (1 - π + t)) := by
  have htπ : t < π := lt_of_lt_of_le ht_hi (min_le_left _ _)
  have ht1π : t < 1 - π := lt_of_lt_of_le ht_hi (min_le_right _ _)
  let φ : ℝ → ℝ := fun s =>
    Real.log (π + s) - Real.log (1 - π - s) - Real.log (π - s) + Real.log (1 - π + s) -
      2 * s / (π * (1 - π))
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt φ
      (2 * s ^ 2 / (π * (π ^ 2 - s ^ 2)) + 2 * s ^ 2 / ((1 - π) * ((1 - π) ^ 2 - s ^ 2))) s := by
    intro s hs
    have h1 : 0 < π + s := by linarith [hs.1]
    have h2 : 0 < 1 - π - s := by linarith [hs.2]
    have h3 : 0 < π - s := by linarith [hs.2]
    have h4 : 0 < 1 - π + s := by linarith [hs.1]
    have h1m : 0 < 1 - π := by linarith
    have hd1 : HasDerivAt (fun u => Real.log (π + u)) (1 / (π + s)) s := by
      simpa using (Real.hasDerivAt_log h1.ne').comp s ((hasDerivAt_id s).const_add π)
    have hd2 : HasDerivAt (fun u => Real.log (1 - π - u)) (-(1 / (1 - π - s))) s := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log h2.ne').comp s
        ((hasDerivAt_const s (1 - π)).sub (hasDerivAt_id s))
    have hd3 : HasDerivAt (fun u => Real.log (π - u)) (-(1 / (π - s))) s := by
      simpa [div_eq_mul_inv] using (Real.hasDerivAt_log h3.ne').comp s
        ((hasDerivAt_const s π).sub (hasDerivAt_id s))
    have hd4 : HasDerivAt (fun u => Real.log (1 - π + u)) (1 / (1 - π + s)) s := by
      simpa using (Real.hasDerivAt_log h4.ne').comp s ((hasDerivAt_id s).const_add (1 - π))
    have hd5 : HasDerivAt (fun u => 2 * u / (π * (1 - π))) (2 / (π * (1 - π))) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul 2).div_const (π * (1 - π))
    have hd := (((hd1.sub hd2).sub hd3).add hd4).sub hd5
    refine hd.congr_deriv ?_
    have hp2 : π ^ 2 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    have hq2 : (1 - π) ^ 2 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
    field_simp [h1.ne', h2.ne', h3.ne', h4.ne', hπ0.ne', h1m.ne', hp2, hq2]
    ring
  have hstrict : StrictMonoOn φ (Set.Icc 0 t) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    have hsm : s ∈ Set.Ioo 0 t := by rwa [interior_Icc] at hs
    rw [(hderiv s (Ioo_subset_Icc_self hsm)).deriv]
    have h1m : 0 < 1 - π := by linarith
    have hp2 : 0 < π ^ 2 - s ^ 2 := by nlinarith [hsm.1, hsm.2]
    have hq2 : 0 < (1 - π) ^ 2 - s ^ 2 := by nlinarith [hsm.1, hsm.2]
    positivity
  have hpos : 0 < φ t := by
    have h0 : φ 0 = 0 := by dsimp only [φ]; ring
    rw [← h0]
    exact hstrict (Set.left_mem_Icc.mpr ht0.le) (Set.right_mem_Icc.mpr ht0.le) ht0
  dsimp only [φ] at hpos
  rw [Real.log_div (by linarith : π + t ≠ 0) (by linarith : 1 - π - t ≠ 0),
      Real.log_div (by linarith : π - t ≠ 0) (by linarith : 1 - π + t ≠ 0)]
  linarith

private lemma log_sig_ratio (δ : ℝ) :
    Real.log (selSigmoid δ / (1 - selSigmoid δ)) = δ := by
  unfold selSigmoid
  have h1 : 0 < Real.exp (-δ) := Real.exp_pos (-δ)
  have hden : 0 < 1 + Real.exp (-δ) := by linarith
  have hrat : (1 / (1 + Real.exp (-δ))) / (1 - 1 / (1 + Real.exp (-δ))) = Real.exp δ := by
    have hm : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    field_simp [hden.ne', h1.ne']
    linarith
  rw [hrat, Real.log_exp]

private lemma dupLogitGDStep_two_step_tendsto_neg {p r η : ℝ} (hp : 0 < p) (hr : 0 < r) (hη : 0 < η) :
    let g := dupLogitGDStep p r η
    let π := p / (p + r)
    ∃ R : ℝ, Real.log (p / r) < R ∧ g (g R) - R < 0 := by
  intro g π
  have hpr : 0 < p + r := by linarith
  have h1π : 0 < 1 - π := by dsimp only [π]; linarith [(div_lt_one hpr).mpr (by linarith : p < p + r)]
  -- Choose `M` large enough that `σ(M) > π + (1 - π) / 2`
  have hlim : Tendsto selSigmoid atTop (𝓝 1) := by
    unfold selSigmoid
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add h1) (by norm_num)
  have hev : ∀ᶠ x in atTop, π + (1 - π) / 2 < selSigmoid x :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  set R : ℝ := max (max (Real.log (p / r) + 1) (M + 1)) (M + η + 1)
  have hR_gt : Real.log (p / r) < R := by linarith [le_max_left (Real.log (p / r) + 1) (M + 1),
    le_max_left (max (Real.log (p / r) + 1) (M + 1)) (M + η + 1)]
  have hR_M : M ≤ R := by linarith [le_max_right (Real.log (p / r) + 1) (M + 1),
    le_max_left (max (Real.log (p / r) + 1) (M + 1)) (M + η + 1)]
  have hR_gM : M ≤ g R := by
    have hs1 : selSigmoid R < 1 := (selSigmoid_bounds R).2
    have hπ0 : 0 < π := div_pos hp hpr
    have hgR : g R = R - η * (selSigmoid R - π) := rfl
    have hR_bd : M + η + 1 ≤ R := le_max_right _ _
    nlinarith
  have hsR : π + (1 - π) / 2 < selSigmoid R := hM R hR_M
  have hsgR : π + (1 - π) / 2 < selSigmoid (g R) := hM (g R) hR_gM
  refine ⟨R, hR_gt, ?_⟩
  change g (g R) - R < 0
  have h1 : g R = R - η * (selSigmoid R - π) := rfl
  have h2 : g (g R) = g R - η * (selSigmoid (g R) - π) := rfl
  nlinarith

private lemma dupLogitGDStep_two_step_tendsto_pos {p r η : ℝ} (hp : 0 < p) (hr : 0 < r) (hη : 0 < η) :
    let g := dupLogitGDStep p r η
    let π := p / (p + r)
    ∃ L : ℝ, L < Real.log (p / r) ∧ 0 < g (g L) - L := by
  intro g π
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hlim : Tendsto selSigmoid atBot (𝓝 0) := by
    unfold selSigmoid
    have h1 : Tendsto (fun x : ℝ => Real.exp (-x)) atBot atTop :=
      Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop
    have h2 : Tendsto (fun x : ℝ => 1 + Real.exp (-x)) atBot atTop :=
      tendsto_atTop_add_const_left atBot 1 h1
    exact tendsto_const_nhds.div_atTop h2
  have hev : ∀ᶠ x in atBot, selSigmoid x < π / 2 := hlim.eventually (Iio_mem_nhds (by linarith))
  rw [Filter.eventually_atBot] at hev
  obtain ⟨M, hM⟩ := hev
  set L : ℝ := min (min (Real.log (p / r) - 1) (M - 1)) (M - η - 1)
  have hL_lt : L < Real.log (p / r) := by linarith [min_le_left (Real.log (p / r) - 1) (M - 1),
    min_le_left (min (Real.log (p / r) - 1) (M - 1)) (M - η - 1)]
  have hL_M : L ≤ M := by linarith [min_le_right (Real.log (p / r) - 1) (M - 1),
    min_le_left (min (Real.log (p / r) - 1) (M - 1)) (M - η - 1)]
  have hL_gM : g L ≤ M := by
    have hs0 : 0 < selSigmoid L := (selSigmoid_bounds L).1
    have hgL : g L = L - η * (selSigmoid L - π) := rfl
    have hL_bd : L ≤ M - η - 1 := min_le_right _ _
    nlinarith
  have hsL : selSigmoid L < π / 2 := hM L hL_M
  have hsgL : selSigmoid (g L) < π / 2 := hM (g L) hL_gM
  refine ⟨L, hL_lt, ?_⟩
  change 0 < g (g L) - L
  have h1 : g L = L - η * (selSigmoid L - π) := rfl
  have h2 : g (g L) = g L - η * (selSigmoid (g L) - π) := rfl
  nlinarith

/-- **Sharp Global Asymmetric `p ≠ r` Period-2 EoS Orbit `iff` (`FULL_TARGET`)**:
For ALL `p, r > 0` (`π = p / (p + r)`) and ALL `η > 0`, `g = dupLogitGDStep p r η` admits a
non-trivial period-2 orbit **IF AND ONLY IF** `η > 2 / (π (1 - π))` (recovering `M44`'s `η = 8`
at `p = r`!). Moreover, when `η > 2 / (π (1 - π))`, there exists an exact orbit
`δ₁ < log(p / r) < δ₂` with strictly suboptimal loss at both points. -/
theorem dupLogitCE_asym_period2_iff {p r η : ℝ} (hp : 0 < p) (hr : 0 < r) (hη : 0 < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let g := dupLogitGDStep p r η
    ((∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁) ↔ 2 / (π * (1 - π)) < η) ∧
    (2 / (π * (1 - π)) < η → ∃ δ₁ δ₂ : ℝ, δ₁ < δs ∧ δs < δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁ ∧
      binEntropy π < dupLogitCE p r δ₁ ∧ binEntropy π < dupLogitCE p r δ₂) := by
  intro π δs g
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have h_exist : 2 / (π * (1 - π)) < η →
      ∃ δ₁ δ₂ : ℝ, δ₁ < δs ∧ δs < δ₂ ∧ g δ₁ = δ₂ ∧ g δ₂ = δ₁ ∧
        binEntropy π < dupLogitCE p r δ₁ ∧ binEntropy π < dupLogitCE p r δ₂ := by
    intro hη_gt
    obtain ⟨hfix, hdg, hslope⟩ := dupLogitCE_asym_eos_instability hp hr hη_gt
    let h : ℝ → ℝ := fun δ => g (g δ) - δ
    have hhd : HasDerivAt h ((1 - η * (π * (1 - π))) ^ 2 - 1) δs := by
      have hg_eq : g = fun δ => δ - η * (selSigmoid δ - π) := rfl
      have hdg' : HasDerivAt g (1 - η * (π * (1 - π))) δs := by rw [hg_eq]; exact hdg
      have hgg : HasDerivAt (fun δ => g (g δ))
          ((1 - η * (π * (1 - π))) * (1 - η * (π * (1 - π)))) δs := by
        have hcomp := hdg'.comp δs hdg'
        simpa only [show g δs = δs from hfix] using hcomp
      exact (hgg.sub (hasDerivAt_id δs)).congr_deriv (by ring)
    have hderiv_pos : 0 < (1 - η * (π * (1 - π))) ^ 2 - 1 := by nlinarith
    have h0 : h δs = 0 := by dsimp only [h]; change g (g δs) - δs = 0; rw [hfix, hfix, sub_self]
    -- Use the definition of `HasDerivAt` at `δs` to find `δ_hi > δs` with `h δ_hi > 0`
    have htend : Tendsto (fun x => (h x - h δs) / (x - δs)) (𝓝[>] δs)
        (𝓝 ((1 - η * (π * (1 - π))) ^ 2 - 1)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hhd.hasDerivWithinAt).mono_left
        (nhdsWithin_mono δs (fun x hx => ne_of_gt hx))
    have hev_pos : ∀ᶠ x in 𝓝[>] δs, 0 < (h x - h δs) / (x - δs) :=
      htend.eventually (Ioi_mem_nhds hderiv_pos)
    obtain ⟨R, hR_gt, hR_neg⟩ := dupLogitGDStep_two_step_tendsto_neg hp hr hη
    have hmem_Ioo : Set.Ioo δs R ∈ 𝓝[>] δs :=
      Filter.mem_of_superset (inter_mem (Ioo_mem_nhdsGT hR_gt) self_mem_nhdsWithin)
        (fun x hx => hx.1)
    obtain ⟨δ_hi, ⟨hhi_gt, hhi_lt⟩, hhi_slope⟩ :=
      ((Filter.eventually_and.mpr ⟨hmem_Ioo, hev_pos⟩).exists)
    have hhi_pos : 0 < h δ_hi := by
      have := (div_pos_iff_of_pos_right (sub_pos.mpr hhi_gt)).mp hhi_slope
      linarith
    have hcont_g : Continuous g := by
      unfold g dupLogitGDStep selSigmoid
      have hpos : ∀ x : ℝ, 1 + Real.exp (-x) ≠ 0 := fun x => by positivity
      exact continuous_id.sub (continuous_const.mul
        ((continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg)) hpos).sub
          continuous_const))
    have hcont_h : ContinuousOn h (Set.Icc δ_hi R) :=
      ((hcont_g.comp hcont_g).sub continuous_id).continuousOn
    obtain ⟨δ₂, hδ₂_mem, hδ₂_zero⟩ :=
      intermediate_value_Icc' hhi_lt.le hcont_h ⟨hR_neg.le, hhi_pos.le⟩
    have hδ₂_gt : δs < δ₂ := lt_of_lt_of_le hhi_gt hδ₂_mem.1
    set δ₁ : ℝ := g δ₂
    have hgδ₁ : g δ₁ = δ₂ := by
      dsimp only [h] at hδ₂_zero; linarith
    have hsig_eq : selSigmoid δs = π := selSigmoid_eq_at_log hp hr
    have hsig_mono : StrictMono selSigmoid := fun a b hab => by
      unfold selSigmoid
      exact one_div_lt_one_div_of_lt (by positivity)
        (by linarith [Real.exp_lt_exp.mpr (show -b < -a by linarith)])
    have hδ₁_lt_δ₂ : δ₁ < δ₂ := by
      have hs2 : π < selSigmoid δ₂ := by rw [← hsig_eq]; exact hsig_mono hδ₂_gt
      change δ₂ - η * (selSigmoid δ₂ - π) < δ₂; nlinarith
    have hδ₁_lt : δ₁ < δs := by
      by_contra hge; push_neg at hge
      have hs1 : π ≤ selSigmoid δ₁ := by rw [← hsig_eq]; exact hsig_mono.monotone hge
      have : g δ₁ ≤ δ₁ := by change δ₁ - η * (selSigmoid δ₁ - π) ≤ δ₁; nlinarith
      linarith
    have hloss1 : binEntropy π < dupLogitCE p r δ₁ :=
      lt_of_le_of_ne (dupLogitCE_eq_entropy_add_kl hp hr δ₁).1
        (fun heq => hδ₁_lt.ne ((dupLogitCE_eq_entropy_add_kl hp hr δ₁).2.mp heq.symm))
    have hloss2 : binEntropy π < dupLogitCE p r δ₂ :=
      lt_of_le_of_ne (dupLogitCE_eq_entropy_add_kl hp hr δ₂).1
        (fun heq => hδ₂_gt.ne' ((dupLogitCE_eq_entropy_add_kl hp hr δ₂).2.mp heq.symm))
    exact ⟨δ₁, δ₂, hδ₁_lt, hδ₂_gt, hgδ₁, rfl, hloss1, hloss2⟩
  refine ⟨⟨?_, fun hη_gt => ?_⟩, h_exist⟩
  · rintro ⟨δ₁, δ₂, hne, h12, h21⟩
    have hpair : ∃ a b : ℝ, a < b ∧ g a = b ∧ g b = a := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨δ₁, δ₂, hlt, h12, h21⟩
      · exact ⟨δ₂, δ₁, hgt, h21, h12⟩
    obtain ⟨a, b, hab, hab_eq, hba_eq⟩ := hpair
    have heq1 : b = a - η * (selSigmoid a - π) := hab_eq.symm
    have heq2 : a = b - η * (selSigmoid b - π) := hba_eq.symm
    have hsum : selSigmoid a + selSigmoid b = 2 * π := by nlinarith
    have hdiff : b - a = η * ((selSigmoid b - selSigmoid a) / 2) := by nlinarith
    set t : ℝ := (selSigmoid b - selSigmoid a) / 2
    have hsig_mono : StrictMono selSigmoid := fun x y hxy => by
      unfold selSigmoid
      exact one_div_lt_one_div_of_lt (by positivity)
        (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
    have ht0 : 0 < t := by dsimp only [t]; linarith [hsig_mono hab]
    have hsa : selSigmoid a = π - t := by dsimp only [t]; linarith
    have hsb : selSigmoid b = π + t := by dsimp only [t]; linarith
    have hsa0 : 0 < selSigmoid a := (selSigmoid_bounds a).1
    have hsb1 : selSigmoid b < 1 := (selSigmoid_bounds b).2
    have ht_hi : t < min π (1 - π) := lt_min (by linarith) (by linarith)
    have hsec := logit_diff_gt_secant hπ0 hπ1 ht0 ht_hi
    have hlog_b : Real.log ((π + t) / (1 - π - t)) = b := by
      have := log_sig_ratio b; rw [hsb] at this; simpa [sub_sub] using this
    have hlog_a : Real.log ((π - t) / (1 - π + t)) = a := by
      have := log_sig_ratio a; rw [hsa] at this; simpa [sub_sub] using this
    rw [hlog_b, hlog_a, hdiff] at hsec
    have : 2 / (π * (1 - π)) * t < η * t := by simpa [mul_div_right_comm] using hsec
    exact lt_of_mul_lt_mul_right this ht0.le
  · obtain ⟨δ₁, δ₂, h1, h2, h12, h21, _⟩ := h_exist hη_gt
    exact ⟨δ₁, δ₂, (lt_trans h1 h2).ne, h12, h21⟩

/-- Whenever `0 < η ≤ 2 / (π (1 - π))`, there are no period-2 orbits, so the 2-step iterate
strictly pulls every point back toward `δ* = log(p / r)`. -/
theorem dupLogitCE_no_period2_two_step_toward_star {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη0 : 0 < η) (hη_le : η ≤ 2 / ((p / (p + r)) * (1 - p / (p + r)))) :
    let δs := Real.log (p / r)
    let g := dupLogitGDStep p r η
    (∀ δ : ℝ, δs < δ → g (g δ) < δ) ∧ (∀ δ : ℝ, δ < δs → δ < g (g δ)) := by
  intro δs g
  have hpr : 0 < p + r := by linarith
  have hsig_eq : selSigmoid δs = p / (p + r) := selSigmoid_eq_at_log hp hr
  have hsig_mono : StrictMono selSigmoid := fun x y hxy => by
    unfold selSigmoid
    exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
  have hno_p2 : ∀ δ : ℝ, δ ≠ δs → g (g δ) ≠ δ := fun δ hne hgg => by
    have hgne : g δ ≠ δ := fun hfix => by
      have : selSigmoid δ = p / (p + r) := by
        have h : δ - η * (selSigmoid δ - p / (p + r)) = δ := hfix
        nlinarith
      rw [← hsig_eq] at this; exact hne (hsig_mono.injective this)
    have hlt := (dupLogitCE_asym_period2_iff hp hr hη0).1.mp ⟨δ, g δ, hgne.symm, rfl, hgg⟩
    linarith
  have hcont_h : Continuous (fun δ => g (g δ) - δ) := by
    have hcont_g : Continuous g := by
      unfold g dupLogitGDStep selSigmoid
      have hpos : ∀ x : ℝ, 1 + Real.exp (-x) ≠ 0 := fun x => by positivity
      exact continuous_id.sub (continuous_const.mul
        ((continuous_const.div (continuous_const.add (Real.continuous_exp.comp continuous_neg)) hpos).sub
          continuous_const))
    exact (hcont_g.comp hcont_g).sub continuous_id
  constructor
  · intro δ hδ
    by_contra hge; push_neg at hge
    have hpos : 0 < g (g δ) - δ := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (hno_p2 δ hδ.ne')).symm
    obtain ⟨R, hR_gt, hR_neg⟩ := dupLogitGDStep_two_step_tendsto_neg hp hr hη0
    -- Take `R' = max R δ`? Instead use `hR` directly: if `δ ≤ R`, IVT on `[δ, R]`; if `R < δ`, IVT on `[R, δ]`.
    have hmem : ∃ c, δs < c ∧ g (g c) - c = 0 := by
      rcases le_total δ R with hle | hgeR
      · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hle hcont_h.continuousOn ⟨hR_neg.le, hpos.le⟩
        exact ⟨c, lt_of_lt_of_le hδ hc.1, hcz⟩
      · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hgeR hcont_h.continuousOn ⟨hR_neg.le, hpos.le⟩
        exact ⟨c, lt_of_lt_of_le hR_gt hc.1, hcz⟩
    obtain ⟨c, hc_gt, hcz⟩ := hmem
    exact hno_p2 c hc_gt.ne' (sub_eq_zero.mp hcz)
  · intro δ hδ
    by_contra hle; push_neg at hle
    have hneg : g (g δ) - δ < 0 := lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (hno_p2 δ hδ.ne))
    obtain ⟨L, hL_lt, hL_pos⟩ := dupLogitGDStep_two_step_tendsto_pos hp hr hη0
    have hmem : ∃ c, c < δs ∧ g (g c) - c = 0 := by
      rcases le_total L δ with hLle | hδL
      · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hLle hcont_h.continuousOn ⟨hneg.le, hL_pos.le⟩
        exact ⟨c, lt_of_le_of_lt hc.2 hδ, hcz⟩
      · obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hδL hcont_h.continuousOn ⟨hneg.le, hL_pos.le⟩
        exact ⟨c, lt_of_le_of_lt hc.2 hL_lt, hcz⟩
    obtain ⟨c, hc_lt, hcz⟩ := hmem
    exact hno_p2 c hc_lt.ne (sub_eq_zero.mp hcz)

/-! ### 3. Factored `(α, w)` Induction-Head Gradient Flow (`C01 × E12` Arcsinh ODE) -/

/-- Exact `E12` arcsinh mirror-descent ODE for the product logit `δ(t) = α(t) w(t)` along any
gradient-flow trajectory of `L(α, w) = dupLogitCE p r (α * w)` with `C01` imbalance
`c = α(0)² - w(0)²`. -/
theorem factoredDup_delta_ode {p r : ℝ} (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t) :
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    (∀ t : ℝ, α t ^ 2 - w t ^ 2 = c) ∧
    (∀ t : ℝ, α t ^ 2 + w t ^ 2 = Real.sqrt (c ^ 2 + 4 * δ t ^ 2)) ∧
    (∀ t : ℝ, HasDerivAt δ (-(Real.sqrt (c ^ 2 + 4 * δ t ^ 2) * (selSigmoid (δ t) - p / (p + r)))) t) := by
  intro c δ
  have hα' : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (w t * α t) - p / (p + r)))) t := fun t => by
    simpa only [mul_comm (w t) (α t)] using hα t
  have hw' : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (w t * α t) - p / (p + r)))) t := fun t => by
    simpa only [mul_comm (w t) (α t)] using hw t
  have hcons : ∀ t : ℝ, α t ^ 2 - w t ^ 2 = c := fun t =>
    factoredDup_imbalance_const α w hα' hw' t
  have hsum_sq : ∀ t : ℝ, α t ^ 2 + w t ^ 2 = Real.sqrt (c ^ 2 + 4 * δ t ^ 2) := fun t => by
    have hnn : 0 ≤ α t ^ 2 + w t ^ 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    congr 1
    dsimp only [δ]; rw [← hcons t]; ring
  refine ⟨hcons, hsum_sq, fun t => ?_⟩
  have hprod := (hα t).mul (hw t)
  refine hprod.congr_deriv ?_
  rw [← hsum_sq t]; dsimp only [δ]; ring

/-- **Global Factored Induction-Head Gradient-Flow Convergence (`C01 × E12` Hyperbola Law)**:
For ALL `0 < r < p` (`δ* = log(p / r) > 0`), ALL nonnegative nonzero starts
`α(0) ≥ 0, w(0) ≥ 0, (α(0), w(0)) ≠ (0, 0)` (including `w(0) = 0` or `α(0) = 0`!), and ANY
gradient-flow trajectory `(α, w)` on `ℝ`:
1. `(α(t), w(t))` stays in the nonnegative quadrant for all `t ≥ 0`;
2. `δ(t) = α(t) w(t)` decays exponentially to `δ*`:
   `(δ(t) - δ*)² ≤ (δ(0) - δ*)² exp(-2 κ m_B t)` with explicit `κ, m_B > 0`;
3. `δ(t) → δ*`, `L(α(t), w(t)) → binEntropy π`, and `(α(t), w(t))` converges to the unique
   nonnegative intersection `(α*, w*)` of `α² - w² = c` and `α w = δ*`! -/
theorem factoredDup_gf_global_conv {p r : ℝ} (hr : 0 < r) (hrp : r < p) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : 0 ≤ α 0) (hw0 : 0 ≤ w 0) (hnz : α 0 ≠ 0 ∨ w 0 ≠ 0) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    let κ := Real.sqrt (c ^ 2 + 4 * (min (δ 0) δs) ^ 2)
    let B := max (δ 0) δs
    let mB := selSigmoid B * (1 - selSigmoid B)
    let αs := Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δs ^ 2) + c) / 2)
    let ws := Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δs ^ 2) - c) / 2)
    0 < κ ∧ 0 < mB ∧
    (∀ t ≥ 0, 0 ≤ α t ∧ 0 ≤ w t) ∧
    (∀ t ≥ 0, (δ t - δs) ^ 2 ≤ (δ 0 - δs) ^ 2 * Real.exp (-(2 * κ * mB * t))) ∧
    Tendsto δ atTop (𝓝 δs) ∧
    Tendsto α atTop (𝓝 αs) ∧
    Tendsto w atTop (𝓝 ws) ∧
    Tendsto (fun t => dupLogitCE p r (δ t)) atTop (𝓝 (binEntropy π)) := by
  intro π δs c δ κ B mB αs ws
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hδ0_nn : 0 ≤ δ 0 := mul_nonneg hα0 hw0
  obtain ⟨hcons, hsum_sq, hδ_ode⟩ := factoredDup_delta_ode α w hα hw
  have hsig_eq : selSigmoid δs = π := selSigmoid_eq_at_log hp hr
  have hsig_mono : StrictMono selSigmoid := fun x y hxy => by
    unfold selSigmoid
    exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
  have hκ_pos : 0 < κ := by
    apply Real.sqrt_pos.mpr
    by_cases hδp : 0 < δ 0
    · have : 0 < min (δ 0) δs := lt_min hδp hδs_pos; positivity
    · have h0 : δ 0 = 0 := le_antisymm (not_lt.mp hδp) hδ0_nn
      have hmul0 : α 0 = 0 ∨ w 0 = 0 := mul_eq_zero.mp h0
      have hc_ne : c ≠ 0 := by
        rcases hmul0 with ha | hw'
        · have hwn : w 0 ≠ 0 := hnz.resolve_left (not_not.mpr ha)
          dsimp only [c]; rw [ha]; nlinarith [sq_pos_of_ne_zero hwn]
        · have han : α 0 ≠ 0 := hnz.resolve_right (not_not.mpr hw')
          dsimp only [c]; rw [hw']; nlinarith [sq_pos_of_ne_zero han]
      positivity
  have hmB_pos : 0 < mB := by
    have ⟨h0, h1⟩ := selSigmoid_bounds B
    exact mul_pos h0 (by linarith)
  -- (1) Invariance of `[min (δ 0) δs, max (δ 0) δs]` via `posPartSq`
  have hδ_hi : ∀ t ≥ 0, δ t ≤ B := fun t ht => by
    let φ : ℝ → ℝ := fun s => (max 0 (δ s - B)) ^ 2
    have hφd : ∀ s : ℝ, HasDerivAt φ
        (2 * max 0 (δ s - B) * (-(Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π)))) s :=
      fun s => (hasDerivAt_posPartSq (δ s - B)).comp s ((hδ_ode s).sub_const B)
    have hanti : AntitoneOn φ (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hφd s).continuousAt.continuousWithinAt)
        (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s _ => by
          rw [(hφd s).deriv]
          by_cases hgt : δ s ≤ B
          · rw [max_eq_left (by linarith)]; norm_num
          · push_neg at hgt
            have hs_ge : π ≤ selSigmoid (δ s) := by
              rw [← hsig_eq]
              exact hsig_mono.monotone (le_trans (le_max_right (δ 0) δs) hgt.le)
            have hnn1 : 0 ≤ max 0 (δ s - B) := le_max_left _ _
            have hnn2 : 0 ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) := Real.sqrt_nonneg _
            nlinarith
    have hle := hanti (Set.left_mem_Ici) ht ht
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]; rw [max_eq_left (by linarith [le_max_left (δ 0) δs])]; norm_num
    rw [hφ0] at hle
    have hsq0 : max 0 (δ t - B) = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    linarith [le_max_right 0 (δ t - B)]
  have hδ_lo : ∀ t ≥ 0, min (δ 0) δs ≤ δ t := fun t ht => by
    set A : ℝ := min (δ 0) δs
    let φ : ℝ → ℝ := fun s => (max 0 (A - δ s)) ^ 2
    have hφd : ∀ s : ℝ, HasDerivAt φ
        (2 * max 0 (A - δ s) * (Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π))) s :=
      fun s => ((hasDerivAt_posPartSq (A - δ s)).comp s ((hasDerivAt_const s A).sub (hδ_ode s))).congr_deriv
        (by ring)
    have hanti : AntitoneOn φ (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hφd s).continuousAt.continuousWithinAt)
        (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s _ => by
          rw [(hφd s).deriv]
          by_cases hge : A ≤ δ s
          · rw [max_eq_left (by linarith)]; norm_num
          · push_neg at hge
            have hs_le : selSigmoid (δ s) ≤ π := by
              rw [← hsig_eq]
              exact hsig_mono.monotone (le_trans hge.le (min_le_right (δ 0) δs))
            have hnn1 : 0 ≤ max 0 (A - δ s) := le_max_left _ _
            have hnn2 : 0 ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) := Real.sqrt_nonneg _
            nlinarith
    have hle := hanti (Set.left_mem_Ici) ht ht
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]; rw [max_eq_left (by linarith [min_le_left (δ 0) δs])]; norm_num
    rw [hφ0] at hle
    have hsq0 : max 0 (A - δ t) = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    linarith [le_max_right 0 (A - δ t)]
  -- (2) Nonnegative quadrant invariance via `v(t) = α(t) + w(t) > 0`
  have hv_pos : ∀ t ≥ 0, 0 < α t + w t := fun t ht => by
    let v := fun s => α s + w s
    have hv0 : 0 < v 0 := by rcases hnz with ha | hw' <;> linarith [lt_of_le_of_ne hα0 ha.symm, lt_of_le_of_ne hw0 hw'.symm]
    let q := fun s => Real.exp (2 * s) * (v s) ^ 2
    have hqd : ∀ s : ℝ, HasDerivAt q
        (2 * Real.exp (2 * s) * (1 - (selSigmoid (δ s) - π)) * (v s) ^ 2) s := fun s => by
      have hvd : HasDerivAt v (-(selSigmoid (δ s) - π) * v s) s :=
        ((hα s).add (hw s)).congr_deriv (by dsimp only [v, δ]; ring)
      have he : HasDerivAt (fun u => Real.exp (2 * u)) (2 * Real.exp (2 * s)) s :=
        ((Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).congr_deriv (by ring)
      exact (he.mul ((hvd.pow 2))).congr_deriv (by ring)
    have hmono : MonotoneOn q (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hqd s).continuousAt.continuousWithinAt)
        (fun s _ => (hqd s).differentiableAt.differentiableWithinAt) fun s _ => by
          rw [(hqd s).deriv]
          have h1 : selSigmoid (δ s) < 1 := (selSigmoid_bounds (δ s)).2
          have h2 : 0 < π := div_pos hp hpr
          have : 0 ≤ 1 - (selSigmoid (δ s) - π) := by linarith
          positivity
    have hq_pos : ∀ s ∈ Set.Ici (0 : ℝ), v s ≠ 0 := fun s hs hvs => by
      have := hmono (Set.left_mem_Ici) hs hs
      dsimp only [q] at this; rw [hvs] at this; simp at this
      have : 0 < (v 0) ^ 2 := sq_pos_of_pos hv0
      linarith
    have hcont : ContinuousOn v (Set.Icc 0 t) :=
      fun s _ => ((hα s).add (hw s)).continuousAt.continuousWithinAt
    by_contra hle; push_neg at hle
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' ht hcont ⟨hle, hv0.le⟩
    exact hq_pos s hs.1 hsv
  have hquad : ∀ t ≥ 0, 0 ≤ α t ∧ 0 ≤ w t := fun t ht => by
    have hsum := hv_pos t ht
    have hprod : 0 ≤ α t * w t := le_trans (le_min hδ0_nn hδs_pos.le) (hδ_lo t ht)
    constructor <;> by_contra hneg <;> push_neg at hneg
    · have : w t ≤ 0 := by nlinarith
      linarith
    · have : α t ≤ 0 := by nlinarith
      linarith
  -- (3) Exponential decay of `(δ t - δs)²`
  have hexp_decay : ∀ t ≥ 0, (δ t - δs) ^ 2 ≤ (δ 0 - δs) ^ 2 * Real.exp (-(2 * κ * mB * t)) := by
    intro t ht
    let E := fun s => Real.exp (2 * κ * mB * s) * (δ s - δs) ^ 2
    have hEd : ∀ s : ℝ, HasDerivAt E
        (2 * Real.exp (2 * κ * mB * s) * (δ s - δs) *
          (κ * mB * (δ s - δs) - Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π))) s := by
      intro s
      have he : HasDerivAt (fun u => Real.exp (2 * κ * mB * u))
          (2 * κ * mB * Real.exp (2 * κ * mB * s)) s :=
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (2 * κ * mB))).congr_deriv (by ring)
      have hs2 : HasDerivAt (fun u => (δ u - δs) ^ 2)
          (2 * (δ s - δs) * (-(Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π)))) s :=
        (((hδ_ode s).sub_const δs).pow 2).congr_deriv (by ring)
      exact (he.mul hs2).congr_deriv (by ring)
    have hanti : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hEd s).continuousAt.continuousWithinAt)
        (fun s _ => (hEd s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hEd s).deriv]
          have hmem_s : δ s ∈ Set.Icc 0 B :=
            ⟨le_trans (le_min hδ0_nn hδs_pos.le) (hδ_lo s hs), hδ_hi s hs⟩
          have hmem_star : δs ∈ Set.Icc 0 B := ⟨hδs_pos.le, le_max_right (δ 0) δs⟩
          have hsqrt_ge : κ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) := by
            apply Real.sqrt_le_sqrt
            have hmin_nn : 0 ≤ min (δ 0) δs := le_min hδ0_nn hδs_pos.le
            nlinarith [hδ_lo s hs]
          have hterm_np : (δ s - δs) *
              (κ * mB * (δ s - δs) - Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π)) ≤ 0 := by
            rcases le_total δs (δ s) with hge | hle
            · have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) hge hmem_star hmem_s).1
              rw [hsig_eq] at hsb
              have hs_nn : 0 ≤ selSigmoid (δ s) - π := by
                rw [← hsig_eq]; exact sub_nonneg.mpr (hsig_mono.monotone hge)
              have hge_mul : κ * mB * (δ s - δs) ≤
                  Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π) := by
                calc κ * mB * (δ s - δs)
                    ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (mB * (δ s - δs)) := by nlinarith
                  _ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π) := by nlinarith
              nlinarith
            · have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) hle hmem_s hmem_star).1
              rw [hsig_eq] at hsb
              have hs_np : selSigmoid (δ s) - π ≤ 0 := by
                rw [← hsig_eq]; exact sub_nonpos.mpr (hsig_mono.monotone hle)
              have hle_mul : Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π) ≤
                  κ * mB * (δ s - δs) := by
                have h1 : Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) ≥
                    κ * mB * (δs - δ s) := by
                  calc κ * mB * (δs - δ s)
                      ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (mB * (δs - δ s)) := by nlinarith
                    _ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) := by nlinarith
                linarith
              nlinarith
          have he_pos : 0 < 2 * Real.exp (2 * κ * mB * s) := by positivity
          nlinarith
    have hE := hanti (Set.left_mem_Ici) ht ht
    dsimp only [E] at hE; simp only [mul_zero, Real.exp_zero, one_mul] at hE
    have hinv : Real.exp (-(2 * κ * mB * t)) * Real.exp (2 * κ * mB * t) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(2 * κ * mB * t))]
  -- (4) Limits for `δ, α, w, L`
  have hδ_lim : Tendsto δ atTop (𝓝 δs) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim0 : Tendsto (fun t : ℝ => (δ 0 - δs) ^ 2 * Real.exp (-(2 * κ * mB * t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(2 * κ * mB * t)) atTop atBot :=
        tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop (by positivity))
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((δ 0 - δs) ^ 2)
    have hev := hlim0.eventually (Iio_mem_nhds (sq_pos_of_pos hε))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨T, hT⟩ := hev
    refine ⟨max T 0, fun t ht => ?_⟩
    have hsq : (δ t - δs) ^ 2 < ε ^ 2 :=
      lt_of_le_of_lt (hexp_decay t (le_trans (le_max_right _ _) ht)) (hT t (le_trans (le_max_left _ _) ht))
    rw [Real.dist_eq]
    nlinarith [sq_abs (δ t - δs), abs_nonneg (δ t - δs)]
  have hα_lim : Tendsto α atTop (𝓝 αs) := by
    have hform : ∀ᶠ t in atTop, α t = Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δ t ^ 2) + c) / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 := hcons t; have h2 := hsum_sq t
      have ha_sq : α t ^ 2 = (Real.sqrt (c ^ 2 + 4 * δ t ^ 2) + c) / 2 := by linarith
      rw [← ha_sq, Real.sqrt_sq (hquad t ht).1]
    refine Filter.Tendsto.congr' (hform.mono fun _ h => h.symm) ?_
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((((Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add ((hδ_lim.pow 2).const_mul 4))).add tendsto_const_nhds).div_const 2)))
  have hw_lim : Tendsto w atTop (𝓝 ws) := by
    have hform : ∀ᶠ t in atTop, w t = Real.sqrt ((Real.sqrt (c ^ 2 + 4 * δ t ^ 2) - c) / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have h1 := hcons t; have h2 := hsum_sq t
      have hw_sq : w t ^ 2 = (Real.sqrt (c ^ 2 + 4 * δ t ^ 2) - c) / 2 := by linarith
      rw [← hw_sq, Real.sqrt_sq (hquad t ht).2]
    refine Filter.Tendsto.congr' (hform.mono fun _ h => h.symm) ?_
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp
      ((((Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_const_nhds.add ((hδ_lim.pow 2).const_mul 4))).sub tendsto_const_nhds).div_const 2)))
  have hL_lim : Tendsto (fun t => dupLogitCE p r (δ t)) atTop (𝓝 (binEntropy π)) := by
    have hmin : dupLogitCE p r δs = binEntropy π := (dupLogitCE_eq_entropy_add_kl hp hr δs).2.mpr rfl
    rw [← hmin]
    have hcont : Continuous (dupLogitCE p r) := by
      have heq : dupLogitCE p r = fun x => Real.log (1 + Real.exp x) - π * x :=
        funext (dupLogitCE_eq_lse hp hr)
      rw [heq]
      exact (Real.continuous_log.comp' (continuous_const.add Real.continuous_exp)
        (fun x => by positivity)).sub (continuous_const.mul continuous_id)
    exact hcont.continuousAt.tendsto.comp hδ_lim
  exact ⟨hκ_pos, hmB_pos, hquad, hexp_decay, hδ_lim, hα_lim, hw_lim, hL_lim⟩

/-- **Exact Two-Sided `Θ(log(1 / r₀))` Balanced Saddle-Escape Delay (`C01` `c = 0`)**:
For ALL `0 < r < p` (`π = p / (p + r)`, `δ* = log(p / r) > 0`) and balanced start
`α(0) = w(0) = r₀ > 0` with `r₀² < δ* / 2`:
- Lower bound: any `t ≥ 0` with `δ(t) ≥ δ* / 2` satisfies `t ≥ (2 / δ*) * log((δ* - r₀²) / r₀²)`;
- Upper bound: at `T = (1 / (2 π (1 - π) δ*)) * log((δ* - r₀²) / r₀²) > 0`, `δ(T) ≥ δ* / 2`. -/
theorem factoredDup_balanced_log_escape {p r r₀ : ℝ} (hr : 0 < r) (hrp : r < p)
    (hr₀ : 0 < r₀) (hsmall : r₀ ^ 2 < Real.log (p / r) / 2) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : α 0 = r₀) (hw0 : w 0 = r₀) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let δ := fun t => α t * w t
    let T_hi := (1 / (2 * π * (1 - π) * δs)) * Real.log ((δs - r₀ ^ 2) / r₀ ^ 2)
    (∀ t ≥ 0, δs / 2 ≤ δ t → (2 / δs) * Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) ≤ t) ∧
    (0 < T_hi ∧ δs / 2 ≤ δ T_hi) := by
  intro π δs δ T_hi
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hδ0 : δ 0 = r₀ ^ 2 := by dsimp only [δ]; rw [hα0, hw0]; ring
  have hc0 : α 0 ^ 2 - w 0 ^ 2 = 0 := by rw [hα0, hw0]; ring
  obtain ⟨_, _, hδ_ode⟩ := factoredDup_delta_ode α w hα hw
  have hsig_eq : selSigmoid δs = π := selSigmoid_eq_at_log hp hr
  have hδ_pos_ge : ∀ t ≥ 0, r₀ ^ 2 ≤ δ t := fun t ht => by
    -- `δ' ≥ 0` while `δ ≤ δs`; first prove `δ t ≤ δs`
    have hle_star : ∀ s ≥ 0, δ s ≤ δs := fun s hs => by
      let φ : ℝ → ℝ := fun u => (max 0 (δ u - δs)) ^ 2
      have hφd : ∀ u : ℝ, HasDerivAt φ
          (2 * max 0 (δ u - δs) * (-(Real.sqrt (0 ^ 2 + 4 * δ u ^ 2) * (selSigmoid (δ u) - π)))) u := by
        intro u
        have := (hasDerivAt_posPartSq (δ u - δs)).comp u ((hδ_ode u).sub_const δs)
        simpa only [hc0] using this
      have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun u _ => (hφd u).continuousAt.continuousWithinAt)
          (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u _ => by
            rw [(hφd u).deriv]
            by_cases hgu : δ u ≤ δs
            · rw [max_eq_left (by linarith)]; norm_num
            · push_neg at hgu
              have hs_ge : π ≤ selSigmoid (δ u) := by
                rw [← hsig_eq]; unfold selSigmoid
                exact one_div_le_one_div_of_le (by positivity)
                  (by linarith [Real.exp_le_exp.mpr (show -δ u ≤ -δs by linarith)])
              nlinarith [le_max_left 0 (δ u - δs), Real.sqrt_nonneg (0 ^ 2 + 4 * δ u ^ 2)]
      have hle := hanti (Set.left_mem_Ici) hs hs
      have h0 : φ 0 = 0 := by dsimp only [φ]; rw [hδ0, max_eq_left (by linarith)]; norm_num
      rw [h0] at hle
      have hmax0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      linarith [le_max_right 0 (δ s - δs)]
    have hmono : MonotoneOn δ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ => (hδ_ode u).continuousAt.continuousWithinAt)
        (fun u _ => (hδ_ode u).differentiableAt.differentiableWithinAt) fun u hu => by
          rw [(hδ_ode u).deriv]
          have hsu : δ u ≤ δs := hle_star u hu
          have hs_le : selSigmoid (δ u) ≤ π := by
            rw [← hsig_eq]; unfold selSigmoid
            exact one_div_le_one_div_of_le (by positivity)
              (by linarith [Real.exp_le_exp.mpr (show -δs ≤ -δ u by linarith)])
          nlinarith [Real.sqrt_nonneg ((α 0 ^ 2 - w 0 ^ 2) ^ 2 + 4 * δ u ^ 2)]
    simpa only [hδ0] using hmono (Set.left_mem_Ici) ht ht
  -- Strict `δ t < δs` for all `t ≥ 0` via `e^{(δs/2)t}(δs - δ t)` nondecreasing
  have hδ_lt_star : ∀ t ≥ 0, δ t < δs := fun t ht => by
    let ψ : ℝ → ℝ := fun s => Real.exp ((δs / 2) * s) * (δs - δ s)
    have hδ_le_s : ∀ s ≥ 0, δ s ≤ δs := fun s hs => by
      -- reuse `hδ_ode` sign on `[0, ∞)`
      let φ : ℝ → ℝ := fun u => (max 0 (δ u - δs)) ^ 2
      have hφd : ∀ u : ℝ, HasDerivAt φ
          (2 * max 0 (δ u - δs) * (-(Real.sqrt (0 ^ 2 + 4 * δ u ^ 2) * (selSigmoid (δ u) - π)))) u := by
        intro u
        have := (hasDerivAt_posPartSq (δ u - δs)).comp u ((hδ_ode u).sub_const δs)
        simpa only [hc0] using this
      have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun u _ => (hφd u).continuousAt.continuousWithinAt)
          (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u _ => by
            rw [(hφd u).deriv]
            by_cases hgu : δ u ≤ δs
            · rw [max_eq_left (by linarith)]; norm_num
            · push_neg at hgu
              have hs_ge : π ≤ selSigmoid (δ u) := by
                rw [← hsig_eq]; unfold selSigmoid
                exact one_div_le_one_div_of_le (by positivity)
                  (by linarith [Real.exp_le_exp.mpr (show -δ u ≤ -δs by linarith)])
              nlinarith [le_max_left 0 (δ u - δs), Real.sqrt_nonneg (0 ^ 2 + 4 * δ u ^ 2)]
      have hle := hanti (Set.left_mem_Ici) hs hs
      have h0 : φ 0 = 0 := by dsimp only [φ]; rw [hδ0, max_eq_left (by linarith)]; norm_num
      rw [h0] at hle
      linarith [le_max_right 0 (δ s - δs), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
    have hψd : ∀ s : ℝ, HasDerivAt ψ
        (Real.exp ((δs / 2) * s) * ((δs / 2) * (δs - δ s) +
          Real.sqrt (0 ^ 2 + 4 * δ s ^ 2) * (selSigmoid (δ s) - π))) s := fun s => by
      have he : HasDerivAt (fun u => Real.exp ((δs / 2) * u))
          ((δs / 2) * Real.exp ((δs / 2) * s)) s :=
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul (δs / 2))).congr_deriv (by ring)
      have hd := (hasDerivAt_const s δs).sub (hδ_ode s)
      have h1 := he.mul hd
      simpa only [hc0] using h1.congr_deriv (by ring)
    have hmono : MonotoneOn ψ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hψd s).continuousAt.continuousWithinAt)
        (fun s _ => (hψd s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hψd s).deriv]
          have hlo : 0 ≤ δ s := le_trans (sq_nonneg r₀) (hδ_pos_ge s hs)
          have hhi : δ s ≤ δs := hδ_le_s s hs
          have hsq_eq : Real.sqrt (0 ^ 2 + 4 * δ s ^ 2) = 2 * δ s := by
            rw [show (0 : ℝ) ^ 2 + 4 * δ s ^ 2 = (2 * δ s) ^ 2 by ring, Real.sqrt_sq (by linarith)]
          have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) hhi ⟨hlo, hhi⟩ ⟨hδs_pos.le, le_refl _⟩).2
          rw [hsig_eq] at hsb
          rw [hsq_eq]
          have : 2 * δ s * (π - selSigmoid (δ s)) ≤ (δs / 2) * (δs - δ s) := by nlinarith
          have he_pos : 0 < Real.exp ((δs / 2) * s) := Real.exp_pos _
          nlinarith
    have hle := hmono (Set.left_mem_Ici) ht ht
    dsimp only [ψ] at hle; rw [mul_zero, Real.exp_zero, one_mul, hδ0] at hle
    have hpos : 0 < Real.exp ((δs / 2) * t) * (δs - δ t) := lt_of_lt_of_le (by linarith) hle
    have := (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
    linarith
  -- Logistic log-odds function `q(t) = log(δ t / (δs - δ t))`
  let q : ℝ → ℝ := fun t => Real.log (δ t / (δs - δ t))
  have hqd : ∀ t ≥ 0, HasDerivAt q
      (2 * δs * ((π - selSigmoid (δ t)) / (δs - δ t))) t := fun t ht => by
    have hlo : 0 < δ t := lt_of_lt_of_le (sq_pos_of_pos hr₀) (hδ_pos_ge t ht)
    have hhi : 0 < δs - δ t := sub_pos.mpr (hδ_lt_star t ht)
    have hd_num : HasDerivAt δ (2 * δ t * (π - selSigmoid (δ t))) t := by
      have hsq_eq : Real.sqrt (c ^ 2 + 4 * δ t ^ 2) = 2 * δ t := by
        rw [show c = 0 from hc0, show (0 : ℝ) ^ 2 + 4 * δ t ^ 2 = (2 * δ t) ^ 2 by ring,
            Real.sqrt_sq (by linarith)]
      exact (hδ_ode t).congr_deriv (by rw [hsq_eq]; ring)
    have hd_den : HasDerivAt (fun s => δs - δ s) (-(2 * δ t * (π - selSigmoid (δ t)))) t :=
      ((hasDerivAt_const t δs).sub hd_num).congr_deriv (by ring)
    have hd_div := hd_num.div hd_den hhi.ne'
    have hcomp := (Real.hasDerivAt_log (div_pos hlo hhi).ne').comp t hd_div
    exact hcomp.congr_deriv (by field_simp [hlo.ne', hhi.ne']; ring)
  have hq0 : q 0 = -Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) := by
    dsimp only [q]; rw [hδ0, ← Real.log_inv, inv_div]
  have hlog_pos : 0 < Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) :=
    Real.log_pos (by rw [one_lt_div (sq_pos_of_pos hr₀)]; linarith)
  have hT_pos : 0 < T_hi := by dsimp only [T_hi]; have : 0 < 1 - π := by linarith; positivity
  constructor
  · intro t ht hge
    have hqt_nn : 0 ≤ q t := Real.log_nonneg ((one_le_div (sub_pos.mpr (hδ_lt_star t ht))).mpr (by linarith))
    have hub : q t - q 0 ≤ (δs / 2) * t := by
      let φ : ℝ → ℝ := fun s => q s - (δs / 2) * s
      have hanti : AntitoneOn φ (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun s hs => ((hqd s hs).sub ((hasDerivAt_id s).const_mul (δs / 2))).continuousAt.continuousWithinAt)
          (fun s hs => ((hqd s hs).sub ((hasDerivAt_id s).const_mul (δs / 2))).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hs0 : 0 ≤ s := interior_subset hs
            have hds := (hqd s hs0).sub (((hasDerivAt_id s).const_mul (δs / 2)).congr_deriv (by ring))
            rw [hds.deriv]
            have hhi : 0 < δs - δ s := sub_pos.mpr (hδ_lt_star s hs0)
            have hlo : 0 ≤ δ s := le_trans (sq_nonneg r₀) (hδ_pos_ge s hs0)
            have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) (hδ_lt_star s hs0).le
              ⟨hlo, (hδ_lt_star s hs0).le⟩ ⟨hδs_pos.le, le_refl _⟩).2
            rw [hsig_eq] at hsb
            have hrat : (π - selSigmoid (δ s)) / (δs - δ s) ≤ 1 / 4 := (div_le_iff₀ hhi).mpr (by linarith)
            nlinarith
      have hle := hanti (Set.left_mem_Ici) ht ht
      dsimp only [φ] at hle; linarith
    rw [hq0] at hub
    have : Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) ≤ (δs / 2) * t := by linarith
    have hmul : (2 / δs) * Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) ≤ (2 / δs) * ((δs / 2) * t) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    have hsimp : (2 / δs) * ((δs / 2) * t) = t := by field_simp [hδs_pos.ne']
    linarith
  · refine ⟨hT_pos, ?_⟩
    have hlb : 2 * π * (1 - π) * δs * T_hi ≤ q T_hi - q 0 := by
      let φ : ℝ → ℝ := fun s => q s - 2 * π * (1 - π) * δs * s
      have hmono : MonotoneOn φ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s hs => ((hqd s hs).sub ((hasDerivAt_id s).const_mul (2 * π * (1 - π) * δs))).continuousAt.continuousWithinAt)
          (fun s hs => ((hqd s hs).sub ((hasDerivAt_id s).const_mul (2 * π * (1 - π) * δs))).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hs0 : 0 ≤ s := interior_subset hs
            have hds := (hqd s hs0).sub (((hasDerivAt_id s).const_mul (2 * π * (1 - π) * δs)).congr_deriv (by ring))
            rw [hds.deriv]
            have hhi : 0 < δs - δ s := sub_pos.mpr (hδ_lt_star s hs0)
            have hlo : 0 ≤ δ s := le_trans (sq_nonneg r₀) (hδ_pos_ge s hs0)
            have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) (hδ_lt_star s hs0).le
              ⟨hlo, (hδ_lt_star s hs0).le⟩ ⟨hδs_pos.le, le_refl _⟩).1
            rw [hsig_eq] at hsb
            have hrat : π * (1 - π) ≤ (π - selSigmoid (δ s)) / (δs - δ s) :=
              (le_div_iff₀ hhi).mpr (by linarith)
            nlinarith
      have hle := hmono (Set.left_mem_Ici) hT_pos.le hT_pos.le
      dsimp only [φ] at hle; linarith
    have hqT_eq : 2 * π * (1 - π) * δs * T_hi = Real.log ((δs - r₀ ^ 2) / r₀ ^ 2) := by
      dsimp only [T_hi]; have h1π : 0 < 1 - π := by linarith
      field_simp [hπ0.ne', h1π.ne', hδs_pos.ne']
    rw [hq0, hqT_eq] at hlb
    have hqT_nn : 0 ≤ q T_hi := by linarith
    have hratio : 1 ≤ δ T_hi / (δs - δ T_hi) := by
      rwa [← Real.log_nonneg_iff (div_pos (lt_of_lt_of_le (sq_pos_of_pos hr₀) (hδ_pos_ge T_hi hT_pos.le))
        (sub_pos.mpr (hδ_lt_star T_hi hT_pos.le)))]
    have := (one_le_div (sub_pos.mpr (hδ_lt_star T_hi hT_pos.le))).mp hratio
    linarith

/-- **Zero-Saddle `O(1 / |c|)` Unbalanced Escape (`C01` `c = α(0)² - w(0)² ≠ 0`)**:
For ALL `0 < r < p`, `α(0) ≥ 0, w(0) ≥ 0`, `c = α(0)² - w(0)² ≠ 0`, and `0 ≤ δ(0) < δ*/2`
(including exact `w(0) = 0` or `α(0) = 0`!):
- `δ(T) ≥ δ*/2` at `T = δ* / (2 |c| (π - σ(δ*/2)))`, **completely independent of `w(0) → 0`**;
- Global exponential convergence `δ* - δ(t) ≤ (δ* - δ(0)) exp(-|c| π (1 - π) t)` for all `t ≥ 0`. -/
theorem factoredDup_unbalanced_const_escape {p r : ℝ} (hr : 0 < r) (hrp : r < p) (α w : ℝ → ℝ)
    (hα : ∀ t : ℝ, HasDerivAt α (-(w t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hw : ∀ t : ℝ, HasDerivAt w (-(α t * (selSigmoid (α t * w t) - p / (p + r)))) t)
    (hα0 : 0 ≤ α 0) (hw0 : 0 ≤ w 0) (hc_ne : α 0 ^ 2 - w 0 ^ 2 ≠ 0)
    (hsmall : α 0 * w 0 < Real.log (p / r) / 2) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let c := α 0 ^ 2 - w 0 ^ 2
    let δ := fun t => α t * w t
    let T_esc := δs / (2 * |c| * (π - selSigmoid (δs / 2)))
    0 < T_esc ∧
    δs / 2 ≤ δ T_esc ∧
    (∀ t ≥ 0, δs - δ t ≤ (δs - δ 0) * Real.exp (-(|c| * π * (1 - π) * t))) := by
  intro π δs c δ T_esc
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hsig_eq : selSigmoid δs = π := selSigmoid_eq_at_log hp hr
  have hsig_mono : StrictMono selSigmoid := fun x y hxy => by
    unfold selSigmoid
    exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
  have hgap : 0 < π - selSigmoid (δs / 2) := by
    rw [← hsig_eq]; exact sub_pos.mpr (hsig_mono (by linarith))
  have hc_abs : 0 < |c| := abs_pos.mpr hc_ne
  have hT_pos : 0 < T_esc := by dsimp only [T_esc]; positivity
  obtain ⟨_, _, hδ_ode⟩ := factoredDup_delta_ode α w hα hw
  have hsqrt_ge : ∀ x : ℝ, |c| ≤ Real.sqrt (c ^ 2 + 4 * x ^ 2) := fun x => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have hδ_in : ∀ t ≥ 0, 0 ≤ δ t ∧ δ t ≤ δs := fun t ht => by
    have hnz : α 0 ≠ 0 ∨ w 0 ≠ 0 := by
      by_contra h; push_neg at h; exact hc_ne (by dsimp only [c]; rw [h.1, h.2]; norm_num)
    have hgc := factoredDup_gf_global_conv hr hrp α w hα hw hα0 hw0 hnz
    have hq := hgc.2.2.1 t ht
    refine ⟨mul_nonneg hq.1 hq.2, ?_⟩
    let φ : ℝ → ℝ := fun u => (max 0 (δ u - δs)) ^ 2
    have hφd : ∀ u : ℝ, HasDerivAt φ
        (2 * max 0 (δ u - δs) * (-(Real.sqrt (c ^ 2 + 4 * δ u ^ 2) * (selSigmoid (δ u) - π)))) u :=
      fun u => (hasDerivAt_posPartSq (δ u - δs)).comp u ((hδ_ode u).sub_const δs)
    have hanti : AntitoneOn φ (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun u _ => (hφd u).continuousAt.continuousWithinAt)
        (fun u _ => (hφd u).differentiableAt.differentiableWithinAt) fun u _ => by
          rw [(hφd u).deriv]
          by_cases hgu : δ u ≤ δs
          · rw [max_eq_left (by linarith)]; norm_num
          · push_neg at hgu
            have hs_ge : π ≤ selSigmoid (δ u) := by
              rw [← hsig_eq]; exact hsig_mono.monotone hgu.le
            nlinarith [le_max_left 0 (δ u - δs), Real.sqrt_nonneg (c ^ 2 + 4 * δ u ^ 2)]
    have hle := hanti (Set.left_mem_Ici) ht ht
    have h0 : φ 0 = 0 := by dsimp only [φ]; rw [max_eq_left (by linarith)]; norm_num
    rw [h0] at hle
    linarith [le_max_right 0 (δ t - δs), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
  have hδ_mono : MonotoneOn δ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hδ_ode u).continuousAt.continuousWithinAt)
      (fun u _ => (hδ_ode u).differentiableAt.differentiableWithinAt) fun u hu => by
        rw [(hδ_ode u).deriv]
        have hs_le : selSigmoid (δ u) ≤ π := by
          rw [← hsig_eq]; exact hsig_mono.monotone (hδ_in u hu).2
        nlinarith [Real.sqrt_nonneg (c ^ 2 + 4 * δ u ^ 2)]
  have h_esc : δs / 2 ≤ δ T_esc := by
    by_contra hlt; push_neg at hlt
    have hsub : ∀ s ∈ Set.Icc (0 : ℝ) T_esc, δ s < δs / 2 := fun s hs =>
      lt_of_le_of_lt (hδ_mono hs.1 hT_pos.le hs.2) hlt
    let φ : ℝ → ℝ := fun s => δ s - |c| * (π - selSigmoid (δs / 2)) * s
    have hmono : MonotoneOn φ (Set.Icc 0 T_esc) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T_esc)
        (fun s _ => ((hδ_ode s).sub ((hasDerivAt_id s).const_mul _)).continuousAt.continuousWithinAt)
        (fun s _ => ((hδ_ode s).sub ((hasDerivAt_id s).const_mul _)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hs' : s ∈ Set.Icc 0 T_esc := interior_subset hs
          have hd := (hδ_ode s).sub (((hasDerivAt_id s).const_mul (|c| * (π - selSigmoid (δs / 2)))).congr_deriv (by ring))
          rw [hd.deriv]
          have hsig_le : selSigmoid (δ s) ≤ selSigmoid (δs / 2) :=
            hsig_mono.monotone (hsub s hs').le
          have : |c| * (π - selSigmoid (δs / 2)) ≤
              Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) := by
            calc |c| * (π - selSigmoid (δs / 2))
                ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δs / 2)) := by nlinarith [hsqrt_ge (δ s)]
              _ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) := by
                  nlinarith [Real.sqrt_nonneg (c ^ 2 + 4 * δ s ^ 2)]
          linarith
    have hle := hmono (Set.left_mem_Icc.mpr hT_pos.le) (Set.right_mem_Icc.mpr hT_pos.le) hT_pos.le
    dsimp only [φ] at hle
    have hTeq : |c| * (π - selSigmoid (δs / 2)) * T_esc = δs / 2 := by
      dsimp only [T_esc]; field_simp [hc_abs.ne', hgap.ne']
    have h0_nn : 0 ≤ δ 0 := mul_nonneg hα0 hw0
    linarith
  have h_exp : ∀ t ≥ 0, δs - δ t ≤ (δs - δ 0) * Real.exp (-(|c| * π * (1 - π) * t)) := by
    intro t ht
    set γ : ℝ := |c| * π * (1 - π)
    let E : ℝ → ℝ := fun s => Real.exp (γ * s) * (δs - δ s)
    have hEd : ∀ s : ℝ, HasDerivAt E
        (Real.exp (γ * s) * (γ * (δs - δ s) -
          Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)))) s := fun s => by
      have he : HasDerivAt (fun u => Real.exp (γ * u)) (γ * Real.exp (γ * s)) s :=
        ((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul γ)).congr_deriv (by ring)
      have hd := (hasDerivAt_const s δs).sub (hδ_ode s)
      exact (he.mul hd).congr_deriv (by ring)
    have hanti : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s _ => (hEd s).continuousAt.continuousWithinAt)
        (fun s _ => (hEd s).differentiableAt.differentiableWithinAt) fun s hs => by
          rw [(hEd s).deriv]
          have hmem := hδ_in s hs
          have hsb := (selSigmoid_sub_bounds_on_Icc (le_refl 0) hmem.2 hmem ⟨hδs_pos.le, le_refl _⟩).1
          rw [hsig_eq] at hsb
          have hbd : γ * (δs - δ s) ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) := by
            calc γ * (δs - δ s) = |c| * (π * (1 - π) * (δs - δ s)) := by dsimp only [γ]; ring
              _ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π * (1 - π) * (δs - δ s)) := by
                  have h1π : 0 < 1 - π := by linarith
                  have : 0 ≤ π * (1 - π) * (δs - δ s) := by nlinarith
                  nlinarith [hsqrt_ge (δ s)]
              _ ≤ Real.sqrt (c ^ 2 + 4 * δ s ^ 2) * (π - selSigmoid (δ s)) := by
                  nlinarith [Real.sqrt_nonneg (c ^ 2 + 4 * δ s ^ 2)]
          nlinarith [Real.exp_pos (γ * s)]
    have hle := hanti (Set.left_mem_Ici) ht ht
    dsimp only [E] at hle; simp only [mul_zero, Real.exp_zero, one_mul] at hle
    have hinv : Real.exp (-(γ * t)) * Real.exp (γ * t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(γ * t))]
  exact ⟨hT_pos, h_esc, h_exp⟩

/-! ### 4. Factored Discrete GD: Imbalance Law, EoS Ratio & Global Convergence -/

/-- One discrete GD step on the factored induction head `L(α, w) = dupLogitCE p r (α * w)`. -/
noncomputable def factoredDupGDStep (p r η : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  let g := selSigmoid (st.1 * st.2) - p / (p + r)
  (st.1 - η * st.2 * g, st.2 - η * st.1 * g)

/-- **Exact Discrete `C01` Imbalance Cancellation Law**:
`(α')² - (w')² = (1 - η² (σ(α w) - π)²) * (α² - w²)` (the cross term `-2 η α w g` cancels
identically!). Balanced init stays exactly balanced for all `η`, and unbalanced imbalance
contracts strictly whenever `0 < |η g| < 1`. -/
theorem factoredDup_discrete_imbalance_step (p r η α w : ℝ) :
    let st' := factoredDupGDStep p r η (α, w)
    let g := selSigmoid (α * w) - p / (p + r)
    st'.1 ^ 2 - st'.2 ^ 2 = (1 - (η * g) ^ 2) * (α ^ 2 - w ^ 2) ∧
    (α = w → st'.1 = st'.2) ∧
    (α ^ 2 ≠ w ^ 2 → 0 < |η * g| → |η * g| < 1 →
      |st'.1 ^ 2 - st'.2 ^ 2| < |α ^ 2 - w ^ 2|) := by
  intro st' g
  have hEq : st'.1 ^ 2 - st'.2 ^ 2 = (1 - (η * g) ^ 2) * (α ^ 2 - w ^ 2) := by
    dsimp only [st', factoredDupGDStep, g]; ring
  refine ⟨hEq, fun h => by dsimp only [st', factoredDupGDStep]; rw [h], fun hne hpos hlt => ?_⟩
  rw [hEq, abs_mul]
  have hsq_pos : 0 < (η * g) ^ 2 := by rw [← sq_abs]; exact sq_pos_of_pos hpos
  have hsq_lt : (η * g) ^ 2 < 1 := by rw [← sq_abs]; nlinarith
  rw [abs_of_pos (by linarith : 0 < 1 - (η * g) ^ 2)]
  have hc_pos : 0 < |α ^ 2 - w ^ 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- One balanced discrete GD step `r ↦ r - η r (σ(r²) - π)`. -/
noncomputable def factoredBalStep (p r η x : ℝ) : ℝ :=
  x - η * x * (selSigmoid (x ^ 2) - p / (p + r))

/-- **Sharp Factored Balanced EoS Threshold vs. Unfactored `M45` (`η_c = 1 / (δ* π (1 - π))`)**:
For ALL `0 < r < p` (`π = p / (p + r), δ* = log(p / r) > 0`) and `η > 0`:
- `f(√δ*) = √δ*`, `f'(√δ*) = 1 - 2 η δ* π (1 - π)`;
- `f'(√δ*) < -1 ↔ 1 / (δ* π (1 - π)) < η`;
- Exact threshold ratio `η_c^factored / η_c^unfactored = 1 / (2 δ*)`. -/
theorem factoredDup_balanced_eos_instability {p r η : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let ηc_fact := 1 / (δs * (π * (1 - π)))
    let ηc_unfact := 2 / (π * (1 - π))
    factoredBalStep p r η xs = xs ∧
    HasDerivAt (factoredBalStep p r η) (1 - 2 * η * δs * (π * (1 - π))) xs ∧
    (1 - 2 * η * δs * (π * (1 - π)) < -1 ↔ ηc_fact < η) ∧
    ηc_fact / ηc_unfact = 1 / (2 * δs) := by
  intro π δs xs ηc_fact ηc_unfact
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
  have hsig : selSigmoid (xs ^ 2) = π := by rw [hxs_sq]; exact selSigmoid_eq_at_log hp hr
  refine ⟨by unfold factoredBalStep; rw [hsig]; ring, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => selSigmoid (x ^ 2) - π)
        (selSigmoid (xs ^ 2) * (1 - selSigmoid (xs ^ 2)) * (2 * xs)) xs :=
      (((hasDerivAt_selSigmoid (xs ^ 2)).comp xs ((hasDerivAt_pow 2 xs).congr_deriv (by ring))).sub_const π)
    have h2 : HasDerivAt (fun x : ℝ => η * x) η xs :=
      ((hasDerivAt_id xs).const_mul η).congr_deriv (by ring)
    have hd := (hasDerivAt_id xs).sub (h2.mul h1)
    exact hd.congr_deriv (by rw [hsig]; nlinarith [hxs_sq])
  · constructor
    · intro hlt
      exact (div_lt_iff₀ (mul_pos hδs_pos hπp)).mpr (by linarith)
    · intro hlt
      have := (div_lt_iff₀ (mul_pos hδs_pos hπp)).mp hlt
      linarith
  · dsimp only [ηc_fact, ηc_unfact]
    field_simp [hδs_pos.ne', hπp.ne']

/-- **Global Balanced Factored Discrete-GD Convergence (All `r₀ > 0`, Both Below & Above `√δ*`)**:
For ALL `0 < r < p` (`δ* = log(p / r) > 0`), ALL `r₀ > 0`, and ALL
`0 < η ≤ 1 / (1 + max δ* (r₀²) / 2)`, the balanced factored discrete GD trajectory converges
monotonically to `√δ*`, with `δ_t = r_t² → δ*` and `dupLogitCE p r δ_t → binEntropy π`. -/
theorem factoredDup_balanced_gd_global_conv {p r η r₀ : ℝ} (hr : 0 < r) (hrp : r < p)
    (hr₀ : 0 < r₀) (hη0 : 0 < η) (hη_hi : η ≤ 1 / (1 + max (Real.log (p / r)) (r₀ ^ 2) / 2)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let seq := fun t : ℕ => (factoredBalStep p r η)^[t] r₀
    Tendsto seq atTop (𝓝 xs) ∧
    Tendsto (fun t => (seq t) ^ 2) atTop (𝓝 δs) ∧
    Tendsto (fun t => dupLogitCE p r ((seq t) ^ 2)) atTop (𝓝 (binEntropy π)) := by
  intro π δs xs seq
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hxs_pos : 0 < xs := Real.sqrt_pos.mpr hδs_pos
  have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
  have hsig_eq : selSigmoid (xs ^ 2) = π := by rw [hxs_sq]; exact selSigmoid_eq_at_log hp hr
  have hsig_mono : StrictMono selSigmoid := fun x y hxy => by
    unfold selSigmoid
    exact one_div_lt_one_div_of_lt (by positivity)
      (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
  let f := factoredBalStep p r η
  have hfd : ∀ x : ℝ, HasDerivAt f
      (1 - η * (selSigmoid (x ^ 2) - π) - 2 * η * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))) x := by
    intro x
    have h1 : HasDerivAt (fun u : ℝ => selSigmoid (u ^ 2) - π)
        (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) * (2 * x)) x :=
      (((hasDerivAt_selSigmoid (x ^ 2)).comp x ((hasDerivAt_pow 2 x).congr_deriv (by ring))).sub_const π)
    have h2 : HasDerivAt (fun u : ℝ => η * u) η x := ((hasDerivAt_id x).const_mul η).congr_deriv (by ring)
    exact ((hasDerivAt_id x).sub (h2.mul h1)).congr_deriv (by ring)
  have hcont_f : Continuous f := fun x => (hfd x).continuousAt
  have hfix : f xs = xs := by dsimp only [f, factoredBalStep]; rw [hsig_eq]; ring
  have hB_pos : 0 < 1 + max δs (r₀ ^ 2) / 2 := by positivity
  have hη_mul : η * (1 + max δs (r₀ ^ 2) / 2) ≤ 1 := (le_div_iff₀ hB_pos).mp hη_hi
  have hseq_succ : ∀ t, seq (t + 1) = f (seq t) := fun t =>
    Function.iterate_succ_apply' f t r₀
  have hseq_lim : Tendsto seq atTop (𝓝 xs) := by
    rcases le_or_gt r₀ xs with hle0 | hgt0
    · have hmono_f : MonotoneOn f (Set.Icc r₀ xs) :=
        monotoneOn_of_deriv_nonneg (convex_Icc r₀ xs)
          (fun x _ => (hfd x).continuousAt.continuousWithinAt)
          (fun x _ => (hfd x).differentiableAt.differentiableWithinAt) fun x hx => by
            have hxm : x ∈ Set.Icc r₀ xs := interior_subset hx
            rw [(hfd x).deriv]
            have hx_sq : x ^ 2 ≤ δs := by nlinarith [hxm.1, hxm.2, hxs_sq]
            have hs_le : selSigmoid (x ^ 2) ≤ π := by
              rw [← hsig_eq]; exact hsig_mono.monotone (by linarith)
            have hsd : selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) ≤ 1 / 4 := by
              nlinarith [sq_nonneg (selSigmoid (x ^ 2) - 1 / 2)]
            have : η * (max δs (r₀ ^ 2) / 2) ≤ 1 := by nlinarith
            nlinarith [le_max_left δs (r₀ ^ 2)]
      have hstep : ∀ t : ℕ, r₀ ≤ seq t ∧ seq t ≤ xs ∧ seq t ≤ seq (t + 1) := by
        intro t; induction t with
        | zero =>
          refine ⟨le_refl _, hle0, ?_⟩
          rw [hseq_succ 0]; change r₀ ≤ f r₀
          have hs_le : selSigmoid (r₀ ^ 2) ≤ π := by
            rw [← hsig_eq]; exact hsig_mono.monotone (by nlinarith [hle0, hxs_sq])
          dsimp only [f, factoredBalStep]; nlinarith
        | succ k ih =>
          have hmem : seq k ∈ Set.Icc r₀ xs := ⟨ih.1, ih.2.1⟩
          have hlo : r₀ ≤ seq (k + 1) := le_trans ih.1 ih.2.2
          have hhi : seq (k + 1) ≤ xs := by
            rw [hseq_succ k, ← hfix]; exact hmono_f hmem (Set.right_mem_Icc.mpr hle0) ih.2.1
          have hinc : seq (k + 1) ≤ seq (k + 2) := by
            rw [hseq_succ (k + 1)]
            have hs_le : selSigmoid ((seq (k + 1)) ^ 2) ≤ π := by
              rw [← hsig_eq]; exact hsig_mono.monotone (by nlinarith [hhi, hxs_sq])
            dsimp only [f, factoredBalStep]; nlinarith
          exact ⟨hlo, hhi, hinc⟩
      have hmono : Monotone seq := monotone_nat_of_le_succ fun t => (hstep t).2.2
      have hbdd : BddAbove (Set.range seq) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hstep t).2.1⟩
      have hL := tendsto_atTop_ciSup hmono hbdd
      set L := ⨆ t, seq t
      have hL_ge : r₀ ≤ L := le_trans (by simp [seq]) (le_ciSup hbdd 0)
      have hL_fp : f L = L := by
        have h1 : Tendsto (fun t => f (seq t)) atTop (𝓝 (f L)) := hcont_f.continuousAt.tendsto.comp hL
        have h2 : Tendsto (fun t => seq (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
        exact tendsto_nhds_unique (by simpa only [hseq_succ] using h1) h2
      have hsigL : selSigmoid (L ^ 2) = π := by
        have : η * L * (selSigmoid (L ^ 2) - π) = 0 := by dsimp only [f, factoredBalStep] at hL_fp; linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exfalso; nlinarith
        · linarith
      have hL_sq : L ^ 2 = δs := by
        have := hsig_mono.injective (hsigL.trans hsig_eq.symm); linarith [hxs_sq]
      have hL_eq : L = xs := by rw [← Real.sqrt_sq (by linarith : 0 ≤ L), hL_sq]
      rwa [hL_eq] at hL
    · have hmono_f : MonotoneOn f (Set.Icc xs r₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc xs r₀)
          (fun x _ => (hfd x).continuousAt.continuousWithinAt)
          (fun x _ => (hfd x).differentiableAt.differentiableWithinAt) fun x hx => by
            have hxm : x ∈ Set.Icc xs r₀ := interior_subset hx
            rw [(hfd x).deriv]
            have hx_sq : x ^ 2 ≤ r₀ ^ 2 := by nlinarith [hxm.1, hxm.2, hxs_pos]
            have hs_bd : selSigmoid (x ^ 2) - π ≤ 1 := by linarith [(selSigmoid_bounds (x ^ 2)).2]
            have hsd : selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) ≤ 1 / 4 := by
              nlinarith [sq_nonneg (selSigmoid (x ^ 2) - 1 / 2)]
            have : η * (1 + r₀ ^ 2 / 2) ≤ 1 := by nlinarith [le_max_right δs (r₀ ^ 2)]
            nlinarith
      have hstep : ∀ t : ℕ, xs ≤ seq t ∧ seq t ≤ r₀ ∧ seq (t + 1) ≤ seq t := by
        intro t; induction t with
        | zero =>
          refine ⟨hgt0.le, le_refl _, ?_⟩
          rw [hseq_succ 0]; change f r₀ ≤ r₀
          have hs_ge : π ≤ selSigmoid (r₀ ^ 2) := by
            rw [← hsig_eq]; exact hsig_mono.monotone (by nlinarith [hgt0, hxs_pos, hxs_sq])
          dsimp only [f, factoredBalStep]; nlinarith
        | succ k ih =>
          have hmem : seq k ∈ Set.Icc xs r₀ := ⟨ih.1, ih.2.1⟩
          have hlo : xs ≤ seq (k + 1) := by
            rw [hseq_succ k, ← hfix]; exact hmono_f (Set.left_mem_Icc.mpr hgt0.le) hmem ih.1
          have hhi : seq (k + 1) ≤ r₀ := le_trans ih.2.2 ih.2.1
          have hdec : seq (k + 2) ≤ seq (k + 1) := by
            rw [hseq_succ (k + 1)]
            have hs_ge : π ≤ selSigmoid ((seq (k + 1)) ^ 2) := by
              rw [← hsig_eq]; exact hsig_mono.monotone (by nlinarith [hlo, hxs_pos, hxs_sq])
            dsimp only [f, factoredBalStep]; nlinarith
          exact ⟨hlo, hhi, hdec⟩
      have hanti : Antitone seq := antitone_nat_of_succ_le fun t => (hstep t).2.2
      have hbdd : BddBelow (Set.range seq) := ⟨xs, by rintro _ ⟨t, rfl⟩; exact (hstep t).1⟩
      have hL := tendsto_atTop_ciInf hanti hbdd
      set L := ⨅ t, seq t
      have hL_ge : xs ≤ L := le_ciInf fun t => (hstep t).1
      have hL_fp : f L = L := by
        have h1 : Tendsto (fun t => f (seq t)) atTop (𝓝 (f L)) := hcont_f.continuousAt.tendsto.comp hL
        have h2 : Tendsto (fun t => seq (t + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
        exact tendsto_nhds_unique (by simpa only [hseq_succ] using h1) h2
      have hsigL : selSigmoid (L ^ 2) = π := by
        have : η * L * (selSigmoid (L ^ 2) - π) = 0 := by dsimp only [f, factoredBalStep] at hL_fp; linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exfalso; nlinarith
        · linarith
      have hL_sq : L ^ 2 = δs := by
        have := hsig_mono.injective (hsigL.trans hsig_eq.symm); linarith [hxs_sq]
      have hL_eq : L = xs := by rw [← Real.sqrt_sq (by linarith : 0 ≤ L), hL_sq]
      rwa [hL_eq] at hL
  have hδ_lim : Tendsto (fun t => (seq t) ^ 2) atTop (𝓝 δs) := by
    rw [← hxs_sq]; exact hseq_lim.pow 2
  have hL_lim : Tendsto (fun t => dupLogitCE p r ((seq t) ^ 2)) atTop (𝓝 (binEntropy π)) := by
    have hmin : dupLogitCE p r δs = binEntropy π := (dupLogitCE_eq_entropy_add_kl hp hr δs).2.mpr rfl
    rw [← hmin]
    have hcont : Continuous (dupLogitCE p r) := by
      have heq : dupLogitCE p r = fun x => Real.log (1 + Real.exp x) - π * x :=
        funext (dupLogitCE_eq_lse hp hr)
      rw [heq]
      exact (Real.continuous_log.comp' (continuous_const.add Real.continuous_exp)
        (fun x => by positivity)).sub (continuous_const.mul continuous_id)
    exact hcont.continuousAt.tendsto.comp hδ_lim
  exact ⟨hseq_lim, hδ_lim, hL_lim⟩

/-! ### 5. Concrete Witness -/

/-- **M46 Concrete Witnesses**:
1. Exported `O(1/(t+1)²)` margin KL rate at `p = 3, r = 1, M = 2, η = 1, a⁰ = (-2, 0)`;
2. Sharp asymmetric `p = 3, r = 1` (`η_c = 32/3`) period-2 EoS dichotomy:
   `η = 11` has an exact period-2 orbit `δ₁ < log 3 < δ₂` with suboptimal loss at both points,
   while `η = 10` has NO non-trivial period-2 orbit anywhere in `ℝ`;
3. Factored balanced discrete GD at `p = 3, r = 1`:
   - `r₀ = 1/2, η = 1/4` converges to `(√log 3, √log 3)` and `binEntropy (3/4)`;
   - `η = 6` (`< 32/3` unfactored threshold!) is ALREADY strictly EoS-unstable for the factored head;
4. Discrete imbalance contraction at `p = 3, r = 1, η = 1, α₀ = 2, w₀ = 1`:
   `0 < |C₁| < |C₀| = 3`. -/
theorem m46_factored_induction_and_asym_eos_witness :
    (let st := fun t : ℕ => (dupDist2DStep 3 1 2 1)^[t] (-2, 0)
     ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ,
       dupLogitCE 3 1 ((st t).1 - (st t).2) - binEntropy (3 / 4) ≤ C / ((t : ℝ) + 1) ^ 2) ∧
    (∃ δ₁ δ₂ : ℝ, δ₁ < Real.log 3 ∧ Real.log 3 < δ₂ ∧
      dupLogitGDStep 3 1 11 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 11 δ₂ = δ₁ ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 δ₁ ∧ binEntropy (3 / 4) < dupLogitCE 3 1 δ₂) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 10 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 10 δ₂ = δ₁) ∧
    (Tendsto (fun t : ℕ => (factoredBalStep 3 1 (1 / 4))^[t] (1 / 2)) atTop (𝓝 (Real.sqrt (Real.log 3))) ∧
     Tendsto (fun t : ℕ => dupLogitCE 3 1 (((factoredBalStep 3 1 (1 / 4))^[t] (1 / 2)) ^ 2))
       atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (1 - 2 * (6 : ℝ) * Real.log 3 * ((3 / 4) * (1 - 3 / 4)) < -1 ∧ (6 : ℝ) < 32 / 3) ∧
    (|(factoredDupGDStep 3 1 1 (2, 1)).1 ^ 2 - (factoredDupGDStep 3 1 1 (2, 1)).2 ^ 2| < 3) := by
  have h34 : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num
  have h31 : (3 : ℝ) / 1 = 3 := by norm_num
  have hkl := dupDistractor2D_gd_margin_kl_inv_t_sq (p := 3) (r := 1) (M := 2) (η := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (-2) 0
  have heos11 := (dupLogitCE_asym_period2_iff (p := 3) (r := 1) (η := 11)
    (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)
  have hno10 : ¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 10 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 10 δ₂ = δ₁ := fun h => by
    have hlt := (dupLogitCE_asym_period2_iff (p := 3) (r := 1) (η := 10)
      (by norm_num) (by norm_num) (by norm_num)).1.mp h
    norm_num at hlt
  have hlog3_lt : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hη_ok : (1 / 4 : ℝ) ≤ 1 / (1 + max (Real.log ((3 : ℝ) / 1)) ((1 / 2 : ℝ) ^ 2) / 2) := by
    rw [h31]
    have hmax : max (Real.log 3) ((1 / 2 : ℝ) ^ 2) ≤ 2 := max_le hlog3_lt.le (by norm_num)
    have hpos : 0 < 1 + max (Real.log 3) ((1 / 2 : ℝ) ^ 2) / 2 := by positivity
    rw [le_div_iff₀ hpos]; linarith
  have hfg := factoredDup_balanced_gd_global_conv (p := 3) (r := 1) (η := 1 / 4) (r₀ := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη_ok
  have hfact_eos := (factoredDup_balanced_eos_instability (p := 3) (r := 1) (η := 6)
    (by norm_num) (by norm_num)).2.2.1.mpr (by
      rw [h31, h34]
      rw [div_lt_iff₀ (by positivity : 0 < Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4)))]
      linarith)
  have himb := (factoredDup_discrete_imbalance_step 3 1 1 2 1).2.2
    (by norm_num)
    (by
      rw [abs_pos, one_mul, h34]
      have hne : selSigmoid 2 ≠ 3 / 4 := by
        rw [← selSigmoid_eq_at_log (p := 3) (r := 1) (by norm_num) (by norm_num)]
        intro heq
        have hsm : StrictMono selSigmoid := fun x y hxy => by
          unfold selSigmoid
          exact one_div_lt_one_div_of_lt (by positivity)
            (by linarith [Real.exp_lt_exp.mpr (show -y < -x by linarith)])
        have : (2 : ℝ) = Real.log 3 := by simpa [h31] using hsm.injective heq
        linarith
      exact sub_ne_zero.mpr hne)
    (by
      rw [one_mul, h34]
      obtain ⟨h0, h1⟩ := selSigmoid_bounds (2 * 1)
      rw [abs_lt]; constructor <;> linarith)
  refine ⟨by simpa only [h34] using hkl,
    by simpa only [h31, h34] using heos11,
    hno10,
    ⟨by simpa only [h31] using hfg.1, by simpa only [h34] using hfg.2.2⟩,
    ⟨by simpa only [h31, h34] using hfact_eos, by norm_num⟩,
    by norm_num at himb; exact himb⟩

end TheoryLab.NNSubRiemannian.M46FactoredInd
