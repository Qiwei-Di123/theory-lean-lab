import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence
import TheoryLab.NNSubRiemannian.M51FactoredSharpBlowupAndTrichotomy

/-!
# M52 (`M-5` | `M46 × M49 × M50 × M51 × O-2`):
# Complete Global Convergence & Exact `p / r = √2` Off-Manifold Collapse Dichotomy
# for Factored Induction Heads Across ALL `0 < η ≤ √2 / π`

Closes the main open gap left by `M50` and `M51` (`1 / π < η ≤ √2 / π`, where `|c_t|` was known
to contract but global convergence `δ_t → log (p / r)` was unproved):

1. **Universal Uniform Trajectory Bound (`factoredDup_sqrt2_div_pi_bounded`)**:
   For ALL `0 < r < p` (`π = p / (p + r)`), ALL `0 < η ≤ √2 / π`, and ALL `st₀ : ℝ × ℝ`,
   the rotated coordinates `(u_t, v_t) = toUV (st_t)` remain inside an explicit forward-invariant
   box `max |u_t| |v_t| ≤ B` for ALL `t : ℕ` (no blowup is ever possible at or below `√2 / π`).

2. **Exact Near-Balanced Monotone Convergence Lemma (`factoredDup_balanced_mono_lt`)**:
   Via the 2-line elementary bound `1 - exp(-u) ≤ u / (1 + u / 2)` and the exact quadratic
   `(19 / 20)(2 + s + s² / 2) - (283 / 100) s = (19 / 40)(s - 188 / 95)² + 189 / 4750 > 0`,
   for ALL `0 ≤ d < log (p / r)`, `v² ≤ 1 / 25`, and `0 < η ≤ √2 / π`:
   `d ≤ (1 - η g)² d - η g v² < log (p / r)` (strictly `>` whenever `0 < d ∨ v ≠ 0`).

3. **Positive-Imbalance Self-Balancing Convergence (`factoredDup_sqrt2_div_pi_pos_c_conv`)**:
   Whenever `c∞ := lim |c_t| > 0`, the uniform bound keeps `η g_t` strictly bounded away from `-√2`,
   forcing `g_t → 0`, `δ_t → log (p / r)`, `dupLogitCE → binEntropy π`, and convergence of `st_t`
   to an exact equilibrium `st∞` with `st∞.1 * st∞.2 = log (p / r)` and `|st∞.1² - st∞.2²| = c∞`.

4. **Complete Global Dichotomy (`factoredDup_sqrt2_div_pi_global_dichotomy`)**:
   For ALL `0 < r < p`, ALL `0 < η ≤ √2 / π`, and ALL `st₀ : ℝ × ℝ`:
   - If `∃ t₀, (toUV st_{t₀}).1 = 0`, then `st_t → (0, 0)` with persistent loss
     `dupLogitCE p r (st_t.1 * st_t.2) ≥ dupLogitCE p r 0 > binEntropy π` for all `t ≥ t₀`;
   - Otherwise (`∀ t, (toUV st_t).1 ≠ 0`), **`st_t` converges to an exact zero-excess-risk equilibrium
     `st∞` with `st∞.1 * st∞.2 = log (p / r)` and `dupLogitCE p r (st_t.1 * st_t.2) → binEntropy π`**.

5. **Sharp `p / r = √2` (`π = 2 - √2`) Off-Manifold Collapse Boundary
   (`factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv`,
    `factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample`,
    `m52_sqrt2_div_pi_global_and_collapse_witness`)**:
   - When `√2 * r ≤ p` (i.e., `π ≥ 2 - √2`), `1 - η g_t > 0` everywhere, so `st₀.1 + st₀.2 ≠ 0`
     **unconditionally** implies global convergence to `log (p / r)` and `binEntropy π`;
   - When `r < p < √2 * r` (i.e., `1 / 2 < π < 2 - √2`), at `η = √2 / π` there exists `st₀`
     **strictly off both invariant axes** (`st₀.1 + st₀.2 ≠ 0 ∧ st₀.1 - st₀.2 ≠ 0`) that hits
     `u₁ = 0` in ONE step and collapses to `(0, 0)` forever!
   - Concrete witnesses: `p = 3, r = 1, η = 4 √2 / 3` (unconditional global convergence for all
     `α₀ + w₀ ≠ 0`) vs. `p = 6, r = 5, η = 11 √2 / 6` (strict off-manifold 1-step collapse).
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M46FactoredInd
open TheoryLab.NNSubRiemannian.M49FactoredUnbalanced
open TheoryLab.NNSubRiemannian.M50FactoredGlobal
open TheoryLab.NNSubRiemannian.M51FactoredSharpBlowup

namespace TheoryLab.NNSubRiemannian.M52FactoredGlobalSqrt2

/-! ### 0. Elementary Helpers & Exact `η ≤ √2 / π` Step Bounds -/

private lemma selSigmoid_pos_m52 (d : ℝ) : 0 < selSigmoid d := by
  unfold selSigmoid; positivity

private lemma selSigmoid_lt_one_m52 (d : ℝ) : selSigmoid d < 1 := by
  unfold selSigmoid
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-d)])

private lemma selSigmoid_at_log_m52 {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    selSigmoid (Real.log (p / r)) = p / (p + r) := by
  unfold selSigmoid
  rw [← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos hp hr)), inv_div]
  field_simp [hp.ne', hr.ne', (show p + r ≠ 0 by linarith only [hp, hr])]

private lemma selSigmoid_strictMono_m52 : StrictMono selSigmoid := fun a b hab => by
  unfold selSigmoid
  exact inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.mpr (show -b < -a by linarith only [hab])])

private lemma continuous_selSigmoid_m52 : Continuous selSigmoid := by
  unfold selSigmoid
  exact Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp continuous_neg))
    (fun z => by positivity)

private lemma tendsto_delta_of_tendsto_selSigmoid {d : ℕ → ℝ} {dstar : ℝ}
    (h : Tendsto (fun t => selSigmoid (d t)) atTop (𝓝 (selSigmoid dstar))) :
    Tendsto d atTop (𝓝 dstar) := by
  have hinv_eq : ∀ x : ℝ, Real.log (selSigmoid x / (1 - selSigmoid x)) = x := fun x => by
    unfold selSigmoid
    have hrat : (1 + Real.exp (-x))⁻¹ / (1 - (1 + Real.exp (-x))⁻¹) = Real.exp x := by
      rw [Real.exp_neg]
      have hexp : 0 < Real.exp x := Real.exp_pos x
      field_simp [hexp.ne', (show 1 + (Real.exp x)⁻¹ ≠ 0 by positivity),
        (show Real.exp x + 1 ≠ 0 by positivity)]
      ring
    rw [hrat, Real.log_exp]
  have hs0 : 0 < selSigmoid dstar := selSigmoid_pos_m52 dstar
  have hs1 : 0 < 1 - selSigmoid dstar := by linarith only [selSigmoid_lt_one_m52 dstar]
  have hdiv : Tendsto (fun t => selSigmoid (d t) / (1 - selSigmoid (d t))) atTop
      (𝓝 (selSigmoid dstar / (1 - selSigmoid dstar))) :=
    h.div (tendsto_const_nhds.sub h) hs1.ne'
  have hlog : Tendsto (fun t => Real.log (selSigmoid (d t) / (1 - selSigmoid (d t)))) atTop
      (𝓝 (Real.log (selSigmoid dstar / (1 - selSigmoid dstar)))) :=
    (Real.continuousAt_log (div_pos hs0 hs1).ne').tendsto.comp hdiv
  simpa only [hinv_eq] using hlog

private lemma tendsto_dupLogitCE_of_tendsto {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 (Real.log (p / r)))) :
    Tendsto (fun t => dupLogitCE p r (d t)) atTop (𝓝 (binEntropy (p / (p + r)))) := by
  have heq_f : (fun t => dupLogitCE p r (d t)) =
      fun t => Real.log (1 + Real.exp (d t)) - (p / (p + r)) * d t :=
    funext fun t => dupLogitCE_eq_lse hp hr (d t)
  have hval : Real.log (1 + Real.exp (Real.log (p / r))) - (p / (p + r)) * Real.log (p / r) =
      binEntropy (p / (p + r)) := by
    rw [← dupLogitCE_eq_lse hp hr (Real.log (p / r))]
    exact (dupLogitCE_eq_entropy_add_kl hp hr (Real.log (p / r))).2.mpr rfl
  rw [heq_f, ← hval]
  have hcont : Continuous (fun x : ℝ => Real.log (1 + Real.exp x) - (p / (p + r)) * x) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((Real.continuousAt_log (by positivity)).comp
        (continuous_const.add Real.continuous_exp).continuousAt).sub
        (continuous_const.mul continuous_id).continuousAt
  exact hcont.continuousAt.tendsto.comp hd

private lemma sqrt2_bounds_m52 :
    (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 ∧ 2 * Real.sqrt 2 < 283 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  · have h : (2 * Real.sqrt 2) ^ 2 < (283 / 100 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [h, Real.sqrt_nonneg 2]

private lemma eta_g_bounds_m52 {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r))) (d : ℝ) :
    let π := p / (p + r);
    let g := selSigmoid d - π;
    (-Real.sqrt 2 < η * g) ∧
    η * g < Real.sqrt 2 * (1 - π) / π ∧
    η * g < Real.sqrt 2 ∧
    abs (η * g) < Real.sqrt 2 := by
  intro π g
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hηπ : η * π ≤ Real.sqrt 2 := (le_div_iff₀ hπ0).mp hη_hi
  have hs0 : 0 < selSigmoid d := selSigmoid_pos_m52 d
  have hs1 : selSigmoid d < 1 := selSigmoid_lt_one_m52 d
  have hlo : -Real.sqrt 2 < η * g := by
    have h1 : -π < g := by dsimp only [g]; linarith only [hs0]
    have h2 : η * (-π) < η * g := mul_lt_mul_of_pos_left h1 hη0
    linarith only [h2, hηπ]
  have hhi1 : η * g < Real.sqrt 2 * (1 - π) / π := by
    have h1 : g < 1 - π := by dsimp only [g]; linarith only [hs1]
    have h2 : η * g < η * (1 - π) := mul_lt_mul_of_pos_left h1 hη0
    have h3 : η * (1 - π) ≤ (Real.sqrt 2 / π) * (1 - π) :=
      mul_le_mul_of_nonneg_right hη_hi (by
        have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
        linarith only [hπ1])
    have heq : (Real.sqrt 2 / π) * (1 - π) = Real.sqrt 2 * (1 - π) / π := by ring
    linarith only [h2, h3, heq]
  have hhi2 : η * g < Real.sqrt 2 := by
    have hratio : Real.sqrt 2 * (1 - π) / π < Real.sqrt 2 := by
      rw [div_lt_iff₀ hπ0]
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h := mul_lt_mul_of_pos_left (show 1 - π < π by linarith only [hπ_gt]) hs2_pos
      linarith only [h]
    linarith only [hhi1, hratio]
  exact ⟨hlo, hhi1, hhi2, abs_lt.mpr ⟨hlo, hhi2⟩⟩

private lemma abs_one_sub_le_one_of_pos_lt_sqrt2 {x : ℝ} (h0 : 0 ≤ x) (h1 : x < Real.sqrt 2) :
    |1 - x| ≤ 1 ∧ (0 < x → |1 - x| < 1) := by
  have hs2 := sqrt2_bounds_m52.2.1
  exact ⟨abs_le.mpr ⟨by linarith only [h1, hs2], by linarith only [h0]⟩,
    fun hx => abs_lt.mpr ⟨by linarith only [h1, hs2], by linarith only [hx]⟩⟩

private lemma abs_one_add_le_one_of_neg_gt {x : ℝ} (h0 : -Real.sqrt 2 < x) (h1 : x ≤ 0) :
    |1 + x| ≤ 1 ∧ (x < 0 → |1 + x| < 1) := by
  have hs2 := sqrt2_bounds_m52.2.1
  exact ⟨abs_le.mpr ⟨by linarith only [h0, hs2], by linarith only [h1]⟩,
    fun hx => abs_lt.mpr ⟨by linarith only [h0, hs2], by linarith only [hx]⟩⟩

private lemma uv_step_delta_id (p r η u v : ℝ) :
    let d := (u ^ 2 - v ^ 2) / 4
    let g := selSigmoid d - p / (p + r)
    let uv' := factoredUVStep p r η (u, v)
    (uv'.1 ^ 2 - uv'.2 ^ 2) / 4 = (1 - η * g) ^ 2 * d - η * g * v ^ 2 := by
  intro d g uv'
  dsimp only [uv', factoredUVStep, d, g]; ring

private lemma one_sub_exp_neg_le_div {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-u) ≤ u / (1 + u / 2) := by
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt 2 u with hge | hlt
  · have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have hmul : 0 ≤ (1 + u / 2) * Real.exp (-u) := by positivity
    linarith only [hge, hmul]
  · let f : ℝ → ℝ := fun x => (2 + x) * Real.exp (-x) - (2 - x)
    have hderiv : ∀ x : ℝ, HasDerivAt f (1 - (1 + x) * Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun t : ℝ => 2 + t) 1 x := (hasDerivAt_id x).const_add 2
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ => 2 - t) (-1) x :=
        ((hasDerivAt_const x (2 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      exact ((h1.mul h2).sub h3).congr_deriv (by ring)
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        (fun x _ => by
          rw [(hderiv x).deriv]
          have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
          have h2 : (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
          have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
          linarith only [h2, h3])
    have hf0 : f 0 = 0 := by dsimp only [f]; simp
    have hfu : 0 ≤ f u := by rw [← hf0]; exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
    dsimp only [f] at hfu
    linarith only [hfu]

private lemma one_sub_sigmoid_div_eq (d ds : ℝ) :
    1 - selSigmoid d / selSigmoid ds = (1 - Real.exp (d - ds)) / (Real.exp d + 1) := by
  unfold selSigmoid
  have h1 : 0 < Real.exp d := Real.exp_pos d
  have hinv_d : Real.exp (-d) = (Real.exp d)⁻¹ := Real.exp_neg d
  have hsub : Real.exp (d - ds) = Real.exp d * Real.exp (-ds) := by rw [← Real.exp_add]; congr 1
  rw [hinv_d, hsub]
  field_simp [h1.ne', (show 1 + (Real.exp d)⁻¹ ≠ 0 by positivity),
    (show 1 + Real.exp (-ds) ≠ 0 by positivity), (show Real.exp d + 1 ≠ 0 by positivity)]
  ring

/-! ### 1. Universal Uniform Trajectory Bound & Near-Balanced Monotone Step Lemma -/

/-- **Universal Uniform Box Invariance for ALL `0 < η ≤ √2 / π`**:
No trajectory of `factoredDupGDStep` can ever blow up when `0 < η ≤ √2 / π`: in rotated
coordinates `(u_t, v_t) = toUV (st_t)`, `max |u_t| |v_t| ≤ B` for ALL `t : ℕ`. -/
theorem factoredDup_sqrt2_div_pi_bounded {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let ds := Real.log (p / r)
    let c0 := |st₀.1 ^ 2 - st₀.2 ^ 2|
    let M1 := max (Real.sqrt (4 * ds + c0) + 1) (2 * Real.sqrt (c0 + 1))
    let B := max (max |(toUV st₀).1| |(toUV st₀).2|) ((1 + Real.sqrt 2) * M1)
    ∀ t : ℕ, max |(uv t).1| |(uv t).2| ≤ B := by
  intro uv ds c0 M1 B
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  set π := p / (p + r)
  have hds_pos : 0 < ds := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hs2 := sqrt2_bounds_m52
  have hc_le : ∀ t : ℕ, |(uv t).1 * (uv t).2| ≤ c0 := fun t => by
    have h := (factoredDup_sqrt2_div_pi_imbalance_decay hr hrp hη0 hη_hi st₀).2.1 t
    have hdec := (factoredDup_uv_decoupling p r η ((factoredDupGDStep p r η)^[t] st₀)).2.2.1
    rw [toUV_iterate] at hdec
    change |((factoredUVStep p r η)^[t] (toUV st₀)).1 * ((factoredUVStep p r η)^[t] (toUV st₀)).2| ≤ c0
    rw [← hdec]
    exact h
  have hstep : ∀ t : ℕ, max |(uv t).1| |(uv t).2| ≤ B → max |(uv (t + 1)).1| |(uv (t + 1)).2| ≤ B := by
    intro t ht
    set u := (uv t).1
    set v := (uv t).2
    set d := (u ^ 2 - v ^ 2) / 4
    set g := selSigmoid d - π
    set R := max |u| |v|
    have hgb := eta_g_bounds_m52 hr hrp hη0 hη_hi d
    have hnext : uv (t + 1) = ((1 - η * g) * u, (1 + η * g) * v) := by
      dsimp only [uv]; rw [Function.iterate_succ_apply']; rfl
    have hM1_le_B : (1 + Real.sqrt 2) * M1 ≤ B := le_max_right _ _
    rw [hnext]
    rcases le_or_gt R M1 with hle | hgt
    · have hu1 : |(1 - η * g) * u| ≤ (1 + Real.sqrt 2) * M1 := by
        rw [abs_mul]
        have hf : |1 - η * g| ≤ 1 + Real.sqrt 2 :=
          abs_le.mpr ⟨by linarith only [hgb.2.2.1], by linarith only [hgb.1]⟩
        exact mul_le_mul hf (le_trans (le_max_left _ _) hle) (abs_nonneg u) (by positivity)
      have hv1 : |(1 + η * g) * v| ≤ (1 + Real.sqrt 2) * M1 := by
        rw [abs_mul]
        have hf : |1 + η * g| ≤ 1 + Real.sqrt 2 :=
          abs_le.mpr ⟨by linarith only [hgb.1], by linarith only [hgb.2.2.1]⟩
        exact mul_le_mul hf (le_trans (le_max_right _ _) hle) (abs_nonneg v) (by positivity)
      exact (max_le hu1 hv1).trans hM1_le_B
    · have hc_bd : |u| * |v| ≤ c0 := by simpa only [abs_mul] using hc_le t
      have hM1_a : Real.sqrt (4 * ds + c0) + 1 ≤ M1 := le_max_left _ _
      have hM1_b : 2 * Real.sqrt (c0 + 1) ≤ M1 := le_max_right _ _
      have hR2_gt1 : 4 * ds + c0 < R ^ 2 := by
        have h1 : Real.sqrt (4 * ds + c0) < R := by linarith only [hM1_a, hgt]
        calc 4 * ds + c0 = Real.sqrt (4 * ds + c0) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < R ^ 2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
      have hR2_gt2 : 4 * c0 < R ^ 2 := by
        have h1 : 2 * Real.sqrt (c0 + 1) < R := by linarith only [hM1_b, hgt]
        have h2 : (2 * Real.sqrt (c0 + 1)) ^ 2 < R ^ 2 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
        linarith only [h2]
      have hR_pos : 0 < R := lt_of_le_of_lt (by positivity) hgt
      have hsmall : (1 + Real.sqrt 2) * (c0 / R) ≤ R := by
        have h1 : c0 / R ≤ R / 4 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num)]; linarith only [hR2_gt2]
        have h2 : (1 + Real.sqrt 2) * (c0 / R) ≤ (1 + Real.sqrt 2) * (R / 4) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : (1 + Real.sqrt 2) * (R / 4) ≤ R := by
          have := mul_le_mul_of_nonneg_right (show 1 + Real.sqrt 2 ≤ 4 by linarith only [hs2.2.1])
            (show 0 ≤ R / 4 by positivity)
          linarith only [this]
        linarith only [h2, h3]
      rcases lt_or_ge ds d with hd_gt | hd_le
      · have hg_pos : 0 < g := by
          dsimp only [g]; dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]
          exact sub_pos.mpr (selSigmoid_strictMono_m52 hd_gt)
        have hvu : |v| < |u| := by
          have hsq : v ^ 2 < u ^ 2 := by dsimp only [d] at hd_gt; linarith only [hd_gt, hds_pos]
          rw [← sq_abs u, ← sq_abs v] at hsq
          nlinarith only [hsq, abs_nonneg u, abs_nonneg v]
        have hRu : R = |u| := max_eq_left hvu.le
        have hu1 : |(1 - η * g) * u| ≤ R := by
          rw [abs_mul, hRu]
          exact (mul_le_mul_of_nonneg_right
            (abs_one_sub_le_one_of_pos_lt_sqrt2 (mul_pos hη0 hg_pos).le hgb.2.2.1).1
            (abs_nonneg u)).trans_eq (one_mul _)
        have hv1 : |(1 + η * g) * v| ≤ R := by
          rw [abs_mul]
          have hv_le : |v| ≤ c0 / R := (le_div_iff₀ hR_pos).mpr (by rw [mul_comm, hRu]; exact hc_bd)
          have hf : |1 + η * g| ≤ 1 + Real.sqrt 2 :=
            abs_le.mpr ⟨by linarith only [hgb.1], by linarith only [hgb.2.2.1]⟩
          exact (mul_le_mul hf hv_le (abs_nonneg v) (by positivity)).trans hsmall
        exact (max_le hu1 hv1).trans ht
      · rcases lt_or_ge d 0 with hd_neg | hd_nn
        · have hg_neg : g < 0 := by
            dsimp only [g]; dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]
            exact sub_neg.mpr (selSigmoid_strictMono_m52 (lt_trans hd_neg hds_pos))
          have huv : |u| < |v| := by
            have hsq : u ^ 2 < v ^ 2 := by dsimp only [d] at hd_neg; linarith only [hd_neg]
            rw [← sq_abs u, ← sq_abs v] at hsq
            nlinarith only [hsq, abs_nonneg u, abs_nonneg v]
          have hRv : R = |v| := max_eq_right huv.le
          have hv1 : |(1 + η * g) * v| ≤ R := by
            rw [abs_mul, hRv]
            exact (mul_le_mul_of_nonneg_right
              (abs_one_add_le_one_of_neg_gt hgb.1 (mul_neg_of_pos_of_neg hη0 hg_neg).le).1
              (abs_nonneg v)).trans_eq (one_mul _)
          have hu1 : |(1 - η * g) * u| ≤ R := by
            rw [abs_mul]
            have hu_le : |u| ≤ c0 / R := (le_div_iff₀ hR_pos).mpr (by rw [hRv]; exact hc_bd)
            have hf : |1 - η * g| ≤ 1 + Real.sqrt 2 :=
              abs_le.mpr ⟨by linarith only [hgb.2.2.1], by linarith only [hgb.1]⟩
            exact (mul_le_mul hf hu_le (abs_nonneg u) (by positivity)).trans hsmall
          exact (max_le hu1 hv1).trans ht
        · -- Impossible: 0 <= d <= ds implies R^2 <= 4 ds + c0
          exfalso
          have hvu : |v| ≤ |u| := by
            have hsq : v ^ 2 ≤ u ^ 2 := by dsimp only [d] at hd_nn; linarith only [hd_nn]
            rw [← sq_abs u, ← sq_abs v] at hsq
            nlinarith only [hsq, abs_nonneg u, abs_nonneg v]
          have hRu : R = |u| := max_eq_left hvu
          have hv2_le : v ^ 2 ≤ c0 := by
            calc v ^ 2 = |v| * |v| := by rw [← sq, sq_abs]
              _ ≤ |u| * |v| := mul_le_mul_of_nonneg_right hvu (abs_nonneg v)
              _ ≤ c0 := hc_bd
          have hR2_le : R ^ 2 ≤ 4 * ds + c0 := by
            rw [hRu, sq_abs]; dsimp only [d] at hd_le; linarith only [hd_le, hv2_le]
          linarith only [hR2_gt1, hR2_le]
  intro t
  induction t with
  | zero => exact le_max_left _ _
  | succ k ih => exact hstep k ih

/-- **Near-Balanced Monotone Convergence Step Lemma (`0 ≤ d < log (p / r)`, `v² ≤ 1 / 25`)**:
For ALL `0 < r < p`, ALL `0 < η ≤ √2 / π`, ALL `0 ≤ d < log (p / r)`, and ALL `v` with `v² ≤ 1 / 25`,
the updated logit `d' = (1 - η g)² d - η g v²` satisfies `d ≤ d' < log (p / r)`, with strict
increase `d < d'` whenever `0 < d ∨ v ≠ 0`. -/
theorem factoredDup_balanced_mono_lt {p r η d v : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (hd0 : 0 ≤ d) (hd_lt : d < Real.log (p / r)) (hv2 : v ^ 2 ≤ 1 / 25) :
    let g := selSigmoid d - p / (p + r)
    let d' := (1 - η * g) ^ 2 * d - η * g * v ^ 2
    d ≤ d' ∧ (0 < d ∨ v ≠ 0 → d < d') ∧ d' < Real.log (p / r) := by
  intro g d'
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  set π := p / (p + r)
  set ds := Real.log (p / r)
  have hπ0 : 0 < π := div_pos hp hpr
  have hds_pos : 0 < ds := lt_of_le_of_lt hd0 hd_lt
  set γ := -(η * g)
  have hg_neg : g < 0 := by
    dsimp only [g]; rw [← selSigmoid_at_log_m52 hp hr]
    exact sub_neg.mpr (selSigmoid_strictMono_m52 hd_lt)
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith only [mul_neg_of_pos_of_neg hη0 hg_neg]
  have hd'_eq : d' = (1 + γ) ^ 2 * d + γ * v ^ 2 := by dsimp only [d', γ]; ring
  have hge : d ≤ d' := by
    rw [hd'_eq]
    have h1 : d ≤ (1 + γ) ^ 2 * d := by
      have : 1 ≤ (1 + γ) ^ 2 := by nlinarith only [hγ_pos]
      exact (one_mul d).symm.trans_le (mul_le_mul_of_nonneg_right this hd0)
    have h2 : 0 ≤ γ * v ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg v)
    linarith only [h1, h2]
  have hgt : 0 < d ∨ v ≠ 0 → d < d' := fun hor => by
    rw [hd'_eq]
    rcases hor with hdp | hvne
    · have h1 : d < (1 + γ) ^ 2 * d := by
        have : 1 < (1 + γ) ^ 2 := by nlinarith only [hγ_pos]
        exact (one_mul d).symm.trans_lt (mul_lt_mul_of_pos_right this hdp)
      linarith only [h1, mul_nonneg hγ_pos.le (sq_nonneg v)]
    · have h1 : d ≤ (1 + γ) ^ 2 * d := by
        have : 1 ≤ (1 + γ) ^ 2 := by nlinarith only [hγ_pos]
        exact (one_mul d).symm.trans_le (mul_le_mul_of_nonneg_right this hd0)
      linarith only [h1, mul_pos hγ_pos (sq_pos_of_ne_zero hvne)]
  have hγ_eq : γ ≤ Real.sqrt 2 * (1 - Real.exp (d - ds)) / (Real.exp d + 1) := by
    have h1 : γ = η * (π - selSigmoid d) := by dsimp only [γ, g]; ring
    have h2 : η * (π - selSigmoid d) ≤ (Real.sqrt 2 / π) * (π - selSigmoid d) :=
      mul_le_mul_of_nonneg_right hη_hi (by linarith only [hg_neg])
    have h3 : (Real.sqrt 2 / π) * (π - selSigmoid d) = Real.sqrt 2 * (1 - selSigmoid d / π) := by
      field_simp [hπ0.ne']
    have h4 : 1 - selSigmoid d / π = (1 - Real.exp (d - ds)) / (Real.exp d + 1) := by
      dsimp only [π, ds]; rw [← selSigmoid_at_log_m52 hp hr]; exact one_sub_sigmoid_div_eq d ds
    rw [h1]; exact h2.trans_eq (by rw [h3, h4, mul_div_assoc])
  have hγ_lin : γ ≤ (3 / 4 : ℝ) * (ds - d) := by
    have h1 : 1 - Real.exp (d - ds) ≤ ds - d := by linarith [Real.add_one_le_exp (d - ds)]
    have h2 : (2 : ℝ) ≤ Real.exp d + 1 := by linarith [Real.add_one_le_exp d, hd0]
    have h3 : (1 - Real.exp (d - ds)) / (Real.exp d + 1) ≤ (ds - d) / 2 :=
      (div_le_div_of_nonneg_right h1 (by positivity)).trans
        (div_le_div_of_nonneg_left (by linarith only [hd_lt]) (by norm_num) h2)
    have h4 : Real.sqrt 2 * ((ds - d) / 2) ≤ (3 / 4 : ℝ) * (ds - d) := by
      have hs2 := sqrt2_bounds_m52.2.1
      have := mul_le_mul_of_nonneg_right (show Real.sqrt 2 / 2 ≤ 3 / 4 by linarith only [hs2])
        (show 0 ≤ ds - d by linarith only [hd_lt])
      linarith only [this]
    have h5 : γ ≤ Real.sqrt 2 * ((ds - d) / 2) :=
      hγ_eq.trans ((by rw [mul_div_assoc] : Real.sqrt 2 * (1 - Real.exp (d - ds)) / (Real.exp d + 1) =
        Real.sqrt 2 * ((1 - Real.exp (d - ds)) / (Real.exp d + 1))).trans_le
        (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 2)))
    linarith only [h5, h4]
  set a := Real.sqrt d
  set b := Real.sqrt ds
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg d
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hds_pos
  have ha_lt_b : a < b := Real.sqrt_lt_sqrt hd0 hd_lt
  have ha2 : a ^ 2 = d := Real.sq_sqrt hd0
  have hb2 : b ^ 2 = ds := Real.sq_sqrt hds_pos.le
  have hmagic : γ * a ≤ (19 / 20 : ℝ) * (b - a) := by
    have hdiv : 1 - Real.exp (d - ds) ≤ (b ^ 2 - a ^ 2) / (1 + (b ^ 2 - a ^ 2) / 2) := by
      have h := one_sub_exp_neg_le_div (show 0 ≤ ds - d by linarith only [hd_lt])
      rw [show -(ds - d) = d - ds by ring] at h
      rw [ha2, hb2]; exact h
    have hstep1 : γ * a ≤ Real.sqrt 2 * a * (b - a) * (a + b) /
        ((1 + (b ^ 2 - a ^ 2) / 2) * (Real.exp d + 1)) := by
      have h1 : γ ≤ Real.sqrt 2 * ((b ^ 2 - a ^ 2) / (1 + (b ^ 2 - a ^ 2) / 2)) / (Real.exp d + 1) :=
        hγ_eq.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiv (Real.sqrt_nonneg 2)) (by positivity))
      have h2 := mul_le_mul_of_nonneg_right h1 ha_nn
      refine h2.trans_eq ?_
      have hd1 : 1 + (b ^ 2 - a ^ 2) / 2 ≠ 0 := by linarith only [ha2, hb2, hd_lt]
      have hd2 : Real.exp d + 1 ≠ 0 := by positivity
      field_simp [hd1, hd2]; ring
    have hpoly : Real.sqrt 2 * a * (a + b) ≤
        (19 / 20 : ℝ) * (Real.exp d + 1) * (1 + (b ^ 2 - a ^ 2) / 2) := by
      have hexp2 : 1 + d + d ^ 2 / 2 ≤ Real.exp d := by
        have h := Real.sum_le_exp_of_nonneg hd0 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_succ, Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
        norm_num at h; linarith only [h]
      set A := (19 / 20 : ℝ) * (Real.exp d + 1) / 2
      have hA_pos : 0 < A := by positivity
      have h2A_ge1 : Real.sqrt 2 ≤ 2 * A := by
        have hs2 := sqrt2_bounds_m52.2.1
        have h1 : (3 / 2 : ℝ) ≤ 2 * A := by dsimp only [A]; linarith only [hexp2, hd0, sq_nonneg d]
        linarith only [hs2, h1]
      have h2A_ge2 : 2 * Real.sqrt 2 * d ≤ 2 * A := by
        have hs2 := sqrt2_bounds_m52.2.2
        have hq : (283 / 100 : ℝ) * d ≤ (19 / 20 : ℝ) * (2 + d + d ^ 2 / 2) := by
          have hsq : (19 / 20 : ℝ) * (2 + d + d ^ 2 / 2) - (283 / 100 : ℝ) * d =
              (19 / 40 : ℝ) * (d - 188 / 95) ^ 2 + 189 / 4750 := by ring
          linarith only [hsq, sq_nonneg (d - 188 / 95)]
        have h1 : 2 * Real.sqrt 2 * d ≤ (283 / 100 : ℝ) * d :=
          mul_le_mul_of_nonneg_right hs2.le hd0
        dsimp only [A]; linarith only [h1, hq, hexp2]
      have hid : (19 / 20 : ℝ) * (Real.exp d + 1) * (1 + (b ^ 2 - a ^ 2) / 2) -
          Real.sqrt 2 * a * (a + b) =
          A * (b - a) ^ 2 + (2 * A - Real.sqrt 2) * a * (b - a) + (2 * A - 2 * Real.sqrt 2 * d) := by
        have hda : 2 * Real.sqrt 2 * d = 2 * Real.sqrt 2 * a ^ 2 := by rw [ha2]
        rw [hda]; dsimp only [A]; ring
      have ht1 : 0 ≤ A * (b - a) ^ 2 := by positivity
      have ht2 : 0 ≤ (2 * A - Real.sqrt 2) * a * (b - a) :=
        mul_nonneg (mul_nonneg (by linarith only [h2A_ge1]) ha_nn) (by linarith only [ha_lt_b])
      linarith only [hid, ht1, ht2, h2A_ge2]
    have hstep2 : Real.sqrt 2 * a * (b - a) * (a + b) /
        ((1 + (b ^ 2 - a ^ 2) / 2) * (Real.exp d + 1)) ≤ (19 / 20 : ℝ) * (b - a) := by
      have hden_pos : 0 < (1 + (b ^ 2 - a ^ 2) / 2) * (Real.exp d + 1) := by
        have h1 : 0 < 1 + (b ^ 2 - a ^ 2) / 2 := by linarith only [ha2, hb2, hd_lt]
        positivity
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right hpoly (show 0 ≤ b - a by linarith only [ha_lt_b])
      linarith only [hmul, show Real.sqrt 2 * a * (a + b) * (b - a) =
        Real.sqrt 2 * a * (b - a) * (a + b) by ring,
        show (19 / 20 : ℝ) * (Real.exp d + 1) * (1 + (b ^ 2 - a ^ 2) / 2) * (b - a) =
        (19 / 20 : ℝ) * (b - a) * ((1 + (b ^ 2 - a ^ 2) / 2) * (Real.exp d + 1)) by ring]
    exact hstep1.trans hstep2
  have hterm1 : (1 + γ) ^ 2 * d ≤ ds - (1 / 20 : ℝ) * (ds - d) := by
    have hlin : (1 + γ) * a ≤ (19 / 20 : ℝ) * b + (1 / 20 : ℝ) * a := by linarith only [hmagic]
    have hsq := pow_le_pow_left₀ (by positivity) hlin 2
    have hlhs : ((1 + γ) * a) ^ 2 = (1 + γ) ^ 2 * d := by rw [mul_pow, ha2]
    have hconv : ((19 / 20 : ℝ) * b + (1 / 20 : ℝ) * a) ^ 2 =
        (19 / 20 : ℝ) * ds + (1 / 20 : ℝ) * d - (19 / 400 : ℝ) * (b - a) ^ 2 := by
      rw [← hb2, ← ha2]; ring
    linarith only [hsq, hlhs, hconv, sq_nonneg (b - a)]
  have hterm2 : γ * v ^ 2 ≤ (3 / 100 : ℝ) * (ds - d) := by
    have h1 : γ * v ^ 2 ≤ (3 / 4 : ℝ) * (ds - d) * (1 / 25 : ℝ) :=
      mul_le_mul hγ_lin hv2 (sq_nonneg v) (by linarith only [hd_lt])
    linarith only [h1]
  refine ⟨hge, hgt, ?_⟩
  rw [hd'_eq]; linarith only [hterm1, hterm2, hd_lt]

/-! ### 2. Positive-Imbalance Self-Balancing Convergence & Complete Global Dichotomy -/

private lemma eventually_const_sign_of_tendsto_zero {p r η : ℝ} {st₀ : ℝ × ℝ}
    (hη_g : Tendsto (fun t : ℕ =>
      η * (selSigmoid ((((factoredUVStep p r η)^[t] (toUV st₀)).1 ^ 2 -
        ((factoredUVStep p r η)^[t] (toUV st₀)).2 ^ 2) / 4) - p / (p + r))) atTop (𝓝 0))
    {uL vL : ℝ}
    (hu_abs : Tendsto (fun t : ℕ => |((factoredUVStep p r η)^[t] (toUV st₀)).1|) atTop (𝓝 uL))
    (hv_abs : Tendsto (fun t : ℕ => |((factoredUVStep p r η)^[t] (toUV st₀)).2|) atTop (𝓝 vL)) :
    ∃ stInf : ℝ × ℝ,
      Tendsto (fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀) atTop (𝓝 stInf) := by
  set uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
  have hT : ∃ T : ℕ, ∀ t ≥ T,
      |η * (selSigmoid (((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4) - p / (p + r))| < 1 / 2 := by
    have h := (Metric.tendsto_atTop.mp hη_g) (1 / 2) (by norm_num)
    obtain ⟨T, hT⟩ := h
    exact ⟨T, fun t ht => by simpa [Real.dist_eq] using hT t ht⟩
  obtain ⟨T, hT⟩ := hT
  have hsign : ∀ t : ℕ, ∃ su sv : ℝ,
      (su = 1 ∨ su = -1) ∧ (sv = 1 ∨ sv = -1) ∧
      (∀ k : ℕ, (uv (T + k)).1 = su * |(uv (T + k)).1| ∧ (uv (T + k)).2 = sv * |(uv (T + k)).2|) := by
    intro _
    let su : ℝ := if 0 ≤ (uv T).1 then 1 else -1
    let sv : ℝ := if 0 ≤ (uv T).2 then 1 else -1
    have hsu : su = 1 ∨ su = -1 := by dsimp only [su]; split_ifs <;> simp
    have hsv : sv = 1 ∨ sv = -1 := by dsimp only [sv]; split_ifs <;> simp
    refine ⟨su, sv, hsu, hsv, fun k => ?_⟩
    induction k with
    | zero =>
      rw [Nat.add_zero]
      constructor
      · dsimp only [su]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push_neg at h; rw [neg_one_mul, abs_of_neg h, neg_neg]
      · dsimp only [sv]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · push_neg at h; rw [neg_one_mul, abs_of_neg h, neg_neg]
    | succ m ih =>
      have hg := abs_lt.mp (hT (T + m) (by omega))
      set gm := selSigmoid (((uv (T + m)).1 ^ 2 - (uv (T + m)).2 ^ 2) / 4) - p / (p + r)
      have hfm : 0 < 1 - η * gm := by linarith only [hg.2]
      have hfp : 0 < 1 + η * gm := by linarith only [hg.1]
      have hnext : uv (T + (m + 1)) = factoredUVStep p r η (uv (T + m)) := by
        dsimp only [uv]; rw [show T + (m + 1) = (T + m) + 1 by omega, Function.iterate_succ_apply']
      rw [hnext]; dsimp only [factoredUVStep]
      change (1 - η * gm) * (uv (T + m)).1 = su * |(1 - η * gm) * (uv (T + m)).1| ∧
        (1 + η * gm) * (uv (T + m)).2 = sv * |(1 + η * gm) * (uv (T + m)).2|
      exact ⟨by rw [abs_mul, abs_of_pos hfm, mul_left_comm, ← ih.1],
        by rw [abs_mul, abs_of_pos hfp, mul_left_comm, ← ih.2]⟩
  obtain ⟨su, sv, _, _, hrep⟩ := hsign 0
  have hu_lim : Tendsto (fun t : ℕ => (uv t).1) atTop (𝓝 (su * uL)) := by
    rw [← tendsto_add_atTop_iff_nat T]
    have heq : (fun k => (uv (k + T)).1) = fun k => su * |(uv (k + T)).1| :=
      funext fun k => by rw [Nat.add_comm]; exact (hrep k).1
    rw [heq]
    exact (tendsto_const_nhds.mul ((tendsto_add_atTop_iff_nat T).mpr hu_abs))
  have hv_lim : Tendsto (fun t : ℕ => (uv t).2) atTop (𝓝 (sv * vL)) := by
    rw [← tendsto_add_atTop_iff_nat T]
    have heq : (fun k => (uv (k + T)).2) = fun k => sv * |(uv (k + T)).2| :=
      funext fun k => by rw [Nat.add_comm]; exact (hrep k).2
    rw [heq]
    exact (tendsto_const_nhds.mul ((tendsto_add_atTop_iff_nat T).mpr hv_abs))
  have huv_lim : Tendsto uv atTop (𝓝 (su * uL, sv * vL)) := hu_lim.prodMk_nhds hv_lim
  refine ⟨fromUV (su * uL, sv * vL), ?_⟩
  have hcont : Continuous fromUV :=
    ((continuous_fst.add continuous_snd).div_const 2).prodMk
      ((continuous_fst.sub continuous_snd).div_const 2)
  have h := hcont.continuousAt.tendsto.comp huv_lim
  have heq : (fun t : ℕ => fromUV (uv t)) = fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀ :=
    funext fun t => by dsimp only [uv]; rw [← toUV_iterate, fromUV_toUV]
  rwa [Function.comp_def, heq] at h

/-- **Positive-Imbalance Self-Balancing Convergence (`0 < η ≤ √2 / π`, `lim |c_t| > 0`)**:
Whenever the limiting imbalance `c∞ := lim |α_t² - w_t²|` is strictly positive, the trajectory
self-balances to an exact zero-excess-risk equilibrium `st∞` with `st∞.1 * st∞.2 = log (p / r)`,
`|st∞.1² - st∞.2²| = c∞`, and `dupLogitCE p r (α_t w_t) → binEntropy π`. -/
theorem factoredDup_sqrt2_div_pi_pos_c_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ)
    (hc_pos : 0 < ⨅ t : ℕ, |((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
        ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2|) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    let cInf := ⨅ t : ℕ, |(st t).1 ^ 2 - (st t).2 ^ 2|
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      |stInf.1 ^ 2 - stInf.2 ^ 2| = cInf ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π)) := by
  intro st π cInf
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hπ_lt : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  have hηπ : η * π ≤ Real.sqrt 2 := (le_div_iff₀ hπ0).mp hη_hi
  set uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
  set d := fun t : ℕ => (st t).1 * (st t).2
  set c := fun t : ℕ => |(st t).1 ^ 2 - (st t).2 ^ 2|
  have hB := factoredDup_sqrt2_div_pi_bounded hr hrp hη0 hη_hi st₀
  set B := max (max |(toUV st₀).1| |(toUV st₀).2|)
    ((1 + Real.sqrt 2) * max (Real.sqrt (4 * Real.log (p / r) + |st₀.1 ^ 2 - st₀.2 ^ 2|) + 1)
      (2 * Real.sqrt (|st₀.1 ^ 2 - st₀.2 ^ 2| + 1)))
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd_eq_uv : ∀ t : ℕ, d t = ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 := fun t => by
    have h := (factoredDup_uv_decoupling p r η (st t)).2.1
    rw [toUV_iterate] at h; exact h
  have hc_eq_uv : ∀ t : ℕ, c t = |(uv t).1| * |(uv t).2| := fun t => by
    have h := (factoredDup_uv_decoupling p r η (st t)).2.2.1
    rw [toUV_iterate] at h; dsimp only [c]; rw [h, abs_mul]
  have hd_lb : ∀ t : ℕ, -(B ^ 2 / 4) ≤ d t := fun t => by
    rw [hd_eq_uv]
    have hv : (uv t).2 ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans (hB t)) 2
    linarith only [hv, sq_nonneg (uv t).1]
  have hρ_def : ∃ ρ : ℝ, ρ < Real.sqrt 2 ∧ ∀ t : ℕ, |η * (selSigmoid (d t) - π)| ≤ ρ := by
    let ρ1 := Real.sqrt 2 * (1 - selSigmoid (-(B ^ 2 / 4)) / π)
    let ρ2 := Real.sqrt 2 * (1 - π) / π
    refine ⟨max ρ1 ρ2, max_lt ?_ ?_, fun t => abs_le.mpr ⟨?_, ?_⟩⟩
    · have hs_pos : 0 < selSigmoid (-(B ^ 2 / 4)) := selSigmoid_pos_m52 _
      have hdiv_pos : 0 < selSigmoid (-(B ^ 2 / 4)) / π := div_pos hs_pos hπ0
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have := mul_lt_mul_of_pos_left (show 1 - selSigmoid (-(B ^ 2 / 4)) / π < 1 by linarith only [hdiv_pos]) hs2_pos
      linarith only [this]
    · rw [div_lt_iff₀ hπ0]
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have := mul_lt_mul_of_pos_left (show 1 - π < π by linarith only [hπ_gt]) hs2_pos
      linarith only [this]
    · have hs_mono : selSigmoid (-(B ^ 2 / 4)) ≤ selSigmoid (d t) :=
        selSigmoid_strictMono_m52.monotone (hd_lb t)
      have h1 : η * (π - selSigmoid (d t)) ≤ (Real.sqrt 2 / π) * (π - selSigmoid (-(B ^ 2 / 4))) := by
        have hpos : 0 ≤ π - selSigmoid (-(B ^ 2 / 4)) := by
          have : selSigmoid (-(B ^ 2 / 4)) ≤ 1 / 2 := by
            unfold selSigmoid
            have he : 1 ≤ Real.exp (B ^ 2 / 4) := by linarith [Real.add_one_le_exp (B ^ 2 / 4), sq_nonneg B]
            rw [neg_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [he]
          linarith only [this, hπ_gt]
        rcases le_or_gt (selSigmoid (d t)) π with hle | hgt
        · exact mul_le_mul hη_hi (by linarith only [hs_mono]) (by linarith only [hle]) (by positivity)
        · have : η * (π - selSigmoid (d t)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη0.le (by linarith only [hgt])
          exact this.trans (by positivity)
      have h2 : (Real.sqrt 2 / π) * (π - selSigmoid (-(B ^ 2 / 4))) = ρ1 := by
        dsimp only [ρ1]; field_simp [hπ0.ne']
      linarith only [h1, h2, le_max_left ρ1 ρ2]
    · exact (eta_g_bounds_m52 hr hrp hη0 hη_hi (d t)).2.1.le.trans (le_max_right ρ1 ρ2)
  obtain ⟨ρ, hρ_lt, hρ_bd⟩ := hρ_def
  have hc_anti : Antitone c := antitone_nat_of_succ_le
    (factoredDup_sqrt2_div_pi_imbalance_decay hr hrp hη0 hη_hi st₀).1
  have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
  have hc_lim : Tendsto c atTop (𝓝 cInf) := tendsto_atTop_ciInf hc_anti hc_bdd
  have hc_ge : ∀ t : ℕ, cInf ≤ c t := fun t => ciInf_le hc_bdd t
  have hrat_lim : Tendsto (fun t : ℕ => |1 - (η * (selSigmoid (d t) - π)) ^ 2|) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun t : ℕ => c (t + 1) / c t) atTop (𝓝 (cInf / cInf)) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hc_lim).div hc_lim hc_pos.ne'
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr fun t => ?_
    have hstep : c (t + 1) = |1 - (η * (selSigmoid (d t) - π)) ^ 2| * c t := by
      dsimp only [c, st]; rw [Function.iterate_succ_apply']
      rw [(factoredDup_macro_identities p r η _).2.1, abs_mul]
    rw [hstep, mul_div_cancel_right₀ _ (lt_of_lt_of_le hc_pos (hc_ge t)).ne']
  have hsq_lim : Tendsto (fun t : ℕ => (η * (selSigmoid (d t) - π)) ^ 2) atTop (𝓝 0) := by
    have hgap : 0 < 2 - ρ ^ 2 := by
      have hρ_nn : 0 ≤ ρ := le_trans (abs_nonneg _) (hρ_bd 0)
      have := pow_lt_pow_left₀ hρ_lt hρ_nn (by norm_num : 2 ≠ 0)
      rw [Real.sq_sqrt (by norm_num)] at this; linarith only [this]
    have hprod_lim : Tendsto (fun t : ℕ => 1 - |1 - (η * (selSigmoid (d t) - π)) ^ 2| ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hrat_lim.pow 2)
    refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_)
      (by simpa using hprod_lim.div_const (2 - ρ ^ 2))
    have hxt : (η * (selSigmoid (d t) - π)) ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hρ_bd t) 2
    rw [le_div_iff₀ hgap]
    have hid : 1 - (1 - (η * (selSigmoid (d t) - π)) ^ 2) ^ 2 =
        (η * (selSigmoid (d t) - π)) ^ 2 * (2 - (η * (selSigmoid (d t) - π)) ^ 2) := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_left (by linarith only [hxt]) (sq_nonneg _)
  have hηg_lim : Tendsto (fun t : ℕ => η * (selSigmoid (d t) - π)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim)
    simp only [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq_eq_abs] at h
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using h)
  have hsig_lim : Tendsto (fun t : ℕ => selSigmoid (d t)) atTop (𝓝 (selSigmoid (Real.log (p / r)))) := by
    have hg_lim : Tendsto (fun t : ℕ => selSigmoid (d t) - π) atTop (𝓝 0) := by
      have := hηg_lim.div_const η
      simpa [hη0.ne'] using this
    rw [selSigmoid_at_log_m52 hp hr]
    simpa using hg_lim.add_const π
  have hd_lim : Tendsto d atTop (𝓝 (Real.log (p / r))) :=
    tendsto_delta_of_tendsto_selSigmoid hsig_lim
  have hloss_lim : Tendsto (fun t : ℕ => dupLogitCE p r (d t)) atTop (𝓝 (binEntropy π)) :=
    tendsto_dupLogitCE_of_tendsto hp hr hd_lim
  set ds := Real.log (p / r)
  set SInf := Real.sqrt (4 * ds ^ 2 + cInf ^ 2)
  have hS_lim : Tendsto (fun t : ℕ => Real.sqrt (4 * d t ^ 2 + c t ^ 2)) atTop (𝓝 SInf) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (hd_lim.pow 2)).add (hc_lim.pow 2))
  have hu_abs_sq : ∀ t : ℕ, |(uv t).1| ^ 2 = 2 * d t + Real.sqrt (4 * d t ^ 2 + c t ^ 2) := fun t => by
    have h1 : (uv t).1 ^ 2 - (uv t).2 ^ 2 = 4 * d t := by linarith only [hd_eq_uv t]
    have h2 : (((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2) ^ 2 = 4 * d t ^ 2 + c t ^ 2 := by
      have hpoly : (((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2) ^ 2 =
          (((uv t).1 ^ 2 - (uv t).2 ^ 2) / 2) ^ 2 + (|(uv t).1| * |(uv t).2|) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs]; ring
      rw [hpoly, h1, ← hc_eq_uv t]; ring
    have hsum : ((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2 = Real.sqrt (4 * d t ^ 2 + c t ^ 2) := by
      rw [← h2, Real.sqrt_sq (by positivity)]
    rw [sq_abs]; linarith only [h1, hsum]
  have hv_abs_sq : ∀ t : ℕ, |(uv t).2| ^ 2 = -2 * d t + Real.sqrt (4 * d t ^ 2 + c t ^ 2) := fun t => by
    have h1 : (uv t).1 ^ 2 - (uv t).2 ^ 2 = 4 * d t := by linarith only [hd_eq_uv t]
    have h2 := hu_abs_sq t
    rw [sq_abs] at h2 ⊢; linarith only [h1, h2]
  have hu_abs_lim : Tendsto (fun t : ℕ => |(uv t).1|) atTop (𝓝 (Real.sqrt (2 * ds + SInf))) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ)).mul hd_lim).add hS_lim)
    exact h.congr fun t => by dsimp only [Function.comp_def]; rw [← hu_abs_sq t, Real.sqrt_sq (abs_nonneg _)]
  have hv_abs_lim : Tendsto (fun t : ℕ => |(uv t).2|) atTop (𝓝 (Real.sqrt (-2 * ds + SInf))) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (-2 : ℝ)).mul hd_lim).add hS_lim)
    exact h.congr fun t => by dsimp only [Function.comp_def]; rw [← hv_abs_sq t, Real.sqrt_sq (abs_nonneg _)]
  obtain ⟨stInf, hst_lim⟩ := eventually_const_sign_of_tendsto_zero
    (hηg_lim.congr fun t => by rw [hd_eq_uv t]) hu_abs_lim hv_abs_lim
  have hd_inf : stInf.1 * stInf.2 = ds :=
    tendsto_nhds_unique ((continuous_fst.mul continuous_snd).continuousAt.tendsto.comp hst_lim) hd_lim
  have hc_inf : |stInf.1 ^ 2 - stInf.2 ^ 2| = cInf :=
    tendsto_nhds_unique
      (continuous_abs.continuousAt.tendsto.comp
        (((continuous_fst.pow 2).sub (continuous_snd.pow 2)).continuousAt.tendsto.comp hst_lim))
      hc_lim
  exact ⟨stInf, hd_inf, hc_inf, hst_lim, hd_lim, hloss_lim⟩

/-- **Complete Global Dichotomy for Factored Induction Heads Across ALL `0 < η ≤ √2 / π`**:
For ALL `0 < r < p` (`π = p / (p + r)`), ALL `0 < η ≤ √2 / π`, and ALL `st₀ : ℝ × ℝ`:
- Either `∃ t₀, (toUV st_{t₀}).1 = 0`, in which case `st_t → (0, 0)` with persistent loss
  `dupLogitCE p r (st_t.1 * st_t.2) ≥ dupLogitCE p r 0 > binEntropy π` for all `t ≥ t₀`;
- Or `∀ t, (toUV st_t).1 ≠ 0`, in which case `st_t` converges to an exact zero-excess-risk
  equilibrium `stInf` with `stInf.1 * stInf.2 = log (p / r)` and `dupLogitCE → binEntropy π`. -/
theorem factoredDup_sqrt2_div_pi_global_dichotomy {p r η : ℝ}
    (hr : 0 < r) (hrp : r < p) (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    (∃ t₀ : ℕ, (toUV (st t₀)).1 = 0) ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      binEntropy π < dupLogitCE p r 0 ∨
    (∀ t : ℕ, (toUV (st t)).1 ≠ 0) ∧
      ∃ stInf : ℝ × ℝ,
        stInf.1 * stInf.2 = Real.log (p / r) ∧
        Tendsto st atTop (𝓝 stInf) ∧
        Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
        Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π)) := by
  intro st π
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hπ_lt : π < 1 := (div_lt_one hpr).mpr (by linarith only [hr])
  by_cases hhit : ∃ t₀ : ℕ, (toUV (st t₀)).1 = 0
  · left
    obtain ⟨t₀, ht₀⟩ := hhit
    have hanti0 : (st t₀).1 = -(st t₀).2 := by dsimp only [toUV] at ht₀; linarith only [ht₀]
    have hη_lt2 : η < 2 / π := lt_of_le_of_lt hη_hi
      (div_lt_div_of_pos_right (by linarith only [sqrt2_bounds_m52.2.1]) hπ0)
    have htrap := factoredDup_antibalanced_trap hr hrp hη0 hη_lt2 (st t₀).1
    have hshift : (fun k : ℕ => st (k + t₀)) =
        fun k : ℕ => (factoredDupGDStep p r η)^[k] ((st t₀).1, -(st t₀).1) :=
      funext fun k => by
        dsimp only [st]; rw [Function.iterate_add_apply]
        congr 1; ext
        · rfl
        · linarith only [hanti0]
    have hlim : Tendsto st atTop (𝓝 (0, 0)) := by
      rw [← tendsto_add_atTop_iff_nat t₀, hshift]; exact htrap.2.1
    exact ⟨⟨t₀, ht₀⟩, hlim, htrap.2.2.2⟩
  · right
    push_neg at hhit
    refine ⟨hhit, ?_⟩
    set uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    set d := fun t : ℕ => (st t).1 * (st t).2
    set c := fun t : ℕ => |(st t).1 ^ 2 - (st t).2 ^ 2|
    set ds := Real.log (p / r)
    set xs := 2 * Real.sqrt ds
    have hds_pos : 0 < ds := Real.log_pos ((one_lt_div hr).mpr hrp)
    have hxs_pos : 0 < xs := by positivity
    have hxs_sq : xs ^ 2 = 4 * ds := by dsimp only [xs]; rw [mul_pow, Real.sq_sqrt hds_pos.le]; ring
    have hd_eq_uv : ∀ t : ℕ, d t = ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 := fun t => by
      have h := (factoredDup_uv_decoupling p r η (st t)).2.1
      rw [toUV_iterate] at h; exact h
    have hc_eq_uv : ∀ t : ℕ, c t = |(uv t).1| * |(uv t).2| := fun t => by
      have h := (factoredDup_uv_decoupling p r η (st t)).2.2.1
      rw [toUV_iterate] at h; dsimp only [c]; rw [h, abs_mul]
    have hu_ne : ∀ t : ℕ, (uv t).1 ≠ 0 := fun t => by
      have := hhit t; dsimp only [uv]; rwa [← toUV_iterate]
    have hc_anti : Antitone c := antitone_nat_of_succ_le
      (factoredDup_sqrt2_div_pi_imbalance_decay hr hrp hη0 hη_hi st₀).1
    have hc_bdd : BddBelow (Set.range c) := ⟨0, by rintro _ ⟨t, rfl⟩; exact abs_nonneg _⟩
    set cInf := ⨅ t : ℕ, c t
    have hcInf_nn : 0 ≤ cInf := le_ciInf fun t => abs_nonneg _
    rcases lt_or_eq_of_le hcInf_nn with hc_pos | hc_zero
    · obtain ⟨stInf, hd_inf, _, hst_lim, hd_lim, hloss_lim⟩ :=
        factoredDup_sqrt2_div_pi_pos_c_conv hr hrp hη0 hη_hi st₀ hc_pos
      exact ⟨stInf, hd_inf, hst_lim, hd_lim, hloss_lim⟩
    · have hc_lim : Tendsto c atTop (𝓝 0) := by
        have h := tendsto_atTop_ciInf hc_anti hc_bdd
        change Tendsto c atTop (𝓝 cInf) at h
        rwa [← hc_zero] at h
      have hB := factoredDup_sqrt2_div_pi_bounded hr hrp hη0 hη_hi st₀
      set ε := min (1 / 5 : ℝ) (xs / 4)
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_sq : ε ^ 2 ≤ 1 / 25 := by
        calc ε ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := pow_le_pow_left₀ hε_pos.le (min_le_left _ _) 2
          _ = 1 / 25 := by norm_num
      have hε_xs : (1 + Real.sqrt 2) * ε < xs := by
        have h1 : ε ≤ xs / 4 := min_le_right _ _
        have hs2 := sqrt2_bounds_m52.2.1
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 + Real.sqrt 2)
        have h2 : (1 + Real.sqrt 2) * (xs / 4) < xs := by
          have := mul_lt_mul_of_pos_right (show 1 + Real.sqrt 2 < 4 by linarith only [hs2])
            (show 0 < xs / 4 by positivity)
          linarith only [this]
        linarith only [this, h2]
      have hfinish_balanced : Tendsto d atTop (𝓝 ds) →
          ∃ stInf : ℝ × ℝ,
            stInf.1 * stInf.2 = ds ∧
            Tendsto st atTop (𝓝 stInf) ∧
            Tendsto d atTop (𝓝 ds) ∧
            Tendsto (fun t : ℕ => dupLogitCE p r (d t)) atTop (𝓝 (binEntropy π)) := fun hd_lim => by
        have hloss_lim := tendsto_dupLogitCE_of_tendsto hp hr hd_lim
        have hηg_lim : Tendsto (fun t : ℕ =>
            η * (selSigmoid (((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4) - π)) atTop (𝓝 0) := by
          have h : Tendsto (fun t : ℕ => η * (selSigmoid (d t) - π)) atTop (𝓝 (η * (selSigmoid ds - π))) :=
            tendsto_const_nhds.mul ((continuous_selSigmoid_m52.continuousAt.tendsto.comp hd_lim).sub tendsto_const_nhds)
          rw [selSigmoid_at_log_m52 hp hr, sub_self, mul_zero] at h
          exact h.congr fun t => by rw [← hd_eq_uv t]
        have hS_lim : Tendsto (fun t : ℕ => Real.sqrt (4 * d t ^ 2 + c t ^ 2)) atTop (𝓝 (2 * ds)) := by
          have h : Tendsto (fun t : ℕ => Real.sqrt (4 * d t ^ 2 + c t ^ 2)) atTop (𝓝 (Real.sqrt (4 * ds ^ 2 + 0 ^ 2))) :=
            Real.continuous_sqrt.continuousAt.tendsto.comp
              (((tendsto_const_nhds (x := (4 : ℝ))).mul (hd_lim.pow 2)).add (hc_lim.pow 2))
          rw [show 4 * ds ^ 2 + 0 ^ 2 = (2 * ds) ^ 2 by ring, Real.sqrt_sq (by linarith only [hds_pos] : 0 ≤ 2 * ds)] at h
          exact h
        have hu_abs_sq : ∀ t : ℕ, |(uv t).1| ^ 2 = 2 * d t + Real.sqrt (4 * d t ^ 2 + c t ^ 2) := fun t => by
          have h1 : (uv t).1 ^ 2 - (uv t).2 ^ 2 = 4 * d t := by linarith only [hd_eq_uv t]
          have h2 : (((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2) ^ 2 = 4 * d t ^ 2 + c t ^ 2 := by
            have hp : (((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2) ^ 2 =
                (((uv t).1 ^ 2 - (uv t).2 ^ 2) / 2) ^ 2 + (|(uv t).1| * |(uv t).2|) ^ 2 := by
              rw [mul_pow, sq_abs, sq_abs]; ring
            rw [hp, h1, ← hc_eq_uv t]; ring
          have hsum : ((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2 = Real.sqrt (4 * d t ^ 2 + c t ^ 2) := by
            rw [← h2, Real.sqrt_sq (by positivity)]
          rw [sq_abs]; linarith only [h1, hsum]
        have hv_abs_sq : ∀ t : ℕ, |(uv t).2| ^ 2 = -2 * d t + Real.sqrt (4 * d t ^ 2 + c t ^ 2) := fun t => by
          have h1 : (uv t).1 ^ 2 - (uv t).2 ^ 2 = 4 * d t := by linarith only [hd_eq_uv t]
          have h2 := hu_abs_sq t
          rw [sq_abs] at h2 ⊢; linarith only [h1, h2]
        have hu_abs_lim : Tendsto (fun t : ℕ => |(uv t).1|) atTop (𝓝 xs) := by
          have h := Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := (2 : ℝ)).mul hd_lim).add hS_lim)
          have hval : Real.sqrt (2 * ds + 2 * ds) = xs := by
            rw [show 2 * ds + 2 * ds = 4 * ds by ring, ← hxs_sq, Real.sqrt_sq hxs_pos.le]
          rw [hval] at h
          exact h.congr fun t => by dsimp only [Function.comp_def]; rw [← hu_abs_sq t, Real.sqrt_sq (abs_nonneg _)]
        have hv_abs_lim : Tendsto (fun t : ℕ => |(uv t).2|) atTop (𝓝 0) := by
          have h := Real.continuous_sqrt.continuousAt.tendsto.comp
            ((tendsto_const_nhds (x := (-2 : ℝ)).mul hd_lim).add hS_lim)
          simp only [show -2 * ds + 2 * ds = 0 by ring, Real.sqrt_zero] at h
          exact h.congr fun t => by dsimp only [Function.comp_def]; rw [← hv_abs_sq t, Real.sqrt_sq (abs_nonneg _)]
        obtain ⟨stInf, hst_lim⟩ := eventually_const_sign_of_tendsto_zero hηg_lim hu_abs_lim hv_abs_lim
        have hd_inf : stInf.1 * stInf.2 = ds :=
          tendsto_nhds_unique ((continuous_fst.mul continuous_snd).continuousAt.tendsto.comp hst_lim) hd_lim
        exact ⟨stInf, hd_inf, hst_lim, hd_lim, hloss_lim⟩
      have htrap_conv : ∀ t₀ : ℕ, d t₀ < ds → |(uv t₀).2| ≤ ε → Tendsto d atTop (𝓝 ds) := by
        intro t₀ hd₀ hv₀
        have hinv : ∀ k : ℕ, d (t₀ + k) < ds ∧ |(uv (t₀ + k)).2| ≤ ε := fun k => by
          induction k with
          | zero => exact ⟨by simpa using hd₀, by simpa using hv₀⟩
          | succ m ih =>
            set t := t₀ + m
            have hnext : uv (t + 1) = factoredUVStep p r η (uv t) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            have hg_neg : selSigmoid (d t) - π < 0 := by
              dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]
              exact sub_neg.mpr (selSigmoid_strictMono_m52 ih.1)
            have hgb := eta_g_bounds_m52 hr hrp hη0 hη_hi (d t)
            have hv1 : |(uv (t + 1)).2| ≤ |(uv t).2| := by
              rw [hnext]; dsimp only [factoredUVStep]; rw [← hd_eq_uv t, abs_mul]
              exact (mul_le_mul_of_nonneg_right
                (abs_one_add_le_one_of_neg_gt hgb.1 (mul_neg_of_pos_of_neg hη0 hg_neg).le).1
                (abs_nonneg _)).trans_eq (one_mul _)
            have hd1 : d (t + 1) < ds := by
              rcases le_or_gt 0 (d t) with hnn | hneg
              · have hstep_id : d (t + 1) =
                    (1 - η * (selSigmoid (d t) - π)) ^ 2 * d t -
                      η * (selSigmoid (d t) - π) * (uv t).2 ^ 2 := by
                  rw [hd_eq_uv (t + 1), hnext, hd_eq_uv t]
                  exact uv_step_delta_id p r η (uv t).1 (uv t).2
                rw [hstep_id]
                have hv2 : (uv t).2 ^ 2 ≤ 1 / 25 := by
                  rw [← sq_abs]
                  exact (pow_le_pow_left₀ (abs_nonneg _) ih.2 2).trans hε_sq
                exact (factoredDup_balanced_mono_lt hr hrp hη0 hη_hi hnn ih.1 hv2).2.2
              · have hu_lt_v : |(uv t).1| < |(uv t).2| := by
                  have hsq : (uv t).1 ^ 2 < (uv t).2 ^ 2 := by rw [hd_eq_uv] at hneg; linarith only [hneg]
                  rw [← sq_abs (uv t).1, ← sq_abs (uv t).2] at hsq
                  nlinarith only [hsq, abs_nonneg (uv t).1, abs_nonneg (uv t).2]
                have hu1 : |(uv (t + 1)).1| < xs := by
                  rw [hnext]; dsimp only [factoredUVStep]; rw [← hd_eq_uv t, abs_mul]
                  have hf : |1 - η * (selSigmoid (d t) - π)| ≤ 1 + Real.sqrt 2 :=
                    abs_le.mpr ⟨by linarith only [hgb.2.2.1], by linarith only [hgb.1]⟩
                  calc |1 - η * (selSigmoid (d t) - π)| * |(uv t).1|
                      ≤ (1 + Real.sqrt 2) * ε :=
                        mul_le_mul hf (hu_lt_v.le.trans ih.2) (abs_nonneg _) (by positivity)
                    _ < xs := hε_xs
                have hsq : (uv (t + 1)).1 ^ 2 < 4 * ds := by
                  rw [← sq_abs, ← hxs_sq]
                  exact pow_lt_pow_left₀ hu1 (abs_nonneg _) (by norm_num)
                rw [hd_eq_uv (t + 1)]; linarith only [hsq, sq_nonneg (uv (t + 1)).2]
            rw [show t₀ + (m + 1) = t + 1 by omega]
            exact ⟨hd1, hv1.trans ih.2⟩
        have hreach_nn : ∃ t₁ : ℕ, t₀ ≤ t₁ ∧ 0 ≤ d t₁ := by
          by_contra hall; push_neg at hall
          have hgrowth : ∀ k : ℕ, (1 + η * (π - 1 / 2)) ^ k * |(uv t₀).1| ≤ |(uv (t₀ + k)).1| := fun k => by
            induction k with
            | zero => simp
            | succ m ih =>
              have hdn : d (t₀ + m) < 0 := hall (t₀ + m) (by omega)
              have hs_le : selSigmoid (d (t₀ + m)) ≤ 1 / 2 := by
                have h0 : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
                rw [← h0]; exact selSigmoid_strictMono_m52.monotone hdn.le
              have hf : 1 + η * (π - 1 / 2) ≤ 1 - η * (selSigmoid (d (t₀ + m)) - π) := by
                linarith only [mul_le_mul_of_nonneg_left (show π - 1 / 2 ≤ -(selSigmoid (d (t₀ + m)) - π) by linarith only [hs_le]) hη0.le]
              have hnext : uv (t₀ + m + 1) = factoredUVStep p r η (uv (t₀ + m)) := by
                dsimp only [uv]; rw [Function.iterate_succ_apply']
              have hf_nn : 0 ≤ 1 + η * (π - 1 / 2) := by
                linarith only [mul_pos hη0 (show 0 < π - 1 / 2 by linarith only [hπ_gt])]
              have habs : (1 + η * (π - 1 / 2)) * |(uv (t₀ + m)).1| ≤ |(uv (t₀ + (m + 1))).1| := by
                rw [show t₀ + (m + 1) = t₀ + m + 1 by omega, hnext]; dsimp only [factoredUVStep]
                rw [← hd_eq_uv (t₀ + m), abs_mul]
                change (1 + η * (π - 1 / 2)) * |(uv (t₀ + m)).1| ≤
                  |1 - η * (selSigmoid (d (t₀ + m)) - π)| * |(uv (t₀ + m)).1|
                exact mul_le_mul_of_nonneg_right (hf.trans (le_abs_self _)) (abs_nonneg _)
              calc (1 + η * (π - 1 / 2)) ^ (m + 1) * |(uv t₀).1|
                  = (1 + η * (π - 1 / 2)) * ((1 + η * (π - 1 / 2)) ^ m * |(uv t₀).1|) := by rw [pow_succ']; ring
                _ ≤ (1 + η * (π - 1 / 2)) * |(uv (t₀ + m)).1| :=
                    mul_le_mul_of_nonneg_left ih hf_nn
                _ ≤ |(uv (t₀ + (m + 1))).1| := habs
          have htop : Tendsto (fun k : ℕ => (1 + η * (π - 1 / 2)) ^ k * |(uv t₀).1|) atTop atTop :=
            (tendsto_pow_atTop_atTop_of_one_lt (by linarith only [mul_pos hη0 (show 0 < π - 1 / 2 by linarith only [hπ_gt])])).atTop_mul_const (abs_pos.mpr (hu_ne t₀))
          obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop (ε + 1)).exists
          have hdn : d (t₀ + k) < 0 := hall (t₀ + k) (by omega)
          have hlt_v : |(uv (t₀ + k)).1| < |(uv (t₀ + k)).2| := by
            have hsq : (uv (t₀ + k)).1 ^ 2 < (uv (t₀ + k)).2 ^ 2 := by rw [hd_eq_uv] at hdn; linarith only [hdn]
            rw [← sq_abs (uv (t₀ + k)).1, ← sq_abs (uv (t₀ + k)).2] at hsq
            nlinarith only [hsq, abs_nonneg (uv (t₀ + k)).1, abs_nonneg (uv (t₀ + k)).2]
          linarith only [hk, hgrowth k, hlt_v, (hinv k).2]
        obtain ⟨t₁, ht₁_ge, ht₁_nn⟩ := hreach_nn
        have hv2_of : ∀ k : ℕ, (uv (t₁ + k)).2 ^ 2 ≤ 1 / 25 := fun k => by
          have hk : t₀ + (t₁ - t₀ + k) = t₁ + k := by omega
          have h := (hinv (t₁ - t₀ + k)).2; rw [hk] at h
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans hε_sq
        have hmono_d : ∀ k : ℕ, 0 ≤ d (t₁ + k) ∧ d (t₁ + k) ≤ d (t₁ + k + 1) ∧ d (t₁ + k) < ds := fun k => by
          induction k with
          | zero =>
            have hlt0 : d t₁ < ds := by
              have hk : t₀ + (t₁ - t₀) = t₁ := by omega
              have := (hinv (t₁ - t₀)).1; rwa [hk] at this
            have hnext : uv (t₁ + 1) = factoredUVStep p r η (uv t₁) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            have hstep_id : d (t₁ + 1) =
                (1 - η * (selSigmoid (d t₁) - π)) ^ 2 * d t₁ -
                  η * (selSigmoid (d t₁) - π) * (uv t₁).2 ^ 2 := by
              rw [hd_eq_uv (t₁ + 1), hnext, hd_eq_uv t₁]
              exact uv_step_delta_id p r η (uv t₁).1 (uv t₁).2
            have hv0 : (uv t₁).2 ^ 2 ≤ 1 / 25 := by simpa using hv2_of 0
            exact ⟨by simpa using ht₁_nn, by simpa [hstep_id] using (factoredDup_balanced_mono_lt hr hrp hη0 hη_hi ht₁_nn hlt0 hv0).1, by simpa using hlt0⟩
          | succ m ih =>
            have hlt_m1 : d (t₁ + (m + 1)) < ds := by
              have hk : t₀ + (t₁ - t₀ + (m + 1)) = t₁ + (m + 1) := by omega
              have := (hinv (t₁ - t₀ + (m + 1))).1; rwa [hk] at this
            have hnn_m1 : 0 ≤ d (t₁ + (m + 1)) := by
              rw [show t₁ + (m + 1) = t₁ + m + 1 by omega]; exact ih.1.trans ih.2.1
            have hnext : uv (t₁ + (m + 1) + 1) = factoredUVStep p r η (uv (t₁ + (m + 1))) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            have hstep_id : d (t₁ + (m + 1) + 1) =
                (1 - η * (selSigmoid (d (t₁ + (m + 1))) - π)) ^ 2 * d (t₁ + (m + 1)) -
                  η * (selSigmoid (d (t₁ + (m + 1))) - π) * (uv (t₁ + (m + 1))).2 ^ 2 := by
              rw [hd_eq_uv _, hnext, hd_eq_uv _]
              exact uv_step_delta_id p r η (uv (t₁ + (m + 1))).1 (uv (t₁ + (m + 1))).2
            exact ⟨hnn_m1,
              by rw [hstep_id]; exact (factoredDup_balanced_mono_lt hr hrp hη0 hη_hi hnn_m1 hlt_m1 (hv2_of (m + 1))).1,
              hlt_m1⟩
        have hd_mono_fun : Monotone (fun k : ℕ => d (t₁ + k)) :=
          monotone_nat_of_le_succ fun k => by rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]; exact (hmono_d k).2.1
        have hd_bdd : BddAbove (Set.range (fun k : ℕ => d (t₁ + k))) :=
          ⟨ds, by rintro _ ⟨k, rfl⟩; exact (hmono_d k).2.2.le⟩
        set L := ⨆ k : ℕ, d (t₁ + k)
        have hL_lim : Tendsto (fun k : ℕ => d (t₁ + k)) atTop (𝓝 L) :=
          tendsto_atTop_ciSup hd_mono_fun hd_bdd
        have hL_le : L ≤ ds := ciSup_le fun k => (hmono_d k).2.2.le
        have hL_pos : 0 < L := by
          have h0 : d t₁ < d (t₁ + 1) := by
            have hlt0 : d t₁ < ds := by simpa using (hmono_d 0).2.2
            have hv0 : (uv t₁).2 ^ 2 ≤ 1 / 25 := by simpa using hv2_of 0
            have hnext : uv (t₁ + 1) = factoredUVStep p r η (uv t₁) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            have hstep_id : d (t₁ + 1) =
                (1 - η * (selSigmoid (d t₁) - π)) ^ 2 * d t₁ -
                  η * (selSigmoid (d t₁) - π) * (uv t₁).2 ^ 2 := by
              rw [hd_eq_uv (t₁ + 1), hnext, hd_eq_uv t₁]
              exact uv_step_delta_id p r η (uv t₁).1 (uv t₁).2
            rw [hstep_id]
            refine (factoredDup_balanced_mono_lt hr hrp hη0 hη_hi ht₁_nn hlt0 hv0).2.1 ?_
            rcases eq_or_lt_of_le ht₁_nn with hd_z | hd_p
            · right; intro hvz
              have hsq := hd_eq_uv t₁; rw [← hd_z, hvz] at hsq
              have hu0 : (uv t₁).1 = 0 := by nlinarith only [hsq]
              exact hu_ne t₁ hu0
            · left; exact hd_p
          exact lt_of_le_of_lt ht₁_nn (lt_of_lt_of_le h0 (le_ciSup hd_bdd 1))
        have hv_anti_fun : Antitone (fun k : ℕ => |(uv (t₁ + k)).2|) :=
          antitone_nat_of_succ_le fun k => by
            have hnext : uv (t₁ + k + 1) = factoredUVStep p r η (uv (t₁ + k)) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            have hgb := eta_g_bounds_m52 hr hrp hη0 hη_hi (d (t₁ + k))
            have hg_neg : selSigmoid (d (t₁ + k)) - π < 0 := by
              dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]; exact sub_neg.mpr (selSigmoid_strictMono_m52 (hmono_d k).2.2)
            rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, hnext]
            dsimp only [factoredUVStep]; rw [← hd_eq_uv (t₁ + k), abs_mul]
            exact (mul_le_mul_of_nonneg_right
              (abs_one_add_le_one_of_neg_gt hgb.1 (mul_neg_of_pos_of_neg hη0 hg_neg).le).1
              (abs_nonneg _)).trans_eq (one_mul _)
        have hv_bdd : BddBelow (Set.range (fun k : ℕ => |(uv (t₁ + k)).2|)) :=
          ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
        set vInf := ⨅ k : ℕ, |(uv (t₁ + k)).2|
        have hv_lim : Tendsto (fun k : ℕ => |(uv (t₁ + k)).2|) atTop (𝓝 vInf) :=
          tendsto_atTop_ciInf hv_anti_fun hv_bdd
        have hv2_lim : Tendsto (fun k : ℕ => (uv (t₁ + k)).2 ^ 2) atTop (𝓝 (vInf ^ 2)) :=
          (hv_lim.pow 2).congr fun k => sq_abs _
        have hfp_eq : L = (1 - η * (selSigmoid L - π)) ^ 2 * L - η * (selSigmoid L - π) * vInf ^ 2 := by
          have hlhs : Tendsto (fun k : ℕ => d (t₁ + (k + 1))) atTop (𝓝 L) :=
            ((tendsto_add_atTop_iff_nat 1).mpr hL_lim).congr fun k => by congr 1
          have hg_lim : Tendsto (fun k : ℕ => selSigmoid (d (t₁ + k)) - π) atTop (𝓝 (selSigmoid L - π)) :=
            (continuous_selSigmoid_m52.sub continuous_const).continuousAt.tendsto.comp hL_lim
          have hrhs : Tendsto (fun k : ℕ =>
              (1 - η * (selSigmoid (d (t₁ + k)) - π)) ^ 2 * d (t₁ + k) -
                η * (selSigmoid (d (t₁ + k)) - π) * (uv (t₁ + k)).2 ^ 2) atTop
              (𝓝 ((1 - η * (selSigmoid L - π)) ^ 2 * L - η * (selSigmoid L - π) * vInf ^ 2)) :=
            (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hg_lim)).pow 2).mul hL_lim).sub
              ((tendsto_const_nhds.mul hg_lim).mul hv2_lim)
          refine tendsto_nhds_unique hlhs (hrhs.congr fun k => ?_)
          have hnext : uv (t₁ + k + 1) = factoredUVStep p r η (uv (t₁ + k)) := by
            dsimp only [uv]; rw [Function.iterate_succ_apply']
          rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, hd_eq_uv (t₁ + k + 1), hnext, hd_eq_uv (t₁ + k)]
          exact (uv_step_delta_id p r η (uv (t₁ + k)).1 (uv (t₁ + k)).2).symm
        have hL_eq : L = ds := by
          by_contra hne
          have hL_lt : L < ds := lt_of_le_of_ne hL_le hne
          have hg_neg : selSigmoid L - π < 0 := by
            dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]; exact sub_neg.mpr (selSigmoid_strictMono_m52 hL_lt)
          have hγ_pos : 0 < -(η * (selSigmoid L - π)) := by linarith only [mul_neg_of_pos_of_neg hη0 hg_neg]
          have hsq_gt : 1 < (1 - η * (selSigmoid L - π)) ^ 2 := by nlinarith only [hγ_pos]
          have h1 : L < (1 - η * (selSigmoid L - π)) ^ 2 * L :=
            (one_mul L).symm.trans_lt (mul_lt_mul_of_pos_right hsq_gt hL_pos)
          have h2 : 0 ≤ -(η * (selSigmoid L - π)) * vInf ^ 2 := mul_nonneg hγ_pos.le (sq_nonneg _)
          linarith only [hfp_eq, h1, h2]
        rw [hL_eq] at hL_lim
        exact (tendsto_add_atTop_iff_nat t₁).mp (hL_lim.congr fun k => by congr 1; omega)
      -- Split into eventually d_t >= ds vs frequently d_t < ds
      by_cases hev : ∃ T' : ℕ, ∀ t ≥ T', ds ≤ d t
      · obtain ⟨T', hT'⟩ := hev
        have hu_anti : Antitone (fun k : ℕ => |(uv (T' + k)).1|) :=
          antitone_nat_of_succ_le fun k => by
            have hge : ds ≤ d (T' + k) := hT' (T' + k) (by omega)
            have hg_nn : 0 ≤ selSigmoid (d (T' + k)) - π := by
              dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]; exact sub_nonneg.mpr (selSigmoid_strictMono_m52.monotone hge)
            have hgb := eta_g_bounds_m52 hr hrp hη0 hη_hi (d (T' + k))
            have hnext : uv (T' + k + 1) = factoredUVStep p r η (uv (T' + k)) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            rw [show T' + (k + 1) = T' + k + 1 by omega, hnext]
            dsimp only [factoredUVStep]; rw [← hd_eq_uv (T' + k), abs_mul]
            exact (mul_le_mul_of_nonneg_right
              (abs_one_sub_le_one_of_pos_lt_sqrt2 (mul_nonneg hη0.le hg_nn) hgb.2.2.1).1
              (abs_nonneg _)).trans_eq (one_mul _)
        have hu_bdd : BddBelow (Set.range (fun k : ℕ => |(uv (T' + k)).1|)) :=
          ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩
        set uInf := ⨅ k : ℕ, |(uv (T' + k)).1|
        have hu_lim : Tendsto (fun k : ℕ => |(uv (T' + k)).1|) atTop (𝓝 uInf) :=
          tendsto_atTop_ciInf hu_anti hu_bdd
        have hu_ge_xs : ∀ k : ℕ, xs ≤ |(uv (T' + k)).1| := fun k => by
          have hge : ds ≤ d (T' + k) := hT' (T' + k) (by omega)
          have hsq : xs ^ 2 ≤ |(uv (T' + k)).1| ^ 2 := by
            rw [hxs_sq, sq_abs]; rw [hd_eq_uv] at hge; linarith only [hge, sq_nonneg (uv (T' + k)).2]
          nlinarith only [hsq, hxs_pos, abs_nonneg (uv (T' + k)).1]
        have huInf_ge : xs ≤ uInf := le_ciInf hu_ge_xs
        have hv_lim : Tendsto (fun k : ℕ => |(uv (T' + k)).2|) atTop (𝓝 0) := by
          refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_)
            (by simpa using (((tendsto_add_atTop_iff_nat T').mpr hc_lim).congr fun k => by rw [Nat.add_comm]).div_const xs)
          have := hc_eq_uv (T' + k)
          rw [le_div_iff₀ hxs_pos]
          calc |(uv (T' + k)).2| * xs ≤ |(uv (T' + k)).2| * |(uv (T' + k)).1| :=
                mul_le_mul_of_nonneg_left (hu_ge_xs k) (abs_nonneg _)
            _ = c (T' + k) := by rw [mul_comm, ← this]
        have hd_lim_T' : Tendsto (fun k : ℕ => d (T' + k)) atTop (𝓝 (uInf ^ 2 / 4)) := by
          have h := ((hu_lim.pow 2).sub (hv_lim.pow 2)).div_const 4
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
          exact h.congr fun k => by rw [hd_eq_uv, sq_abs, sq_abs]
        have hu_fp : uInf = |1 - η * (selSigmoid (uInf ^ 2 / 4) - π)| * uInf := by
          have hlhs : Tendsto (fun k : ℕ => |(uv (T' + (k + 1))).1|) atTop (𝓝 uInf) :=
            ((tendsto_add_atTop_iff_nat 1).mpr hu_lim).congr fun k => by congr 1
          have hg_lim : Tendsto (fun k : ℕ => selSigmoid (d (T' + k)) - π) atTop
              (𝓝 (selSigmoid (uInf ^ 2 / 4) - π)) :=
            (continuous_selSigmoid_m52.sub continuous_const).continuousAt.tendsto.comp hd_lim_T'
          have hrhs : Tendsto (fun k : ℕ => |1 - η * (selSigmoid (d (T' + k)) - π)| * |(uv (T' + k)).1|) atTop
              (𝓝 (|1 - η * (selSigmoid (uInf ^ 2 / 4) - π)| * uInf)) :=
            (continuous_abs.continuousAt.tendsto.comp
              (tendsto_const_nhds.sub (tendsto_const_nhds.mul hg_lim))).mul hu_lim
          refine tendsto_nhds_unique hlhs (hrhs.congr fun k => ?_)
          have hnext : uv (T' + k + 1) = factoredUVStep p r η (uv (T' + k)) := by
            dsimp only [uv]; rw [Function.iterate_succ_apply']
          rw [show T' + (k + 1) = T' + k + 1 by omega, hnext]; dsimp only [factoredUVStep]
          rw [← hd_eq_uv (T' + k), abs_mul]
        have hu_eq : uInf ^ 2 / 4 = ds := by
          have hfac1 : |1 - η * (selSigmoid (uInf ^ 2 / 4) - π)| = 1 := by
            have hu_pos : 0 < uInf := lt_of_lt_of_le hxs_pos huInf_ge
            exact mul_right_cancel₀ hu_pos.ne' (by linarith only [hu_fp])
          have hge_ds : ds ≤ uInf ^ 2 / 4 := by
            have : xs ^ 2 ≤ uInf ^ 2 := pow_le_pow_left₀ hxs_pos.le huInf_ge 2
            linarith only [this, hxs_sq]
          by_contra hne
          have hgt_ds : ds < uInf ^ 2 / 4 := lt_of_le_of_ne hge_ds (Ne.symm hne)
          have hg_pos : 0 < selSigmoid (uInf ^ 2 / 4) - π := by
            dsimp only [π]; rw [← selSigmoid_at_log_m52 hp hr]; exact sub_pos.mpr (selSigmoid_strictMono_m52 hgt_ds)
          have hlt1 := (abs_one_sub_le_one_of_pos_lt_sqrt2 (mul_pos hη0 hg_pos).le
            (eta_g_bounds_m52 hr hrp hη0 hη_hi (uInf ^ 2 / 4)).2.2.1).2 (mul_pos hη0 hg_pos)
          linarith only [hfac1, hlt1]
        rw [hu_eq] at hd_lim_T'
        exact hfinish_balanced ((tendsto_add_atTop_iff_nat T').mp (hd_lim_T'.congr fun k => by congr 1; omega))
      · push_neg at hev
        obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hc_lim) (ε * xs / 4) (by positivity)
        have hc_small : ∀ t ≥ T, c t ≤ ε * xs / 4 := fun t ht => by
          have h := hT t ht; rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h; exact h.le
        by_cases hdrop : ∃ t₁ ≥ T, ds ≤ d t₁ ∧ d (t₁ + 1) < ds
        · obtain ⟨t₁, ht₁_ge, hd_ge, hd_next⟩ := hdrop
          have hu_ge : xs ≤ |(uv t₁).1| := by
            have hsq : xs ^ 2 ≤ |(uv t₁).1| ^ 2 := by
              rw [hxs_sq, sq_abs]; rw [hd_eq_uv] at hd_ge; linarith only [hd_ge, sq_nonneg (uv t₁).2]
            nlinarith only [hsq, hxs_pos, abs_nonneg (uv t₁).1]
          have hv_le : |(uv t₁).2| ≤ ε / 4 := by
            have := hc_eq_uv t₁
            have hc1 : |(uv t₁).1| * |(uv t₁).2| ≤ ε * xs / 4 := this ▸ hc_small t₁ ht₁_ge
            have hxs_v : xs * |(uv t₁).2| ≤ ε * xs / 4 :=
              (mul_le_mul_of_nonneg_right hu_ge (abs_nonneg _)).trans hc1
            linarith only [mul_le_mul_of_nonneg_left (show |(uv t₁).2| * xs ≤ (ε / 4) * xs by linarith only [hxs_v])
              (by positivity : 0 ≤ xs⁻¹), show xs⁻¹ * (|(uv t₁).2| * xs) = |(uv t₁).2| by field_simp [hxs_pos.ne'],
              show xs⁻¹ * ((ε / 4) * xs) = ε / 4 by field_simp [hxs_pos.ne']]
          have hv_next : |(uv (t₁ + 1)).2| ≤ ε := by
            have hnext : uv (t₁ + 1) = factoredUVStep p r η (uv t₁) := by
              dsimp only [uv]; rw [Function.iterate_succ_apply']
            rw [hnext]; dsimp only [factoredUVStep]; rw [← hd_eq_uv t₁, abs_mul]
            have hgb := eta_g_bounds_m52 hr hrp hη0 hη_hi (d t₁)
            have hf : |1 + η * (selSigmoid (d t₁) - π)| ≤ 1 + Real.sqrt 2 :=
              abs_le.mpr ⟨by linarith only [hgb.1], by linarith only [hgb.2.2.1]⟩
            have h1 : |1 + η * (selSigmoid (d t₁) - π)| * |(uv t₁).2| ≤ (1 + Real.sqrt 2) * (ε / 4) :=
              mul_le_mul hf hv_le (abs_nonneg _) (by positivity)
            have h2 : (1 + Real.sqrt 2) * (ε / 4) ≤ ε := by
              have := mul_le_mul_of_nonneg_right (show 1 + Real.sqrt 2 ≤ 4 by linarith only [sqrt2_bounds_m52.2.1])
                (show 0 ≤ ε / 4 by positivity)
              linarith only [this]
            exact h1.trans h2
          exact hfinish_balanced (htrap_conv (t₁ + 1) hd_next hv_next)
        · push_neg at hdrop
          obtain ⟨t₀, ht₀_ge, hd₀_lt⟩ := hev T
          have hall_lt : ∀ k : ℕ, d (t₀ + k) < ds := fun k => by
            by_contra hge; push_neg at hge
            obtain ⟨t₂, ht₂_ge, hd₂_lt⟩ := hev (t₀ + k)
            have hex : ∃ m : ℕ, t₀ + k ≤ m ∧ ds ≤ d m ∧ d (m + 1) < ds := by
              have hstep_ex : ∀ j : ℕ, (∀ i ≤ j, ds ≤ d (t₀ + k + i)) ∨
                  ∃ i < j, ds ≤ d (t₀ + k + i) ∧ d (t₀ + k + i + 1) < ds := fun j => by
                induction j with
                | zero => left; intro i hi; rw [Nat.eq_zero_of_le_zero hi, add_zero]; exact hge
                | succ n ih =>
                  rcases ih with hall | hfound
                  · by_cases hn : ds ≤ d (t₀ + k + (n + 1))
                    · left; intro i hi
                      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
                      · exact hn
                      · exact hall i (Nat.lt_succ_iff.mp hlt)
                    · right; push_neg at hn
                      exact ⟨n, Nat.lt_succ_self n, hall n le_rfl, by rwa [show t₀ + k + n + 1 = t₀ + k + (n + 1) by omega]⟩
                  · right; obtain ⟨i, hi, h1, h2⟩ := hfound
                    exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
              rcases hstep_ex (t₂ - (t₀ + k)) with hall | ⟨i, _, h1, h2⟩
              · exfalso; have := hall (t₂ - (t₀ + k)) le_rfl
                rw [show t₀ + k + (t₂ - (t₀ + k)) = t₂ by omega] at this
                linarith only [this, hd₂_lt]
              · exact ⟨t₀ + k + i, by omega, h1, h2⟩
            obtain ⟨m, hm_ge, h1, h2⟩ := hex
            exact lt_irrefl (d (m + 1)) (lt_of_lt_of_le h2 (hdrop m (by omega) h1))
          have hreach_u : ∃ t₁ : ℕ, t₀ ≤ t₁ ∧ xs / 2 ≤ |(uv t₁).1| := by
            by_contra hall; push_neg at hall
            set δ_gap := π - selSigmoid (ds / 4)
            have hδ_pos : 0 < δ_gap := by
              dsimp only [δ_gap, π]; rw [← selSigmoid_at_log_m52 hp hr]
              exact sub_pos.mpr (selSigmoid_strictMono_m52 (by linarith only [hds_pos]))
            have hgrowth : ∀ k : ℕ, (1 + η * δ_gap) ^ k * |(uv t₀).1| ≤ |(uv (t₀ + k)).1| := fun k => by
              induction k with
              | zero => simp
              | succ m ih =>
                have hu_sm : |(uv (t₀ + m)).1| < xs / 2 := hall (t₀ + m) (by omega)
                have hd_sm : d (t₀ + m) ≤ ds / 4 := by
                  have hsq : (uv (t₀ + m)).1 ^ 2 ≤ (xs / 2) ^ 2 := by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu_sm.le 2
                  have hxsq : (xs / 2) ^ 2 = ds := by linarith only [hxs_sq]
                  rw [hd_eq_uv]; linarith only [hsq, hxsq, sq_nonneg (uv (t₀ + m)).2]
                have hf : 1 + η * δ_gap ≤ 1 - η * (selSigmoid (d (t₀ + m)) - π) := by
                  have hs_le : selSigmoid (d (t₀ + m)) ≤ selSigmoid (ds / 4) :=
                    selSigmoid_strictMono_m52.monotone hd_sm
                  linarith only [mul_le_mul_of_nonneg_left (show δ_gap ≤ -(selSigmoid (d (t₀ + m)) - π) by
                    dsimp only [δ_gap]; linarith only [hs_le]) hη0.le]
                have hnext : uv (t₀ + m + 1) = factoredUVStep p r η (uv (t₀ + m)) := by
                  dsimp only [uv]; rw [Function.iterate_succ_apply']
                have habs : (1 + η * δ_gap) * |(uv (t₀ + m)).1| ≤ |(uv (t₀ + (m + 1))).1| := by
                  rw [show t₀ + (m + 1) = t₀ + m + 1 by omega, hnext]; dsimp only [factoredUVStep]
                  rw [← hd_eq_uv (t₀ + m), abs_mul]
                  change (1 + η * δ_gap) * |(uv (t₀ + m)).1| ≤
                    |1 - η * (selSigmoid (d (t₀ + m)) - π)| * |(uv (t₀ + m)).1|
                  exact mul_le_mul_of_nonneg_right (hf.trans (le_abs_self _)) (abs_nonneg _)
                calc (1 + η * δ_gap) ^ (m + 1) * |(uv t₀).1|
                    = (1 + η * δ_gap) * ((1 + η * δ_gap) ^ m * |(uv t₀).1|) := by rw [pow_succ']; ring
                  _ ≤ (1 + η * δ_gap) * |(uv (t₀ + m)).1| := mul_le_mul_of_nonneg_left ih (by positivity)
                  _ ≤ |(uv (t₀ + (m + 1))).1| := habs
            have htop : Tendsto (fun k : ℕ => (1 + η * δ_gap) ^ k * |(uv t₀).1|) atTop atTop :=
              (tendsto_pow_atTop_atTop_of_one_lt (by linarith only [mul_pos hη0 hδ_pos])).atTop_mul_const
                (abs_pos.mpr (hu_ne t₀))
            obtain ⟨k, hk⟩ := (tendsto_atTop.mp htop (xs / 2 + 1)).exists
            linarith only [hk, hgrowth k, hall (t₀ + k) (by omega)]
          obtain ⟨t₁, ht₁_ge, hu_ge⟩ := hreach_u
          have hv_le : |(uv t₁).2| ≤ ε := by
            have hc1 : |(uv t₁).1| * |(uv t₁).2| ≤ ε * xs / 4 := (hc_eq_uv t₁) ▸ hc_small t₁ (by omega)
            have hxs_v : (xs / 2) * |(uv t₁).2| ≤ ε * xs / 4 :=
              (mul_le_mul_of_nonneg_right hu_ge (abs_nonneg _)).trans hc1
            have h1 : |(uv t₁).2| ≤ ε / 2 := by
              have hmul := mul_le_mul_of_nonneg_left hxs_v (show 0 ≤ 2 / xs by positivity)
              have hl : (2 / xs) * ((xs / 2) * |(uv t₁).2|) = |(uv t₁).2| := by field_simp [hxs_pos.ne']
              have hr' : (2 / xs) * (ε * xs / 4) = ε / 2 := by field_simp [hxs_pos.ne']; ring
              linarith only [hmul, hl, hr']
            linarith only [h1, hε_pos]
          have hd₁_lt : d t₁ < ds := by
            have h := hall_lt (t₁ - t₀); rwa [show t₀ + (t₁ - t₀) = t₁ by omega] at h
          exact hfinish_balanced (htrap_conv t₁ hd₁_lt hv_le)

/-! ### 3. Sharp `p / r = √2` (`π = 2 - √2`) Off-Manifold Collapse Boundary & Witness -/

/-- **Unconditional Global Convergence for `√2 * r ≤ p` and ALL `0 < η ≤ √2 / π`**:
Whenever `√2 * r ≤ p` (equivalently `π ≥ 2 - √2`), `1 - η g_t > 0` holds strictly for ALL
logits, so NO trajectory starting off the anti-balanced axis (`α₀ + w₀ ≠ 0`) can ever hit
`u_t = 0`: every `α₀ + w₀ ≠ 0` converges globally to `α_t w_t → log (p / r)` and
`dupLogitCE → binEntropy π`. -/
theorem factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv {p r η : ℝ}
    (hr : 0 < r) (hrp : Real.sqrt 2 * r ≤ p)
    (hη0 : 0 < η) (hη_hi : η ≤ Real.sqrt 2 / (p / (p + r)))
    (st₀ : ℝ × ℝ) (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let π := p / (p + r)
    ∃ stInf : ℝ × ℝ,
      stInf.1 * stInf.2 = Real.log (p / r) ∧
      Tendsto st atTop (𝓝 stInf) ∧
      Tendsto (fun t : ℕ => (st t).1 * (st t).2) atTop (𝓝 (Real.log (p / r))) ∧
      Tendsto (fun t : ℕ => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π)) := by
  intro st π
  have hlt : r < p := by
    have := mul_lt_mul_of_pos_right sqrt2_bounds_m52.1 hr
    linarith only [this, hrp]
  have hp : 0 < p := lt_trans hr hlt
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hpos_fac : ∀ d : ℝ, 0 < 1 - η * (selSigmoid d - π) := fun d => by
    have hgb := eta_g_bounds_m52 hr hlt hη0 hη_hi d
    have hratio : Real.sqrt 2 * (1 - π) / π ≤ 1 := by
      rw [div_le_one hπ0]
      have h1m : 1 - π = r / (p + r) := by dsimp only [π]; field_simp [hpr.ne']; ring
      rw [h1m]; dsimp only [π]
      rw [mul_div_assoc', div_le_div_iff₀ hpr hpr]
      exact mul_le_mul_of_nonneg_right hrp hpr.le
    have h2 : η * (selSigmoid d - π) < Real.sqrt 2 * (1 - π) / π := hgb.2.1
    linarith only [h2, hratio]
  have hne : ∀ t : ℕ, (toUV (st t)).1 ≠ 0 := fun t => by
    induction t with
    | zero => exact hu₀
    | succ k ih =>
      dsimp only [st]; rw [Function.iterate_succ_apply', (factoredDup_uv_decoupling p r η _).1]
      dsimp only [factoredUVStep]
      exact mul_ne_zero (hpos_fac _).ne' ih
  rcases factoredDup_sqrt2_div_pi_global_dichotomy hr hlt hη0 hη_hi st₀ with
    ⟨⟨t₀, ht₀⟩, _, _⟩ | ⟨_, hres⟩
  · exact absurd ht₀ (hne t₀)
  · exact hres

/-- **Sharp Off-Manifold 1-Step Collapse Counterexample (`r < p < √2 * r`, `η = √2 / π`)**:
Below the exact ratio threshold `p / r = √2` (equivalently `1 / 2 < π < 2 - √2`), there exists
an initialization `st₀` **strictly off BOTH invariant axes** (`α₀ + w₀ ≠ 0 ∧ α₀ - w₀ ≠ 0`,
hence `α₀² ≠ w₀²`) such that GD at `η = √2 / π` lands on `u₁ = 0` in ONE step, collapses to
`(0, 0)`, and stays strictly above the Bayes floor `dupLogitCE p r 0 > binEntropy π` forever. -/
theorem factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample {p r : ℝ}
    (hr : 0 < r) (hrp : r < p) (hplt : p < Real.sqrt 2 * r) :
    let π := p / (p + r)
    let η := Real.sqrt 2 / π
    ∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧
      st₀.1 - st₀.2 ≠ 0 ∧
      let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
      (toUV (st 1)).1 = 0 ∧
      Tendsto st atTop (𝓝 (0, 0)) ∧
      (∀ t : ℕ, 1 ≤ t → dupLogitCE p r 0 ≤ dupLogitCE p r ((st t).1 * (st t).2)) ∧
      binEntropy π < dupLogitCE p r 0 := by
  intro π η
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith only [hr, hp]
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ_gt : (1 / 2 : ℝ) < π := by dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith only [hrp]
  have hη0 : 0 < η := div_pos (Real.sqrt_pos.mpr (by norm_num)) hπ0
  have hη_hi : η ≤ Real.sqrt 2 / π := le_rfl
  set s := π * (1 + 1 / Real.sqrt 2)
  have hs_gt : 1 / 2 < s := by
    have : π < s := by
      have hpos : 0 < π / Real.sqrt 2 := by positivity
      have heq : s = π + π / Real.sqrt 2 := by dsimp only [s]; ring
      linarith only [hpos, heq]
    linarith only [hπ_gt, this]
  have hs_lt : s < 1 := by
    have h1 : s = (p + p / Real.sqrt 2) / (p + r) := by dsimp only [s, π]; ring
    rw [h1, div_lt_one hpr]
    have h2 : p / Real.sqrt 2 < r := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; linarith only [hplt]
    linarith only [h2]
  set δ₀ := Real.log (s / (1 - s))
  have hδ₀_pos : 0 < δ₀ := Real.log_pos (by rw [one_lt_div (by linarith only [hs_lt])]; linarith only [hs_gt])
  have hsig_δ₀ : selSigmoid δ₀ = s := by
    unfold selSigmoid
    rw [← Real.log_inv, Real.exp_log (inv_pos.mpr (div_pos (by linarith only [hs_gt]) (by linarith only [hs_lt]))),
      inv_div]
    field_simp [(by linarith only [hs_gt] : s ≠ 0), (by linarith only [hs_lt] : 1 - s ≠ 0)]
    ring
  set u₀ := Real.sqrt (4 * δ₀ + 1)
  have hu₀_pos : 0 < u₀ := Real.sqrt_pos.mpr (by linarith only [hδ₀_pos])
  set st₀ := fromUV (u₀, 1)
  refine ⟨st₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congr_arg Prod.fst (toUV_fromUV (u₀, 1)); dsimp only [toUV] at h; rw [h]; exact hu₀_pos.ne'
  · have h := congr_arg Prod.snd (toUV_fromUV (u₀, 1)); dsimp only [toUV] at h; rw [h]; norm_num
  · have hdec := (factoredDup_uv_decoupling p r η st₀).1
    have h1 : (factoredDupGDStep p r η)^[1] st₀ = factoredDupGDStep p r η st₀ :=
      congr_fun (Function.iterate_one _) st₀
    dsimp only; rw [h1, hdec, toUV_fromUV]; dsimp only [factoredUVStep]
    have hδ : (u₀ ^ 2 - 1 ^ 2) / 4 = δ₀ := by rw [Real.sq_sqrt (by linarith only [hδ₀_pos])]; ring
    rw [hδ, hsig_δ₀]
    have hzero : 1 - η * (s - π) = 0 := by
      have hsr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hprod : η * (s - π) = (Real.sqrt 2 / π) * (π / Real.sqrt 2) := by dsimp only [η, s]; ring
      rw [hprod]; field_simp [hπ0.ne', hsr]; ring
    rw [hzero, zero_mul]
  · have hanti1 : ((factoredDupGDStep p r η)^[1] st₀).1 = -((factoredDupGDStep p r η)^[1] st₀).2 := by
      have hdec := (factoredDup_uv_decoupling p r η st₀).1
      have h1 : (factoredDupGDStep p r η)^[1] st₀ = factoredDupGDStep p r η st₀ :=
        congr_fun (Function.iterate_one _) st₀
      rw [h1]
      have hu1 := congr_arg Prod.fst hdec
      rw [toUV_fromUV] at hu1
      dsimp only [toUV, factoredUVStep] at hu1
      have hδ : (u₀ ^ 2 - 1 ^ 2) / 4 = δ₀ := by rw [Real.sq_sqrt (by linarith only [hδ₀_pos])]; ring
      rw [hδ, hsig_δ₀] at hu1
      have hzero : 1 - η * (s - π) = 0 := by
        have hsr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hprod : η * (s - π) = (Real.sqrt 2 / π) * (π / Real.sqrt 2) := by dsimp only [η, s]; ring
        rw [hprod]; field_simp [hπ0.ne', hsr]; ring
      rw [hzero, zero_mul] at hu1; linarith only [hu1]
    have hη_lt2 : η < 2 / π := div_lt_div_of_pos_right (by linarith only [sqrt2_bounds_m52.2.1]) hπ0
    have htrap := factoredDup_antibalanced_trap hr hrp hη0 hη_lt2 ((factoredDupGDStep p r η)^[1] st₀).1
    rw [← tendsto_add_atTop_iff_nat 1]
    have heq : (fun k : ℕ => (factoredDupGDStep p r η)^[k + 1] st₀) =
        fun k : ℕ => (factoredDupGDStep p r η)^[k]
          (((factoredDupGDStep p r η)^[1] st₀).1, -((factoredDupGDStep p r η)^[1] st₀).1) :=
      funext fun k => by
        rw [Function.iterate_add_apply]; congr 1; ext
        · rfl
        · linarith only [hanti1]
    rw [heq]; exact htrap.2.1
  · intro t ht
    have hanti1 : ((factoredDupGDStep p r η)^[1] st₀).1 = -((factoredDupGDStep p r η)^[1] st₀).2 := by
      have hdec := (factoredDup_uv_decoupling p r η st₀).1
      rw [Function.iterate_one]
      have hu1 := congr_arg Prod.fst hdec
      rw [toUV_fromUV] at hu1; dsimp only [toUV, factoredUVStep] at hu1
      have hδ : (u₀ ^ 2 - 1 ^ 2) / 4 = δ₀ := by rw [Real.sq_sqrt (by linarith only [hδ₀_pos])]; ring
      rw [hδ, hsig_δ₀] at hu1
      have hzero : 1 - η * (s - π) = 0 := by
        have hsr : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hprod : η * (s - π) = (Real.sqrt 2 / π) * (π / Real.sqrt 2) := by dsimp only [η, s]; ring
        rw [hprod]; field_simp [hπ0.ne', hsr]; ring
      rw [hzero, zero_mul] at hu1; linarith only [hu1]
    have hη_lt2 : η < 2 / π := div_lt_div_of_pos_right (by linarith only [sqrt2_bounds_m52.2.1]) hπ0
    have htrap := factoredDup_antibalanced_trap hr hrp hη0 hη_lt2 ((factoredDupGDStep p r η)^[1] st₀).1
    have heq : (factoredDupGDStep p r η)^[t] st₀ =
        (factoredDupGDStep p r η)^[t - 1]
          (((factoredDupGDStep p r η)^[1] st₀).1, -((factoredDupGDStep p r η)^[1] st₀).1) := by
      rw [show t = (t - 1) + 1 by omega, Function.iterate_add_apply]; congr 1; ext
      · rfl
      · linarith only [hanti1]
    dsimp only; rw [heq]; exact htrap.2.2.1 (t - 1)
  · have hη_lt2 : η < 2 / π := div_lt_div_of_pos_right (by linarith only [sqrt2_bounds_m52.2.1]) hπ0
    exact (factoredDup_antibalanced_trap hr hrp hη0 hη_lt2 0).2.2.2

/-- **Concrete `M52` Dichotomy Witness (`p = 3, r = 1` vs. `p = 6, r = 5`)**:
1. At `p = 3, r = 1, η = 4 √2 / 3` (`p / r = 3 ≥ √2`), EVERY `st₀` with `α₀ + w₀ ≠ 0`
   converges globally to `α_t w_t → log 3` and `dupLogitCE → binEntropy (3 / 4)`;
2. At `p = 6, r = 5, η = 11 √2 / 6` (`p / r = 6 / 5 < √2`), there EXISTS `st₀` strictly off
   both invariant axes (`α₀ + w₀ ≠ 0 ∧ α₀ - w₀ ≠ 0`) that hits `u₁ = 0` in 1 step, collapses
   to `(0, 0)`, and suffers persistent loss `≥ dupLogitCE 6 5 0 > binEntropy (6 / 11)`. -/
theorem m52_sqrt2_div_pi_global_and_collapse_witness :
    (∀ st₀ : ℝ × ℝ, st₀.1 + st₀.2 ≠ 0 →
      Tendsto (fun t : ℕ => ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
        ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2) atTop (𝓝 (Real.log 3)) ∧
      Tendsto (fun t : ℕ => dupLogitCE 3 1
        (((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).1 *
          ((factoredDupGDStep 3 1 (4 * Real.sqrt 2 / 3))^[t] st₀).2)) atTop (𝓝 (binEntropy (3 / 4)))) ∧
    (∃ st₀ : ℝ × ℝ,
      st₀.1 + st₀.2 ≠ 0 ∧ st₀.1 - st₀.2 ≠ 0 ∧
      (toUV ((factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[1] st₀)).1 = 0 ∧
      Tendsto (fun t : ℕ => (factoredDupGDStep 6 5 (11 * Real.sqrt 2 / 6))^[t] st₀) atTop (𝓝 (0, 0)) ∧
      binEntropy (6 / 11) < dupLogitCE 6 5 0) := by
  constructor
  · intro st₀ hu₀
    have h := factoredDup_sqrt2_div_pi_p_ge_sqrt2_global_conv (p := 3) (r := 1) (η := 4 * Real.sqrt 2 / 3)
      (by norm_num) (by linarith only [sqrt2_bounds_m52.2.1])
      (by positivity) (le_of_eq (by norm_num; ring)) st₀ hu₀
    obtain ⟨_, _, _, hd, hl⟩ := h
    exact ⟨by simpa using hd, by simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using hl⟩
  · have hlt : (6 : ℝ) < Real.sqrt 2 * 5 := by
      have : (6 : ℝ) ^ 2 < (Real.sqrt 2 * 5) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    have h := factoredDup_sqrt2_div_pi_off_manifold_collapse_counterexample (p := 6) (r := 5)
      (by norm_num) (by norm_num) hlt
    obtain ⟨st₀, h1, h2, h3, h4, _, h6⟩ := h
    have hη_eq : Real.sqrt 2 / ((6 : ℝ) / (6 + 5)) = 11 * Real.sqrt 2 / 6 := by norm_num; ring
    have hπ_eq : (6 : ℝ) / (6 + 5) = 6 / 11 := by norm_num
    rw [hη_eq] at h3 h4
    rw [hπ_eq] at h6
    exact ⟨st₀, h1, h2, h3, h4, h6⟩

end TheoryLab.NNSubRiemannian.M52FactoredGlobalSqrt2
