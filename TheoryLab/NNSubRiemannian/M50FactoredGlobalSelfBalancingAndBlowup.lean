import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence
import TheoryLab.NNSubRiemannian.M46FactoredInductionDynamicsAndAsymEoS
import TheoryLab.NNSubRiemannian.M49FactoredUnbalancedEoSAndBalancing

/-!
# M50 (`M-5` | `M46 × M49 × C01 × O-2`):
# Unconditional Global 2D Self-Balancing Convergence (`0 < η ≤ 1 / π`),
# Dynamic EoS Imbalance Erasing, and Exact Critical Imbalance Blowup
# (`η_* = 1 / √(π (1 - π)) < η_c(0)`)

Closes the global 2D convergence and unbalanced-blowup phase separation left open by
`M46`, `M47`, `M48`, and `M49` (`FRAMEWORK.md` **`M-5`**):

1. **Exact 3-Variable Macro Closure, Zero-Logit Escape & Universal Threshold Ordering
   (`factoredDup_macro_identities`, `factoredDup_zero_logit_escape`,
    `factoredDup_step_thresholds_lt_eos`)**:
   - In `(δ, S, c) = (α w, α² + w², α² - w²)`:
     `S² = c² + 4 δ²`, `c' = (1 - (η g)²) c`, `S' = (1 + (η g)²) S - 4 η g δ`,
     `δ' - δ = -η g (S - η g δ)`.
   - For ALL `0 < r < p`, ALL `η > 0`, and ANY `(α₀, w₀)` with `α₀ w₀ = 0` and `α₀ + w₀ ≠ 0`,
     one step exits strictly to `α₁ w₁ = η (π - 1/2) (α₀ + w₀)² > 0`.
   - For ALL `0 < r < p` (`π = p/(p+r)`, `δ* = log(p/r)`):
     `1 / π < 1 / √(π (1 - π)) < 1 / (δ* π (1 - π)) = η_c(0)` and
     `1 / π < √2 / π < 1 / (δ* π (1 - π)) = η_c(0)`.

2. **Global Forward-Invariant Box & Unconditional 2D Convergence (`0 < η ≤ 1 / π`)
   (`factoredDup_global_invariant_bounds`, `factoredDup_global_self_balancing_conv`)**:
   - For ALL `0 < r < p`, ALL `0 < η ≤ 1 / π`, and ALL `(α₀, w₀) ∈ ℝ²`:
     `|η g_t| < 1`, `|c_{t+1}| ≤ |c_t|` with preserved sign, `|u_t| ≤ B_u`, `|v_t| ≤ B_v`,
     and `u₀ ≠ 0 ⇒ |u_t| ≥ u_min > 0`.
   - For EVERY `(α₀, w₀) ∈ ℝ²` with `α₀ + w₀ ≠ 0`, the trajectory converges globally to a
     Bayes-optimal equilibrium `(α*, w*)` with `α* w* = δ*`, `|α*² - w*²| ≤ |α₀² - w₀²|`,
     and `dupLogitCE p r (α_t w_t) → binEntropy π`.

3. **Dynamic EoS Self-Balancing Cap (`factoredDup_self_balancing_eos_cap`)**:
   - Under `0 < η ≤ 1 / π` and `α₀ + w₀ ≠ 0`, if the trajectory never lands exactly on the
     zero-gradient hyperbola (`∀ t, α_t w_t ≠ δ*`), then its limiting imbalance `c*` MUST
     satisfy `η ≤ η_c(c*) = 2 / (√(c*² + 4 δ*²) π (1 - π))`, i.e.,
     `c*² ≤ (2 / (η π (1 - π)))² - 4 δ*²`.
     Even starting arbitrarily far past the initial hyperbola EoS line (`η_c(c₀) ≪ η`),
     GD dynamically erases imbalance until the effective sharpness drops to `2 / η`.

4. **Exact Critical Imbalance Blowup at `η_* = 1 / √(π (1 - π)) < η_c(0)`
   (`factoredDup_critical_imbalance_algebra`, `factoredDup_critical_imbalance_blowup`)**:
   - Exact algebraic cancellation `(1 + η_* π)(1 - η_* (1 - π)) = (η_* π - 1)(1 + η_* (1 - π)) = η_* (2π - 1) =: γ`.
   - Whenever `π > (5 + √5) / 10`, we have `γ > 1` and `η_* < η_c(0)`. Inside an explicit
     asymptotic wedge `|u₀| ≥ U₀`, `r_a |u₀| ≤ |v₀| ≤ r_b |u₀|` (`1 < r_a ≤ r_b < (1+η_*π)/(η_*π-1)`),
     exponentially decaying sigmoid tails preserve the ratio cone forever while both `|u_{2k}|, |v_{2k}|`
     grow geometrically at rate `((1 + γ) / 2)^k`, driving `|α_{2k}² - w_{2k}²| → +∞`,
     `δ_{2k} → -∞`, `δ_{2k+1} → +∞`, and `dupLogitCE p r (α_{2k} w_{2k}) → +∞`.

5. **Concrete Same-Problem Phase Separation & Sharpness Counterexample
   (`m50_self_balancing_vs_blowup_witness`, `m50_exact_hyperbola_counterexample`)**:
   - On `p = 3, r = 1` (`π = 3/4, δ* = log 3, 1/π = 4/3, η_* = 4/√3 < 8/3 < η_c(0)`):
     - `η = 1, (α₀, w₀) = (1000, 1)` (`c₀ = 999999, η_c(c₀) < 1/1000 ≪ 1`): converges globally
       to `α* w* = log 3`, `dupLogitCE → binEntropy (3/4)`, and if `∀ t, α_t w_t ≠ log 3`,
       erases `> 99.998%` of its imbalance down to `|c*| ≤ 11`.
     - `η = 4/√3 < η_c(0)`: balanced `(1, 1)` converges linearly (`(1/4)^t`) to `(√log 3, √log 3)`,
       whereas unbalanced `(25, -5)` (`(u₀, v₀) = (20, 30)`) diverges globally with
       `|u_{2k}| ≥ 20 (11/10)^k`, `|v_{2k}| ≥ 28 (11/10)^k`, `|c_{2k}| → +∞`,
       and `dupLogitCE 3 1 (α_{2k} w_{2k}) → +∞`.
     - Exact hyperbola fixed point `(1000, log 3 / 1000)` stays at `c* = c₀ > 10^5` with
       `η_c(c*) < 1 = η`, proving the `∀ t, δ_t ≠ δ*` hypothesis is sharp.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M46FactoredInd
open TheoryLab.NNSubRiemannian.M49FactoredUnbalanced

namespace TheoryLab.NNSubRiemannian.M50FactoredGlobal

/-! ### 0. Local Calculus, Sigmoid & Sequence Helpers -/

private lemma selSigmoid_strictMono'' : StrictMono selSigmoid := fun a b hab => by
  unfold selSigmoid
  have hb : 0 < 1 + Real.exp (-b) := by positivity
  exact inv_strictAnti₀ hb (by linarith [Real.exp_lt_exp.mpr (show -b < -a by linarith)])

private lemma selSigmoid_at_log' {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    selSigmoid (Real.log (p / r)) = p / (p + r) := by
  have hpr : 0 < p + r := by linarith
  unfold selSigmoid
  rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
  field_simp [hp.ne', hr.ne', hpr.ne']

private lemma selSigmoid_zero_eq' : selSigmoid 0 = 1 / 2 := by
  unfold selSigmoid; norm_num

private lemma selSigmoid_deriv_eq_inv_cosh (z : ℝ) :
    selSigmoid z * (1 - selSigmoid z) = 1 / (Real.exp z + 2 + Real.exp (-z)) := by
  have hpos1 : 0 < 1 + Real.exp (-z) := by positivity
  have hpos2 : 0 < Real.exp z + 2 + Real.exp (-z) := by positivity
  have hmul : Real.exp z * Real.exp (-z) = 1 := by rw [← Real.exp_add]; simp
  unfold selSigmoid
  have h1 : 1 - (1 + Real.exp (-z))⁻¹ = Real.exp (-z) / (1 + Real.exp (-z)) := by
    field_simp [hpos1.ne']; ring
  rw [h1]
  field_simp [hpos1.ne', hpos2.ne']
  calc Real.exp (-z) * (Real.exp z + 2 + Real.exp (-z))
      = Real.exp z * Real.exp (-z) + 2 * Real.exp (-z) + Real.exp (-z) ^ 2 := by ring
    _ = 1 + 2 * Real.exp (-z) + Real.exp (-z) ^ 2 := by rw [hmul]
    _ = (1 + Real.exp (-z)) ^ 2 := by ring

private lemma two_le_exp_add_exp_neg (z : ℝ) : 2 ≤ Real.exp z + Real.exp (-z) := by
  have hmul : Real.exp (z / 2) * Real.exp (-z / 2) = 1 := by
    rw [← Real.exp_add, show z / 2 + -z / 2 = 0 by ring, Real.exp_zero]
  have hz : Real.exp z = Real.exp (z / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, show z / 2 + z / 2 = z by ring]
  have hnz : Real.exp (-z) = Real.exp (-z / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, show -z / 2 + -z / 2 = -z by ring]
  nlinarith [sq_nonneg (Real.exp (z / 2) - Real.exp (-z / 2))]

private lemma two_add_sq_le_exp_add_exp_neg (z : ℝ) : 2 + z ^ 2 ≤ Real.exp z + Real.exp (-z) := by
  let h : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x) - 2 - x ^ 2
  let h' : ℝ → ℝ := fun x => Real.exp x - Real.exp (-x) - 2 * x
  have hh'_deriv : ∀ x : ℝ, HasDerivAt h' (Real.exp x + Real.exp (-x) - 2) x := fun x => by
    have hd1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa only [mul_one] using (hasDerivAt_id x).const_mul 2
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)
  have hh_deriv : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x => by
    have hd1 : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
    exact (((hd1.add hd2).sub_const 2).sub hd3).congr_deriv (by dsimp only [h']; ring)
  have hh'_mono : Monotone h' :=
    monotone_of_deriv_nonneg
      (fun x => (hh'_deriv x).differentiableAt)
      (fun x => by rw [(hh'_deriv x).deriv]; linarith [two_le_exp_add_exp_neg x])
  have hh'_zero : h' 0 = 0 := by dsimp only [h']; norm_num
  have hh_zero : h 0 = 0 := by dsimp only [h]; norm_num
  suffices hnn : 0 ≤ h z by dsimp only [h] at hnn; linarith
  rcases le_or_gt 0 z with hz | hz
  · have hmono : MonotoneOn h (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hh_deriv x).deriv]
          have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
          rw [← hh'_zero]; exact hh'_mono hx0)
    rw [← hh_zero]; exact hmono (Set.left_mem_Ici) hz hz
  · have hanti : AntitoneOn h (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hh_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hh_deriv x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [(hh_deriv x).deriv]
          have hx0 : x ≤ 0 := (interior_Iic (a := (0 : ℝ)) ▸ hx).le
          rw [← hh'_zero]; exact hh'_mono hx0)
    rw [← hh_zero]; exact hanti hz.le (Set.right_mem_Iic) hz.le

private lemma mul_selSigmoid_deriv_le_quarter {z : ℝ} (_hz : 0 ≤ z) :
    z * (selSigmoid z * (1 - selSigmoid z)) ≤ 1 / 4 := by
  rw [selSigmoid_deriv_eq_inv_cosh, mul_one_div]
  have hden : 0 < Real.exp z + 2 + Real.exp (-z) := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  nlinarith [sq_nonneg (z - 2), two_add_sq_le_exp_add_exp_neg z]

private lemma selSigmoid_deriv_anti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    selSigmoid b * (1 - selSigmoid b) ≤ selSigmoid a * (1 - selSigmoid a) := by
  rw [selSigmoid_deriv_eq_inv_cosh a, selSigmoid_deriv_eq_inv_cosh b]
  have hda : 0 < Real.exp a + 2 + Real.exp (-a) := by positivity
  let f : ℝ → ℝ := fun x => Real.exp x + Real.exp (-x)
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (Real.exp x - Real.exp (-x)) x := fun x => by
    have hd1 := Real.hasDerivAt_exp x
    have hd2 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa only [mul_neg, mul_one] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    exact (hd1.add hd2).congr_deriv (by ring)
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hf_deriv x).deriv]
        have hx0 : 0 ≤ x := (interior_Ici (a := (0 : ℝ)) ▸ hx).le
        have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
        linarith)
  exact one_div_le_one_div_of_le hda (by linarith [hf_mono ha (le_trans ha hab) hab])

private lemma selSigmoid_lip_quarter (a b : ℝ) :
    |selSigmoid a - selSigmoid b| ≤ (1 / 4 : ℝ) * |a - b| := by
  suffices hmono : ∀ x y : ℝ, x ≤ y → |selSigmoid y - selSigmoid x| ≤ (1 / 4 : ℝ) * (y - x) by
    rcases le_or_gt a b with hab | hba
    · rw [abs_sub_comm (selSigmoid a), abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono a b hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba.le)]
      exact hmono b a hba.le
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope selSigmoid
      (fun z => selSigmoid z * (1 - selSigmoid z)) hlt
      (fun z _ => (hasDerivAt_selSigmoid z).continuousAt.continuousWithinAt)
      (fun z _ => hasDerivAt_selSigmoid z)
    have hdiff : selSigmoid y - selSigmoid x = selSigmoid c * (1 - selSigmoid c) * (y - x) := by
      have hne : y - x ≠ 0 := by linarith
      field_simp [hne] at hc; linarith
    obtain ⟨h0, h1⟩ := selSigmoid_bounds c
    have hsd0 : 0 ≤ selSigmoid c * (1 - selSigmoid c) := mul_nonneg h0.le (by linarith)
    have hsd1 : selSigmoid c * (1 - selSigmoid c) ≤ 1 / 4 := by
      nlinarith only [sq_nonneg (selSigmoid c - 1 / 2)]
    rw [hdiff, abs_of_nonneg (mul_nonneg hsd0 (by linarith))]
    exact mul_le_mul_of_nonneg_right hsd1 (by linarith)

private lemma selSigmoid_neg_le_exp (d : ℝ) : selSigmoid (-d) ≤ Real.exp (-d) := by
  unfold selSigmoid
  rw [neg_neg]
  have h1 : 0 < Real.exp d := Real.exp_pos d
  calc (1 + Real.exp d)⁻¹ ≤ (Real.exp d)⁻¹ := inv_anti₀ h1 (by linarith)
    _ = Real.exp (-d) := (Real.exp_neg d).symm

private lemma one_sub_selSigmoid_le_exp (d : ℝ) : 1 - selSigmoid d ≤ Real.exp (-d) := by
  have hpos : 0 < 1 + Real.exp (-d) := by positivity
  unfold selSigmoid
  have h1 : 1 - (1 + Real.exp (-d))⁻¹ = Real.exp (-d) / (1 + Real.exp (-d)) := by
    field_simp [hpos.ne']; ring
  rw [h1]
  exact div_le_self (Real.exp_pos (-d)).le (by linarith [Real.exp_pos (-d)])

private lemma sq_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ^ 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
    pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at hsum
  nlinarith [sq_nonneg (x - 3 / 2)]

private lemma hasDerivAt_factoredBalStep' (p r η x : ℝ) :
    HasDerivAt (factoredBalStep p r η)
      (1 - η * (selSigmoid (x ^ 2) - p / (p + r)) -
        2 * η * x ^ 2 * (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)))) x := by
  have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  have hs : HasDerivAt (fun u : ℝ => selSigmoid (u ^ 2) - p / (p + r))
      (selSigmoid (x ^ 2) * (1 - selSigmoid (x ^ 2)) * (2 * x)) x :=
    ((hasDerivAt_selSigmoid (x ^ 2)).comp x hp2).sub_const (p / (p + r))
  have hl : HasDerivAt (fun u : ℝ => η * u) η x := by
    simpa only [mul_one] using (hasDerivAt_id x).const_mul η
  exact ((hasDerivAt_id x).sub (hl.mul hs)).congr_deriv (by ring)

private lemma tendsto_zero_of_contractive_plus_vanishing {a b : ℕ → ℝ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha : ∀ t, 0 ≤ a t)
    (hrec : ∀ t, a (t + 1) ≤ ρ * a t + b t) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := by linarith
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hb) ((1 - ρ) * ε / 2) (by positivity)
  have hb_le : ∀ t ≥ N, b t ≤ (1 - ρ) * ε / 2 := fun t ht => by
    have h := hN t ht; rw [Real.dist_eq, sub_zero] at h; linarith [(abs_lt.mp h).2]
  have hind : ∀ k : ℕ, a (N + k) ≤ ρ ^ k * a N + ε / 2 := fun k => by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
        have hstep := hrec (N + k)
        have hbk := hb_le (N + k) (Nat.le_add_right N k)
        calc a (N + (k + 1)) = a (N + k + 1) := by ring_nf
          _ ≤ ρ * a (N + k) + b (N + k) := hstep
          _ ≤ ρ * (ρ ^ k * a N + ε / 2) + (1 - ρ) * ε / 2 := by nlinarith
          _ = ρ ^ (k + 1) * a N + ε / 2 := by ring
  have hpow : Tendsto (fun k : ℕ => ρ ^ k * a N) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (a N)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by positivity)
  refine ⟨N + K, fun t ht => ?_⟩
  let k := t - N
  have htk : t = N + k := (Nat.add_sub_cancel' (le_trans (Nat.le_add_right N K) ht)).symm
  have hkK : K ≤ k := by omega
  have hpk := hK k hkK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 k) (ha N))] at hpk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha t), htk]
  linarith [hind k]

/-! ### 1. Exact Macro Identities, Zero-Logit Escape & Universal Threshold Ordering -/

/-- Exact 3-variable `(δ, S, c) = (α w, α² + w², α² - w²)` macro closure of
`factoredDupGDStep`. -/
theorem factoredDup_macro_identities (p r η : ℝ) (st : ℝ × ℝ) :
    let st' := factoredDupGDStep p r η st
    let δ := st.1 * st.2
    let S := st.1 ^ 2 + st.2 ^ 2
    let c := st.1 ^ 2 - st.2 ^ 2
    let g := selSigmoid δ - p / (p + r)
    let δ' := st'.1 * st'.2
    let S' := st'.1 ^ 2 + st'.2 ^ 2
    let c' := st'.1 ^ 2 - st'.2 ^ 2
    S ^ 2 = c ^ 2 + 4 * δ ^ 2 ∧
    c' = (1 - (η * g) ^ 2) * c ∧
    S' = (1 + (η * g) ^ 2) * S - 4 * η * g * δ ∧
    δ' - δ = -(η * g) * (S - η * g * δ) := by
  dsimp only [factoredDupGDStep]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- For ALL `0 < r < p`, ALL `η > 0`, and ANY `(α₀, w₀)` with `α₀ w₀ = 0` and `α₀ + w₀ ≠ 0`,
one step of `factoredDupGDStep` exits strictly into `{δ > 0}` with exact value
`δ₁ = η (π - 1/2) (α₀ + w₀)² > 0`. -/
theorem factoredDup_zero_logit_escape {p r η : ℝ} {st : ℝ × ℝ}
    (hr : 0 < r) (hrp : r < p) (hη : 0 < η)
    (hδ0 : st.1 * st.2 = 0) (hu0 : st.1 + st.2 ≠ 0) :
    let π := p / (p + r)
    let st' := factoredDupGDStep p r η st
    st'.1 * st'.2 = η * (π - 1 / 2) * (st.1 + st.2) ^ 2 ∧
    0 < st'.1 * st'.2 := by
  intro π st'
  have hpr : 0 < p + r := by linarith
  have hπ_gt : (1 / 2 : ℝ) < π := by
    dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  have heq : st'.1 * st'.2 = η * (π - 1 / 2) * (st.1 + st.2) ^ 2 := by
    have hπ_def : p / (p + r) = π := rfl
    dsimp only [st', factoredDupGDStep]
    rw [hδ0, selSigmoid_zero_eq', hπ_def]
    calc (st.1 - η * st.2 * (1 / 2 - π)) * (st.2 - η * st.1 * (1 / 2 - π))
        = (1 + (η * (1 / 2 - π)) ^ 2) * (st.1 * st.2) + η * (π - 1 / 2) * (st.1 ^ 2 + st.2 ^ 2) := by ring
      _ = η * (π - 1 / 2) * (st.1 ^ 2 + st.2 ^ 2 + 2 * (st.1 * st.2)) := by rw [hδ0]; ring
      _ = η * (π - 1 / 2) * (st.1 + st.2) ^ 2 := by ring
  exact ⟨heq, by rw [heq]; exact mul_pos (mul_pos hη (by linarith)) (sq_pos_of_ne_zero hu0)⟩

/-- Universal ordering of global self-balancing (`1/π`), critical imbalance blowup
(`1/√(π(1-π))`), `√2/π`, and the balanced EoS threshold `η_c(0) = 1 / (δ* π (1 - π))`
for ALL `0 < r < p`. -/
theorem factoredDup_step_thresholds_lt_eos {p r : ℝ} (hr : 0 < r) (hrp : r < p) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    1 / π < 1 / Real.sqrt (π * (1 - π)) ∧
    1 / Real.sqrt (π * (1 - π)) < 1 / (δs * (π * (1 - π))) ∧
    1 / π < Real.sqrt 2 / π ∧
    Real.sqrt 2 / π < 1 / (δs * (π * (1 - π))) := by
  intro π δs
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπ_gt : (1 / 2 : ℝ) < π := by
    dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hx1 : 1 < p / r := (one_lt_div hr).mpr hrp
  have hx0 : 0 < p / r := lt_trans one_pos hx1
  have hδs_pos : 0 < δs := Real.log_pos hx1
  have hsqrt_pos : 0 < Real.sqrt (π * (1 - π)) := Real.sqrt_pos.mpr hπp
  have hlog_le : ∀ y : ℝ, 0 < y → Real.log y ≤ y / Real.exp 1 := fun y hy => by
    have h := Real.log_le_sub_one_of_pos (div_pos hy (Real.exp_pos 1))
    rw [Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have h1 : 1 / π < 1 / Real.sqrt (π * (1 - π)) := by
    apply one_div_lt_one_div_of_lt hsqrt_pos
    have hlt : π * (1 - π) < π ^ 2 := by nlinarith
    calc Real.sqrt (π * (1 - π)) < Real.sqrt (π ^ 2) := Real.sqrt_lt_sqrt hπp.le hlt
      _ = π := Real.sqrt_sq hπ0.le
  have h2 : 1 / Real.sqrt (π * (1 - π)) < 1 / (δs * (π * (1 - π))) := by
    apply one_div_lt_one_div_of_lt (mul_pos hδs_pos hπp)
    have hkey : δs * Real.sqrt (π * (1 - π)) < 1 := by
      let x := p / r
      have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
      have h1m : 1 - π = 1 / (1 + x) := by dsimp only [π, x]; field_simp [hr.ne', hpr.ne']; ring
      have hπ_eq : π = x / (1 + x) := by dsimp only [π, x]; field_simp [hr.ne', hpr.ne']; ring
      have hprod : π * (1 - π) = (Real.sqrt x / (1 + x)) ^ 2 := by
        rw [h1m, hπ_eq, div_pow, Real.sq_sqrt hx0.le, mul_one_div, div_div, ← sq]
      rw [hprod, Real.sqrt_sq (by positivity)]
      have hlogx : δs ≤ 2 * (Real.sqrt x / Real.exp 1) := by
        have hsq : δs = 2 * Real.log (Real.sqrt x) := by
          dsimp only [δs, x]
          rw [Real.log_sqrt hx0.le]; ring
        rw [hsq]; linarith [hlog_le (Real.sqrt x) hsx_pos]
      have he2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hmul_le : δs * Real.sqrt x ≤ (2 / Real.exp 1) * x := by
        calc δs * Real.sqrt x
            ≤ 2 * (Real.sqrt x / Real.exp 1) * Real.sqrt x :=
              mul_le_mul_of_nonneg_right hlogx hsx_pos.le
          _ = (2 / Real.exp 1) * (Real.sqrt x * Real.sqrt x) := by ring
          _ = (2 / Real.exp 1) * x := by rw [Real.mul_self_sqrt hx0.le]
      have hfrac : (2 / Real.exp 1) * x < x := by
        have : 2 / Real.exp 1 < 1 := (div_lt_one (Real.exp_pos 1)).mpr he2
        nlinarith
      rw [mul_div_assoc', div_lt_one (by linarith)]
      linarith
    have hsq_eq : Real.sqrt (π * (1 - π)) * Real.sqrt (π * (1 - π)) = π * (1 - π) :=
      Real.mul_self_sqrt hπp.le
    calc δs * (π * (1 - π))
        = (δs * Real.sqrt (π * (1 - π))) * Real.sqrt (π * (1 - π)) := by
          calc δs * (π * (1 - π)) = δs * (Real.sqrt (π * (1 - π)) * Real.sqrt (π * (1 - π))) := by rw [hsq_eq]
            _ = _ := by ring
      _ < 1 * Real.sqrt (π * (1 - π)) := mul_lt_mul_of_pos_right hkey hsqrt_pos
      _ = Real.sqrt (π * (1 - π)) := one_mul _
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : 1 / π < Real.sqrt 2 / π := div_lt_div_of_pos_right hsqrt2_gt hπ0
  have h4 : Real.sqrt 2 / π < 1 / (δs * (π * (1 - π))) := by
    rw [div_lt_div_iff₀ hπ0 (mul_pos hδs_pos hπp)]
    have hkey : Real.sqrt 2 * (δs * (1 - π)) < 1 := by
      let x := p / r
      have h1m : 1 - π = 1 / (1 + x) := by dsimp only [π, x]; field_simp [hr.ne', hpr.ne']; ring
      have hlogx : δs ≤ x / Real.exp 1 := hlog_le x hx0
      have hsqrt2_lt : Real.sqrt 2 < Real.exp 1 := by
        have hlt2 : Real.sqrt 2 < 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        linarith [Real.exp_one_gt_d9]
      have hbd : δs * (1 - π) < 1 / Real.exp 1 := by
        rw [h1m, mul_one_div, div_lt_div_iff₀ (by linarith) (Real.exp_pos 1)]
        have : δs * Real.exp 1 ≤ x := (le_div_iff₀ (Real.exp_pos 1)).mp hlogx
        linarith
      calc Real.sqrt 2 * (δs * (1 - π))
          < Real.sqrt 2 * (1 / Real.exp 1) := mul_lt_mul_of_pos_left hbd (by positivity)
        _ = Real.sqrt 2 / Real.exp 1 := by ring
        _ < 1 := (div_lt_one (Real.exp_pos 1)).mpr hsqrt2_lt
    nlinarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### 2. Global Forward-Invariant Box, Unconditional Convergence & Dynamic EoS Self-Balancing -/

/-- For ALL `0 < r < p`, ALL `0 < η ≤ 1 / π`, and ALL initializations `(α₀, w₀) ∈ ℝ²`,
the step multiplier satisfies `|η g_t| < 1`, imbalance `|c_t| = |α_t² - w_t²|` is monotone
non-increasing with preserved sign, and `(u_t, v_t)` stays inside an explicit compact box
(with uniform lower bound `|u_t| ≥ u_min > 0` whenever `α₀ + w₀ ≠ 0`). -/
theorem factoredDup_global_invariant_bounds {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
    let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
    let u₀ := st₀.1 + st₀.2
    let v₀ := st₀.1 - st₀.2
    let Bu := max |u₀| (2 * Real.sqrt (4 * δs + |c 0|))
    let Bv := max |v₀| ((1 + η * (1 - π)) * Bu)
    let umin := min |u₀| ((1 - η * (1 - π)) * Real.sqrt (4 * δs))
    (∀ t : ℕ, |η * (selSigmoid ((st t).1 * (st t).2) - π)| < 1) ∧
    (∀ t : ℕ, |c (t + 1)| ≤ |c t|) ∧
    ((∀ t : ℕ, 0 ≤ c t) ∨ (∀ t : ℕ, c t ≤ 0)) ∧
    (∀ t : ℕ, |(uv t).1| ≤ Bu ∧ |(uv t).2| ≤ Bv) ∧
    (u₀ ≠ 0 → 0 < umin ∧ ∀ t : ℕ, umin ≤ |(uv t).1|) := by
  intro π δs st uv c u₀ v₀ Bu Bv umin
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπ_gt : (1 / 2 : ℝ) < π := by
    dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hηπ_le : η * π ≤ 1 := (le_div_iff₀ hπ0).mp hη_hi
  have hη_1m_lt : η * (1 - π) < 1 := by nlinarith
  have hηg_lt : ∀ t : ℕ, |η * (selSigmoid ((st t).1 * (st t).2) - π)| < 1 := fun t => by
    obtain ⟨hs0, hs1⟩ := selSigmoid_bounds ((st t).1 * (st t).2)
    have hgab : |selSigmoid ((st t).1 * (st t).2) - π| < π :=
      abs_lt.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hη0]
    nlinarith
  have hc_step : ∀ t : ℕ,
      c (t + 1) = (1 - (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2) * c t := fun t => by
    have hm := (factoredDup_macro_identities p r η (st t)).2.1
    change (factoredDupGDStep p r η (st t)).1 ^ 2 - (factoredDupGDStep p r η (st t)).2 ^ 2 = _
      at hm
    simpa only [c, st, Function.iterate_succ_apply'] using hm
  have hc_fac_pos : ∀ t : ℕ, 0 < 1 - (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2 := fun t => by
    have h := hηg_lt t
    have hsq : (η * (selSigmoid ((st t).1 * (st t).2) - π)) ^ 2 < 1 := by
      nlinarith [(abs_lt.mp h).1, (abs_lt.mp h).2]
    linarith
  have hc_anti : ∀ t : ℕ, |c (t + 1)| ≤ |c t| := fun t => by
    rw [hc_step t, abs_mul, abs_of_pos (hc_fac_pos t)]
    nlinarith [abs_nonneg (c t), sq_nonneg (η * (selSigmoid ((st t).1 * (st t).2) - π))]
  have hc_le0 : ∀ t : ℕ, |c t| ≤ |c 0| := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact le_trans (hc_anti t) ih
  have hc_sign : (∀ t : ℕ, 0 ≤ c t) ∨ (∀ t : ℕ, c t ≤ 0) := by
    rcases le_or_gt 0 (c 0) with h0 | h0
    · left; intro t; induction t with
      | zero => exact h0
      | succ t ih => rw [hc_step t]; exact mul_nonneg (hc_fac_pos t).le ih
    · right; intro t; induction t with
      | zero => exact h0.le
      | succ t ih => rw [hc_step t]; exact mul_nonpos_of_nonneg_of_nonpos (hc_fac_pos t).le ih
  have huv_eq : ∀ t : ℕ, uv t = toUV (st t) := fun t => (toUV_iterate p r η t st₀).symm
  have huv_step : ∀ t : ℕ,
      let g := selSigmoid ((st t).1 * (st t).2) - π
      (uv (t + 1)).1 = (1 - η * g) * (uv t).1 ∧ (uv (t + 1)).2 = (1 + η * g) * (uv t).2 := fun t => by
    intro g
    have hsucc : uv (t + 1) = factoredUVStep p r η (uv t) := Function.iterate_succ_apply' _ t _
    have hδ_eq : ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 = (st t).1 * (st t).2 := by
      rw [huv_eq t]; exact (factoredDup_uv_decoupling p r η (st t)).2.1.symm
    rw [hsucc]; dsimp only [factoredUVStep]; rw [hδ_eq]; exact ⟨rfl, rfl⟩
  have hbox : ∀ t : ℕ, |(uv t).1| ≤ Bu ∧ |(uv t).2| ≤ Bv := fun t => by
    induction t with
    | zero => exact ⟨le_max_left _ _, le_max_left _ _⟩
    | succ t ih =>
        obtain ⟨hu_bd, hv_bd⟩ := ih
        set u := (uv t).1
        set v := (uv t).2
        set δ := (st t).1 * (st t).2
        set g := selSigmoid δ - π
        have hδ_eq : δ = (u ^ 2 - v ^ 2) / 4 := by
          dsimp only [u, v]; rw [huv_eq t]
          exact (factoredDup_uv_decoupling p r η (st t)).2.1
        have hc_eq : c t = u * v := by
          dsimp only [u, v]; rw [huv_eq t]
          exact (factoredDup_uv_decoupling p r η (st t)).2.2.1
        obtain ⟨hs0, hs1⟩ := selSigmoid_bounds δ
        have hsig_star : selSigmoid δs = π := selSigmoid_at_log' hp hr
        have h1m_pos : 0 < 1 - η * g := by linarith [(abs_lt.mp (hηg_lt t)).2]
        have h1p_pos : 0 < 1 + η * g := by linarith [(abs_lt.mp (hηg_lt t)).1]
        have hstep_u : (uv (t + 1)).1 = (1 - η * g) * u := (huv_step t).1
        have hstep_v : (uv (t + 1)).2 = (1 + η * g) * v := (huv_step t).2
        constructor
        · rw [hstep_u, abs_mul, abs_of_pos h1m_pos]
          rcases le_or_gt δs δ with hge | hlt
          · have hg_nn : 0 ≤ g := by
              dsimp only [g]; rw [← hsig_star]
              linarith [selSigmoid_strictMono''.monotone hge]
            calc (1 - η * g) * |u| ≤ 1 * |u| := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hη0.le hg_nn]) (abs_nonneg u)
              _ = |u| := one_mul _
              _ ≤ Bu := hu_bd
          · have hu2_le : u ^ 2 ≤ 4 * δs + |c 0| := by
              have hdiff : u ^ 2 - 4 * δs ≤ v ^ 2 := by linarith [hδ_eq]
              have hprod : u ^ 2 * (u ^ 2 - 4 * δs) ≤ |c t| ^ 2 := by
                rw [sq_abs, hc_eq]
                calc u ^ 2 * (u ^ 2 - 4 * δs) ≤ u ^ 2 * v ^ 2 :=
                      mul_le_mul_of_nonneg_left hdiff (sq_nonneg u)
                  _ = (u * v) ^ 2 := by ring
              have h3 : |c t| ^ 2 ≤ |c 0| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hc_le0 t) 2
              by_contra hgt
              push_neg at hgt
              have h2 : |c 0| < u ^ 2 - 4 * δs := by linarith
              have hlt1 : (4 * δs + |c 0|) * |c 0| < u ^ 2 * (u ^ 2 - 4 * δs) :=
                mul_lt_mul'' hgt h2 (by positivity) (abs_nonneg (c 0))
              have hge1 : |c 0| ^ 2 ≤ (4 * δs + |c 0|) * |c 0| := by
                linarith [mul_nonneg (by positivity : 0 ≤ 4 * δs) (abs_nonneg (c 0))]
              linarith
            have hu_le : |u| ≤ Real.sqrt (4 * δs + |c 0|) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu2_le
            have hfac_le : 1 - η * g ≤ 2 := by linarith [(abs_lt.mp (hηg_lt t)).1]
            calc (1 - η * g) * |u|
                ≤ 2 * Real.sqrt (4 * δs + |c 0|) :=
                  mul_le_mul hfac_le hu_le (abs_nonneg u) (by norm_num)
              _ ≤ Bu := le_max_right _ _
        · rw [hstep_v, abs_mul, abs_of_pos h1p_pos]
          rcases lt_or_ge δ 0 with hneg | hnn
          · have hg_np : g ≤ 0 := by
              dsimp only [g]
              have hlt' : selSigmoid δ < selSigmoid 0 := selSigmoid_strictMono'' hneg
              rw [selSigmoid_zero_eq'] at hlt'; linarith
            calc (1 + η * g) * |v| ≤ 1 * |v| := mul_le_mul_of_nonneg_right (by linarith [mul_nonpos_of_nonneg_of_nonpos hη0.le hg_np]) (abs_nonneg v)
              _ = |v| := one_mul _
              _ ≤ Bv := hv_bd
          · have hv_le_u : |v| ≤ |u| := by
              have hsq : v ^ 2 ≤ u ^ 2 := by linarith [hδ_eq]
              have := Real.sqrt_le_sqrt hsq
              simpa only [Real.sqrt_sq_eq_abs] using this
            have hfac_le : 1 + η * g ≤ 1 + η * (1 - π) := by nlinarith
            calc (1 + η * g) * |v|
                ≤ (1 + η * (1 - π)) * |u| := by nlinarith [abs_nonneg v]
              _ ≤ (1 + η * (1 - π)) * Bu := by nlinarith [hη0, hπ1]
              _ ≤ Bv := le_max_right _ _
  have humin_part : u₀ ≠ 0 → 0 < umin ∧ ∀ t : ℕ, umin ≤ |(uv t).1| := fun hu0 => by
    have hpos : 0 < umin :=
      lt_min (abs_pos.mpr hu0) (mul_pos (by linarith) (Real.sqrt_pos.mpr (by positivity)))
    refine ⟨hpos, fun t => ?_⟩
    induction t with
    | zero => exact min_le_left _ _
    | succ t ih =>
        set u := (uv t).1
        set v := (uv t).2
        set δ := (st t).1 * (st t).2
        set g := selSigmoid δ - π
        have h1m_pos : 0 < 1 - η * g := by linarith [(abs_lt.mp (hηg_lt t)).2]
        rw [(huv_step t).1, abs_mul, abs_of_pos h1m_pos]
        have hsig_star : selSigmoid δs = π := selSigmoid_at_log' hp hr
        rcases le_or_gt δ δs with hle | hgt
        · have hg_np : g ≤ 0 := by
            dsimp only [g]; rw [← hsig_star]
            linarith [selSigmoid_strictMono''.monotone hle]
          calc umin ≤ |u| := ih
            _ = 1 * |u| := (one_mul _).symm
            _ ≤ (1 - η * g) * |u| := mul_le_mul_of_nonneg_right (by linarith [mul_nonpos_of_nonneg_of_nonpos hη0.le hg_np]) (abs_nonneg u)
        · have hδ_eq : δ = (u ^ 2 - v ^ 2) / 4 := by
            dsimp only [u, v]; rw [huv_eq t]
            exact (factoredDup_uv_decoupling p r η (st t)).2.1
          have hu2_gt : 4 * δs ≤ u ^ 2 := by linarith [hδ_eq, sq_nonneg v]
          have hu_gt : Real.sqrt (4 * δs) ≤ |u| := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hu2_gt
          have hs1 : selSigmoid δ < 1 := (selSigmoid_bounds δ).2
          have hfac_lo : 1 - η * (1 - π) ≤ 1 - η * g := by
            have hg_le : g ≤ 1 - π := by dsimp only [g]; linarith only [hs1]
            linarith only [mul_le_mul_of_nonneg_left hg_le hη0.le]
          calc umin ≤ (1 - η * (1 - π)) * Real.sqrt (4 * δs) := min_le_right _ _
            _ ≤ (1 - η * g) * |u| :=
                mul_le_mul hfac_lo hu_gt (Real.sqrt_nonneg (4 * δs)) (by linarith only [hfac_lo, hη_1m_lt])
  exact ⟨hηg_lt, hc_anti, hc_sign, hbox, humin_part⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Global 2D Convergence of Factored Duplicate-Token Induction Heads
(`0 < η ≤ 1 / π`)**: for ALL `0 < r < p`, ALL `0 < η ≤ 1 / π`, and ALL `(α₀, w₀) ∈ ℝ²`
with `α₀ + w₀ ≠ 0`, `factoredDupGDStep` converges globally to a Bayes-optimal equilibrium
`(α*, w*)` on the hyperbola `α* w* = log(p/r)` with `|α*² - w*²| ≤ |α₀² - w₀²|`,
same imbalance sign, and `dupLogitCE p r (α_t w_t) → binEntropy π`. -/
theorem factoredDup_global_self_balancing_conv {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ)
    (hu₀ : st₀.1 + st₀.2 ≠ 0) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    let c₀ := st₀.1 ^ 2 - st₀.2 ^ 2
    ∃ αs ws : ℝ,
      αs * ws = δs ∧
      |αs ^ 2 - ws ^ 2| ≤ |c₀| ∧
      0 ≤ (αs ^ 2 - ws ^ 2) * c₀ ∧
      Tendsto st atTop (𝓝 (αs, ws)) ∧
      Tendsto (fun t => (st t).1 * (st t).2) atTop (𝓝 δs) ∧
      Tendsto (fun t => (st t).1 ^ 2 - (st t).2 ^ 2) atTop (𝓝 (αs ^ 2 - ws ^ 2)) ∧
      Tendsto (fun t => dupLogitCE p r ((st t).1 * (st t).2)) atTop (𝓝 (binEntropy π)) := by
  intro π δs st c₀
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπ_gt : (1 / 2 : ℝ) < π := by
    dsimp only [π]; rw [div_lt_div_iff₀ (by norm_num) hpr]; linarith
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hxs_pos : 0 < Real.sqrt δs := Real.sqrt_pos.mpr hδs_pos
  have hηπ_le : η * π ≤ 1 := (le_div_iff₀ hπ0).mp hη_hi
  obtain ⟨hηg_lt, hc_anti_step, hc_sign, hbox, humin_fn⟩ :=
    factoredDup_global_invariant_bounds hr hrp hη0 hη_hi st₀
  obtain ⟨humin_pos, humin⟩ := humin_fn hu₀
  let uv := fun t : ℕ => (factoredUVStep p r η)^[t] (toUV st₀)
  let c := fun t : ℕ => (st t).1 ^ 2 - (st t).2 ^ 2
  let δ := fun t : ℕ => (st t).1 * (st t).2
  let g := fun t : ℕ => selSigmoid (δ t) - π
  let u₀ := st₀.1 + st₀.2
  let v₀ := st₀.1 - st₀.2
  let Bu := max |u₀| (2 * Real.sqrt (4 * δs + |c 0|))
  let umin := min |u₀| ((1 - η * (1 - π)) * Real.sqrt (4 * δs))
  have huv_eq : ∀ t : ℕ, uv t = toUV (st t) := fun t => (toUV_iterate p r η t st₀).symm
  have huv_step : ∀ t : ℕ, (uv (t + 1)).1 = (1 - η * g t) * (uv t).1 ∧
      (uv (t + 1)).2 = (1 + η * g t) * (uv t).2 := fun t => by
    have hsucc : uv (t + 1) = factoredUVStep p r η (uv t) := Function.iterate_succ_apply' _ t _
    have hδ_eq : ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 = δ t := by
      rw [huv_eq t]; exact (factoredDup_uv_decoupling p r η (st t)).2.1.symm
    rw [hsucc]; dsimp only [factoredUVStep]; rw [hδ_eq]; exact ⟨rfl, rfl⟩
  have h1m_pos : ∀ t : ℕ, 0 < 1 - η * g t := fun t => by linarith [(abs_lt.mp (hηg_lt t)).2]
  have h1p_pos : ∀ t : ℕ, 0 < 1 + η * g t := fun t => by linarith [(abs_lt.mp (hηg_lt t)).1]
  have hu_sign : (∀ t, 0 ≤ (uv t).1) ∨ (∀ t, (uv t).1 ≤ 0) := by
    rcases le_or_gt 0 u₀ with h0 | h0
    · left; intro t; induction t with
      | zero => exact h0
      | succ t ih => rw [(huv_step t).1]; exact mul_nonneg (h1m_pos t).le ih
    · right; intro t; induction t with
      | zero => exact h0.le
      | succ t ih => rw [(huv_step t).1]; exact mul_nonpos_of_nonneg_of_nonpos (h1m_pos t).le ih
  have hv_sign : (∀ t, 0 ≤ (uv t).2) ∨ (∀ t, (uv t).2 ≤ 0) := by
    rcases le_or_gt 0 v₀ with h0 | h0
    · left; intro t; induction t with
      | zero => exact h0
      | succ t ih => rw [(huv_step t).2]; exact mul_nonneg (h1p_pos t).le ih
    · right; intro t; induction t with
      | zero => exact h0.le
      | succ t ih => rw [(huv_step t).2]; exact mul_nonpos_of_nonneg_of_nonpos (h1p_pos t).le ih
  have hc_abs_anti : Antitone (fun t : ℕ => |c t|) := antitone_nat_of_succ_le hc_anti_step
  have hc_abs_bdd : BddBelow (Set.range fun t : ℕ => |c t|) :=
    ⟨0, fun _ ⟨t, ht⟩ => ht ▸ abs_nonneg _⟩
  set cInf := ⨅ t : ℕ, |c t|
  have hc_abs_lim : Tendsto (fun t : ℕ => |c t|) atTop (𝓝 cInf) :=
    tendsto_atTop_ciInf hc_abs_anti hc_abs_bdd
  have hcInf_nn : 0 ≤ cInf := le_ciInf (fun t => abs_nonneg _)
  have hcInf_le : cInf ≤ |c 0| := ciInf_le hc_abs_bdd 0
  have hcInf_le_t : ∀ t : ℕ, cInf ≤ |c t| := fun t => ciInf_le hc_abs_bdd t
  have hc_step : ∀ t : ℕ, c (t + 1) = (1 - (η * g t) ^ 2) * c t := fun t => by
    have hm := (factoredDup_macro_identities p r η (st t)).2.1
    change (factoredDupGDStep p r η (st t)).1 ^ 2 - (factoredDupGDStep p r η (st t)).2 ^ 2 = _
      at hm
    simpa only [c, st, g, δ, Function.iterate_succ_apply'] using hm
  -- Helper to finish once `st → (αs, ws)` with `αs * ws = δs` and `αs^2 - ws^2 = c*`
  have hloss_of_δ : Tendsto δ atTop (𝓝 δs) →
      Tendsto (fun t => dupLogitCE p r (δ t)) atTop (𝓝 (binEntropy π)) := fun hδlim => by
    have hcont : ContinuousAt (dupLogitCE p r) δs := by
      have heq : dupLogitCE p r = fun x => Real.log (1 + Real.exp x) - π * x :=
        funext (dupLogitCE_eq_lse hp hr)
      rw [heq]
      exact ((continuousAt_const.add Real.continuous_exp.continuousAt).log
        (by positivity)).sub (continuousAt_const.mul continuousAt_id)
    have hmin : dupLogitCE p r δs = binEntropy π :=
      (dupLogitCE_eq_entropy_add_kl hp hr δs).2.mpr rfl
    rw [← hmin]; exact hcont.tendsto.comp hδlim
  have hmain : ∃ us vs : ℝ,
      Tendsto (fun t => (uv t).1) atTop (𝓝 us) ∧
      Tendsto (fun t => (uv t).2) atTop (𝓝 vs) ∧
      (us ^ 2 - vs ^ 2) / 4 = δs ∧
      |us * vs| ≤ |c 0| ∧
      0 ≤ (us * vs) * c₀ := by
    rcases lt_or_eq_of_le hcInf_nn with hcpos | hczero
    · -- Case 1: `cInf > 0` ⇒ `∑ g_t² < ∞` ⇒ `g_t → 0` ⇒ `δ_t → δ*`
      have htel : ∀ T : ℕ, η ^ 2 * cInf * ∑ t ∈ Finset.range T, (g t) ^ 2 ≤ |c 0| := fun T => by
        have hdrop : ∑ t ∈ Finset.range T, (|c t| - |c (t + 1)|) = |c 0| - |c T| := by
          induction T with
          | zero => simp
          | succ T ih => rw [Finset.sum_range_succ, ih]; ring
        have hle_sum : ∑ t ∈ Finset.range T, η ^ 2 * cInf * (g t) ^ 2 ≤
            ∑ t ∈ Finset.range T, (|c t| - |c (t + 1)|) :=
          Finset.sum_le_sum fun t _ => by
            have hfac_nn : 0 ≤ 1 - (η * g t) ^ 2 := by
              have := hηg_lt t; nlinarith [(abs_lt.mp this).1, (abs_lt.mp this).2]
            have heq : |c t| - |c (t + 1)| = (η * g t) ^ 2 * |c t| := by
              rw [hc_step t, abs_mul, abs_of_nonneg hfac_nn]; ring
            rw [heq]
            nlinarith [hcInf_le_t t, sq_nonneg (g t), sq_nonneg η]
        rw [← Finset.mul_sum] at hle_sum
        linarith [hdrop, abs_nonneg (c T)]
      have hsum : Summable (fun t : ℕ => (g t) ^ 2) :=
        summable_of_sum_range_le (fun t => sq_nonneg (g t))
          (fun T => (le_div_iff₀ (mul_pos (sq_pos_of_pos hη0) hcpos)).mpr (by linarith [htel T]))
      have hg_sq_lim : Tendsto (fun t : ℕ => (g t) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
      have hg_lim : Tendsto g atTop (𝓝 0) := by
        have hsqrt : Tendsto (fun t : ℕ => Real.sqrt ((g t) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp hg_sq_lim
        rw [Real.sqrt_zero] at hsqrt
        have habs : Tendsto (fun t : ℕ => |g t|) atTop (𝓝 0) := by
          simpa only [Real.sqrt_sq_eq_abs] using hsqrt
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
      have hsig_lim : Tendsto (fun t : ℕ => selSigmoid (δ t)) atTop (𝓝 π) := by
        simpa only [g, sub_add_cancel, zero_add] using hg_lim.add_const π
      have hδ_lim : Tendsto δ atTop (𝓝 δs) := by
        have hlogit : ∀ x : ℝ, x = Real.log (selSigmoid x / (1 - selSigmoid x)) := fun x => by
          have hpos : 0 < 1 + Real.exp (-x) := by positivity
          have h1 : selSigmoid x = (1 + Real.exp (-x))⁻¹ := rfl
          have h2 : 1 - selSigmoid x = Real.exp (-x) / (1 + Real.exp (-x)) := by
            rw [h1]; field_simp [hpos.ne']; ring
          rw [h2, h1]
          have hratio : (1 + Real.exp (-x))⁻¹ / (Real.exp (-x) / (1 + Real.exp (-x))) =
              Real.exp x := by
            rw [Real.exp_neg]; field_simp [hpos.ne', (Real.exp_pos x).ne']
          rw [hratio, Real.log_exp]
        have hratio_lim : Tendsto (fun t : ℕ => selSigmoid (δ t) / (1 - selSigmoid (δ t)))
            atTop (𝓝 (π / (1 - π))) :=
          hsig_lim.div (by simpa only [sub_zero] using tendsto_const_nhds.sub hsig_lim) (by linarith)
        have hlog_lim : Tendsto (fun t : ℕ => Real.log (selSigmoid (δ t) / (1 - selSigmoid (δ t))))
            atTop (𝓝 (Real.log (π / (1 - π)))) :=
          (Real.continuousAt_log (div_pos hπ0 (by linarith)).ne').tendsto.comp hratio_lim
        have hpr_eq : π / (1 - π) = p / r := by dsimp only [π]; field_simp [hr.ne', hpr.ne']; ring
        rw [hpr_eq] at hlog_lim
        exact hlog_lim.congr (fun t => (hlogit (δ t)).symm)
      set cStar : ℝ := if 0 < c 0 then cInf else -cInf
      have hc_lim : Tendsto c atTop (𝓝 cStar) := by
        rcases lt_trichotomy 0 (c 0) with hpos | heq | hneg
        · rw [show cStar = cInf from if_pos hpos]
          have hnn : ∀ t, 0 ≤ c t := by
            rcases hc_sign with h | h
            · exact h
            · linarith [h 0]
          exact hc_abs_lim.congr (fun t => abs_of_nonneg (hnn t))
        · exfalso; have hle := hcInf_le; rw [← heq, abs_zero] at hle; linarith
        · rw [show cStar = -cInf from if_neg (not_lt.mpr hneg.le)]
          have hnp : ∀ t, c t ≤ 0 := by
            rcases hc_sign with h | h
            · linarith [h 0]
            · exact h
          exact hc_abs_lim.neg.congr (fun t => by rw [abs_of_nonpos (hnp t), neg_neg])
      have hdisc_eq : ∀ t : ℕ,
          ((uv t).1 ^ 2 = 2 * δ t + Real.sqrt (4 * (δ t) ^ 2 + (c t) ^ 2)) ∧
          ((uv t).2 ^ 2 = -2 * δ t + Real.sqrt (4 * (δ t) ^ 2 + (c t) ^ 2)) := fun t => by
        have hδ_eq : δ t = ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 := by
          rw [huv_eq t]; exact (factoredDup_uv_decoupling p r η (st t)).2.1
        have hc_eq : c t = (uv t).1 * (uv t).2 := by
          rw [huv_eq t]; exact (factoredDup_uv_decoupling p r η (st t)).2.2.1
        have hsq : 4 * (δ t) ^ 2 + (c t) ^ 2 = (((uv t).1 ^ 2 + (uv t).2 ^ 2) / 2) ^ 2 := by
          rw [hδ_eq, hc_eq]; ring
        rw [hsq, Real.sqrt_sq (by positivity), hδ_eq]
        constructor <;> ring
      set radStar := Real.sqrt (4 * δs ^ 2 + cStar ^ 2)
      have hrad_lim : Tendsto (fun t : ℕ => Real.sqrt (4 * (δ t) ^ 2 + (c t) ^ 2))
          atTop (𝓝 radStar) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (hδ_lim.pow 2)).add (hc_lim.pow 2))
      have hu_abs_lim : Tendsto (fun t : ℕ => |(uv t).1|) atTop
          (𝓝 (Real.sqrt (2 * δs + radStar))) := by
        have h1 : Tendsto (fun t : ℕ => Real.sqrt ((uv t).1 ^ 2)) atTop
            (𝓝 (Real.sqrt (2 * δs + radStar))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            (((tendsto_const_nhds.mul hδ_lim).add hrad_lim).congr (fun t => (hdisc_eq t).1.symm))
        simpa only [Real.sqrt_sq_eq_abs] using h1
      have hv_abs_lim : Tendsto (fun t : ℕ => |(uv t).2|) atTop
          (𝓝 (Real.sqrt (-2 * δs + radStar))) := by
        have h1 : Tendsto (fun t : ℕ => Real.sqrt ((uv t).2 ^ 2)) atTop
            (𝓝 (Real.sqrt (-2 * δs + radStar))) :=
          Real.continuous_sqrt.continuousAt.tendsto.comp
            (((tendsto_const_nhds.mul hδ_lim).add hrad_lim).congr (fun t => (hdisc_eq t).2.symm))
        simpa only [Real.sqrt_sq_eq_abs] using h1
      set su : ℝ := if 0 ≤ u₀ then 1 else -1
      set sv : ℝ := if 0 ≤ v₀ then 1 else -1
      set us : ℝ := su * Real.sqrt (2 * δs + radStar)
      set vs : ℝ := sv * Real.sqrt (-2 * δs + radStar)
      have hus_lim : Tendsto (fun t : ℕ => (uv t).1) atTop (𝓝 us) := by
        rcases hu_sign with hnn | hnp
        · have : su = 1 := if_pos (hnn 0)
          dsimp only [us]; rw [this, one_mul]
          exact hu_abs_lim.congr (fun t => abs_of_nonneg (hnn t))
        · have hlt : u₀ < 0 := lt_of_le_of_ne (hnp 0) hu₀
          have : su = -1 := if_neg (not_le.mpr hlt)
          dsimp only [us]; rw [this, neg_one_mul]
          exact hu_abs_lim.neg.congr (fun t => by rw [abs_of_nonpos (hnp t), neg_neg])
      have hv0_ne : v₀ ≠ 0 := by
        intro hvz
        have hcz : c 0 = 0 := by
          have := (factoredDup_uv_decoupling p r η st₀).2.2.1
          change c 0 = u₀ * v₀ at this
          rw [this, hvz, mul_zero]
        linarith [hcInf_le, show |c 0| = 0 by rw [hcz, abs_zero]]
      have hvs_lim : Tendsto (fun t : ℕ => (uv t).2) atTop (𝓝 vs) := by
        rcases hv_sign with hnn | hnp
        · have : sv = 1 := if_pos (hnn 0)
          dsimp only [vs]; rw [this, one_mul]
          exact hv_abs_lim.congr (fun t => abs_of_nonneg (hnn t))
        · have hlt : v₀ < 0 := lt_of_le_of_ne (hnp 0) hv0_ne
          have : sv = -1 := if_neg (not_le.mpr hlt)
          dsimp only [vs]; rw [this, neg_one_mul]
          exact hv_abs_lim.neg.congr (fun t => by rw [abs_of_nonpos (hnp t), neg_neg])
      have hrad_ge : 2 * δs ≤ radStar := by
        dsimp only [radStar]
        rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * δs)]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg cStar])
      have hsu_sq : su ^ 2 = 1 := by dsimp only [su]; split_ifs <;> norm_num
      have hsv_sq : sv ^ 2 = 1 := by dsimp only [sv]; split_ifs <;> norm_num
      have hus_δ : (us ^ 2 - vs ^ 2) / 4 = δs := by
        dsimp only [us, vs]
        rw [mul_pow, mul_pow, hsu_sq, hsv_sq, one_mul, one_mul,
          Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
        ring
      have hus_c : us * vs = cStar := by
        have hlim1 : Tendsto (fun t => (uv t).1 * (uv t).2) atTop (𝓝 (us * vs)) :=
          hus_lim.mul hvs_lim
        have hlim2 : Tendsto (fun t => (uv t).1 * (uv t).2) atTop (𝓝 cStar) :=
          hc_lim.congr (fun t => by rw [huv_eq t]; exact (factoredDup_uv_decoupling p r η (st t)).2.2.1)
        exact tendsto_nhds_unique hlim1 hlim2
      have hcStar_abs : |cStar| = cInf := by
        dsimp only [cStar]; split_ifs <;> simp [abs_of_nonneg hcInf_nn]
      have hcStar_sgn : 0 ≤ cStar * c₀ := by
        have hc0_eq : c 0 = c₀ := rfl
        dsimp only [cStar]
        split_ifs with hp0
        · rw [hc0_eq] at hp0; exact mul_nonneg hcInf_nn hp0.le
        · rw [hc0_eq] at hp0; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_not_gt hp0)
      exact ⟨us, vs, hus_lim, hvs_lim, hus_δ,
        by rw [hus_c, hcStar_abs]; exact hcInf_le,
        by rw [hus_c]; exact hcStar_sgn⟩
    · -- Case 2: `cInf = 0` ⇒ `v_t → 0` ⇒ perturbed balanced 1D contraction `|u_t|/2 → √δ*`
      have hc_zero_lim : Tendsto (fun t => |c t|) atTop (𝓝 0) := by rwa [← hczero] at hc_abs_lim
      have hv_lim : Tendsto (fun t => (uv t).2) atTop (𝓝 0) := by
        have hbd : ∀ t, |(uv t).2| ≤ |c t| / umin := fun t => by
          rw [le_div_iff₀ humin_pos]
          have hc_eq : |c t| = |(uv t).1| * |(uv t).2| := by
            rw [← abs_mul, huv_eq t]
            congr 1; exact (factoredDup_uv_decoupling p r η (st t)).2.2.1
          rw [hc_eq]; nlinarith [humin t, abs_nonneg (uv t).2]
        have htop : Tendsto (fun t => |c t| / umin) atTop (𝓝 0) := by
          simpa only [zero_div] using hc_zero_lim.div_const umin
        have habs : Tendsto (fun t => |(uv t).2|) atTop (𝓝 0) :=
          squeeze_zero (fun t => abs_nonneg _) hbd htop
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
      let x := fun t : ℕ => |(uv t).1| / 2
      set xs := Real.sqrt δs
      set xmin := min (umin / 2) (xs / 2)
      set xmax := max (Bu / 2) (xs + 1)
      have hxmin_pos : 0 < xmin := lt_min (by linarith) (by linarith)
      have hxmin_le_xs : xmin ≤ xs := le_trans (min_le_right _ _) (by linarith)
      have hxs_le_xmax : xs ≤ xmax := le_trans (by linarith) (le_max_right _ _)
      have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
      have hsig_xs : selSigmoid (xs ^ 2) = π := by rw [hxs_sq]; exact selSigmoid_at_log' hp hr
      have hx_mem : ∀ t : ℕ, x t ∈ Set.Icc xmin xmax := fun t =>
        ⟨le_trans (min_le_left _ _) (by dsimp only [x]; linarith [humin t]),
         le_trans (by dsimp only [x]; linarith [(hbox t).1]) (le_max_left _ _)⟩
      set sdMax := selSigmoid (xmax ^ 2) * (1 - selSigmoid (xmax ^ 2))
      have hsdMax_pos : 0 < sdMax := by
        obtain ⟨h0, h1⟩ := selSigmoid_bounds (xmax ^ 2); exact mul_pos h0 (by linarith)
      set γlo := 2 * η * xmin ^ 2 * sdMax
      have hγlo_pos : 0 < γlo := by positivity
      set ρ := max (1 - γlo) (max 0 (3 / (2 * π) - 2))
      have hρ0 : 0 ≤ ρ := le_trans (le_max_left 0 _) (le_max_right _ _)
      have hρ1 : ρ < 1 := by
        apply max_lt (by linarith)
        apply max_lt one_pos
        have : 3 / (2 * π) < 3 := by
          rw [div_lt_iff₀ (by linarith)]; linarith
        linarith
      have hbal_contract : ∀ y ∈ Set.Icc xmin xmax,
          |factoredBalStep p r η y - xs| ≤ ρ * |y - xs| := fun y hy => by
        have hy_pos : 0 < y := lt_of_lt_of_le hxmin_pos hy.1
        rcases lt_trichotomy y xs with hlt | rfl | hgt
        · -- `y < xs`: `0 ≤ xs - f(y) ≤ (1 - γlo)(xs - y)`
          have hlo_diff : γlo * (xs - y) ≤ η * y * (π - selSigmoid (y ^ 2)) := by
            have hy2_lt : y ^ 2 < xs ^ 2 := by nlinarith
            obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope selSigmoid
              (fun z => selSigmoid z * (1 - selSigmoid z)) hy2_lt
              (fun z _ => (hasDerivAt_selSigmoid z).continuousAt.continuousWithinAt)
              (fun z _ => hasDerivAt_selSigmoid z)
            have hdiff : π - selSigmoid (y ^ 2) =
                selSigmoid ζ * (1 - selSigmoid ζ) * (xs ^ 2 - y ^ 2) := by
              rw [← hsig_xs]
              have hne : xs ^ 2 - y ^ 2 ≠ 0 := by linarith
              field_simp [hne] at hslope; linarith
            have hsd_ge : sdMax ≤ selSigmoid ζ * (1 - selSigmoid ζ) :=
              selSigmoid_deriv_anti_nonneg (le_trans (sq_nonneg y) hζ.1.le)
                (le_trans hζ.2.le (pow_le_pow_left₀ (by linarith) hxs_le_xmax 2))
            rw [hdiff]
            calc γlo * (xs - y)
                = η * xmin * sdMax * (2 * xmin) * (xs - y) := by dsimp only [γlo]; ring
              _ ≤ η * y * (selSigmoid ζ * (1 - selSigmoid ζ)) * (xs + y) * (xs - y) := by
                  have h12 : η * xmin * sdMax ≤ η * y * (selSigmoid ζ * (1 - selSigmoid ζ)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hy.1 hη0.le) hsd_ge
                      hsdMax_pos.le (mul_nonneg hη0.le hy_pos.le)
                  have h2 : 2 * xmin ≤ xs + y := by linarith [hy.1, hxmin_le_xs]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul h12 h2 (by positivity)
                      (mul_nonneg (mul_nonneg hη0.le hy_pos.le) (le_trans hsdMax_pos.le hsd_ge)))
                    (by linarith)
              _ = η * y * (selSigmoid ζ * (1 - selSigmoid ζ) * (xs ^ 2 - y ^ 2)) := by ring
          have hhi_diff : η * y * (π - selSigmoid (y ^ 2)) ≤ xs - y := by
            have hd : ∀ z : ℝ, HasDerivAt (fun w : ℝ => selSigmoid (w ^ 2))
                (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)) * (2 * z)) z := fun z => by
              have hp2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z :=
                (hasDerivAt_pow 2 z).congr_deriv (by norm_num)
              have hcomp : HasDerivAt (selSigmoid ∘ fun w : ℝ => w ^ 2)
                  (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)) * (2 * z)) z :=
                (hasDerivAt_selSigmoid (z ^ 2)).comp z hp2
              exact hcomp
            obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun w : ℝ => selSigmoid (w ^ 2))
              (fun z => selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)) * (2 * z)) hlt
              (fun z _ => (hd z).continuousAt.continuousWithinAt)
              (fun z _ => hd z)
            have hdiff : π - selSigmoid (y ^ 2) =
                selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)) * (2 * ξ) * (xs - y) := by
              rw [← hsig_xs]
              have hne : xs - y ≠ 0 := by linarith
              field_simp [hne] at hslope; linarith
            have hξ_pos : 0 < ξ := lt_trans hy_pos hξ.1
            have hsd0 : 0 ≤ selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)) := by
              obtain ⟨h0, h1⟩ := selSigmoid_bounds (ξ ^ 2); exact mul_nonneg h0.le (by linarith)
            have hq := mul_selSigmoid_deriv_le_quarter (sq_nonneg ξ)
            have hη_lt2 : η < 2 := by
              have h1 : 1 / π < 2 := by rw [div_lt_iff₀ hπ0]; linarith only [hπ_gt]
              exact lt_of_le_of_lt hη_hi h1
            rw [hdiff]
            have hle1 : y * ξ ≤ ξ ^ 2 := by
              have := mul_le_mul_of_nonneg_right hξ.1.le hξ_pos.le; linarith
            have hle2 : y * ξ * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2))) ≤ 1 / 4 :=
              le_trans (mul_le_mul_of_nonneg_right hle1 hsd0) hq
            have hle3 : 2 * η * (y * ξ * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)))) ≤ 1 := by
              have := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ 2 * η); linarith
            calc η * y * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)) * (2 * ξ) * (xs - y))
                = 2 * η * (y * ξ * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)))) * (xs - y) := by
                  ring
              _ ≤ 1 * (xs - y) := mul_le_mul_of_nonneg_right hle3 (by linarith)
              _ = xs - y := one_mul _
          have hfeq : factoredBalStep p r η y - xs =
              -(xs - y - η * y * (π - selSigmoid (y ^ 2))) := by
            dsimp only [factoredBalStep]; ring
          rw [hfeq, abs_neg, abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
          calc xs - y - η * y * (π - selSigmoid (y ^ 2))
              ≤ (1 - γlo) * (xs - y) := by linarith
            _ ≤ ρ * -(y - xs) := by
                have : 1 - γlo ≤ ρ := le_max_left _ _
                rw [show -(y - xs) = xs - y by ring]
                exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlt])
        · have hfix : factoredBalStep p r η xs = xs := by
            dsimp only [factoredBalStep]; rw [hsig_xs]; ring
          simp [hfix]
        · -- `y > xs`: `-(3/(2π) - 2)(y - xs) ≤ f(y) - xs ≤ (1 - γlo)(y - xs)`
          have hupper : factoredBalStep p r η y - xs ≤ (1 - γlo) * (y - xs) := by
            have hxs2_lt : xs ^ 2 < y ^ 2 := by nlinarith only [hgt, hxmin_pos, hxmin_le_xs]
            obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope selSigmoid
              (fun z => selSigmoid z * (1 - selSigmoid z)) hxs2_lt
              (fun z _ => (hasDerivAt_selSigmoid z).continuousAt.continuousWithinAt)
              (fun z _ => hasDerivAt_selSigmoid z)
            have hdiff : selSigmoid (y ^ 2) - π =
                selSigmoid ζ * (1 - selSigmoid ζ) * (y ^ 2 - xs ^ 2) := by
              rw [← hsig_xs]
              have hne : y ^ 2 - xs ^ 2 ≠ 0 := by linarith
              field_simp [hne] at hslope; linarith
            have hsd_ge : sdMax ≤ selSigmoid ζ * (1 - selSigmoid ζ) :=
              selSigmoid_deriv_anti_nonneg (le_trans (sq_nonneg xs) hζ.1.le)
                (le_trans hζ.2.le (pow_le_pow_left₀ hy_pos.le hy.2 2))
            have hlo : γlo * (y - xs) ≤ η * y * (selSigmoid (y ^ 2) - π) := by
              rw [hdiff]
              calc γlo * (y - xs)
                  = η * xmin * sdMax * (2 * xmin) * (y - xs) := by dsimp only [γlo]; ring
                _ ≤ η * y * (selSigmoid ζ * (1 - selSigmoid ζ)) * (y + xs) * (y - xs) := by
                    have h12 : η * xmin * sdMax ≤ η * y * (selSigmoid ζ * (1 - selSigmoid ζ)) :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hy.1 hη0.le) hsd_ge
                        hsdMax_pos.le (mul_nonneg hη0.le hy_pos.le)
                    have h2 : 2 * xmin ≤ y + xs := by linarith [hy.1, hxmin_le_xs]
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul h12 h2 (by positivity)
                        (mul_nonneg (mul_nonneg hη0.le hy_pos.le) (le_trans hsdMax_pos.le hsd_ge)))
                      (by linarith)
                _ = η * y * (selSigmoid ζ * (1 - selSigmoid ζ) * (y ^ 2 - xs ^ 2)) := by ring
            dsimp only [factoredBalStep]; linarith
          have hlower : -ρ * (y - xs) ≤ factoredBalStep p r η y - xs := by
            have hfix : factoredBalStep p r η xs = xs := by
              dsimp only [factoredBalStep]; rw [hsig_xs]; ring
            obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope (factoredBalStep p r η)
              (fun z => 1 - η * (selSigmoid (z ^ 2) - π) -
                2 * η * z ^ 2 * (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)))) hgt
              (fun z _ => (hasDerivAt_factoredBalStep' p r η z).continuousAt.continuousWithinAt)
              (fun z _ => hasDerivAt_factoredBalStep' p r η z)
            have hfeq : factoredBalStep p r η y - xs =
                (1 - η * (selSigmoid (ξ ^ 2) - π) -
                  2 * η * ξ ^ 2 * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)))) * (y - xs) := by
              rw [hfix] at hslope
              have hne : y - xs ≠ 0 := by linarith only [hgt]
              rw [eq_div_iff hne] at hslope
              linarith only [hslope]
            have hs1 : selSigmoid (ξ ^ 2) < 1 := (selSigmoid_bounds (ξ ^ 2)).2
            have hq := mul_selSigmoid_deriv_le_quarter (sq_nonneg ξ)
            have hderiv_lo : -(3 / (2 * π) - 2) ≤
                1 - η * (selSigmoid (ξ ^ 2) - π) -
                  2 * η * ξ ^ 2 * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2))) := by
              have h1 : η * (selSigmoid (ξ ^ 2) - π) ≤ η * (1 - π) :=
                mul_le_mul_of_nonneg_left (by linarith only [hs1]) hη0.le
              have h2 : 2 * η * (ξ ^ 2 * (selSigmoid (ξ ^ 2) * (1 - selSigmoid (ξ ^ 2)))) ≤ η / 2 := by
                have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * η); linarith only [this]
              have hterm : η * (3 / 2 - π) ≤ (1 / π) * (3 / 2 - π) :=
                mul_le_mul_of_nonneg_right hη_hi (by linarith only [hπ1])
              have hrew : (1 / π) * (3 / 2 - π) = 3 / (2 * π) - 1 := by field_simp [hπ0.ne']
              linarith only [h1, h2, hterm, hrew]
            have hρ_ge : 3 / (2 * π) - 2 ≤ ρ := le_trans (le_max_right 0 _) (le_max_right _ _)
            rw [hfeq]
            exact mul_le_mul_of_nonneg_right (by linarith only [hderiv_lo, hρ_ge]) (by linarith only [hgt])
          rw [abs_of_pos (by linarith only [hgt] : 0 < y - xs), abs_le]
          exact ⟨by linarith only [hlower], le_trans hupper
            (mul_le_mul_of_nonneg_right (le_max_left (1 - γlo) (max 0 (3 / (2 * π) - 2)))
              (by linarith only [hgt]))⟩
      have hpert : ∀ t : ℕ, |x (t + 1) - xs| ≤ ρ * |x t - xs| + (η * Bu / 32) * (uv t).2 ^ 2 :=
        fun t => by
          have hδ_eq : δ t = (x t) ^ 2 - (uv t).2 ^ 2 / 4 := by
            have hd := (factoredDup_uv_decoupling p r η (st t)).2.1
            rw [← huv_eq t] at hd
            change δ t = ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 at hd
            rw [hd]; dsimp only [x]; rw [div_pow, sq_abs]; ring
          have hx_step : x (t + 1) = factoredBalStep p r η (x t) +
              η * x t * (selSigmoid ((x t) ^ 2) - selSigmoid (δ t)) := by
            dsimp only [x]
            rw [(huv_step t).1, abs_mul, abs_of_pos (h1m_pos t)]
            dsimp only [factoredBalStep, g]; ring
          have hlip := selSigmoid_lip_quarter ((x t) ^ 2) (δ t)
          have hsub : |(x t) ^ 2 - δ t| = (uv t).2 ^ 2 / 4 := by
            rw [hδ_eq, show (x t) ^ 2 - ((x t) ^ 2 - (uv t).2 ^ 2 / 4) = (uv t).2 ^ 2 / 4 by ring,
              abs_of_nonneg (by positivity)]
          rw [hsub] at hlip
          have hxt_nn : 0 ≤ x t := by dsimp only [x]; positivity
          have hxt_le : x t ≤ Bu / 2 := by dsimp only [x]; linarith [(hbox t).1]
          have hper : |η * x t * (selSigmoid ((x t) ^ 2) - selSigmoid (δ t))| ≤
              (η * Bu / 32) * (uv t).2 ^ 2 := by
            rw [abs_mul, abs_of_nonneg (mul_nonneg hη0.le hxt_nn)]
            have h1 : η * x t ≤ η * (Bu / 2) := mul_le_mul_of_nonneg_left hxt_le hη0.le
            have h2 := mul_le_mul h1 hlip (abs_nonneg _) (by positivity)
            linarith only [h2]
          have htri : |x (t + 1) - xs| ≤ |factoredBalStep p r η (x t) - xs| +
              |η * x t * (selSigmoid ((x t) ^ 2) - selSigmoid (δ t))| := by
            rw [hx_step, show factoredBalStep p r η (x t) +
              η * x t * (selSigmoid ((x t) ^ 2) - selSigmoid (δ t)) - xs =
              (factoredBalStep p r η (x t) - xs) +
              η * x t * (selSigmoid ((x t) ^ 2) - selSigmoid (δ t)) by ring]
            exact abs_add_le _ _
          linarith [hbal_contract (x t) (hx_mem t), hper]
      have hb_lim : Tendsto (fun t : ℕ => (η * Bu / 32) * (uv t).2 ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
          (hv_lim.pow 2).const_mul (η * Bu / 32)
      have hdist_lim : Tendsto (fun t : ℕ => |x t - xs|) atTop (𝓝 0) :=
        tendsto_zero_of_contractive_plus_vanishing hρ0 hρ1 (fun _ => abs_nonneg _) hpert hb_lim
      have hu_abs_lim : Tendsto (fun t : ℕ => |(uv t).1|) atTop (𝓝 (2 * xs)) := by
        have hx_lim : Tendsto x atTop (𝓝 xs) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simpa only [Real.norm_eq_abs] using hdist_lim
        simpa only [x, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx_lim.const_mul 2
      set su : ℝ := if 0 ≤ u₀ then 1 else -1
      set us : ℝ := su * (2 * xs)
      have hus_lim : Tendsto (fun t : ℕ => (uv t).1) atTop (𝓝 us) := by
        rcases hu_sign with hnn | hnp
        · have hsu : su = 1 := if_pos (hnn 0)
          rw [show us = su * (2 * xs) from rfl, hsu, one_mul]
          exact hu_abs_lim.congr (fun t => abs_of_nonneg (hnn t))
        · have hsu : su = -1 := if_neg (not_le.mpr (lt_of_le_of_ne (hnp 0) hu₀))
          rw [show us = su * (2 * xs) from rfl, hsu, neg_one_mul]
          exact hu_abs_lim.neg.congr (fun t => by rw [abs_of_nonpos (hnp t), neg_neg])
      have hsu_sq : su ^ 2 = 1 := by dsimp only [su]; split_ifs <;> norm_num
      have hus_δ : (us ^ 2 - (0 : ℝ) ^ 2) / 4 = δs := by
        dsimp only [us]; rw [mul_pow, hsu_sq, one_mul, mul_pow, Real.sq_sqrt hδs_pos.le]; ring
      exact ⟨us, 0, hus_lim, hv_lim, hus_δ, by simp, by simp⟩
  obtain ⟨us, vs, hus_lim, hvs_lim, hus_δ, hus_c_le, hus_c_sgn⟩ := hmain
  set αs : ℝ := (us + vs) / 2
  set ws : ℝ := (us - vs) / 2
  have hst_lim : Tendsto st atTop (𝓝 (αs, ws)) := by
    have h1 : Tendsto (fun t => fromUV (uv t)) atTop (𝓝 (fromUV (us, vs))) :=
      (((continuous_fst.add continuous_snd).div_const 2).prodMk
        ((continuous_fst.sub continuous_snd).div_const 2)).continuousAt.tendsto.comp
        (hus_lim.prodMk_nhds hvs_lim)
    exact h1.congr (fun t => by rw [huv_eq t, fromUV_toUV])
  have hαw : αs * ws = δs := by dsimp only [αs, ws]; linarith [hus_δ]
  have hc_eq_uv : αs ^ 2 - ws ^ 2 = us * vs := by dsimp only [αs, ws]; ring
  have hδ_lim : Tendsto δ atTop (𝓝 δs) := by
    rw [← hαw]
    exact (continuous_fst.continuousAt.tendsto.comp hst_lim).mul
      (continuous_snd.continuousAt.tendsto.comp hst_lim)
  have hc_lim : Tendsto c atTop (𝓝 (αs ^ 2 - ws ^ 2)) :=
    ((continuous_fst.continuousAt.tendsto.comp hst_lim).pow 2).sub
      ((continuous_snd.continuousAt.tendsto.comp hst_lim).pow 2)
  exact ⟨αs, ws, hαw, by rwa [hc_eq_uv], by rwa [hc_eq_uv], hst_lim, hδ_lim, hc_lim,
    hloss_of_δ hδ_lim⟩

set_option maxHeartbeats 400000 in
/-- **Dynamic EoS Self-Balancing Cap**: under `0 < η ≤ 1 / π` and `α₀ + w₀ ≠ 0`, any
trajectory that never lands strictly on the zero-gradient hyperbola (`∀ t, α_t w_t ≠ δ*`)
MUST erase imbalance down into the `M49` stable band `η ≤ η_c(c*)`, i.e.,
`c*² ≤ (2 / (η π (1 - π)))² - 4 δ*²`. -/
theorem factoredDup_self_balancing_eos_cap {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / (p / (p + r))) (st₀ : ℝ × ℝ)
    (hu₀ : st₀.1 + st₀.2 ≠ 0)
    (hnever : ∀ t : ℕ, ((factoredDupGDStep p r η)^[t] st₀).1 *
      ((factoredDupGDStep p r η)^[t] st₀).2 ≠ Real.log (p / r)) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let st := fun t : ℕ => (factoredDupGDStep p r η)^[t] st₀
    ∃ cStar : ℝ,
      Tendsto (fun t => (st t).1 ^ 2 - (st t).2 ^ 2) atTop (𝓝 cStar) ∧
      η ≤ 2 / (Real.sqrt (cStar ^ 2 + 4 * δs ^ 2) * (π * (1 - π))) ∧
      cStar ^ 2 ≤ (2 / (η * (π * (1 - π)))) ^ 2 - 4 * δs ^ 2 := by
  intro π δs st
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  obtain ⟨αs, ws, hαw, _, _, hst_lim, hδ_lim, hc_lim, _⟩ :=
    factoredDup_global_self_balancing_conv hr hrp hη0 hη_hi st₀ hu₀
  set cStar : ℝ := αs ^ 2 - ws ^ 2
  set SStar : ℝ := Real.sqrt (cStar ^ 2 + 4 * δs ^ 2)
  have hSStar_eq : SStar = αs ^ 2 + ws ^ 2 := by
    dsimp only [SStar, cStar]
    rw [show (αs ^ 2 - ws ^ 2) ^ 2 + 4 * δs ^ 2 = (αs ^ 2 + ws ^ 2) ^ 2 by
      have h : δs = αs * ws := hαw.symm; rw [h]; ring]
    exact Real.sqrt_sq (by positivity)
  have hSStar_pos : 0 < SStar := by
    dsimp only [SStar]; exact Real.sqrt_pos.mpr (by positivity)
  have hη_le : η ≤ 2 / (SStar * (π * (1 - π))) := by
    by_contra hgt
    push_neg at hgt
    have hmul_gt : 2 < η * SStar * (π * (1 - π)) := by
      have h := (div_lt_iff₀ (mul_pos hSStar_pos hπp)).mp hgt; linarith
    set γ : ℝ := (η * SStar * (π * (1 - π)) - 2) / 2
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
    have htarget : 2 + γ < η * SStar * (π * (1 - π)) := by dsimp only [γ]; linarith
    let δ := fun t : ℕ => (st t).1 * (st t).2
    let S := fun t : ℕ => (st t).1 ^ 2 + (st t).2 ^ 2
    let g := fun t : ℕ => selSigmoid (δ t) - π
    have hS_lim : Tendsto S atTop (𝓝 SStar) := by
      rw [hSStar_eq]
      exact ((continuous_fst.continuousAt.tendsto.comp hst_lim).pow 2).add
        ((continuous_snd.continuousAt.tendsto.comp hst_lim).pow 2)
    have hsig_star : selSigmoid δs = π := selSigmoid_at_log' hp hr
    have hg_lim : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (fun t => selSigmoid (δ t)) atTop (𝓝 (selSigmoid δs)) :=
        (hasDerivAt_selSigmoid δs).continuousAt.tendsto.comp hδ_lim
      rw [hsig_star] at h1
      simpa only [sub_self] using h1.sub_const π
    have hSd_lim : Tendsto (fun t => S t - η * g t * δ t) atTop (𝓝 SStar) := by
      simpa only [mul_zero, zero_mul, sub_zero] using
        hS_lim.sub ((hg_lim.const_mul η).mul hδ_lim)
    have hsd_cont : Continuous (fun x : ℝ => selSigmoid x * (1 - selSigmoid x)) :=
      (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_selSigmoid x).continuousAt).mul
        (continuous_const.sub (continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_selSigmoid x).continuousAt))
    -- Lower bound `sd(ξ)` for all `ξ` between `δ t` and `δs` by continuity at `δs`
    have hmid : (2 + γ) / (η * SStar * (π * (1 - π))) < 1 :=
      (div_lt_one (by linarith)).mpr htarget
    set θ : ℝ := Real.sqrt ((2 + γ) / (η * SStar * (π * (1 - π))))
    have hθ0 : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    have hθ1 : θ < 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
      exact Real.sqrt_lt_sqrt (by positivity) hmid
    set rSd : ℝ := θ * (π * (1 - π))
    set rS : ℝ := θ * SStar
    have hrS_pos : 0 < rS := by positivity
    have hr_bd : 2 + γ ≤ η * rSd * rS := by
      have hθsq : θ ^ 2 = (2 + γ) / (η * SStar * (π * (1 - π))) := Real.sq_sqrt (by positivity)
      have heq : 2 + γ = θ ^ 2 * (η * SStar * (π * (1 - π))) := by
        rw [hθsq]; field_simp [hη0.ne', hSStar_pos.ne', hπ0.ne', (by linarith : 1 - π ≠ 0)]
      dsimp only [rSd, rS]; linarith
    have hsd_lt : rSd < π * (1 - π) := by dsimp only [rSd]; nlinarith
    have hS_lt : rS < SStar := by dsimp only [rS]; nlinarith
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp (hsd_cont.continuousAt (x := δs))
      (π * (1 - π) - rSd) (by linarith)
    have hδ_ev : ∀ᶠ t in atTop, dist (δ t) δs < ε₁ :=
      (Metric.tendsto_atTop.mp hδ_lim ε₁ hε₁_pos).elim fun N hN =>
        eventually_atTop.mpr ⟨N, fun t ht => hN t ht⟩
    have hS_ev : ∀ᶠ t in atTop, rS ≤ S t - η * g t * δ t :=
      (Metric.tendsto_atTop.mp hSd_lim (SStar - rS) (by linarith)).elim fun N hN =>
        eventually_atTop.mpr ⟨N, fun t ht => by
          have h := hN t ht; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hδ_ev.and hS_ev)
    have hgrow : ∀ t ≥ T₀, (1 + γ) * |δ t - δs| ≤ |δ (t + 1) - δs| := fun t ht => by
      obtain ⟨hd_close, hS_ge⟩ := hT₀ t ht
      have hne : δ t ≠ δs := hnever t
      have hmvt : ∃ ξ : ℝ, dist ξ δs < ε₁ ∧ g t = selSigmoid ξ * (1 - selSigmoid ξ) * (δ t - δs) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope selSigmoid
            (fun z => selSigmoid z * (1 - selSigmoid z)) hlt
            (fun z _ => (hasDerivAt_selSigmoid z).continuousAt.continuousWithinAt)
            (fun z _ => hasDerivAt_selSigmoid z)
          have hξc : dist ξ δs < ε₁ := by
            rw [Real.dist_eq] at hd_close ⊢
            rw [abs_of_neg (by linarith [hξ.2])]; rw [abs_of_neg (by linarith)] at hd_close
            linarith [hξ.1]
          refine ⟨ξ, hξc, ?_⟩
          dsimp only [g]; rw [← hsig_star]
          have : δs - δ t ≠ 0 := by linarith
          field_simp [this] at hslope; linarith
        · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope selSigmoid
            (fun z => selSigmoid z * (1 - selSigmoid z)) hgt
            (fun z _ => (hasDerivAt_selSigmoid z).continuousAt.continuousWithinAt)
            (fun z _ => hasDerivAt_selSigmoid z)
          have hξc : dist ξ δs < ε₁ := by
            rw [Real.dist_eq] at hd_close ⊢
            rw [abs_of_pos (by linarith [hξ.1])]; rw [abs_of_pos (by linarith)] at hd_close
            linarith [hξ.2]
          refine ⟨ξ, hξc, ?_⟩
          dsimp only [g]; rw [← hsig_star]
          have : δ t - δs ≠ 0 := by linarith
          field_simp [this] at hslope; linarith
      obtain ⟨ξ, hξc, hg_eq⟩ := hmvt
      have hsd_ξ : rSd ≤ selSigmoid ξ * (1 - selSigmoid ξ) := by
        have h := hε₁ hξc; rw [Real.dist_eq, hsig_star] at h; linarith [(abs_lt.mp h).1]
      have hfac_ge : 2 + γ ≤ η * (selSigmoid ξ * (1 - selSigmoid ξ)) * (S t - η * g t * δ t) := by
        have h1 : η * rSd ≤ η * (selSigmoid ξ * (1 - selSigmoid ξ)) :=
          mul_le_mul_of_nonneg_left hsd_ξ hη0.le
        have hsd_ξ_nn : 0 ≤ selSigmoid ξ * (1 - selSigmoid ξ) := by
          obtain ⟨h0, h1s⟩ := selSigmoid_bounds ξ; exact mul_nonneg h0.le (by linarith)
        calc 2 + γ ≤ η * rSd * rS := hr_bd
          _ ≤ η * (selSigmoid ξ * (1 - selSigmoid ξ)) * (S t - η * g t * δ t) :=
              mul_le_mul h1 hS_ge hrS_pos.le (mul_nonneg hη0.le hsd_ξ_nn)
      have hstep : δ (t + 1) - δ t = -(η * g t) * (S t - η * g t * δ t) := by
        have hm := (factoredDup_macro_identities p r η (st t)).2.2.2
        simpa only [δ, S, g, π, st, Function.iterate_succ_apply'] using hm
      have hrew : δ (t + 1) - δs =
          (1 - η * (selSigmoid ξ * (1 - selSigmoid ξ)) * (S t - η * g t * δ t)) * (δ t - δs) := by
        rw [show δ (t + 1) - δs = (δ (t + 1) - δ t) + (δ t - δs) by ring, hstep, hg_eq]; ring
      have hneg_fac : 1 - η * (selSigmoid ξ * (1 - selSigmoid ξ)) * (S t - η * g t * δ t) < 0 := by
        linarith only [hfac_ge, hγ_pos]
      rw [hrew, abs_mul, abs_of_neg hneg_fac]
      exact mul_le_mul_of_nonneg_right (by linarith only [hfac_ge]) (abs_nonneg (δ t - δs))
    have hind : ∀ k : ℕ, (1 + γ) ^ k * |δ T₀ - δs| ≤ |δ (T₀ + k) - δs| := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
          calc (1 + γ) ^ (k + 1) * |δ T₀ - δs|
              = (1 + γ) * ((1 + γ) ^ k * |δ T₀ - δs|) := by ring
            _ ≤ (1 + γ) * |δ (T₀ + k) - δs| := mul_le_mul_of_nonneg_left ih (by linarith only [hγ_pos])
            _ ≤ |δ (T₀ + k + 1) - δs| := hgrow (T₀ + k) (Nat.le_add_right T₀ k)
            _ = |δ (T₀ + (k + 1)) - δs| := by ring_nf
    have h0_pos : 0 < |δ T₀ - δs| := abs_pos.mpr (sub_ne_zero.mpr (hnever T₀))
    have hlim0 : Tendsto (fun k : ℕ => |δ (T₀ + k) - δs|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => δ (T₀ + k)) atTop (𝓝 δs) :=
        (hδ_lim.comp (tendsto_add_atTop_nat T₀)).congr (fun k => by
          change δ (k + T₀) = δ (T₀ + k); rw [Nat.add_comm])
      simpa only [sub_self, abs_zero] using (h1.sub_const δs).abs
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim0) |δ T₀ - δs| h0_pos
    have hK_lt : |δ (T₀ + K) - δs| < |δ T₀ - δs| := by
      have h := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at h; exact h
    have hpow_ge : 1 ≤ (1 + γ) ^ K := one_le_pow₀ (by linarith only [hγ_pos])
    have h1 : |δ T₀ - δs| ≤ (1 + γ) ^ K * |δ T₀ - δs| := le_mul_of_one_le_left h0_pos.le hpow_ge
    linarith only [h1, hind K, hK_lt]
  have hc_cap : cStar ^ 2 ≤ (2 / (η * (π * (1 - π)))) ^ 2 - 4 * δs ^ 2 := by
    have h1 : η * (SStar * (π * (1 - π))) ≤ 2 := (le_div_iff₀ (mul_pos hSStar_pos hπp)).mp hη_le
    have h2 : SStar ≤ 2 / (η * (π * (1 - π))) := (le_div_iff₀ (mul_pos hη0 hπp)).mpr (by linarith)
    have hsq : SStar ^ 2 = cStar ^ 2 + 4 * δs ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hSStar_pos.le]
  exact ⟨cStar, hc_lim, hη_le, hc_cap⟩

/-! ### 3. Exact Critical Imbalance Blowup at `η_* = 1 / √(π (1 - π)) < η_c(0)` -/

/-- Exact 2-step algebraic cancellation at the critical imbalance-blowup step size
`η_* = 1 / √(π (1 - π))`: both `|u|` and `|v|` share the exact asymptotic multiplier
`γ = η_* (2 π - 1)`, which exceeds `1` iff `π > (5 + √5) / 10`. -/
theorem factoredDup_critical_imbalance_algebra {π : ℝ} (hπ0 : 0 < π) (hπ1 : π < 1) :
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let γ := ηs * (2 * π - 1)
    ηs ^ 2 * (π * (1 - π)) = 1 ∧
    (1 + ηs * π) * (1 - ηs * (1 - π)) = γ ∧
    (ηs * π - 1) * (1 + ηs * (1 - π)) = γ ∧
    ((1 / 2 : ℝ) < π → 1 < ηs * π ∧ ηs * (1 - π) < 1) ∧
    ((5 + Real.sqrt 5) / 10 < π → 1 < γ) := by
  intro ηs γ
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 (by linarith)
  have hsq : ηs ^ 2 * (π * (1 - π)) = 1 := by
    dsimp only [ηs]; rw [div_pow, one_pow, Real.sq_sqrt hπp.le]
    field_simp [hπ0.ne', (by linarith : 1 - π ≠ 0)]
  have h1 : (1 + ηs * π) * (1 - ηs * (1 - π)) = γ := by dsimp only [γ]; linarith [hsq]
  have h2 : (ηs * π - 1) * (1 + ηs * (1 - π)) = γ := by dsimp only [γ]; linarith [hsq]
  have h3 : (1 / 2 : ℝ) < π → 1 < ηs * π ∧ ηs * (1 - π) < 1 := fun hgt => by
    have hηs_pos : 0 < ηs := by positivity
    constructor
    · have : 1 < (ηs * π) ^ 2 := by nlinarith [hsq]
      nlinarith
    · have : (ηs * (1 - π)) ^ 2 < 1 := by nlinarith [hsq]
      nlinarith
  have h4 : (5 + Real.sqrt 5) / 10 < π → 1 < γ := fun hgt => by
    have hlin : Real.sqrt 5 < 10 * π - 5 := by linarith
    have hsq5 : (5 : ℝ) < (10 * π - 5) ^ 2 := by
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
      nlinarith [Real.sqrt_nonneg 5]
    have hγ_sq : 1 < γ ^ 2 := by
      dsimp only [γ]
      have hquad : π * (1 - π) < (2 * π - 1) ^ 2 := by linarith
      have hηs2 : 0 < ηs ^ 2 := by positivity
      calc (1 : ℝ) = ηs ^ 2 * (π * (1 - π)) := hsq.symm
        _ < ηs ^ 2 * (2 * π - 1) ^ 2 := mul_lt_mul_of_pos_left hquad hηs2
        _ = (ηs * (2 * π - 1)) ^ 2 := by ring
    have hγ_pos : 0 < γ := by
      dsimp only [γ]
      exact mul_pos (by positivity) (by nlinarith [Real.sqrt_nonneg 5])
    nlinarith
  exact ⟨hsq, h1, h2, h3, h4⟩

set_option maxHeartbeats 1200000 in
/-- **General Critical Imbalance Blowup Theorem**: for ALL `0 < r < p` with
`π = p / (p + r) > (5 + √5) / 10`, at `η_* = 1 / √(π (1 - π)) < η_c(0)`, for ANY ratio
window `1 < r_a ≤ r_b < (1 + η_* π) / (η_* π - 1)`, there exists an explicit threshold `U₀ > 0`
such that EVERY `(u₀, v₀)` with `|u₀| ≥ U₀` and `r_a |u₀| ≤ |v₀| ≤ r_b |u₀|` preserves
the ratio cone forever, grows geometrically at rate `((1 + γ) / 2)^k`, and drives
`|c_{2k}| → +∞`, `δ_{2k} → -∞`, `δ_{2k+1} → +∞`, and `dupLogitCE p r (δ_{2k}) → +∞`. -/
theorem factoredDup_critical_imbalance_blowup {p r ra rb : ℝ}
    (hr : 0 < r) (hrp : r < p) (hπ_hi : (5 + Real.sqrt 5) / 10 < p / (p + r))
    (hra : 1 < ra) (hrab : ra ≤ rb)
    (hrb : rb < (1 + (1 / Real.sqrt ((p / (p + r)) * (1 - p / (p + r)))) * (p / (p + r))) /
      ((1 / Real.sqrt ((p / (p + r)) * (1 - p / (p + r)))) * (p / (p + r)) - 1)) :
    let π := p / (p + r)
    let ηs := 1 / Real.sqrt (π * (1 - π))
    let γ := ηs * (2 * π - 1)
    let γlo := (1 + γ) / 2
    1 < γ ∧
    ηs < 1 / (Real.log (p / r) * (π * (1 - π))) ∧
    ∃ U₀ : ℝ, 0 < U₀ ∧
      ∀ u₀ v₀ : ℝ, U₀ ≤ |u₀| → ra * |u₀| ≤ |v₀| → |v₀| ≤ rb * |u₀| →
        let st := fun t : ℕ => (factoredDupGDStep p r ηs)^[t] (fromUV (u₀, v₀))
        let uv := fun t : ℕ => (factoredUVStep p r ηs)^[t] (u₀, v₀)
        (∀ k : ℕ, U₀ * γlo ^ k ≤ |(uv (2 * k)).1|) ∧
        (∀ k : ℕ, (1 + ra) / 2 * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| ∧
          |(uv (2 * k)).2| ≤ rb * |(uv (2 * k)).1|) ∧
        Tendsto (fun k : ℕ => |(st (2 * k)).1 ^ 2 - (st (2 * k)).2 ^ 2|) atTop atTop ∧
        Tendsto (fun k : ℕ => (st (2 * k)).1 * (st (2 * k)).2) atTop atBot ∧
        Tendsto (fun k : ℕ => (st (2 * k + 1)).1 * (st (2 * k + 1)).2) atTop atTop ∧
        Tendsto (fun k : ℕ => dupLogitCE p r ((st (2 * k)).1 * (st (2 * k)).2)) atTop atTop := by
  intro π ηs γ γlo
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have hπ1 : π < 1 := (div_lt_one hpr).mpr (by linarith)
  have hπ_gt : (1 / 2 : ℝ) < π := by
    have hs5 : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hηs_pos : 0 < ηs := by
    dsimp only [ηs]; exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos hπ0 (by linarith)))
  obtain ⟨_hηs_sq, ham_ap, hbm_bp, hpair_fn, hγ_gt1⟩ :=
    factoredDup_critical_imbalance_algebra hπ0 hπ1
  obtain ⟨hηπ_gt1, hη1m_lt1⟩ := hpair_fn hπ_gt
  have hγ_gt : 1 < γ := hγ_gt1 hπ_hi
  have hηs_lt_eos : ηs < 1 / (Real.log (p / r) * (π * (1 - π))) :=
    (factoredDup_step_thresholds_lt_eos hr hrp).2.1
  set am : ℝ := 1 + ηs * π
  set bm : ℝ := ηs * π - 1
  set ap : ℝ := 1 - ηs * (1 - π)
  set bp : ℝ := 1 + ηs * (1 - π)
  have ham_gt2 : 2 < am := by dsimp only [am]; linarith
  have hbm_pos : 0 < bm := by dsimp only [bm]; linarith
  have hap_pos : 0 < ap := by dsimp only [ap]; linarith
  have hbp_gt1 : 1 < bp := by dsimp only [bp]; linarith [mul_pos hηs_pos (by linarith : 0 < 1 - π)]
  have hbm_lt_am : bm < am := by dsimp only [bm, am]; linarith
  have hγlo_gt1 : 1 < γlo := by dsimp only [γlo]; linarith
  set rIn : ℝ := (1 + ra) / 2
  set gap : ℝ := ra - rIn
  have hgap_pos : 0 < gap := by dsimp only [gap, rIn]; linarith
  have hrIn_gt1 : 1 < rIn := by dsimp only [rIn]; linarith
  set θ : ℝ := (bm / am) * rb
  have hθ_pos : 0 < θ := mul_pos (div_pos hbm_pos (by linarith)) (by linarith)
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    have hmul := (lt_div_iff₀ hbm_pos).mp hrb
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    linarith [hmul]
  set c₁ : ℝ := min ((rIn ^ 2 - 1) / 4) ((1 - θ ^ 2) / 4)
  have hc₁_pos : 0 < c₁ := lt_min (by nlinarith) (by nlinarith)
  set δ : ℝ := min (bm / 2) (min (ap / 2) (min 1 ((γ - γlo) / ap)))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith) (lt_min one_pos
      (div_pos (by dsimp only [γlo]; linarith) hap_pos)))
  have hδ_bm : δ ≤ bm / 2 := min_le_left _ _
  have hδ_ap : δ ≤ ap / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_1 : δ ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_γ : δ * ap ≤ γ - γlo :=
    (le_div_iff₀ hap_pos).mp
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  set q : ℝ := γlo⁻¹
  have hq_pos : 0 < q := inv_pos.mpr (by linarith)
  have hq_lt1 : q < 1 := inv_lt_one_of_one_lt₀ hγlo_gt1
  set K : ℝ := 1 / bm + 1 / bp + 1 / ap
  have hK_pos : 0 < K := by positivity
  set M : ℝ := max (ηs / δ) (rb * K * ηs / (gap * (1 - q)))
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set U₀ : ℝ := Real.sqrt (Real.sqrt M / c₁) + 1
  have hU₀_pos : 0 < U₀ := by positivity
  have hU₀_big : M ≤ (c₁ * U₀ ^ 2) ^ 2 := by
    have h1 : Real.sqrt (Real.sqrt M / c₁) ≤ U₀ := by dsimp only [U₀]; linarith
    have h2 : Real.sqrt M / c₁ ≤ U₀ ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have h3 : Real.sqrt M ≤ c₁ * U₀ ^ 2 := by linarith [(div_le_iff₀ hc₁_pos).mp h2]
    have h4 := mul_self_le_mul_self (Real.sqrt_nonneg _) h3
    rwa [Real.mul_self_sqrt hM_pos.le, ← sq] at h4
  refine ⟨hγ_gt, hηs_lt_eos, U₀, hU₀_pos, fun u₀ v₀ hu0_ge hv0_lo hv0_hi => ?_⟩
  set st := fun t : ℕ => (factoredDupGDStep p r ηs)^[t] (fromUV (u₀, v₀))
  set uv := fun t : ℕ => (factoredUVStep p r ηs)^[t] (u₀, v₀)
  have huv_eq : ∀ t : ℕ, toUV (st t) = uv t := fun t => by
    dsimp only [st, uv]; rw [toUV_iterate, toUV_fromUV]
  have hδ_uv : ∀ t : ℕ, (st t).1 * (st t).2 = ((uv t).1 ^ 2 - (uv t).2 ^ 2) / 4 := fun t => by
    have := (factoredDup_uv_decoupling p r ηs (st t)).2.1; rwa [huv_eq t] at this
  have hc_uv : ∀ t : ℕ, (st t).1 ^ 2 - (st t).2 ^ 2 = (uv t).1 * (uv t).2 := fun t => by
    have := (factoredDup_uv_decoupling p r ηs (st t)).2.2.1; rwa [huv_eq t] at this
  -- Inductive 2-step invariant at `k`
  have hind : ∀ k : ℕ,
      U₀ * γlo ^ k ≤ |(uv (2 * k)).1| ∧
      (rIn + gap * q ^ k) * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| ∧
      |(uv (2 * k)).2| ≤ rb * |(uv (2 * k)).1| ∧
      (st (2 * k)).1 * (st (2 * k)).2 ≤ -(c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ∧
      c₁ * U₀ ^ 2 * γlo ^ (2 * k) ≤ (st (2 * k + 1)).1 * (st (2 * k + 1)).2 := fun k => by
    -- Helper proving the core 3 bounds by induction, then deriving the `δ` bounds
    have hcore : ∀ k : ℕ,
        U₀ * γlo ^ k ≤ |(uv (2 * k)).1| ∧
        (rIn + gap * q ^ k) * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| ∧
        |(uv (2 * k)).2| ≤ rb * |(uv (2 * k)).1| := fun k => by
      induction k with
      | zero =>
          refine ⟨by simpa using hu0_ge, ?_, by simpa using hv0_hi⟩
          simpa only [pow_zero, mul_one, show rIn + gap = ra by dsimp only [gap]; ring] using hv0_lo
      | succ k ih =>
          obtain ⟨hu_ge, hv_lo, hv_hi⟩ := ih
          set u := (uv (2 * k)).1
          set v := (uv (2 * k)).2
          have hu_pos : 0 < |u| := lt_of_lt_of_le (by positivity) hu_ge
          set d₀ := (u ^ 2 - v ^ 2) / 4
          have hq_nn : 0 ≤ gap * q ^ k := by positivity
          have hr_ge_rIn : rIn ≤ |v| / |u| := by
            rw [le_div_iff₀ hu_pos]
            nlinarith only [hv_lo, hq_nn, hu_pos]
          have hr_le_rb : |v| / |u| ≤ rb := (div_le_iff₀ hu_pos).mpr hv_hi
          have hD_le_d₀ : c₁ * U₀ ^ 2 * γlo ^ (2 * k) ≤ -d₀ := by
            have hu2 : (U₀ * γlo ^ k) ^ 2 ≤ u ^ 2 := by
              rw [← sq_abs u]; exact pow_le_pow_left₀ (by positivity) hu_ge 2
            have hv2 : rIn ^ 2 * u ^ 2 ≤ v ^ 2 := by
              have h1 : rIn * |u| ≤ |v| := (le_div_iff₀ hu_pos).mp hr_ge_rIn
              have := pow_le_pow_left₀ (by positivity) h1 2
              simpa only [mul_pow, sq_abs] using this
            calc c₁ * U₀ ^ 2 * γlo ^ (2 * k)
                = c₁ * (U₀ ^ 2 * γlo ^ (2 * k)) := by ring
              _ ≤ ((rIn ^ 2 - 1) / 4) * (U₀ ^ 2 * γlo ^ (2 * k)) :=
                  mul_le_mul_of_nonneg_right (min_le_left ((rIn ^ 2 - 1) / 4) ((1 - θ ^ 2) / 4))
                    (mul_nonneg (sq_nonneg U₀) (pow_nonneg (by linarith only [hγlo_gt1]) (2 * k)))
              _ = ((rIn ^ 2 - 1) / 4) * (U₀ * γlo ^ k) ^ 2 := by
                  rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring]
              _ ≤ ((rIn ^ 2 - 1) / 4) * u ^ 2 :=
                  mul_le_mul_of_nonneg_left hu2 (by nlinarith only [hrIn_gt1])
              _ ≤ (v ^ 2 - u ^ 2) / 4 := by linarith only [hv2]
              _ = -d₀ := by dsimp only [d₀]; ring
          set eps₁ := selSigmoid d₀
          set e₁ := ηs * eps₁
          have heps₁_pos : 0 < eps₁ := (selSigmoid_bounds d₀).1
          have heps₁_le : eps₁ ≤ 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by
            have hD_pos : 0 < c₁ * U₀ ^ 2 * γlo ^ (2 * k) := by positivity
            calc eps₁ = selSigmoid d₀ := rfl
              _ ≤ selSigmoid (-(c₁ * U₀ ^ 2 * γlo ^ (2 * k))) :=
                  selSigmoid_strictMono''.monotone (by linarith)
              _ ≤ Real.exp (-(c₁ * U₀ ^ 2 * γlo ^ (2 * k))) := selSigmoid_neg_le_exp _
              _ = (Real.exp (c₁ * U₀ ^ 2 * γlo ^ (2 * k)))⁻¹ := Real.exp_neg _
              _ ≤ ((c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2)⁻¹ :=
                  inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
              _ = 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := (one_div _).symm
          have hD_sq_ge : M ≤ (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by
            have hpow : 1 ≤ γlo ^ (2 * k) := one_le_pow₀ hγlo_gt1.le
            have : c₁ * U₀ ^ 2 ≤ c₁ * U₀ ^ 2 * γlo ^ (2 * k) :=
              le_mul_of_one_le_right (mul_nonneg hc₁_pos.le (sq_nonneg U₀)) hpow
            exact le_trans hU₀_big (pow_le_pow_left₀ (by positivity) this 2)
          have he₁_le_δ : e₁ ≤ δ := by
            have hM1 : ηs / δ ≤ M := le_max_left _ _
            have hD2 : ηs / δ ≤ (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := le_trans hM1 hD_sq_ge
            calc e₁ = ηs * eps₁ := rfl
              _ ≤ ηs * (1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2) :=
                  mul_le_mul_of_nonneg_left heps₁_le hηs_pos.le
              _ = ηs / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by ring
              _ ≤ ηs / (ηs / δ) :=
                  div_le_div_of_nonneg_left hηs_pos.le (by positivity) hD2
              _ = δ := by field_simp [hηs_pos.ne', hδ_pos.ne']
          have he₁_pos : 0 < e₁ := mul_pos hηs_pos heps₁_pos
          have hstep1 : uv (2 * k + 1) = ((am - e₁) * u, -(bm - e₁) * v) := by
            dsimp only [uv]
            rw [show 2 * k + 1 = (2 * k).succ by rfl, Function.iterate_succ_apply']
            dsimp only [factoredUVStep, u, v, d₀, am, bm, e₁, eps₁]; ext <;> ring
          set u₁ := (uv (2 * k + 1)).1
          set v₁ := (uv (2 * k + 1)).2
          have hu₁_abs : |u₁| = (am - e₁) * |u| := by
            rw [show u₁ = (am - e₁) * u from congrArg Prod.fst hstep1,
              abs_mul, abs_of_pos (by linarith)]
          have hv₁_abs : |v₁| = (bm - e₁) * |v| := by
            rw [show v₁ = -(bm - e₁) * v from congrArg Prod.snd hstep1,
              abs_mul, abs_neg, abs_of_pos (by linarith)]
          have hv₁_le_θ : |v₁| ≤ θ * |u₁| := by
            rw [hv₁_abs, hu₁_abs]
            have hrat : (bm - e₁) / (am - e₁) ≤ bm / am := by
              rw [div_le_div_iff₀ (by linarith only [hbm_pos, he₁_le_δ, hδ_bm, hbm_lt_am]) (by linarith only [hbm_pos, hbm_lt_am])]
              nlinarith only [he₁_pos, hbm_lt_am]
            have hmul : (bm - e₁) * |v| ≤ (bm - e₁) * (rb * |u|) :=
              mul_le_mul_of_nonneg_left hv_hi (by linarith)
            have hrew : (bm - e₁) * (rb * |u|) = ((bm - e₁) / (am - e₁)) * rb * ((am - e₁) * |u|) := by
              field_simp [(by linarith : am - e₁ ≠ 0)]
            rw [hrew] at hmul
            exact le_trans hmul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hrat (by linarith only [hra, hrab]))
              (mul_nonneg (by linarith only [hbm_pos, he₁_le_δ, hδ_bm, hbm_lt_am]) (abs_nonneg u)))
          set d₁ := (u₁ ^ 2 - v₁ ^ 2) / 4
          have hD_le_d₁ : c₁ * U₀ ^ 2 * γlo ^ (2 * k) ≤ d₁ := by
            have hu₁_ge : |u| ≤ |u₁| := by
              rw [hu₁_abs]; exact le_mul_of_one_le_left (abs_nonneg u) (by linarith only [ham_gt2, he₁_le_δ, hδ_1])
            have hu₁_sq : (U₀ * γlo ^ k) ^ 2 ≤ u₁ ^ 2 := by
              rw [← sq_abs u₁]
              exact pow_le_pow_left₀ (by positivity) (le_trans hu_ge hu₁_ge) 2
            have hv₁_sq : v₁ ^ 2 ≤ θ ^ 2 * u₁ ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg v₁) hv₁_le_θ 2
              simpa only [mul_pow, sq_abs] using this
            calc c₁ * U₀ ^ 2 * γlo ^ (2 * k)
                = c₁ * (U₀ ^ 2 * γlo ^ (2 * k)) := by ring
              _ ≤ ((1 - θ ^ 2) / 4) * (U₀ ^ 2 * γlo ^ (2 * k)) :=
                  mul_le_mul_of_nonneg_right (min_le_right ((rIn ^ 2 - 1) / 4) ((1 - θ ^ 2) / 4))
                    (mul_nonneg (sq_nonneg U₀) (pow_nonneg (by linarith only [hγlo_gt1]) (2 * k)))
              _ = ((1 - θ ^ 2) / 4) * (U₀ * γlo ^ k) ^ 2 := by
                  congr 1; rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring]
              _ ≤ ((1 - θ ^ 2) / 4) * u₁ ^ 2 :=
                  mul_le_mul_of_nonneg_left hu₁_sq (by nlinarith only [hθ_pos, hθ_lt1])
              _ ≤ (u₁ ^ 2 - v₁ ^ 2) / 4 := by linarith
          set eps₂ := 1 - selSigmoid d₁
          set e₂ := ηs * eps₂
          have heps₂_pos : 0 < eps₂ := by linarith [(selSigmoid_bounds d₁).2]
          have heps₂_le : eps₂ ≤ 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by
            have hD_pos : 0 < c₁ * U₀ ^ 2 * γlo ^ (2 * k) := by positivity
            calc eps₂ = 1 - selSigmoid d₁ := rfl
              _ ≤ 1 - selSigmoid (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) := by
                  linarith [selSigmoid_strictMono''.monotone hD_le_d₁]
              _ ≤ Real.exp (-(c₁ * U₀ ^ 2 * γlo ^ (2 * k))) := one_sub_selSigmoid_le_exp _
              _ = (Real.exp (c₁ * U₀ ^ 2 * γlo ^ (2 * k)))⁻¹ := Real.exp_neg _
              _ ≤ ((c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2)⁻¹ :=
                  inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
              _ = 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := (one_div _).symm
          have he₂_le_δ : e₂ ≤ δ := by
            have hD2 : ηs / δ ≤ (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 :=
              le_trans (le_max_left _ _) hD_sq_ge
            calc e₂ ≤ ηs * (1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2) :=
                  mul_le_mul_of_nonneg_left heps₂_le hηs_pos.le
              _ = ηs / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by ring
              _ ≤ ηs / (ηs / δ) := div_le_div_of_nonneg_left hηs_pos.le (by positivity) hD2
              _ = δ := by field_simp [hηs_pos.ne', hδ_pos.ne']
          have he₂_pos : 0 < e₂ := mul_pos hηs_pos heps₂_pos
          have hstep2 : uv (2 * (k + 1)) = ((ap + e₂) * u₁, (bp - e₂) * v₁) := by
            dsimp only [uv]
            rw [show 2 * (k + 1) = (2 * k + 1).succ by omega, Function.iterate_succ_apply']
            dsimp only [factoredUVStep, u₁, v₁, d₁, ap, bp, e₂, eps₂]; ext <;> ring
          have hu₂_abs : |(uv (2 * (k + 1))).1| = (ap + e₂) * (am - e₁) * |u| := by
            rw [show (uv (2 * (k + 1))).1 = (ap + e₂) * u₁ from congrArg Prod.fst hstep2,
              abs_mul, abs_of_pos (by linarith), hu₁_abs]; ring
          have hv₂_abs : |(uv (2 * (k + 1))).2| = (bp - e₂) * (bm - e₁) * |v| := by
            rw [show (uv (2 * (k + 1))).2 = (bp - e₂) * v₁ from congrArg Prod.snd hstep2,
              abs_mul, abs_of_pos (by linarith), hv₁_abs]; ring
          have hprod_ge : γlo ≤ (ap + e₂) * (am - e₁) := by
            calc γlo ≤ γ - δ * ap := by linarith [hδ_γ]
              _ = ap * (am - δ) := by dsimp only [γ]; rw [← ham_ap]; ring
              _ ≤ (ap + e₂) * (am - e₁) :=
                  mul_le_mul (by linarith only [he₂_pos]) (by linarith only [he₁_le_δ])
                    (by linarith only [ham_gt2, hδ_1]) (by linarith only [hap_pos, he₂_pos])
          have he_max_bd : K * max e₁ e₂ ≤ gap * (1 - q) * q ^ k / rb := by
            set emax := ηs / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2
            have he1_le : e₁ ≤ emax := by
              dsimp only [emax, e₁]
              rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left heps₁_le hηs_pos.le
            have he2_le : e₂ ≤ emax := by
              dsimp only [emax, e₂]
              rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left heps₂_le hηs_pos.le
            have hpow_le : (γlo ^ (2 * k)) ^ 2 ≥ γlo ^ k := by
              rw [← pow_mul]; exact pow_le_pow_right₀ hγlo_gt1.le (by omega)
            have hem_le : emax ≤ (ηs / (c₁ * U₀ ^ 2) ^ 2) * q ^ k := by
              dsimp only [emax, q]
              rw [mul_pow, inv_pow,
                show (ηs / (c₁ * U₀ ^ 2) ^ 2) * (γlo ^ k)⁻¹ =
                  ηs / ((c₁ * U₀ ^ 2) ^ 2 * γlo ^ k) by field_simp]
              exact div_le_div_of_nonneg_left hηs_pos.le
                (mul_pos (sq_pos_of_pos (mul_pos hc₁_pos (sq_pos_of_pos hU₀_pos)))
                  (pow_pos (by linarith only [hγlo_gt1]) k))
                (mul_le_mul_of_nonneg_left hpow_le (sq_nonneg (c₁ * U₀ ^ 2)))
            have hM2 : rb * K * ηs / (gap * (1 - q)) ≤ (c₁ * U₀ ^ 2) ^ 2 :=
              le_trans (le_max_right _ _) hU₀_big
            have hcoeff : K * (ηs / (c₁ * U₀ ^ 2) ^ 2) ≤ gap * (1 - q) / rb := by
              rw [show K * (ηs / (c₁ * U₀ ^ 2) ^ 2) = K * ηs / (c₁ * U₀ ^ 2) ^ 2 by ring,
                div_le_div_iff₀ (by positivity) (by linarith)]
              have h := (div_le_iff₀ (mul_pos hgap_pos (by linarith))).mp hM2
              linarith
            calc K * max e₁ e₂ ≤ K * emax := mul_le_mul_of_nonneg_left (max_le he1_le he2_le) hK_pos.le
              _ ≤ K * ((ηs / (c₁ * U₀ ^ 2) ^ 2) * q ^ k) :=
                  mul_le_mul_of_nonneg_left hem_le hK_pos.le
              _ = K * (ηs / (c₁ * U₀ ^ 2) ^ 2) * q ^ k := by ring
              _ ≤ (gap * (1 - q) / rb) * q ^ k :=
                  mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hq_pos.le k)
              _ = gap * (1 - q) * q ^ k / rb := by ring
          have hratio_lo : (1 - K * max e₁ e₂) * ((ap + e₂) * (am - e₁)) ≤
              (bp - e₂) * (bm - e₁) := by
            have hbm_bp_eq : bm * bp = am * ap := by rw [hbm_bp, ham_ap]
            set em := max e₁ e₂
            have he1_m : e₁ ≤ em := le_max_left _ _
            have he2_m : e₂ ≤ em := le_max_right _ _
            have h1_nn : 0 ≤ 1 - em / bm := by
              rw [sub_nonneg, div_le_one hbm_pos]; linarith [max_le he₁_le_δ he₂_le_δ, hδ_bm]
            have h2_nn : 0 ≤ 1 - em / bp := by
              rw [sub_nonneg, div_le_one (by linarith : 0 < bp)]; linarith [max_le he₁_le_δ he₂_le_δ, hδ_ap, hδ_bm]
            have h3_nn : 0 ≤ 1 - em / ap := by
              rw [sub_nonneg, div_le_one hap_pos]; linarith [max_le he₁_le_δ he₂_le_δ, hδ_ap]
            have hpoly : 1 - (em / bm + em / bp + em / ap) ≤
                (1 - em / bm) * (1 - em / bp) * (1 - em / ap) := by
              have hab : 1 - em / bm - em / bp ≤ (1 - em / bm) * (1 - em / bp) := by
                nlinarith only [div_nonneg (le_trans he₁_pos.le he1_m) hbm_pos.le,
                  div_nonneg (le_trans he₁_pos.le he1_m) (by linarith only [hbp_gt1] : 0 ≤ bp)]
              have hab0 : 0 ≤ 1 - em / bm - em / bp := by
                have hem_le_δ : em ≤ δ := max_le he₁_le_δ he₂_le_δ
                have h_bm : em / bm ≤ 1 / 2 := (div_le_iff₀ hbm_pos).mpr (by linarith only [hem_le_δ, hδ_bm])
                have h_bp : em / bp ≤ 1 / 2 := (div_le_iff₀ (by linarith only [hbp_gt1])).mpr
                  (by linarith only [hem_le_δ, hδ_ap, hη1m_lt1, hbp_gt1, show ap < 1 by dsimp only [ap]; linarith [mul_pos hηs_pos (by linarith : 0 < 1 - π)]])
                linarith only [h_bm, h_bp]
              have hz : 0 ≤ em / ap := div_nonneg (le_trans he₁_pos.le he1_m) hap_pos.le
              have hxy : 0 ≤ em / bm + em / bp := add_nonneg
                (div_nonneg (le_trans he₁_pos.le he1_m) hbm_pos.le)
                (div_nonneg (le_trans he₁_pos.le he1_m) (by linarith only [hbp_gt1]))
              calc 1 - (em / bm + em / bp + em / ap)
                  ≤ (1 - em / bm - em / bp) * (1 - em / ap) := by
                    nlinarith only [mul_nonneg hxy hz]
                _ ≤ (1 - em / bm) * (1 - em / bp) * (1 - em / ap) :=
                    mul_le_mul_of_nonneg_right hab h3_nn
            have hinv_ap : 1 - em / ap ≤ ap / (ap + e₂) := by
              rw [le_div_iff₀ (by linarith)]
              have h := mul_le_mul_of_nonneg_left
                (show ap + e₂ ≤ ap + em by linarith) h3_nn
              have heq : (1 - em / ap) * (ap + em) = ap - em ^ 2 / ap := by
                field_simp [hap_pos.ne']; ring
              nlinarith only [h, heq, div_nonneg (sq_nonneg em) hap_pos.le]
            have ham_ge : am - e₁ ≤ am := by linarith
            have hprod_frac : (1 - K * em) ≤
                ((bm - e₁) / am) * ((bp - e₂) / (ap + e₂)) := by
              have hK_eq : K * em = em / bm + em / bp + em / ap := by dsimp only [K]; ring
              rw [hK_eq]
              have hstep_b : (1 - em / bm) ≤ (bm - e₁) / bm := by
                rw [le_div_iff₀ hbm_pos]; field_simp [hbm_pos.ne']; linarith
              have hstep_p : (1 - em / bp) ≤ (bp - e₂) / bp := by
                rw [le_div_iff₀ (by linarith)]; field_simp [(by linarith : bp ≠ 0)]; linarith
              calc 1 - (em / bm + em / bp + em / ap)
                  ≤ (1 - em / bm) * (1 - em / bp) * (1 - em / ap) := hpoly
                _ ≤ ((bm - e₁) / bm) * ((bp - e₂) / bp) * (ap / (ap + e₂)) := by
                    have hbm_e1_nn : 0 ≤ (bm - e₁) / bm := div_nonneg (by linarith only [hbm_pos, he₁_le_δ, hδ_bm]) hbm_pos.le
                    have hbp_e2_nn : 0 ≤ (bp - e₂) / bp := div_nonneg
                      (by linarith only [hbp_gt1, he₂_le_δ, hδ_ap, show ap < 1 by dsimp only [ap]; linarith [mul_pos hηs_pos (by linarith : 0 < 1 - π)]])
                      (by linarith only [hbp_gt1])
                    have h12 := mul_le_mul hstep_b hstep_p h2_nn hbm_e1_nn
                    exact mul_le_mul h12 hinv_ap h3_nn (mul_nonneg hbm_e1_nn hbp_e2_nn)
                _ = ((bm - e₁) / am) * ((bp - e₂) / (ap + e₂)) := by
                    field_simp [hbm_pos.ne', (by linarith : bp ≠ 0), (by linarith : am ≠ 0),
                      (by linarith : ap + e₂ ≠ 0)]
                    calc (bm - e₁) * (bp - e₂) * ap * am
                        = (bm - e₁) * (bp - e₂) * (am * ap) := by ring
                      _ = (bm - e₁) * (bp - e₂) * (bm * bp) := by rw [← hbm_bp_eq]
                      _ = bm * (bm - e₁) * bp * (bp - e₂) := by ring
            have hpos_den : 0 < (ap + e₂) * am := by positivity
            have hmul := mul_le_mul_of_nonneg_right hprod_frac hpos_den.le
            have hrew : ((bm - e₁) / am) * ((bp - e₂) / (ap + e₂)) * ((ap + e₂) * am) =
                (bp - e₂) * (bm - e₁) := by
              field_simp [(by linarith : am ≠ 0), (by linarith : ap + e₂ ≠ 0)]
            rw [hrew] at hmul
            have hmono_rhs : (1 - K * em) * ((ap + e₂) * (am - e₁)) ≤
                (1 - K * em) * ((ap + e₂) * am) := by
              have h1Km_nn : 0 ≤ 1 - K * em := by
                have hbd := he_max_bd
                have h1 : gap * (1 - q) * q ^ k / rb ≤ gap / rb := by
                  apply div_le_div_of_nonneg_right _ (by linarith)
                  have hqp : q ^ k ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
                  have h1q : 1 - q ≤ 1 := by linarith only [hq_pos]
                  have hprod_le : (1 - q) * q ^ k ≤ 1 :=
                    le_trans (mul_le_mul h1q hqp (pow_nonneg hq_pos.le k) one_pos.le) (by norm_num)
                  have hmul_le : gap * ((1 - q) * q ^ k) ≤ gap :=
                    le_trans (mul_le_mul_of_nonneg_left hprod_le hgap_pos.le) (by linarith only [])
                  linarith only [hmul_le]
                have h2 : gap / rb ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
                linarith
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by linarith only [he₁_pos]) (by linarith only [hap_pos, he₂_pos]))
                h1Km_nn
            exact le_trans hmono_rhs hmul
          have hratio_hi : (bp - e₂) * (bm - e₁) ≤ (ap + e₂) * (am - e₁) := by
            have hbm_bp_eq : bm * bp = am * ap := by rw [hbm_bp, ham_ap]
            have h1 : bm - e₁ ≤ (bm / am) * (am - e₁) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hbm_pos, hbm_lt_am])]
              nlinarith only [he₁_pos, hbm_lt_am]
            have h2 : bp - e₂ ≤ (bp / ap) * (ap + e₂) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hap_pos]
              nlinarith only [he₂_pos, hap_pos, hbp_gt1]
            calc (bp - e₂) * (bm - e₁)
                ≤ ((bp / ap) * (ap + e₂)) * ((bm / am) * (am - e₁)) :=
                  mul_le_mul h2 h1 (by linarith) (by positivity)
              _ = ((bm * bp) / (am * ap)) * ((ap + e₂) * (am - e₁)) := by ring
              _ = (ap + e₂) * (am - e₁) := by
                  rw [hbm_bp_eq, div_self (by positivity), one_mul]
          refine ⟨?_, ?_, ?_⟩
          · rw [hu₂_abs]
            calc U₀ * γlo ^ (k + 1) = γlo * (U₀ * γlo ^ k) := by ring
              _ ≤ (ap + e₂) * (am - e₁) * |u| :=
                  mul_le_mul hprod_ge hu_ge (by positivity) (by linarith)
          · rw [hv₂_abs, hu₂_abs]
            set rk := rIn + gap * q ^ k
            have hrk_le : rk ≤ rb := by
              have hqp : q ^ k ≤ 1 := pow_le_one₀ hq_pos.le hq_lt1.le
              dsimp only [rk, gap]; nlinarith only [hqp, hgap_pos, hrab]
            have hstep_rk : rIn + gap * q ^ (k + 1) ≤ rk * (1 - K * max e₁ e₂) := by
              have h1 : rk * (K * max e₁ e₂) ≤ rb * (gap * (1 - q) * q ^ k / rb) :=
                mul_le_mul hrk_le he_max_bd (by positivity) (by linarith)
              have h2 : rb * (gap * (1 - q) * q ^ k / rb) = gap * (1 - q) * q ^ k := by
                field_simp [(by linarith : rb ≠ 0)]
              dsimp only [rk]; rw [pow_succ]; linarith
            have hprod_nn : 0 ≤ (ap + e₂) * (am - e₁) :=
              mul_nonneg (by linarith only [hap_pos, he₂_pos]) (by linarith only [ham_gt2, he₁_le_δ, hδ_1])
            have hbm_e1_nn : 0 ≤ bm - e₁ := by linarith only [hbm_pos, he₁_le_δ, hδ_bm]
            have hbp_e2_nn : 0 ≤ bp - e₂ := by
              linarith only [hbp_gt1, he₂_le_δ, hδ_ap, show ap < 1 by dsimp only [ap]; linarith [mul_pos hηs_pos (by linarith : 0 < 1 - π)]]
            calc (rIn + gap * q ^ (k + 1)) * ((ap + e₂) * (am - e₁) * |u|)
                ≤ (rk * (1 - K * max e₁ e₂)) * ((ap + e₂) * (am - e₁) * |u|) :=
                  mul_le_mul_of_nonneg_right hstep_rk (mul_nonneg hprod_nn (abs_nonneg u))
              _ = (1 - K * max e₁ e₂) * ((ap + e₂) * (am - e₁)) * (rk * |u|) := by ring
              _ ≤ (bp - e₂) * (bm - e₁) * |v| :=
                  mul_le_mul hratio_lo hv_lo (by positivity) (mul_nonneg hbp_e2_nn hbm_e1_nn)
          · rw [hv₂_abs, hu₂_abs]
            have hprod_nn : 0 ≤ (ap + e₂) * (am - e₁) :=
              mul_nonneg (by linarith only [hap_pos, he₂_pos]) (by linarith only [ham_gt2, he₁_le_δ, hδ_1])
            calc (bp - e₂) * (bm - e₁) * |v|
                ≤ (ap + e₂) * (am - e₁) * (rb * |u|) :=
                  mul_le_mul hratio_hi hv_hi (abs_nonneg v) hprod_nn
              _ = rb * ((ap + e₂) * (am - e₁) * |u|) := by ring
    obtain ⟨hu_ge, hv_lo, hv_hi⟩ := hcore k
    have hu_pos : 0 < |(uv (2 * k)).1| := lt_of_lt_of_le (by positivity) hu_ge
    have hr_lo : rIn * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| := by
      have h0 : 0 ≤ gap * q ^ k := by positivity
      nlinarith only [hv_lo, hu_pos, h0]
    have hd₀_le : (st (2 * k)).1 * (st (2 * k)).2 ≤ -(c₁ * U₀ ^ 2 * γlo ^ (2 * k)) := by
      rw [hδ_uv (2 * k)]
      have hu2 : (U₀ * γlo ^ k) ^ 2 ≤ (uv (2 * k)).1 ^ 2 := by
        rw [← sq_abs (uv (2 * k)).1]; exact pow_le_pow_left₀ (by positivity) hu_ge 2
      have hv2 : rIn ^ 2 * (uv (2 * k)).1 ^ 2 ≤ (uv (2 * k)).2 ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hr_lo 2
        simpa only [mul_pow, sq_abs] using this
      have hc1 : c₁ ≤ (rIn ^ 2 - 1) / 4 := min_le_left _ _
      rw [show (U₀ * γlo ^ k) ^ 2 = U₀ ^ 2 * γlo ^ (2 * k) by
        rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring]] at hu2
      have hsub : c₁ * U₀ ^ 2 * γlo ^ (2 * k) ≤ ((uv (2 * k)).2 ^ 2 - (uv (2 * k)).1 ^ 2) / 4 :=
        calc c₁ * U₀ ^ 2 * γlo ^ (2 * k)
            = c₁ * (U₀ ^ 2 * γlo ^ (2 * k)) := by ring
          _ ≤ ((rIn ^ 2 - 1) / 4) * (U₀ ^ 2 * γlo ^ (2 * k)) :=
              mul_le_mul_of_nonneg_right hc1
                (mul_nonneg (sq_nonneg U₀) (pow_nonneg (by linarith only [hγlo_gt1]) (2 * k)))
          _ ≤ ((rIn ^ 2 - 1) / 4) * (uv (2 * k)).1 ^ 2 :=
              mul_le_mul_of_nonneg_left hu2 (by nlinarith only [hrIn_gt1])
          _ ≤ ((uv (2 * k)).2 ^ 2 - (uv (2 * k)).1 ^ 2) / 4 := by linarith only [hv2]
      linarith only [hsub]
    have hd₁_ge : c₁ * U₀ ^ 2 * γlo ^ (2 * k) ≤ (st (2 * k + 1)).1 * (st (2 * k + 1)).2 := by
      rw [hδ_uv (2 * k + 1)]
      set d₀ := ((uv (2 * k)).1 ^ 2 - (uv (2 * k)).2 ^ 2) / 4
      have hd₀_eq : d₀ = (st (2 * k)).1 * (st (2 * k)).2 := (hδ_uv (2 * k)).symm
      set e₁ := ηs * selSigmoid d₀
      have he₁_pos : 0 < e₁ := mul_pos hηs_pos (selSigmoid_bounds d₀).1
      have hD_pos : 0 < c₁ * U₀ ^ 2 * γlo ^ (2 * k) := by positivity
      have hD_sq_ge : M ≤ (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by
        have hpow : 1 ≤ γlo ^ (2 * k) := one_le_pow₀ hγlo_gt1.le
        exact le_trans hU₀_big (pow_le_pow_left₀ (by positivity)
          (le_mul_of_one_le_right (mul_nonneg hc₁_pos.le (sq_nonneg U₀)) hpow) 2)
      have he₁_le_δ : e₁ ≤ δ := by
        have heps₁_le : selSigmoid d₀ ≤ 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 :=
          calc selSigmoid d₀ ≤ selSigmoid (-(c₁ * U₀ ^ 2 * γlo ^ (2 * k))) :=
                selSigmoid_strictMono''.monotone (by linarith [hd₀_eq, hd₀_le])
            _ ≤ Real.exp (-(c₁ * U₀ ^ 2 * γlo ^ (2 * k))) := selSigmoid_neg_le_exp _
            _ = (Real.exp (c₁ * U₀ ^ 2 * γlo ^ (2 * k)))⁻¹ := Real.exp_neg _
            _ ≤ ((c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
            _ = 1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := (one_div _).symm
        calc e₁ ≤ ηs * (1 / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2) :=
              mul_le_mul_of_nonneg_left heps₁_le hηs_pos.le
          _ = ηs / (c₁ * U₀ ^ 2 * γlo ^ (2 * k)) ^ 2 := by ring
          _ ≤ ηs / (ηs / δ) :=
              div_le_div_of_nonneg_left hηs_pos.le (by positivity) (le_trans (le_max_left _ _) hD_sq_ge)
          _ = δ := by field_simp [hηs_pos.ne', hδ_pos.ne']
      have hstep1 : uv (2 * k + 1) =
          ((am - e₁) * (uv (2 * k)).1, -(bm - e₁) * (uv (2 * k)).2) := by
        dsimp only [uv]
        rw [show 2 * k + 1 = (2 * k).succ by rfl, Function.iterate_succ_apply']
        dsimp only [factoredUVStep, d₀, am, bm, e₁]; ext <;> ring
      have hu₁_abs : |(uv (2 * k + 1)).1| = (am - e₁) * |(uv (2 * k)).1| := by
        rw [show (uv (2 * k + 1)).1 = (am - e₁) * (uv (2 * k)).1 from congrArg Prod.fst hstep1,
          abs_mul, abs_of_pos (by linarith)]
      have hv₁_abs : |(uv (2 * k + 1)).2| = (bm - e₁) * |(uv (2 * k)).2| := by
        rw [show (uv (2 * k + 1)).2 = -(bm - e₁) * (uv (2 * k)).2 from congrArg Prod.snd hstep1,
          abs_mul, abs_neg, abs_of_pos (by linarith)]
      have hv₁_le_θ : |(uv (2 * k + 1)).2| ≤ θ * |(uv (2 * k + 1)).1| := by
        rw [hv₁_abs, hu₁_abs]
        have hrat : (bm - e₁) / (am - e₁) ≤ bm / am := by
          rw [div_le_div_iff₀ (by linarith only [hbm_pos, he₁_le_δ, hδ_bm, hbm_lt_am]) (by linarith only [hbm_pos, hbm_lt_am])]
          nlinarith only [he₁_pos, hbm_lt_am]
        have hmul := mul_le_mul_of_nonneg_left hv_hi (by linarith : 0 ≤ bm - e₁)
        have hrew : (bm - e₁) * (rb * |(uv (2 * k)).1|) =
            ((bm - e₁) / (am - e₁)) * rb * ((am - e₁) * |(uv (2 * k)).1|) := by
          field_simp [(by linarith : am - e₁ ≠ 0)]
        rw [hrew] at hmul
        exact le_trans hmul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hrat (by linarith only [hra, hrab]))
          (mul_nonneg (by linarith only [hbm_pos, he₁_le_δ, hδ_bm, hbm_lt_am]) (abs_nonneg (uv (2 * k)).1)))
      have hu₁_sq : U₀ ^ 2 * γlo ^ (2 * k) ≤ (uv (2 * k + 1)).1 ^ 2 := by
        have h1 : U₀ * γlo ^ k ≤ |(uv (2 * k + 1)).1| := by
          rw [hu₁_abs]
          exact le_trans hu_ge (le_mul_of_one_le_left (abs_nonneg _)
            (by linarith only [ham_gt2, he₁_le_δ, hδ_1]))
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [sq_abs, mul_pow, ← pow_mul, show k * 2 = 2 * k by ring] at h2
        exact h2
      have hv₁_sq : (uv (2 * k + 1)).2 ^ 2 ≤ θ ^ 2 * (uv (2 * k + 1)).1 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hv₁_le_θ 2
        simpa only [mul_pow, sq_abs] using this
      have hc1 : c₁ ≤ (1 - θ ^ 2) / 4 := min_le_right _ _
      calc c₁ * U₀ ^ 2 * γlo ^ (2 * k)
          = c₁ * (U₀ ^ 2 * γlo ^ (2 * k)) := by ring
        _ ≤ ((1 - θ ^ 2) / 4) * (U₀ ^ 2 * γlo ^ (2 * k)) :=
            mul_le_mul_of_nonneg_right hc1
              (mul_nonneg (sq_nonneg U₀) (pow_nonneg (by linarith only [hγlo_gt1]) (2 * k)))
        _ ≤ ((1 - θ ^ 2) / 4) * (uv (2 * k + 1)).1 ^ 2 :=
            mul_le_mul_of_nonneg_left hu₁_sq (by nlinarith only [hθ_pos, hθ_lt1])
        _ ≤ ((uv (2 * k + 1)).1 ^ 2 - (uv (2 * k + 1)).2 ^ 2) / 4 := by linarith only [hv₁_sq]
    exact ⟨hu_ge, hv_lo, hv_hi, hd₀_le, hd₁_ge⟩
  have hpow_top : Tendsto (fun k : ℕ => c₁ * U₀ ^ 2 * γlo ^ (2 * k)) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hγlo_gt1).comp
      (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k) tendsto_id)).const_mul_atTop
      (by positivity)
  have hc_top : Tendsto (fun k : ℕ => |(st (2 * k)).1 ^ 2 - (st (2 * k)).2 ^ 2|) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      obtain ⟨hu_ge, hv_lo, _, _, _⟩ := hind k
      have hr_lo : rIn * |(uv (2 * k)).1| ≤ |(uv (2 * k)).2| := by
        have h0 : 0 ≤ gap * q ^ k := by positivity
        have hu_pos : 0 < |(uv (2 * k)).1| := lt_of_lt_of_le (by positivity) hu_ge
        nlinarith only [hv_lo, hu_pos, h0]
      rw [hc_uv (2 * k), abs_mul]
      have h0 : (U₀ * γlo ^ k) ^ 2 ≤ |(uv (2 * k)).1| ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
      have h1 : rIn * (U₀ * γlo ^ k) ^ 2 ≤ |(uv (2 * k)).1| * |(uv (2 * k)).2| :=
        calc rIn * (U₀ * γlo ^ k) ^ 2 ≤ rIn * |(uv (2 * k)).1| ^ 2 :=
              mul_le_mul_of_nonneg_left h0 (le_trans zero_le_one hrIn_gt1.le)
          _ = |(uv (2 * k)).1| * (rIn * |(uv (2 * k)).1|) := by ring
          _ ≤ |(uv (2 * k)).1| * |(uv (2 * k)).2| :=
              mul_le_mul_of_nonneg_left hr_lo (abs_nonneg _)
      have hpow_eq : rIn * U₀ ^ 2 * γlo ^ (2 * k) = rIn * (U₀ * γlo ^ k) ^ 2 := by
        rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by ring]; ring
      exact hpow_eq ▸ h1)
      (((tendsto_pow_atTop_atTop_of_one_lt hγlo_gt1).comp
        (Filter.tendsto_atTop_mono (fun k => by omega : ∀ k, k ≤ 2 * k) tendsto_id)).const_mul_atTop
        (mul_pos (lt_trans zero_lt_one hrIn_gt1) (sq_pos_of_pos hU₀_pos)))
  have hd0_bot : Tendsto (fun k : ℕ => (st (2 * k)).1 * (st (2 * k)).2) atTop atBot :=
    tendsto_atBot_mono (fun k => (hind k).2.2.2.1) (tendsto_neg_atTop_atBot.comp hpow_top)
  have hd1_top : Tendsto (fun k : ℕ => (st (2 * k + 1)).1 * (st (2 * k + 1)).2) atTop atTop :=
    tendsto_atTop_mono (fun k => (hind k).2.2.2.2) hpow_top
  have hloss_top : Tendsto (fun k : ℕ => dupLogitCE p r ((st (2 * k)).1 * (st (2 * k)).2))
      atTop atTop :=
    tendsto_atTop_mono (fun k => by
      rw [dupLogitCE_eq_lse hp hr]
      have hlog_nn : 0 ≤ Real.log (1 + Real.exp ((st (2 * k)).1 * (st (2 * k)).2)) :=
        Real.log_nonneg (by linarith [Real.exp_pos ((st (2 * k)).1 * (st (2 * k)).2)])
      have hd_le := mul_le_mul_of_nonneg_left (hind k).2.2.2.1 hπ0.le
      linarith only [hlog_nn, hd_le]) (hpow_top.const_mul_atTop hπ0)
  exact ⟨fun k => (hind k).1,
    fun k => ⟨by
      have h0 : 0 ≤ gap * q ^ k := by positivity
      have hu_pos : 0 < |(uv (2 * k)).1| := lt_of_lt_of_le (by positivity) (hind k).1
      nlinarith only [(hind k).2.1, hu_pos, h0], (hind k).2.2.1⟩,
    hc_top, hd0_bot, hd1_top, hloss_top⟩

/-! ### 4. Concrete Same-Problem Phase Separation & Sharpness Counterexample (`p = 3, r = 1`) -/

private lemma log_three_bounds : (1.08 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.12 : ℝ) := by
  have he_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hb1 : Real.exp (0.08 : ℝ) ≤ 1 + 0.08 + 0.08 ^ 2 / 2 + 0.08 ^ 3 / 6 + |0.08| ^ 4 * (5 / 96) := by
    have h := Real.exp_bound (show |(0.08 : ℝ)| ≤ 1 by norm_num) (n := 4) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
    norm_num at h; linarith [(abs_le.mp h).2]
  have hb2 : 1 + 0.12 + 0.12 ^ 2 / 2 + 0.12 ^ 3 / 6 ≤ Real.exp (0.12 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.12) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
    norm_num at h; linarith
  have he108 : Real.exp (1.08 : ℝ) < 3 := by
    rw [show (1.08 : ℝ) = 1 + 0.08 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (0.08 : ℝ)]
  have he112 : (3 : ℝ) < Real.exp (1.12 : ℝ) := by
    rw [show (1.12 : ℝ) = 1 + 0.12 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (0.12 : ℝ)]
  exact ⟨by rw [← Real.log_exp (1.08 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) he108,
    by rw [← Real.log_exp (1.12 : ℝ)]; exact Real.log_lt_log (by norm_num) he112⟩

set_option maxHeartbeats 1200000 in
/-- **Concrete Same-Problem Phase Separation on `p = 3, r = 1`**
(`π = 3/4, δ* = log 3, 1/π = 4/3, η_* = 4/√3 < 8/3 = 2/π < η_c(0)`):
- **(a) Dynamic self-balancing (`η = 1 < 4/3`, `(α₀, w₀) = (1000, 1)`)**: starts `> 10000×` past
  its initial hyperbola EoS line (`η_c(c₀) < 1/1000 < 1`), converges globally to `(α*, w*)`
  with `α* w* = log 3` and `dupLogitCE → binEntropy (3/4)`, and if `∀ t, α_t w_t ≠ log 3`,
  erases `> 99.998%` of its initial imbalance `c₀ = 999999` down to `|α*² - w*²| ≤ 11`.
- **(b) Balanced convergence vs. unbalanced blowup at `η_* = 4/√3 < 2/π < η_c(0)`**:
  balanced `(α₀, w₀) = (1, 1)` converges globally to `(√log 3, √log 3)` (`|x_t - √log 3| ≤ (1/4)^t`),
  whereas unbalanced `(α₀, w₀) = (25, -5)` (`(u₀, v₀) = (20, 30)`) diverges globally with
  `|u_{2k}| ≥ 20 (11/10)^k`, `|v_{2k}| ≥ 28 (11/10)^k`, `|α_{2k}² - w_{2k}²| → +∞`,
  `δ_{2k} → -∞`, `δ_{2k+1} → +∞`, and `dupLogitCE 3 1 (α_{2k} w_{2k}) → +∞`. -/
theorem m50_self_balancing_vs_blowup_witness :
    let δs := Real.log 3
    let ηs := 4 / Real.sqrt 3
    let ηc := fun imb : ℝ => 2 / (Real.sqrt (imb ^ 2 + 4 * δs ^ 2) * ((3 / 4 : ℝ) * (1 / 4 : ℝ)))
    let stA := fun t : ℕ => (factoredDupGDStep 3 1 1)^[t] (1000, 1)
    let stBal := fun t : ℕ => (factoredDupGDStep 3 1 ηs)^[t] (1, 1)
    let stUnb := fun t : ℕ => (factoredDupGDStep 3 1 ηs)^[t] (25, -5)
    let uvUnb := fun t : ℕ => (factoredUVStep 3 1 ηs)^[t] (20, 30)
    -- (a) Extreme imbalance global convergence & dynamic EoS self-balancing
    ηc (1000 ^ 2 - 1 ^ 2) < 1 / 1000 ∧
    (∃ αs ws : ℝ,
      αs * ws = δs ∧
      Tendsto stA atTop (𝓝 (αs, ws)) ∧
      Tendsto (fun t => dupLogitCE 3 1 ((stA t).1 * (stA t).2)) atTop (𝓝 (binEntropy (3 / 4))) ∧
      ((∀ t : ℕ, (stA t).1 * (stA t).2 ≠ δs) →
        |αs ^ 2 - ws ^ 2| ≤ 11 ∧ 1 ≤ ηc (αs ^ 2 - ws ^ 2))) ∧
    -- (b) Strict same-step-size separation at `η_* = 4/√3 < 8/3 < η_c(0)`
    ηs < 8 / 3 ∧
    ηs < ηc 0 ∧
    Tendsto stBal atTop (𝓝 (Real.sqrt δs, Real.sqrt δs)) ∧
    Tendsto (fun t => dupLogitCE 3 1 ((stBal t).1 * (stBal t).2)) atTop (𝓝 (binEntropy (3 / 4))) ∧
    (∀ k : ℕ, 20 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).1| ∧
      28 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).2|) ∧
    Tendsto (fun k : ℕ => |(stUnb (2 * k)).1 ^ 2 - (stUnb (2 * k)).2 ^ 2|) atTop atTop ∧
    Tendsto (fun k : ℕ => (stUnb (2 * k)).1 * (stUnb (2 * k)).2) atTop atBot ∧
    Tendsto (fun k : ℕ => (stUnb (2 * k + 1)).1 * (stUnb (2 * k + 1)).2) atTop atTop ∧
    Tendsto (fun k : ℕ => dupLogitCE 3 1 ((stUnb (2 * k)).1 * (stUnb (2 * k)).2)) atTop atTop := by
  intro δs ηs ηc stA stBal stUnb uvUnb
  have hπ_eq : (3 : ℝ) / (3 + 1) = 3 / 4 := by norm_num
  have h1m_eq : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  have hδs_eq : Real.log ((3 : ℝ) / 1) = δs := by simp [δs]
  have hδs_pos : 0 < δs := Real.log_pos (by norm_num)
  have hsqrt3_lo : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [show (1.73205 : ℝ) = Real.sqrt (1.73205 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_hi : Real.sqrt 3 < (1.73206 : ℝ) := by
    rw [show (1.73206 : ℝ) = Real.sqrt (1.73206 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hηs_lo : (2.309 : ℝ) < ηs := by
    dsimp only [ηs]; rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
  have hηs_hi : ηs < (2.31 : ℝ) := by
    dsimp only [ηs]; rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]; nlinarith
  -- Part (a)
  have hηc_init : ηc (1000 ^ 2 - 1 ^ 2) < 1 / 1000 := by
    dsimp only [ηc]
    have hrad : (999999 : ℝ) ≤ Real.sqrt ((1000 ^ 2 - 1 ^ 2) ^ 2 + 4 * δs ^ 2) := by
      rw [show (999999 : ℝ) = Real.sqrt (999999 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δs])
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have h316 : (3 / 4 : ℝ) * (1 / 4) = 3 / 16 := by norm_num
    rw [h316]; linarith [mul_le_mul_of_nonneg_right hrad (by norm_num : (0 : ℝ) ≤ 3 / 16)]
  have hpartA : ∃ αs ws : ℝ,
      αs * ws = δs ∧
      Tendsto stA atTop (𝓝 (αs, ws)) ∧
      Tendsto (fun t => dupLogitCE 3 1 ((stA t).1 * (stA t).2)) atTop (𝓝 (binEntropy (3 / 4))) ∧
      ((∀ t : ℕ, (stA t).1 * (stA t).2 ≠ δs) →
        |αs ^ 2 - ws ^ 2| ≤ 11 ∧ 1 ≤ ηc (αs ^ 2 - ws ^ 2)) := by
    obtain ⟨αs, ws, hαw, _, _, hst_lim, _, hc_lim, hloss⟩ :=
      factoredDup_global_self_balancing_conv (p := 3) (r := 1) (η := 1)
        (by norm_num) (by norm_num) one_pos (by norm_num) (1000, 1) (by norm_num)
    rw [hπ_eq] at hloss; rw [hδs_eq] at hαw
    refine ⟨αs, ws, hαw, hst_lim, hloss, fun hnever => ?_⟩
    obtain ⟨cStar, hc_lim2, hη_le, hc_cap⟩ :=
      factoredDup_self_balancing_eos_cap (p := 3) (r := 1) (η := 1)
        (by norm_num) (by norm_num) one_pos (by norm_num) (1000, 1) (by norm_num)
        (by simpa only [hδs_eq] using hnever)
    have hceq : cStar = αs ^ 2 - ws ^ 2 := tendsto_nhds_unique hc_lim2 hc_lim
    rw [hceq, hπ_eq, h1m_eq, hδs_eq] at hη_le hc_cap
    have hc_abs_le : |αs ^ 2 - ws ^ 2| ≤ 11 := by
      have hsq : (αs ^ 2 - ws ^ 2) ^ 2 ≤ 11 ^ 2 := by nlinarith [sq_nonneg δs]
      rw [← Real.sqrt_sq_eq_abs, show (11 : ℝ) = Real.sqrt (11 ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt hsq
    exact ⟨hc_abs_le, hη_le⟩
  -- Part (b) balanced `x₀ = 1` at `ηs = 4/√3`: `|f'(x)| ≤ 1/4` on `[1, 1.1]`
  have hηs_lt_83 : ηs < 8 / 3 := by linarith
  have hηs_lt_eos : ηs < ηc 0 := by
    have h := (factoredDup_step_thresholds_lt_eos (p := 3) (r := 1) (by norm_num) (by norm_num)).2.1
    have hηs_eq : 1 / Real.sqrt ((3 : ℝ) / (3 + 1) * (1 - 3 / (3 + 1))) = ηs := by
      dsimp only [ηs]
      rw [show (3 : ℝ) / (3 + 1) * (1 - 3 / (3 + 1)) = 3 / 16 by norm_num,
        Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    have hηc_eq : 1 / (Real.log ((3 : ℝ) / 1) * ((3 : ℝ) / (3 + 1) * (1 - 3 / (3 + 1)))) = ηc 0 := by
      dsimp only [ηc]; rw [hδs_eq, show (0 : ℝ) ^ 2 + 4 * δs ^ 2 = (2 * δs) ^ 2 by ring,
        Real.sqrt_sq (by linarith)]; norm_num; ring
    rwa [hηs_eq, hηc_eq] at h
  have hbal_conv :
      Tendsto stBal atTop (𝓝 (Real.sqrt δs, Real.sqrt δs)) ∧
      Tendsto (fun t => dupLogitCE 3 1 ((stBal t).1 * (stBal t).2)) atTop (𝓝 (binEntropy (3 / 4))) := by
    obtain ⟨hlog_lo, hlog_hi⟩ := log_three_bounds
    set xs := Real.sqrt δs
    have hxs_lo : (1.03 : ℝ) < xs := by
      rw [show (1.03 : ℝ) = Real.sqrt (1.03 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hxs_hi : xs < (1.07 : ℝ) := by
      rw [show (1.07 : ℝ) = Real.sqrt (1.07 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_lt_sqrt hδs_pos.le (by linarith)
    have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
    have hsig_1_lo : (0.731 : ℝ) ≤ selSigmoid 1 := by
      have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have hneg : Real.exp (-1) ≤ (1 : ℝ) / 2.718 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
      unfold selSigmoid
      have h := inv_anti₀ (by positivity : 0 < 1 + Real.exp (-1)) (by linarith : 1 + Real.exp (-1) ≤ 1 + 1 / 2.718)
      linarith [show (0.731 : ℝ) ≤ (1 + 1 / 2.718)⁻¹ by norm_num]
    have hsig_121_hi : selSigmoid (1.21 : ℝ) ≤ (0.7706 : ℝ) := by
      have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
      have hb : Real.exp (0.21 : ℝ) ≤ 1 + 0.21 + 0.21 ^ 2 / 2 + 0.21 ^ 3 / 6 + |0.21| ^ 4 * (5 / 96) := by
        have h := Real.exp_bound (show |(0.21 : ℝ)| ≤ 1 by norm_num) (n := 4) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
          pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
        norm_num at h; linarith [(abs_le.mp h).2]
      have he121 : Real.exp (1.21 : ℝ) ≤ 3.359 := by
        rw [show (1.21 : ℝ) = 1 + 0.21 by norm_num, Real.exp_add]
        nlinarith [Real.exp_pos (0.21 : ℝ)]
      have hneg : (1 : ℝ) / 3.359 ≤ Real.exp (-1.21 : ℝ) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) he121
      unfold selSigmoid
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 + 1 / 3.359)
        (by linarith : 1 + 1 / 3.359 ≤ 1 + Real.exp (-1.21 : ℝ))
      linarith [show (1 + 1 / 3.359)⁻¹ ≤ (0.7706 : ℝ) by norm_num]
    let f := factoredBalStep 3 1 ηs
    have hfix : f xs = xs := by
      dsimp only [f, factoredBalStep]
      rw [hxs_sq, show δs = Real.log ((3 : ℝ) / 1) by simp [δs],
        selSigmoid_at_log' (by norm_num) (by norm_num)]; ring
    have hderiv_bd : ∀ z ∈ Set.Icc (1 : ℝ) (1.1 : ℝ),
        |1 - ηs * (selSigmoid (z ^ 2) - 3 / 4) -
          2 * ηs * z ^ 2 * (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)))| ≤ 1 / 4 := fun z hz => by
      have hz2_lo : (1 : ℝ) ≤ z ^ 2 := by nlinarith only [hz.1]
      have hz2_hi : z ^ 2 ≤ (1.21 : ℝ) := by nlinarith only [hz.1, hz.2]
      have hs_lo : (0.731 : ℝ) ≤ selSigmoid (z ^ 2) :=
        le_trans hsig_1_lo (selSigmoid_strictMono''.monotone hz2_lo)
      have hs_hi : selSigmoid (z ^ 2) ≤ (0.7706 : ℝ) :=
        le_trans (selSigmoid_strictMono''.monotone hz2_hi) hsig_121_hi
      set s := selSigmoid (z ^ 2)
      have hsd_lo : (0.7706 : ℝ) * (1 - 0.7706) ≤ s * (1 - s) := by nlinarith only [hs_lo, hs_hi]
      have hsd_hi : s * (1 - s) ≤ (0.731 : ℝ) * (1 - 0.731) := by nlinarith only [hs_lo, hs_hi]
      have hterm_lo : 2 * ηs * z ^ 2 * (s * (1 - s)) ≤ 2 * (2.31 : ℝ) * (1.21) * ((0.731) * (1 - 0.731)) := by
        have h1 : 2 * ηs * z ^ 2 ≤ 2 * (2.31 : ℝ) * 1.21 :=
          mul_le_mul (by linarith only [hηs_hi]) hz2_hi (by linarith only [hz2_lo]) (by norm_num)
        exact mul_le_mul h1 hsd_hi (by nlinarith only [hs_lo, hs_hi]) (by norm_num)
      have hterm_hi : 2 * (2.309 : ℝ) * 1 * ((0.7706) * (1 - 0.7706)) ≤ 2 * ηs * z ^ 2 * (s * (1 - s)) := by
        have h1 : 2 * (2.309 : ℝ) * 1 ≤ 2 * ηs * z ^ 2 :=
          mul_le_mul (by linarith only [hηs_lo]) hz2_lo (by norm_num) (by linarith only [hηs_lo])
        exact mul_le_mul h1 hsd_lo (by norm_num) (by linarith only [h1])
      rw [abs_le]
      constructor <;> nlinarith only [hηs_lo, hηs_hi, hs_lo, hs_hi, hterm_lo, hterm_hi]
    have hcontract : ∀ y ∈ Set.Icc (1 : ℝ) (1.1 : ℝ), |f y - xs| ≤ (1 / 4 : ℝ) * |y - xs| := by
      intro y hy
      rcases lt_trichotomy y xs with hlt | rfl | hgt
      · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope f _ hlt
          (fun w _ => (hasDerivAt_factoredBalStep' 3 1 ηs w).continuousAt.continuousWithinAt)
          (fun w _ => hasDerivAt_factoredBalStep' 3 1 ηs w)
        have hfeq : f y - xs = (1 - ηs * (selSigmoid (z ^ 2) - 3 / (3 + 1)) -
            2 * ηs * z ^ 2 * (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)))) * (y - xs) := by
          rw [hfix] at hslope
          have h4 : (3 : ℝ) + 1 = 4 := by norm_num
          have hne : xs - y ≠ 0 := by linarith only [hlt]
          rw [eq_div_iff hne] at hslope
          rw [h4] at hslope ⊢
          linarith only [hslope]
        rw [hfeq, hπ_eq, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hderiv_bd z ⟨le_trans hy.1 hz.1.le, le_trans hz.2.le (by linarith)⟩) (abs_nonneg _)
      · simp [hfix]
      · obtain ⟨z, hz, hslope⟩ := exists_hasDerivAt_eq_slope f _ hgt
          (fun w _ => (hasDerivAt_factoredBalStep' 3 1 ηs w).continuousAt.continuousWithinAt)
          (fun w _ => hasDerivAt_factoredBalStep' 3 1 ηs w)
        have hfeq : f y - xs = (1 - ηs * (selSigmoid (z ^ 2) - 3 / (3 + 1)) -
            2 * ηs * z ^ 2 * (selSigmoid (z ^ 2) * (1 - selSigmoid (z ^ 2)))) * (y - xs) := by
          rw [hfix] at hslope
          have h4 : (3 : ℝ) + 1 = 4 := by norm_num
          have hne : y - xs ≠ 0 := by linarith only [hgt]
          rw [eq_div_iff hne] at hslope
          rw [h4] at hslope ⊢
          linarith only [hslope]
        rw [hfeq, hπ_eq, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (hderiv_bd z ⟨le_trans (by linarith) hz.1.le, le_trans hz.2.le hy.2⟩) (abs_nonneg _)
    let seq := fun t : ℕ => f^[t] 1
    have hseq_bd : ∀ t : ℕ, seq t ∈ Set.Icc (1 : ℝ) (1.1 : ℝ) ∧ |seq t - xs| ≤ (1 / 4 : ℝ) ^ t := by
      intro t; induction t with
      | zero => exact ⟨⟨show (1 : ℝ) ≤ 1 from le_rfl, show (1 : ℝ) ≤ 1.1 by norm_num⟩, by
          show |1 - xs| ≤ (1 / 4 : ℝ) ^ 0
          rw [pow_zero, abs_of_neg (by linarith only [hxs_lo])]; linarith only [hxs_hi]⟩
      | succ t ih =>
          have hc := hcontract (seq t) ih.1
          have hstep : |seq (t + 1) - xs| ≤ (1 / 4 : ℝ) * |seq t - xs| := by
            simpa only [seq, Function.iterate_succ_apply'] using hc
          have hdist : |seq (t + 1) - xs| ≤ (1 / 4 : ℝ) ^ (t + 1) := by
            rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
          have hsmall : |seq (t + 1) - xs| ≤ (1 / 4 : ℝ) * (0.07 : ℝ) := by
            have h0 : |seq t - xs| ≤ 0.07 := by
              rw [abs_le]; constructor <;> linarith only [ih.1.1, ih.1.2, hxs_lo, hxs_hi]
            linarith only [hstep, h0]
          exact ⟨⟨by linarith only [(abs_le.mp hsmall).1, hxs_lo],
            by linarith only [(abs_le.mp hsmall).2, hxs_hi]⟩, hdist⟩
    have hseq_lim : Tendsto seq atTop (𝓝 xs) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun t => by
        rw [Real.norm_eq_abs]; exact (hseq_bd t).2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    have hst_eq : ∀ t : ℕ, stBal t = (seq t, seq t) := fun t => by
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [show stBal (t + 1) = factoredDupGDStep 3 1 ηs (stBal t) from
            Function.iterate_succ_apply' _ t _, ih]
          rw [show seq (t + 1) = f (seq t) from Function.iterate_succ_apply' _ t _]
          dsimp only [factoredDupGDStep, f, factoredBalStep]; ext <;> ring
    have hst_lim : Tendsto stBal atTop (𝓝 (xs, xs)) :=
      (hseq_lim.prodMk_nhds hseq_lim).congr (fun t => (hst_eq t).symm)
    have hδ_lim : Tendsto (fun t => (stBal t).1 * (stBal t).2) atTop (𝓝 δs) := by
      rw [← hxs_sq, sq]
      exact (continuous_fst.continuousAt.tendsto.comp hst_lim).mul (continuous_snd.continuousAt.tendsto.comp hst_lim)
    have hloss : Tendsto (fun t => dupLogitCE 3 1 ((stBal t).1 * (stBal t).2))
        atTop (𝓝 (binEntropy (3 / 4))) := by
      have hcont : ContinuousAt (dupLogitCE 3 1) δs := by
        have heq : dupLogitCE 3 1 = fun x => Real.log (1 + Real.exp x) - (3 / 4 : ℝ) * x :=
          funext fun x => by rw [dupLogitCE_eq_lse (by norm_num) (by norm_num), hπ_eq]
        rw [heq]
        exact ((continuousAt_const.add Real.continuous_exp.continuousAt).log
          (by positivity)).sub (continuousAt_const.mul continuousAt_id)
      have hmin : dupLogitCE 3 1 δs = binEntropy (3 / 4) := by
        have := (dupLogitCE_eq_entropy_add_kl (p := 3) (r := 1) (by norm_num) (by norm_num) δs).2.mpr
          (by simp [δs])
        rwa [hπ_eq] at this
      rw [← hmin]; exact hcont.tendsto.comp hδ_lim
    exact ⟨hst_lim, hloss⟩
  -- Part (b) unbalanced `(α₀, w₀) = (25, -5)` (`(u₀, v₀) = (20, 30)`) explicit `U₀ = 20` blowup
  have huv_eq : ∀ t : ℕ, toUV (stUnb t) = uvUnb t := fun t => by
    dsimp only [stUnb, uvUnb]
    rw [toUV_iterate, show toUV (25, -5) = (20, 30) by dsimp only [toUV]; norm_num]
  have hδ_uv : ∀ t : ℕ, (stUnb t).1 * (stUnb t).2 = ((uvUnb t).1 ^ 2 - (uvUnb t).2 ^ 2) / 4 :=
    fun t => by have := (factoredDup_uv_decoupling 3 1 ηs (stUnb t)).2.1; rwa [huv_eq t] at this
  have hc_uv : ∀ t : ℕ, (stUnb t).1 ^ 2 - (stUnb t).2 ^ 2 = (uvUnb t).1 * (uvUnb t).2 :=
    fun t => by have := (factoredDup_uv_decoupling 3 1 ηs (stUnb t)).2.2.1; rwa [huv_eq t] at this
  set am : ℝ := 1 + ηs * (3 / 4)
  set bm : ℝ := ηs * (3 / 4) - 1
  set ap : ℝ := 1 - ηs * (1 / 4)
  set bp : ℝ := 1 + ηs * (1 / 4)
  have hηs_sq3 : ηs ^ 2 * 3 = 16 := by
    dsimp only [ηs]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ham_ap_eq : am * ap = ηs / 2 := by dsimp only [am, ap]; linarith [hηs_sq3]
  have hbm_bp_eq : bm * bp = ηs / 2 := by dsimp only [bm, bp]; linarith [hηs_sq3]
  have hq_pos : (0 : ℝ) < 5 / 6 := by norm_num
  have hind : ∀ k : ℕ,
      20 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).1| ∧
      ((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k) * |(uvUnb (2 * k)).1| ≤ |(uvUnb (2 * k)).2| ∧
      |(uvUnb (2 * k)).2| ≤ (3 / 2 : ℝ) * |(uvUnb (2 * k)).1| := fun k => by
    induction k with
    | zero => dsimp only [uvUnb]; norm_num
    | succ k ih =>
        obtain ⟨hu_ge, hv_lo, hv_hi⟩ := ih
        set u := (uvUnb (2 * k)).1
        set v := (uvUnb (2 * k)).2
        have hu_pos : 0 < |u| := lt_of_lt_of_le (by positivity) hu_ge
        have hv_ge_14 : (7 / 5 : ℝ) * |u| ≤ |v| := by
          have : 0 ≤ (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k := by positivity
          nlinarith only [this, hu_pos, hv_lo]
        have hu2 : 400 * (121 / 100 : ℝ) ^ k ≤ u ^ 2 := by
          have h := pow_le_pow_left₀ (by positivity) hu_ge 2
          rw [sq_abs, mul_pow, show ((11 / 10 : ℝ) ^ k) ^ 2 = (121 / 100 : ℝ) ^ k by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h
          linarith
        have hv2 : (49 / 25 : ℝ) * u ^ 2 ≤ v ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hv_ge_14 2
          simpa only [mul_pow, sq_abs, show (7 / 5 : ℝ) ^ 2 = 49 / 25 by norm_num] using this
        set d₀ := (u ^ 2 - v ^ 2) / 4
        have hD_le_d₀ : 96 * (121 / 100 : ℝ) ^ k ≤ -d₀ := by dsimp only [d₀]; nlinarith only [hu2, hv2]
        set e₁ := ηs * selSigmoid d₀
        have he₁_pos : 0 < e₁ := mul_pos (by linarith only [hηs_lo]) (selSigmoid_bounds d₀).1
        have hqk_bd : 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 ≤ (1 / 9000 : ℝ) * (5 / 6 : ℝ) ^ k := by
          have h1 : (5 / 6 : ℝ) * (121 / 100 : ℝ) ^ 2 ≥ 1 := by norm_num
          have h2 : 1 ≤ ((5 / 6 : ℝ) * (121 / 100 : ℝ) ^ 2) ^ k := one_le_pow₀ h1
          rw [mul_pow] at h2
          rw [show (1 / 9000 : ℝ) * (5 / 6 : ℝ) ^ k = (5 / 6 : ℝ) ^ k / 9000 by ring,
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have h3 : (96 : ℝ) ^ 2 * ((121 / 100 : ℝ) ^ k) ^ 2 =
              9216 * ((121 / 100 : ℝ) ^ 2) ^ k := by
            rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
          nlinarith only [h2, h3, pow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) k]
        have he₁_le : e₁ ≤ (1 / 3000 : ℝ) * (5 / 6 : ℝ) ^ k := by
          have hD_pos : 0 < 96 * (121 / 100 : ℝ) ^ k := by positivity
          have heps : selSigmoid d₀ ≤ 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 :=
            calc selSigmoid d₀ ≤ selSigmoid (-(96 * (121 / 100 : ℝ) ^ k)) :=
                  selSigmoid_strictMono''.monotone (by linarith)
              _ ≤ Real.exp (-(96 * (121 / 100 : ℝ) ^ k)) := selSigmoid_neg_le_exp _
              _ = (Real.exp (96 * (121 / 100 : ℝ) ^ k))⁻¹ := Real.exp_neg _
              _ ≤ ((96 * (121 / 100 : ℝ) ^ k) ^ 2)⁻¹ :=
                  inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
              _ = 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 := (one_div _).symm
          have h1 := mul_le_mul_of_nonneg_left (le_trans heps hqk_bd) (by linarith : 0 ≤ ηs)
          dsimp only [e₁]; nlinarith only [h1, hηs_hi, pow_nonneg hq_pos.le k]
        have hqk_le1 : (5 / 6 : ℝ) ^ k ≤ 1 := pow_le_one₀ hq_pos.le (by norm_num)
        have he₁_tiny : e₁ ≤ 1 / 3000 := by nlinarith only [he₁_le, hqk_le1]
        have hstep1 : uvUnb (2 * k + 1) = ((am - e₁) * u, -(bm - e₁) * v) := by
          dsimp only [uvUnb]
          rw [show 2 * k + 1 = (2 * k).succ by rfl, Function.iterate_succ_apply']
          dsimp only [factoredUVStep, u, v, d₀, am, bm, e₁]; rw [hπ_eq]; ext <;> ring
        set u₁ := (uvUnb (2 * k + 1)).1
        set v₁ := (uvUnb (2 * k + 1)).2
        have hu₁_abs : |u₁| = (am - e₁) * |u| := by
          rw [show u₁ = (am - e₁) * u from congrArg Prod.fst hstep1,
            abs_mul, abs_of_pos (by dsimp only [am]; linarith)]
        have hv₁_abs : |v₁| = (bm - e₁) * |v| := by
          rw [show v₁ = -(bm - e₁) * v from congrArg Prod.snd hstep1,
            abs_mul, abs_neg, abs_of_pos (by dsimp only [bm]; linarith)]
        have hu₁_ge : (27 / 10 : ℝ) * |u| ≤ |u₁| := by rw [hu₁_abs]; dsimp only [am]; nlinarith only [hηs_lo, he₁_tiny, hu_pos]
        have hv₁_le : |v₁| ≤ (27 / 25 : ℝ) * |u₁| * (3 / 5) := by
          rw [hv₁_abs, hu₁_abs]; dsimp only [bm, am]; nlinarith only [hv_hi, hηs_lo, hηs_hi, he₁_pos, he₁_tiny, hu_pos]
        set d₁ := (u₁ ^ 2 - v₁ ^ 2) / 4
        have hD_le_d₁ : 96 * (121 / 100 : ℝ) ^ k ≤ d₁ := by
          have hv₁_bd : |v₁| ≤ (162 / 250 : ℝ) * |u₁| := by linarith
          have hv₁_sq : v₁ ^ 2 ≤ (162 / 250 : ℝ) ^ 2 * u₁ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg v₁) hv₁_bd 2
            simpa only [mul_pow, sq_abs] using this
          have hu₁_sq : (27 / 10 : ℝ) ^ 2 * u ^ 2 ≤ u₁ ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hu₁_ge 2
            simpa only [mul_pow, sq_abs] using this
          dsimp only [d₁]; nlinarith only [hu2, hu₁_sq, hv₁_sq]
        set e₂ := ηs * (1 - selSigmoid d₁)
        have he₂_pos : 0 < e₂ := mul_pos (by linarith) (by linarith [(selSigmoid_bounds d₁).2])
        have he₂_le : e₂ ≤ (1 / 3000 : ℝ) * (5 / 6 : ℝ) ^ k := by
          have hD_pos : 0 < 96 * (121 / 100 : ℝ) ^ k := by positivity
          have heps : 1 - selSigmoid d₁ ≤ 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 :=
            calc 1 - selSigmoid d₁ ≤ 1 - selSigmoid (96 * (121 / 100 : ℝ) ^ k) := by
                  linarith [selSigmoid_strictMono''.monotone hD_le_d₁]
              _ ≤ Real.exp (-(96 * (121 / 100 : ℝ) ^ k)) := one_sub_selSigmoid_le_exp _
              _ = (Real.exp (96 * (121 / 100 : ℝ) ^ k))⁻¹ := Real.exp_neg _
              _ ≤ ((96 * (121 / 100 : ℝ) ^ k) ^ 2)⁻¹ :=
                  inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
              _ = 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 := (one_div _).symm
          have h1 := mul_le_mul_of_nonneg_left (le_trans heps hqk_bd) (by linarith : 0 ≤ ηs)
          dsimp only [e₂]; nlinarith only [h1, hηs_hi, pow_nonneg hq_pos.le k]
        have he₂_tiny : e₂ ≤ 1 / 3000 := by nlinarith only [he₂_le, hqk_le1]
        have hstep2 : uvUnb (2 * (k + 1)) = ((ap + e₂) * u₁, (bp - e₂) * v₁) := by
          dsimp only [uvUnb]
          rw [show 2 * (k + 1) = (2 * k + 1).succ by omega, Function.iterate_succ_apply']
          dsimp only [factoredUVStep, u₁, v₁, d₁, ap, bp, e₂]; rw [hπ_eq]; ext <;> ring
        have hu₂_abs : |(uvUnb (2 * (k + 1))).1| = (ap + e₂) * (am - e₁) * |u| := by
          rw [show (uvUnb (2 * (k + 1))).1 = (ap + e₂) * u₁ from congrArg Prod.fst hstep2,
            abs_mul, abs_of_pos (by dsimp only [ap]; linarith), hu₁_abs]; ring
        have hv₂_abs : |(uvUnb (2 * (k + 1))).2| = (bp - e₂) * (bm - e₁) * |v| := by
          rw [show (uvUnb (2 * (k + 1))).2 = (bp - e₂) * v₁ from congrArg Prod.snd hstep2,
            abs_mul, abs_of_pos (by dsimp only [bp]; linarith), hv₁_abs]; ring
        have hprod_ge : (11 / 10 : ℝ) ≤ (ap + e₂) * (am - e₁) := by
          dsimp only [ap, am] at *; nlinarith only [ham_ap_eq, hηs_lo, hηs_hi, he₁_pos, he₁_tiny, he₂_pos]
        have hrat_hi : (bp - e₂) * (bm - e₁) ≤ (ap + e₂) * (am - e₁) := by
          have h1 : bm - e₁ ≤ (bm / am) * (am - e₁) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by dsimp only [am]; linarith)]
            dsimp only [bm, am]; nlinarith only [he₁_pos, hηs_lo]
          have h2 : bp - e₂ ≤ (bp / ap) * (ap + e₂) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (by dsimp only [ap]; linarith)]
            dsimp only [bp, ap]; nlinarith only [he₂_pos, hηs_lo, hηs_hi]
          calc (bp - e₂) * (bm - e₁)
              ≤ ((bp / ap) * (ap + e₂)) * ((bm / am) * (am - e₁)) :=
                mul_le_mul h2 h1 (by dsimp only [bm]; linarith)
                  (by dsimp only [bp, ap]; exact mul_nonneg (div_nonneg (by linarith only [hηs_lo]) (by linarith only [hηs_hi])) (by linarith only [hηs_hi, he₂_pos]))
            _ = ((bm * bp) / (am * ap)) * ((ap + e₂) * (am - e₁)) := by ring
            _ = (ap + e₂) * (am - e₁) := by
                rw [hbm_bp_eq, ham_ap_eq, div_self (by positivity), one_mul]
        have hrat_lo : (1 - (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k) * ((ap + e₂) * (am - e₁)) ≤
            (bp - e₂) * (bm - e₁) := by
          set em := (1 / 3000 : ℝ) * (5 / 6 : ℝ) ^ k
          have hkey : (1 - (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k) * (ap + e₂) * (am - e₁) ≤
              (bp - e₂) * (bm - e₁) := by
            -- Direct expansion using `bm * bp = am * ap` and `em ≤ 1/3000`
            have hdiff : (bm - e₁) * (bp - e₂) - (am - e₁) * (ap + e₂) =
                -(e₁ * (bp - ap) + e₂ * (bm + am) - 2 * e₁ * e₂) := by
              nlinarith only [hbm_bp_eq, ham_ap_eq]
            have herr : e₁ * (bp - ap) + e₂ * (bm + am) - 2 * e₁ * e₂ ≤ 7 * em := by
              dsimp only [bp, ap, bm, am]; nlinarith only [he₁_pos, he₂_pos, he₁_le, he₂_le, hηs_hi]
            have hprod_lb : (11 / 10 : ℝ) ≤ (ap + e₂) * (am - e₁) := hprod_ge
            have h1 : (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k * ((ap + e₂) * (am - e₁)) ≥ 30 * em * (11 / 10) := by
              dsimp only [em]; nlinarith only [hprod_lb, pow_nonneg hq_pos.le k]
            linarith only [hdiff, herr, h1, show (0 : ℝ) ≤ em by dsimp only [em]; positivity]
          linarith only [hkey]
        refine ⟨?_, ?_, ?_⟩
        · rw [hu₂_abs]
          calc 20 * (11 / 10 : ℝ) ^ (k + 1) = (11 / 10) * (20 * (11 / 10 : ℝ) ^ k) := by ring
            _ ≤ (ap + e₂) * (am - e₁) * |u| :=
                mul_le_mul hprod_ge hu_ge (by positivity) (by linarith only [hprod_ge])
        · rw [hv₂_abs, hu₂_abs]
          have hrk_le : (7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k ≤ 3 / 2 := by linarith
          have hstep_r : (7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ (k + 1) ≤
              ((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k) *
              (1 - (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k) := by
            rw [pow_succ]; nlinarith only [hqk_le1, pow_nonneg hq_pos.le k]
          calc ((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ (k + 1)) *
                ((ap + e₂) * (am - e₁) * |u|)
              ≤ ((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k) *
                (1 - (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k) * ((ap + e₂) * (am - e₁) * |u|) :=
                mul_le_mul_of_nonneg_right hstep_r (by positivity)
            _ = (1 - (1 / 100 : ℝ) * (5 / 6 : ℝ) ^ k) * ((ap + e₂) * (am - e₁)) *
                (((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k) * |u|) := by ring
            _ ≤ (bp - e₂) * (bm - e₁) * |v| :=
                mul_le_mul hrat_lo hv_lo (by positivity)
                  (mul_nonneg (by dsimp only [bp]; linarith only [hηs_lo, he₂_tiny])
                    (by dsimp only [bm]; linarith only [hηs_lo, he₁_tiny]))
        · rw [hv₂_abs, hu₂_abs]
          calc (bp - e₂) * (bm - e₁) * |v|
              ≤ (ap + e₂) * (am - e₁) * ((3 / 2 : ℝ) * |u|) :=
                mul_le_mul hrat_hi hv_hi (abs_nonneg v) (by positivity)
            _ = (3 / 2 : ℝ) * ((ap + e₂) * (am - e₁) * |u|) := by ring
  have huv_lb : ∀ k : ℕ, 20 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).1| ∧
      28 * (11 / 10 : ℝ) ^ k ≤ |(uvUnb (2 * k)).2| := fun k => by
    obtain ⟨hu_ge, hv_lo, _⟩ := hind k
    refine ⟨hu_ge, ?_⟩
    have h0 : 0 ≤ (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k := by positivity
    calc 28 * (11 / 10 : ℝ) ^ k
        = (7 / 5) * (20 * (11 / 10 : ℝ) ^ k) := by ring
      _ ≤ (7 / 5) * |(uvUnb (2 * k)).1| := mul_le_mul_of_nonneg_left hu_ge (by norm_num)
      _ ≤ ((7 / 5 : ℝ) + (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k) * |(uvUnb (2 * k)).1| :=
          mul_le_mul_of_nonneg_right (by linarith only [h0]) (abs_nonneg _)
      _ ≤ |(uvUnb (2 * k)).2| := hv_lo
  have hpow_top : Tendsto (fun k : ℕ => (121 / 100 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hd0_le : ∀ k : ℕ, (stUnb (2 * k)).1 * (stUnb (2 * k)).2 ≤ -(96 * (121 / 100 : ℝ) ^ k) :=
    fun k => by
      obtain ⟨hu_ge, hv_lo, _⟩ := hind k
      have hu2 : 400 * (121 / 100 : ℝ) ^ k ≤ (uvUnb (2 * k)).1 ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) hu_ge 2
        rw [sq_abs, mul_pow, show ((11 / 10 : ℝ) ^ k) ^ 2 = (121 / 100 : ℝ) ^ k by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h; linarith
      have hv2 : (49 / 25 : ℝ) * (uvUnb (2 * k)).1 ^ 2 ≤ (uvUnb (2 * k)).2 ^ 2 := by
        have h : (7 / 5 : ℝ) * |(uvUnb (2 * k)).1| ≤ |(uvUnb (2 * k)).2| := by
          have h0 : 0 ≤ (1 / 10 : ℝ) * (5 / 6 : ℝ) ^ k := by positivity
          nlinarith only [hv_lo, h0, abs_nonneg (uvUnb (2 * k)).1]
        have h2 := pow_le_pow_left₀ (by positivity) h 2
        simpa only [mul_pow, sq_abs, show (7 / 5 : ℝ) ^ 2 = 49 / 25 by norm_num] using h2
      rw [hδ_uv (2 * k)]; nlinarith only [hu2, hv2]
  have hd1_ge : ∀ k : ℕ, 96 * (121 / 100 : ℝ) ^ k ≤ (stUnb (2 * k + 1)).1 * (stUnb (2 * k + 1)).2 :=
    fun k => by
      obtain ⟨hu_ge, _, hv_hi⟩ := hind k
      set d₀ := ((uvUnb (2 * k)).1 ^ 2 - (uvUnb (2 * k)).2 ^ 2) / 4
      have hd₀_le := hd0_le k; rw [hδ_uv (2 * k)] at hd₀_le
      set e₁ := ηs * selSigmoid d₀
      have he₁_pos : 0 < e₁ := mul_pos (by linarith) (selSigmoid_bounds d₀).1
      have he₁_tiny : e₁ ≤ 1 / 3000 := by
        have hD_pos : 0 < 96 * (121 / 100 : ℝ) ^ k := by positivity
        have hpow : (1 : ℝ) ≤ (121 / 100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have heps : selSigmoid d₀ ≤ 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 :=
          calc selSigmoid d₀ ≤ selSigmoid (-(96 * (121 / 100 : ℝ) ^ k)) :=
                selSigmoid_strictMono''.monotone hd₀_le
            _ ≤ Real.exp (-(96 * (121 / 100 : ℝ) ^ k)) := selSigmoid_neg_le_exp _
            _ = (Real.exp (96 * (121 / 100 : ℝ) ^ k))⁻¹ := Real.exp_neg _
            _ ≤ ((96 * (121 / 100 : ℝ) ^ k) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos hD_pos) (sq_le_exp_of_nonneg hD_pos.le)
            _ = 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 := (one_div _).symm
        have h1 : (96 : ℝ) ^ 2 ≤ (96 * (121 / 100 : ℝ) ^ k) ^ 2 := by nlinarith only [hpow]
        have hfrac : 1 / (96 * (121 / 100 : ℝ) ^ k) ^ 2 ≤ 1 / (96 : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
        have h12 : ηs * selSigmoid d₀ ≤ ηs * (1 / (96 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (le_trans heps hfrac) (by linarith only [hηs_lo])
        dsimp only [e₁]; linarith only [h12, hηs_hi]
      have hstep1 : uvUnb (2 * k + 1) =
          ((am - e₁) * (uvUnb (2 * k)).1, -(bm - e₁) * (uvUnb (2 * k)).2) := by
        dsimp only [uvUnb]
        rw [show 2 * k + 1 = (2 * k).succ by rfl, Function.iterate_succ_apply']
        dsimp only [factoredUVStep, d₀, am, bm, e₁]; rw [hπ_eq]; ext <;> ring
      have hu₁_abs : |(uvUnb (2 * k + 1)).1| = (am - e₁) * |(uvUnb (2 * k)).1| := by
        rw [show (uvUnb (2 * k + 1)).1 = (am - e₁) * (uvUnb (2 * k)).1 from congrArg Prod.fst hstep1,
          abs_mul, abs_of_pos (by dsimp only [am]; linarith)]
      have hv₁_abs : |(uvUnb (2 * k + 1)).2| = (bm - e₁) * |(uvUnb (2 * k)).2| := by
        rw [show (uvUnb (2 * k + 1)).2 = -(bm - e₁) * (uvUnb (2 * k)).2 from congrArg Prod.snd hstep1,
          abs_mul, abs_neg, abs_of_pos (by dsimp only [bm]; linarith)]
      have hv₁_bd : |(uvUnb (2 * k + 1)).2| ≤ (162 / 250 : ℝ) * |(uvUnb (2 * k + 1)).1| := by
        rw [hv₁_abs, hu₁_abs]; dsimp only [bm, am]; nlinarith only [hv_hi, hηs_lo, hηs_hi, he₁_pos, he₁_tiny, abs_nonneg (uvUnb (2 * k)).1]
      have hv₁_sq : (uvUnb (2 * k + 1)).2 ^ 2 ≤ (162 / 250 : ℝ) ^ 2 * (uvUnb (2 * k + 1)).1 ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hv₁_bd 2
        simpa only [mul_pow, sq_abs] using this
      have hu₁_sq : (27 / 10 : ℝ) ^ 2 * (400 * (121 / 100 : ℝ) ^ k) ≤ (uvUnb (2 * k + 1)).1 ^ 2 := by
        have h1 : (27 / 10 : ℝ) * (20 * (11 / 10 : ℝ) ^ k) ≤ |(uvUnb (2 * k + 1)).1| := by
          rw [hu₁_abs]; dsimp only [am]; nlinarith only [hu_ge, hηs_lo, he₁_tiny, pow_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) k]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [sq_abs, mul_pow, mul_pow, show ((11 / 10 : ℝ) ^ k) ^ 2 = (121 / 100 : ℝ) ^ k by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num] at h2
        linarith
      rw [hδ_uv (2 * k + 1)]; nlinarith only [hu₁_sq, hv₁_sq]
  have hc_top : Tendsto (fun k : ℕ => |(stUnb (2 * k)).1 ^ 2 - (stUnb (2 * k)).2 ^ 2|) atTop atTop :=
    tendsto_atTop_mono (fun k => by
      obtain ⟨hu, hv⟩ := huv_lb k
      rw [hc_uv (2 * k), abs_mul]
      have h := mul_le_mul hu hv (by positivity) (abs_nonneg _)
      have hpow : ((11 / 10 : ℝ) ^ k) * ((11 / 10 : ℝ) ^ k) = (121 / 100 : ℝ) ^ k := by
        rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
      linarith [h, hpow]) (hpow_top.const_mul_atTop (by norm_num : (0 : ℝ) < 560))
  have hd0_bot : Tendsto (fun k : ℕ => (stUnb (2 * k)).1 * (stUnb (2 * k)).2) atTop atBot :=
    tendsto_atBot_mono hd0_le (tendsto_neg_atTop_atBot.comp (hpow_top.const_mul_atTop (by norm_num)))
  have hd1_top : Tendsto (fun k : ℕ => (stUnb (2 * k + 1)).1 * (stUnb (2 * k + 1)).2) atTop atTop :=
    tendsto_atTop_mono hd1_ge (hpow_top.const_mul_atTop (by norm_num))
  have hloss_top : Tendsto (fun k : ℕ => dupLogitCE 3 1 ((stUnb (2 * k)).1 * (stUnb (2 * k)).2))
      atTop atTop :=
    tendsto_atTop_mono (fun k => by
      rw [dupLogitCE_eq_lse (by norm_num) (by norm_num), hπ_eq]
      have hlog_nn : 0 ≤ Real.log (1 + Real.exp ((stUnb (2 * k)).1 * (stUnb (2 * k)).2)) :=
        Real.log_nonneg (by linarith [Real.exp_pos ((stUnb (2 * k)).1 * (stUnb (2 * k)).2)])
      nlinarith only [hlog_nn, hd0_le k]) (hpow_top.const_mul_atTop (by norm_num : (0 : ℝ) < 72))
  exact ⟨hηc_init, hpartA, hηs_lt_83, hηs_lt_eos, hbal_conv.1, hbal_conv.2,
    huv_lb, hc_top, hd0_bot, hd1_top, hloss_top⟩

/-- **Sharpness Counterexample**: initializing directly on the zero-gradient hyperbola
`(α₀, w₀) = (1000, log 3 / 1000)` at `p = 3, r = 1, η = 1` stays fixed forever with
`c* = c₀ > 10⁵` and `η_c(c*) < 1 = η`, proving the `∀ t, δ_t ≠ δ*` hypothesis in
`factoredDup_self_balancing_eos_cap` is mathematically necessary and not a proof artifact. -/
theorem m50_exact_hyperbola_counterexample :
    let δs := Real.log 3
    let st₀ : ℝ × ℝ := (1000, δs / 1000)
    let c₀ := st₀.1 ^ 2 - st₀.2 ^ 2
    let ηc := 2 / (Real.sqrt (c₀ ^ 2 + 4 * δs ^ 2) * ((3 / 4 : ℝ) * (1 / 4 : ℝ)))
    (∀ t : ℕ, (factoredDupGDStep 3 1 1)^[t] st₀ = st₀) ∧
    (10 : ℝ) ^ 5 < c₀ ∧
    ηc < 1 := by
  intro δs st₀ c₀ ηc
  have heq : st₀.1 * st₀.2 = Real.log ((3 : ℝ) / 1) := by dsimp only [st₀, δs]; rw [div_one]; ring
  have hfix : factoredDupGDStep 3 1 1 st₀ = st₀ :=
    (factoredDup_hyperbola_eos_threshold (p := 3) (r := 1) (η := 1)
      (by norm_num) (by norm_num) heq).1
  have hiter : ∀ t : ℕ, (factoredDupGDStep 3 1 1)^[t] st₀ = st₀ := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hfix]
  have hδs_lt : δs < 2 := (log_three_bounds).2.trans (by norm_num)
  have hδs_pos : 0 < δs := Real.log_pos (by norm_num)
  have hc0_gt : (10 : ℝ) ^ 5 < c₀ := by dsimp only [c₀, st₀]; nlinarith
  have hηc_lt : ηc < 1 := by
    dsimp only [ηc]
    have hrad : c₀ ≤ Real.sqrt (c₀ ^ 2 + 4 * δs ^ 2) :=
      calc c₀ = Real.sqrt (c₀ ^ 2) := (Real.sqrt_sq (by linarith : 0 ≤ c₀)).symm
        _ ≤ Real.sqrt (c₀ ^ 2 + 4 * δs ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg δs])
    rw [div_lt_one (by positivity)]; nlinarith
  exact ⟨hiter, hc0_gt, hηc_lt⟩

end TheoryLab.NNSubRiemannian.M50FactoredGlobal
