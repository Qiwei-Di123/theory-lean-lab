import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A53SwiGLUDiscreteGDAndEoS
import TheoryLab.NNSubRiemannian.O58BilinearHorseshoeAndBlowup

/-!
# A54 (`A-4` | `A48 × A49 × A53 × O58`):
# `SwiGLU` `η silu(s) = 2` Full 3-Branch Horseshoe & Sub-Escape Period-3,
# Coupled 2D Discrete-GD No-Stationary-Point Law, Forced EoS Overshoot,
# Sustained Phase-0 Escape, and Wrong-Sign Discrete Jump Across `s = 0`

Bridges `A53` (`condSel_fixed_s_eq_balG`, `condSel_fixed_s_iter_balG`) directly to **`O58`**
(`O58.balG_peak_vs_right_fixed`, `O58.balG_two_full_horseshoe_tracking`,
`O58.balG_two_all_minimal_periods`, `O58.balG_subtwo_period3`) and closes key coupled 2D
discrete-GD structural laws of `FRAMEWORK.md` **`A-4`**:

1. **Non-Vacuous Target-`μ` Gate Existence & Fixed-`s` `A53 × O58` Horseshoe / Blowup**:
   - `condSel_exists_s_for_target_mu`: for ALL `η > 0, μ > 0`, `∃ s > 0, η * silu s = μ`.
   - `condSel_readout_escape_threshold_iff`: exact `4(1 + ζ)³ - 27(2 + ζ) = (ζ - 2)(2ζ + 5)²`
     escape boundary at `ζ = η * silu s = 2`, global `[0, 2 + ζ]` invariance for `ζ ≤ 2`,
     `u_t, c_t², L_t → +∞` for `u₀ > 2 + ζ`, and 1-step peak blowup whenever `ζ > 2`.
   - `condSel_readout_mu_two_horseshoe`: at `η * silu s = 2` (`s > 0`), EVERY infinite symbol
     sequence `σ : ℕ → Fin 3` is realized by `c₀ ≥ 0`, and EVERY minimal period `p ≥ 1` is
     realized by a strictly positive readout `c₀ > 0`!
   - `condSel_readout_subtwo_period3`: at `η * silu s = 17/10 < 2` (`s > 0`), exact minimal
     Period-3 orbit `c₀ > 0` strictly inside invariant `[0, 2916/1000]`.

2. **Coupled 2D Discrete-GD No-Stationary-Point Law & Forced EoS Readout Overshoot**:
   - `condSelGradS_at_optU`: via 1-line chain rule on `ψ(τ) = (1/4)/(1 + exp(2τ))`, proves
     `signedCondSelGradS (condSelOptU s) s = -(1/2) * exp (2 * s) / (1 + exp (2 * s))² < 0`
     for ALL `s ≠ 0` (covering both right-sign `s > 0` and wrong-sign `s < 0`!).
   - `condSelGradS_neg_of_le_optU`: by linearity in `p = c²` between `p = 0` and `p = condSelOptU s`,
     proves **`condSelGradS c s < 0`** strictly for ALL `s > 0, c ≠ 0, c² ≤ condSelOptU s`.
   - `condSel_no_finite_stationary_point`: for ALL `c ≠ 0, s ∈ ℝ`,
     `¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0)`.
   - `condSel_coupled_no_conv_finite`: NO coupled 2D discrete-GD trajectory `(c_t, s_t)` (`η > 0`)
     can converge to any finite `(c*, s*)` with `c* ≠ 0`.
   - `condSel_coupled_periodic_must_overshoot`: along ANY coupled 2D `p`-periodic orbit (`p ≥ 1`)
     with `c_t ≠ 0 ∧ 0 < s_t`, `∑_{t < p} condSelGradS c_t s_t = 0` forces
     **`∃ t < p, condSelOptU (s_t) < (c_t)²`** (strict readout overshoot above optimum!).

3. **Wrong-Sign No-Stationary-Point Law, Discrete Jump Across `s = 0`, & 2-Step Phase-0 Climb**:
   - `negCondSel_no_finite_stationary_point`: for ALL `c ≠ 0, s ∈ ℝ`,
     `¬ (negCondSelGradC c s = 0 ∧ negCondSelGradS c s = 0)`.
   - `negCondSel_discrete_escape_past_zero`: at `(c₀, s₀) = (2, -1)` with standard `η = 1/2`,
     1 discrete step on `negCondSelLoss` gives **`s₁ > 0`** (breaking `A49`'s continuous-time
     `s ≤ 0` trap in 1 step!).
   - `condSel_coupled_phase0_two_step_escape`: for ALL `0 < c₀ ≤ 1` and `0 < η ≤ 1`,
     2 coupled steps from `(c₀, 0)` satisfy `c₁ = c₀`, `0 < s₁ = η c₀² / 4 ≤ 1/4`,
     `condSelLoss c₁ s₁ < 1/4`, and **`s₁ < s₂`** (sustained positive gate climb!).

4. **Concrete Witness (`a54_swiglu_coupled_2d_and_horseshoe_witness`)**.
-/

open Filter Topology
open scoped BigOperators
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.O55BilinearFull
open TheoryLab.NNSubRiemannian.O58BilinearHorseshoe

namespace TheoryLab.NNSubRiemannian.A54SwiGLUCoupled

/-! ### 1. Non-Vacuous Target-`μ` Gate Existence & Fixed-`s` `A53 × O58` Horseshoe / Blowup -/

private lemma silu_pos' {s : ℝ} (hs : 0 < s) : 0 < silu s := by
  unfold silu sigmoid
  exact mul_pos hs (inv_pos.mpr (by linarith [Real.exp_pos (-s)]))

/-- For ALL `η > 0, μ > 0`, there exists a gate logit `s > 0` achieving `η * silu s = μ`. -/
theorem condSel_exists_s_for_target_mu {η μ : ℝ} (hη : 0 < η) (hμ : 0 < μ) :
    ∃ s : ℝ, 0 < s ∧ η * silu s = μ := by
  let S : ℝ := max 2 (2 * μ / η)
  have hS_pos : 0 < S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)
  have hS_ge : 2 * μ / η ≤ S := le_max_right _ _
  have h0 : η * silu 0 = 0 := by unfold silu; simp
  have hS_gt : μ < η * silu S := by
    have he : Real.exp (-S) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hden : 0 < 1 + Real.exp (-S) := by linarith [Real.exp_pos (-S)]
    have hsilu : S / 2 < silu S := by
      unfold silu sigmoid; rw [← div_eq_mul_inv]
      exact div_lt_div_of_pos_left hS_pos hden (by linarith)
    have hmul : μ ≤ η * (S / 2) := by
      have := (div_le_iff₀' hη).mp hS_ge; linarith
    have := mul_lt_mul_of_pos_left hsilu hη
    linarith
  have hcont : ContinuousOn (fun s => η * silu s) (Set.Icc 0 S) :=
    ((continuous_const.mul (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_silu' s).continuousAt))).continuousOn
  obtain ⟨s, hs, hseq⟩ := intermediate_value_Icc hS_pos.le hcont ⟨h0.symm ▸ hμ.le, hS_gt.le⟩
  have hs_ne : s ≠ 0 := fun h => by rw [h, h0] at hseq; linarith
  exact ⟨s, lt_of_le_of_ne hs.1 hs_ne.symm, hseq⟩

/-- Exact `η * silu s = 2` escape threshold, invariance, and blowup for `SwiGLU` readout GD. -/
theorem condSel_readout_escape_threshold_iff {η s : ℝ} (hη : 0 < η) (hs : 0 < s) :
    let ζ := η * silu s
    let α := condSelAlpha s
    let u := fun c₀ t => ζ * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    (4 * (1 + ζ) ^ 3 - 27 * (2 + ζ) = (ζ - 2) * (2 * ζ + 5) ^ 2) ∧
    (ζ ≤ 2 → ∀ c₀, 0 ≤ u c₀ 0 → u c₀ 0 ≤ 2 + ζ → ∀ t, 0 ≤ u c₀ t ∧ u c₀ t ≤ 2 + ζ) ∧
    (∀ c₀, 2 + ζ < u c₀ 0 →
      Tendsto (u c₀) atTop atTop ∧
      Tendsto (fun t => condSelLoss ((condSelReadoutStep η s)^[t] c₀) s) atTop atTop) ∧
    (2 < ζ → ∀ c₀, u c₀ 0 = (1 + ζ) / 3 →
      2 + ζ < u c₀ 1 ∧ Tendsto (u c₀) atTop atTop) := by
  intro ζ α u
  have hζ_pos : 0 < ζ := mul_pos hη (silu_pos' hs)
  have hα_pos : 0 < α := condSelAlpha_pos hs
  have hu_eq : ∀ c₀ t, u c₀ t = (balG ζ)^[t] (u c₀ 0) := fun c₀ t => by
    simpa [u, ζ, α] using condSel_fixed_s_iter_balG η s c₀ t
  refine ⟨(balG_peak_vs_right_fixed ζ).1, ?_, ?_, ?_⟩
  · intro hζ2 c₀ h0 h2 t
    rw [hu_eq c₀ t]
    induction t with
    | zero => simpa using ⟨h0, h2⟩
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact balG_invariant_Icc_of_le_two hζ_pos hζ2 ih.1 ih.2
  · intro c₀ hgt
    have hb := balG_above_right_fixed_blowup hζ_pos hgt
    have hu_lim : Tendsto (u c₀) atTop atTop := by
      have : u c₀ = fun t => (balG ζ)^[t] (u c₀ 0) := funext (hu_eq c₀)
      rw [this]; exact hb.2.2.1
    refine ⟨hu_lim, ?_⟩
    have hL_eq : (fun t => condSelLoss ((condSelReadoutStep η s)^[t] c₀) s) =
        fun t => (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) +
          ((1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) / ζ ^ 2) * (u c₀ t - ζ) ^ 2 := funext fun t => by
      rw [condSelLoss_eq_opt_add_sq]
      dsimp only [u, α]
      field_simp [hζ_pos.ne']
    rw [hL_eq]
    have hsub : Tendsto (fun t => u c₀ t - ζ) atTop atTop := by
      simpa [sub_eq_add_neg] using hu_lim.atTop_add (tendsto_const_nhds (x := -ζ))
    have hsq : Tendsto (fun t => (u c₀ t - ζ) ^ 2) atTop atTop :=
      Filter.tendsto_atTop_mono' atTop
        (Filter.eventually_atTop.mpr (by
          rcases Filter.eventually_atTop.mp (hsub.eventually_ge_atTop 1) with ⟨N, hN⟩
          exact ⟨N, fun t ht => by nlinarith only [hN t ht]⟩)) hsub
    have hcoef : 0 < (1 / 4 : ℝ) / (1 + Real.exp (-2 * s)) / ζ ^ 2 := by positivity
    exact tendsto_atTop_mono (fun t => by
      have : (0 : ℝ) ≤ (1 / 4 : ℝ) / (1 + Real.exp (2 * s)) := by positivity
      linarith) (hsq.const_mul_atTop hcoef)
  · intro hζ2 c₀ hpeak
    have h1_val : (balG ζ)^[1] (u c₀ 0) = (4 / 27) * (1 + ζ) ^ 3 := by
      simp only [Function.iterate_one, hpeak, balG]; ring
    have h1_gt : 2 + ζ < (balG ζ)^[1] (u c₀ 0) := by
      rw [h1_val]; exact ((balG_peak_vs_right_fixed ζ).2.2.2 hζ_pos).mpr hζ2
    have htail := balG_above_right_fixed_blowup hζ_pos h1_gt
    refine ⟨by rw [hu_eq c₀ 1]; exact h1_gt, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
    have heq : (fun t => u c₀ (t + 1)) = fun t => (balG ζ)^[t] ((balG ζ)^[1] (u c₀ 0)) :=
      funext fun t => by rw [hu_eq c₀ (t + 1), Function.iterate_add_apply]
    rw [heq]; exact htail.2.2.1

/-- **Full 3-Branch Horseshoe & All Minimal Periods in `SwiGLU` Readout GD (`η * silu s = 2`)**. -/
theorem condSel_readout_mu_two_horseshoe {η s : ℝ} (_hη : 0 < η) (hs : 0 < s)
    (hμ2 : η * silu s = 2) :
    let α := condSelAlpha s
    let u := fun c₀ t => 2 * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    (∀ σ : ℕ → Fin 3, ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ t : ℕ, u c₀ t ∈ horseInt (σ t)) ∧
    (∀ p : ℕ, 0 < p → ∃ c₀ : ℝ, 0 < c₀ ∧
      u c₀ p = u c₀ 0 ∧ ∀ k : ℕ, 0 < k → k < p → u c₀ k ≠ u c₀ 0) := by
  intro α u
  have hα_pos : 0 < α := condSelAlpha_pos hs
  have hu_eq : ∀ c₀ t, u c₀ t = (balG 2)^[t] (2 * α * c₀ ^ 2) := fun c₀ t => by
    have := condSel_fixed_s_iter_balG η s c₀ t
    dsimp only at this; rw [hμ2] at this; exact this
  have hrealize : ∀ x : ℝ, 0 ≤ x → ∃ c₀ : ℝ, 0 ≤ c₀ ∧ 2 * α * c₀ ^ 2 = x := fun x hx => by
    refine ⟨Real.sqrt (x / (2 * α)), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (div_nonneg hx (by positivity))]
    field_simp [hα_pos.ne']
  constructor
  · intro σ
    obtain ⟨x, hx, htr⟩ := balG_two_full_horseshoe_tracking σ
    obtain ⟨c₀, hc₀, hcx⟩ := hrealize x hx.1
    exact ⟨c₀, hc₀, fun t => by rw [hu_eq c₀ t, hcx]; exact htr t⟩
  · intro p hp
    obtain ⟨x, hx, hper, hmin⟩ := balG_two_all_minimal_periods hp
    obtain ⟨c₀, hc₀_nn, hcx⟩ := hrealize x hx.1
    -- For p = 1, x ∈ I₂ = [3, 4], and for all p ≥ 1 word starts with 2, so x > 0!
    -- Even simpler: if x = 0 then balG 2 0 = 0 gives period 1; let's handle x = 0 explicitly via 4!
    by_cases hx0 : x = 0
    · refine ⟨Real.sqrt (4 / (2 * α)), Real.sqrt_pos.mpr (by positivity), ?_, ?_⟩
      · have hc4 : 2 * α * (Real.sqrt (4 / (2 * α))) ^ 2 = 4 := by
          rw [Real.sq_sqrt (by positivity)]; field_simp [hα_pos.ne']
        have hp1 : p = 1 := by
          by_contra hne
          have h1 := hmin 1 (by omega) (by omega)
          rw [hx0, Function.iterate_one] at h1
          exact h1 (by unfold balG; norm_num)
        subst hp1
        rw [hu_eq, hu_eq, hc4]; unfold balG; norm_num
      · intro k hk0 hkp
        have hp1 : p = 1 := by
          by_contra hne
          have h1 := hmin 1 (by omega) (by omega)
          rw [hx0, Function.iterate_one] at h1
          exact h1 (by unfold balG; norm_num)
        omega
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hc₀_pos : 0 < c₀ := by
        by_contra hle; push_neg at hle
        have : c₀ = 0 := le_antisymm hle hc₀_nn
        rw [this] at hcx; linarith
      refine ⟨c₀, hc₀_pos, ?_, fun k hk0 hkp => ?_⟩
      · rw [hu_eq, hu_eq, hcx]; simpa using hper
      · rw [hu_eq, hu_eq, hcx]; simpa using hmin k hk0 hkp

/-- **Sub-Escape Period-3 Orbit in `SwiGLU` Readout GD (`η * silu s = 17/10 < 2`)**. -/
theorem condSel_readout_subtwo_period3 {η s : ℝ} (_hη : 0 < η) (hs : 0 < s)
    (hμ : η * silu s = 17 / 10) :
    let α := condSelAlpha s
    let u := fun c₀ t => (17 / 10) * α * ((condSelReadoutStep η s)^[t] c₀) ^ 2
    ∃ c₀ : ℝ, 0 < c₀ ∧
      u c₀ 0 ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4) ∧
      u c₀ 0 < u c₀ 1 ∧ u c₀ 1 < u c₀ 2 ∧ u c₀ 3 = u c₀ 0 := by
  intro α u
  have hα_pos : 0 < α := condSelAlpha_pos hs
  obtain ⟨_, x₀, hx₀, hf3, h01, h12, _, _, _⟩ := balG_subtwo_period3
  let c₀ : ℝ := Real.sqrt (x₀ / ((17 / 10) * α))
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr (div_pos (by linarith [hx₀.1]) (by positivity))
  have hcx : (17 / 10) * α * c₀ ^ 2 = x₀ := by
    dsimp only [c₀]
    rw [Real.sq_sqrt (div_nonneg (by linarith [hx₀.1]) (by positivity))]
    field_simp [hα_pos.ne']
  have hu_at : ∀ t, u c₀ t = (balG (17 / 10))^[t] x₀ := fun t => by
    have := condSel_fixed_s_iter_balG η s c₀ t
    dsimp only at this; rw [hμ, hcx] at this; exact this
  exact ⟨c₀, hc₀_pos, by rw [hu_at 0]; exact hx₀,
    by rw [hu_at 0, hu_at 1]; exact h01,
    by rw [hu_at 1, hu_at 2]; exact h12,
    by rw [hu_at 3, hu_at 0]; exact hf3⟩

/-! ### 2. Coupled 2D `SwiGLU` No-Stationary-Point Law & Forced EoS Overshoot -/

/-- Exact derivative `∂(signedCondSelLoss)/∂p = 0` at `p = condSelOptU s` (`∀ s ≠ 0`). -/
lemma signedCondSelGradP_at_optU {s : ℝ} (hs : s ≠ 0) :
    signedCondSelGradP (condSelOptU s) s = 0 := by
  have hsilu_ne : silu s ≠ 0 := by
    unfold silu sigmoid
    exact mul_ne_zero hs (inv_ne_zero (by linarith [Real.exp_pos (-s)]))
  have hE1 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hden : 1 + Real.exp (-2 * s) ≠ 0 := by positivity
  unfold signedCondSelGradP
  rw [silu_neg_eq_neg_exp_mul_silu]
  have hmul : condSelOptU s * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
      condSelOptU s * (Real.exp (-2 * s) * silu s ^ 2) := by
    calc condSelOptU s * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s)
        = condSelOptU s * (Real.exp (-s) ^ 2 * silu s ^ 2) := by ring
      _ = condSelOptU s * (Real.exp (-2 * s) * silu s ^ 2) := by rw [hE1]
  rw [hmul]
  unfold condSelOptU
  field_simp [hsilu_ne, hden]; ring

/-- Exact chain-rule identity: for ALL `s ≠ 0`,
`signedCondSelGradS (condSelOptU s) s = -(1/2) * exp (2 * s) / (1 + exp (2 * s))² < 0`. -/
theorem signedCondSelGradS_at_optU {s : ℝ} (hs : s ≠ 0) :
    signedCondSelGradS (condSelOptU s) s =
      -(1 / 2 : ℝ) * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 ∧
    signedCondSelGradS (condSelOptU s) s < 0 := by
  have hEq : ∀ τ : ℝ, τ ≠ 0 →
      signedCondSelLoss (condSelOptU τ) τ = (1 / 4 : ℝ) / (1 + Real.exp (2 * τ)) := fun τ hτ => by
    have h := (signedCondSel_min_over_p (condSelOptU τ) hτ).2.mpr rfl
    exact h
  have hev : (fun τ => signedCondSelLoss (condSelOptU τ) τ) =ᶠ[nhds s]
      (fun τ => (1 / 4 : ℝ) / (1 + Real.exp (2 * τ))) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with τ hτ
    exact hEq τ hτ
  have hsilu_ne : silu s ≠ 0 := by
    unfold silu sigmoid
    exact mul_ne_zero hs (inv_ne_zero (by linarith [Real.exp_pos (-s)]))
  have hden_pos : 0 < 1 + Real.exp (-2 * s) := by positivity
  have hopt_deriv : DifferentiableAt ℝ condSelOptU s := by
    unfold condSelOptU
    have hd1 : DifferentiableAt ℝ silu s := (hasDerivAt_silu' s).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun τ : ℝ => 1 + Real.exp (-2 * τ)) s :=
      (differentiableAt_const _).add (Real.differentiableAt_exp.comp s
        (differentiableAt_id.const_mul (-2)))
    exact (differentiableAt_const (1 : ℝ)).div (hd1.mul hd2) (mul_ne_zero hsilu_ne hden_pos.ne')
  have hcomp_deriv : HasDerivAt (fun τ => signedCondSelLoss (condSelOptU τ) τ)
      (signedCondSelGradP (condSelOptU s) s * deriv condSelOptU s +
        signedCondSelGradS (condSelOptU s) s) s := by
    unfold signedCondSelLoss signedCondSelGradP signedCondSelGradS
    have hp := hopt_deriv.hasDerivAt
    have hs1 := hasDerivAt_silu' s
    have hs2 : HasDerivAt (fun τ : ℝ => silu (-τ)) (-siluDeriv (-s)) s :=
      ((hasDerivAt_silu' (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    have hA := (hp.mul hs1).sub_const 1
    have hB := hp.mul hs2
    exact (((hA.pow 2).add (hB.pow 2)).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
  rw [signedCondSelGradP_at_optU hs, zero_mul, zero_add] at hcomp_deriv
  have hrhs_deriv : HasDerivAt (fun τ : ℝ => (1 / 4 : ℝ) / (1 + Real.exp (2 * τ)))
      (-(1 / 2 : ℝ) * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2) s := by
    have he2 : HasDerivAt (fun τ : ℝ => 1 + Real.exp (2 * τ)) (2 * Real.exp (2 * s)) s := by
      have := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
      exact (this.const_add 1).congr_deriv (by ring)
    have hd_pos : 1 + Real.exp (2 * s) ≠ 0 := by positivity
    exact ((hasDerivAt_const s (1 / 4 : ℝ)).div he2 hd_pos).congr_deriv (by ring)
  have heq : signedCondSelGradS (condSelOptU s) s =
      -(1 / 2 : ℝ) * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 :=
    hcomp_deriv.unique (hrhs_deriv.congr_of_eventuallyEq hev)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _))
    (sq_pos_of_pos (by positivity))

/-- **Affine Sign Theorem**: for ALL `s > 0`, `c ≠ 0`, and `c² ≤ condSelOptU s`,
`condSelGradS c s < 0` strictly (pushing gate logit `s` upward!). -/
theorem condSelGradS_neg_of_le_optU {c s : ℝ} (hc : c ≠ 0) (hs : 0 < s)
    (hle : c ^ 2 ≤ condSelOptU s) :
    condSelGradS c s < 0 := by
  let br : ℝ → ℝ := fun p =>
    (1 / 2 : ℝ) * ((p * silu s - 1) * siluDeriv s - (p * silu (-s)) * siluDeriv (-s))
  have hbr0 : br 0 < 0 := by
    dsimp only [br]
    have hd : 0 < siluDeriv s := siluDeriv_pos_of_nonneg hs.le
    linarith
  have hopt_pos : 0 < condSelOptU s := by
    unfold condSelOptU; exact div_pos one_pos (mul_pos (silu_pos' hs) (by positivity))
  have hbr_opt : br (condSelOptU s) < 0 := by
    have h := (signedCondSelGradS_at_optU hs.ne').2
    have hfac : signedCondSelGradS (condSelOptU s) s = condSelOptU s * br (condSelOptU s) := by
      unfold signedCondSelGradS; dsimp only [br]; ring
    rw [hfac] at h
    exact neg_of_mul_neg_right h hopt_pos.le
  let t : ℝ := c ^ 2 / condSelOptU s
  have ht0 : 0 ≤ t := div_nonneg (sq_nonneg c) hopt_pos.le
  have ht1 : t ≤ 1 := (div_le_one hopt_pos).mpr hle
  have hlin : br (c ^ 2) = (1 - t) * br 0 + t * br (condSelOptU s) := by
    have ht_eq : t * condSelOptU s = c ^ 2 := div_mul_cancel₀ _ hopt_pos.ne'
    dsimp only [br]
    rw [← ht_eq]; ring
  have hbr_neg : br (c ^ 2) < 0 := by
    rw [hlin]
    by_cases ht_zero : t = 0
    · rw [ht_zero]; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      nlinarith only [ht_pos, ht1, hbr0, hbr_opt]
  have hfac : condSelGradS c s = c ^ 2 * br (c ^ 2) := by
    unfold condSelGradS; dsimp only [br]; ring
  rw [hfac]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hbr_neg

/-- **Universal No-Stationary-Point Theorem (`condSelLoss`)**:
For ALL `c ≠ 0` and ALL `s ∈ ℝ`, `∇ condSelLoss (c, s) ≠ 0`. -/
theorem condSel_no_finite_stationary_point {c s : ℝ} (hc : c ≠ 0) :
    ¬ (condSelGradC c s = 0 ∧ condSelGradS c s = 0) := by
  rintro ⟨hgc, hgs⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · rw [condSelGradC_exact_factor] at hgc
    have hsilu_neg : silu s < 0 := by
      unfold silu sigmoid
      exact mul_neg_of_neg_of_pos hneg (inv_pos.mpr (by linarith [Real.exp_pos (-s)]))
    have hα_neg : condSelAlpha s < 0 :=
      mul_neg_of_neg_of_pos hsilu_neg (by linarith [Real.exp_pos (-2 * s)])
    have hfac_neg : c ^ 2 * condSelAlpha s - 1 < 0 := by
      have : c ^ 2 * condSelAlpha s < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hc) hα_neg
      linarith
    exact (mul_ne_zero (mul_ne_zero hc hsilu_neg.ne) hfac_neg.ne) hgc
  · have hsilu0 : silu 0 = 0 := by unfold silu; simp
    have hd0 : siluDeriv 0 = 1 / 2 := by unfold siluDeriv sigmoid; norm_num
    unfold condSelGradS at hgs
    rw [neg_zero, hsilu0, hd0] at hgs
    have hc4 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    linarith
  · rw [condSelGradC_exact_factor] at hgc
    have hsilu_pos : 0 < silu s := silu_pos' hpos
    have hzero : c ^ 2 * condSelAlpha s - 1 = 0 :=
      (mul_eq_zero.mp hgc).resolve_left (mul_ne_zero hc hsilu_pos.ne')
    have hc2_eq : c ^ 2 = condSelOptU s := by
      have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hpos
      rw [condSelAlpha_eq_inv_optU hpos] at hzero
      have hopt_ne : condSelOptU s ≠ 0 := by
        unfold condSelOptU; exact (div_pos one_pos (mul_pos hsilu_pos (by positivity))).ne'
      field_simp [hopt_ne] at hzero; linarith
    have hlt := condSelGradS_neg_of_le_optU hc hpos hc2_eq.le
    linarith

/-- NO coupled 2D discrete-GD trajectory `(c_t, s_t)` (`η > 0`) on `condSelLoss` can converge
to any finite point `(c*, s*)` with `c* ≠ 0`. -/
theorem condSel_coupled_no_conv_finite {η c_star s_star : ℝ} (hη : 0 < η) (hc_star : c_star ≠ 0)
    (p₀ : ℝ × ℝ)
    (hlim : Tendsto (fun t => (condSelGDStep η)^[t] p₀) atTop (nhds (c_star, s_star))) :
    False := by
  have hcont_c : Continuous (fun p : ℝ × ℝ => condSelGradC p.1 p.2) := by
    unfold condSelGradC
    have hs := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_silu' z).continuousAt
    exact continuous_fst.mul (((continuous_fst.pow 2).mul (hs.comp continuous_snd) |>.sub continuous_const).mul
      (hs.comp continuous_snd) |>.add (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul
      (hs.comp continuous_snd.neg)))
  have hcont_s : Continuous (fun p : ℝ × ℝ => condSelGradS p.1 p.2) := by
    unfold condSelGradS siluDeriv sigmoid
    have hs := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_silu' z).continuousAt
    have hsig : Continuous sigmoid :=
      (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
        (fun z => by linarith [Real.exp_pos (-z)])
    have hsd : Continuous siluDeriv :=
      hsig.mul (continuous_const.add (continuous_id.mul (continuous_const.sub hsig)))
    exact ((continuous_fst.pow 2).div_const 2).mul
      ((((continuous_fst.pow 2).mul (hs.comp continuous_snd)).sub continuous_const).mul
        (hsd.comp continuous_snd) |>.sub
        (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul
          (hsd.comp continuous_snd.neg)))
  have hstep_c : ∀ t, ((condSelGDStep η)^[t + 1] p₀).1 - ((condSelGDStep η)^[t] p₀).1 =
      -η * condSelGradC ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 := fun t => by
    rw [Function.iterate_succ_apply']; unfold condSelGDStep; dsimp only; ring
  have hstep_s : ∀ t, ((condSelGDStep η)^[t + 1] p₀).2 - ((condSelGDStep η)^[t] p₀).2 =
      -η * condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 := fun t => by
    rw [Function.iterate_succ_apply']; unfold condSelGDStep; dsimp only; ring
  have hgc0 : condSelGradC c_star s_star = 0 := by
    have h1 : Tendsto (fun t => ((condSelGDStep η)^[t + 1] p₀).1 - ((condSelGDStep η)^[t] p₀).1)
        atTop (nhds 0) := by
      have hf := continuous_fst.tendsto (c_star, s_star) |>.comp hlim
      simpa using (hf.comp (tendsto_add_atTop_nat 1)).sub hf
    have h2 : Tendsto (fun t => -η * condSelGradC ((condSelGDStep η)^[t] p₀).1
        ((condSelGDStep η)^[t] p₀).2) atTop (nhds (-η * condSelGradC c_star s_star)) :=
      ((hcont_c.tendsto (c_star, s_star)).comp hlim).const_mul (-η)
    have h := tendsto_nhds_unique (h1.congr hstep_c) h2
    exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
  have hgs0 : condSelGradS c_star s_star = 0 := by
    have h1 : Tendsto (fun t => ((condSelGDStep η)^[t + 1] p₀).2 - ((condSelGDStep η)^[t] p₀).2)
        atTop (nhds 0) := by
      have hf := continuous_snd.tendsto (c_star, s_star) |>.comp hlim
      simpa using (hf.comp (tendsto_add_atTop_nat 1)).sub hf
    have h2 : Tendsto (fun t => -η * condSelGradS ((condSelGDStep η)^[t] p₀).1
        ((condSelGDStep η)^[t] p₀).2) atTop (nhds (-η * condSelGradS c_star s_star)) :=
      ((hcont_s.tendsto (c_star, s_star)).comp hlim).const_mul (-η)
    have h := tendsto_nhds_unique (h1.congr hstep_s) h2
    exact (mul_eq_zero.mp h.symm).resolve_left (by linarith)
  exact condSel_no_finite_stationary_point hc_star ⟨hgc0, hgs0⟩

/-- **Forced EoS Overshoot Along Any Coupled 2D `SwiGLU` Periodic Orbit**:
Every `p`-periodic orbit (`p ≥ 1`) with `c_t ≠ 0, s_t > 0` satisfies `∑ condSelGradS = 0`
and MUST strictly overshoot optimal readout `condSelOptU (s_t) < c_t²` at some phase `t < p`! -/
theorem condSel_coupled_periodic_must_overshoot {η : ℝ} (hη : 0 < η) {p : ℕ} (hp : 0 < p)
    (p₀ : ℝ × ℝ)
    (hper : (condSelGDStep η)^[p] p₀ = p₀)
    (hc : ∀ t < p, ((condSelGDStep η)^[t] p₀).1 ≠ 0)
    (hs : ∀ t < p, 0 < ((condSelGDStep η)^[t] p₀).2) :
    (∑ t ∈ Finset.range p,
      condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 = 0) ∧
    (∃ t < p, condSelOptU ((condSelGDStep η)^[t] p₀).2 <
      ((condSelGDStep η)^[t] p₀).1 ^ 2) := by
  let sSeq := fun t => ((condSelGDStep η)^[t] p₀).2
  have htel : ∑ t ∈ Finset.range p, (sSeq (t + 1) - sSeq t) = sSeq p - sSeq 0 :=
    Finset.sum_range_sub sSeq p
  have hstep : ∀ t, sSeq (t + 1) - sSeq t =
      -η * condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 := fun t => by
    dsimp only [sSeq]; rw [Function.iterate_succ_apply']; unfold condSelGDStep; dsimp only; ring
  have hsum0 : ∑ t ∈ Finset.range p,
      condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 = 0 := by
    have h1 : ∑ t ∈ Finset.range p,
        (-η * condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2) = 0 := by
      have : sSeq p - sSeq 0 = 0 := by dsimp only [sSeq]; rw [hper]; simp
      calc ∑ t ∈ Finset.range p, (-η * condSelGradS _ _)
          = ∑ t ∈ Finset.range p, (sSeq (t + 1) - sSeq t) := Finset.sum_congr rfl fun t _ => (hstep t).symm
        _ = sSeq p - sSeq 0 := htel
        _ = 0 := this
    rw [← Finset.mul_sum] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by linarith)
  refine ⟨hsum0, ?_⟩
  by_contra hno
  push_neg at hno
  have hneg_all : ∀ t ∈ Finset.range p,
      condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 < 0 := fun t ht => by
    have hlt := Finset.mem_range.mp ht
    exact condSelGradS_neg_of_le_optU (hc t hlt) (hs t hlt) (hno t hlt)
  have hsum_neg : ∑ t ∈ Finset.range p,
      condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2 < 0 := by
    have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne')
      (f := fun t => condSelGradS ((condSelGDStep η)^[t] p₀).1 ((condSelGDStep η)^[t] p₀).2)
      (g := fun _ => (0 : ℝ)) hneg_all
    simpa using this
  linarith

/-! ### 3. Wrong-Sign No-Stationary-Point Law, Discrete Escape & 2-Step Phase-0 Climb -/

/-- **Universal Wrong-Sign No-Stationary-Point Theorem (`negCondSelLoss`)**:
For ALL `c ≠ 0` and ALL `s ∈ ℝ`, `∇ negCondSelLoss (c, s) ≠ 0`. -/
theorem negCondSel_no_finite_stationary_point {c s : ℝ} (hc : c ≠ 0) :
    ¬ (negCondSelGradC c s = 0 ∧ negCondSelGradS c s = 0) := by
  rintro ⟨hgc, hgs⟩
  rcases lt_trichotomy s 0 with hneg | rfl | hpos
  · unfold negCondSelGradC at hgc
    have hgp : signedCondSelGradP (-(c ^ 2)) s = 0 :=
      (mul_eq_zero.mp hgc).resolve_left (mul_ne_zero (by norm_num) hc)
    have hsilu_neg : silu s < 0 := by
      unfold silu sigmoid
      exact mul_neg_of_neg_of_pos hneg (inv_pos.mpr (by linarith [Real.exp_pos (-s)]))
    have hE1 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hden_pos : 0 < 1 + Real.exp (-2 * s) := by positivity
    have hfac : signedCondSelGradP (-(c ^ 2)) s =
        (1 / 2 : ℝ) * silu s * (-(c ^ 2) * (silu s * (1 + Real.exp (-2 * s))) - 1) := by
      unfold signedCondSelGradP
      rw [silu_neg_eq_neg_exp_mul_silu]
      rw [show (-(c ^ 2) * (-Real.exp (-s) * silu s)) * (-Real.exp (-s) * silu s) =
          -(c ^ 2) * Real.exp (-s) ^ 2 * silu s ^ 2 by ring, hE1]
      ring
    rw [hfac] at hgp
    have hz : -(c ^ 2) * (silu s * (1 + Real.exp (-2 * s))) - 1 = 0 :=
      (mul_eq_zero.mp hgp).resolve_left (mul_ne_zero (by norm_num) hsilu_neg.ne)
    have hp_eq : -(c ^ 2) = condSelOptU s := by
      unfold condSelOptU
      have hne : silu s * (1 + Real.exp (-2 * s)) ≠ 0 := mul_ne_zero hsilu_neg.ne hden_pos.ne'
      field_simp [hne]; linarith
    unfold negCondSelGradS at hgs
    rw [hp_eq] at hgs
    linarith [(signedCondSelGradS_at_optU hneg.ne).2]
  · have hsilu0 : silu 0 = 0 := by unfold silu; simp
    have hd0 : siluDeriv 0 = 1 / 2 := by unfold siluDeriv sigmoid; norm_num
    unfold negCondSelGradS signedCondSelGradS at hgs
    rw [neg_zero, hsilu0, hd0] at hgs
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    linarith
  · unfold negCondSelGradC signedCondSelGradP at hgc
    have hsilu_pos : 0 < silu s := silu_pos' hpos
    have hE1 : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hfac : (-(c ^ 2) * silu s - 1) * silu s + -(c ^ 2) * silu (-s) * silu (-s) =
        silu s * (-(c ^ 2) * silu s * (1 + Real.exp (-2 * s)) - 1) := by
      rw [silu_neg_eq_neg_exp_mul_silu]
      rw [show -(c ^ 2) * (-Real.exp (-s) * silu s) * (-Real.exp (-s) * silu s) =
          -(c ^ 2) * Real.exp (-s) ^ 2 * silu s ^ 2 by ring, hE1]
      ring
    have hinner : -(c ^ 2) * silu s * (1 + Real.exp (-2 * s)) - 1 < 0 := by
      have : 0 < c ^ 2 * silu s * (1 + Real.exp (-2 * s)) := by positivity
      linarith
    have hneg_prod : (-(c ^ 2) * silu s - 1) * silu s + -(c ^ 2) * silu (-s) * silu (-s) < 0 := by
      rw [hfac]; exact mul_neg_of_pos_of_neg hsilu_pos hinner
    have : -2 * c * ((1 / 2 : ℝ) *
        ((-(c ^ 2) * silu s - 1) * silu s + -(c ^ 2) * silu (-s) * silu (-s))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hc) (mul_ne_zero (by norm_num) hneg_prod.ne)
    exact this hgc

/-- **Wrong-Sign Discrete Escape Across `s = 0` (`A49` Continuous-Trap Separation)**:
Unlike continuous gradient flow (`A49.swiglu_wrong_sign_trap_gf`, where `s(t) ≤ 0` forever),
a single standard discrete GD step `η = 1/2` from `(c₀, s₀) = (2, -1)` on `negCondSelLoss`
jumps strictly across the barrier to **`s₁ > 0`**! -/
theorem negCondSel_discrete_escape_past_zero :
    let p₁ := negCondSelGDStep (1 / 2) (2, -1)
    0 < p₁.2 := by
  intro p₁
  have he_lo : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_hi : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hneg_e : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  have hsig1_lo : (0.7 : ℝ) < sigmoid 1 := by
    unfold sigmoid; rw [hneg_e]
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    have : (Real.exp 1)⁻¹ < 1 / 2.7 := (inv_lt_inv₀ (by positivity) (by norm_num)).mpr he_lo
    linarith
  have hsig1_hi : sigmoid 1 < (0.75 : ℝ) := by
    unfold sigmoid; rw [hneg_e]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    have : 1 / 2.8 < (Real.exp 1)⁻¹ := (inv_lt_inv₀ (by norm_num) (by positivity)).mpr he_hi
    linarith
  have hsigm1_lo : (0.25 : ℝ) < sigmoid (-1) := by linarith [sigmoid_add_neg 1]
  have hsigm1_hi : sigmoid (-1) < (0.3 : ℝ) := by linarith [sigmoid_add_neg 1]
  have hsilu1_lo : (0.7 : ℝ) < silu 1 := by unfold silu; linarith
  have hsilum1_hi : silu (-1) < (-0.25 : ℝ) := by unfold silu; linarith
  have hsd1_lo : (0.85 : ℝ) < siluDeriv 1 := by
    unfold siluDeriv; nlinarith only [hsig1_lo, hsig1_hi]
  have hsdm1_lo : (0.05 : ℝ) < siluDeriv (-1) := by
    unfold siluDeriv; nlinarith only [hsigm1_lo, hsigm1_hi]
  have hsdm1_hi : siluDeriv (-1) < (0.1 : ℝ) := by
    unfold siluDeriv; nlinarith only [hsigm1_lo, hsigm1_hi]
  have hgs_lt : negCondSelGradS 2 (-1) < -2 := by
    unfold negCondSelGradS signedCondSelGradS
    rw [neg_neg]
    have h1 : 0 < (-(2 ^ 2 : ℝ) * silu (-1) - 1) * siluDeriv (-1) :=
      mul_pos (by linarith) (by linarith)
    have h2 : (-(2 ^ 2 : ℝ) * silu 1) * siluDeriv 1 < -2 := by nlinarith only [hsilu1_lo, hsd1_lo]
    linarith
  dsimp only [p₁, negCondSelGDStep]
  linarith

/-- **2-Step Coupled Discrete-GD Phase-0 Escape (`∀ 0 < c₀ ≤ 1, 0 < η ≤ 1`)**:
From exact `(c₀, 0)` (`L₀ = 1/4`), coupled 2D GD satisfies `c₁ = c₀`,
`0 < s₁ = η c₀² / 4 ≤ 1/4`, `condSelLoss c₁ s₁ < 1/4`, and **`s₁ < s₂`**! -/
theorem condSel_coupled_phase0_two_step_escape {η c₀ : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hc0 : 0 < c₀) (hc1 : c₀ ≤ 1) :
    let p₁ := condSelGDStep η (c₀, 0)
    let p₂ := condSelGDStep η p₁
    p₁.1 = c₀ ∧ p₁.2 = η * c₀ ^ 2 / 4 ∧ 0 < p₁.2 ∧ p₁.2 ≤ 1 / 4 ∧
    condSelLoss p₁.1 p₁.2 < 1 / 4 ∧ p₁.2 < p₂.2 := by
  intro p₁ p₂
  have h1 := swiglu_discrete_phase0_escape_one_step hη0 hc0
  have hp1_c : p₁.1 = c₀ := h1.1
  have hp1_s : p₁.2 = η * c₀ ^ 2 / 4 := h1.2.1
  have hs1_pos : 0 < p₁.2 := h1.2.2.1
  have hs1_le : p₁.2 ≤ 1 / 4 := by
    rw [hp1_s]; nlinarith only [hη0, hη1, hc0, hc1]
  have hsig_lt1 : sigmoid p₁.2 < 1 := by
    unfold sigmoid
    have : 1 < 1 + Real.exp (-p₁.2) := by linarith [Real.exp_pos (-p₁.2)]
    exact inv_lt_one_of_one_lt₀ this
  have hsilu_le : silu p₁.2 ≤ 1 / 4 := by
    unfold silu; nlinarith only [hs1_pos, hs1_le, hsig_lt1]
  have hexp_le1 : Real.exp (-2 * p₁.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hu1_lt : c₀ ^ 2 * condSelAlpha p₁.2 < 1 := by
    unfold condSelAlpha
    have hc2_le1 : c₀ ^ 2 ≤ 1 := by nlinarith only [hc0, hc1]
    have hα_le : silu p₁.2 * (1 + Real.exp (-2 * p₁.2)) ≤ 1 / 2 := by
      have hsp := silu_pos' hs1_pos
      nlinarith only [hsp, hsilu_le, hexp_le1]
    nlinarith only [hc2_le1, hα_le, condSelAlpha_pos hs1_pos]
  have hL1_lt : condSelLoss p₁.1 p₁.2 < 1 / 4 := h1.2.2.2.2 (by linarith)
  have hle_opt : p₁.1 ^ 2 ≤ condSelOptU p₁.2 := by
    rw [hp1_c]
    have hα_pos : 0 < condSelAlpha p₁.2 := condSelAlpha_pos hs1_pos
    have : c₀ ^ 2 ≤ (condSelAlpha p₁.2)⁻¹ :=
      (le_inv_comm₀ (sq_pos_of_pos hc0) hα_pos).mp (by
        have := (mul_lt_iff_lt_one_right (sq_pos_of_pos hc0)).mpr hu1_lt
        linarith [show c₀ ^ 2 * condSelAlpha p₁.2 < 1 from hu1_lt])
    rwa [condSelAlpha_eq_inv_optU hs1_pos, inv_inv] at this
  have hgs_neg : condSelGradS p₁.1 p₁.2 < 0 :=
    condSelGradS_neg_of_le_optU (by rw [hp1_c]; exact hc0.ne') hs1_pos hle_opt
  have hs2_gt : p₁.2 < p₂.2 := by
    dsimp only [p₂, condSelGDStep]
    nlinarith only [hη0, hgs_neg]
  exact ⟨hp1_c, hp1_s, hs1_pos, hs1_le, hL1_lt, hs2_gt⟩

/-! ### 4. Concrete Witness -/

/-- Comprehensive witness verifying all 4 regimes of `A54` at `η = 1`:
1. `∃ s > 0, silu s = 2` with exact minimal periods `3` and `4` of `SwiGLU` readout GD (`c₀ > 0`);
2. `∃ s > 0, silu s = 17/10` with sub-escape minimal Period-3 readout orbit (`c₀ > 0`);
3. `∃ s > 0, silu s = 5/2` with 1-step peak escape past `9/2` and blowup;
4. Wrong-sign 1-step jump `s₀ = -1 → s₁ > 0` at `η = 1/2, c₀ = 2`, plus non-convergence of
   coupled 2D `condSelGDStep` to any finite `(c*, s*)` with `c* ≠ 0`. -/
theorem a54_swiglu_coupled_2d_and_horseshoe_witness :
    (∃ s > 0, silu s = 2 ∧
      (∃ c₀ > 0,
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 = 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2) ∧
      (∃ c₀ > 0,
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[4] c₀) ^ 2 = 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2 ∧
        2 * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 ≠ 2 * condSelAlpha s * c₀ ^ 2)) ∧
    (∃ s > 0, silu s = 17 / 10 ∧
      ∃ c₀ > 0,
        (17 / 10) * condSelAlpha s * c₀ ^ 2 <
          (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ∧
        (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 <
          (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[2] c₀) ^ 2 ∧
        (17 / 10) * condSelAlpha s * ((condSelReadoutStep 1 s)^[3] c₀) ^ 2 =
          (17 / 10) * condSelAlpha s * c₀ ^ 2) ∧
    (∃ s > 0, silu s = 5 / 2 ∧
      ∃ c₀ : ℝ,
        (9 / 2 : ℝ) < (5 / 2) * condSelAlpha s * ((condSelReadoutStep 1 s)^[1] c₀) ^ 2 ∧
        Tendsto (fun t => (5 / 2) * condSelAlpha s * ((condSelReadoutStep 1 s)^[t] c₀) ^ 2)
          atTop atTop) ∧
    (0 < (negCondSelGDStep (1 / 2) (2, -1)).2) ∧
    (∀ c_star s_star : ℝ, c_star ≠ 0 →
      ¬ Tendsto (fun t => (condSelGDStep 1)^[t] (1 / 2, 0)) atTop (nhds (c_star, s_star))) := by
  refine ⟨?_, ?_, ?_, negCondSel_discrete_escape_past_zero,
    fun c_star s_star hc hlim => condSel_coupled_no_conv_finite (by norm_num) hc (1 / 2, 0) hlim⟩
  · obtain ⟨s, hs, hμ⟩ := condSel_exists_s_for_target_mu (η := 1) (μ := 2) (by norm_num) (by norm_num)
    have hh := (condSel_readout_mu_two_horseshoe (η := 1) (by norm_num) hs hμ).2
    refine ⟨s, hs, by linarith, ?_, ?_⟩
    · obtain ⟨c₀, hc₀, h3, hne⟩ := hh 3 (by norm_num)
      exact ⟨c₀, hc₀, by simpa using h3,
        by simpa using hne 1 (by norm_num) (by norm_num),
        by simpa using hne 2 (by norm_num) (by norm_num)⟩
    · obtain ⟨c₀, hc₀, h4, hne⟩ := hh 4 (by norm_num)
      exact ⟨c₀, hc₀, by simpa using h4,
        by simpa using hne 1 (by norm_num) (by norm_num),
        by simpa using hne 2 (by norm_num) (by norm_num),
        by simpa using hne 3 (by norm_num) (by norm_num)⟩
  · obtain ⟨s, hs, hμ⟩ := condSel_exists_s_for_target_mu (η := 1) (μ := 17 / 10)
      (by norm_num) (by norm_num)
    obtain ⟨c₀, hc₀, _, h01, h12, h30⟩ := condSel_readout_subtwo_period3 (η := 1) (by norm_num) hs hμ
    exact ⟨s, hs, by linarith, c₀, hc₀, by simpa using h01, by simpa using h12, by simpa using h30⟩
  · obtain ⟨s, hs, hμ⟩ := condSel_exists_s_for_target_mu (η := 1) (μ := 5 / 2)
      (by norm_num) (by norm_num)
    have hα : 0 < condSelAlpha s := condSelAlpha_pos hs
    let c₀ : ℝ := Real.sqrt ((7 / 6) / ((5 / 2) * condSelAlpha s))
    have hc_eq : (1 * silu s) * condSelAlpha s * c₀ ^ 2 = (1 + 1 * silu s) / 3 := by
      dsimp only [c₀]
      rw [hμ, Real.sq_sqrt (by positivity)]
      field_simp [hα.ne']; norm_num
    have hb := (condSel_readout_escape_threshold_iff (η := 1) (by norm_num) hs).2.2.2
      (by linarith) c₀ hc_eq
    refine ⟨s, hs, by linarith, c₀, ?_, ?_⟩
    · have h1 := hb.1; rw [hμ] at h1; linarith
    · have h2 := hb.2; rw [hμ] at h2; exact h2

end TheoryLab.NNSubRiemannian.A54SwiGLUCoupled
