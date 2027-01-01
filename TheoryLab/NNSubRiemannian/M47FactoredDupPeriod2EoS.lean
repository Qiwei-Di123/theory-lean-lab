import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M46FactoredInductionDynamicsAndAsymEoS

/-!
# M47 (`M-5` | `M46 × C01 × O-2`):
# Global Period-2 EoS Limit Cycle Existence for Factored Conflicting-Target Induction Heads
# (`η > 1 / (δ* π (1 - π))`), Exact Factored-vs-Unfactored EoS Separation Window,
# and Discrete Imbalance Decay Bound

Closes the open factored-head period-2 EoS gap left by `M46` (`M-5`):

1. **Global Period-2 EoS Limit Cycle (`factoredDup_balanced_period2_of_gt`)**:
   For ALL `0 < r < p` (`π = p / (p + r)`, `δ* = log(p / r) > 0`) and ALL
   **`η > 1 / (δ* π (1 - π))`**, `factoredBalStep p r η` admits an exact non-trivial
   period-2 EoS orbit `(x₁, x₂)` satisfying `0 < x₁ < √δ* < x₂`, `f x₁ = x₂`, `f x₂ = x₁`,
   and strictly suboptimal loss `binEntropy π < dupLogitCE p r (x_i²)` at both states!

2. **Exact Factored-vs-Unfactored EoS Separation Window (`factoredDup_vs_unfactored_eos_window`)**:
   Whenever `0 < r < p` and `exp (1 / 2) < p / r` (`δ* > 1 / 2`), we have
   `η_c^factored = 1 / (δ* π (1 - π)) < 2 / (π (1 - π)) = η_c^unfactored`, and for EVERY
   `η ∈ (η_c^factored, η_c^unfactored]`:
   - the factored induction head `factoredBalStep p r η` **HAS** a non-trivial period-2 EoS cycle;
   - the unfactored logit head `dupLogitGDStep p r η` has **NO** non-trivial period-2 orbit
     (directly invoking `M46.dupLogitCE_asym_period2_iff`)!

3. **Multi-Step Discrete `C01` Imbalance Envelope (`factoredDup_discrete_imbalance_envelope`)**:
   Along ANY discrete GD trajectory `(α_t, w_t)` of `factoredDupGDStep p r η` with
   `∀ t, |η (σ(α_t w_t) - π)| ≤ ρ < 1`, proves `|α_{t+1}² - w_{t+1}²| ≤ |α_t² - w_t²|`
   and `|α_t² - w_t²| ≤ |α₀² - w₀²|` for all `t`, plus `α_t² - w_t² = 0` invariance when balanced.

4. **Concrete Witness (`m47_factored_period2_eos_witness`, `p = 3, r = 1, η = 6`)**:
   Explicitly separates factored EoS period-2 existence from unfactored global non-existence
   at `η = 6 ∈ (1 / (log 3 · 3/16), 32/3]`.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd
open TheoryLab.NNSubRiemannian.M44DynamicDupToken
open TheoryLab.NNSubRiemannian.M46FactoredInd

namespace TheoryLab.NNSubRiemannian.M47FactoredPeriod2

private lemma continuous_factoredBalStep (p r η : ℝ) : Continuous (factoredBalStep p r η) := by
  unfold factoredBalStep
  have hsig : Continuous selSigmoid := by
    unfold selSigmoid
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun x => (add_pos one_pos (Real.exp_pos (-x))).ne')
  exact continuous_id.sub
    ((continuous_const.mul continuous_id).mul ((hsig.comp (continuous_pow 2)).sub continuous_const))

private lemma dupLogitCE_gt_binEntropy_of_ne {p r δ : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hne : δ ≠ Real.log (p / r)) :
    binEntropy (p / (p + r)) < dupLogitCE p r δ := by
  have hkl := dupLogitCE_eq_entropy_add_kl hp hr δ
  exact lt_of_le_of_ne hkl.1 (fun heq => hne (hkl.2.mp heq.symm))

/-- **Global Period-2 EoS Limit Cycle Existence for Factored Induction Heads**:
For ALL `0 < r < p` (`π = p/(p+r), δ* = log(p/r) > 0`) and ALL `η > 1 / (δ* π (1 - π))`,
`factoredBalStep p r η` has an exact non-trivial period-2 orbit `0 < x₁ < √δ* < x₂` with
strictly suboptimal loss at both states. -/
theorem factoredDup_balanced_period2_of_gt {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hη_gt : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    let f := factoredBalStep p r η
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧ f x₁ = x₂ ∧ f x₂ = x₁ ∧
      binEntropy π < dupLogitCE p r (x₁ ^ 2) ∧
      binEntropy π < dupLogitCE p r (x₂ ^ 2) := by
  intro π δs xs f
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hδs_pos : 0 < δs := Real.log_pos ((one_lt_div hr).mpr hrp)
  have hxs_pos : 0 < xs := Real.sqrt_pos.mpr hδs_pos
  have hxs_sq : xs ^ 2 = δs := Real.sq_sqrt hδs_pos.le
  have heos := factoredDup_balanced_eos_instability hr hrp (η := η)
  have hfix : f xs = xs := heos.1
  have hfd : HasDerivAt f (1 - 2 * η * δs * (π * (1 - π))) xs := heos.2.1
  have hlam_lt : 1 - 2 * η * δs * (π * (1 - π)) < -1 := heos.2.2.1.mpr hη_gt
  set lam := 1 - 2 * η * δs * (π * (1 - π))
  have hcont_f : Continuous f := continuous_factoredBalStep p r η
  have hfd2 : HasDerivAt (fun x => f (f x) - x) (lam ^ 2 - 1) xs := by
    have hcomp := (by rwa [hfix] : HasDerivAt f lam (f xs)).comp xs hfd
    exact (hcomp.sub (hasDerivAt_id xs)).congr_deriv (by ring)
  have hlam2_pos : 0 < lam ^ 2 - 1 := by nlinarith only [hlam_lt]
  -- Extract ε ∈ (0, xs) with f (xs - ε) > xs AND f (f (xs - ε)) < xs - ε
  have ht1 : Tendsto (fun x => (f x - f xs) / (x - xs)) (𝓝[≠] xs) (𝓝 lam) :=
    hasDerivAt_iff_tendsto_slope.mp hfd |>.congr fun x => by simp [slope_def_field]
  have ht2 : Tendsto (fun x => ((f (f x) - x) - (f (f xs) - xs)) / (x - xs))
      (𝓝[≠] xs) (𝓝 (lam ^ 2 - 1)) :=
    hasDerivAt_iff_tendsto_slope.mp hfd2 |>.congr fun x => by simp [slope_def_field]
  have hev1 : ∀ᶠ x in 𝓝[≠] xs, (f x - f xs) / (x - xs) < 0 :=
    ht1.eventually (gt_mem_nhds (by linarith))
  have hev2 : ∀ᶠ x in 𝓝[≠] xs, 0 < ((f (f x) - x) - (f (f xs) - xs)) / (x - xs) :=
    ht2.eventually (lt_mem_nhds hlam2_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and hev2)
  let ε : ℝ := min (δ / 2) (xs / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_lt_xs : ε < xs := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let xR : ℝ := xs - ε
  have hxR_pos : 0 < xR := by dsimp only [xR]; linarith
  have hxR_lt : xR < xs := by dsimp only [xR]; linarith
  have hxR_dist : dist xR xs < δ := by
    rw [Real.dist_eq, show xR - xs = -ε by dsimp only [xR]; ring, abs_neg, abs_of_pos hε_pos]
    exact hε_lt_δ
  have hcond := hδ ⟨by rwa [Metric.mem_ball], hxR_lt.ne⟩
  have hfxR_gt : xs < f xR := by
    have h1 : (f xR - xs) / (xR - xs) < 0 := by simpa [hfix] using hcond.1
    have hden : xR - xs < 0 := by linarith
    have : 0 < f xR - xs := by
      by_contra hle; push_neg at hle
      linarith [div_nonneg_of_nonpos hle hden.le]
    linarith
  have hffxR_lt : f (f xR) < xR := by
    have h2 : 0 < (f (f xR) - xR) / (xR - xs) := by simpa [hfix] using hcond.2
    have hden : xR - xs < 0 := by linarith
    have : f (f xR) - xR < 0 := by
      by_contra hge; push_neg at hge
      linarith [div_nonpos_of_nonneg_of_nonpos hge hden.le]
    linarith
  -- Let a = sup {x ∈ [0, xR] | f x = xs}
  let S : Set ℝ := Set.Icc 0 xR ∩ {x | f x = xs}
  have hf0 : f 0 = 0 := by dsimp only [f, factoredBalStep]; ring
  have hS_ne : S.Nonempty := by
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hxR_pos.le hcont_f.continuousOn
      ⟨by rw [hf0]; exact hxs_pos.le, hfxR_gt.le⟩
    exact ⟨y, hy, hfy⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_eq hcont_f continuous_const)
  have hS_bdd : BddAbove S := ⟨xR, fun x hx => hx.1.2⟩
  let a : ℝ := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hfa : f a = xs := ha_mem.2
  have ha_pos : 0 < a := by
    have hne : a ≠ 0 := fun h => by
      have : f 0 = xs := by rwa [h] at hfa
      linarith
    exact lt_of_le_of_ne ha_mem.1.1 hne.symm
  have ha_lt_xR : a < xR := by
    have hne : a ≠ xR := fun h => by
      have : f xR = xs := by rwa [h] at hfa
      linarith
    exact lt_of_le_of_ne ha_mem.1.2 hne
  have hgt_after_a : ∀ x ∈ Set.Ioc a xR, xs < f x := by
    intro x hx
    by_contra hle; push_neg at hle
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hx.2 hcont_f.continuousOn ⟨hle, hfxR_gt.le⟩
    have hyS : y ∈ S := ⟨⟨by linarith [ha_pos, hx.1, hy.1], hy.2⟩, hfy⟩
    have hle_a : y ≤ a := le_csSup hS_bdd hyS
    linarith [hx.1, hy.1]
  -- IVT on g x = f (f x) - x over [a, xR]
  let g : ℝ → ℝ := fun x => f (f x) - x
  have hg_cont : ContinuousOn g (Set.Icc a xR) :=
    ((hcont_f.comp hcont_f).sub continuous_id).continuousOn
  have hga : 0 < g a := by dsimp only [g]; rw [hfa, hfix]; linarith
  have hgxR : g xR < 0 := by dsimp only [g]; linarith
  obtain ⟨x₁, hx₁, hgx₁⟩ := intermediate_value_Icc' ha_lt_xR.le hg_cont ⟨hgxR.le, hga.le⟩
  have hx₁_gt_a : a < x₁ :=
    lt_of_le_of_ne hx₁.1 (fun h => by rw [← h] at hgx₁; linarith)
  have hx₁_lt_xR : x₁ < xR :=
    lt_of_le_of_ne hx₁.2 (fun h => by rw [h] at hgx₁; linarith)
  have hx₁_pos : 0 < x₁ := lt_trans ha_pos hx₁_gt_a
  have hx₁_lt_xs : x₁ < xs := lt_trans hx₁_lt_xR hxR_lt
  let x₂ : ℝ := f x₁
  have hx₂_gt_xs : xs < x₂ := hgt_after_a x₁ ⟨hx₁_gt_a, hx₁_lt_xR.le⟩
  have hfx₂ : f x₂ = x₁ := sub_eq_zero.mp hgx₁
  have hne1 : x₁ ^ 2 ≠ δs := by nlinarith only [hx₁_pos, hx₁_lt_xs, hxs_sq]
  have hne2 : x₂ ^ 2 ≠ δs := by nlinarith only [hxs_pos, hx₂_gt_xs, hxs_sq]
  exact ⟨x₁, x₂, hx₁_pos, hx₁_lt_xs, hx₂_gt_xs, rfl, hfx₂,
    dupLogitCE_gt_binEntropy_of_ne hp hr hne1,
    dupLogitCE_gt_binEntropy_of_ne hp hr hne2⟩

/-- **Factored-vs-Unfactored EoS Separation Window (`δ* > 1/2`)**:
For ALL `0 < r < p` with `exp (1/2) < p / r`, `η_c^factored < η_c^unfactored`, and at every
`η ∈ (η_c^factored, η_c^unfactored]`, the factored head exhibits a period-2 EoS cycle while
the unfactored logit head `dupLogitGDStep p r η` has NO non-trivial period-2 orbit! -/
theorem factoredDup_vs_unfactored_eos_window {p r η : ℝ} (hr : 0 < r) (hrp : r < p)
    (hδ_half : Real.exp (1 / 2) < p / r)
    (hη_lo : 1 / (Real.log (p / r) * ((p / (p + r)) * (1 - p / (p + r)))) < η)
    (hη_hi : η ≤ 2 / ((p / (p + r)) * (1 - p / (p + r)))) :
    let π := p / (p + r)
    let δs := Real.log (p / r)
    let xs := Real.sqrt δs
    (1 / (δs * (π * (1 - π))) < 2 / (π * (1 - π))) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < xs ∧ xs < x₂ ∧
      factoredBalStep p r η x₁ = x₂ ∧ factoredBalStep p r η x₂ = x₁) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep p r η δ₁ = δ₂ ∧ dupLogitGDStep p r η δ₂ = δ₁) := by
  intro π δs xs
  have hp : 0 < p := lt_trans hr hrp
  have hpr : 0 < p + r := by linarith
  have hπ0 : 0 < π := div_pos hp hpr
  have h1π : 0 < 1 - π := by have : π < 1 := (div_lt_one hpr).mpr (by linarith); linarith
  have hπp : 0 < π * (1 - π) := mul_pos hπ0 h1π
  have hδs_gt : (1 / 2 : ℝ) < δs := by
    have := Real.log_lt_log (Real.exp_pos (1 / 2)) hδ_half
    rwa [Real.log_exp] at this
  have hgap : 1 / (δs * (π * (1 - π))) < 2 / (π * (1 - π)) := by
    rw [div_lt_div_iff₀ (mul_pos (by linarith) hπp) hπp]
    nlinarith only [hδs_gt, hπp]
  have hη0 : 0 < η := lt_trans (div_pos one_pos (mul_pos (by linarith) hπp)) hη_lo
  obtain ⟨x₁, x₂, hx₁0, hx₁s, hx₂s, hf1, hf2, _, _⟩ :=
    factoredDup_balanced_period2_of_gt hr hrp hη_lo
  have hno_unfact : ¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep p r η δ₁ = δ₂ ∧ dupLogitGDStep p r η δ₂ = δ₁ := by
    intro h
    have hgt := (dupLogitCE_asym_period2_iff hp hr hη0).1.mp h
    linarith
  exact ⟨hgap, ⟨x₁, x₂, hx₁0, hx₁s, hx₂s, hf1, hf2⟩, hno_unfact⟩

/-- **Multi-Step Discrete `C01` Imbalance Envelope**:
Along ANY discrete GD trajectory of `factoredDupGDStep p r η` with `|η g_t| ≤ ρ < 1` for all `t`,
the squared imbalance `|α_t² - w_t²|` is globally non-increasing (and vanishes identically if
balanced at `t = 0`). -/
theorem factoredDup_discrete_imbalance_envelope {p r η ρ : ℝ}
    (st₀ : ℝ × ℝ) (hρ1 : ρ < 1)
    (hstep_bd : ∀ t : ℕ,
      let st := (factoredDupGDStep p r η)^[t] st₀
      |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ ρ) :
    let imb := fun t => ((factoredDupGDStep p r η)^[t] st₀).1 ^ 2 -
      ((factoredDupGDStep p r η)^[t] st₀).2 ^ 2
    (∀ t, |imb (t + 1)| ≤ |imb t|) ∧
    (∀ t, |imb t| ≤ |imb 0|) ∧
    (st₀.1 = st₀.2 → ∀ t, ((factoredDupGDStep p r η)^[t] st₀).1 =
      ((factoredDupGDStep p r η)^[t] st₀).2) := by
  intro imb
  have hmono : ∀ t, |imb (t + 1)| ≤ |imb t| := fun t => by
    let st := (factoredDupGDStep p r η)^[t] st₀
    have hEq := (factoredDup_discrete_imbalance_step p r η st.1 st.2).1
    have hiter : (factoredDupGDStep p r η)^[t + 1] st₀ = factoredDupGDStep p r η (st.1, st.2) :=
      Function.iterate_succ_apply' _ _ _
    have hbd := hstep_bd t
    have hsq_le : (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2 ≤ 1 := by
      have : |η * (selSigmoid (st.1 * st.2) - p / (p + r))| ≤ 1 := le_trans hbd hρ1.le
      rw [← sq_abs]; nlinarith only [this, abs_nonneg (η * (selSigmoid (st.1 * st.2) - p / (p + r)))]
    have hfac_nn : 0 ≤ 1 - (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2 := by linarith
    have hfac_le : 1 - (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2 ≤ 1 := by
      nlinarith only [sq_nonneg (η * (selSigmoid (st.1 * st.2) - p / (p + r)))]
    have hstep_eq : imb (t + 1) = (1 - (η * (selSigmoid (st.1 * st.2) - p / (p + r))) ^ 2) * imb t := by
      dsimp only [imb]; rw [hiter]; exact hEq
    rw [hstep_eq, abs_mul, abs_of_nonneg hfac_nn]
    exact mul_le_of_le_one_left (abs_nonneg _) hfac_le
  have hle0 : ∀ t, |imb t| ≤ |imb 0| := fun t => by
    induction t with
    | zero => exact le_rfl
    | succ m ih => exact (hmono m).trans ih
  have hbal : st₀.1 = st₀.2 → ∀ t, ((factoredDupGDStep p r η)^[t] st₀).1 =
      ((factoredDupGDStep p r η)^[t] st₀).2 := fun h0 t => by
    induction t with
    | zero => exact h0
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (factoredDup_discrete_imbalance_step p r η _ _).2.1 ih
  exact ⟨hmono, hle0, hbal⟩

/-- **Concrete Separation Witness (`p = 3, r = 1, η = 6`)**:
`6 ∈ (1 / (log 3 · 3/16), 32/3]` simultaneously exhibits a genuine period-2 EoS cycle on the
factored head (`0 < x₁ < √(log 3) < x₂`, both losses `> binEntropy (3/4)`) AND zero period-2
orbits on the unfactored logit head! -/
theorem m47_factored_period2_eos_witness :
    (1 / (Real.log 3 * ((3 / 4 : ℝ) * (1 - 3 / 4))) < 6) ∧
    (∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < Real.sqrt (Real.log 3) ∧ Real.sqrt (Real.log 3) < x₂ ∧
      factoredBalStep 3 1 6 x₁ = x₂ ∧ factoredBalStep 3 1 6 x₂ = x₁ ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₁ ^ 2) ∧
      binEntropy (3 / 4) < dupLogitCE 3 1 (x₂ ^ 2)) ∧
    (¬ ∃ δ₁ δ₂ : ℝ, δ₁ ≠ δ₂ ∧
      dupLogitGDStep 3 1 6 δ₁ = δ₂ ∧ dupLogitGDStep 3 1 6 δ₂ = δ₁) := by
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    have : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have := Real.log_lt_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hη_lo : 1 / (Real.log ((3 : ℝ) / 1) * (((3 : ℝ) / (3 + 1)) * (1 - 3 / (3 + 1)))) < 6 := by
    rw [div_one]; norm_num
    rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log 3)]
    linarith
  have hδ_half : Real.exp (1 / 2) < (3 : ℝ) / 1 := by
    have h1 : Real.exp (1 / 2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    have h2 : Real.exp 1 < (3 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hwin := factoredDup_vs_unfactored_eos_window (p := 3) (r := 1) (η := 6)
    (by norm_num) (by norm_num) hδ_half hη_lo (by norm_num)
  obtain ⟨x₁, x₂, hx₁0, hx₁s, hx₂s, hf1, hf2, hL1, hL2⟩ :=
    factoredDup_balanced_period2_of_gt (p := 3) (r := 1) (η := 6)
      (by norm_num) (by norm_num) hη_lo
  exact ⟨by norm_num at hη_lo ⊢; linarith,
    ⟨x₁, x₂, hx₁0, by simpa using hx₁s, by simpa using hx₂s, hf1, hf2,
      by simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using hL1,
      by simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using hL2⟩,
    hwin.2.2⟩

end TheoryLab.NNSubRiemannian.M47FactoredPeriod2
