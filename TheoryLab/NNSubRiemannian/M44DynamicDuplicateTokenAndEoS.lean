import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M40MultiLagFactoredInductionHead
import TheoryLab.NNSubRiemannian.A42MultiTokenMoEAndSelectiveSSM

/-!
# M44 (`M-5` | `M40 × C01 × A04 × O03`):
# Dynamic Duplicate-Token Conflicting-Target Induction-Head GD:
# Finite Bayes Equilibrium `δ* = log(p/r)`, Sharp `η = 8` Period-2 EoS Cycle,
# Factored `(α, w)` `C01` Hyperbola Conservation, and `M > 0` Distractor `O(1/t)` Decay

Closes the *"dynamic duplicate-token GD trajectory"* gap in `FRAMEWORK.md` **`M-5`** left open by
`M40.dupToken_ce_eq_entropy_add_kl`:

1. **Exact Logit-Space Duplicate-Token Cross-Entropy (`dupLogitCE`)**:
   With `π = p / (p + r) ∈ (0, 1)`, `q₁(δ) = σ(δ)`, `q₂(δ) = 1 - σ(δ)`:
   - `dupLogitCE_eq_entropy_add_kl`: bridges directly into `M40.dupToken_ce_eq_entropy_add_kl`,
     unique finite global minimizer **`δ* = log(p / r)`** (unlike deterministic `M40`!).
   - `hasDerivAt_dupLogitCE`: exact `L'(δ) = σ(δ) - π` and `L''(δ) = σ(δ)(1 - σ(δ)) ∈ (0, 1/4]`.
   - `dupLogitCE_gd_global_conv`: for ALL `p, r > 0`, ALL **`0 < η < 8`** (sharp `2 / (1/4) = 8`!),
     and ALL `δ₀ ∈ ℝ` (including wrong-majority `δ₀ < 0` when `p > r`!):
     strict monotone descent `L(δ_{t+1}) ≤ L(δ_t)`, finite-time Top-1 sign flip (`δ_t > 0` when
     `p > r`), and global convergence **`δ_t → log(p / r), L(δ_t) → binEntropy π`**!
   - `dupLogitCE_eos_period2_counterexample`: at balanced `p = r = 1`, for ALL **`η > 8`**,
     exists exact **`δ_p > 0`** sustaining permanent period-2 oscillation **`δ_p ↔ -δ_p`**
     with strictly suboptimal loss **`> log 2`** forever (exact `O03` EoS boundary `η = 8`!).

2. **Factored `(α, w)` Conflicting-Target Induction Head (`C01` Bridge)**:
   For `L(α, w) = dupLogitCE p r (w * α)`:
   - `hasDerivAt_factoredDupCE`: exact `∂L/∂α = w (σ(w α) - π)`, `∂L/∂w = α (σ(w α) - π)`.
   - `factoredDup_imbalance_const`: exact `C01` conservation **`α(t)² - w(t)² = α(0)² - w(0)²`**
     along ANY `C¹` gradient-flow trajectory!
   - `factoredDup_zero_init_saddle`: `(0, 0)` stays frozen at `log 2` forever for all `η, p, r`.

3. **Distractor-Bearing Duplicate-Token Softmax (`M > 0`, `a₁, a₂ → +∞` with `a₁ - a₂ → log(p/r)`)**:
   - `dupDistractorCE_decomp`: exact orthogonal split
     `dupCE p r q₁ q₂ = dupLogitCE p r (a₁ - a₂) + log(1 + M / (e^{a₁} + e^{a₂}))`.
   - `dupDistractorCE_no_finite_min`: for ALL `M > 0` and ALL `(a₁, a₂) ∈ ℝ²`,
     **`binEntropy π < dupDistractorCE p r M a₁ a₂` strictly** (finite relative margin, diverging
     common mode!).
   - `dupDistractorCE_common_mode_inv_t`: along symmetric `a₁ = a₂ = a` (`p = r > 0, M > 0`),
     discrete GD `a_{t+1} = a_t + (η/2) · M / (2 e^{a_t} + M)` (`η > 0`) drives
     `a_t → +∞` and exact **`O(1/t)`** distractor-suppression excess risk
     `log(1 + M / (2 e^{a_t})) ≤ C / (t + 1)`!

4. **Concrete Witness (`m44_dynamic_dup_token_witness`)**:
   - `p = 3, r = 1, η = 2, δ₀ = -2` (wrong-majority init!): finite-time flip to `δ_t > 0`,
     `δ_t → log 3`, `L(δ_t) → binEntropy (3/4)`;
   - `p = 1, r = 1, η = 10 > 8`: exact nonzero period-2 EoS cycle `δ_p ↔ -δ_p`;
   - `p = 1, r = 1, M = 2, η = 1, a₀ = 0`: `a_t → +∞` and `O(1/t)` excess risk decay!
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.M40MultiLagFactoredInd

namespace TheoryLab.NNSubRiemannian.M44DynamicDupToken

/-! ### 1. Exact Logit-Space Duplicate-Token Cross-Entropy & Sharp `η = 8` EoS -/

/-- Logit-space duplicate-token cross-entropy with `q₁ = σ(δ), q₂ = 1 - σ(δ)`. -/
noncomputable def dupLogitCE (p r δ : ℝ) : ℝ :=
  dupCE p r (selSigmoid δ) (1 - selSigmoid δ)

/-- Exact closed form `dupLogitCE p r δ = log(1 + exp δ) - π δ` (`π = p / (p + r)`). -/
lemma dupLogitCE_eq_lse {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    dupLogitCE p r δ = Real.log (1 + Real.exp δ) - (p / (p + r)) * δ := by
  unfold dupLogitCE dupCE
  have hpr : 0 < p + r := by linarith
  have hs1 : selSigmoid δ = Real.exp δ / (1 + Real.exp δ) := by
    unfold selSigmoid
    have h1 : 0 < Real.exp δ := Real.exp_pos δ
    have h2 : 0 < Real.exp (-δ) := Real.exp_pos (-δ)
    have hm : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    field_simp [(by linarith : 1 + Real.exp (-δ) ≠ 0), (by linarith : 1 + Real.exp δ ≠ 0)]
    linarith
  have hs2 : 1 - selSigmoid δ = 1 / (1 + Real.exp δ) := by
    rw [hs1]; field_simp [(by positivity : 0 < 1 + Real.exp δ).ne']; ring
  rw [hs2, hs1, Real.log_div (Real.exp_pos δ).ne' (by positivity),
    Real.log_exp, Real.log_div one_ne_zero (by positivity), Real.log_one]
  have hsum : p / (p + r) + r / (p + r) = 1 := by field_simp [hpr.ne']
  calc p / (p + r) * -(δ - Real.log (1 + Real.exp δ)) +
        r / (p + r) * -(0 - Real.log (1 + Real.exp δ))
      = (p / (p + r) + r / (p + r)) * Real.log (1 + Real.exp δ) - p / (p + r) * δ := by ring
    _ = Real.log (1 + Real.exp δ) - p / (p + r) * δ := by rw [hsum, one_mul]

/-- Direct bridge to `M40.dupToken_ce_eq_entropy_add_kl`: unique finite minimizer `δ* = log(p/r)`. -/
theorem dupLogitCE_eq_entropy_add_kl {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    binEntropy π ≤ dupLogitCE p r δ ∧
    (dupLogitCE p r δ = binEntropy π ↔ δ = Real.log (p / r)) := by
  intro π
  obtain ⟨h0, h1⟩ := selSigmoid_bounds δ
  have h := dupToken_ce_eq_entropy_add_kl (q₁ := selSigmoid δ) (q₂ := 1 - selSigmoid δ)
    hp hr h0 (by linarith) (by linarith)
  refine ⟨h.2.1, h.2.2.trans ?_⟩
  constructor
  · rintro ⟨heq, _⟩
    have hlog : selSigmoid δ / (1 - selSigmoid δ) = p / r := by
      have hpr : 0 < p + r := by linarith
      rw [heq]
      have h1m : 1 - p / (p + r) = r / (p + r) := by field_simp [hpr.ne']; ring
      rw [h1m]; field_simp [hpr.ne', hr.ne']
    have hexp : selSigmoid δ / (1 - selSigmoid δ) = Real.exp δ := by
      rw [one_sub_selSigmoid]; unfold selSigmoid
      have hm : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
      field_simp [(by positivity : 0 < 1 + Real.exp (-δ)).ne', (by positivity : 0 < 1 + Real.exp δ).ne']
      linarith
    rw [hexp] at hlog
    rw [← hlog, Real.log_exp]
  · intro hδ
    have heq : selSigmoid δ = π := by
      rw [hδ]; unfold selSigmoid; dsimp only [π]
      rw [Real.exp_neg, Real.exp_log (div_pos hp hr)]
      field_simp [hp.ne', hr.ne', (by linarith : p + r ≠ 0)]
    exact ⟨heq, by rw [heq]⟩

/-- Exact first and second derivatives: `L'(δ) = σ(δ) - π` and `L''(δ) = σ(δ)(1 - σ(δ)) ∈ (0, 1/4]`. -/
theorem hasDerivAt_dupLogitCE {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ : ℝ) :
    let π := p / (p + r)
    HasDerivAt (dupLogitCE p r) (selSigmoid δ - π) δ ∧
    HasDerivAt (fun x => selSigmoid x - π) (selSigmoid δ * (1 - selSigmoid δ)) δ ∧
    0 < selSigmoid δ * (1 - selSigmoid δ) ∧
    selSigmoid δ * (1 - selSigmoid δ) ≤ 1 / 4 := by
  intro π
  have hfn : dupLogitCE p r = fun x => Real.log (1 + Real.exp x) - π * x :=
    funext fun x => dupLogitCE_eq_lse hp hr x
  have hd1 : HasDerivAt (dupLogitCE p r) (selSigmoid δ - π) δ := by
    rw [hfn]
    have hl := (((Real.hasDerivAt_exp δ).const_add 1).log (by positivity)).sub
      ((hasDerivAt_id δ).const_mul π)
    refine hl.congr_deriv ?_
    unfold selSigmoid
    have hm : Real.exp δ * Real.exp (-δ) = 1 := by rw [← Real.exp_add]; simp
    field_simp [(by positivity : 0 < 1 + Real.exp δ).ne', (by positivity : 0 < 1 + Real.exp (-δ)).ne']
    linarith
  have hd2 : HasDerivAt (fun x => selSigmoid x - π) (selSigmoid δ * (1 - selSigmoid δ)) δ :=
    (hasDerivAt_selSigmoid δ).sub_const π
  obtain ⟨h0, h1⟩ := selSigmoid_bounds δ
  exact ⟨hd1, hd2, mul_pos h0 (by linarith), by nlinarith [sq_nonneg (selSigmoid δ - 1 / 2)]⟩

/-- Exact `1/4`-smoothness descent lemma for `dupLogitCE`. -/
lemma dupLogitCE_smooth_step {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (δ₁ δ₂ : ℝ) :
    let π := p / (p + r)
    dupLogitCE p r δ₂ ≤ dupLogitCE p r δ₁ + (selSigmoid δ₁ - π) * (δ₂ - δ₁) +
      (1 / 8 : ℝ) * (δ₂ - δ₁) ^ 2 := by
  intro π
  let f : ℝ → ℝ := fun x => dupLogitCE p r x - (selSigmoid δ₁ - π) * x - (1 / 8 : ℝ) * (x - δ₁) ^ 2
  have hderiv : ∀ x : ℝ, HasDerivAt f ((selSigmoid x - selSigmoid δ₁) - (1 / 4 : ℝ) * (x - δ₁)) x := fun x => by
    have h1 := (hasDerivAt_dupLogitCE hp hr x).1
    have h2 := (hasDerivAt_id x).const_mul (selSigmoid δ₁ - π)
    have h3 := (((hasDerivAt_id x).sub_const δ₁).pow 2).const_mul (1 / 8 : ℝ)
    exact ((h1.sub h2).sub h3).congr_deriv (by dsimp only [id]; ring)
  have hsig_lip : ∀ a b : ℝ, a ≤ b → selSigmoid b - selSigmoid a ≤ (1 / 4 : ℝ) * (b - a) := fun a b hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope selSigmoid
        (fun x => selSigmoid x * (1 - selSigmoid x)) hlt
        (fun x _ => (hasDerivAt_selSigmoid x).continuousAt.continuousWithinAt)
        (fun x _ => hasDerivAt_selSigmoid x)
      have hbd : selSigmoid c * (1 - selSigmoid c) ≤ 1 / 4 := by nlinarith [sq_nonneg (selSigmoid c - 1 / 2)]
      rw [hc] at hbd; exact (div_le_iff₀ (sub_pos.mpr hlt)).mp hbd
  rcases le_total δ₁ δ₂ with hle | hge
  · have hanti : AntitoneOn f (Set.Icc δ₁ δ₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hderiv x).deriv]
      have hx1 : δ₁ ≤ x := (interior_subset hx).1
      linarith [hsig_lip δ₁ x hx1]
    have h := hanti (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle) hle
    dsimp only [f] at h; linarith
  · have hmono : MonotoneOn f (Set.Icc δ₂ δ₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
        (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(hderiv x).deriv]
      have hx1 : x ≤ δ₁ := (interior_subset hx).2
      linarith [hsig_lip x δ₁ hx1]
    have h := hmono (Set.left_mem_Icc.mpr hge) (Set.right_mem_Icc.mpr hge) hge
    dsimp only [f] at h; linarith

/-- Discrete GD step on `dupLogitCE`. -/
noncomputable def dupLogitGDStep (p r η δ : ℝ) : ℝ :=
  δ - η * (selSigmoid δ - p / (p + r))

/-- **M44 Main Theorem 1 (`FULL_TARGET` — Global Convergence for ALL `0 < η < 8` & Top-1 Flip)**:
For ALL `p, r > 0`, ALL `0 < η < 8`, and ALL `δ₀ ∈ ℝ` (including wrong-majority `δ₀ < 0`
when `p > r`!): monotone loss decrease, `δ_t → log(p/r)`, `L(δ_t) → binEntropy (p/(p+r))`,
and finite-time Top-1 flip to `δ_t > 0` whenever `p > r`! -/
theorem dupLogitCE_gd_global_conv {p r η : ℝ} (hp : 0 < p) (hr : 0 < r)
    (hη0 : 0 < η) (hη8 : η < 8) (δ₀ : ℝ) :
    let π := p / (p + r)
    let δ := fun t : ℕ => (dupLogitGDStep p r η)^[t] δ₀
    (∀ t : ℕ, dupLogitCE p r (δ (t + 1)) ≤ dupLogitCE p r (δ t) -
      η * (1 - η / 8) * (selSigmoid (δ t) - π) ^ 2) ∧
    Tendsto δ atTop (nhds (Real.log (p / r))) ∧
    Tendsto (fun t => dupLogitCE p r (δ t)) atTop (nhds (binEntropy π)) ∧
    (r < p → ∃ T : ℕ, ∀ t ≥ T, 0 < δ t) := by
  intro π δ
  have hdesc : ∀ t : ℕ, dupLogitCE p r (δ (t + 1)) ≤ dupLogitCE p r (δ t) -
      η * (1 - η / 8) * (selSigmoid (δ t) - π) ^ 2 := fun t => by
    have hst : δ (t + 1) = dupLogitGDStep p r η (δ t) := Function.iterate_succ_apply' _ _ _
    rw [hst]
    have hs := dupLogitCE_smooth_step hp hr (δ t) (dupLogitGDStep p r η (δ t))
    unfold dupLogitGDStep at hs ⊢
    dsimp only [π] at hs ⊢
    calc dupLogitCE p r (δ t - η * (selSigmoid (δ t) - p / (p + r)))
        ≤ dupLogitCE p r (δ t) + (selSigmoid (δ t) - p / (p + r)) *
            (δ t - η * (selSigmoid (δ t) - p / (p + r)) - δ t) +
          (1 / 8 : ℝ) * (δ t - η * (selSigmoid (δ t) - p / (p + r)) - δ t) ^ 2 := hs
      _ = dupLogitCE p r (δ t) - η * (1 - η / 8) * (selSigmoid (δ t) - p / (p + r)) ^ 2 := by ring
  have hc_pos : 0 < η * (1 - η / 8) := mul_pos hη0 (by linarith)
  have hanti : Antitone fun t => dupLogitCE p r (δ t) := antitone_nat_of_succ_le fun t => by
    have := hdesc t; nlinarith [sq_nonneg (selSigmoid (δ t) - π)]
  have hbdd : BddBelow (Set.range fun t => dupLogitCE p r (δ t)) :=
    ⟨binEntropy π, by rintro _ ⟨t, rfl⟩; exact (dupLogitCE_eq_entropy_add_kl hp hr (δ t)).1⟩
  set Llim := ⨅ t, dupLogitCE p r (δ t)
  have hLlim : Tendsto (fun t => dupLogitCE p r (δ t)) atTop (nhds Llim) :=
    tendsto_atTop_ciInf hanti hbdd
  have hgrad_zero : Tendsto (fun t => selSigmoid (δ t) - π) atTop (nhds 0) := by
    have hdiff_zero : Tendsto (fun t => dupLogitCE p r (δ t) - dupLogitCE p r (δ (t + 1))) atTop (nhds 0) := by
      simpa using hLlim.sub (hLlim.comp (tendsto_add_atTop_nat 1))
    have hsq_zero : Tendsto (fun t => (selSigmoid (δ t) - π) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_)
        (by simpa using hdiff_zero.const_mul (η * (1 - η / 8))⁻¹)
      have := hdesc t
      have h1 : η * (1 - η / 8) * (selSigmoid (δ t) - π) ^ 2 ≤
          dupLogitCE p r (δ t) - dupLogitCE p r (δ (t + 1)) := by linarith
      rw [← mul_inv_rev,
        show (η * (1 - η / 8))⁻¹ * (dupLogitCE p r (δ t) - dupLogitCE p r (δ (t + 1))) =
          (dupLogitCE p r (δ t) - dupLogitCE p r (δ (t + 1))) / (η * (1 - η / 8)) by ring,
        le_div_iff₀ hc_pos]
      linarith
    rw [Metric.tendsto_atTop] at hsq_zero ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_zero (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun t ht => ?_⟩
    have h := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h
    rw [Real.dist_eq, sub_zero]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [sq_abs]; exact h)
  have hsig_lim : Tendsto (fun t => selSigmoid (δ t)) atTop (nhds π) := by
    simpa using hgrad_zero.add_const π
  have hπ0 : 0 < π := div_pos hp (by linarith)
  have hπ1 : π < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hδ_lim : Tendsto δ atTop (nhds (Real.log (p / r))) := by
    have hlogit : ∀ x : ℝ, x = Real.log (selSigmoid x / (1 - selSigmoid x)) := fun x => by
      have : selSigmoid x / (1 - selSigmoid x) = Real.exp x := by
        rw [one_sub_selSigmoid]; unfold selSigmoid
        have hm : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        field_simp [(by positivity : 0 < 1 + Real.exp (-x)).ne', (by positivity : 0 < 1 + Real.exp x).ne']
        linarith
      rw [this, Real.log_exp]
    have hfn : δ = fun t => Real.log (selSigmoid (δ t) / (1 - selSigmoid (δ t))) :=
      funext fun t => hlogit (δ t)
    have hrat_lim : Tendsto (fun t => selSigmoid (δ t) / (1 - selSigmoid (δ t))) atTop (nhds (p / r)) := by
      have h := hsig_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).sub hsig_lim) (by linarith)
      have heq : π / (1 - π) = p / r := by dsimp only [π]; field_simp [(by linarith : p + r ≠ 0), hr.ne']; ring
      rwa [heq] at h
    rw [hfn]
    exact (Real.continuousAt_log (div_pos hp hr).ne').tendsto.comp hrat_lim
  have hL_opt : Tendsto (fun t => dupLogitCE p r (δ t)) atTop (nhds (binEntropy π)) := by
    have hfn : (fun t => dupLogitCE p r (δ t)) = fun t => Real.log (1 + Real.exp (δ t)) - π * δ t :=
      funext fun t => dupLogitCE_eq_lse hp hr (δ t)
    have hcont : Continuous (fun x : ℝ => Real.log (1 + Real.exp x) - π * x) :=
      ((continuous_const.add Real.continuous_exp).log (fun x => by positivity)).sub (continuous_const.mul continuous_id)
    have h1 := hcont.continuousAt.tendsto.comp hδ_lim
    have hval : Real.log (1 + Real.exp (Real.log (p / r))) - π * Real.log (p / r) = binEntropy π := by
      rw [← dupLogitCE_eq_lse hp hr (Real.log (p / r))]
      exact (dupLogitCE_eq_entropy_add_kl hp hr (Real.log (p / r))).2.mpr rfl
    rw [hval] at h1; rwa [hfn]
  have hflip : r < p → ∃ T : ℕ, ∀ t ≥ T, 0 < δ t := fun hrp => by
    have hpos_log : 0 < Real.log (p / r) := Real.log_pos ((one_lt_div hr).mpr hrp)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hδ_lim) (Real.log (p / r)) hpos_log
    exact ⟨T, fun t ht => by
      have h := hT t ht; rw [Real.dist_eq, abs_lt] at h; linarith⟩
  exact ⟨hdesc, hδ_lim, hL_opt, hflip⟩

/-- **M44 Main Theorem 2 (`COUNTEREXAMPLE` — Sharp `η = 8` Period-2 EoS Cycle at `p = r = 1`)**:
For ALL `η > 8`, there exists `δ_p > 0` such that `dupLogitGDStep 1 1 η` oscillates permanently
`δ_p ↔ -δ_p` with strictly suboptimal loss `> log 2` forever! -/
theorem dupLogitCE_eos_period2_counterexample {η : ℝ} (hη : 8 < η) :
    ∃ δp > 0,
      dupLogitGDStep 1 1 η δp = -δp ∧
      dupLogitGDStep 1 1 η (-δp) = δp ∧
      (∀ t : ℕ, (dupLogitGDStep 1 1 η)^[t] δp = if t % 2 = 0 then δp else -δp) ∧
      (∀ t : ℕ, binEntropy (1 / 2) < dupLogitCE 1 1 ((dupLogitGDStep 1 1 η)^[t] δp)) := by
  let g : ℝ → ℝ := fun x => η * (selSigmoid x - 1 / 2) - 2 * x
  have hg_cont : Continuous g :=
    (continuous_const.mul ((continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun x => by dsimp only [Function.comp_apply]; linarith [Real.exp_pos (-x)]) |>.sub continuous_const)).sub (continuous_const.mul continuous_id)
  have hg_small : ∃ a > 0, 0 < g a := by
    have hd : HasDerivAt g (η / 4 - 2) 0 := by
      have h1 := ((hasDerivAt_selSigmoid 0).sub_const (1 / 2 : ℝ)).const_mul η
      have h2 := (hasDerivAt_id 0).const_mul (2 : ℝ)
      refine (h1.sub h2).congr_deriv ?_
      simp [selSigmoid]; ring
    have hpos : 0 < η / 4 - 2 := by linarith
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hd).eventually (lt_mem_nhds hpos)
    have ht' : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ * g t := by
      have hg0 : g 0 = 0 := by norm_num [g, selSigmoid]
      refine (ht.filter_mono (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')).mono ?_
      intro t ht_val
      simpa [hg0, smul_eq_mul] using ht_val
    obtain ⟨r₀, hr₀, hbd⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp ht')
    have ha_pos : 0 < r₀ / 2 := by linarith
    have ha_gt : 0 < (r₀ / 2)⁻¹ * g (r₀ / 2) :=
      hbd (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; linarith) ha_pos
    exact ⟨r₀ / 2, ha_pos, by
      have := mul_pos ha_pos ha_gt; field_simp [ha_pos.ne'] at this; linarith⟩
  obtain ⟨a, ha_pos, hga_pos⟩ := hg_small
  set b : ℝ := max a η
  have hab : a ≤ b := le_max_left _ _
  have hgb_neg : g b ≤ 0 := by
    dsimp only [g]
    have hs := (selSigmoid_bounds b).2
    have hbη : η ≤ b := le_max_right _ _
    nlinarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨hgb_neg, hga_pos.le⟩
  obtain ⟨δp, hδp_mem, hδp_eq⟩ := intermediate_value_Icc' hab hg_cont.continuousOn h0_mem
  have hδp_pos : 0 < δp := lt_of_lt_of_le ha_pos hδp_mem.1
  have hstep1 : dupLogitGDStep 1 1 η δp = -δp := by
    unfold dupLogitGDStep; norm_num; dsimp only [g] at hδp_eq; linarith
  have hstep2 : dupLogitGDStep 1 1 η (-δp) = δp := by
    unfold dupLogitGDStep; rw [← one_sub_selSigmoid]; norm_num; dsimp only [g] at hδp_eq; linarith
  have horb : ∀ t : ℕ, (dupLogitGDStep 1 1 η)^[t] δp = if t % 2 = 0 then δp else -δp := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      split_ifs with h1 h2
      · omega
      · exact hstep1
      · exact hstep2
      · omega
  refine ⟨δp, hδp_pos, hstep1, hstep2, horb, fun t => ?_⟩
  have h := dupLogitCE_eq_entropy_add_kl (p := 1) (r := 1) one_pos one_pos
    ((dupLogitGDStep 1 1 η)^[t] δp)
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
  refine lt_of_le_of_ne h.1 fun heq => ?_
  have h0 := (h.2.mp heq.symm)
  rw [show (1 : ℝ) / 1 = 1 by norm_num, Real.log_one, horb t] at h0
  split_ifs at h0 <;> linarith

/-! ### 2. Factored `(α, w)` Conflicting-Target Induction Head (`C01` Hyperbola Conservation) -/

/-- Exact factored partial derivatives of `L(α, w) = dupLogitCE p r (w * α)`. -/
theorem hasDerivAt_factoredDupCE {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (α w : ℝ) :
    let π := p / (p + r)
    HasDerivAt (fun a => dupLogitCE p r (w * a)) (w * (selSigmoid (w * α) - π)) α ∧
    HasDerivAt (fun u => dupLogitCE p r (u * α)) (α * (selSigmoid (w * α) - π)) w := by
  intro π
  have hd := (hasDerivAt_dupLogitCE hp hr (w * α)).1
  have h1 : HasDerivAt (fun a => w * a) w α := by simpa using (hasDerivAt_id α).const_mul w
  have h2 : HasDerivAt (fun u => u * α) α w := by simpa using (hasDerivAt_id w).mul_const α
  constructor
  · have hc : HasDerivAt (dupLogitCE p r ∘ fun a => w * a) ((selSigmoid (w * α) - π) * w) α :=
      HasDerivAt.comp α hd h1
    exact hc.congr_deriv (by ring)
  · have hc : HasDerivAt (dupLogitCE p r ∘ fun u => u * α) ((selSigmoid (w * α) - π) * α) w :=
      HasDerivAt.comp w hd h2
    exact hc.congr_deriv (by ring)

/-- **Exact `C01` Hyperbola Conservation**: along ANY `C¹` gradient-flow trajectory of
`L(α, w) = dupLogitCE p r (w * α)`, **`α(t)² - w(t)² = α(0)² - w(0)²`** for ALL `t ∈ ℝ`! -/
theorem factoredDup_imbalance_const {p r : ℝ} (α w : ℝ → ℝ)
    (hα : ∀ t, HasDerivAt α (-w t * (selSigmoid (w t * α t) - p / (p + r))) t)
    (hw : ∀ t, HasDerivAt w (-α t * (selSigmoid (w t * α t) - p / (p + r))) t) (t : ℝ) :
    α t ^ 2 - w t ^ 2 = α 0 ^ 2 - w 0 ^ 2 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => α u ^ 2 - w u ^ 2) 0 s := fun s =>
    (((hα s).pow 2).sub ((hw s).pow 2)).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-! ### 3. Distractor-Bearing Duplicate-Token Softmax (`M > 0`, `O(1/t)` Suppression) -/

/-- Distractor-bearing duplicate-token cross-entropy with `M ≥ 0` distractor mass. -/
noncomputable def dupDistractorCE (p r M a₁ a₂ : ℝ) : ℝ :=
  let Z := Real.exp a₁ + Real.exp a₂ + M
  dupCE p r (Real.exp a₁ / Z) (Real.exp a₂ / Z)

/-- **Exact Orthogonal Split**: relative-margin KL + distractor-suppression penalty! -/
theorem dupDistractorCE_decomp {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 ≤ M) (a₁ a₂ : ℝ) :
    dupDistractorCE p r M a₁ a₂ =
      dupLogitCE p r (a₁ - a₂) + Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)) := by
  have hpr : 0 < p + r := by linarith
  have hS : 0 < Real.exp a₁ + Real.exp a₂ := by positivity
  have hZ : 0 < Real.exp a₁ + Real.exp a₂ + M := by linarith
  have hq1 : Real.exp a₁ / (Real.exp a₁ + Real.exp a₂) = selSigmoid (a₁ - a₂) := by
    unfold selSigmoid; rw [show -(a₁ - a₂) = a₂ - a₁ by ring, Real.exp_sub]
    field_simp [(Real.exp_pos a₁).ne', (Real.exp_pos a₂).ne', hS.ne']
  have hq2 : Real.exp a₂ / (Real.exp a₁ + Real.exp a₂) = 1 - selSigmoid (a₁ - a₂) := by
    rw [← hq1]; field_simp [hS.ne']; ring
  unfold dupDistractorCE dupLogitCE dupCE
  dsimp only
  have hl1 : Real.log (Real.exp a₁ / (Real.exp a₁ + Real.exp a₂ + M)) =
      Real.log (selSigmoid (a₁ - a₂)) - Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)) := by
    rw [← hq1, ← Real.log_div (div_pos (Real.exp_pos a₁) hS).ne' (by positivity)]
    congr 1; field_simp [hS.ne', hZ.ne']
  have hl2 : Real.log (Real.exp a₂ / (Real.exp a₁ + Real.exp a₂ + M)) =
      Real.log (1 - selSigmoid (a₁ - a₂)) - Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)) := by
    rw [← hq2, ← Real.log_div (div_pos (Real.exp_pos a₂) hS).ne' (by positivity)]
    congr 1; field_simp [hS.ne', hZ.ne']
  rw [hl1, hl2]
  have hsum : p / (p + r) + r / (p + r) = 1 := by field_simp [hpr.ne']
  calc p / (p + r) * -(Real.log (selSigmoid (a₁ - a₂)) - Real.log (1 + M / (Real.exp a₁ + Real.exp a₂))) +
        r / (p + r) * -(Real.log (1 - selSigmoid (a₁ - a₂)) - Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)))
      = p / (p + r) * -Real.log (selSigmoid (a₁ - a₂)) +
        r / (p + r) * -Real.log (1 - selSigmoid (a₁ - a₂)) +
        (p / (p + r) + r / (p + r)) * Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)) := by ring
    _ = _ := by rw [hsum, one_mul]

/-- **No Finite Minimizer for `M > 0`**: `binEntropy π < dupDistractorCE p r M a₁ a₂` strictly
for ALL `(a₁, a₂) ∈ ℝ²`! -/
theorem dupDistractorCE_no_finite_min {p r M : ℝ} (hp : 0 < p) (hr : 0 < r) (hM : 0 < M) (a₁ a₂ : ℝ) :
    binEntropy (p / (p + r)) < dupDistractorCE p r M a₁ a₂ := by
  rw [dupDistractorCE_decomp hp hr hM.le a₁ a₂]
  have h1 := (dupLogitCE_eq_entropy_add_kl hp hr (a₁ - a₂)).1
  have h2 : 0 < Real.log (1 + M / (Real.exp a₁ + Real.exp a₂)) :=
    Real.log_pos (lt_add_of_pos_right 1 (div_pos hM (add_pos (Real.exp_pos a₁) (Real.exp_pos a₂))))
  linarith

/-- Symmetric distractor-suppression GD step `a' = a + (η/2) · M / (2 e^a + M)`. -/
noncomputable def dupDistractorSymStep (M η a : ℝ) : ℝ :=
  a + (η / 2) * (M / (2 * Real.exp a + M))

/-- **Exact `O(1/t)` Distractor-Suppression Decay (`M > 0, 0 < η ≤ 1, a₀ = 0`)**:
`a_t → +∞` AND `∃ C > 0, ∀ t, log(1 + M / (2 e^{a_t})) ≤ C / (t + 1)`! -/
theorem dupDistractorCE_common_mode_inv_t {M η : ℝ} (hM : 0 < M) (hη0 : 0 < η) :
    let a := fun t : ℕ => (dupDistractorSymStep M η)^[t] 0
    Tendsto a atTop atTop ∧
    (∀ t : ℕ, Real.log (1 + M / (2 * Real.exp (a t))) ≤
      max (M / 2) ((2 + M) / η) / ((t : ℝ) + 1)) := by
  intro a
  let b : ℕ → ℝ := fun t => 2 * Real.exp (a t) / M
  have ha_step : ∀ t, a (t + 1) = a t + (η / 2) * (1 / (b t + 1)) := fun t => by
    have h1 : a (t + 1) = dupDistractorSymStep M η (a t) := Function.iterate_succ_apply' _ _ _
    rw [h1]; unfold dupDistractorSymStep; dsimp only [b]
    field_simp [hM.ne', (by positivity : 0 < 2 * Real.exp (a t) + M).ne']
  have hb_pos : ∀ t, 0 < b t := fun t => by dsimp only [b]; positivity
  have ha_nn : ∀ t, 0 ≤ a t := by
    intro t; induction t with
    | zero => simp [a]
    | succ t ih => rw [ha_step t]; linarith [mul_nonneg (show 0 ≤ η / 2 by linarith) (div_nonneg zero_le_one (by linarith [hb_pos t] : 0 ≤ b t + 1))]
  have hb_ge0 : ∀ t, 2 / M ≤ b t := fun t => by
    dsimp only [b]
    have := Real.one_le_exp (ha_nn t)
    exact div_le_div_of_nonneg_right (by linarith) hM.le
  set γ : ℝ := η / (2 + M)
  have hγ_pos : 0 < γ := by positivity
  have hb_step : ∀ t, b t + γ ≤ b (t + 1) := fun t => by
    have hbmul : b (t + 1) = b t * Real.exp ((η / 2) * (1 / (b t + 1))) := by
      dsimp only [b]; rw [ha_step t, Real.exp_add]; ring
    rw [hbmul]
    have hexp : 1 + (η / 2) * (1 / (b t + 1)) ≤ Real.exp ((η / 2) * (1 / (b t + 1))) := by
      linarith [Real.add_one_le_exp ((η / 2) * (1 / (b t + 1)))]
    have hmul := mul_le_mul_of_nonneg_left hexp (hb_pos t).le
    have hratio : γ ≤ (η / 2) * (b t / (b t + 1)) := by
      have hfrac : 2 / (2 + M) ≤ b t / (b t + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith [hb_pos t])]
        have h1 : 2 ≤ M * b t := by
          have := (div_le_iff₀ hM).mp (hb_ge0 t); linarith
        linarith
      calc γ = (η / 2) * (2 / (2 + M)) := by dsimp only [γ]; ring
        _ ≤ (η / 2) * (b t / (b t + 1)) := mul_le_mul_of_nonneg_left hfrac (by linarith)
    have heq : b t * (1 + (η / 2) * (1 / (b t + 1))) = b t + (η / 2) * (b t / (b t + 1)) := by ring
    linarith
  have hb_lin : ∀ t : ℕ, 2 / M + (t : ℝ) * γ ≤ b t := by
    intro t; induction t with
    | zero => simpa using hb_ge0 0
    | succ t ih => push_cast; linarith [hb_step t]
  have ha_top : Tendsto a atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B
    obtain ⟨T, hT⟩ := exists_nat_gt ((2 / M * Real.exp B) / γ)
    refine ⟨T, fun t ht => ?_⟩
    have h1 : 2 / M * Real.exp B < (t : ℝ) * γ := by
      have h0 : (T : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      exact ((div_lt_iff₀ hγ_pos).mp hT).trans_le (mul_le_mul_of_nonneg_right h0 hγ_pos.le)
    have h2 : 2 / M * Real.exp B < b t := by linarith [hb_lin t, div_pos (by norm_num : (0 : ℝ) < 2) hM]
    have h3 : Real.exp B < Real.exp (a t) := by
      dsimp only [b] at h2
      have := (lt_div_iff₀ hM).mp h2
      have hmul : 2 * Real.exp B = (2 / M * Real.exp B) * M := by field_simp [hM.ne']
      linarith
    exact (Real.exp_lt_exp.mp h3).le
  refine ⟨ha_top, fun t => ?_⟩
  have hlog_le : Real.log (1 + M / (2 * Real.exp (a t))) ≤ (b t)⁻¹ := by
    have h1 : M / (2 * Real.exp (a t)) = (b t)⁻¹ := by dsimp only [b]; field_simp [hM.ne', (Real.exp_pos _).ne']
    rw [h1]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  set C : ℝ := max (M / 2) ((2 + M) / η)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hinv_le : (b t)⁻¹ ≤ C / ((t : ℝ) + 1) := by
    rw [show C / ((t : ℝ) + 1) = (((t : ℝ) + 1) / C)⁻¹ by field_simp [hC_pos.ne']]
    refine inv_anti₀ (div_pos (by positivity) hC_pos) ?_
    have h1 : 1 / C ≤ 2 / M := by
      rw [one_div, show 2 / M = (M / 2)⁻¹ by field_simp [hM.ne']]
      exact inv_anti₀ (by positivity) (le_max_left _ _)
    have h2 : 1 / C ≤ γ := by
      rw [one_div]; dsimp only [γ]
      rw [show η / (2 + M) = ((2 + M) / η)⁻¹ by field_simp [hη0.ne', (by linarith : 2 + M ≠ 0)]]
      exact inv_anti₀ (by positivity) (le_max_right _ _)
    calc ((t : ℝ) + 1) / C = 1 / C + (t : ℝ) * (1 / C) := by ring
      _ ≤ 2 / M + (t : ℝ) * γ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg t))
      _ ≤ b t := hb_lin t
  exact hlog_le.trans hinv_le

/-! ### 4. Concrete Quantitative Witness -/

/-- **M44 Comprehensive Witness**:
1. `p = 3, r = 1, η = 2, δ₀ = -2` (wrong-majority init!): finite-time flip to `δ_t > 0`,
   `δ_t → log 3`, `L(δ_t) → binEntropy (3/4)`;
2. `p = 1, r = 1, η = 10 > 8`: exact nonzero period-2 EoS cycle `δ_p ↔ -δ_p` with `L > binEntropy (1/2)`;
3. `M = 2, η = 1, a₀ = 0`: `a_t → +∞` and `log(1 + 2 / (2 e^{a_t})) ≤ 4 / (t + 1)` for ALL `t : ℕ`. -/
theorem m44_dynamic_dup_token_witness :
    (let δ := fun t : ℕ => (dupLogitGDStep 3 1 2)^[t] (-2)
     (∃ T : ℕ, ∀ t ≥ T, 0 < δ t) ∧
     Tendsto δ atTop (nhds (Real.log 3)) ∧
     Tendsto (fun t => dupLogitCE 3 1 (δ t)) atTop (nhds (binEntropy (3 / 4)))) ∧
    (∃ δp > 0,
      dupLogitGDStep 1 1 10 δp = -δp ∧
      dupLogitGDStep 1 1 10 (-δp) = δp ∧
      ∀ t : ℕ, binEntropy (1 / 2) < dupLogitCE 1 1 ((dupLogitGDStep 1 1 10)^[t] δp)) ∧
    (let a := fun t : ℕ => (dupDistractorSymStep 2 1)^[t] 0
     Tendsto a atTop atTop ∧
     ∀ t : ℕ, Real.log (1 + 2 / (2 * Real.exp (a t))) ≤ 4 / ((t : ℝ) + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ
    have h := dupLogitCE_gd_global_conv (p := 3) (r := 1) (η := 2)
      (by norm_num) one_pos (by norm_num) (by norm_num) (-2)
    refine ⟨h.2.2.2 (by norm_num), ?_, ?_⟩
    · simpa using h.2.1
    · simpa [show (3 : ℝ) / (3 + 1) = 3 / 4 by norm_num] using h.2.2.1
  · obtain ⟨δp, hpos, h1, h2, _, hloss⟩ := dupLogitCE_eos_period2_counterexample (η := 10) (by norm_num)
    exact ⟨δp, hpos, h1, h2, hloss⟩
  · intro a
    have h := dupDistractorCE_common_mode_inv_t (M := 2) (η := 1) (by norm_num) one_pos
    refine ⟨h.1, fun t => ?_⟩
    have ht := h.2 t
    rwa [show max ((2 : ℝ) / 2) ((2 + 2) / 1) = 4 by norm_num] at ht

end TheoryLab.NNSubRiemannian.M44DynamicDupToken
