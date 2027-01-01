import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A54SwiGLUCoupled2DGDEoSAndHorseshoe

/-!
# A55 (`A-4` | `A48 × A49 × A53 × A54`):
# Wrong-Sign `SwiGLU` Universal `1/8` Barrier, All-`η` Discrete `s = 0` Bounce Wall,
# Sharp Jump Threshold, Small-`η` Trapping Region, and Right-Sign Finite-Time EoS Crossing

Closes the discrete wrong-sign trap/overshoot and right-sign post-Phase-0 crossing gaps in
`FRAMEWORK.md` **`A-4`** left open by `A49`, `A53`, and `A54`:

1. **Universal Wrong-Sign `1/8` Barrier (`negCondSelLoss_ge_quarter_of_nonneg`,
   `negCondSelLoss_gt_eighth_all`)**:
   - Unlike `A49.swiglu_wrong_sign_trap_gf` (restricted to `s ≤ 0`), proves
     **`1 / 4 ≤ negCondSelLoss c s`** for ALL `c ∈ ℝ, s ≥ 0` (strict `> 1/4` for `c ≠ 0, s > 0`)
     and **`1 / 8 < negCondSelLoss c s`** for **ALL `(c, s) ∈ ℝ²`** — even under arbitrarily
     large discrete step sizes!

2. **Global Bounds & Two-Sided `s = 0` Bounce Wall (`abs_siluDeriv_le_two`,
   `negCondSelGradS_ge_quarter_sq`, `negCondSel_all_eta_overshoot_and_bounce`)**:
   - Proves `|siluDeriv z| ≤ 2` for ALL `z ∈ ℝ` and `c² / 4 ≤ negCondSelGradS c s` for ALL
     `c ∈ ℝ` and `s ∈ [0, 1]`.
   - **Striking Discrete-vs-Continuous Separation**: for **ALL `η > 0`** (even arbitrarily tiny
     `η = 10⁻¹⁰⁰`!), there exists `(c₀, s₀)` on the exact optimal readout ridge
     `c₀² = -condSelOptU s₀` with `c₀ > 0, s₀ < 0` such that 1 step of `negCondSelGDStep η`
     keeps `c₁ = c₀`, strictly **overshoots `s = 0` (`s₁ > 0`)**, and raises the loss strictly
     above `1/4`; moreover, for ALL **`0 < η ≤ 8`**, `s₁ ≤ 1` and the very next step **slams back
     below zero (`s₂ < 0`)**!

3. **Sharp Jump Threshold & Unbounded Small-`η` Trapping (`negCondSel_jump_threshold_iff_2_m1`,
   `negCondSel_small_eta_stays_neg`)**:
   - At `A54`'s `(c₀, s₀) = (2, -1)`, exact critical step size `η_c = (-negCondSelGradS 2 (-1))⁻¹`
     (`0 < η_c < 1/2`) satisfies `0 < (negCondSelGDStep η (2, -1)).2 ↔ η_c < η`!
   - For ALL `δ > 0, B ≥ 0`, with `M = B²(B² + 1)/δ + B⁴`, every `0 < η < 1 / M` keeps
     `(negCondSelGDStep η (c, s)).2 < 0` uniformly for ALL `|c| ≤ B` and ALL `s ∈ (-∞, -δ]`!

4. **Right-Sign Finite-Time Crossing of Arbitrary `silu` Thresholds (`condSel_crosses_threshold_of_le_optU`)**:
   - For ALL `η > 0, M > 0` and ANY coupled 2D `condSelGDStep η` trajectory with `0 < c₀, 0 < s₀`
     satisfying `∀ t, c_t² ≤ condSelOptU s_t`, proves `∃ T : ℕ, M < silu (s_T)` (via compactness
     and contradiction against `A54.condSelGradS_neg_of_le_optU`!) — guaranteeing crossing of
     BOTH the EoS threshold `1 / η` and the `O58` chaos/blowup threshold `2 / η`!

5. **Concrete Witness (`a55_swiglu_wall_and_crossing_witness`)**.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.A54SwiGLUCoupled

namespace TheoryLab.NNSubRiemannian.A55SwiGLUWall

/-! ### 1. Universal Wrong-Sign `1/8` Barrier & Elementary `silu` / `siluDeriv` Bounds -/

/-- For ALL `c ∈ ℝ` and ALL `s ≥ 0`, the anti-aligned loss is at least `1/4`
(strictly `> 1/4` whenever `c ≠ 0` and `s > 0`). -/
theorem negCondSelLoss_ge_quarter_of_nonneg (c : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    1 / 4 ≤ negCondSelLoss c s ∧ (c ≠ 0 → 0 < s → 1 / 4 < negCondSelLoss c s) := by
  have hsilu_nn : 0 ≤ silu s := by unfold silu; exact mul_nonneg hs (sigmoid_pos' s).le
  have hprod_nn : 0 ≤ c ^ 2 * silu s := mul_nonneg (sq_nonneg c) hsilu_nn
  have hsq1 : 1 ≤ (-(c ^ 2) * silu s - 1) ^ 2 := by nlinarith
  have hsq2 : 0 ≤ (-(c ^ 2) * silu (-s)) ^ 2 := sq_nonneg _
  refine ⟨by unfold negCondSelLoss signedCondSelLoss; linarith, fun hc hs_pos => ?_⟩
  have hprod_pos : 0 < c ^ 2 * silu s := mul_pos (sq_pos_of_ne_zero hc) (silu_pos_of_pos hs_pos)
  have hsq1' : 1 < (-(c ^ 2) * silu s - 1) ^ 2 := by nlinarith
  unfold negCondSelLoss signedCondSelLoss; linarith

/-- **Universal Wrong-Sign `1/8` Barrier**: for ALL `(c, s) ∈ ℝ²` (regardless of sign of `s`
and regardless of optimizer or step size!), `1 / 8 < negCondSelLoss c s`. -/
theorem negCondSelLoss_gt_eighth_all (c s : ℝ) :
    1 / 8 < negCondSelLoss c s := by
  rcases le_or_gt s 0 with hs | hs
  · exact signedCondSel_strict_gt_eighth_of_nonpos (-(c ^ 2)) hs
  · linarith [(negCondSelLoss_ge_quarter_of_nonneg c hs.le).1]

/-- Elementary bound `|silu (-q)| ≤ 1` for all `q ≥ 0`. -/
lemma abs_silu_neg_le_one {q : ℝ} (hq : 0 ≤ q) : |silu (-q)| ≤ 1 := by
  have hsig_pos : 0 < sigmoid (-q) := sigmoid_pos' (-q)
  have he : q ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have hle : q * sigmoid (-q) ≤ 1 := by
    unfold sigmoid
    rw [neg_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hneg : silu (-q) = -(q * sigmoid (-q)) := by unfold silu; ring
  rw [hneg, abs_neg, abs_of_nonneg (mul_nonneg hq hsig_pos.le)]
  exact hle

/-- Elementary global bound `|siluDeriv z| ≤ 2` for all `z ∈ ℝ`. -/
lemma abs_siluDeriv_le_two (z : ℝ) : |siluDeriv z| ≤ 2 := by
  have hsig0 : 0 < sigmoid z := sigmoid_pos' z
  have hsig1 : sigmoid z < 1 := sigmoid_lt_one' z
  have hprod_le : |z| * (sigmoid z * (1 - sigmoid z)) ≤ 1 := by
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      have h1 : 1 - sigmoid z = sigmoid (-z) := by linarith [sigmoid_add_neg z]
      have h2 : z * sigmoid (-z) ≤ 1 := by
        unfold sigmoid; rw [neg_neg, ← div_eq_mul_inv, div_le_one (by positivity)]
        linarith [Real.add_one_le_exp z]
      rw [h1]
      nlinarith [sigmoid_pos' (-z)]
    · have hq : 0 ≤ -z := by linarith
      rw [abs_of_neg hz]
      have h2 : (-z) * sigmoid z ≤ 1 := by
        unfold sigmoid
        rw [← div_eq_mul_inv, div_le_one (by positivity)]
        linarith [Real.add_one_le_exp (-z)]
      nlinarith
  have hrew : siluDeriv z = sigmoid z + z * (sigmoid z * (1 - sigmoid z)) := by
    unfold siluDeriv; ring
  rw [hrew]
  calc |sigmoid z + z * (sigmoid z * (1 - sigmoid z))|
      ≤ |sigmoid z| + |z * (sigmoid z * (1 - sigmoid z))| := abs_add_le _ _
    _ = sigmoid z + |z| * (sigmoid z * (1 - sigmoid z)) := by
          rw [abs_of_pos hsig0, abs_mul, abs_of_pos (mul_pos hsig0 (sub_pos.mpr hsig1))]
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num

/-- `siluDeriv` is strictly positive on `[-1, ∞)`. -/
lemma siluDeriv_pos_of_ge_neg_one {z : ℝ} (hz : -1 ≤ z) : 0 < siluDeriv z := by
  have hsig0 : 0 < sigmoid z := sigmoid_pos' z
  have hsig1 : sigmoid z < 1 := sigmoid_lt_one' z
  have hrew : siluDeriv z = sigmoid z * (1 + z * (1 - sigmoid z)) := by unfold siluDeriv; ring
  rw [hrew]
  have hfac : 0 < 1 + z * (1 - sigmoid z) := by nlinarith
  exact mul_pos hsig0 hfac

/-- `siluDeriv s ≥ 1/2` for all `s ≥ 0`. -/
lemma siluDeriv_ge_half_of_nonneg {s : ℝ} (hs : 0 ≤ s) : 1 / 2 ≤ siluDeriv s := by
  have hsig_ge : 1 / 2 ≤ sigmoid s := by
    unfold sigmoid
    have hexp : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by linarith)
  have hsig1 : sigmoid s < 1 := sigmoid_lt_one' s
  unfold siluDeriv
  have hterm : 0 ≤ s * (1 - sigmoid s) := mul_nonneg hs (sub_pos.mpr hsig1).le
  nlinarith only [hsig_ge, hterm]

/-- On `s ∈ [0, 1]`, the wrong-sign gate gradient satisfies `c² / 4 ≤ negCondSelGradS c s`. -/
lemma negCondSelGradS_ge_quarter_sq (c : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    c ^ 2 / 4 ≤ negCondSelGradS c s := by
  have hsd_pos : 0 ≤ siluDeriv s := (siluDeriv_pos_of_nonneg hs0).le
  have hsd_ge : 1 / 2 ≤ siluDeriv s := siluDeriv_ge_half_of_nonneg hs0
  have hsdm_pos : 0 < siluDeriv (-s) := siluDeriv_pos_of_ge_neg_one (by linarith)
  have hs_nn : 0 ≤ silu s := by unfold silu; exact mul_nonneg hs0 (sigmoid_pos' s).le
  have hsm_np : silu (-s) ≤ 0 := silu_nonpos_of_nonpos (by linarith)
  have hterm1 : 0 ≤ c ^ 2 * silu s * siluDeriv s :=
    mul_nonneg (mul_nonneg (sq_nonneg c) hs_nn) hsd_pos
  have hterm2 : 0 ≤ c ^ 2 * (-silu (-s)) * siluDeriv (-s) :=
    mul_nonneg (mul_nonneg (sq_nonneg c) (by linarith)) hsdm_pos.le
  have hrew : negCondSelGradS c s =
      (c ^ 2 / 2) * (c ^ 2 * silu s * siluDeriv s + c ^ 2 * (-silu (-s)) * siluDeriv (-s) +
        siluDeriv s) := by
    unfold negCondSelGradS signedCondSelGradS; ring
  rw [hrew]
  nlinarith [sq_nonneg c]

/-! ### 2. All-`η > 0` Discrete `s = 0` Overshoot & Two-Sided Bounce Wall -/

/-- Closed-form positive formula for `-condSelOptU (-δ)` when `δ > 0`. -/
lemma neg_condSelOptU_neg {δ : ℝ} (hδ : 0 < δ) :
    -condSelOptU (-δ) = 1 / (silu δ * (Real.exp δ + Real.exp (-δ))) := by
  have hs_pos : 0 < silu δ := silu_pos_of_pos hδ
  have hneg : silu (-δ) = -Real.exp (-δ) * silu δ := silu_neg_eq_neg_exp_mul_silu δ
  have hpos_e : Real.exp (-δ) ≠ 0 := (Real.exp_pos (-δ)).ne'
  have hmul_e : Real.exp (-δ) * Real.exp (2 * δ) = Real.exp δ := by
    rw [← Real.exp_add]; congr 1; ring
  have hden1 : 1 + Real.exp (-2 * -δ) = 1 + Real.exp (2 * δ) := by congr 1; ring_nf
  unfold condSelOptU
  rw [hneg, hden1]
  have hdenom : (-Real.exp (-δ) * silu δ) * (1 + Real.exp (2 * δ)) =
      -(silu δ * (Real.exp δ + Real.exp (-δ))) := by
    calc (-Real.exp (-δ) * silu δ) * (1 + Real.exp (2 * δ))
        = -(silu δ * (Real.exp (-δ) * Real.exp (2 * δ) + Real.exp (-δ))) := by ring
      _ = -(silu δ * (Real.exp δ + Real.exp (-δ))) := by rw [hmul_e]
  rw [hdenom]
  field_simp [hs_pos.ne', (show Real.exp δ + Real.exp (-δ) ≠ 0 by positivity)]

/-- **Universal All-`η > 0` Discrete `s = 0` Overshoot & Two-Sided Bounce Wall**:
In stark contrast to continuous gradient flow (`A49.swiglu_wrong_sign_trap_gf`, where `s(t) ≤ 0`
forever), for **EVERY fixed step size `η > 0`** (even arbitrarily tiny `η = 10⁻¹⁰⁰`!), there
exists `(c₀, s₀)` on the exact optimal readout ridge `c₀² = -condSelOptU s₀` (`c₀ > 0, s₀ < 0`)
such that:
- Step 1 keeps `c₁ = c₀`, strictly **jumps past `s = 0` (`0 < s₁`)**, and pushes loss **`> 1/4`**;
- Moreover, for EVERY **`0 < η ≤ 8`**, `s₁ ≤ 1` and Step 2 **slams straight back to `s₂ < 0`**! -/
theorem negCondSel_all_eta_overshoot_and_bounce {η : ℝ} (hη : 0 < η) :
    ∃ c₀ s₀ : ℝ,
      0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      let p₁ := negCondSelGDStep η (c₀, s₀)
      let p₂ := negCondSelGDStep η p₁
      p₁.1 = c₀ ∧ 0 < p₁.2 ∧ 1 / 4 < negCondSelLoss p₁.1 p₁.2 ∧
      (η ≤ 8 → p₁.2 ≤ 1 ∧ 0 < negCondSelGradS p₁.1 p₁.2 ∧ p₂.2 < 0) := by
  let δ : ℝ := min (1 / 2 : ℝ) (η / 32)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_eta : δ ≤ η / 32 := min_le_right _ _
  let s₀ : ℝ := -δ
  have hs₀_neg : s₀ < 0 := by linarith
  have hopt_eq : -condSelOptU s₀ = 1 / (silu δ * (Real.exp δ + Real.exp (-δ))) :=
    neg_condSelOptU_neg hδ_pos
  have hopt_pos : 0 < -condSelOptU s₀ := by
    rw [hopt_eq]; exact div_pos one_pos (mul_pos (silu_pos_of_pos hδ_pos) (by positivity))
  let c₀ : ℝ := Real.sqrt (-condSelOptU s₀)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.mpr hopt_pos
  have hc₀_sq : c₀ ^ 2 = -condSelOptU s₀ := Real.sq_sqrt hopt_pos.le
  refine ⟨c₀, s₀, hc₀_pos, hs₀_neg, hc₀_sq, ?_⟩
  intro p₁ p₂
  have hneg_c2 : -(c₀ ^ 2) = condSelOptU s₀ := by linarith
  have hp1_c : p₁.1 = c₀ := by
    dsimp only [p₁, negCondSelGDStep, negCondSelGradC]
    rw [hneg_c2, signedCondSelGradP_at_optU hs₀_neg.ne]
    ring
  have hp1_s : p₁.2 = -δ + (η / 2) * Real.exp (2 * s₀) / (1 + Real.exp (2 * s₀)) ^ 2 := by
    dsimp only [p₁, negCondSelGDStep, negCondSelGradS]
    rw [hneg_c2, (signedCondSelGradS_at_optU hs₀_neg.ne).1]
    ring
  have he_lo : (1 / 3 : ℝ) < Real.exp (2 * s₀) := by
    have h1 : Real.exp (-1) ≤ Real.exp (2 * s₀) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr
        (lt_trans Real.exp_one_lt_d9 (by norm_num))
    linarith
  have he_hi : Real.exp (2 * s₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hfrac_lo : (1 / 12 : ℝ) < Real.exp (2 * s₀) / (1 + Real.exp (2 * s₀)) ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hfrac_hi : Real.exp (2 * s₀) / (1 + Real.exp (2 * s₀)) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - Real.exp (2 * s₀))]
  have hs1_pos : 0 < p₁.2 := by
    rw [hp1_s, mul_div_assoc]; nlinarith only [hη, hδ_eta, hfrac_lo]
  have hL1_gt : 1 / 4 < negCondSelLoss p₁.1 p₁.2 :=
    (negCondSelLoss_ge_quarter_of_nonneg p₁.1 hs1_pos.le).2 (by rw [hp1_c]; exact hc₀_pos.ne') hs1_pos
  refine ⟨hp1_c, hs1_pos, hL1_gt, fun hη8 => ?_⟩
  have hδ_eq : δ = η / 32 := min_eq_right (by linarith)
  have hs1_le_eta : p₁.2 ≤ η / 8 := by
    rw [hp1_s, mul_div_assoc]; nlinarith only [hη, hδ_pos, hfrac_hi]
  have hs1_le1 : p₁.2 ≤ 1 := by linarith
  have hgs_ge : c₀ ^ 2 / 4 ≤ negCondSelGradS p₁.1 p₁.2 := by
    rw [hp1_c]; exact negCondSelGradS_ge_quarter_sq c₀ hs1_pos.le hs1_le1
  have hgs_pos : 0 < negCondSelGradS p₁.1 p₁.2 := by nlinarith only [hgs_ge, sq_pos_of_pos hc₀_pos]
  have hsilu_lt : silu δ < δ := by
    unfold silu; nlinarith only [hδ_pos, sigmoid_lt_one' δ]
  have hexp_sum_lt : Real.exp δ + Real.exp (-δ) < 3 := by
    have he1 : Real.exp δ < 2 := by
      have hsq : Real.exp δ ^ 2 < 2 ^ 2 := by
        calc Real.exp δ ^ 2 = Real.exp (2 * δ) := by rw [sq, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          _ < 2 ^ 2 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [Real.exp_pos δ, hsq]
    have he2 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hc₀_lb : 32 / (3 * η) < c₀ ^ 2 := by
    rw [hc₀_sq, hopt_eq, hδ_eq]
    rw [show 32 / (3 * η) = 1 / (3 * (η / 32)) by field_simp [hη.ne']]
    exact one_div_lt_one_div_of_lt
      (mul_pos (silu_pos_of_pos (by rw [← hδ_eq]; exact hδ_pos)) (by positivity))
      (by
        have hs0' : silu (η / 32) < η / 32 := by rwa [← hδ_eq]
        have hes' : Real.exp (η / 32) + Real.exp (-(η / 32)) < 3 := by rwa [← hδ_eq]
        have hsp' : 0 < silu (η / 32) := by rw [← hδ_eq]; exact silu_pos_of_pos hδ_pos
        nlinarith only [hη, hs0', hes', hsp'])
  have hs2_neg : p₂.2 < 0 := by
    dsimp only [p₂, negCondSelGDStep]
    have hmul : 8 / 3 < η * (c₀ ^ 2 / 4) := by
      have := mul_lt_mul_of_pos_left hc₀_lb hη
      have hsimp : η * (32 / (3 * η)) = 32 / 3 := by field_simp [hη.ne']
      linarith
    nlinarith only [hη, hη8, hs1_le_eta, hgs_ge, hmul]
  exact ⟨hs1_le1, hgs_pos, hs2_neg⟩

/-! ### 3. Sharp Jump Threshold at `(2, -1)` & Unbounded Small-`η` Trapping Region -/

/-- **Exact Sharp Discrete Jump Threshold at `A54`'s `(c₀, s₀) = (2, -1)`**:
`η_c := (-negCondSelGradS 2 (-1))⁻¹` satisfies `0 < η_c < 1/2` and separates
escape (`s₁ > 0 ↔ η_c < η`) from non-escape (`s₁ ≤ 0 ↔ η ≤ η_c`) exactly! -/
theorem negCondSel_jump_threshold_iff_2_m1 :
    let η_c := (-negCondSelGradS 2 (-1))⁻¹
    0 < η_c ∧ η_c < 1 / 2 ∧
    (∀ η : ℝ, 0 < (negCondSelGDStep η (2, -1)).2 ↔ η_c < η) ∧
    (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
    (∀ η : ℝ, 0 < η → η < η_c → (negCondSelGDStep η (2, -1)).2 < 0) := by
  intro η_c
  have h1 := negCondSel_discrete_escape_past_zero
  have hg_lt : negCondSelGradS 2 (-1) < -2 := by
    dsimp only [negCondSelGDStep] at h1
    linarith
  have hng_pos : 0 < -negCondSelGradS 2 (-1) := by linarith
  have hηc_pos : 0 < η_c := inv_pos.mpr hng_pos
  have hηc_lt : η_c < 1 / 2 := by
    dsimp only [η_c]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_lt_inv₀ hng_pos (by norm_num)).mpr (by linarith)
  refine ⟨hηc_pos, hηc_lt, ?_, ?_, ?_⟩
  · intro η
    dsimp only [negCondSelGDStep, η_c]
    constructor
    · intro h
      have hmul : 1 < η * (-negCondSelGradS 2 (-1)) := by linarith
      calc (-negCondSelGradS 2 (-1))⁻¹
          = 1 / (-negCondSelGradS 2 (-1)) := by rw [one_div]
        _ < (η * (-negCondSelGradS 2 (-1))) / (-negCondSelGradS 2 (-1)) :=
              div_lt_div_of_pos_right hmul hng_pos
        _ = η := mul_div_cancel_right₀ η hng_pos.ne'
    · intro h
      have := mul_lt_mul_of_pos_right h hng_pos
      rw [inv_mul_cancel₀ hng_pos.ne'] at this
      linarith
  · dsimp only [negCondSelGDStep, η_c]
    rw [show -1 - (-negCondSelGradS 2 (-1))⁻¹ * negCondSelGradS 2 (-1) =
      -1 + (-negCondSelGradS 2 (-1))⁻¹ * (-negCondSelGradS 2 (-1)) by ring,
      inv_mul_cancel₀ hng_pos.ne']
    ring
  · intro η _hη hlt
    dsimp only [negCondSelGDStep, η_c]
    have := mul_lt_mul_of_pos_right hlt hng_pos
    rw [inv_mul_cancel₀ hng_pos.ne'] at this
    linarith

/-- **Unbounded Small-`η` Negative-Gate Trapping Region**:
for ALL `δ > 0` and `B ≥ 0`, with `M = B² (B² + 1) / δ + B⁴`, every step size `0 < η < 1 / M`
(or any `η > 0` when `B = 0`) preserves `s₁ < 0` uniformly over ALL `|c| ≤ B` and `s ∈ (-∞, -δ]`! -/
theorem negCondSel_small_eta_stays_neg {δ B c s η : ℝ}
    (hδ : 0 < δ) (_hB : 0 ≤ B) (hc : |c| ≤ B) (hs : s ≤ -δ)
    (hη_pos : 0 < η) (hη_lt : η * (B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4) < 1) :
    (negCondSelGDStep η (c, s)).2 < 0 := by
  have hc2 : c ^ 2 ≤ B ^ 2 := by
    have : |c| ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg c) hc 2
    simpa only [sq_abs] using this
  have hs_neg : 0 < -s := by linarith
  have hsm_le1 : |silu s| ≤ 1 := by
    have := abs_silu_neg_le_one hs_neg.le
    simpa only [neg_neg] using this
  have hsp_le : |silu (-s)| ≤ -s := by
    unfold silu
    have hsig_pos : 0 < sigmoid (-s) := sigmoid_pos' (-s)
    have hsig_lt1 : sigmoid (-s) < 1 := sigmoid_lt_one' (-s)
    rw [abs_of_nonneg (mul_nonneg hs_neg.le hsig_pos.le)]
    nlinarith
  have hsd1 : |siluDeriv s| ≤ 2 := abs_siluDeriv_le_two s
  have hsd2 : |siluDeriv (-s)| ≤ 2 := abs_siluDeriv_le_two (-s)
  have ht1 : |(-(c ^ 2) * silu s - 1) * siluDeriv s| ≤ 2 * (B ^ 2 + 1) := by
    rw [abs_mul]
    have ha : |-(c ^ 2) * silu s - 1| ≤ B ^ 2 + 1 := by
      calc |-(c ^ 2) * silu s - 1|
          = |-(c ^ 2) * silu s + (-1)| := by ring_nf
        _ ≤ |-(c ^ 2) * silu s| + |(-1 : ℝ)| := abs_add_le _ _
        _ = c ^ 2 * |silu s| + 1 := by rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg c)]; norm_num
        _ ≤ B ^ 2 * 1 + 1 := by nlinarith [abs_nonneg (silu s)]
        _ = B ^ 2 + 1 := by ring
    nlinarith [abs_nonneg (siluDeriv s)]
  have ht2 : |(-(c ^ 2) * silu (-s)) * siluDeriv (-s)| ≤ 2 * B ^ 2 * (-s) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |silu (-s)| * |siluDeriv (-s)|
        ≤ B ^ 2 * (-s) * 2 :=
            mul_le_mul (mul_le_mul hc2 hsp_le (abs_nonneg _) (sq_nonneg B))
              hsd2 (abs_nonneg _) (by positivity)
      _ = 2 * B ^ 2 * (-s) := by ring
  have hgs_abs : |negCondSelGradS c s| ≤ (B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4) * (-s) := by
    unfold negCondSelGradS signedCondSelGradS
    rw [abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg c), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |(-(c ^ 2) * silu s - 1) * siluDeriv s - (-(c ^ 2) * silu (-s)) * siluDeriv (-s)| ≤
        2 * (B ^ 2 + 1) + 2 * B ^ 2 * (-s) := by
      calc |(-(c ^ 2) * silu s - 1) * siluDeriv s - (-(c ^ 2) * silu (-s)) * siluDeriv (-s)|
          ≤ |(-(c ^ 2) * silu s - 1) * siluDeriv s| + |(-(c ^ 2) * silu (-s)) * siluDeriv (-s)| :=
              abs_sub _ _
        _ ≤ 2 * (B ^ 2 + 1) + 2 * B ^ 2 * (-s) := by linarith
    have h1 : B ^ 2 * (B ^ 2 + 1) ≤ (B ^ 2 * (B ^ 2 + 1) / δ) * (-s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hmul : (c ^ 2 / 2) * (2 * (B ^ 2 + 1) + 2 * B ^ 2 * (-s)) ≤
        B ^ 2 * (B ^ 2 + 1) + B ^ 4 * (-s) := by
      rw [show (c ^ 2 / 2) * (2 * (B ^ 2 + 1) + 2 * B ^ 2 * (-s)) =
        c ^ 2 * ((B ^ 2 + 1) + B ^ 2 * (-s)) by ring]
      calc c ^ 2 * ((B ^ 2 + 1) + B ^ 2 * (-s))
          ≤ B ^ 2 * ((B ^ 2 + 1) + B ^ 2 * (-s)) :=
              mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = B ^ 2 * (B ^ 2 + 1) + B ^ 4 * (-s) := by ring
    nlinarith [sq_nonneg c, abs_nonneg ((-(c ^ 2) * silu s - 1) * siluDeriv s -
      (-(c ^ 2) * silu (-s)) * siluDeriv (-s))]
  have hgs_ge : -((B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4) * (-s)) ≤ negCondSelGradS c s :=
    (abs_le.mp hgs_abs).1
  dsimp only [negCondSelGDStep]
  have hstep : -(η * negCondSelGradS c s) ≤ (η * (B ^ 2 * (B ^ 2 + 1) / δ + B ^ 4)) * (-s) := by
    nlinarith
  nlinarith

/-! ### 4. Right-Sign Coupled 2D Finite-Time Crossing of Arbitrary `silu` Thresholds -/

/-- **Finite-Time Threshold Crossing Theorem (`condSelGDStep`)**:
For ALL `η > 0, M > 0`, NO coupled 2D right-sign `SwiGLU` GD trajectory with `0 < c₀, 0 < s₀`
staying in the sub-optimal-readout region `{c_t² ≤ condSelOptU s_t}` can remain in
`{silu s_t ≤ M}` forever — in particular, setting `M = 1 / η` forces finite-time crossing of
the EoS threshold, and `M = 2 / η` forces finite-time crossing of the `O58` chaos/blowup wall! -/
theorem condSel_crosses_threshold_of_le_optU {η M c₀ s₀ : ℝ}
    (hη : 0 < η) (hM : 0 < M) (hc₀ : 0 < c₀) (hs₀ : 0 < s₀)
    (hopt : ∀ t : ℕ, ((condSelGDStep η)^[t] (c₀, s₀)).1 ^ 2 ≤
      condSelOptU (((condSelGDStep η)^[t] (c₀, s₀)).2)) :
    ∃ T : ℕ, M < silu (((condSelGDStep η)^[T] (c₀, s₀)).2) := by
  by_contra hno; push_neg at hno
  let c : ℕ → ℝ := fun t => ((condSelGDStep η)^[t] (c₀, s₀)).1
  let s : ℕ → ℝ := fun t => ((condSelGDStep η)^[t] (c₀, s₀)).2
  have hstep_eq : ∀ t : ℕ, (c (t + 1), s (t + 1)) = condSelGDStep η (c t, s t) := fun t => by
    dsimp only [c, s]; rw [Function.iterate_succ_apply']
  have hstate : ∀ t : ℕ, c₀ ≤ c t ∧ s₀ ≤ s t := by
    intro t
    induction t with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ t ih =>
        have hct_pos : 0 < c t := hc₀.trans_le ih.1
        have hst_pos : 0 < s t := hs₀.trans_le ih.2
        have hopt_t : c t ^ 2 ≤ condSelOptU (s t) := hopt t
        have hgc_le : condSelGradC (c t) (s t) ≤ 0 := by
          rw [condSelGradC_exact_factor]
          have hα_pos : 0 < condSelAlpha (s t) := condSelAlpha_pos hst_pos
          have hopt_pos : 0 < condSelOptU (s t) := by
            unfold condSelOptU; exact div_pos one_pos (mul_pos (silu_pos_of_pos hst_pos) (by positivity))
          have hprod : c t ^ 2 * condSelAlpha (s t) ≤ 1 := by
            rw [condSelAlpha_eq_inv_optU hst_pos, ← div_eq_mul_inv, div_le_one hopt_pos]
            exact hopt_t
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg hct_pos.le (silu_pos_of_pos hst_pos).le) (by linarith)
        have hgs_neg : condSelGradS (c t) (s t) < 0 :=
          condSelGradS_neg_of_le_optU hct_pos.ne' hst_pos hopt_t
        have heq := hstep_eq t
        have hc1 : c (t + 1) = c t - η * condSelGradC (c t) (s t) := by
          simpa [condSelGDStep] using congr_arg Prod.fst heq
        have hs1 : s (t + 1) = s t - η * condSelGradS (c t) (s t) := by
          simpa [condSelGDStep] using congr_arg Prod.snd heq
        exact ⟨by nlinarith, by nlinarith⟩
  have hc_mono : Monotone c := monotone_nat_of_le_succ fun t => by
    have hct_pos : 0 < c t := hc₀.trans_le (hstate t).1
    have hst_pos : 0 < s t := hs₀.trans_le (hstate t).2
    have hopt_pos : 0 < condSelOptU (s t) := by
      unfold condSelOptU; exact div_pos one_pos (mul_pos (silu_pos_of_pos hst_pos) (by positivity))
    have hgc_le : condSelGradC (c t) (s t) ≤ 0 := by
      rw [condSelGradC_exact_factor]
      have hprod : c t ^ 2 * condSelAlpha (s t) ≤ 1 := by
        rw [condSelAlpha_eq_inv_optU hst_pos, ← div_eq_mul_inv, div_le_one hopt_pos]
        exact hopt t
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg hct_pos.le (silu_pos_of_pos hst_pos).le) (by linarith)
    have hc1 : c (t + 1) = c t - η * condSelGradC (c t) (s t) := by
      simpa [condSelGDStep] using congr_arg Prod.fst (hstep_eq t)
    nlinarith
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun t => by
    have hgs_neg : condSelGradS (c t) (s t) < 0 :=
      condSelGradS_neg_of_le_optU (hc₀.trans_le (hstate t).1).ne'
        (hs₀.trans_le (hstate t).2) (hopt t)
    have hs1 : s (t + 1) = s t - η * condSelGradS (c t) (s t) := by
      simpa [condSelGDStep] using congr_arg Prod.snd (hstep_eq t)
    nlinarith
  have hs_bdd : BddAbove (Set.range s) := ⟨2 * M, by
    rintro _ ⟨t, rfl⟩
    have hhalf : s t / 2 ≤ silu (s t) := silu_ge_half_of_nonneg (hs₀.trans_le (hstate t).2).le
    linarith [hno t]⟩
  have hc_bdd : BddAbove (Set.range c) := ⟨Real.sqrt (2 / s₀), by
    rintro _ ⟨t, rfl⟩
    have hst : s₀ ≤ s t := (hstate t).2
    have hsilu_lb : s₀ / 2 ≤ silu (s t) := by linarith [silu_ge_half_of_nonneg (hs₀.le.trans hst)]
    have hopt_le : condSelOptU (s t) ≤ 2 / s₀ := by
      unfold condSelOptU
      have hden_ge : s₀ / 2 ≤ silu (s t) * (1 + Real.exp (-2 * s t)) := by
        nlinarith [Real.exp_pos (-2 * s t)]
      rw [show 2 / s₀ = 1 / (s₀ / 2) by field_simp [hs₀.ne']]
      exact one_div_le_one_div_of_le (by positivity) hden_ge
    have hsq : c t ^ 2 ≤ 2 / s₀ := (hopt t).trans hopt_le
    exact Real.le_sqrt_of_sq_le hsq⟩
  set cStar := ⨆ t, c t
  set sStar := ⨆ t, s t
  have hc_lim : Tendsto c atTop (𝓝 cStar) := tendsto_atTop_ciSup hc_mono hc_bdd
  have hs_lim : Tendsto s atTop (𝓝 sStar) := tendsto_atTop_ciSup hs_mono hs_bdd
  have hcStar_pos : 0 < cStar := hc₀.trans_le (le_ciSup hc_bdd 0)
  have hsStar_pos : 0 < sStar := hs₀.trans_le (le_ciSup hs_bdd 0)
  have hcont_sig : Continuous sigmoid := by
    unfold sigmoid
    exact (continuous_const.add (Real.continuous_exp.comp continuous_neg)).inv₀
      (fun x => (add_pos one_pos (Real.exp_pos (-x))).ne')
  have hcont_silu : Continuous silu := continuous_id.mul hcont_sig
  have hcont_sd : Continuous siluDeriv := by
    unfold siluDeriv
    exact hcont_sig.mul (continuous_const.add (continuous_id.mul (continuous_const.sub hcont_sig)))
  have hopt_lim : cStar ^ 2 ≤ condSelOptU sStar := by
    have hden_ne : silu sStar * (1 + Real.exp (-2 * sStar)) ≠ 0 :=
      (mul_pos (silu_pos_of_pos hsStar_pos) (by positivity)).ne'
    have hcont_opt : ContinuousAt condSelOptU sStar := by
      unfold condSelOptU
      exact continuousAt_const.div
        (hcont_silu.continuousAt.mul
          (continuousAt_const.add
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt))
        hden_ne
    exact le_of_tendsto_of_tendsto (hc_lim.pow 2) (hcont_opt.tendsto.comp hs_lim)
      (Eventually.of_forall hopt)
  have hgs_cont : Continuous (fun p : ℝ × ℝ => condSelGradS p.1 p.2) := by
    unfold condSelGradS
    exact ((continuous_fst.pow 2).div_const 2).mul
      ((((continuous_fst.pow 2).mul (hcont_silu.comp continuous_snd)).sub continuous_const |>.mul
          (hcont_sd.comp continuous_snd)).sub
        (((continuous_fst.pow 2).mul (hcont_silu.comp (continuous_neg.comp continuous_snd))).mul
          (hcont_sd.comp (continuous_neg.comp continuous_snd))))
  have hdiff_lim : Tendsto (fun t => s (t + 1) - s t) atTop (𝓝 0) := by
    simpa only [sub_self] using (hs_lim.comp (tendsto_add_atTop_nat 1)).sub hs_lim
  have hrhs_lim : Tendsto (fun t => -η * condSelGradS (c t) (s t)) atTop
      (𝓝 (-η * condSelGradS cStar sStar)) :=
    (hgs_cont.tendsto (cStar, sStar) |>.comp (hc_lim.prodMk_nhds hs_lim)).const_mul (-η)
  have hdiff_eq : (fun t => s (t + 1) - s t) = fun t => -η * condSelGradS (c t) (s t) := by
    funext t
    have hs1 : s (t + 1) = s t - η * condSelGradS (c t) (s t) := by
      simpa [condSelGDStep] using congr_arg Prod.snd (hstep_eq t)
    linarith
  rw [hdiff_eq] at hdiff_lim
  have hzero : -η * condSelGradS cStar sStar = 0 := tendsto_nhds_unique hrhs_lim hdiff_lim
  have hgs_neg : condSelGradS cStar sStar < 0 :=
    condSelGradS_neg_of_le_optU hcStar_pos.ne' hsStar_pos hopt_lim
  linarith [mul_pos_of_neg_of_neg (by linarith : -η < 0) hgs_neg]

/-! ### 5. Concrete Witness (`a55_swiglu_wall_and_crossing_witness`) -/

/-- **A55 Concrete Witnesses**:
1. Universal wrong-sign barrier `∀ c s, 1/8 < negCondSelLoss c s` and `∀ c, 1/4 ≤ negCondSelLoss c 0`.
2. Small-step bounce (`η = 1/100`): exact optimal-ridge point `s₀ < 0 → s₁ ∈ (0, 1] (L₁ > 1/4) → s₂ < 0`!
3. Sharp `(2, -1)` threshold `0 < η_c < 1/2`: `η = η_c` lands on `s₁ = 0`, `η = η_c / 2` stays `< 0`,
   `η = 1/2` jumps `> 0`.
4. Right-sign `η = 1/2, c₀ = 1, s₀ = 1/8`: any sub-optimal-readout trajectory crosses BOTH
   the EoS threshold `silu s_T > 2` AND the `O58` chaos threshold `silu s_T' > 4` in finite time! -/
theorem a55_swiglu_wall_and_crossing_witness :
    (∀ c s : ℝ, 1 / 8 < negCondSelLoss c s) ∧
    (∀ c : ℝ, 1 / 4 ≤ negCondSelLoss c 0) ∧
    (∃ c₀ s₀ : ℝ, 0 < c₀ ∧ s₀ < 0 ∧ c₀ ^ 2 = -condSelOptU s₀ ∧
      0 < (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ≤ 1 ∧
      1 / 4 < negCondSelLoss (negCondSelGDStep (1 / 100) (c₀, s₀)).1
        (negCondSelGDStep (1 / 100) (c₀, s₀)).2 ∧
      (negCondSelGDStep (1 / 100) (negCondSelGDStep (1 / 100) (c₀, s₀))).2 < 0) ∧
    (let η_c := (-negCondSelGradS 2 (-1))⁻¹;
      0 < η_c ∧ η_c < 1 / 2 ∧
      (negCondSelGDStep η_c (2, -1)).2 = 0 ∧
      (negCondSelGDStep (η_c / 2) (2, -1)).2 < 0 ∧
      0 < (negCondSelGDStep (1 / 2) (2, -1)).2) ∧
    ((∀ t : ℕ, ((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).1 ^ 2 ≤
        condSelOptU (((condSelGDStep (1 / 2))^[t] (1, 1 / 8)).2)) →
      (∃ T : ℕ, 2 < silu (((condSelGDStep (1 / 2))^[T] (1, 1 / 8)).2)) ∧
      (∃ T' : ℕ, 4 < silu (((condSelGDStep (1 / 2))^[T'] (1, 1 / 8)).2))) := by
  have hb := negCondSel_all_eta_overshoot_and_bounce (η := 1 / 100) (by norm_num)
  have hthr := negCondSel_jump_threshold_iff_2_m1
  refine ⟨negCondSelLoss_gt_eighth_all,
    fun c => (negCondSelLoss_ge_quarter_of_nonneg c le_rfl).1, ?_, ?_, ?_⟩
  · rcases hb with ⟨c₀, s₀, hc₀, hs₀, hsq, _, hs1_pos, hL1, h8⟩
    have ⟨hs1_le1, _, hs2_neg⟩ := h8 (by norm_num)
    exact ⟨c₀, s₀, hc₀, hs₀, hsq, hs1_pos, hs1_le1, hL1, hs2_neg⟩
  · exact ⟨hthr.1, hthr.2.1, hthr.2.2.2.1,
      hthr.2.2.2.2 _ (by linarith [hthr.1]) (by linarith [hthr.1]),
      (hthr.2.2.1 (1 / 2)).mpr hthr.2.1⟩
  · intro hopt
    exact ⟨condSel_crosses_threshold_of_le_optU (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hopt,
      condSel_crosses_threshold_of_le_optU (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) hopt⟩

end TheoryLab.NNSubRiemannian.A55SwiGLUWall
