import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting
import TheoryLab.NNSubRiemannian.A58SwiGLUPhase0ToEoS

/-!
# A59 (`A-4` | `A48 × A53 × A56 × A58`):
# True 2D `SwiGLU` `Θ(1 / s³)` Sub-`1` EoS Ceiling & Strictly Attracting
# Both-Sub-`1` Period-2 Limit Cycle (`η = 3/10`)

Closes the structural question exposed by `A58SwiGLUPhase0ToEoS`:
`A58` proved that finite-time coupled 2D GD exceeds the 1D threshold `1 - 1 / s_T³ < η * silu s_T`.
Here we prove **why the true coupled 2D asymptotic period-2 EoS cycle drops strictly BELOW
`η * silu s = 1` at small learning rate** (contrasting `A56`'s both-`> 1` cycle at `η = 3/5`):

1. **All-`s ≥ 2` Two-Sided `Θ(1 / s³)` Sub-`1` 2D Hessian EoS Ceiling
   (`condSel_hessian_eos_two_sided_bound`)**:
   On the optimal readout ridge `c* = √(condSelOptU s)`, for **ALL `s ≥ 2`**, the exact 2D
   coupled-Hessian EoS ratio `z_EoS(s) := (2 / λ_max(s)) * silu s` satisfies:
   **`1 - 1 / s³ < z_EoS(s) < 1 - 1 / (5 * s³)`** (and `0 < condSelHessSS c* s`).
   (The upper bound follows from Rayleigh trial vector `(1, b / a)`; the lower bound from
   `(λ_max - a)(λ_max - d) = b²` together with the exact identity
   `(c*² silu s - 1) + c*² silu (-s) = -e (1 + e) / (1 + e²)` and the 5-term Taylor bound
   `s * exp (-s) ≤ 2 / 7` for all `s ≥ 2`.)

2. **Unconditional Existence, Uniqueness & `P`-Norm Exponential Attraction of a True
   Both-Sub-`1` Coupled 2D Period-2 EoS Limit Cycle (`η = 3/10`,
   `condSel_sub1_period2_eos_attractor`)**:
   At `η = 3/10`, under the explicit invertible linear coordinate chart
   `toU (c, s) = (c + (4/3) * s, (3/10) * s)`, `fromU (u, v) = (u - (40/9) * v, (10/3) * v)`,
   on the closed `ℓ_∞` ball `Bu = Metric.closedBall (toU (524222572/10^9, 3435343679/10^9)) (1/200000)`:
   - Using degree-9 `Real.exp_bound` Taylor enclosures around `s = 3`, a sign-safe negative-`siluDeriv2`
     interval enclosure (`silu_family_enclosure_neg`), and chain-rule `HasFDerivAt` bounds,
     we prove **`‖DT²(p)‖_P ≤ 99 / 100`** on all of `B₀ = fromU '' Bu` and `T²(B₀) ⊆ B₀`;
   - By Banach's fixed-point theorem (`ContractingWith.fixedPoint`), there exists a **unique**
     `p* ∈ B₀` with `T^[2] p* = p*`, `p₁ := T p* ≠ p*`, **BOTH points strictly below `η * silu s = 1`**
     (`(3/10) * silu p*.2 < 1` AND `(3/10) * silu p₁.2 < 1`!), persistent loss floor
     `1/1000 < condSelLoss` at both points, and exact exponential attraction
     `dist (toU (T^[2*k] p)) (toU p*) ≤ (99/100)^k * dist (toU p) (toU p*)`, `T^[2*k] p → p*`,
     `T^[2*k+1] p → p₁` for ALL `p ∈ B₀`!

3. **Concrete Sub-`1` vs. Super-`1` Coupled EoS Dichotomy Witness
   (`a59_swiglu_sub1_vs_super1_dichotomy_witness`)**:
   Bundles the exact `s = 2` and `s = 4` ceiling bounds, `η = 3/10` both-`< 1` attracting cycle,
   and `A56`'s `η = 3/5` both-`> 1` attracting cycle.
-/

open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.A54SwiGLUCoupled
open TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoS

namespace TheoryLab.NNSubRiemannian.A59SwiGLUSub1EoS

/-! ### 1. All-`s ≥ 2` Two-Sided `Θ(1 / s³)` Sub-`1` 2D Hessian EoS Ceiling -/

/-- Exact rational upper bound for `exp (-s) ≤ 1 / 7` and `s * exp (-s) ≤ 2 / 7` for all `s ≥ 2`. -/
private lemma exp_neg_and_mul_bounds_ge2 {s : ℝ} (hs : 2 ≤ s) :
    Real.exp (-s) ≤ 1 / 7 ∧ s * Real.exp (-s) ≤ 2 / 7 := by
  have h5 := Real.sum_le_exp_of_nonneg (show 0 ≤ s by linarith) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_succ, Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h5
  norm_num at h5
  have he2 : (7 : ℝ) ≤ Real.exp s := by
    have hpoly : 7 ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 := by
      have : 0 ≤ (s - 2) * (s ^ 3 + 6 * s ^ 2 + 24 * s + 72) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have hse : 7 * s ≤ 2 * Real.exp s := by
    have hfac : 2 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24) - 7 * s =
        (s - 2) * (s ^ 3 + 6 * s ^ 2 + 24 * s - 12) / 12 := by ring
    have hpos : 0 ≤ s ^ 3 + 6 * s ^ 2 + 24 * s - 12 := by
      have : 0 ≤ s - 2 := by linarith
      have : 8 ≤ s ^ 3 := by nlinarith [sq_nonneg s]
      have : 4 ≤ s ^ 2 := by nlinarith
      linarith
    have hnn : 0 ≤ (s - 2) * (s ^ 3 + 6 * s ^ 2 + 24 * s - 12) / 12 :=
      div_nonneg (mul_nonneg (by linarith) hpos) (by norm_num)
    linarith
  constructor
  · rw [Real.exp_neg, show (1 / 7 : ℝ) = (7 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) he2
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos s)]
    linarith

set_option maxHeartbeats 1600000 in
/-- **All-`s ≥ 2` Two-Sided `Θ(1 / s³)` Sub-`1` 2D Coupled-Hessian EoS Ceiling (`FULL_TARGET`)**:
Along the optimal readout ridge `c* = √(condSelOptU s)`, for ALL `s ≥ 2`, `H_ss(c*, s) > 0` and
the true 2D coupled-Hessian EoS threshold satisfies:
`1 - 1 / s³ < (2 / λ_max(s)) * silu s < 1 - 1 / (5 * s³)`. -/
theorem condSel_hessian_eos_two_sided_bound {s : ℝ} (hs : 2 ≤ s) :
    let cStar := Real.sqrt (condSelOptU s)
    let a := condSelHessCC cStar s
    let b := condSelHessCS cStar s
    let d := condSelHessSS cStar s
    let lmax := (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2
    0 < d ∧
    1 - 1 / s ^ 3 < (2 / lmax) * silu s ∧
    (2 / lmax) * silu s < 1 - 1 / (5 * s ^ 3) := by
  intro cStar a b d lmax
  have hs_pos : 0 < s := by linarith
  have hs3_pos : 0 < s ^ 3 := by positivity
  have ⟨he_le, hse_le⟩ := exp_neg_and_mul_bounds_ge2 hs
  set e : ℝ := Real.exp (-s)
  set g : ℝ := sigmoid s
  have he_pos : 0 < e := Real.exp_pos (-s)
  have hg_pos : 0 < g := sigmoid_pos' s
  have h1pg : (1 + e) * g = 1 := by
    dsimp only [g, e]; unfold sigmoid; field_simp [show (1 + Real.exp (-s)) ≠ 0 by positivity]
  have h1mg : 1 - g = e * g := by linarith
  have hE2 : Real.exp (-2 * s) = e ^ 2 := by
    dsimp only [e]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hg_le1 : g ≤ 1 := by linarith [mul_pos he_pos hg_pos]
  have hg_ge : 7 / 8 ≤ g := by
    have : 1 + e ≤ 8 / 7 := by linarith
    have := mul_le_mul_of_nonneg_right this hg_pos.le
    linarith
  have hsp_eq : silu s = s * g := rfl
  have hsm_eq : silu (-s) = -(s * e * g) := by
    unfold silu
    have : sigmoid (-s) = 1 - g := by linarith [sigmoid_add_neg s]
    rw [this, h1mg]; ring
  have hsdp_eq : siluDeriv s = g * (1 + s * e * g) := by
    unfold siluDeriv; dsimp only [g]; rw [h1mg]; ring
  have hsdm_eq : siluDeriv (-s) = e * g * (1 - s * g) := by
    unfold siluDeriv
    have h1 : sigmoid (-s) = e * g := by linarith [sigmoid_add_neg s]
    rw [h1, show 1 - e * g = g by linarith]; ring
  have hsdd_eq : siluDeriv2 s = g ^ 2 * e * (2 + s * (1 - 2 * g)) := by
    unfold siluDeriv2; dsimp only [g]; rw [h1mg]; ring
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hα_eq : condSelAlpha s = s * g * (1 + e ^ 2) := by
    unfold condSelAlpha; rw [hsp_eq, hE2]
  have hc2_eq : cStar ^ 2 = (condSelAlpha s)⁻¹ := by
    have hu_nn : 0 ≤ condSelOptU s := by unfold condSelOptU; positivity
    rw [Real.sq_sqrt hu_nn]; unfold condSelOptU condSelAlpha; rw [one_div]
  have ha_eq : a = 2 * silu s := condSelHessCC_at_opt_eq hs_pos
  have ha_pos : 0 < a := by rw [ha_eq]; linarith [silu_pos_of_pos hs_pos]
  have hshift := condSel_2d_hess_max_gt_Hcc hs_pos
  have hb_eq : b = cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) :=
    (condSelHessCS_at_opt_eq hs_pos).1
  have hb_pos : 0 < b := hshift.2.1
  have hlm_gt_a : a < lmax := hshift.2.2.1
  have hlm_pos : 0 < lmax := lt_trans ha_pos hlm_gt_a
  have hratio_eq : (2 / lmax) * silu s = a / lmax := by rw [ha_eq]; ring
  have hchar : (lmax - a) * (lmax - d) = b ^ 2 := by
    have hdisc_pos : 0 < (a - d) ^ 2 + 4 * b ^ 2 := by nlinarith [sq_pos_of_pos hb_pos]
    have hsq : Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
      Real.sq_sqrt hdisc_pos.le
    dsimp only [lmax]; nlinarith
  have hres_id : (cStar ^ 2 * silu s - 1) + cStar ^ 2 * silu (-s) = -(e * (1 + e) / (1 + e ^ 2)) := by
    rw [hc2_eq, hα_eq, hsp_eq, hsm_eq]
    have hsg : s * g ≠ 0 := (mul_pos hs_pos hg_pos).ne'
    have h1e : 1 + e ^ 2 ≠ 0 := by positivity
    field_simp [hsg, h1e]; ring
  have hd_eq : d = (cStar ^ 2 / 2) * (cStar ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) -
      (e * (1 + e) / (1 + e ^ 2)) * siluDeriv2 s) := by
    dsimp only [d, condSelHessSS]; rw [siluDeriv2_neg s]
    have : (cStar ^ 2 * silu s - 1) * siluDeriv2 s + cStar ^ 2 * silu (-s) * siluDeriv2 s =
        ((cStar ^ 2 * silu s - 1) + cStar ^ 2 * silu (-s)) * siluDeriv2 s := by ring
    rw [add_assoc, this, hres_id]; ring
  have hα_inv_eq : (condSelAlpha s)⁻¹ = (1 + e) / (s * (1 + e ^ 2)) := by
    rw [hα_eq]
    have hs1 : s ≠ 0 := hs_pos.ne'
    have h1e : 1 + e ^ 2 ≠ 0 := by positivity
    have hmul : s * g * (1 + e ^ 2) * ((1 + e) / (s * (1 + e ^ 2))) = 1 := by
      have h : s * g * (1 + e ^ 2) * ((1 + e) / (s * (1 + e ^ 2))) = (1 + e) * g := by
        field_simp [hs1, h1e]
      rw [h, h1pg]
    exact mul_left_cancel₀ (show s * g * (1 + e ^ 2) ≠ 0 by positivity)
      (by rw [mul_inv_cancel₀ (by positivity), hmul])
  -- 1. Prove d > 0 for all s >= 2
  have hd_pos : 0 < d := by
    rw [hd_eq, hc2_eq, hα_inv_eq, hsdp_eq, hsdd_eq]
    have hfac_pos : 0 < (1 + e) * g ^ 2 / (s * (1 + e ^ 2)) := by positivity
    have h1_le : (1 : ℝ) ≤ (1 + s * e * g) ^ 2 := by
      have hnn : 0 ≤ s * e * g := by positivity
      have hmul : 0 ≤ (s * e * g) * (2 + s * e * g) := by positivity
      linarith only [hmul]
    have h2_le : 2 + s * (1 - 2 * g) ≤ 2 := by
      have h1 : 1 - 2 * g ≤ 0 := by linarith only [hg_ge]
      have h2 : s * (1 - 2 * g) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le h1
      linarith only [h2]
    have hse2 : s * e ^ 2 ≤ 2 / 49 := by
      have h := mul_le_mul hse_le he_le he_pos.le (by norm_num)
      have heq : (s * e) * e = s * e ^ 2 := by ring
      linarith only [h, heq]
    have hcmp : s * e ^ 2 * (2 + s * (1 - 2 * g)) < (1 + s * e * g) ^ 2 := by
      have hA : s * e ^ 2 * (2 + s * (1 - 2 * g)) ≤ 2 * (s * e ^ 2) := by
        have h := mul_le_mul_of_nonneg_left h2_le (mul_nonneg hs_pos.le (sq_nonneg e))
        linarith only [h]
      linarith only [hA, hse2, h1_le]
    have hbr : (1 + e) / (s * (1 + e ^ 2)) * (g * (1 + s * e * g)) ^ 2 -
        e * (1 + e) / (1 + e ^ 2) * (g ^ 2 * e * (2 + s * (1 - 2 * g))) =
        ((1 + e) * g ^ 2 / (s * (1 + e ^ 2))) * ((1 + s * e * g) ^ 2 - s * e ^ 2 * (2 + s * (1 - 2 * g))) := by
      have hs1 : s ≠ 0 := hs_pos.ne'
      have h1e : 1 + e ^ 2 ≠ 0 := by positivity
      field_simp [hs1, h1e]
    have hbr_pos : 0 < (1 + e) / (s * (1 + e ^ 2)) * ((g * (1 + s * e * g)) ^ 2 + siluDeriv (-s) ^ 2) -
        e * (1 + e) / (1 + e ^ 2) * (g ^ 2 * e * (2 + s * (1 - 2 * g))) := by
      have hnn : 0 ≤ (1 + e) / (s * (1 + e ^ 2)) * siluDeriv (-s) ^ 2 := by positivity
      have hp : 0 < ((1 + e) * g ^ 2 / (s * (1 + e ^ 2))) *
          ((1 + s * e * g) ^ 2 - s * e ^ 2 * (2 + s * (1 - 2 * g))) :=
        mul_pos hfac_pos (by linarith only [hcmp])
      linarith only [hbr, hnn, hp]
    exact mul_pos (div_pos (by positivity) (by norm_num)) hbr_pos
  -- 2. Define u = (b / a)^2 = (1/4) * (1/alpha) * (alpha'/alpha)^2
  set u : ℝ := (b / a) ^ 2
  have hu_pos : 0 < u := by positivity
  have hu_eq : u = (condSelAlpha s)⁻¹ * (condSelAlphaDeriv s / condSelAlpha s) ^ 2 / 4 := by
    dsimp only [u]; rw [hb_eq, ha_eq]
    have hsp_ne : silu s ≠ 0 := (silu_pos_of_pos hs_pos).ne'
    have heq : (cStar * silu s * (condSelAlphaDeriv s / condSelAlpha s) / (2 * silu s)) ^ 2 =
        cStar ^ 2 * (condSelAlphaDeriv s / condSelAlpha s) ^ 2 / 4 := by
      field_simp [hsp_ne]; ring
    rw [heq, hc2_eq]
  have h1e2_le : 1 + e ^ 2 ≤ 50 / 49 := by
    have : e ^ 2 ≤ (1 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ he_pos.le he_le 2
    linarith
  have hu_lb : 49 / (200 * s ^ 3) < u := by
    have hlog : 1 / s < condSelAlphaDeriv s / condSelAlpha s := condSelAlphaDeriv_div_gt_inv (by linarith)
    have hlog_sq : 1 / s ^ 2 < (condSelAlphaDeriv s / condSelAlpha s) ^ 2 := by
      have := pow_lt_pow_left₀ hlog (by positivity) (by decide : 2 ≠ 0)
      simpa [div_pow] using this
    have hα_hi : condSelAlpha s ≤ s * (50 / 49) := by
      rw [hα_eq]
      have h1 : s * g ≤ s := by nlinarith
      exact mul_le_mul h1 h1e2_le (by positivity) hs_pos.le
    have hinv_lo : 49 / (50 * s) ≤ (condSelAlpha s)⁻¹ := by
      rw [show (49 : ℝ) / (50 * s) = (s * (50 / 49))⁻¹ by field_simp [hs_pos.ne']]
      exact inv_anti₀ hα_pos hα_hi
    rw [hu_eq]
    have hm : (49 / (50 * s)) * (1 / s ^ 2) <
        (condSelAlpha s)⁻¹ * (condSelAlphaDeriv s / condSelAlpha s) ^ 2 :=
      mul_lt_mul_of_pos_left hlog_sq (by positivity) |>.trans_le' (mul_le_mul_of_nonneg_right hinv_lo (by positivity))
    have heq : (49 / (50 * s)) * (1 / s ^ 2) / 4 = 49 / (200 * s ^ 3) := by
      field_simp [hs_pos.ne']; ring
    linarith
  have had_ub : condSelAlphaDeriv s / condSelAlpha s ≤ (1 + s * e) / s := by
    have had_eq : condSelAlphaDeriv s = g * (1 + s * e * g) * (1 + e ^ 2) - 2 * (s * g) * e ^ 2 := by
      unfold condSelAlphaDeriv; rw [hsdp_eq, hsp_eq, hE2]
    rw [had_eq, hα_eq]
    have hdiv_le : g * (1 + s * e * g) * (1 + e ^ 2) - 2 * (s * g) * e ^ 2 ≤
        g * (1 + s * e) * (1 + e ^ 2) := by
      have h1 : 1 + s * e * g ≤ 1 + s * e := by nlinarith [mul_nonneg hs_pos.le he_pos.le]
      have h2 : 0 ≤ 2 * (s * g) * e ^ 2 := by positivity
      have h3 : g * (1 + s * e * g) * (1 + e ^ 2) ≤ g * (1 + s * e) * (1 + e ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hg_pos.le) (by positivity)
      linarith
    rw [div_le_div_iff₀ (by positivity) hs_pos]
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hs_pos.le
    linarith
  have hu_ub : u * s ^ 3 ≤ 162 / 343 := by
    rw [hu_eq, hα_inv_eq]
    have hsq_ub : (condSelAlphaDeriv s / condSelAlpha s) ^ 2 ≤ ((1 + s * e) / s) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (condSelAlphaDeriv_pos hs_pos).le hα_pos.le) had_ub 2
    have h1 : (1 + e) / (s * (1 + e ^ 2)) ≤ (8 / 7) / s := by
      have ha' : 1 + e ≤ 8 / 7 := by linarith
      have hb' : s ≤ s * (1 + e ^ 2) := by nlinarith [sq_nonneg e]
      calc (1 + e) / (s * (1 + e ^ 2)) ≤ (8 / 7) / (s * (1 + e ^ 2)) :=
            div_le_div_of_nonneg_right ha' (by positivity)
        _ ≤ (8 / 7) / s := div_le_div_of_nonneg_left (by norm_num) hs_pos hb'
    have h2 : ((1 + s * e) / s) ^ 2 ≤ (9 / 7) ^ 2 / s ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity)
    calc (1 + e) / (s * (1 + e ^ 2)) * (condSelAlphaDeriv s / condSelAlpha s) ^ 2 / 4 * s ^ 3
        ≤ ((8 / 7) / s) * ((9 / 7) ^ 2 / s ^ 2) / 4 * s ^ 3 := by
          have hm := mul_le_mul h1 (le_trans hsq_ub h2) (by positivity) (by positivity)
          linarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ s ^ 3 / 4 by positivity)]
      _ = 162 / 343 := by field_simp [hs_pos.ne']; norm_num
  have hda_ub : (d / a) * s ^ 3 ≤ 178 / 343 := by
    have hsd_sq : siluDeriv s ^ 2 ≤ g ^ 2 * (1 + s * e) ^ 2 := by
      rw [hsdp_eq, mul_pow]
      have hse : 0 ≤ s * e := mul_nonneg hs_pos.le he_pos.le
      have hle : 1 + s * e * g ≤ 1 + s * e := by
        linarith only [mul_le_mul_of_nonneg_left hg_le1 hse]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg g)
    have hsdm_sq : siluDeriv (-s) ^ 2 ≤ g ^ 2 * (s * e) ^ 2 := by
      rw [hsdm_eq]
      have habs : |1 - s * g| ≤ s := by
        rw [abs_le]
        exact ⟨by linarith only [mul_le_mul_of_nonneg_left hg_le1 hs_pos.le],
          by linarith only [mul_le_mul_of_nonneg_left hg_ge hs_pos.le, hs]⟩
      have hsq : (1 - s * g) ^ 2 ≤ s ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have : (e * g * (1 - s * g)) ^ 2 = g ^ 2 * e ^ 2 * (1 - s * g) ^ 2 := by ring
      rw [this]
      calc g ^ 2 * e ^ 2 * (1 - s * g) ^ 2 ≤ g ^ 2 * e ^ 2 * s ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = g ^ 2 * (s * e) ^ 2 := by ring
    have hsd2_neg : -(e * (1 + e) / (1 + e ^ 2)) * siluDeriv2 s ≤
        (e ^ 2 * (1 + e) / (1 + e ^ 2)) * g ^ 2 * (s - 2) := by
      rw [hsdd_eq]
      have hneg_br : -(2 + s * (1 - 2 * g)) ≤ s - 2 := by
        have h := mul_le_mul_of_nonneg_left (show 2 * g - 1 ≤ 1 by linarith only [hg_le1]) hs_pos.le
        linarith only [h]
      have hmul := mul_le_mul_of_nonneg_left hneg_br (show 0 ≤ e ^ 2 * (1 + e) / (1 + e ^ 2) * g ^ 2 by positivity)
      have hlhs : -(e * (1 + e) / (1 + e ^ 2)) * (g ^ 2 * e * (2 + s * (1 - 2 * g))) =
          (e ^ 2 * (1 + e) / (1 + e ^ 2)) * g ^ 2 * (-(2 + s * (1 - 2 * g))) := by ring
      linarith only [hmul, hlhs]
    have hsum_ub : (condSelAlpha s)⁻¹ * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) -
        (e * (1 + e) / (1 + e ^ 2)) * siluDeriv2 s ≤
        g ^ 2 * (((1 + e) / s) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + e ^ 2 * (1 + e) * (s - 2)) := by
      have h1 : (condSelAlpha s)⁻¹ ≤ (1 + e) / s := by
        rw [hα_inv_eq]; exact div_le_div_of_nonneg_left (by positivity) hs_pos
          (by linarith only [mul_nonneg hs_pos.le (sq_nonneg e)])
      have h2 : e ^ 2 * (1 + e) / (1 + e ^ 2) ≤ e ^ 2 * (1 + e) :=
        div_le_self (by positivity) (by linarith only [sq_nonneg e])
      have hA := mul_le_mul h1 (add_le_add hsd_sq hsdm_sq) (by positivity) (by positivity)
      have hB : (e ^ 2 * (1 + e) / (1 + e ^ 2)) * g ^ 2 * (s - 2) ≤
          (e ^ 2 * (1 + e)) * g ^ 2 * (s - 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg g)) (by linarith only [hs])
      have hdist : (1 + e) / s * (g ^ 2 * (1 + s * e) ^ 2 + g ^ 2 * (s * e) ^ 2) +
          e ^ 2 * (1 + e) * g ^ 2 * (s - 2) =
          g ^ 2 * (((1 + e) / s) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + e ^ 2 * (1 + e) * (s - 2)) := by ring
      linarith only [hsd2_neg, hA, hB, hdist]
    have hda_eq : d / a = (1 / (4 * s ^ 2 * g ^ 2 * (1 + e ^ 2))) *
        ((condSelAlpha s)⁻¹ * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) -
          (e * (1 + e) / (1 + e ^ 2)) * siluDeriv2 s) := by
      rw [hd_eq, ha_eq, hc2_eq, hα_eq, hsp_eq]
      have hs1 : s ≠ 0 := hs_pos.ne'
      have hg1 : g ≠ 0 := hg_pos.ne'
      have h1e : 1 + e ^ 2 ≠ 0 := by positivity
      field_simp [hs1, hg1, h1e]; ring
    rw [hda_eq]
    have h1 : (1 / (4 * s ^ 2 * g ^ 2 * (1 + e ^ 2))) *
        (g ^ 2 * (((1 + e) / s) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + e ^ 2 * (1 + e) * (s - 2))) * s ^ 3 ≤
        (1 / 4) * ((1 + e) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + (s * e) ^ 2 * (1 + e)) := by
      have hsimpl : (1 / (4 * s ^ 2 * g ^ 2 * (1 + e ^ 2))) *
          (g ^ 2 * (((1 + e) / s) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + e ^ 2 * (1 + e) * (s - 2))) * s ^ 3 =
          (1 / (4 * (1 + e ^ 2))) * ((1 + e) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + s * (s - 2) * e ^ 2 * (1 + e)) := by
        field_simp [hs_pos.ne', hg_pos.ne', (show 1 + e ^ 2 ≠ 0 by positivity)]
      rw [hsimpl]
      have hss2 : s * (s - 2) * e ^ 2 ≤ (s * e) ^ 2 := by
        have hdiff : (s * e) ^ 2 - s * (s - 2) * e ^ 2 = 2 * s * e ^ 2 := by ring
        have hnn : 0 ≤ 2 * s * e ^ 2 := by positivity
        linarith only [hdiff, hnn]
      have hfac : 1 / (4 * (1 + e ^ 2)) ≤ (1 / 4 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [sq_nonneg e]
      have hbr_le : (1 + e) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + s * (s - 2) * e ^ 2 * (1 + e) ≤
          (1 + e) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + (s * e) ^ 2 * (1 + e) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hss2 (show 0 ≤ 1 + e by positivity))
      exact mul_le_mul hfac hbr_le (by
        have hs2 : 0 ≤ s - 2 := by linarith only [hs]
        positivity) (by norm_num)
    have hnum_le : (1 + e) * ((1 + s * e) ^ 2 + (s * e) ^ 2) + (s * e) ^ 2 * (1 + e) ≤
        (8 / 7) * ((9 / 7) ^ 2 + (2 / 7) ^ 2) + (2 / 7) ^ 2 * (8 / 7) := by
      have ha' : 1 + e ≤ 8 / 7 := by linarith only [he_le]
      have hb' : (1 + s * e) ^ 2 ≤ (9 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [hse_le]) 2
      have hc' : (s * e) ^ 2 ≤ (2 / 7 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hse_le 2
      have hm1 := mul_le_mul ha' (add_le_add hb' hc') (by positivity) (by norm_num)
      have hm2 := mul_le_mul hc' ha' (by positivity) (by norm_num)
      linarith only [hm1, hm2]
    have hstep := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum_ub (show 0 ≤ 1 / (4 * s ^ 2 * g ^ 2 * (1 + e ^ 2)) by positivity))
      hs3_pos.le
    have hval : (1 / 4 : ℝ) * ((8 / 7) * ((9 / 7) ^ 2 + (2 / 7) ^ 2) + (2 / 7) ^ 2 * (8 / 7)) = 178 / 343 := by norm_num
    linarith only [hstep, h1, hnum_le, hval]
  -- 3. Combine upper and lower bounds on (2 / lmax) * silu s = a / lmax
  have hlower : 1 - 1 / s ^ 3 < a / lmax := by
    have hlm_ub : lmax ≤ a + d + b ^ 2 / a := by
      rcases le_or_gt (a + d) lmax with hge | hlt
      · have h1 : lmax - a = b ^ 2 / (lmax - d) := by
          field_simp [(show lmax - d ≠ 0 by linarith only [hge, ha_pos])]; linarith only [hchar]
        have h2 : b ^ 2 / (lmax - d) ≤ b ^ 2 / a :=
          div_le_div_of_nonneg_left (sq_nonneg b) ha_pos (by linarith only [hge])
        linarith only [h1, h2, hd_pos]
      · have hnn : 0 ≤ b ^ 2 / a := by positivity
        linarith only [hlt, hnn]
    have hratio_ub : lmax / a < 1 + 1 / s ^ 3 := by
      have h1 : lmax / a ≤ 1 + d / a + u := by
        rw [div_le_iff₀ ha_pos]
        have : u * a = b ^ 2 / a := by dsimp only [u]; field_simp [ha_pos.ne']
        have : (d / a) * a = d := div_mul_cancel₀ d ha_pos.ne'
        linarith
      have h2 : d / a + u < 1 / s ^ 3 := by
        rw [lt_div_iff₀ hs3_pos]; linarith [hu_ub, hda_ub]
      linarith
    have hlt1 : 1 - 1 / s ^ 3 < 1 / (1 + 1 / s ^ 3) := by
      rw [lt_div_iff₀ (by positivity)]
      have : (1 - 1 / s ^ 3) * (1 + 1 / s ^ 3) = 1 - (1 / s ^ 3) ^ 2 := by ring
      rw [this]; linarith only [sq_pos_of_pos (div_pos one_pos hs3_pos)]
    have hinv : 1 / (1 + 1 / s ^ 3) < a / lmax := by
      rw [show a / lmax = (lmax / a)⁻¹ by field_simp [ha_pos.ne', hlm_pos.ne'], one_div]
      exact (inv_lt_inv₀ (by positivity) (div_pos hlm_pos ha_pos)).mpr hratio_ub
    exact lt_trans hlt1 hinv
  have hupper : a / lmax < 1 - 1 / (5 * s ^ 3) := by
    have hray : a * (1 + 2 * u) ≤ lmax * (1 + u) := by
      have hquad : a * (1 + 2 * u) ≤ lmax * (1 + u) := by
        have hl_ge_d : d < lmax := by
          by_contra hle; push_neg at hle
          have hprod := mul_nonpos_of_nonneg_of_nonpos
            (show 0 ≤ lmax - a by linarith only [hlm_gt_a]) (show lmax - d ≤ 0 by linarith only [hle])
          linarith only [hchar, hprod, sq_pos_of_pos hb_pos]
        have ht_nn : 0 ≤ lmax - a * (1 + 2 * u) / (1 + u) := by
          by_contra hneg; push_neg at hneg
          set t := a * (1 + 2 * u) / (1 + u)
          have hta : t - a = a * u / (1 + u) := by dsimp only [t]; field_simp [(show 1 + u ≠ 0 by positivity)]; ring
          have ht_gt_lm : lmax < t := by linarith only [hneg]
          have h1 : (lmax - a) * (lmax - d) < (t - a) * (t - d) :=
            mul_lt_mul'' (by linarith only [ht_gt_lm]) (by linarith only [ht_gt_lm])
              (by linarith only [hlm_gt_a]) (by linarith only [hl_ge_d])
          have h2 : (t - a) * (t - d) ≤ (t - a) * t :=
            mul_le_mul_of_nonneg_left (by linarith only [hd_pos]) (by linarith only [hlm_gt_a, ht_gt_lm])
          have h3 : (t - a) * t = b ^ 2 * ((1 + 2 * u) / (1 + u) ^ 2) := by
            rw [hta]; dsimp only [t, u]; field_simp [ha_pos.ne', (show 1 + u ≠ 0 by positivity)]
          have h4 : (1 + 2 * u) / (1 + u) ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]
            have hsq : (1 + u) ^ 2 = 1 + 2 * u + u ^ 2 := by ring
            linarith only [hsq, sq_nonneg u]
          have h5 : b ^ 2 * ((1 + 2 * u) / (1 + u) ^ 2) ≤ b ^ 2 := by
            have h := mul_le_mul_of_nonneg_left h4 (sq_nonneg b)
            linarith only [h]
          linarith only [hchar, h1, h2, h3, h5]
        have : a * (1 + 2 * u) / (1 + u) ≤ lmax := by linarith only [ht_nn]
        exact (div_le_iff₀ (by positivity)).mp this
      exact hquad
    have h1 : a / lmax ≤ (1 + u) / (1 + 2 * u) := by
      rw [div_le_div_iff₀ hlm_pos (by positivity)]; linarith only [hray]
    have h2 : (1 + u) / (1 + 2 * u) = 1 - u / (1 + 2 * u) := by
      field_simp [(show 1 + 2 * u ≠ 0 by positivity)]; ring
    have hu_lt : u < 1 / 10 := by
      have hs2 : (4 : ℝ) ≤ s ^ 2 := by
        have h := mul_le_mul hs hs (by norm_num) hs_pos.le
        linarith only [h]
      have hs3_ge : (8 : ℝ) ≤ s ^ 3 := by
        have h := mul_le_mul hs2 hs (by norm_num) (sq_nonneg s)
        linarith only [h, show s ^ 2 * s = s ^ 3 by ring]
      have : u * 8 ≤ 162 / 343 := le_trans (mul_le_mul_of_nonneg_left hs3_ge hu_pos.le) hu_ub
      linarith only [this]
    have h3 : 1 / (5 * s ^ 3) < u / (1 + 2 * u) := by
      have hA : (5 / 6 : ℝ) * u < u / (1 + 2 * u) := by
        rw [lt_div_iff₀ (by positivity)]
        have h := mul_lt_mul_of_pos_right (show (5 / 6 : ℝ) * (1 + 2 * u) < 1 by linarith only [hu_lt]) hu_pos
        linarith only [h]
      have hB : 1 / (5 * s ^ 3) < (5 / 6 : ℝ) * (49 / (200 * s ^ 3)) := by
        rw [show (5 / 6 : ℝ) * (49 / (200 * s ^ 3)) = 49 / (240 * s ^ 3) by ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith only [hs3_pos]
      linarith only [hA, hB, hu_lb]
    linarith only [h1, h2, h3]
  exact ⟨hd_pos, by rwa [hratio_eq], by rwa [hratio_eq]⟩

/-! ### 2. Degree-9 `exp (-s)` Enclosure Around `s = 3` & Negative-`siluDeriv2` Helper -/

/-- Degree-9 Taylor polynomial lower bound for `exp d` (`d ≥ 0`). -/
noncomputable def expPoly9Lo (d : ℝ) : ℝ :=
  1 + d + d ^ 2 / 2 + d ^ 3 / 6 + d ^ 4 / 24 + d ^ 5 / 120 +
    d ^ 6 / 720 + d ^ 7 / 5040 + d ^ 8 / 40320

/-- Degree-9 Taylor upper bound for `exp d` (`0 ≤ d ≤ 1`). -/
noncomputable def expPoly9Hi (d : ℝ) : ℝ :=
  expPoly9Lo d + d ^ 9 * (10 / 3265920)

lemma exp_neg_Icc_bounds_s3 {s sLo sHi : ℝ} (hlo : sLo ≤ s) (hhi : s ≤ sHi)
    (h1 : 3 ≤ sLo) (h2 : sHi ≤ 7 / 2) :
    let dLo := sLo - 3
    let dHi := sHi - 3
    (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi dHi) ≤ Real.exp (-s) ∧
    Real.exp (-s) ≤ (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo dLo) := by
  intro dLo dHi
  have hdLo_nn : 0 ≤ dLo := by dsimp only [dLo]; linarith
  have hdHi_nn : 0 ≤ dHi := by dsimp only [dHi]; linarith
  have hdHi_le1 : dHi ≤ 1 := by dsimp only [dHi]; linarith
  have hsum_lo : expPoly9Lo dLo ≤ Real.exp dLo := by
    have h := Real.sum_le_exp_of_nonneg hdLo_nn 9
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at h
    unfold expPoly9Lo; norm_num at h; linarith
  have hsum_hi : Real.exp dHi ≤ expPoly9Hi dHi := by
    have hb := Real.exp_bound (x := dHi) (by rw [abs_of_nonneg hdHi_nn]; exact hdHi_le1)
      (n := 9) (by norm_num)
    have hup := (abs_le.mp hb).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_succ, Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul,
      abs_of_nonneg hdHi_nn] at hup
    unfold expPoly9Hi expPoly9Lo; norm_num at hup; linarith
  have hpoly_lo : expPoly9Lo dLo ≤ Real.exp (s - 3) :=
    le_trans hsum_lo (Real.exp_le_exp.mpr (by dsimp only [dLo]; linarith))
  have hpoly_hi : Real.exp (s - 3) ≤ expPoly9Hi dHi :=
    le_trans (Real.exp_le_exp.mpr (by dsimp only [dHi]; linarith)) hsum_hi
  have hsplit : Real.exp (-s) = (Real.exp 1 ^ 3)⁻¹ * (Real.exp (s - 3))⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  have he3_lo : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
  have he3_hi : Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  have hinv_e_lo : 1 / (2.7182818286 : ℝ) ^ 3 ≤ (Real.exp 1 ^ 3)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) he3_hi
  have hinv_e_hi : (Real.exp 1 ^ 3)⁻¹ ≤ 1 / (2.7182818283 : ℝ) ^ 3 := by
    rw [one_div]; exact inv_anti₀ (by positivity) he3_lo
  have hinv_p_lo : 1 / expPoly9Hi dHi ≤ (Real.exp (s - 3))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (Real.exp_pos _) hpoly_hi
  have hinv_p_hi : (Real.exp (s - 3))⁻¹ ≤ 1 / expPoly9Lo dLo := by
    have hpos : 0 < expPoly9Lo dLo := by unfold expPoly9Lo; positivity
    rw [one_div]; exact inv_anti₀ hpos hpoly_lo
  rw [hsplit]
  exact ⟨mul_le_mul hinv_e_lo hinv_p_lo (by unfold expPoly9Hi expPoly9Lo; positivity) (by positivity),
    mul_le_mul hinv_e_hi hinv_p_hi (by positivity) (by positivity)⟩

/-- Negative-`siluDeriv2` companion to `A56.silu_family_enclosure` (for `s ≈ 3.435`). -/
lemma silu_family_enclosure_neg {s sLo sHi emLo emHi gLo gHi : ℝ}
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi) (hsLo_nn : 0 ≤ sLo)
    (hem0 : emLo ≤ Real.exp (-s)) (hem1 : Real.exp (-s) ≤ emHi) (hemLo_nn : 0 ≤ emLo)
    (hgLo : gLo ≤ 1 / (1 + emHi)) (hgHi : 1 / (1 + emLo) ≤ gHi)
    (hgLo_half : 1 / 2 ≤ gLo) (hgHi_le1 : gHi ≤ 1)
    (h1sg_np : 1 - sLo * gLo ≤ 0) (hsdd_np : 2 + sLo * (1 - 2 * gLo) ≤ 0) :
    let gmLo := 1 - gHi
    let gmHi := 1 - gLo
    gLo ≤ sigmoid s ∧ sigmoid s ≤ gHi ∧
    sLo * gLo ≤ silu s ∧ silu s ≤ sHi * gHi ∧
    -(sHi * gmHi) ≤ silu (-s) ∧ silu (-s) ≤ -(sLo * gmLo) ∧
    gLo * (1 + sLo * gmLo) ≤ siluDeriv s ∧ siluDeriv s ≤ gHi * (1 + sHi * gmHi) ∧
    gmHi * (1 - sHi * gHi) ≤ siluDeriv (-s) ∧ siluDeriv (-s) ≤ gmLo * (1 - sLo * gLo) ∧
    gHi * gmHi * (2 + sHi * (1 - 2 * gHi)) ≤ siluDeriv2 s ∧
    siluDeriv2 s ≤ gLo * gmLo * (2 + sLo * (1 - 2 * gLo)) := by
  intro gmLo gmHi
  have hgLo_nn : 0 ≤ gLo := by linarith
  have hg_lo : gLo ≤ sigmoid s :=
    le_trans hgLo (by unfold sigmoid; rw [one_div]; exact inv_anti₀ (by linarith [Real.exp_pos (-s)]) (by linarith))
  have hg_hi : sigmoid s ≤ gHi :=
    le_trans (by unfold sigmoid; rw [one_div]; exact inv_anti₀ (by linarith [hemLo_nn]) (by linarith)) hgHi
  have h1s : 1 - sigmoid s = sigmoid (-s) := by linarith [sigmoid_add_neg s]
  have h1sm : 1 - sigmoid (-s) = sigmoid s := by linarith [sigmoid_add_neg s]
  have hgm_lo : gmLo ≤ sigmoid (-s) := by dsimp only [gmLo]; linarith
  have hgm_hi : sigmoid (-s) ≤ gmHi := by dsimp only [gmHi]; linarith
  have hgmLo_nn : 0 ≤ gmLo := by dsimp only [gmLo]; linarith
  have hgmHi_nn : 0 ≤ gmHi := by dsimp only [gmHi]; linarith
  have hsp_lo : sLo * gLo ≤ silu s := mul_le_mul hs0 hg_lo hgLo_nn (by linarith)
  have hsp_hi : silu s ≤ sHi * gHi := mul_le_mul hs1 hg_hi (sigmoid_pos' s).le (by linarith)
  have hsm_lo : -(sHi * gmHi) ≤ silu (-s) := by
    have : s * sigmoid (-s) ≤ sHi * gmHi := mul_le_mul hs1 hgm_hi (sigmoid_pos' (-s)).le (by linarith)
    unfold silu; linarith
  have hsm_hi : silu (-s) ≤ -(sLo * gmLo) := by
    have : sLo * gmLo ≤ s * sigmoid (-s) := mul_le_mul hs0 hgm_lo hgmLo_nn (by linarith)
    unfold silu; linarith
  have hsd_rew : siluDeriv s = sigmoid s * (1 + s * sigmoid (-s)) := by unfold siluDeriv; rw [h1s]
  have hsdm_rew : siluDeriv (-s) = sigmoid (-s) * (1 - s * sigmoid s) := by unfold siluDeriv; rw [h1sm]; ring
  have hsdd_rew : siluDeriv2 s = sigmoid s * sigmoid (-s) * (2 + s * (1 - 2 * sigmoid s)) := by unfold siluDeriv2; rw [h1s]
  have hsdp_lo : gLo * (1 + sLo * gmLo) ≤ siluDeriv s := by
    rw [hsd_rew]; exact mul_le_mul hg_lo (by linarith [mul_le_mul hs0 hgm_lo hgmLo_nn (by linarith)])
      (by positivity) (sigmoid_pos' s).le
  have hsdp_hi : siluDeriv s ≤ gHi * (1 + sHi * gmHi) := by
    rw [hsd_rew]; exact mul_le_mul hg_hi (by linarith [mul_le_mul hs1 hgm_hi (sigmoid_pos' (-s)).le (by linarith)])
      (by linarith [mul_nonneg (show 0 ≤ s by linarith) (sigmoid_pos' (-s)).le]) (by linarith)
  have hsdm_lo : gmHi * (1 - sHi * gHi) ≤ siluDeriv (-s) := by
    rw [hsdm_rew]
    have h1 : 1 - sHi * gHi ≤ 1 - s * sigmoid s := by linarith [show s * sigmoid s ≤ sHi * gHi from hsp_hi]
    have h2 : 1 - s * sigmoid s ≤ 0 := by linarith [show sLo * gLo ≤ s * sigmoid s from hsp_lo, h1sg_np]
    exact le_trans (mul_le_mul_of_nonpos_right hgm_hi (by linarith))
      (mul_le_mul_of_nonneg_left h1 (sigmoid_pos' (-s)).le)
  have hsdm_hi : siluDeriv (-s) ≤ gmLo * (1 - sLo * gLo) := by
    rw [hsdm_rew]
    have h1 : 1 - s * sigmoid s ≤ 1 - sLo * gLo := by linarith [show sLo * gLo ≤ s * sigmoid s from hsp_lo]
    exact le_trans (mul_le_mul_of_nonneg_left h1 (sigmoid_pos' (-s)).le)
      (mul_le_mul_of_nonpos_right hgm_lo h1sg_np)
  have hprod_lo : gLo * gmLo ≤ sigmoid s * sigmoid (-s) :=
    mul_le_mul hg_lo hgm_lo hgmLo_nn (sigmoid_pos' s).le
  have hprod_hi : sigmoid s * sigmoid (-s) ≤ gHi * gmHi :=
    mul_le_mul hg_hi hgm_hi (sigmoid_pos' (-s)).le (by linarith)
  have hfac_lo : 2 + sHi * (1 - 2 * gHi) ≤ 2 + s * (1 - 2 * sigmoid s) := by
    have hA : sHi * (1 - 2 * gHi) ≤ s * (1 - 2 * gHi) := mul_le_mul_of_nonpos_right hs1 (by linarith)
    have hB : s * (1 - 2 * gHi) ≤ s * (1 - 2 * sigmoid s) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hfac_hi : 2 + s * (1 - 2 * sigmoid s) ≤ 2 + sLo * (1 - 2 * gLo) := by
    have hA : s * (1 - 2 * sigmoid s) ≤ s * (1 - 2 * gLo) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hB : s * (1 - 2 * gLo) ≤ sLo * (1 - 2 * gLo) := mul_le_mul_of_nonpos_right hs0 (by linarith)
    linarith
  have hfac_np : 2 + s * (1 - 2 * sigmoid s) ≤ 0 := le_trans hfac_hi hsdd_np
  have hsdd_lo : gHi * gmHi * (2 + sHi * (1 - 2 * gHi)) ≤ siluDeriv2 s := by
    rw [hsdd_rew]
    have h1 : sigmoid s * sigmoid (-s) * (2 + sHi * (1 - 2 * gHi)) ≤
        sigmoid s * sigmoid (-s) * (2 + s * (1 - 2 * sigmoid s)) :=
      mul_le_mul_of_nonneg_left hfac_lo (mul_nonneg (sigmoid_pos' s).le (sigmoid_pos' (-s)).le)
    have h2 : gHi * gmHi * (2 + sHi * (1 - 2 * gHi)) ≤
        sigmoid s * sigmoid (-s) * (2 + sHi * (1 - 2 * gHi)) :=
      mul_le_mul_of_nonpos_right hprod_hi (by linarith)
    exact le_trans h2 h1
  have hsdd_hi : siluDeriv2 s ≤ gLo * gmLo * (2 + sLo * (1 - 2 * gLo)) := by
    rw [hsdd_rew]
    have h1 : sigmoid s * sigmoid (-s) * (2 + s * (1 - 2 * sigmoid s)) ≤
        sigmoid s * sigmoid (-s) * (2 + sLo * (1 - 2 * gLo)) :=
      mul_le_mul_of_nonneg_left hfac_hi (mul_nonneg (sigmoid_pos' s).le (sigmoid_pos' (-s)).le)
    have h2 : sigmoid s * sigmoid (-s) * (2 + sLo * (1 - 2 * gLo)) ≤
        gLo * gmLo * (2 + sLo * (1 - 2 * gLo)) :=
      mul_le_mul_of_nonpos_right hprod_lo hsdd_np
    exact le_trans h1 h2
  exact ⟨hg_lo, hg_hi, hsp_lo, hsp_hi, hsm_lo, hsm_hi, hsdp_lo, hsdp_hi,
    hsdm_lo, hsdm_hi, hsdd_lo, hsdd_hi⟩

/-- Universal sign-safe interval bounds for `a * b` when `0 ≤ bLo ≤ b ≤ bHi`. -/
private lemma mul_Icc_bounds_a59 {a aLo aHi b bLo bHi : ℝ}
    (ha0 : aLo ≤ a) (ha1 : a ≤ aHi) (hbLo_nn : 0 ≤ bLo) (hb0 : bLo ≤ b) (hb1 : b ≤ bHi) :
    min (aLo * bLo) (aLo * bHi) ≤ a * b ∧ a * b ≤ max (aHi * bLo) (aHi * bHi) := by
  have hb_nn : 0 ≤ b := le_trans hbLo_nn hb0
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ha0 hb_nn)
    rcases le_or_gt 0 aLo with h | h
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb0 h)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb1 h.le)
  · refine le_trans (mul_le_mul_of_nonneg_right ha1 hb_nn) ?_
    rcases le_or_gt 0 aHi with h | h
    · exact le_trans (mul_le_mul_of_nonneg_left hb1 h) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hb0 h.le) (le_max_left _ _)

/-- Universal sign-safe interval bounds for `a * b` when `bLo ≤ b ≤ bHi ≤ 0`. -/
private lemma mul_Icc_bounds_neg_a59 {a aLo aHi b bLo bHi : ℝ}
    (ha0 : aLo ≤ a) (ha1 : a ≤ aHi) (hbHi_np : bHi ≤ 0) (hb0 : bLo ≤ b) (hb1 : b ≤ bHi) :
    min (aHi * bLo) (aHi * bHi) ≤ a * b ∧ a * b ≤ max (aLo * bLo) (aLo * bHi) := by
  have := mul_Icc_bounds_a59 (a := -a) (aLo := -aHi) (aHi := -aLo) (b := -b) (bLo := -bHi) (bHi := -bLo)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have heq : (-a) * (-b) = a * b := by ring
  rw [heq] at this
  constructor
  · refine le_trans ?_ this.1
    rw [show (-aHi) * (-bHi) = aHi * bHi by ring, show (-aHi) * (-bLo) = aHi * bLo by ring, min_comm]
  · refine le_trans this.2 ?_
    rw [show (-aLo) * (-bHi) = aLo * bHi by ring, show (-aLo) * (-bLo) = aLo * bLo by ring, max_comm]

/-- Generalized box-wise Jacobian enclosure helper for `condSelGDStep η` when `siluDeriv2 s ≤ 0`. -/
private lemma step_and_jac_bounds_neg {η c s cLo cHi sLo sHi spLo spHi smLo smHi
    sdpLo sdpHi sdmLo sdmHi sddLo sddHi : ℝ}
    (hη_nn : 0 ≤ η)
    (hc0 : cLo ≤ c) (hc1 : c ≤ cHi) (hcLo_nn : 0 ≤ cLo)
    (hs0 : sLo ≤ s) (hs1 : s ≤ sHi)
    (hsp0 : spLo ≤ silu s) (hsp1 : silu s ≤ spHi)
    (hsm0 : smLo ≤ silu (-s)) (hsm1 : silu (-s) ≤ smHi)
    (hsdp0 : sdpLo ≤ siluDeriv s) (hsdp1 : siluDeriv s ≤ sdpHi)
    (hsdm0 : sdmLo ≤ siluDeriv (-s)) (hsdm1 : siluDeriv (-s) ≤ sdmHi)
    (hsdd0 : sddLo ≤ siluDeriv2 s) (hsdd1 : siluDeriv2 s ≤ sddHi)
    (hsdd_even : siluDeriv2 (-s) = siluDeriv2 s)
    (hspLo_nn : 0 ≤ spLo) (hsmHi_np : smHi ≤ 0) (hsdpLo_nn : 0 ≤ sdpLo) (hsdmHi_np : sdmHi ≤ 0)
    (hsddHi_np : sddHi ≤ 0) :
    let c2Lo := cLo ^ 2; let c2Hi := cHi ^ 2
    let p_c := condSelGDStep η (c, s)
    let j00 := 1 - η * condSelHessCC c s
    let j01 := -η * condSelHessCS c s
    let j11 := 1 - η * condSelHessSS c s
    let g1Lo := min ((c2Lo * spLo - 1) * spLo) ((c2Lo * spLo - 1) * spHi) + c2Lo * smHi ^ 2
    let g1Hi := max ((c2Hi * spHi - 1) * spLo) ((c2Hi * spHi - 1) * spHi) + c2Hi * smLo ^ 2
    let gsLo := min ((c2Lo * spLo - 1) * sdpLo) ((c2Lo * spLo - 1) * sdpHi) - c2Hi * smLo * sdmLo
    let gsHi := max ((c2Hi * spHi - 1) * sdpLo) ((c2Hi * spHi - 1) * sdpHi) - c2Lo * smHi * sdmHi
    let h00Lo := min ((3 * c2Lo * spLo - 1) * spLo) ((3 * c2Lo * spLo - 1) * spHi) + 3 * c2Lo * smHi ^ 2
    let h00Hi := max ((3 * c2Hi * spHi - 1) * spLo) ((3 * c2Hi * spHi - 1) * spHi) + 3 * c2Hi * smLo ^ 2
    let h01Lo := min ((2 * c2Lo * spLo - 1) * sdpLo) ((2 * c2Lo * spLo - 1) * sdpHi) - 2 * c2Hi * smLo * sdmLo
    let h01Hi := max ((2 * c2Hi * spHi - 1) * sdpLo) ((2 * c2Hi * spHi - 1) * sdpHi) - 2 * c2Lo * smHi * sdmHi
    let hssLo := c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) +
      min ((c2Hi * spHi - 1) * sddLo) ((c2Hi * spHi - 1) * sddHi) + c2Lo * smHi * sddHi
    let hssHi := c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) +
      max ((c2Lo * spLo - 1) * sddLo) ((c2Lo * spLo - 1) * sddHi) + c2Hi * smLo * sddLo
    (cLo - η * max (cLo * g1Hi) (cHi * g1Hi) ≤ p_c.1 ∧
     p_c.1 ≤ cHi - η * min (cLo * g1Lo) (cHi * g1Lo)) ∧
    (sLo - η * max ((c2Lo / 2) * gsHi) ((c2Hi / 2) * gsHi) ≤ p_c.2 ∧
     p_c.2 ≤ sHi - η * min ((c2Lo / 2) * gsLo) ((c2Hi / 2) * gsLo)) ∧
    (1 - η * h00Hi ≤ j00 ∧ j00 ≤ 1 - η * h00Lo) ∧
    (-η * max (cLo * h01Hi) (cHi * h01Hi) ≤ j01 ∧
     j01 ≤ -η * min (cLo * h01Lo) (cHi * h01Lo)) ∧
    (1 - η * max ((c2Lo / 2) * hssHi) ((c2Hi / 2) * hssHi) ≤ j11 ∧
     j11 ≤ 1 - η * min ((c2Lo / 2) * hssLo) ((c2Hi / 2) * hssLo)) := by
  intro c2Lo c2Hi p_c j00 j01 j11 g1Lo g1Hi gsLo gsHi h00Lo h00Hi h01Lo h01Hi hssLo hssHi
  have hc2_lo : c2Lo ≤ c ^ 2 := pow_le_pow_left₀ hcLo_nn hc0 2
  have hc2_hi : c ^ 2 ≤ c2Hi := pow_le_pow_left₀ (by linarith) hc1 2
  have hc2Lo_nn : 0 ≤ c2Lo := sq_nonneg cLo
  have hc2Hi_nn : 0 ≤ c2Hi := sq_nonneg cHi
  have hsp_nn : 0 ≤ silu s := le_trans hspLo_nn hsp0
  have hsm_np : silu (-s) ≤ 0 := le_trans hsm1 hsmHi_np
  have hsdm_np : siluDeriv (-s) ≤ 0 := le_trans hsdm1 hsdmHi_np
  have hsdd_np : siluDeriv2 s ≤ 0 := le_trans hsdd1 hsddHi_np
  have hsm2_lo : smHi ^ 2 ≤ silu (-s) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -smHi by linarith) (show -smHi ≤ -silu (-s) by linarith) 2; linarith
  have hsm2_hi : silu (-s) ^ 2 ≤ smLo ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -silu (-s) by linarith) (show -silu (-s) ≤ -smLo by linarith) 2; linarith
  have hsdm2_lo : sdmHi ^ 2 ≤ siluDeriv (-s) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -sdmHi by linarith) (show -sdmHi ≤ -siluDeriv (-s) by linarith) 2; linarith
  have hsdm2_hi : siluDeriv (-s) ^ 2 ≤ sdmLo ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ -siluDeriv (-s) by linarith) (show -siluDeriv (-s) ≤ -sdmLo by linarith) 2; linarith
  have hprod_sm_lo : smHi * sdmHi ≤ silu (-s) * siluDeriv (-s) := by
    have := mul_le_mul (show -smHi ≤ -silu (-s) by linarith) (show -sdmHi ≤ -siluDeriv (-s) by linarith)
      (by linarith) (by linarith); linarith
  have hprod_sm_hi : silu (-s) * siluDeriv (-s) ≤ smLo * sdmLo := by
    have := mul_le_mul (show -silu (-s) ≤ -smLo by linarith) (show -siluDeriv (-s) ≤ -sdmLo by linarith)
      (by linarith) (by linarith); linarith
  have hprod_sdd_lo : smHi * sddHi ≤ silu (-s) * siluDeriv2 s := by
    have := mul_le_mul (show -smHi ≤ -silu (-s) by linarith) (show -sddHi ≤ -siluDeriv2 s by linarith)
      (by linarith) (by linarith); linarith
  have hprod_sdd_hi : silu (-s) * siluDeriv2 s ≤ smLo * sddLo := by
    have := mul_le_mul (show -silu (-s) ≤ -smLo by linarith) (show -siluDeriv2 s ≤ -sddLo by linarith)
      (by linarith) (by linarith); linarith
  have hcs_lo : c2Lo * spLo - 1 ≤ c ^ 2 * silu s - 1 := by
    linarith [mul_le_mul hc2_lo hsp0 hspLo_nn (sq_nonneg c)]
  have hcs_hi : c ^ 2 * silu s - 1 ≤ c2Hi * spHi - 1 := by
    linarith [mul_le_mul hc2_hi hsp1 hsp_nn hc2Hi_nn]
  have hmul_c : ∀ {x xLo xHi : ℝ}, xLo ≤ x → x ≤ xHi →
      min (cLo * xLo) (cHi * xLo) ≤ c * x ∧ c * x ≤ max (cLo * xHi) (cHi * xHi) := fun hx0 hx1 => by
    have := mul_Icc_bounds_a59 hx0 hx1 hcLo_nn hc0 hc1
    exact ⟨by simpa only [mul_comm] using this.1, by simpa only [mul_comm] using this.2⟩
  have hmul_c2 : ∀ {x xLo xHi : ℝ}, xLo ≤ x → x ≤ xHi →
      min ((c2Lo / 2) * xLo) ((c2Hi / 2) * xLo) ≤ (c ^ 2 / 2) * x ∧
      (c ^ 2 / 2) * x ≤ max ((c2Lo / 2) * xHi) ((c2Hi / 2) * xHi) := fun hx0 hx1 => by
    have := mul_Icc_bounds_a59 hx0 hx1 (by positivity) (show c2Lo / 2 ≤ c ^ 2 / 2 by linarith)
      (show c ^ 2 / 2 ≤ c2Hi / 2 by linarith)
    exact ⟨by simpa only [mul_comm] using this.1, by simpa only [mul_comm] using this.2⟩
  have hsm_term : c2Lo * smHi ^ 2 ≤ c ^ 2 * silu (-s) ^ 2 ∧ c ^ 2 * silu (-s) ^ 2 ≤ c2Hi * smLo ^ 2 :=
    ⟨mul_le_mul hc2_lo hsm2_lo (sq_nonneg _) (sq_nonneg c),
     mul_le_mul hc2_hi hsm2_hi (sq_nonneg _) hc2Hi_nn⟩
  have hsmsd_term : c2Lo * smHi * sdmHi ≤ c ^ 2 * silu (-s) * siluDeriv (-s) ∧
      c ^ 2 * silu (-s) * siluDeriv (-s) ≤ c2Hi * smLo * sdmLo := by
    constructor <;> rw [mul_assoc, mul_assoc]
    · exact mul_le_mul hc2_lo hprod_sm_lo (mul_nonneg_of_nonpos_of_nonpos hsmHi_np hsdmHi_np) (sq_nonneg c)
    · exact mul_le_mul hc2_hi hprod_sm_hi (mul_nonneg_of_nonpos_of_nonpos hsm_np hsdm_np) hc2Hi_nn
  have hsmsdd_term : c2Lo * smHi * sddHi ≤ c ^ 2 * silu (-s) * siluDeriv2 s ∧
      c ^ 2 * silu (-s) * siluDeriv2 s ≤ c2Hi * smLo * sddLo := by
    constructor <;> rw [mul_assoc, mul_assoc]
    · exact mul_le_mul hc2_lo hprod_sdd_lo (mul_nonneg_of_nonpos_of_nonpos hsmHi_np hsddHi_np) (sq_nonneg c)
    · exact mul_le_mul hc2_hi hprod_sdd_hi (mul_nonneg_of_nonpos_of_nonpos hsm_np hsdd_np) hc2Hi_nn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp only [p_c, condSelGDStep, condSelGradC]
    have hA := mul_Icc_bounds_a59 hcs_lo hcs_hi hspLo_nn hsp0 hsp1
    have hG := hmul_c (show g1Lo ≤ (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) by
        rw [mul_assoc, ← sq]; linarith [hA.1, hsm_term.1])
      (show (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) ≤ g1Hi by
        rw [mul_assoc, ← sq]; linarith [hA.2, hsm_term.2])
    linarith [mul_le_mul_of_nonneg_left hG.2 hη_nn]
  · dsimp only [p_c, condSelGDStep, condSelGradC]
    have hA := mul_Icc_bounds_a59 hcs_lo hcs_hi hspLo_nn hsp0 hsp1
    have hG := hmul_c (show g1Lo ≤ (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) by
        rw [mul_assoc, ← sq]; linarith [hA.1, hsm_term.1])
      (show (c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s) ≤ g1Hi by
        rw [mul_assoc, ← sq]; linarith [hA.2, hsm_term.2])
    linarith [mul_le_mul_of_nonneg_left hG.1 hη_nn]
  · dsimp only [p_c, condSelGDStep, condSelGradS]
    have hA := mul_Icc_bounds_a59 hcs_lo hcs_hi hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c2 (show gsLo ≤ (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) by
        linarith [hA.1, hsmsd_term.2])
      (show (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) ≤ gsHi by
        linarith [hA.2, hsmsd_term.1])
    linarith [mul_le_mul_of_nonneg_left hG.2 hη_nn]
  · dsimp only [p_c, condSelGDStep, condSelGradS]
    have hA := mul_Icc_bounds_a59 hcs_lo hcs_hi hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c2 (show gsLo ≤ (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) by
        linarith [hA.1, hsmsd_term.2])
      (show (c ^ 2 * silu s - 1) * siluDeriv s - c ^ 2 * silu (-s) * siluDeriv (-s) ≤ gsHi by
        linarith [hA.2, hsmsd_term.1])
    linarith [mul_le_mul_of_nonneg_left hG.1 hη_nn]
  · dsimp only [j00, condSelHessCC]
    have h1 : ((c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s)) +
        2 * c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2) =
        (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 := by ring
    rw [h1]
    have hA := mul_Icc_bounds_a59 (show 3 * c2Lo * spLo - 1 ≤ 3 * c ^ 2 * silu s - 1 by linarith)
      (show 3 * c ^ 2 * silu s - 1 ≤ 3 * c2Hi * spHi - 1 by linarith) hspLo_nn hsp0 hsp1
    linarith [mul_le_mul_of_nonneg_left (show (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 ≤ h00Hi by linarith [hA.2, hsm_term.2]) hη_nn]
  · dsimp only [j00, condSelHessCC]
    have h1 : ((c ^ 2 * silu s - 1) * silu s + c ^ 2 * silu (-s) * silu (-s)) +
        2 * c ^ 2 * (silu s ^ 2 + silu (-s) ^ 2) =
        (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 := by ring
    rw [h1]
    have hA := mul_Icc_bounds_a59 (show 3 * c2Lo * spLo - 1 ≤ 3 * c ^ 2 * silu s - 1 by linarith)
      (show 3 * c ^ 2 * silu s - 1 ≤ 3 * c2Hi * spHi - 1 by linarith) hspLo_nn hsp0 hsp1
    linarith [mul_le_mul_of_nonneg_left (show h00Lo ≤ (3 * c ^ 2 * silu s - 1) * silu s + 3 * c ^ 2 * silu (-s) ^ 2 by linarith [hA.1, hsm_term.1]) hη_nn]
  · dsimp only [j01, condSelHessCS]
    have hA := mul_Icc_bounds_a59 (show 2 * c2Lo * spLo - 1 ≤ 2 * c ^ 2 * silu s - 1 by linarith)
      (show 2 * c ^ 2 * silu s - 1 ≤ 2 * c2Hi * spHi - 1 by linarith) hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c (show h01Lo ≤ (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) by linarith [hA.1, hsmsd_term.2])
      (show (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) ≤ h01Hi by linarith [hA.2, hsmsd_term.1])
    linarith [mul_le_mul_of_nonneg_left hG.2 hη_nn]
  · dsimp only [j01, condSelHessCS]
    have hA := mul_Icc_bounds_a59 (show 2 * c2Lo * spLo - 1 ≤ 2 * c ^ 2 * silu s - 1 by linarith)
      (show 2 * c ^ 2 * silu s - 1 ≤ 2 * c2Hi * spHi - 1 by linarith) hsdpLo_nn hsdp0 hsdp1
    have hG := hmul_c (show h01Lo ≤ (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) by linarith [hA.1, hsmsd_term.2])
      (show (2 * c ^ 2 * silu s - 1) * siluDeriv s -
          2 * c ^ 2 * silu (-s) * siluDeriv (-s) ≤ h01Hi by linarith [hA.2, hsmsd_term.1])
    linarith [mul_le_mul_of_nonneg_left hG.1 hη_nn]
  · dsimp only [j11, condSelHessSS]; rw [hsdd_even]
    have hA := mul_Icc_bounds_neg_a59 hcs_lo hcs_hi hsddHi_np hsdd0 hsdd1
    have hsd_sq : c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ∧
        c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ≤ c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) :=
      ⟨mul_le_mul hc2_lo (add_le_add (pow_le_pow_left₀ hsdpLo_nn hsdp0 2) hsdm2_lo) (by positivity) (sq_nonneg c),
       mul_le_mul hc2_hi (add_le_add (pow_le_pow_left₀ (by linarith) hsdp1 2) hsdm2_hi) (by positivity) hc2Hi_nn⟩
    have hG := hmul_c2 (show hssLo ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s by
        linarith [hsd_sq.1, hA.1, hsmsdd_term.1])
      (show c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s ≤ hssHi by
        linarith [hsd_sq.2, hA.2, hsmsdd_term.2])
    linarith [mul_le_mul_of_nonneg_left hG.2 hη_nn]
  · dsimp only [j11, condSelHessSS]; rw [hsdd_even]
    have hA := mul_Icc_bounds_neg_a59 hcs_lo hcs_hi hsddHi_np hsdd0 hsdd1
    have hsd_sq : c2Lo * (sdpLo ^ 2 + sdmHi ^ 2) ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ∧
        c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) ≤ c2Hi * (sdpHi ^ 2 + sdmLo ^ 2) :=
      ⟨mul_le_mul hc2_lo (add_le_add (pow_le_pow_left₀ hsdpLo_nn hsdp0 2) hsdm2_lo) (by positivity) (sq_nonneg c),
       mul_le_mul hc2_hi (add_le_add (pow_le_pow_left₀ (by linarith) hsdp1 2) hsdm2_hi) (by positivity) hc2Hi_nn⟩
    have hG := hmul_c2 (show hssLo ≤ c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s by
        linarith [hsd_sq.1, hA.1, hsmsdd_term.1])
      (show c ^ 2 * (siluDeriv s ^ 2 + siluDeriv (-s) ^ 2) +
          (c ^ 2 * silu s - 1) * siluDeriv2 s + c ^ 2 * silu (-s) * siluDeriv2 s ≤ hssHi by
        linarith [hsd_sq.2, hA.2, hsmsdd_term.2])
    linarith [mul_le_mul_of_nonneg_left hG.1 hη_nn]

/-! ### 3. Exact `P`-Chart Contraction & Both-Sub-`1` Period-2 EoS Limit Cycle (`η = 3/10`) -/

/-- Forward similarity chart `P : (c, s) ↦ (c + (4/3) * s, (3/10) * s)`. -/
noncomputable def toU (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + (4 / 3 : ℝ) * p.2, (3 / 10 : ℝ) * p.2)

/-- Inverse similarity chart `P⁻¹ : (u, v) ↦ (u - (40/9) * v, (10/3) * v)`. -/
noncomputable def fromU (u : ℝ × ℝ) : ℝ × ℝ := (u.1 - (40 / 9 : ℝ) * u.2, (10 / 3 : ℝ) * u.2)

lemma toU_fromU (u : ℝ × ℝ) : toU (fromU u) = u := by
  dsimp only [toU, fromU]; ext <;> ring

lemma fromU_toU (p : ℝ × ℝ) : fromU (toU p) = p := by
  dsimp only [toU, fromU]; ext <;> ring

set_option maxHeartbeats 1200000 in
private lemma b0_jac_and_step_bounds_a59 {p : ℝ × ℝ}
    (hu : toU p ∈ Metric.closedBall (toU (524222572 / 1000000000, 3435343679 / 1000000000)) (1 / 200000)) :
    let T := condSelGDStep (3 / 10)
    let p1 := T p
    let a0 := 1 - (3 / 10 : ℝ) * condSelHessCC p.1 p.2
    let b0 := -(3 / 10 : ℝ) * condSelHessCS p.1 p.2
    let d0 := 1 - (3 / 10 : ℝ) * condSelHessSS p.1 p.2
    let a1 := 1 - (3 / 10 : ℝ) * condSelHessCC p1.1 p1.2
    let b1 := -(3 / 10 : ℝ) * condSelHessCS p1.1 p1.2
    let d1 := 1 - (3 / 10 : ℝ) * condSelHessSS p1.1 p1.2
    let j00 := a1 * a0 + b1 * b0
    let j01 := a1 * b0 + b1 * d0
    let j10 := b1 * a0 + d1 * b0
    let j11 := b1 * b0 + d1 * d0
    let m00 := j00 + (4 / 3 : ℝ) * j10
    let m01 := -(40 / 9 : ℝ) * m00 + (10 / 3 : ℝ) * (j01 + (4 / 3 : ℝ) * j11)
    let m10 := (3 / 10 : ℝ) * j10
    let m11 := -(4 / 3 : ℝ) * j10 + j11
    ((1179439537 / 2250000000 : ℝ) ≤ p.1 ∧ p.1 ≤ (1179562037 / 2250000000 : ℝ) ∧
     (10305981037 / 3000000000 : ℝ) ≤ p.2 ∧ p.2 ≤ (10306081037 / 3000000000 : ℝ)) ∧
    ((56834179 / 100000000 : ℝ) ≤ p1.1 ∧ p1.1 ≤ (11370121 / 20000000 : ℝ) ∧
     (68783729 / 20000000 : ℝ) ≤ p1.2 ∧ p1.2 ≤ (85980737 / 25000000 : ℝ)) ∧
    |m00| + |m01| ≤ 99 / 100 ∧
    |m10| + |m11| ≤ 99 / 100 := by
  intro T p1 a0 b0 d0 a1 b1 d1 j00 j01 j10 j11 m00 m01 m10 m11

  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hu
  dsimp only [toU] at hu
  have hdu := abs_le.mp hu.1
  have hdv := abs_le.mp hu.2
  have hs0_lo : (10305981037 / 3000000000 : ℝ) ≤ p.2 := by linarith
  have hs0_hi : p.2 ≤ (10306081037 / 3000000000 : ℝ) := by linarith
  have hc0_lo : (1179439537 / 2250000000 : ℝ) ≤ p.1 := by linarith
  have hc0_hi : p.1 ≤ (1179562037 / 2250000000 : ℝ) := by linarith
  have hem0 := exp_neg_Icc_bounds_s3 hs0_lo hs0_hi (by norm_num) (by norm_num)
  dsimp only at hem0
  have hsil0 := silu_family_enclosure_neg hs0_lo hs0_hi (by norm_num)
    (emLo := (161069 / 5000000 : ℝ)) (emHi := (201343 / 6250000 : ℝ))
    (by linarith [hem0.1, show (161069 / 5000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi ((10306081037 / 3000000000 : ℝ) - 3)) by unfold expPoly9Hi expPoly9Lo; norm_num])
    (by linarith [hem0.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo ((10305981037 / 3000000000 : ℝ) - 3)) ≤ (201343 / 6250000 : ℝ) by unfold expPoly9Lo; norm_num])
    (by norm_num)
    (gLo := (24219763 / 25000000 : ℝ)) (gHi := (19375831 / 20000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsil0
  have hstep0 := step_and_jac_bounds_neg (η := 3 / 10) (by norm_num)
    hc0_lo hc0_hi (by norm_num) hs0_lo hs0_hi
    hsil0.2.2.1 hsil0.2.2.2.1
    hsil0.2.2.2.2.1 hsil0.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.2.2.2.2
    (siluDeriv2_neg p.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp1_c0 : (56834179 / 100000000 : ℝ) ≤ p1.1 := le_trans (by norm_num) hstep0.1.1
  have hp1_c1 : p1.1 ≤ (11370121 / 20000000 : ℝ) := le_trans hstep0.1.2 (by norm_num)
  have hp1_s0 : (68783729 / 20000000 : ℝ) ≤ p1.2 := le_trans (by norm_num) hstep0.2.1.1
  have hp1_s1 : p1.2 ≤ (85980737 / 25000000 : ℝ) := le_trans hstep0.2.1.2 (by norm_num)
  have ha0_lo : (-74423347 / 100000000 : ℝ) ≤ a0 := le_trans (by norm_num) hstep0.2.2.1.1
  have ha0_hi : a0 ≤ (-74361533 / 100000000 : ℝ) := le_trans hstep0.2.2.1.2 (by norm_num)
  have hb0_lo : (-6962457 / 50000000 : ℝ) ≤ b0 := le_trans (by norm_num) hstep0.2.2.2.1.1
  have hb0_hi : b0 ≤ (-1739579 / 12500000 : ℝ) := le_trans hstep0.2.2.2.1.2 (by norm_num)
  have hd0_lo : (49336423 / 50000000 : ℝ) ≤ d0 := le_trans (by norm_num) hstep0.2.2.2.2.1
  have hd0_hi : d0 ≤ (98673441 / 100000000 : ℝ) := le_trans hstep0.2.2.2.2.2 (by norm_num)
  have hem1 := exp_neg_Icc_bounds_s3 hp1_s0 hp1_s1 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hsil1 := silu_family_enclosure_neg hp1_s0 hp1_s1 (by norm_num)
    (emLo := (160447 / 5000000 : ℝ)) (emHi := (3209079 / 100000000 : ℝ))
    (by linarith [hem1.1, show (160447 / 5000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi ((85980737 / 25000000 : ℝ) - 3)) by unfold expPoly9Hi expPoly9Lo; norm_num])
    (by linarith [hem1.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo ((68783729 / 20000000 : ℝ) - 3)) ≤ (3209079 / 100000000 : ℝ) by unfold expPoly9Lo; norm_num])
    (by norm_num)
    (gLo := (968907 / 1000000 : ℝ)) (gHi := (6055677 / 6250000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsil1
  have hstep1 := step_and_jac_bounds_neg (η := 3 / 10) (by norm_num)
    hp1_c0 hp1_c1 (by norm_num) hp1_s0 hp1_s1
    hsil1.2.2.1 hsil1.2.2.2.1
    hsil1.2.2.2.2.1 hsil1.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.2.2.2.2
    (siluDeriv2_neg p1.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ha1_lo : (-15420261 / 12500000 : ℝ) ≤ a1 := le_trans (by norm_num) hstep1.2.2.1.1
  have ha1_hi : a1 ≤ (-7697979 / 6250000 : ℝ) := le_trans hstep1.2.2.1.2 (by norm_num)
  have hb1_lo : (-21023399 / 100000000 : ℝ) ≤ b1 := le_trans (by norm_num) hstep1.2.2.2.1.1
  have hb1_hi : b1 ≤ (-20993819 / 100000000 : ℝ) := le_trans hstep1.2.2.2.1.2 (by norm_num)
  have hd1_lo : (98196877 / 100000000 : ℝ) ≤ d1 := le_trans (by norm_num) hstep1.2.2.2.2.1
  have hd1_hi : d1 ≤ (9819911 / 10000000 : ℝ) := le_trans hstep1.2.2.2.2.2 (by norm_num)
  -- Exact interval products (all signs known: a0, b0, a1, b1 < 0; d0, d1 > 0)
  have hmul_nn : ∀ {x y xL xH yL yH : ℝ}, xH ≤ 0 → yH ≤ 0 → xL ≤ x → x ≤ xH → yL ≤ y → y ≤ yH →
      xH * yH ≤ x * y ∧ x * y ≤ xL * yL := by
    intro x y xL xH yL yH hxH hyH hx0 hx1 hy0 hy1
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul (show -xH ≤ -x by linarith only [hx1]) (show -yH ≤ -y by linarith only [hy1])
        (by linarith only [hyH]) (by linarith only [hx1, hxH])
      simpa only [neg_mul_neg] using h
    · have h := mul_le_mul (show -x ≤ -xL by linarith only [hx0]) (show -y ≤ -yL by linarith only [hy0])
        (by linarith only [hy1, hyH]) (by linarith only [hx0, hx1, hxH])
      simpa only [neg_mul_neg] using h
  have hmul_np : ∀ {x y xL xH yL yH : ℝ}, xH ≤ 0 → 0 ≤ yL → xL ≤ x → x ≤ xH → yL ≤ y → y ≤ yH →
      xL * yH ≤ x * y ∧ x * y ≤ xH * yL := by
    intro x y xL xH yL yH hxH hyL hx0 hx1 hy0 hy1
    refine ⟨?_, ?_⟩
    · have h := mul_le_mul (show -x ≤ -xL by linarith only [hx0]) hy1
        (by linarith only [hyL, hy0]) (by linarith only [hx0, hx1, hxH])
      simpa only [neg_mul, neg_le_neg_iff] using h
    · have h := mul_le_mul (show -xH ≤ -x by linarith only [hx1]) hy0
        hyL (by linarith only [hx1, hxH])
      simpa only [neg_mul, neg_le_neg_iff] using h
  have ha1a0 := hmul_nn (by norm_num) (by norm_num) ha1_lo ha1_hi ha0_lo ha0_hi
  have hb1b0 := hmul_nn (by norm_num) (by norm_num) hb1_lo hb1_hi hb0_lo hb0_hi
  have ha1b0 := hmul_nn (by norm_num) (by norm_num) ha1_lo ha1_hi hb0_lo hb0_hi
  have hb1d0 := hmul_np (by norm_num) (by norm_num) hb1_lo hb1_hi hd0_lo hd0_hi
  have hb1a0 := hmul_nn (by norm_num) (by norm_num) hb1_lo hb1_hi ha0_lo ha0_hi
  have hd1b0 := hmul_np (by norm_num) (by norm_num) hb0_lo hb0_hi hd1_lo hd1_hi
  have hd1d0 := mul_le_mul hd1_lo hd0_lo (by norm_num) (by linarith only [hd1_lo])
  have hd1d0_hi := mul_le_mul hd1_hi hd0_hi (by linarith only [hd0_lo]) (by norm_num)
  have hj00_lo : (945109 / 1000000 : ℝ) ≤ j00 := by dsimp only [j00]; linarith only [ha1a0.1, hb1b0.1]
  have hj00_hi : j00 ≤ (947377 / 1000000 : ℝ) := by dsimp only [j00]; linarith only [ha1a0.2, hb1b0.2]
  have hj01_lo : (-18019 / 500000 : ℝ) ≤ j01 := by dsimp only [j01]; linarith only [ha1b0.1, hb1d0.1]
  have hj01_hi : j01 ≤ (-35371 / 1000000 : ℝ) := by dsimp only [j01]; linarith only [ha1b0.2, hb1d0.2]
  have hj10_lo : (19371 / 1000000 : ℝ) ≤ j10 := by
    dsimp only [j10]; rw [mul_comm d1 b0]; linarith only [hb1a0.1, hd1b0.1]
  have hj10_hi : j10 ≤ (19807 / 1000000 : ℝ) := by
    dsimp only [j10]; rw [mul_comm d1 b0]; linarith only [hb1a0.2, hd1b0.2]
  have hj11_lo : (124769 / 125000 : ℝ) ≤ j11 := by dsimp only [j11]; linarith only [hb1b0.1, hd1d0]
  have hj11_hi : j11 ≤ (6239 / 6250 : ℝ) := by dsimp only [j11]; linarith only [hb1b0.2, hd1d0_hi]
  have hm00_abs : |m00| ≤ (2921359 / 3000000 : ℝ) := by
    dsimp only [m00]; exact abs_le.mpr ⟨by linarith only [hj00_lo, hj10_lo], by linarith only [hj00_hi, hj10_hi]⟩
  have hm01_abs : |m01| ≤ (15977 / 1350000 : ℝ) := by
    dsimp only [m01, m00]
    exact abs_le.mpr ⟨by linarith only [hj00_hi, hj01_lo, hj10_hi, hj11_lo],
      by linarith only [hj00_lo, hj01_hi, hj10_lo, hj11_hi]⟩
  have hm10_abs : |m10| ≤ (59421 / 10000000 : ℝ) := by
    dsimp only [m10]; exact abs_le.mpr ⟨by linarith only [hj10_lo], by linarith only [hj10_hi]⟩
  have hm11_abs : |m11| ≤ (243103 / 250000 : ℝ) := by
    dsimp only [m11]; exact abs_le.mpr ⟨by linarith only [hj10_hi, hj11_lo], by linarith only [hj10_lo, hj11_hi]⟩
  exact ⟨⟨hc0_lo, hc0_hi, hs0_lo, hs0_hi⟩, ⟨hp1_c0, hp1_c1, hp1_s0, hp1_s1⟩,
    by linarith only [hm00_abs, hm01_abs], by linarith only [hm10_abs, hm11_abs]⟩

set_option maxHeartbeats 1200000 in
private lemma center_disp_le_a59 :
    let T := condSelGDStep (3 / 10)
    let pc : ℝ × ℝ := (524222572 / 1000000000, 3435343679 / 1000000000)
    dist (toU (T^[2] pc)) (toU pc) ≤ 5 / 100000000 := by
  intro T pc
  have hpc_c : pc.1 = 524222572 / 1000000000 := rfl
  have hpc_s : pc.2 = 3435343679 / 1000000000 := rfl
  have hem0 := exp_neg_Icc_bounds_s3 (s := pc.2) (sLo := pc.2) (sHi := pc.2) le_rfl le_rfl
    (by norm_num [hpc_s]) (by norm_num [hpc_s])
  dsimp only at hem0
  have hsil0 := silu_family_enclosure_neg (s := pc.2) (sLo := pc.2) (sHi := pc.2) le_rfl le_rfl
    (by norm_num [hpc_s])
    (emLo := (3221433693 / 100000000000 : ℝ)) (emHi := (1610716849 / 50000000000 : ℝ))
    (by linarith [hem0.1, show (3221433693 / 100000000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi (pc.2 - 3)) by unfold expPoly9Hi expPoly9Lo; rw [hpc_s]; norm_num])
    (by linarith [hem0.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo (pc.2 - 3)) ≤ (1610716849 / 50000000000 : ℝ) by unfold expPoly9Lo; rw [hpc_s]; norm_num])
    (by norm_num)
    (gLo := (968791039 / 1000000000 : ℝ)) (gHi := (48439551953 / 50000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [hpc_s]) (by norm_num [hpc_s])
  dsimp only at hsil0
  have hstep0 := step_and_jac_bounds_neg (η := 3 / 10) (by norm_num)
    (le_of_eq hpc_c.symm) (le_of_eq hpc_c) (by norm_num) le_rfl le_rfl
    hsil0.2.2.1 hsil0.2.2.2.1
    hsil0.2.2.2.2.1 hsil0.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.2.2.1
    hsil0.2.2.2.2.2.2.2.2.2.2.1 hsil0.2.2.2.2.2.2.2.2.2.2.2
    (siluDeriv2_neg pc.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let p1 := T pc
  have hp1_c0 : (56842391791 / 100000000000 : ℝ) ≤ p1.1 := le_trans (by dsimp only [pc]; norm_num) hstep0.1.1
  have hp1_c1 : p1.1 ≤ (14210597949 / 25000000000 : ℝ) := le_trans hstep0.1.2 (by dsimp only [pc]; norm_num)
  have hp1_s0 : (68784159223 / 20000000000 : ℝ) ≤ p1.2 := le_trans (by dsimp only [pc]; norm_num) hstep0.2.1.1
  have hp1_s1 : p1.2 ≤ (85980199029 / 25000000000 : ℝ) := le_trans hstep0.2.1.2 (by dsimp only [pc]; norm_num)
  have hem1 := exp_neg_Icc_bounds_s3 hp1_s0 hp1_s1 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hsil1 := silu_family_enclosure_neg hp1_s0 hp1_s1 (by norm_num)
    (emLo := (641801837 / 20000000000 : ℝ)) (emHi := (3209009191 / 100000000000 : ℝ))
    (by linarith [hem1.1, show (641801837 / 20000000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi ((85980199029 / 25000000000 : ℝ) - 3)) by unfold expPoly9Hi expPoly9Lo; norm_num])
    (by linarith [hem1.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo ((68784159223 / 20000000000 : ℝ) - 3)) ≤ (3209009191 / 100000000000 : ℝ) by unfold expPoly9Lo; norm_num])
    (by norm_num)
    (gLo := (60556729 / 62500000 : ℝ)) (gHi := (96890766407 / 100000000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hsil1
  have hstep1 := step_and_jac_bounds_neg (η := 3 / 10) (by norm_num)
    hp1_c0 hp1_c1 (by norm_num) hp1_s0 hp1_s1
    hsil1.2.2.1 hsil1.2.2.2.1
    hsil1.2.2.2.2.1 hsil1.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.2.2.1
    hsil1.2.2.2.2.2.2.2.2.2.2.1 hsil1.2.2.2.2.2.2.2.2.2.2.2
    (siluDeriv2_neg p1.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hp2_c0 : (52422257189 / 100000000000 : ℝ) ≤ (T p1).1 := le_trans (by norm_num) hstep1.1.1
  have hp2_c1 : (T p1).1 ≤ (13105564303 / 25000000000 : ℝ) := le_trans hstep1.1.2 (by norm_num)
  have hp2_s0 : (171767183949 / 50000000000 : ℝ) ≤ (T p1).2 := le_trans (by norm_num) hstep1.2.1.1
  have hp2_s1 : (T p1).2 ≤ (171767183951 / 50000000000 : ℝ) := le_trans hstep1.2.1.2 (by norm_num)
  change dist (toU (T p1)) (toU pc) ≤ 5 / 100000000
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  dsimp only [toU]
  exact ⟨abs_le.mpr ⟨by linarith only [hp2_c0, hp2_s0, hpc_c, hpc_s],
      by linarith only [hp2_c1, hp2_s1, hpc_c, hpc_s]⟩,
    abs_le.mpr ⟨by linarith only [hp2_s0, hpc_s], by linarith only [hp2_s1, hpc_s]⟩⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Existence, Uniqueness & `P`-Norm Exponential Attraction of a True
Both-Sub-`1` Coupled 2D `SwiGLU` Period-2 EoS Limit Cycle (`η = 3/10`, `FULL_TARGET`)**:
By Banach's fixed-point theorem on `Bu = closedBall (toU pc) (1 / 200000)` (`B₀ := fromU '' Bu`):
- There exists a **unique** `p* ∈ B₀` with `T^[2] p* = p*`;
- `p₁ := T p* ≠ p*` (`p*.1 < 11/20 < p₁.1` and `p*.2 < p₁.2`);
- **BOTH points strictly below `η * silu s = 1`**: `(3/10) * silu p*.2 < 1` AND `(3/10) * silu p₁.2 < 1`!;
- **Persistent loss floor**: `1 / 1000 < condSelLoss p*.1 p*.2` and `1 / 1000 < condSelLoss p₁.1 p₁.2`;
- **Strict `P`-norm exponential attraction on ALL of `B₀`**: for every `p ∈ B₀` and every `k : ℕ`,
  `dist (toU (T^[2 * k] p)) (toU p*) ≤ (99 / 100)^k * dist (toU p) (toU p*)`,
  `T^[2 * k] p → p*`, and `T^[2 * k + 1] p → p₁`! -/
theorem condSel_sub1_period2_eos_attractor :
    let T := condSelGDStep (3 / 10)
    let pc : ℝ × ℝ := (524222572 / 1000000000, 3435343679 / 1000000000)
    let Bu : Set (ℝ × ℝ) := Metric.closedBall (toU pc) (1 / 200000)
    let B₀ : Set (ℝ × ℝ) := fromU '' Bu
    ∃ pStar : ℝ × ℝ,
      pStar ∈ B₀ ∧
      T^[2] pStar = pStar ∧
      (∀ q ∈ B₀, T^[2] q = q → q = pStar) ∧
      let p₁ := T pStar
      pStar.1 < 11 / 20 ∧ 11 / 20 < p₁.1 ∧ pStar.2 < p₁.2 ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧ (3 / 10 : ℝ) * silu p₁.2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2 ∧ 1 / 1000 < condSelLoss p₁.1 p₁.2 ∧
      (∀ p ∈ B₀,
        (∀ k : ℕ, dist (toU (T^[2 * k] p)) (toU pStar) ≤ (99 / 100 : ℝ) ^ k * dist (toU p) (toU pStar)) ∧
        Tendsto (fun k => T^[2 * k] p) atTop (nhds pStar) ∧
        Tendsto (fun k => T^[2 * k + 1] p) atTop (nhds p₁)) := by
  intro T pc Bu B₀
  let G : ℝ × ℝ → ℝ × ℝ := fun u => toU (T^[2] (fromU u))
  have hG_lip : ∀ u ∈ Bu, ∀ v ∈ Bu, dist (G u) (G v) ≤ (99 / 100 : ℝ) * dist u v := by
    intro u hu v hv
    let γ : ℝ → ℝ × ℝ := fun t => (v.1 + t * (u.1 - v.1), v.2 + t * (u.2 - v.2))
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Bu := fun t ht => by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hu hv ⊢
      rw [Real.dist_eq, Real.dist_eq] at hu hv ⊢
      have h1 : γ t = ((1 - t) * v.1 + t * u.1, (1 - t) * v.2 + t * u.2) := by
        dsimp only [γ]; ext <;> ring
      rw [h1]; constructor
      · rw [show (1 - t) * v.1 + t * u.1 - (toU pc).1 =
            (1 - t) * (v.1 - (toU pc).1) + t * (u.1 - (toU pc).1) by ring]
        calc |(1 - t) * (v.1 - (toU pc).1) + t * (u.1 - (toU pc).1)|
            ≤ |(1 - t) * (v.1 - (toU pc).1)| + |t * (u.1 - (toU pc).1)| := abs_add_le _ _
          _ = (1 - t) * |v.1 - (toU pc).1| + t * |u.1 - (toU pc).1| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (1 / 200000) + t * (1 / 200000) := by nlinarith [ht.1, ht.2, hv.1, hu.1]
          _ = 1 / 200000 := by ring
      · rw [show (1 - t) * v.2 + t * u.2 - (toU pc).2 =
            (1 - t) * (v.2 - (toU pc).2) + t * (u.2 - (toU pc).2) by ring]
        calc |(1 - t) * (v.2 - (toU pc).2) + t * (u.2 - (toU pc).2)|
            ≤ |(1 - t) * (v.2 - (toU pc).2)| + |t * (u.2 - (toU pc).2)| := abs_add_le _ _
          _ = (1 - t) * |v.2 - (toU pc).2| + t * |u.2 - (toU pc).2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * (1 / 200000) + t * (1 / 200000) := by nlinarith [ht.1, ht.2, hv.2, hu.2]
          _ = 1 / 200000 := by ring
    let P_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ + (4 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((3 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    let Pi_clm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ - (40 / 9 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((10 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have htoU_d : ∀ q, HasFDerivAt toU P_clm q := fun q => by
      have hf : HasFDerivAt (fun x : ℝ × ℝ => x.1 + (4 / 3 : ℝ) * x.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ + (4 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        hasFDerivAt_fst.add (hasFDerivAt_snd.const_mul (4 / 3 : ℝ))
      have hs : HasFDerivAt (fun x : ℝ × ℝ => (3 / 10 : ℝ) * x.2)
          ((3 / 10 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
        hasFDerivAt_snd.const_mul (3 / 10 : ℝ)
      exact hf.prodMk hs
    have hfromU_d : ∀ w, HasFDerivAt fromU Pi_clm w := fun w => by
      have hf : HasFDerivAt (fun x : ℝ × ℝ => x.1 - (40 / 9 : ℝ) * x.2)
          (ContinuousLinearMap.fst ℝ ℝ ℝ - (40 / 9 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
        hasFDerivAt_fst.sub (hasFDerivAt_snd.const_mul (40 / 9 : ℝ))
      have hs : HasFDerivAt (fun x : ℝ × ℝ => (10 / 3 : ℝ) * x.2)
          ((10 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
        hasFDerivAt_snd.const_mul (10 / 3 : ℝ)
      exact hf.prodMk hs
    have hγ_d : ∀ t, HasDerivAt γ (u - v) t := fun t =>
      (((hasDerivAt_id t).mul_const (u.1 - v.1)).const_add v.1).prodMk
        (((hasDerivAt_id t).mul_const (u.2 - v.2)).const_add v.2) |>.congr_deriv (by ext <;> simp)
    have hcoord : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ d1 d2 : ℝ,
          HasDerivAt (fun s => (G (γ s)).1) d1 t ∧
          HasDerivAt (fun s => (G (γ s)).2) d2 t ∧
          |d1| ≤ (99 / 100 : ℝ) * dist u v ∧
          |d2| ≤ (99 / 100 : ℝ) * dist u v := fun t ht => by
      let p := fromU (γ t)
      have h0 := hasFDerivAt_condSelGDStep (3 / 10) p
      have h1 := hasFDerivAt_condSelGDStep (3 / 10) (T p)
      have hG_d := ((htoU_d (T (T p))).comp (γ t)
        ((h1.comp p h0).comp (γ t) (hfromU_d (γ t)))).comp_hasDerivAt t (hγ_d t)
      have hjb := b0_jac_and_step_bounds_a59 (by rw [toU_fromU]; exact hγ_mem t ht)
      set a0 := 1 - (3 / 10 : ℝ) * condSelHessCC p.1 p.2
      set b0 := -(3 / 10 : ℝ) * condSelHessCS p.1 p.2
      set d0 := 1 - (3 / 10 : ℝ) * condSelHessSS p.1 p.2
      set a1 := 1 - (3 / 10 : ℝ) * condSelHessCC (T p).1 (T p).2
      set b1 := -(3 / 10 : ℝ) * condSelHessCS (T p).1 (T p).2
      set d1 := 1 - (3 / 10 : ℝ) * condSelHessSS (T p).1 (T p).2
      let j00 := a1 * a0 + b1 * b0
      let j01 := a1 * b0 + b1 * d0
      let j10 := b1 * a0 + d1 * b0
      let j11 := b1 * b0 + d1 * d0
      let m00 := j00 + (4 / 3 : ℝ) * j10
      let m01 := -(40 / 9 : ℝ) * m00 + (10 / 3 : ℝ) * (j01 + (4 / 3 : ℝ) * j11)
      let m10 := (3 / 10 : ℝ) * j10
      let m11 := -(4 / 3 : ℝ) * j10 + j11
      let D1 := m00 * (u.1 - v.1) + m01 * (u.2 - v.2)
      let D2 := m10 * (u.1 - v.1) + m11 * (u.2 - v.2)
      have hG_eq : HasDerivAt (fun s => G (γ s)) (D1, D2) t :=
        hG_d.congr_deriv (by
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
            Prod.fst_sub, Prod.snd_sub, P_clm, Pi_clm, D1, D2, m00, m01, m10, m11,
            j00, j01, j10, j11, a0, b0, d0, a1, b1, d1]
          ext <;> ring)
      have hdx1 : |u.1 - v.1| ≤ dist u v := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have hdx2 : |u.2 - v.2| ≤ dist u v := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
      refine ⟨D1, D2, hG_eq.fst, hG_eq.snd, ?_, ?_⟩
      · calc |D1| ≤ |m00 * (u.1 - v.1)| + |m01 * (u.2 - v.2)| := abs_add_le _ _
          _ = |m00| * |u.1 - v.1| + |m01| * |u.2 - v.2| := by rw [abs_mul m00 _, abs_mul m01 _]
          _ ≤ |m00| * dist u v + |m01| * dist u v := add_le_add
              (mul_le_mul_of_nonneg_left hdx1 (abs_nonneg m00))
              (mul_le_mul_of_nonneg_left hdx2 (abs_nonneg m01))
          _ = (|m00| + |m01|) * dist u v := by ring
          _ ≤ (99 / 100 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hjb.2.2.1 dist_nonneg
      · calc |D2| ≤ |m10 * (u.1 - v.1)| + |m11 * (u.2 - v.2)| := abs_add_le _ _
          _ = |m10| * |u.1 - v.1| + |m11| * |u.2 - v.2| := by rw [abs_mul m10 _, abs_mul m11 _]
          _ ≤ |m10| * dist u v + |m11| * dist u v := add_le_add
              (mul_le_mul_of_nonneg_left hdx1 (abs_nonneg m10))
              (mul_le_mul_of_nonneg_left hdx2 (abs_nonneg m11))
          _ = (|m10| + |m11|) * dist u v := by ring
          _ ≤ (99 / 100 : ℝ) * dist u v := mul_le_mul_of_nonneg_right hjb.2.2.2 dist_nonneg
    have hmv1 : |(G u).1 - (G v).1| ≤ (99 / 100 : ℝ) * dist u v := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => (G (γ s)).1)
        (f' := fun s => deriv (fun w => (G (γ w)).1) s) (s := Set.Icc 0 1)
        (C := (99 / 100 : ℝ) * dist u v)
        (fun t ht => by obtain ⟨d1, _, hd1, _, _, _⟩ := hcoord t ht; dsimp only; rw [hd1.deriv]; exact hd1.hasDerivWithinAt)
        (fun t ht => by obtain ⟨d1, _, hd1, _, hb1, _⟩ := hcoord t ht; dsimp only; rw [hd1.deriv, Real.norm_eq_abs]; exact hb1)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = v := by ext <;> simp [γ]
      have hγ1 : γ 1 = u := by ext <;> simp [γ]
      simpa [hγ0, hγ1, Real.norm_eq_abs] using h
    have hmv2 : |(G u).2 - (G v).2| ≤ (99 / 100 : ℝ) * dist u v := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => (G (γ s)).2)
        (f' := fun s => deriv (fun w => (G (γ w)).2) s) (s := Set.Icc 0 1)
        (C := (99 / 100 : ℝ) * dist u v)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, _⟩ := hcoord t ht; dsimp only; rw [hd2.deriv]; exact hd2.hasDerivWithinAt)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, hb2⟩ := hcoord t ht; dsimp only; rw [hd2.deriv, Real.norm_eq_abs]; exact hb2)
        (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      have hγ0 : γ 0 = v := by ext <;> simp [γ]
      have hγ1 : γ 1 = u := by ext <;> simp [γ]
      simpa [hγ0, hγ1, Real.norm_eq_abs] using h
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hmv1, hmv2⟩
  have huc_mem : toU pc ∈ Bu := Metric.mem_closedBall_self (by norm_num)
  have hmaps : Set.MapsTo G Bu Bu := fun u hu => by
    rw [Metric.mem_closedBall]
    calc dist (G u) (toU pc) ≤ dist (G u) (G (toU pc)) + dist (G (toU pc)) (toU pc) := dist_triangle _ _ _
      _ ≤ (99 / 100 : ℝ) * dist u (toU pc) + 5 / 100000000 := by
          have hcd : dist (G (toU pc)) (toU pc) ≤ 5 / 100000000 := by
            have hc : G (toU pc) = toU (T^[2] pc) := by dsimp only [G]; rw [fromU_toU]
            rw [hc]; exact center_disp_le_a59
          exact add_le_add (hG_lip u hu (toU pc) huc_mem) hcd
      _ ≤ (99 / 100 : ℝ) * (1 / 200000) + 5 / 100000000 := by
          linarith [Metric.mem_closedBall.mp hu]
      _ ≤ 1 / 200000 := by norm_num
  haveI : CompleteSpace Bu := (Metric.isClosed_closedBall (x := toU pc) (ε := (1 / 200000 : ℝ))).completeSpace_coe
  haveI : Nonempty Bu := ⟨⟨toU pc, huc_mem⟩⟩
  let Gsub : Bu → Bu := fun x => ⟨G x.1, hmaps x.2⟩
  let K : NNReal := ⟨99 / 100, by norm_num⟩
  have hcontr : ContractingWith K Gsub :=
    ⟨by change (99 / 100 : ℝ) < 1; norm_num,
      LipschitzWith.of_dist_le_mul fun x y => by
        change dist (G x.1) (G y.1) ≤ (99 / 100 : ℝ) * dist x.1 y.1
        exact hG_lip x.1 x.2 y.1 y.2⟩
  let uStarSub : Bu := hcontr.fixedPoint Gsub
  have hu_fix : G uStarSub.1 = uStarSub.1 := congr_arg Subtype.val hcontr.fixedPoint_isFixedPt
  let pStar : ℝ × ℝ := fromU uStarSub.1
  have hp_mem : pStar ∈ B₀ := ⟨uStarSub.1, uStarSub.2, rfl⟩
  have hp_fix : T^[2] pStar = pStar := by
    have := congr_arg fromU hu_fix
    simpa [G, fromU_toU, pStar] using this
  have hp_uniq : ∀ q ∈ B₀, T^[2] q = q → q = pStar := fun q hq hfq => by
    obtain ⟨u, hu, rfl⟩ := hq
    have hsub : Gsub ⟨u, hu⟩ = ⟨u, hu⟩ := Subtype.ext (by change toU (T^[2] (fromU u)) = u; rw [hfq, toU_fromU])
    exact congr_arg fromU (congr_arg Subtype.val (hcontr.fixedPoint_unique hsub))
  have hjb := b0_jac_and_step_bounds_a59 (by rw [toU_fromU]; exact uStarSub.2)
  let p₁ := T pStar
  have hem0 := exp_neg_Icc_bounds_s3 hjb.1.2.2.1 hjb.1.2.2.2 (by norm_num) (by norm_num)
  dsimp only at hem0
  have hf0 := silu_family_enclosure_neg hjb.1.2.2.1 hjb.1.2.2.2 (by norm_num)
    (emLo := (161069 / 5000000 : ℝ)) (emHi := (201343 / 6250000 : ℝ))
    (by linarith [hem0.1, show (161069 / 5000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi ((10306081037 / 3000000000 : ℝ) - 3)) by unfold expPoly9Hi expPoly9Lo; norm_num])
    (by linarith [hem0.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo ((10305981037 / 3000000000 : ℝ) - 3)) ≤ (201343 / 6250000 : ℝ) by unfold expPoly9Lo; norm_num])
    (by norm_num)
    (gLo := (24219763 / 25000000 : ℝ)) (gHi := (19375831 / 20000000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hem1 := exp_neg_Icc_bounds_s3 hjb.2.1.2.2.1 hjb.2.1.2.2.2 (by norm_num) (by norm_num)
  dsimp only at hem1
  have hf1 := silu_family_enclosure_neg hjb.2.1.2.2.1 hjb.2.1.2.2.2 (by norm_num)
    (emLo := (160447 / 5000000 : ℝ)) (emHi := (3209079 / 100000000 : ℝ))
    (by linarith [hem1.1, show (160447 / 5000000 : ℝ) ≤ (1 / (2.7182818286 : ℝ) ^ 3) * (1 / expPoly9Hi ((85980737 / 25000000 : ℝ) - 3)) by unfold expPoly9Hi expPoly9Lo; norm_num])
    (by linarith [hem1.2, show (1 / (2.7182818283 : ℝ) ^ 3) * (1 / expPoly9Lo ((68783729 / 20000000 : ℝ) - 3)) ≤ (3209079 / 100000000 : ℝ) by unfold expPoly9Lo; norm_num])
    (by norm_num)
    (gLo := (968907 / 1000000 : ℝ)) (gHi := (6055677 / 6250000 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hf0 hf1
  have hz0_lt1 : (3 / 10 : ℝ) * silu pStar.2 < 1 := by linarith [hf0.2.2.2.1]
  have hz1_lt1 : (3 / 10 : ℝ) * silu p₁.2 < 1 := by linarith [hf1.2.2.2.1]
  have hloss0 : 1 / 1000 < condSelLoss pStar.1 pStar.2 := by
    unfold condSelLoss
    have hc2 := pow_le_pow_left₀ (by linarith only [hjb.1.1] : 0 ≤ pStar.1) hjb.1.2.1 2
    have hpr : pStar.1 ^ 2 * silu pStar.2 ≤ (1179562037 / 2250000000 : ℝ) ^ 2 * (41601851 / 12500000 : ℝ) :=
      mul_le_mul hc2 (by linarith only [hf0.2.2.2.1]) (silu_pos_of_pos (by linarith only [hjb.1.2.2.1])).le (by norm_num)
    have hsq : (1 - (1179562037 / 2250000000 : ℝ) ^ 2 * (41601851 / 12500000 : ℝ)) ^ 2 ≤ (1 - pStar.1 ^ 2 * silu pStar.2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hpr]) 2
    have hsq_eq : (1 - pStar.1 ^ 2 * silu pStar.2) ^ 2 = (pStar.1 ^ 2 * silu pStar.2 - 1) ^ 2 := by ring
    have hnum : (1 / 1000 : ℝ) < (1 / 4 : ℝ) * (1 - (1179562037 / 2250000000 : ℝ) ^ 2 * (41601851 / 12500000 : ℝ)) ^ 2 := by norm_num
    linarith only [hnum, hsq, hsq_eq, sq_nonneg (pStar.1 ^ 2 * silu (-pStar.2))]
  have hloss1 : 1 / 1000 < condSelLoss p₁.1 p₁.2 := by
    unfold condSelLoss
    have hc2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (56834179 / 100000000 : ℝ)) hjb.2.1.1 2
    have hpr : (56834179 / 100000000 : ℝ) ^ 2 * (166612591 / 50000000 : ℝ) ≤ p₁.1 ^ 2 * silu p₁.2 :=
      mul_le_mul hc2 (by linarith only [hf1.2.2.1]) (by norm_num) (sq_nonneg _)
    have hsq : ((56834179 / 100000000 : ℝ) ^ 2 * (166612591 / 50000000 : ℝ) - 1) ^ 2 ≤ (p₁.1 ^ 2 * silu p₁.2 - 1) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hpr]) 2
    have hnum : (1 / 1000 : ℝ) < (1 / 4 : ℝ) * ((56834179 / 100000000 : ℝ) ^ 2 * (166612591 / 50000000 : ℝ) - 1) ^ 2 := by norm_num
    linarith only [hnum, hsq, sq_nonneg (p₁.1 ^ 2 * silu (-p₁.2))]
  have hcontT : Continuous T := by
    have hs : Continuous silu := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_silu' z).continuousAt
    have hsd : Continuous siluDeriv := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_siluDeriv' z).continuousAt
    refine Continuous.prodMk ?_ ?_
    · exact continuous_fst.sub (continuous_const.mul (continuous_fst.mul
        ((((continuous_fst.pow 2).mul (hs.comp continuous_snd)).sub continuous_const).mul
          (hs.comp continuous_snd) |>.add
        (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul (hs.comp continuous_snd.neg)))))
    · exact continuous_snd.sub (continuous_const.mul (((continuous_fst.pow 2).div_const 2).mul
        ((((continuous_fst.pow 2).mul (hs.comp continuous_snd)).sub continuous_const).mul
          (hsd.comp continuous_snd) |>.sub
        (((continuous_fst.pow 2).mul (hs.comp continuous_snd.neg)).mul (hsd.comp continuous_snd.neg)))))
  have hcontFromU : Continuous fromU :=
    (continuous_fst.sub (continuous_const.mul continuous_snd)).prodMk (continuous_const.mul continuous_snd)
  refine ⟨pStar, hp_mem, hp_fix, hp_uniq, by linarith [hjb.1.2.1], by linarith [hjb.2.1.1],
    by linarith [hjb.1.2.2.2, hjb.2.1.2.2.1], hz0_lt1, hz1_lt1, hloss0, hloss1, fun p hp => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hp
  have hiter_eq : ∀ k : ℕ, toU (T^[2 * k] (fromU u)) = G^[k] u := fun k => by
    induction k with
    | zero => simp [toU_fromU]
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply' (f := G)]
      change toU (T^[2] (T^[2 * k] (fromU u))) = toU (T^[2] (fromU (G^[k] u)))
      rw [← ih, fromU_toU]
  have hdist : ∀ k : ℕ, dist (toU (T^[2 * k] (fromU u))) (toU pStar) ≤
      (99 / 100 : ℝ) ^ k * dist (toU (fromU u)) (toU pStar) := fun k => by
    have hpU : toU pStar = uStarSub.1 := toU_fromU uStarSub.1
    rw [hiter_eq k, hpU, toU_fromU]
    induction k with
    | zero => simp
    | succ k ih =>
      have hmem_k : G^[k] u ∈ Bu := by
        clear ih
        induction k with
        | zero => simpa using hu
        | succ m ihm => rw [Function.iterate_succ_apply']; exact hmaps ihm
      calc dist (G^[k + 1] u) uStarSub.1
          = dist (G (G^[k] u)) (G uStarSub.1) := by rw [Function.iterate_succ_apply', hu_fix]
        _ ≤ (99 / 100 : ℝ) * dist (G^[k] u) uStarSub.1 := hG_lip _ hmem_k _ uStarSub.2
        _ ≤ (99 / 100 : ℝ) * ((99 / 100 : ℝ) ^ k * dist u uStarSub.1) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (99 / 100 : ℝ) ^ (k + 1) * dist u uStarSub.1 := by rw [pow_succ']; ring
  have hlim_u : Tendsto (fun k => toU (T^[2 * k] (fromU u))) atTop (nhds (toU pStar)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) hdist ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (by norm_num)).mul_const (dist (toU (fromU u)) (toU pStar))
  have hlim_even : Tendsto (fun k => T^[2 * k] (fromU u)) atTop (nhds pStar) := by
    have h := (hcontFromU.continuousAt.tendsto).comp hlim_u
    simpa only [Function.comp_def, fromU_toU] using h
  have hlim_odd : Tendsto (fun k => T^[2 * k + 1] (fromU u)) atTop (nhds p₁) := by
    have heq : (fun k => T^[2 * k + 1] (fromU u)) = fun k => T (T^[2 * k] (fromU u)) :=
      funext fun k => by rw [show 2 * k + 1 = 1 + 2 * k by omega, Function.iterate_add_apply, Function.iterate_one]
    rw [heq]; exact (hcontT.continuousAt.tendsto).comp hlim_even
  exact ⟨hdist, hlim_even, hlim_odd⟩

/-! ### 4. Concrete Sub-`1` vs. Super-`1` Dichotomy Witness (`CONCRETE_INSTANCE`) -/

/-- **Concrete `SwiGLU` Sub-`1` vs. Super-`1` Coupled EoS Dichotomy Witness**:
1. Exact two-sided `Θ(1 / s³)` Hessian ceiling at `s = 2` (`7/8 < z_EoS(2) < 39/40`) and `s = 4`
   (`63/64 < z_EoS(4) < 319/320`);
2. At `η = 3/10`, a unique attracting coupled 2D period-2 EoS limit cycle with **BOTH points
   strictly below `η * silu s = 1`** and `condSelLoss > 1/1000`;
3. At `η = 3/5` (`A56`), a unique attracting coupled 2D period-2 EoS limit cycle with **BOTH points
   strictly above `η * silu s = 1`** and `condSelLoss > 1/100`. -/
theorem a59_swiglu_sub1_vs_super1_dichotomy_witness :
    (let c2 := Real.sqrt (condSelOptU 2)
     let lm2 := (condSelHessCC c2 2 + condSelHessSS c2 2 +
       Real.sqrt ((condSelHessCC c2 2 - condSelHessSS c2 2) ^ 2 + 4 * condSelHessCS c2 2 ^ 2)) / 2
     7 / 8 < (2 / lm2) * silu 2 ∧ (2 / lm2) * silu 2 < 39 / 40) ∧
    (let c4 := Real.sqrt (condSelOptU 4)
     let lm4 := (condSelHessCC c4 4 + condSelHessSS c4 4 +
       Real.sqrt ((condSelHessCC c4 4 - condSelHessSS c4 4) ^ 2 + 4 * condSelHessCS c4 4 ^ 2)) / 2
     63 / 64 < (2 / lm4) * silu 4 ∧ (2 / lm4) * silu 4 < 319 / 320) ∧
    (∃ pStar : ℝ × ℝ,
      (condSelGDStep (3 / 10))^[2] pStar = pStar ∧
      (3 / 10 : ℝ) * silu pStar.2 < 1 ∧
      (3 / 10 : ℝ) * silu (condSelGDStep (3 / 10) pStar).2 < 1 ∧
      1 / 1000 < condSelLoss pStar.1 pStar.2) ∧
    (∃ qStar : ℝ × ℝ,
      (condSelGDStep (3 / 5))^[2] qStar = qStar ∧
      1 < (3 / 5 : ℝ) * silu qStar.2 ∧
      1 < (3 / 5 : ℝ) * silu (condSelGDStep (3 / 5) qStar).2 ∧
      1 / 100 < condSelLoss qStar.1 qStar.2) := by
  have h2 := condSel_hessian_eos_two_sided_bound (s := 2) le_rfl
  have h4 := condSel_hessian_eos_two_sided_bound (s := 4) (by norm_num)
  obtain ⟨pStar, _, hpfix, _, _, _, _, hz0, hz1, hl0, _, _⟩ := condSel_sub1_period2_eos_attractor
  obtain ⟨qStar, _, hqfix, _, _, _, _, hqz0, hqz1, hql0, _, _⟩ := condSel_coupled_2d_period2_eos_attractor
  refine ⟨⟨by norm_num at h2; exact h2.2.1, by norm_num at h2; exact h2.2.2⟩,
    ⟨by norm_num at h4; exact h4.2.1, by norm_num at h4; exact h4.2.2⟩,
    ⟨pStar, hpfix, hz0, hz1, hl0⟩,
    ⟨qStar, hqfix, hqz0, hqz1, hql0⟩⟩

end TheoryLab.NNSubRiemannian.A59SwiGLUSub1EoS
