import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A57SwiGLUUncondEoSCrossing

/-!
# A58 (`A-4` | `A48 × A49 × A53 × A56 × A57`):
# End-to-End Unconditional Coupled 2D `SwiGLU` Phase-0 (`s₀ = 0`) → Ridge-Tube Capture →
# `1 - 1 / s_T³ < η * silu s_T` Near-EoS Sharpening (Closing `A57`'s Open Entry & `3/4` Gaps!)

Closes **both** open gaps left by `A57SwiGLUUncondEoSCrossing`:
1. **`s₀ = 0 → s ≥ 4` Phase-0 & Pre-Tube Capture (`condSel_phase0_reaches_two_thirds`,
   `condSel_phase1_enters_s4_tube`)**:
   For **ALL `0 < η ≤ 1 / 8`** and **ALL `0 < c₀ ≤ 1 / 2`** (zero lower bound on `c₀`!):
   - **Phase 0 (`0 ≤ s_t < 2 / 3`)**: exact `(1 - y)`-canceling invariant `c_t² ≤ c₀² + 3 * s_t²`
     keeps `y_t = c_t² * α(s_t) < 1` strictly below the optimal readout ridge while `c_t ≥ c₀` and
     `s_t` climb monotonically across `s = 2 / 3`, landing with `s_T ∈ [2/3, 23/30]` and
     `y_T ≤ 1 + condSelTubeRadius s_T`.
   - **Phase 1 (`2 / 3 ≤ s_t < 4`)**: `0 < c_t ∧ 2 / 3 ≤ s_t ∧ y_t ≤ 1 + q_t / 2` stays
     forward-invariant; linear growth `c_t² - c₀² ≥ s_t - s₀` (while `y_t ≤ 1/2`) plus
     `α(4) / α(2) > 2` forces `y_t` into `[1, 1 + q_t / 2]` strictly before `s = 4`; once entered,
     `1 ≤ y_t ≤ 1 + q_t / 2` is monotonically forward-invariant all the way to `s ≥ 4`, landing
     inside `A57.condSelTubeRadius` AND `|y - 1 - condSelRStar s| ≤ q / 2`!

2. **Exact Quasi-Steady Center `condSelRStar` & `3/4 → 1 - 1 / s_T³` Sharpening
   (`condSelRStar_tube_step`, `condSelRStar_tube_invariant`,
   `condSel_uncond_crosses_one_sub_inv_cube`)**:
   Defines the exact quasi-steady ridge lag
   `condSelRStar s := (α'(s) / α(s)) * q(s) / (4 * (1 + exp (-2 * s)) * silu s)`.
   Recentering `e_t := (c_t² * α(s_t) - 1) - condSelRStar s_t` cancels the `O(q / s²)` moving-ridge
   drift down to `O(z q²)` plus the exact 2D Hessian coupling `-c_lin(s) * z * e_t`
   (`0 < c_lin(s) ≤ 1 / s³` for ALL `s ≥ 4`). Proves `|e_{t+1}| ≤ q(s_{t+1}) / 2` for **ALL `η > 0`**,
   **ALL `s ≥ 4`**, and **ALL `0 < η * silu s ≤ 1 - 1 / s³`**, upgrading `A57`'s `3/4` threshold
   to the sharp 2D coupled EoS scaling **`1 - 1 / s_T³ < η * silu s_T`**!

3. **Full End-to-End Theorem & Witness (`condSel_phase0_to_near_eos_main`,
   `a58_swiglu_phase0_to_eos_witness`)**:
   Zero trajectory assumptions from exact symmetric gate init `(c₀, 0)` (`0 < c₀ ≤ 1/2, 0 < η ≤ 1/8`):
   reaches `s ≥ 4` inside `A57`'s tube, crosses `3/4 < η * silu s_{T₁}` (via `A57`), and crosses
   `1 - 1 / s_T³ < η * silu s_T` with `condSelGradS < 0` at every single step `t < T`!
-/

open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A38
open TheoryLab.NNSubRiemannian.A48SwiGLU
open TheoryLab.NNSubRiemannian.A49SwiGLUDichotomy
open TheoryLab.NNSubRiemannian.A53SwiGLUDiscrete
open TheoryLab.NNSubRiemannian.A56SwiGLUCoupledEoS
open TheoryLab.NNSubRiemannian.A57SwiGLUUncondEoS

namespace TheoryLab.NNSubRiemannian.A58SwiGLUPhase0ToEoS

/-! ### 1. Elementary `silu`, `condSelAlpha`, `condSelGradS`, and Exponential Helpers -/

private lemma exp_le_one_add_add_sq_a58 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h1 : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 - 5 * u ^ 4 / 96 ≤ Real.exp (-u) := by
    have := Real.exp_bound (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith) (n := 4) (by norm_num)
    have habs := (abs_le.mp this).1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_neg, abs_of_nonneg hu0] at habs
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hfac4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    have h5 : (Nat.succ 4 : ℝ) = 5 := by norm_num
    rw [hfac3, hfac4, h5] at habs
    have hp2 : (-u) ^ 2 = u ^ 2 := by ring
    have hp3 : (-u) ^ 3 = -(u ^ 3) := by ring
    rw [hp2, hp3] at habs
    linarith [habs]
  have hpos : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hprod : 1 ≤ (1 + u + u ^ 2) * Real.exp (-u) := by
    have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hu4 : u ^ 4 ≤ u ^ 2 / 4 := by nlinarith [pow_nonneg hu0 2]
    have hu5 : u ^ 5 ≤ u ^ 2 / 8 := by
      calc u ^ 5 = u * u ^ 4 := by ring
        _ ≤ (1 / 2) * (u ^ 2 / 4) := mul_le_mul hu1 hu4 (pow_nonneg hu0 4) (by norm_num)
        _ = u ^ 2 / 8 := by ring
    have hu6 : u ^ 6 ≤ u ^ 2 / 16 := by
      calc u ^ 6 = u * u ^ 5 := by ring
        _ ≤ (1 / 2) * (u ^ 2 / 8) := mul_le_mul hu1 hu5 (pow_nonneg hu0 5) (by norm_num)
        _ = u ^ 2 / 16 := by ring
    calc (1 : ℝ)
        ≤ (1 + u + u ^ 2) * (1 - u + u ^ 2 / 2 - u ^ 3 / 6 - 5 * u ^ 4 / 96) := by
          nlinarith [pow_nonneg hu0 2, pow_nonneg hu0 3, hu4, hu5, hu6]
      _ ≤ (1 + u + u ^ 2) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  calc Real.exp u = (Real.exp (-u))⁻¹ := by rw [Real.exp_neg, inv_inv]
    _ ≤ 1 + u + u ^ 2 := by rw [inv_le_iff_one_le_mul₀ hpos]; exact hprod

private lemma sigmoid_eq_exp_div (s : ℝ) : sigmoid s = Real.exp s / (1 + Real.exp s) := by
  unfold sigmoid; rw [Real.exp_neg]
  have hp : 0 < Real.exp s := Real.exp_pos s
  field_simp [hp.ne', (show 1 + (Real.exp s)⁻¹ ≠ 0 by positivity),
    (show 1 + Real.exp s ≠ 0 by positivity)]; ring

lemma silu_mono_nonneg : MonotoneOn silu (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hasDerivAt_silu' t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_silu' t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hasDerivAt_silu' t).deriv]
      exact (siluDeriv_pos_of_nonneg (interior_subset ht)).le)

lemma condSelAlpha_mono_nonneg : MonotoneOn condSelAlpha (Set.Ici 0) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hasDerivAt_condSelAlpha t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_condSelAlpha t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hasDerivAt_condSelAlpha t).deriv]
      rcases eq_or_lt_of_le (show 0 ≤ t from interior_subset ht) with h0 | hpos
      · subst h0; unfold condSelAlphaDeriv; simp [silu_zero', siluDeriv_zero]
      · exact (condSelAlphaDeriv_pos hpos).le)

lemma siluDeriv_ge_half_of_nonneg {s : ℝ} (hs : 0 ≤ s) : (1 / 2 : ℝ) ≤ siluDeriv s := by
  have hsig_ge : (1 / 2 : ℝ) ≤ sigmoid s := by
    unfold sigmoid
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by linarith)
  have hsig_le : sigmoid s ≤ 1 := (sigmoid_lt_one' s).le
  have hsig_pos : 0 < sigmoid s := sigmoid_pos' s
  unfold siluDeriv
  nlinarith [mul_nonneg hs (show 0 ≤ 1 - sigmoid s by linarith)]

lemma siluDeriv_le_five_quarters {s : ℝ} (hs : 0 ≤ s) : siluDeriv s ≤ 5 / 4 := by
  have hsum := Real.sum_le_exp_of_nonneg hs 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  unfold siluDeriv; rw [sigmoid_eq_exp_div]
  have hd : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
  have h1m : 1 - Real.exp s / (1 + Real.exp s) = 1 / (1 + Real.exp s) := by
    field_simp [hd.ne']; ring
  rw [h1m, show Real.exp s / (1 + Real.exp s) * (1 + s * (1 / (1 + Real.exp s))) =
    Real.exp s * (1 + Real.exp s + s) / (1 + Real.exp s) ^ 2 by field_simp [hd.ne'],
    div_le_iff₀ (sq_pos_of_pos hd)]
  nlinarith [sq_nonneg (s - 2), sq_nonneg (Real.exp s - 1), hsum]

lemma siluDeriv_neg_nonneg_of_mem {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ siluDeriv (-s) := by
  have hsig_pos : 0 < sigmoid (-s) := sigmoid_pos' (-s)
  have h1m : 1 - sigmoid (-s) = sigmoid s := by linarith [sigmoid_add_neg s]
  unfold siluDeriv; rw [h1m]
  exact mul_nonneg hsig_pos.le (by nlinarith [sigmoid_lt_one' s])

lemma siluDeriv_neg_le_half_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    siluDeriv (-s) ≤ 1 / 2 := by
  have hsig_neg : sigmoid (-s) ≤ 1 / 2 := by
    unfold sigmoid; rw [neg_neg, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp s])
  unfold siluDeriv
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (show -s ≤ 0 by linarith)
    (show 0 ≤ 1 - sigmoid (-s) by linarith [sigmoid_lt_one' (-s)]), sigmoid_pos' (-s)]

lemma siluDeriv_neg_nonpos_of_ge_two {s : ℝ} (hs : 2 ≤ s) :
    siluDeriv (-s) ≤ 0 := by
  have hsig_pos : 0 < sigmoid (-s) := sigmoid_pos' (-s)
  have h1m : 1 - sigmoid (-s) = sigmoid s := by linarith [sigmoid_add_neg s]
  unfold siluDeriv; rw [h1m]
  have hsig_ge : (1 / 2 : ℝ) ≤ sigmoid s := by
    unfold sigmoid
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by positivity) (by linarith)
  exact mul_nonpos_of_nonneg_of_nonpos hsig_pos.le (by nlinarith)

lemma neg_silu_neg_le_two_fifths {s : ℝ} (hs : 0 ≤ s) : -silu (-s) ≤ 2 / 5 := by
  have hsum := Real.sum_le_exp_of_nonneg hs 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hsum
  unfold silu sigmoid; rw [neg_neg]
  rw [show -(-s * (1 + Real.exp s)⁻¹) = s / (1 + Real.exp s) by ring,
    div_le_iff₀ (by linarith [Real.exp_pos s])]
  nlinarith [sq_nonneg (s - 3 / 2), hsum]

private lemma exp_two_thirds_bounds :
    (1.9 : ℝ) ≤ Real.exp (2 / 3 : ℝ) ∧ Real.exp (2 / 3 : ℝ) < 2 := by
  have he1_lo : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he1_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hp : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  constructor
  · by_contra h; push_neg at h
    have hlt : Real.exp (2 / 3 : ℝ) ^ 3 < (1.9 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ h (Real.exp_pos _).le (by norm_num)
    nlinarith
  · by_contra h; push_neg at h
    have hle : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h 3
    nlinarith

private lemma silu_le_two_thirds_mul {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2 / 3) :
    silu s ≤ (2 / 3 : ℝ) * s := by
  have hes : Real.exp s < 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hs1) exp_two_thirds_bounds.2
  have hsig : sigmoid s ≤ 2 / 3 := by
    rw [sigmoid_eq_exp_div, div_le_iff₀ (by linarith [Real.exp_pos s])]; linarith
  unfold silu; nlinarith

private lemma condSelAlpha_le_three_fifths {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 2 / 3) :
    condSelAlpha s ≤ 3 / 5 := by
  have hmono := condSelAlpha_mono_nonneg hs0 (by norm_num : (0 : ℝ) ≤ 2 / 3) hs1
  have hsilu := silu_le_two_thirds_mul (by norm_num : (0 : ℝ) ≤ 2 / 3) le_rfl
  have he43 : (3 : ℝ) ≤ Real.exp (4 / 3 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have he : 1 + Real.exp (-2 * (2 / 3 : ℝ)) ≤ 4 / 3 := by
    rw [show -2 * (2 / 3 : ℝ) = -(4 / 3 : ℝ) by ring, Real.exp_neg]
    have : (Real.exp (4 / 3 : ℝ))⁻¹ ≤ 1 / 3 := by
      rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
    linarith
  have hα : condSelAlpha (2 / 3 : ℝ) ≤ 3 / 5 := by
    unfold condSelAlpha; nlinarith [silu_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  exact hmono.trans hα

private lemma condSelAlpha_stage_bounds :
    (1 / 2 : ℝ) ≤ condSelAlpha (2 / 3) ∧
    (2 / 5 : ℝ) ≤ silu (2 / 3) ∧
    (3 / 2 : ℝ) ≤ condSelAlpha 2 ∧
    (18 / 5 : ℝ) ≤ condSelAlpha 4 ∧
    (3 : ℝ) ≤ silu 4 ∧
    (49 / 50 : ℝ) ≤ sigmoid 4 ∧
    (54 : ℝ) ≤ Real.exp 4 ∧
    (2916 : ℝ) ≤ Real.exp 8 := by
  have he1_lo : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  obtain ⟨he23_lo, he23_hi⟩ := exp_two_thirds_bounds
  have hsig23 : (19 / 29 : ℝ) ≤ sigmoid (2 / 3) := by
    rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos (2 / 3)])]; linarith
  have hsilu23 : (2 / 5 : ℝ) ≤ silu (2 / 3) := by unfold silu; linarith
  have he43_hi : Real.exp (4 / 3 : ℝ) < 4 := by
    rw [show Real.exp (4 / 3 : ℝ) = Real.exp (2 / 3 : ℝ) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    nlinarith [Real.exp_pos (2 / 3)]
  have hα23 : (1 / 2 : ℝ) ≤ condSelAlpha (2 / 3) := by
    unfold condSelAlpha
    have hneg : (1 / 4 : ℝ) < Real.exp (-2 * (2 / 3 : ℝ)) := by
      rw [show -2 * (2 / 3 : ℝ) = -(4 / 3 : ℝ) by ring, Real.exp_neg,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 4) (Real.exp_pos _)).mpr he43_hi
    nlinarith
  have he2_lo : (7.38 : ℝ) ≤ Real.exp 2 := by
    rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have hsig2 : (7 / 8 : ℝ) ≤ sigmoid 2 := by
    rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos 2])]; linarith
  have hα2 : (3 / 2 : ℝ) ≤ condSelAlpha 2 := by
    unfold condSelAlpha silu
    have h1 : (7 / 4 : ℝ) ≤ 2 * sigmoid 2 := by linarith
    calc (3 / 2 : ℝ) ≤ 7 / 4 := by norm_num
      _ ≤ 2 * sigmoid 2 := h1
      _ ≤ 2 * sigmoid 2 * (1 + Real.exp (-2 * 2)) :=
          le_mul_of_one_le_right (by linarith) (by linarith [Real.exp_pos (-2 * (2 : ℝ))])
  have he4_lo : (54 : ℝ) ≤ Real.exp 4 := by
    rw [show Real.exp 4 = Real.exp 2 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have he8_lo : (2916 : ℝ) ≤ Real.exp 8 := by
    rw [show Real.exp 8 = Real.exp 4 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]; nlinarith
  have hsig4 : (49 / 50 : ℝ) ≤ sigmoid 4 := by
    rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos 4])]; linarith
  have hsilu4 : (3 : ℝ) ≤ silu 4 := by unfold silu; linarith
  have hα4 : (18 / 5 : ℝ) ≤ condSelAlpha 4 := by
    unfold condSelAlpha silu
    have h1 : (98 / 25 : ℝ) ≤ 4 * sigmoid 4 := by linarith
    calc (18 / 5 : ℝ) ≤ 98 / 25 := by norm_num
      _ ≤ 4 * sigmoid 4 := h1
      _ ≤ 4 * sigmoid 4 * (1 + Real.exp (-2 * 4)) :=
          le_mul_of_one_le_right (by linarith) (by linarith [Real.exp_pos (-2 * (4 : ℝ))])
  exact ⟨hα23, hsilu23, hα2, hα4, hsilu4, hsig4, he4_lo, he8_lo⟩

lemma condSelGradS_eq_fac {c s : ℝ} (hs : 0 < s) :
    let y := c ^ 2 * condSelAlpha s
    let q := 1 / (1 + Real.exp (2 * s))
    condSelGradS c s =
      (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
        (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) := by
  intro y q
  have hgs := condSelGradS_eq_of_y c s hs
  have hE : Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2 =
      (1 / (1 + Real.exp (-2 * s))) * q := by
    dsimp only [q]
    have hn : Real.exp (-2 * s) = (Real.exp (2 * s))⁻¹ := by
      rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
    rw [hn]
    have hp : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
    field_simp [hp.ne', (show 0 < 1 + (Real.exp (2 * s))⁻¹ by positivity).ne',
      (show 0 < 1 + Real.exp (2 * s) by positivity).ne']
    ring
  dsimp only [y] at hgs ⊢
  rw [hgs, hE]; ring

lemma condSelAlphaDeriv_div_eq_pos {s : ℝ} (hs : 0 < s) :
    condSelAlphaDeriv s / condSelAlpha s =
      1 / s + 1 / (1 + Real.exp s) - 2 / (1 + Real.exp (2 * s)) := by
  rw [condSelAlphaDeriv_div_eq hs]
  have h1 : Real.exp (-s) / (1 + Real.exp (-s)) = 1 / (1 + Real.exp s) := by
    rw [Real.exp_neg]
    have hp : 0 < Real.exp s := Real.exp_pos s
    field_simp [hp.ne', (show 0 < 1 + (Real.exp s)⁻¹ by positivity).ne',
      (show 0 < 1 + Real.exp s by positivity).ne']; ring
  have h2 : 2 * Real.exp (-2 * s) / (1 + Real.exp (-2 * s)) = 2 / (1 + Real.exp (2 * s)) := by
    rw [show (-2 * s : ℝ) = -(2 * s) by ring, Real.exp_neg]
    have hp : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
    field_simp [hp.ne', (show 0 < 1 + (Real.exp (2 * s))⁻¹ by positivity).ne',
      (show 0 < 1 + Real.exp (2 * s) by positivity).ne']; ring
  rw [h1, h2]

private lemma condSelAlphaDeriv_div_le_phase1 {s : ℝ} (hs : 2 / 3 ≤ s) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 1 / s + 1 / 10 := by
  have hs_pos : 0 < s := by linarith
  rw [condSelAlphaDeriv_div_eq_pos hs_pos]
  have he2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hdiff : 1 / (1 + Real.exp s) - 2 / (1 + Real.exp (2 * s)) ≤ 1 / 10 := by
    rw [he2]
    have hd1 : 0 < 1 + Real.exp s := by linarith [Real.exp_pos s]
    have hd2 : 0 < 1 + Real.exp s ^ 2 := by positivity
    rw [show 1 / (1 + Real.exp s) - 2 / (1 + Real.exp s ^ 2) =
      (Real.exp s ^ 2 - 2 * Real.exp s - 1) / ((1 + Real.exp s) * (1 + Real.exp s ^ 2)) by
        field_simp [hd1.ne', hd2.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have he_pos : 0 < Real.exp s := Real.exp_pos s
    have hcu : 0 ≤ Real.exp s * (Real.exp s - 9 / 2) ^ 2 :=
      mul_nonneg he_pos.le (sq_nonneg _)
    nlinarith
  linarith

private lemma condSelAlphaDeriv_div_le_sub_of_le_86 {s : ℝ} (hs : 2 / 3 ≤ s) (hs1 : s ≤ 43 / 50) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 1 / s := by
  have hs_pos : 0 < s := by linarith
  rw [condSelAlphaDeriv_div_eq_pos hs_pos]
  have he_hi : Real.exp s ≤ 2.4 := by
    have hle := Real.exp_le_exp.mpr hs1
    have hb := Real.exp_bound (x := (43 / 50 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    have habs := (abs_le.mp hb).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 43 / 50)] at habs
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hf3, hf4, hf5] at habs; norm_num at habs; linarith
  have he2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hdiff : 1 / (1 + Real.exp s) ≤ 2 / (1 + Real.exp (2 * s)) := by
    rw [he2, div_le_div_iff₀ (by linarith [Real.exp_pos s]) (by positivity)]
    nlinarith [Real.exp_pos s]
  linarith

private lemma condSelAlphaDeriv_div_ge_sub_tenth {s : ℝ} (hs : 2 / 3 ≤ s) :
    1 / s - 1 / 10 ≤ condSelAlphaDeriv s / condSelAlpha s := by
  have hs_pos : 0 < s := by linarith
  rw [condSelAlphaDeriv_div_eq_pos hs_pos]
  have he_lo : (1.9 : ℝ) ≤ Real.exp s :=
    exp_two_thirds_bounds.1.trans (Real.exp_le_exp.mpr hs)
  have he2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hdiff : -(1 / 10 : ℝ) ≤ 1 / (1 + Real.exp s) - 2 / (1 + Real.exp (2 * s)) := by
    rw [he2]
    have hd1 : 0 < 1 + Real.exp s := by linarith
    have hd2 : 0 < 1 + Real.exp s ^ 2 := by positivity
    rw [show 1 / (1 + Real.exp s) - 2 / (1 + Real.exp s ^ 2) =
      (Real.exp s ^ 2 - 2 * Real.exp s - 1) / ((1 + Real.exp s) * (1 + Real.exp s ^ 2)) by
        field_simp [hd1.ne', hd2.ne']; ring]
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ (Real.exp s - 1.9) * (Real.exp s ^ 2 + 12.9 * Real.exp s + 5.5) := by
      have : 0 ≤ Real.exp s - 1.9 := by linarith
      have : 0 ≤ Real.exp s ^ 2 + 12.9 * Real.exp s + 5.5 := by positivity
      positivity
    nlinarith
  linarith

private lemma condSelAlphaDeriv_div_le_five_quarters {s : ℝ} (hs : 4 ≤ s) :
    condSelAlphaDeriv s / condSelAlpha s ≤ 5 / (4 * s) := by
  have hs_pos : 0 < s := by linarith
  rw [condSelAlphaDeriv_div_eq_pos hs_pos]
  have h2_nn : 0 ≤ 2 / (1 + Real.exp (2 * s)) := by positivity
  have he_ge : 4 * s ≤ Real.exp s := by
    have he4 : (54 : ℝ) ≤ Real.exp 4 := condSelAlpha_stage_bounds.2.2.2.2.2.2.1
    rw [show Real.exp s = Real.exp 4 * Real.exp (s - 4) by rw [← Real.exp_add]; congr 1; ring]
    nlinarith [Real.add_one_le_exp (s - 4)]
  have h1 : 1 / (1 + Real.exp s) ≤ 1 / (4 * s) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hadd : 1 / s + 1 / (4 * s) = 5 / (4 * s) := by field_simp [hs_pos.ne']; ring
  linarith

/-! ### 2. Phase 0: Exact Symmetric Init `(c₀, 0)` Reaches `s ∈ [2/3, 23/30]` Inside Tube -/

set_option maxHeartbeats 800000 in
private lemma condSel_phase0_step {η c₀ c s : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2)
    (hc : c₀ ≤ c) (hs0 : 0 ≤ s) (hs1 : s < 2 / 3)
    (hc_bd : c ^ 2 ≤ c₀ ^ 2 + 3 * s ^ 2) :
    let p₁ := condSelGDStep η (c, s)
    c ≤ p₁.1 ∧ s < p₁.2 ∧ p₁.2 ≤ 1 ∧
    p₁.1 ^ 2 ≤ c₀ ^ 2 + 3 * p₁.2 ^ 2 ∧
    c ^ 2 * condSelAlpha s < 1 ∧
    η * c₀ ^ 2 / 80 ≤ p₁.2 - s ∧
    condSelGradS c s < 0 ∧
    p₁.2 - s ≤ 1 / 10 := by
  have hc_pos : 0 < c := lt_of_lt_of_le hc₀ hc
  have hc2_hi : c ^ 2 ≤ 19 / 12 := by
    have hc02 : c₀ ^ 2 ≤ 1 / 4 := by nlinarith only [hc₀, hc₀_hi]
    have hs2 : s ^ 2 ≤ 4 / 9 := by nlinarith only [hs0, hs1]
    linarith only [hc_bd, hc02, hs2]
  have hsilu_nn : 0 ≤ silu s := by
    rcases eq_or_lt_of_le hs0 with rfl | hsp
    · simp [silu_zero']
    · exact (silu_pos_of_pos hsp).le
  have hsilu_hi : silu s ≤ (2 / 3 : ℝ) * s := silu_le_two_thirds_mul hs0 hs1.le
  have hα_nn : 0 ≤ condSelAlpha s := by unfold condSelAlpha; positivity
  have hα_hi : condSelAlpha s ≤ 3 / 5 := condSelAlpha_le_three_fifths hs0 hs1.le
  set y : ℝ := c ^ 2 * condSelAlpha s
  have hy_nn : 0 ≤ y := by positivity
  have hy_hi : y ≤ 19 / 20 :=
    (mul_le_mul hc2_hi hα_hi hα_nn (by norm_num)).trans (by norm_num)
  have hy_lt1 : y < 1 := by linarith only [hy_hi]
  set z : ℝ := η * silu s
  have hz_nn : 0 ≤ z := by positivity
  have hz_hi : z ≤ 1 / 18 := by
    have hs_49 : silu s ≤ 4 / 9 := by linarith only [hsilu_hi, hs1]
    exact (mul_le_mul hη_hi hs_49 hsilu_nn (by norm_num)).trans (by norm_num)
  have hc1_eq : (condSelGDStep η (c, s)).1 = c * (1 + z * (1 - y)) := by
    dsimp only [condSelGDStep, z, y]; rw [condSelGradC_exact_factor]; ring
  have hc1_ge : c ≤ (condSelGDStep η (c, s)).1 := by
    rw [hc1_eq]
    have hnn : 0 ≤ c * (z * (1 - y)) := mul_nonneg hc_pos.le (mul_nonneg hz_nn (by linarith only [hy_lt1]))
    linarith only [hnn]
  have hcs_le : c ^ 2 * silu s ≤ y := by
    dsimp only [y, condSelAlpha]
    have he : 0 ≤ Real.exp (-2 * s) := (Real.exp_pos _).le
    have h1 : silu s ≤ silu s * (1 + Real.exp (-2 * s)) := by
      calc silu s = silu s * 1 := (mul_one _).symm
        _ ≤ silu s * (1 + Real.exp (-2 * s)) := mul_le_mul_of_nonneg_left (by linarith only [he]) hsilu_nn
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
  have hneg_term_nn : 0 ≤ -(c ^ 2 * silu (-s)) * siluDeriv (-s) := by
    have hsneg : silu (-s) ≤ 0 := silu_nonpos_of_nonpos (by linarith only [hs0])
    have hsdneg : 0 ≤ siluDeriv (-s) := siluDeriv_neg_nonneg_of_mem hs0 (by linarith only [hs1])
    exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hsneg)) hsdneg
  have hsd_ge : (1 / 2 : ℝ) ≤ siluDeriv s := siluDeriv_ge_half_of_nonneg hs0
  have hgs_1my : condSelGradS c s ≤ -(1 / 4 : ℝ) * c ^ 2 * (1 - y) := by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · unfold condSelGradS siluDeriv silu sigmoid
      dsimp only [y, condSelAlpha, silu]; norm_num; linarith
    · rw [condSelGradS_eq_fac (c := c) hs_pos]
      have hq_neg : (1 / (1 + Real.exp (2 * s))) * ((y - 1) ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith only [hy_nn, hy_lt1])
      have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
      have hprod_ge : (1 / 2 : ℝ) ≤ silu s * (condSelAlphaDeriv s / condSelAlpha s) := by
        rw [condSelAlphaDeriv_div_eq_pos hs_pos]
        set t : ℝ := Real.exp s
        have ht1 : 1 ≤ t := Real.one_le_exp hs_pos.le
        have hst : s ≤ t - 1 := by linarith [Real.add_one_le_exp s]
        have hsig : sigmoid s = t / (1 + t) := sigmoid_eq_exp_div s
        have hsilu_eq : silu s = s * (t / (1 + t)) := by unfold silu; rw [hsig]
        have he2s : Real.exp (2 * s) = t ^ 2 := by
          rw [show t = Real.exp s from rfl, ← Real.exp_nat_mul]; norm_num
        have h1t_pos : 0 < 1 + t := by linarith only [ht1]
        have h1t2_pos : 0 < 1 + t ^ 2 := by nlinarith only [ht1]
        have hden_pos : 0 < (1 + t) ^ 2 * (1 + t ^ 2) := mul_pos (sq_pos_of_pos h1t_pos) h1t2_pos
        have hrew : silu s * (1 / s + 1 / (1 + t) - 2 / (1 + Real.exp (2 * s))) =
            (t * ((1 + t) * (1 + t ^ 2) + s * (t ^ 2 - 2 * t - 1))) /
              ((1 + t) ^ 2 * (1 + t ^ 2)) := by
          rw [hsilu_eq, he2s]
          field_simp [hs_pos.ne', h1t_pos.ne', h1t2_pos.ne']
          ring
        rw [hrew, le_div_iff₀ hden_pos]
        have hnum : 0 ≤ (t - 1) * (1 + t) * (1 + t ^ 2) + 2 * s * t * (t ^ 2 - 2 * t - 1) := by
          by_cases hsign : 0 ≤ t ^ 2 - 2 * t - 1
          · exact add_nonneg
              (mul_nonneg (mul_nonneg (by linarith only [ht1]) h1t_pos.le) h1t2_pos.le)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs_pos.le) (by linarith only [ht1])) hsign)
          · push_neg at hsign
            have hstep : 2 * (t - 1) * t * (t ^ 2 - 2 * t - 1) ≤
                2 * s * t * (t ^ 2 - 2 * t - 1) :=
              mul_le_mul_of_nonpos_right
                (mul_le_mul_of_nonneg_right (by linarith only [hst]) (by linarith only [ht1])) hsign.le
            have hpoly : (t - 1) * (1 + t) * (1 + t ^ 2) + 2 * (t - 1) * t * (t ^ 2 - 2 * t - 1) =
                (t - 1) ^ 2 * (3 * t ^ 2 - 1) := by ring
            have hnn : 0 ≤ (t - 1) ^ 2 * (3 * t ^ 2 - 1) :=
              mul_nonneg (sq_nonneg _) (by nlinarith only [ht1])
            linarith only [hstep, hpoly, hnn]
        linarith only [hnum]
      have hterm2 : y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) =
          -(c ^ 2 * (1 - y)) * (condSelAlpha s * (condSelAlphaDeriv s / condSelAlpha s)) := by
        dsimp only [y]; ring
      have hinv_eq : (1 / (1 + Real.exp (-2 * s))) * condSelAlpha s = silu s := by
        unfold condSelAlpha
        field_simp [show 1 + Real.exp (-2 * s) ≠ 0 by positivity]
      have hmain : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
            (y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) ≤
          -(1 / 4 : ℝ) * c ^ 2 * (1 - y) := by
        have hlhs : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
              (y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) =
            -(1 / 2 : ℝ) * (c ^ 2 * (1 - y)) *
              (silu s * (condSelAlphaDeriv s / condSelAlpha s)) := by
          rw [hterm2]; linear_combination -(1 / 2 : ℝ) * (c ^ 2 * (1 - y)) *
            (condSelAlphaDeriv s / condSelAlpha s) * hinv_eq
        rw [hlhs]
        have hcoeff : 0 ≤ c ^ 2 * (1 - y) := mul_nonneg (sq_nonneg c) (by linarith only [hy_lt1])
        have hmul := mul_le_mul_of_nonneg_left hprod_ge hcoeff
        linarith only [hmul]
      have h1 : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
            ((1 / (1 + Real.exp (2 * s))) * ((y - 1) ^ 2 - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hq_neg
      dsimp only [y] at hmain h1 ⊢
      linarith only [hmain, h1]
  have hds_1my : (1 / 4 : ℝ) * η * c ^ 2 * (1 - y) ≤ (condSelGDStep η (c, s)).2 - s := by
    dsimp only [condSelGDStep]
    have hmul := mul_le_mul_of_nonneg_left hgs_1my hη.le
    linarith only [hmul]
  have hds_lo0 : η * c₀ ^ 2 / 80 ≤ (condSelGDStep η (c, s)).2 - s := by
    have hc0_le : c₀ ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc₀.le hc 2
    have h1my_lo : (1 / 20 : ℝ) ≤ 1 - y := by linarith only [hy_hi]
    have h1 : (1 / 4 : ℝ) * η * c₀ ^ 2 * (1 / 20) ≤ (1 / 4 : ℝ) * η * c ^ 2 * (1 - y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc0_le (by positivity)) h1my_lo (by norm_num) (by positivity)
    linarith only [h1, hds_1my]
  have hds_pos : s < (condSelGDStep η (c, s)).2 := by
    have : 0 < η * c₀ ^ 2 / 80 := by positivity
    linarith only [this, hds_lo0]
  have hgs_neg : condSelGradS c s < 0 := by
    have hpos : 0 < (1 / 4 : ℝ) * c ^ 2 * (1 - y) :=
      mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hc_pos)) (by linarith only [hy_lt1])
    linarith only [hgs_1my, hpos]
  have hsd_le : siluDeriv s ≤ 5 / 4 := siluDeriv_le_five_quarters hs0
  have hds_hi : (condSelGDStep η (c, s)).2 - s ≤ 1 / 10 := by
    have hneg_gs : -condSelGradS c s ≤ (25 / 32 : ℝ) := by
      have hrew : -condSelGradS c s =
          (c ^ 2 / 2) * ((1 - c ^ 2 * silu s) * siluDeriv s) -
            (1 / 2) * (-(c ^ 2 * silu (-s)) * siluDeriv (-s)) * c ^ 2 := by
        unfold condSelGradS; ring
      have hdrop : -condSelGradS c s ≤ (1 / 2 : ℝ) * (c ^ 2 * (1 - c ^ 2 * silu s)) * siluDeriv s := by
        rw [hrew]
        have hsub : 0 ≤ (1 / 2 : ℝ) * (-(c ^ 2 * silu (-s)) * siluDeriv (-s)) * c ^ 2 :=
          mul_nonneg (mul_nonneg (by norm_num) hneg_term_nn) (sq_nonneg c)
        linarith only [hsub]
      have hprod_le : c ^ 2 * (1 - c ^ 2 * silu s) ≤ 5 / 4 := by
        by_cases h25 : s ≤ 2 / 5
        · have hc1 : c ^ 2 ≤ 1 := by
            have hc02 : c₀ ^ 2 ≤ 1 / 4 := by nlinarith only [hc₀, hc₀_hi]
            have hs2 : s ^ 2 ≤ 4 / 25 := by nlinarith only [hs0, h25]
            linarith only [hc_bd, hc02, hs2]
          have h1ms : 1 - c ^ 2 * silu s ≤ 1 := by linarith only [mul_nonneg (sq_nonneg c) hsilu_nn]
          exact (mul_le_mul hc1 h1ms (by linarith only [hcs_le, hy_lt1]) zero_le_one).trans (by norm_num)
        · push_neg at h25
          have hsig_half : (1 / 2 : ℝ) ≤ sigmoid s := by
            rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos s])]
            linarith [Real.one_le_exp hs0]
          have hsilu_5 : (1 / 5 : ℝ) ≤ silu s := by
            unfold silu
            exact (show (1 / 5 : ℝ) = (2 / 5) * (1 / 2) by norm_num) ▸
              mul_le_mul h25.le hsig_half (by norm_num) hs0
          have hq : c ^ 2 * (1 - c ^ 2 * silu s) ≤ c ^ 2 * (1 - c ^ 2 / 5) :=
            mul_le_mul_of_nonneg_left
              (by
                have := mul_le_mul_of_nonneg_left hsilu_5 (sq_nonneg c)
                linarith only [this])
              (sq_nonneg c)
          have hsq : c ^ 2 * (1 - c ^ 2 / 5) ≤ 5 / 4 := by
            linarith only [sq_nonneg (c ^ 2 - 5 / 2)]
          exact hq.trans hsq
      have hprod_nn : 0 ≤ c ^ 2 * (1 - c ^ 2 * silu s) :=
        mul_nonneg (sq_nonneg c) (by linarith only [hcs_le, hy_lt1])
      calc -condSelGradS c s
          ≤ (1 / 2 : ℝ) * (c ^ 2 * (1 - c ^ 2 * silu s)) * siluDeriv s := hdrop
        _ ≤ (1 / 2 : ℝ) * (5 / 4) * (5 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_le (by norm_num)) hsd_le (by linarith only [hsd_ge]) (by norm_num)
        _ = 25 / 32 := by norm_num
    have hstep_eq : (condSelGDStep η (c, s)).2 - s = η * (-condSelGradS c s) := by
      dsimp only [condSelGDStep]; ring
    rw [hstep_eq]
    calc η * (-condSelGradS c s) ≤ (1 / 8) * (25 / 32) :=
          mul_le_mul hη_hi hneg_gs (by linarith only [hgs_neg]) (by norm_num)
      _ ≤ 1 / 10 := by norm_num
  have hs1_hi : (condSelGDStep η (c, s)).2 ≤ 1 := by linarith only [hs1, hds_hi]
  have hc1_bd : (condSelGDStep η (c, s)).1 ^ 2 ≤
      c₀ ^ 2 + 3 * (condSelGDStep η (c, s)).2 ^ 2 := by
    have hdc2 : (condSelGDStep η (c, s)).1 ^ 2 - c ^ 2 ≤
        (21 / 10 : ℝ) * η * c ^ 2 * silu s * (1 - y) := by
      rw [hc1_eq, mul_pow]
      have hzy_nn : 0 ≤ z * (1 - y) := mul_nonneg hz_nn (by linarith only [hy_lt1])
      have hzy_hi : z * (1 - y) ≤ 1 / 10 :=
        (mul_le_mul hz_hi (by linarith only [hy_nn] : 1 - y ≤ 1)
          (by linarith only [hy_lt1]) (by norm_num)).trans (by norm_num)
      have hle : z * (1 - y) * (2 + z * (1 - y)) ≤ (21 / 10 : ℝ) * z * (1 - y) := by
        calc z * (1 - y) * (2 + z * (1 - y))
            ≤ z * (1 - y) * (21 / 10) := mul_le_mul_of_nonneg_left (by linarith only [hzy_hi]) hzy_nn
          _ = (21 / 10 : ℝ) * z * (1 - y) := by ring
      calc (c ^ 2 * (1 + z * (1 - y)) ^ 2) - c ^ 2
          = c ^ 2 * (z * (1 - y) * (2 + z * (1 - y))) := by ring
        _ ≤ c ^ 2 * ((21 / 10 : ℝ) * z * (1 - y)) := mul_le_mul_of_nonneg_left hle (sq_nonneg c)
        _ = (21 / 10 : ℝ) * η * c ^ 2 * silu s * (1 - y) := by dsimp only [z]; ring
    have hratio : (21 / 10 : ℝ) * η * c ^ 2 * silu s * (1 - y) ≤
        6 * s * ((condSelGDStep η (c, s)).2 - s) := by
      have h1 : (21 / 10 : ℝ) * silu s ≤ (7 / 5 : ℝ) * s := by linarith only [hsilu_hi]
      have hpos_f : 0 ≤ η * c ^ 2 * (1 - y) :=
        mul_nonneg (mul_nonneg hη.le (sq_nonneg c)) (by linarith only [hy_lt1])
      have h2 : (7 / 5 : ℝ) * s * (η * c ^ 2 * (1 - y)) ≤
          6 * s * ((1 / 4 : ℝ) * η * c ^ 2 * (1 - y)) := by
        have hs_fac : (7 / 5 : ℝ) * s ≤ (3 / 2 : ℝ) * s := by linarith only [hs0]
        calc (7 / 5 : ℝ) * s * (η * c ^ 2 * (1 - y))
            ≤ (3 / 2 : ℝ) * s * (η * c ^ 2 * (1 - y)) := mul_le_mul_of_nonneg_right hs_fac hpos_f
          _ = 6 * s * ((1 / 4 : ℝ) * η * c ^ 2 * (1 - y)) := by ring
      calc (21 / 10 : ℝ) * η * c ^ 2 * silu s * (1 - y)
          = (21 / 10 : ℝ) * silu s * (η * c ^ 2 * (1 - y)) := by ring
        _ ≤ (7 / 5 : ℝ) * s * (η * c ^ 2 * (1 - y)) := mul_le_mul_of_nonneg_right h1 hpos_f
        _ ≤ 6 * s * ((1 / 4 : ℝ) * η * c ^ 2 * (1 - y)) := h2
        _ ≤ 6 * s * ((condSelGDStep η (c, s)).2 - s) :=
            mul_le_mul_of_nonneg_left hds_1my (by linarith only [hs0])
    have hsq_diff : 2 * s * ((condSelGDStep η (c, s)).2 - s) ≤
        (condSelGDStep η (c, s)).2 ^ 2 - s ^ 2 := by
      calc 2 * s * ((condSelGDStep η (c, s)).2 - s)
          = ((condSelGDStep η (c, s)).2 ^ 2 - s ^ 2) - ((condSelGDStep η (c, s)).2 - s) ^ 2 := by ring
        _ ≤ (condSelGDStep η (c, s)).2 ^ 2 - s ^ 2 := by
            linarith only [sq_nonneg ((condSelGDStep η (c, s)).2 - s)]
    linarith only [hc_bd, hdc2, hratio, hsq_diff]
  exact ⟨hc1_ge, hds_pos, hs1_hi, hc1_bd, hy_lt1, hds_lo0, hgs_neg, hds_hi⟩

set_option maxHeartbeats 600000 in
/-- **A58 Theorem 1 (`condSel_phase0_reaches_two_thirds`)**:
For **ALL `0 < η ≤ 1 / 8`** and **ALL `0 < c₀ ≤ 1 / 2`** (zero lower bound on `c₀`!),
coupled 2D `SwiGLU` discrete GD from exact symmetric gate init `(c₀, 0)` reaches
`s_T ∈ [2/3, 23/30]` in finite time with `y_t < 1`, `c_t ≥ c₀`, and `condSelGradS < 0`
for all `t < T`, landing with `y_T ≤ 1 + condSelTubeRadius s_T`! -/
theorem condSel_phase0_reaches_two_thirds {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      2 / 3 ≤ pT.2 ∧ pT.2 ≤ 23 / 30 ∧ c₀ ≤ pT.1 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        c₀ ≤ pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 < 2 / 3 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 < 1 ∧
        condSelGradS pt.1 pt.2 < 0) := by
  have hstep_below : ∀ c s : ℝ, c₀ ≤ c → 0 ≤ s → s < 2 / 3 →
      c ^ 2 ≤ c₀ ^ 2 + 3 * s ^ 2 →
      let p₁ := condSelGDStep η (c, s)
      c ≤ p₁.1 ∧ s < p₁.2 ∧ p₁.2 ≤ 1 ∧
      p₁.1 ^ 2 ≤ c₀ ^ 2 + 3 * p₁.2 ^ 2 ∧
      c ^ 2 * condSelAlpha s < 1 ∧
      η * c₀ ^ 2 / 80 ≤ p₁.2 - s ∧
      condSelGradS c s < 0 ∧
      p₁.2 - s ≤ 1 / 10 :=
    fun _ _ hc hs0 hs1 hc_bd => condSel_phase0_step hη hη_hi hc₀ hc₀_hi hc hs0 hs1 hc_bd
  set TMax : ℕ := Nat.ceil ((2 / 3 : ℝ) / (η * c₀ ^ 2 / 80)) + 1
  have hinv : ∀ t : ℕ, (∀ j < t, ((condSelGDStep η)^[j] (c₀, 0)).2 < 2 / 3) →
      let pt := (condSelGDStep η)^[t] (c₀, 0)
      c₀ ≤ pt.1 ∧ 0 ≤ pt.2 ∧ pt.2 ≤ 1 ∧ pt.1 ^ 2 ≤ c₀ ^ 2 + 3 * pt.2 ^ 2 := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro hlt
      have hp := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
      have hs := hstep_below _ _ hp.1 hp.2.1 (hlt t (Nat.lt_succ_self t)) hp.2.2.2
      rw [Function.iterate_succ_apply']
      exact ⟨hp.1.trans hs.1, hp.2.1.trans hs.2.1.le, hs.2.2.1, hs.2.2.2.1⟩
  have hex : ∃ T ≤ TMax, 2 / 3 ≤ ((condSelGDStep η)^[T] (c₀, 0)).2 := by
    by_contra hno; push_neg at hno
    have htele : ∀ k ≤ TMax, (k : ℝ) * (η * c₀ ^ 2 / 80) ≤
        ((condSelGDStep η)^[k] (c₀, 0)).2 := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hp := hinv k (fun j hj => hno j (by omega))
        have hs := hstep_below _ _ hp.1 hp.2.1 (hno k (by omega)) hp.2.2.2
        rw [Nat.cast_succ, Function.iterate_succ_apply']
        linarith [ih (by omega), hs.2.2.2.2.2.1]
    have hfin := htele TMax le_rfl
    have hstep_pos : 0 < η * c₀ ^ 2 / 80 := by positivity
    have hT_gt : (2 / 3 : ℝ) / (η * c₀ ^ 2 / 80) < (TMax : ℝ) := by
      dsimp only [TMax]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((2 / 3 : ℝ) / (η * c₀ ^ 2 / 80))]
    have hprod : (2 / 3 : ℝ) < (TMax : ℝ) * (η * c₀ ^ 2 / 80) := (div_lt_iff₀ hstep_pos).mp hT_gt
    linarith [hno TMax le_rfl]
  let T := Nat.find hex
  have hT_ge : 2 / 3 ≤ ((condSelGDStep η)^[T] (c₀, 0)).2 := (Nat.find_spec hex).2
  have hT_min : ∀ j < T, ((condSelGDStep η)^[j] (c₀, 0)).2 < 2 / 3 := fun j hj => by
    have := Nat.find_min hex hj; push_neg at this
    exact this (le_trans hj.le (Nat.find_spec hex).1)
  have hinvT := hinv T hT_min
  have hT_pos : 0 < T := by
    by_contra h0; push_neg at h0
    have : T = 0 := Nat.le_zero.mp h0
    rw [this] at hT_ge; simp at hT_ge; norm_num at hT_ge
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hT_pos.ne'
  have hp := hinv m (fun j hj => hT_min j (by omega))
  have hsm_lt : ((condSelGDStep η)^[m] (c₀, 0)).2 < 2 / 3 := hT_min m (by omega)
  have hst := hstep_below _ _ hp.1 hp.2.1 hsm_lt hp.2.2.2
  set cm := ((condSelGDStep η)^[m] (c₀, 0)).1
  set sm := ((condSelGDStep η)^[m] (c₀, 0)).2
  set pT := (condSelGDStep η)^[T] (c₀, 0)
  have hpT_eq : pT = condSelGDStep η (cm, sm) := by
    dsimp only [pT, cm, sm]; rw [hm, Function.iterate_succ_apply']
  have hds_le : pT.2 - sm ≤ 1 / 10 := by rw [hpT_eq]; exact hst.2.2.2.2.2.2.2
  have hsT_le : pT.2 ≤ 23 / 30 := by linarith
  have he23_hi : Real.exp (23 / 30 : ℝ) ≤ 2.16 := by
    have hb := Real.exp_bound (x := (23 / 30 : ℝ)) (by norm_num) (n := 5) (by norm_num)
    have habs := (abs_le.mp hb).2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, abs_of_pos (by norm_num : (0 : ℝ) < 23 / 30)] at habs
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
    rw [hf3, hf4, hf5] at habs; norm_num at habs; linarith
  have hαT_hi : condSelAlpha pT.2 ≤ 16 / 25 := by
    have hmo := condSelAlpha_mono_nonneg (show 0 ≤ pT.2 by linarith)
      (by norm_num : (0 : ℝ) ≤ 23 / 30) hsT_le
    have hsigT : sigmoid (23 / 30 : ℝ) ≤ 2.16 / 3.16 := by
      rw [sigmoid_eq_exp_div, div_le_div_iff₀ (by linarith [Real.exp_pos (23 / 30)]) (by norm_num)]
      linarith
    have he_neg : 1 + Real.exp (-2 * (23 / 30 : ℝ)) ≤ 1.22 := by
      have hlo : (4.55 : ℝ) ≤ Real.exp (23 / 15 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 15) 6
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
        rw [hf3, hf4, hf5] at hsum; norm_num at hsum; linarith
      rw [show -2 * (23 / 30 : ℝ) = -(23 / 15 : ℝ) by ring, Real.exp_neg]
      have : (Real.exp (23 / 15 : ℝ))⁻¹ ≤ 0.22 := by
        rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
      linarith
    exact hmo.trans (by unfold condSelAlpha silu; nlinarith [sigmoid_pos' (23 / 30 : ℝ)])
  have hrT_lo : (1 / 12 : ℝ) ≤ condSelTubeRadius pT.2 := by
    have he2 : Real.exp (2 * pT.2) ≤ 5 := by
      have h1 : Real.exp (2 * pT.2) ≤ Real.exp (23 / 15 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (23 / 15 : ℝ) = Real.exp (23 / 30 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (23 / 30)]
    unfold condSelTubeRadius
    rw [div_div, show (1 / 12 : ℝ) = 1 / 12 by rfl]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [he2])
  have hyT_bd : pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 := by
    have hcT_le : pT.1 ^ 2 ≤ (19 / 12 : ℝ) * (31 / 30 : ℝ) ^ 2 := by
      rw [hpT_eq]; dsimp only [condSelGDStep]; rw [condSelGradC_exact_factor]
      set ym := cm ^ 2 * condSelAlpha sm
      set zm := η * silu sm
      have hzm_hi : zm ≤ 1 / 18 := by
        have hsilu_hi := silu_le_two_thirds_mul hp.2.1 hsm_lt.le
        have hsilu_nn : 0 ≤ silu sm := by
          rcases eq_or_lt_of_le hp.2.1 with h0 | hsp
          · have hsm0 : sm = 0 := h0.symm; rw [hsm0, silu_zero']
          · exact (silu_pos_of_pos hsp).le
        exact (mul_le_mul hη_hi (by linarith only [hsilu_hi, hsm_lt] : silu sm ≤ 4 / 9)
          hsilu_nn (by norm_num)).trans (by norm_num)
      have hzm_nn : 0 ≤ zm := by
        rcases eq_or_lt_of_le hp.2.1 with h0 | hsp
        · have hsm0 : sm = 0 := h0.symm; dsimp only [zm]; rw [hsm0, silu_zero', mul_zero]
        · exact mul_nonneg hη.le (silu_pos_of_pos hsp).le
      have hym_lt : ym < 1 := hst.2.2.2.2.1
      have hcm2_hi : cm ^ 2 ≤ 19 / 12 := by
        have hc02 : c₀ ^ 2 ≤ 1 / 4 := by nlinarith only [hc₀, hc₀_hi]
        have hsm2 : sm ^ 2 ≤ 4 / 9 := by nlinarith only [hp.2.1, hsm_lt]
        linarith only [hp.2.2.2, hc02, hsm2]
      have hfac_eq : cm - η * (cm * silu sm * (ym - 1)) = cm * (1 + zm * (1 - ym)) := by
        dsimp only [zm]; ring
      rw [hfac_eq, mul_pow]
      have hym_nn : 0 ≤ ym := by
        have hα_nn : 0 ≤ condSelAlpha sm := by
          unfold condSelAlpha
          refine mul_nonneg ?_ (by linarith [Real.exp_pos (-2 * sm)])
          rcases eq_or_lt_of_le hp.2.1 with h0 | hsp
          · have hsm0 : sm = 0 := h0.symm; rw [hsm0, silu_zero']
          · exact (silu_pos_of_pos hsp).le
        exact mul_nonneg (sq_nonneg cm) hα_nn
      by_cases h1 : cm ^ 2 ≤ 1
      · have hzy : zm * (1 - ym) ≤ 1 / 18 :=
          (mul_le_mul hzm_hi (by linarith only [hym_nn] : 1 - ym ≤ 1)
            (by linarith only [hym_lt]) (by norm_num)).trans (by norm_num)
        have hsq : (1 + zm * (1 - ym)) ^ 2 ≤ (19 / 18 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [mul_nonneg hzm_nn (show 0 ≤ 1 - ym by linarith only [hym_lt])])
            (by linarith only [hzy]) 2
        exact (mul_le_mul h1 hsq (sq_nonneg _) zero_le_one).trans (by norm_num)
      · push_neg at h1
        have hsm_half : (1 / 2 : ℝ) ≤ sm := by
          have hc02 : c₀ ^ 2 ≤ 1 / 4 := by nlinarith only [hc₀, hc₀_hi]
          have hsm2 : (1 / 4 : ℝ) ≤ sm ^ 2 := by linarith only [h1, hp.2.2.2, hc02]
          by_contra hlt; push_neg at hlt
          have : sm ^ 2 < 1 / 4 := by nlinarith only [hp.2.1, hlt]
          linarith only [hsm2, this]
        have hαm_lo : (2 / 5 : ℝ) ≤ condSelAlpha sm := by
          have hmo := condSelAlpha_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith only [hsm_half])) hsm_half
          have he12_lo : (1.6 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
            have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
            rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 by rw [← Real.exp_nat_mul]; norm_num] at he1
            by_contra hc; push_neg at hc; nlinarith only [Real.exp_pos (1 / 2 : ℝ), he1, hc]
          have hsig12 : (3 / 5 : ℝ) ≤ sigmoid (1 / 2 : ℝ) := by
            rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos (1 / 2)])]
            linarith only [he12_lo]
          have he_neg : (1 / 3 : ℝ) ≤ Real.exp (-2 * (1 / 2 : ℝ)) := by
            rw [show -2 * (1 / 2 : ℝ) = -1 by ring, Real.exp_neg,
              show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
            exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 3) (Real.exp_pos 1)).mpr
              (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
          have hα12 : (2 / 5 : ℝ) ≤ condSelAlpha (1 / 2 : ℝ) := by
            unfold condSelAlpha silu
            have hm := mul_le_mul (by linarith only [hsig12] : (3 / 10 : ℝ) ≤ (1 / 2) * sigmoid (1 / 2))
              (by linarith only [he_neg] : (4 / 3 : ℝ) ≤ 1 + Real.exp (-2 * (1 / 2)))
              (by norm_num) (by positivity)
            exact (show (2 / 5 : ℝ) = (3 / 10) * (4 / 3) by norm_num).symm ▸ hm
          exact hα12.trans hmo
        have hym_lo : (2 / 5 : ℝ) ≤ ym := by
          dsimp only [ym]
          calc (2 / 5 : ℝ) = 1 * (2 / 5) := by norm_num
            _ ≤ cm ^ 2 * condSelAlpha sm := mul_le_mul h1.le hαm_lo (by norm_num) (sq_nonneg cm)
        have hzy : zm * (1 - ym) ≤ 1 / 30 :=
          (mul_le_mul hzm_hi (by linarith only [hym_lo] : 1 - ym ≤ 3 / 5)
            (by linarith only [hym_lt]) (by norm_num)).trans (by norm_num)
        have hsq : (1 + zm * (1 - ym)) ^ 2 ≤ (31 / 30 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by linarith only [mul_nonneg hzm_nn (show 0 ≤ 1 - ym by linarith only [hym_lt])])
            (by linarith only [hzy]) 2
        exact mul_le_mul hcm2_hi hsq (sq_nonneg _) (by norm_num)
    have hαT_nn : 0 ≤ condSelAlpha pT.2 := by
      unfold condSelAlpha
      exact mul_nonneg (silu_pos_of_pos (by linarith only [hT_ge])).le (by linarith [Real.exp_pos (-2 * pT.2)])
    exact (mul_le_mul hcT_le hαT_hi hαT_nn (by norm_num)).trans (by linarith only [hrT_lo])
  exact ⟨T, hT_ge, hsT_le, hinvT.1, hyT_bd, fun t ht =>
    let hpt := hinv t (fun j hj => hT_min j (lt_trans hj ht))
    let hs := hstep_below _ _ hpt.1 hpt.2.1 (hT_min t ht) hpt.2.2.2
    ⟨hpt.1, hpt.2.1, hT_min t ht, hs.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩⟩

/-! ### 3. Phase 1: `2 / 3 ≤ s_t < 4` Enters `[1, 1 + q_t / 2]` Strictly Before `s = 4` -/

private lemma one_sub_two_z_ge_phase1 {η s : ℝ} (hη_hi : η ≤ 1 / 8) (hs0 : 0 ≤ s) (hs1 : s ≤ 4) :
    (s ≤ 3 → (1 / 4 : ℝ) ≤ 1 - 2 * (η * silu s)) ∧
    (3 ≤ s → 1 / (1 + Real.exp 4) ≤ 1 - 2 * (η * silu s)) := by
  have hsilu_nn : 0 ≤ silu s := by unfold silu; exact mul_nonneg hs0 (sigmoid_pos' s).le
  constructor
  · intro hs3
    have hsilu : silu s ≤ 3 := by unfold silu; nlinarith [sigmoid_lt_one' s]
    nlinarith [mul_le_mul_of_nonneg_right hη_hi hsilu_nn]
  · intro _
    have hsig4 : sigmoid s ≤ sigmoid 4 := by
      unfold sigmoid
      exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (show -4 ≤ -s by linarith)])
    have h1m : 1 - sigmoid 4 = 1 / (1 + Real.exp 4) := by
      rw [sigmoid_eq_exp_div]; field_simp [(show 1 + Real.exp 4 ≠ 0 by positivity)]; ring
    have hsilu_le : silu s ≤ 4 * (1 - 1 / (1 + Real.exp 4)) := by
      unfold silu; nlinarith [sigmoid_pos' s]
    nlinarith [mul_le_mul_of_nonneg_right hη_hi hsilu_nn]

private lemma condSel_phase1_lin_c {s : ℝ} (hs0 : 2 / 3 ≤ s) (hs1 : s < 4) :
    let B : ℝ := if s ≤ 4 / 5 then 1 / s else 1 / s + 1 / 10
    let q : ℝ := 1 / (1 + Real.exp (2 * s))
    (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
      (1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s)) ≤ silu s := by
  intro B q
  have hs_pos : 0 < s := by linarith only [hs0]
  have hq_le : q ≤ 11 / 50 := by
    have he2 : (1.9 : ℝ) ^ 2 ≤ Real.exp (2 * s) := by
      rw [show Real.exp (2 * s) = Real.exp s ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      have hes := exp_two_thirds_bounds.1.trans (Real.exp_le_exp.mpr hs0)
      nlinarith only [hes]
    have h1 : 1 / (1 + Real.exp (2 * s)) ≤ 1 / (1 + (1.9 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [he2])
    exact h1.trans (by norm_num)
  have hinv_pos : 0 < 1 / (1 + Real.exp (-2 * s)) := by positivity
  have hinv_hi : 1 / (1 + Real.exp (-2 * s)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.exp_pos (-2 * s)]) (by positivity)
  have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> positivity
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  by_cases h1 : s ≤ 1
  · have hα_lo := condSelAlphaDeriv_div_ge_sub_tenth hs0
    have hinv_s : 1 / (1 + Real.exp (-2 * s)) ≤ 9 / 10 := by
      have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he2 : Real.exp (2 * s) ≤ 8 := by
        have hle : Real.exp (2 * s) ≤ Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith only [h1])
        have hsq : Real.exp 1 ^ 2 ≤ (2.72 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2
        linarith only [hle, hsq]
      have hn : (1 / 8 : ℝ) ≤ Real.exp (-2 * s) := by
        rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num]
        exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 8) (Real.exp_pos _)).mpr he2
      have hdiv : 1 / (1 + Real.exp (-2 * s)) ≤ 1 / (1 + 1 / 8 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
      exact hdiv.trans (by norm_num)
    have h1mf_nn : 0 ≤ 1 - (1 / 2 : ℝ) * (1 / s - 1 / 10) := by
      have : 1 / s ≤ 3 / 2 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith only [hs0]
      linarith only [this]
    by_cases h8 : s ≤ 4 / 5
    · have hB8 : B = 1 / s := by dsimp only [B]; rw [if_pos h8]
      have hinv_8 : 1 / (1 + Real.exp (-2 * s)) ≤ 5 / 6 := by
        have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have he8 : Real.exp (8 / 5 : ℝ) ^ 5 = Real.exp 1 ^ 8 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have he1_8 : Real.exp 1 ^ 8 ≤ (5 : ℝ) ^ 5 :=
          (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 8).trans (by norm_num)
        have he8_5 : Real.exp (8 / 5 : ℝ) ≤ 5 := by
          by_contra hgt; push_neg at hgt
          have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : 5 ≠ 0)
          linarith only [he8, he1_8, this]
        have he2s : Real.exp (2 * s) ≤ 5 :=
          (Real.exp_le_exp.mpr (by linarith only [h8])).trans he8_5
        have hn : (1 / 5 : ℝ) ≤ Real.exp (-2 * s) := by
          rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, show (1 / 5 : ℝ) = (5 : ℝ)⁻¹ by norm_num]
          exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 5) (Real.exp_pos _)).mpr he2s
        have hdiv : 1 / (1 + Real.exp (-2 * s)) ≤ 1 / (1 + 1 / 5 : ℝ) :=
          one_div_le_one_div_of_le (by norm_num) (by linarith only [hn])
        exact hdiv.trans (by norm_num)
      have hsilu23 : (43 / 100 : ℝ) ≤ silu s := by
        have he23 := exp_two_thirds_bounds.1
        have hsig23 : (19 / 29 : ℝ) ≤ sigmoid (2 / 3) := by
          rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos (2 / 3)])]
          linarith only [he23]
        exact (show (43 / 100 : ℝ) ≤ silu (2 / 3) by unfold silu; linarith only [hsig23]).trans
          (silu_mono_nonneg (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hs_pos.le) hs0)
      have h54 : (5 / 4 : ℝ) ≤ 1 / s := by rw [div_le_div_iff₀ (by norm_num) hs_pos]; linarith only [h8]
      have hquad : (167 / 100 * (1 / s) + 11 / 50) * (1 / 2 : ℝ) * (5 / 6) *
          (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) ≤ 43 / 100 := by
        set x : ℝ := 1 / s - 5 / 4
        have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [h54]
        have hrew : (167 / 100 * (1 / s) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) =
            (167 / 100 * (5 / 4) + 11 / 50) * (1 - (1 / 2 : ℝ) * (5 / 4 - 1 / 10)) -
              (444 / 1000 : ℝ) * x - (167 / 200 : ℝ) * x ^ 2 := by
          have : 1 / s = x + 5 / 4 := by dsimp only [x]; ring
          rw [this]; ring
        have hpoly : (167 / 100 * (1 / s) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) ≤
            (167 / 100 * (5 / 4) + 11 / 50) * (1 - (1 / 2 : ℝ) * (5 / 4 - 1 / 10)) := by
          rw [hrew]; linarith only [hx0, sq_nonneg x]
        linarith only [hpoly]
      have hfac1 : (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) ≤
          (167 / 100 * (1 / s) + 11 / 50) * (1 / 2 : ℝ) * (5 / 6) := by
        rw [hB8]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (by norm_num))
          hinv_8 hinv_pos.le (by positivity)
      have hfac2 : 1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s) ≤
          1 - (1 / 2 : ℝ) * (1 / s - 1 / 10) := by linarith only [hα_lo]
      have hlhs_nn : 0 ≤ (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) := by
        positivity
      exact (mul_le_mul_of_nonneg_left hfac2 hlhs_nn).trans
        ((mul_le_mul_of_nonneg_right hfac1 h1mf_nn).trans (hquad.trans hsilu23))
    · push_neg at h8
      have he8 : (2.22 : ℝ) ≤ Real.exp (4 / 5 : ℝ) := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hsum
        have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
        have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
        rw [hf3, hf4] at hsum; norm_num at hsum; linarith only [hsum]
      have hsig8 : (222 / 322 : ℝ) ≤ sigmoid (4 / 5 : ℝ) := by
        rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos (4 / 5)])]
        linarith only [he8]
      have hsilu8 : (11 / 20 : ℝ) ≤ silu s :=
        (show (11 / 20 : ℝ) ≤ silu (4 / 5 : ℝ) by unfold silu; linarith only [hsig8]).trans
          (silu_mono_nonneg (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hs_pos.le) h8.le)
      have hB8 : B = 1 / s + 1 / 10 := by dsimp only [B]; rw [if_neg (by linarith only [h8])]
      have h1s : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs_pos]; linarith only [h1]
      have hquad : (167 / 100 * (1 / s + 1 / 10) + 11 / 50) * (1 / 2 : ℝ) * (9 / 10) *
          (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) ≤ 11 / 20 := by
        set x : ℝ := 1 / s - 1
        have hx0 : 0 ≤ x := by dsimp only [x]; linarith only [h1s]
        have hrew : (167 / 100 * (1 / s + 1 / 10) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) =
            (167 / 100 * (1 + 1 / 10) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 - 1 / 10)) -
              (11 / 100 : ℝ) * x - (167 / 200 : ℝ) * x ^ 2 := by
          have : 1 / s = x + 1 := by dsimp only [x]; ring
          rw [this]; ring
        have hpoly : (167 / 100 * (1 / s + 1 / 10) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 / s - 1 / 10)) ≤
            (167 / 100 * (1 + 1 / 10) + 11 / 50) * (1 - (1 / 2 : ℝ) * (1 - 1 / 10)) := by
          rw [hrew]; linarith only [hx0, sq_nonneg x]
        linarith only [hpoly]
      have hfac1 : (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) ≤
          (167 / 100 * (1 / s + 1 / 10) + 11 / 50) * (1 / 2 : ℝ) * (9 / 10) := by
        rw [hB8]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (by norm_num))
          hinv_s hinv_pos.le (by positivity)
      have hfac2 : 1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s) ≤
          1 - (1 / 2 : ℝ) * (1 / s - 1 / 10) := by linarith only [hα_lo]
      have hlhs_nn : 0 ≤ (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) := by
        positivity
      exact (mul_le_mul_of_nonneg_left hfac2 hlhs_nn).trans
        ((mul_le_mul_of_nonneg_right hfac1 h1mf_nn).trans (hquad.trans hsilu8))
  · push_neg at h1
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hsig1 : (7 / 10 : ℝ) ≤ sigmoid 1 := by
      rw [sigmoid_eq_exp_div, le_div_iff₀ (by linarith [Real.exp_pos 1])]; linarith only [he1]
    have hsilu1 : (7 / 10 : ℝ) ≤ silu s :=
      (show (7 / 10 : ℝ) ≤ silu 1 by unfold silu; linarith only [hsig1]).trans
        (silu_mono_nonneg (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr hs_pos.le) h1.le)
    have hB1 : B ≤ 11 / 10 := by
      dsimp only [B]; rw [if_neg (by linarith only [h1])]
      linarith only [div_le_one_of_le₀ h1.le hs_pos.le]
    have hq1 : q ≤ 1 / 8 := by
      have he2 : (7 : ℝ) ≤ Real.exp (2 * s) := by
        have hle := Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 2 * s by linarith only [h1])
        have hsq : (2.718 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) he1.le 2
        rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num] at hle
        linarith only [hle, hsq]
      dsimp only [q]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) (by linarith only [he2])
    have hα1 := condSelAlphaDeriv_div_gt_inv h1.le
    have hfac1 : (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) ≤ 1 := by
      have hcoef : 167 / 100 * B + q ≤ 2 := by linarith only [hB1, hq1]
      calc (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))
          ≤ 2 * (1 / 2 : ℝ) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoef (by norm_num)) hinv_hi hinv_pos.le (by norm_num)
        _ = 1 := by norm_num
    have hlhs_nn : 0 ≤ (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) := by
      positivity
    by_cases h54 : s ≤ 5 / 4
    · have h45 : (4 / 5 : ℝ) ≤ 1 / s := by rw [div_le_div_iff₀ (by norm_num) hs_pos]; linarith only [h54]
      have hfac2 : 1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s) ≤ 3 / 5 := by
        linarith only [hα1, h45]
      exact (mul_le_mul_of_nonneg_left hfac2 hlhs_nn).trans
        ((mul_le_mul_of_nonneg_right hfac1 (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans (by linarith only [hsilu1]))
    · push_neg at h54
      have hsig_s : (7 / 10 : ℝ) ≤ sigmoid s := by
        refine hsig1.trans ?_
        unfold sigmoid
        exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (show -s ≤ -1 by linarith only [h1])])
      have hsilu54 : (7 / 8 : ℝ) ≤ silu s := by
        unfold silu
        exact (show (7 / 8 : ℝ) = (5 / 4) * (7 / 10) by norm_num) ▸
          mul_le_mul h54.le hsig_s (by norm_num) hs_pos.le
      have h14 : (1 / 4 : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs_pos hs1.le
      have hfac2 : 1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s) ≤ 7 / 8 := by
        linarith only [hα1, h14]
      exact (mul_le_mul_of_nonneg_left hfac2 hlhs_nn).trans
        ((mul_le_mul_of_nonneg_right hfac1 (by norm_num : (0 : ℝ) ≤ 7 / 8)).trans (by linarith only [hsilu54]))

set_option maxHeartbeats 1200000 in
private lemma condSel_phase1_step {η c s : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc : 0 < c) (hs0 : 2 / 3 ≤ s) (hs1 : s < 4)
    (hy_hi : c ^ 2 * condSelAlpha s ≤ 1 + condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s < 0 ∧
    (1 ≤ c ^ 2 * condSelAlpha s → condSelGradS c s ≤ -q / 24) ∧
    p₁.1 ^ 2 * condSelAlpha p₁.2 ≤ 1 + condSelTubeRadius p₁.2 ∧
    (1 ≤ c ^ 2 * condSelAlpha s → 1 ≤ p₁.1 ^ 2 * condSelAlpha p₁.2) := by
  intro p₁ q
  have hs_pos : 0 < s := by linarith
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hBs_eq : condSelTubeRadius s = q / 2 := by
    dsimp only [condSelTubeRadius, q]; rw [div_div, mul_comm]
  have hq_le : q ≤ 11 / 50 := by
    have he2 : (1.9 : ℝ) ^ 2 ≤ Real.exp (2 * s) := by
      rw [show Real.exp (2 * s) = Real.exp s ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [exp_two_thirds_bounds.1.trans (Real.exp_le_exp.mpr hs0)]
    have h1 : 1 / (1 + Real.exp (2 * s)) ≤ 1 / (1 + (1.9 : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact h1.trans (by norm_num)
  set y : ℝ := c ^ 2 * condSelAlpha s
  have hy_pos : 0 < y := mul_pos (sq_pos_of_pos hc) hα_pos
  have hy_le : y ≤ 1 + q / 2 := by rwa [hBs_eq] at hy_hi
  set z : ℝ := η * silu s
  have hz_pos : 0 < z := mul_pos hη (silu_pos_of_pos hs_pos)
  have hsilu_lo : (2 / 5 : ℝ) ≤ silu s :=
    condSelAlpha_stage_bounds.2.1.trans (silu_mono_nonneg (by norm_num) hs_pos.le hs0)
  have h12z := one_sub_two_z_ge_phase1 hη_hi hs_pos.le hs1.le
  have hz_lt_half : z < 1 / 2 := by
    by_cases h3 : s ≤ 3
    · linarith [h12z.1 h3]
    · push_neg at h3
      linarith [h12z.2 h3.le, show 0 < 1 / (1 + Real.exp 4) by positivity]
  have hαd_pos : 0 < condSelAlphaDeriv s / condSelAlpha s :=
    div_pos (condSelAlphaDeriv_pos hs_pos) hα_pos
  have hαd_le : condSelAlphaDeriv s / condSelAlpha s ≤ 1 / s + 1 / 10 :=
    condSelAlphaDeriv_div_le_phase1 hs0
  have hαd_le_16 : condSelAlphaDeriv s / condSelAlpha s ≤ 8 / 5 := by
    have : 1 / s ≤ 3 / 2 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    linarith
  have hinv_pos : 0 < 1 / (1 + Real.exp (-2 * s)) := by positivity
  have hinv_hi : 1 / (1 + Real.exp (-2 * s)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.exp_pos (-2 * s)]) (by positivity)
  have hinv_lo : (3 / 4 : ℝ) ≤ 1 / (1 + Real.exp (-2 * s)) := by
    have he : (3.6 : ℝ) ≤ Real.exp (2 * s) := by
      rw [show Real.exp (2 * s) = Real.exp s ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith [exp_two_thirds_bounds.1.trans (Real.exp_le_exp.mpr hs0)]
    have hn : Real.exp (-2 * s) ≤ 1 / 3 := by
      rw [show -2 * s = -(2 * s) by ring, Real.exp_neg, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
      exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 3)).mpr (by linarith)
    exact (show (3 / 4 : ℝ) = 1 / (1 + 1 / 3) by norm_num) ▸
      one_div_le_one_div_of_le (by positivity) (by linarith)
  have hgs_eq := condSelGradS_eq_fac (c := c) hs_pos
  have hgs_hi_ge1 : 1 ≤ y → condSelGradS c s ≤ -q / 24 := fun hy1 => by
    rw [hgs_eq]; dsimp only [y, q]
    set d : ℝ := y - 1
    have hd0 : 0 ≤ d := by linarith
    have hd1 : d ≤ q / 2 := by linarith
    have hprod_le : (1 + d) * d * (condSelAlphaDeriv s / condSelAlpha s) ≤ (17 / 20 : ℝ) * q := by
      have hα_bd1 : condSelAlphaDeriv s / condSelAlpha s ≤ 3 / 2 := by
        by_cases h86 : s ≤ 43 / 50
        · have h1 := condSelAlphaDeriv_div_le_sub_of_le_86 hs0 h86
          have h2 : 1 / s ≤ 3 / 2 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
          linarith
        · push_neg at h86
          have h2 : 1 / s ≤ 50 / 43 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
          linarith
      have h1d : (1 + d) * d ≤ (111 / 100 : ℝ) * (q / 2) := by
        have h1 : 1 + d ≤ 111 / 100 := by linarith
        exact mul_le_mul h1 hd1 hd0 (by norm_num)
      calc (1 + d) * d * (condSelAlphaDeriv s / condSelAlpha s)
          ≤ (111 / 100 : ℝ) * (q / 2) * (3 / 2) :=
            mul_le_mul h1d hα_bd1 hαd_pos.le (by positivity)
        _ = (333 / 400 : ℝ) * q := by ring
        _ ≤ (17 / 20 : ℝ) * q := by linarith
    have hsq : d ^ 2 ≤ (1 / 40 : ℝ) := by
      have : d ≤ 11 / 100 := by linarith
      nlinarith
    have hbr : q * (d ^ 2 - 1) + (1 + d) * d * (condSelAlphaDeriv s / condSelAlpha s) ≤ -(1 / 8 : ℝ) * q := by
      have h1 : q * d ^ 2 ≤ (1 / 40 : ℝ) * q := by nlinarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hinv_pos.le)
    rw [show (c ^ 2 * condSelAlpha s - 1) ^ 2 = d ^ 2 by dsimp only [d, y],
      show c ^ 2 * condSelAlpha s * (c ^ 2 * condSelAlpha s - 1) = (1 + d) * d by dsimp only [d, y]; ring]
    have h3 : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * (-(1 / 8 : ℝ) * q) ≤ -q / 24 := by
      nlinarith
    linarith
  have hgs_neg : condSelGradS c s < 0 := by
    rcases le_or_gt 1 y with hy1 | hy1
    · exact lt_of_le_of_lt (hgs_hi_ge1 hy1) (by linarith)
    · rw [hgs_eq]
      have h1 : q * ((y - 1) ^ 2 - 1) < 0 := mul_neg_of_pos_of_neg hq_pos (by nlinarith)
      have h2 : y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy_pos (by linarith)) hαd_pos
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  have hc1_eq : p₁.1 = c * (1 - z * (y - 1)) := by
    dsimp only [p₁, condSelGDStep, z, y]; rw [condSelGradC_exact_factor]; ring
  have hc1_pos : 0 < p₁.1 := by rw [hc1_eq]; exact mul_pos hc (by nlinarith)
  have hs1_gt : s < p₁.2 := by dsimp only [p₁, condSelGDStep]; linarith [mul_pos hη (neg_pos.mpr hgs_neg)]
  set Δs : ℝ := p₁.2 - s
  have hΔs_pos : 0 < Δs := by linarith
  have hΔs_eq : Δs = -η * condSelGradS c s := by dsimp only [Δs, p₁, condSelGDStep]; ring
  set r : ℝ := condSelAlpha p₁.2 / condSelAlpha s
  have hy1_eq : p₁.1 ^ 2 * condSelAlpha p₁.2 = y * (1 - z * (y - 1)) ^ 2 * r := by
    rw [hc1_eq]; dsimp only [y, r]; field_simp [hα_pos.ne']
  have hrat_lo : 1 ≤ r :=
    (one_le_div hα_pos).mpr (condSelAlpha_mono_nonneg hs_pos.le (show 0 ≤ p₁.2 by linarith) hs1_gt.le)
  have hrat_exp_le : ∀ B : ℝ, (∀ t ∈ Set.Icc s p₁.2, condSelAlphaDeriv t / condSelAlpha t ≤ B) →
      r ≤ Real.exp (B * Δs) := fun B hB => by
    let g : ℝ → ℝ := fun t => Real.log (condSelAlpha t) - B * t
    have hdg : ∀ t ∈ Set.Icc s p₁.2, HasDerivAt g (condSelAlphaDeriv t / condSelAlpha t - B) t :=
      fun t ht => ((hasDerivAt_condSelAlpha t).log (condSelAlpha_pos (by linarith [ht.1])).ne').sub
        (((hasDerivAt_id t).const_mul B).congr_deriv (mul_one B))
    have hanti : AntitoneOn g (Set.Icc s p₁.2) :=
      antitoneOn_of_deriv_nonpos (convex_Icc s p₁.2)
        (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by rw [(hdg t (interior_subset ht)).deriv]; linarith [hB t (interior_subset ht)])
    have hlog := hanti ⟨le_rfl, hs1_gt.le⟩ ⟨hs1_gt.le, le_rfl⟩ hs1_gt.le
    dsimp only [g] at hlog
    have hlog_le : Real.log r ≤ B * Δs := by
      dsimp only [r, Δs]; rw [Real.log_div (condSelAlpha_pos (by linarith)).ne' hα_pos.ne']; linarith
    calc r = Real.exp (Real.log r) := (Real.exp_log (div_pos (condSelAlpha_pos (by linarith)) hα_pos)).symm
      _ ≤ Real.exp (B * Δs) := Real.exp_le_exp.mpr hlog_le
  have hq1_lo : q * (1 - 2 * Δs) ≤ 1 / (1 + Real.exp (2 * p₁.2)) := by
    have he : 1 + Real.exp (2 * p₁.2) ≤ Real.exp (2 * Δs) * (1 + Real.exp (2 * s)) := by
      have hm : Real.exp (2 * p₁.2) = Real.exp (2 * Δs) * Real.exp (2 * s) := by
        rw [← Real.exp_add]; congr 1; dsimp only [Δs]; ring
      rw [hm]; nlinarith [Real.add_one_le_exp (2 * Δs)]
    have h1 : 1 / (Real.exp (2 * Δs) * (1 + Real.exp (2 * s))) ≤ 1 / (1 + Real.exp (2 * p₁.2)) :=
      one_div_le_one_div_of_le (by positivity) he
    have h2 : 1 - 2 * Δs ≤ Real.exp (-2 * Δs) := by linarith [Real.add_one_le_exp (-2 * Δs)]
    have h3 : q * (1 - 2 * Δs) ≤ 1 / (Real.exp (2 * Δs) * (1 + Real.exp (2 * s))) := by
      have hrew : 1 / (Real.exp (2 * Δs) * (1 + Real.exp (2 * s))) = q * Real.exp (-2 * Δs) := by
        dsimp only [q]; rw [show -2 * Δs = -(2 * Δs) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos (2 * Δs)).ne', (show 1 + Real.exp (2 * s) ≠ 0 by positivity)]
      rw [hrew]; exact mul_le_mul_of_nonneg_left h2 hq_pos.le
    exact h3.trans h1
  have hB1_lo : (q / 2) * (1 - 2 * Δs) ≤ condSelTubeRadius p₁.2 := by
    rw [show condSelTubeRadius p₁.2 = (1 / (1 + Real.exp (2 * p₁.2))) / 2 by
      unfold condSelTubeRadius; rw [div_div, mul_comm]]
    linarith
  have hΔs_rough : Δs ≤ (1 / 2 : ℝ) * η * (q + 2 / 5) := by
    rw [hΔs_eq, hgs_eq]
    have h1 : -q ≤ q * ((y - 1) ^ 2 - 1) := by
      have := mul_nonneg hq_pos.le (sq_nonneg (y - 1)); linarith
    have h2 : -(2 / 5 : ℝ) ≤ y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
      rcases le_or_gt 1 y with hy1 | hy1
      · have hnn : 0 ≤ y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) :=
          mul_nonneg (mul_nonneg hy_pos.le (by linarith)) hαd_pos.le
        linarith
      · have hyq : -(1 / 4 : ℝ) ≤ y * (y - 1) := by nlinarith [sq_nonneg (y - 1 / 2)]
        have hstep1 : -(1 / 4 : ℝ) * (8 / 5) ≤ y * (y - 1) * (8 / 5) :=
          mul_le_mul_of_nonneg_right hyq (by norm_num)
        have hstep2 : y * (y - 1) * (8 / 5) ≤ y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) :=
          mul_le_mul_of_nonpos_left hαd_le_16 (mul_nonpos_of_nonneg_of_nonpos hy_pos.le (by linarith))
        linarith
    have hbr : -(q + 2 / 5) ≤ q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
      linarith
    have hmul : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * (-(q + 2 / 5)) ≤
        (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
          (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s)) :=
      mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num) hinv_pos.le)
    have hlo_inv : -(1 / 2 : ℝ) * (q + 2 / 5) ≤
        (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) * (-(q + 2 / 5)) := by
      have := mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hinv_hi (by norm_num : (0 : ℝ) ≤ 1 / 2))
        (show -(q + 2 / 5) ≤ 0 by linarith)
      linarith
    have hηm := mul_le_mul_of_nonneg_left (hlo_inv.trans hmul) hη.le
    dsimp only [y, q] at hηm ⊢
    linarith
  set B : ℝ := if s ≤ 4 / 5 then 1 / s else 1 / s + 1 / 10
  have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> positivity
  have hα_bd : ∀ t ∈ Set.Icc s p₁.2, condSelAlphaDeriv t / condSelAlpha t ≤ B := by
    intro t ht
    have ht_lo : 2 / 3 ≤ t := hs0.trans ht.1
    have h1t : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs_pos ht.1
    dsimp only [B]; split_ifs with h8
    · have hΔ6 : Δs ≤ 6 / 100 := by
        have hm := mul_le_mul hη_hi (show q + 2 / 5 ≤ 31 / 50 by linarith) (by linarith) (by norm_num)
        linarith
      exact (condSelAlphaDeriv_div_le_sub_of_le_86 ht_lo (by linarith [ht.2])).trans h1t
    · exact (condSelAlphaDeriv_div_le_phase1 ht_lo).trans (by linarith)
  have hB_hi : B ≤ 3 / 2 := by
    dsimp only [B]; split_ifs with h8
    · rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    · push_neg at h8
      have : 1 / s ≤ 5 / 4 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
      linarith
  have hBd_upper : p₁.1 ^ 2 * condSelAlpha p₁.2 ≤ 1 + condSelTubeRadius p₁.2 ∧
      (1 ≤ y → 1 ≤ p₁.1 ^ 2 * condSelAlpha p₁.2) := by
    rw [hy1_eq]
    rcases le_or_gt 1 y with hy1 | hy1
    · set d : ℝ := y - 1
      have hd0 : 0 ≤ d := by linarith
      have hd1 : d ≤ q / 2 := by linarith
      have hg_eq : y * (1 - z * (y - 1)) ^ 2 =
          1 + (1 - 2 * z) * d - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3 := by
        have : y = 1 + d := by dsimp only [d]; ring
        rw [this, show 1 + d - 1 = d by ring]; ring
      have hlo : 1 ≤ y * (1 - z * (y - 1)) ^ 2 * r := by
        have hgap : 2 * z * d ≤ 1 - 2 * z := by
          have h2zd : 2 * z * d ≤ q / 2 := by
            calc 2 * z * d
                ≤ 1 * (q / 2) := mul_le_mul (by linarith only [hz_lt_half]) hd1 hd0 zero_le_one
              _ = q / 2 := one_mul _
          by_cases h3 : s ≤ 3
          · linarith only [h2zd, hq_le, h12z.1 h3]
          · push_neg at h3
            have hq3 : q ≤ 1 / (1 + Real.exp 6) :=
              one_div_le_one_div_of_le (by positivity)
                (by linarith [Real.exp_le_exp.mpr (show 6 ≤ 2 * s by linarith)])
            have hq4 : q ≤ 1 / (1 + Real.exp 4) :=
              hq3.trans (one_div_le_one_div_of_le (by positivity)
                (by linarith [Real.exp_lt_exp.mpr (by norm_num : (4 : ℝ) < 6)]))
            linarith only [h2zd, hq_pos, hq4, h12z.2 h3.le]
        have hg_ge1 : 1 ≤ y * (1 - z * (y - 1)) ^ 2 := by
          rw [hg_eq]
          have h3 : 0 ≤ z ^ 2 * d ^ 3 := by positivity
          have hlin_d : z * (2 - z) * d ^ 2 ≤ (2 * z * d) * d := by
            have h1 : z * (2 - z) ≤ 2 * z := by nlinarith only [sq_nonneg z]
            calc z * (2 - z) * d ^ 2
                = z * (2 - z) * d * d := by ring
              _ ≤ 2 * z * d * d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hd0) hd0
          have hquad : 0 ≤ ((1 - 2 * z) - 2 * z * d) * d := mul_nonneg (by linarith only [hgap]) hd0
          linarith only [h3, hlin_d, hquad]
        exact one_le_mul_of_one_le_of_one_le hg_ge1 hrat_lo
      have hΔs_hi_d : Δs ≤ (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s))) *
          (q - d * (condSelAlphaDeriv s / condSelAlpha s)) := by
        rw [hΔs_eq, hgs_eq]
        have hbr : -(q - d * (condSelAlphaDeriv s / condSelAlpha s)) ≤
            q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
          rw [show (y - 1) ^ 2 = d ^ 2 by dsimp only [d],
            show y * (y - 1) = (1 + d) * d by dsimp only [d]; ring]
          have hdiff : q * (d ^ 2 - 1) + (1 + d) * d * (condSelAlphaDeriv s / condSelAlpha s) -
              -(q - d * (condSelAlphaDeriv s / condSelAlpha s)) =
              d ^ 2 * (q + condSelAlphaDeriv s / condSelAlpha s) := by ring
          have hnn : 0 ≤ d ^ 2 * (q + condSelAlphaDeriv s / condSelAlpha s) :=
            mul_nonneg (sq_nonneg d) (add_nonneg hq_pos.le hαd_pos.le)
          linarith only [hdiff, hnn]
        have hcoeff_nn : 0 ≤ η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) :=
          mul_nonneg hη.le (mul_nonneg (by norm_num) hinv_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hbr hcoeff_nn
        have hl : -η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
              (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))) =
            -(η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) *
              (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))) := by ring
        have hr : -(η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) *
              -(q - d * (condSelAlphaDeriv s / condSelAlpha s))) =
            (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s))) *
              (q - d * (condSelAlphaDeriv s / condSelAlpha s)) := by ring
        linarith only [hmul, hl, hr]
      have hΔs_hi : Δs ≤ (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s))) * q := by
        have hsub : q - d * (condSelAlphaDeriv s / condSelAlpha s) ≤ q := by
          linarith only [mul_nonneg hd0 hαd_pos.le]
        have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s))) :=
          mul_nonneg (mul_nonneg (by norm_num) hη.le) hinv_pos.le
        exact hΔs_hi_d.trans (mul_le_mul_of_nonneg_left hsub hcoeff_nn)
      have hBΔs_le : B * Δs ≤ 1 / 2 := by
        have hΔ_le : Δs ≤ 1 / 3 := by
          have h1 : (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s))) ≤ 1 / 16 := by
            calc (1 / 2 : ℝ) * η * (1 / (1 + Real.exp (-2 * s)))
                ≤ (1 / 2 : ℝ) * (1 / 8) * 1 :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hinv_hi hinv_pos.le (by norm_num)
              _ = 1 / 16 := by norm_num
          exact hΔs_hi.trans ((mul_le_mul h1 hq_le hq_pos.le (by norm_num)).trans (by norm_num))
        exact (mul_le_mul hB_hi hΔ_le hΔs_pos.le (by norm_num)).trans (by norm_num)
      have hr_hi : r ≤ 1 + (3 / 2 : ℝ) * B * Δs := by
        have h1 := (hrat_exp_le B hα_bd).trans (exp_le_one_add_add_sq_a58 (mul_nonneg hB_pos.le hΔs_pos.le) hBΔs_le)
        have hsq : (B * Δs) ^ 2 ≤ (1 / 2 : ℝ) * (B * Δs) := by
          calc (B * Δs) ^ 2 = (B * Δs) * (B * Δs) := by ring
            _ ≤ (1 / 2 : ℝ) * (B * Δs) := mul_le_mul_of_nonneg_right hBΔs_le (mul_nonneg hB_pos.le hΔs_pos.le)
        linarith only [h1, hsq]
      have hg_hi : y * (1 - z * (y - 1)) ^ 2 ≤ 1 + (1 - 2 * z) * d := by
        rw [hg_eq]
        have h1 : 0 ≤ z * (2 - z) * d ^ 2 - z ^ 2 * d ^ 3 := by
          have hfac : z * (2 - z) * d ^ 2 - z ^ 2 * d ^ 3 = z * d ^ 2 * (2 - z - z * d) := by ring
          rw [hfac]
          have hzd : z * d ≤ 1 / 2 := (mul_le_mul hz_lt_half.le (by linarith only [hd1, hq_le] : d ≤ 1) hd0 (by norm_num)).trans (by norm_num)
          exact mul_nonneg (mul_nonneg hz_pos.le (sq_nonneg d)) (by linarith only [hz_lt_half, hzd])
        linarith only [h1]
      have hhi : y * (1 - z * (y - 1)) ^ 2 * r ≤ 1 + condSelTubeRadius p₁.2 := by
        have hprod := mul_le_mul hg_hi hr_hi (by linarith only [hrat_lo])
          (add_nonneg zero_le_one (mul_nonneg (by linarith only [hz_lt_half]) hd0))
        have hlin_c : (167 / 100 * B + q) * (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
            (1 - (1 / 2 : ℝ) * (condSelAlphaDeriv s / condSelAlpha s)) ≤ silu s :=
          condSel_phase1_lin_c hs0 hs1
        have hstep_lin : (1 - 2 * z) * d + (167 / 100 * B + q) * Δs ≤ q / 2 := by
          have h0 : (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) * q) ≤ q / 2 := by
            have hcoef : (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s)))) ≤ 1 / 2 := by
              have hc1 : 167 / 100 * B + q ≤ 3 := by linarith only [hB_hi, hq_le]
              have hc2 : 1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) ≤ 1 / 16 := by
                calc 1 / 2 * η * (1 / (1 + Real.exp (-2 * s)))
                    ≤ 1 / 2 * (1 / 8) * 1 :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hinv_hi hinv_pos.le (by norm_num)
                  _ = 1 / 16 := by norm_num
              exact (mul_le_mul hc1 hc2 (by positivity) (by norm_num)).trans (by norm_num)
            have := mul_le_mul_of_nonneg_right hcoef hq_pos.le
            linarith only [this]
          have hq2 : (1 - 2 * z) * (q / 2) +
              (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) *
                (q - (q / 2) * (condSelAlphaDeriv s / condSelAlpha s))) ≤ q / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hlin_c (mul_nonneg hη.le hq_pos.le)
            dsimp only [z] at hmul ⊢; linarith only [hmul]
          set A : ℝ := (1 - 2 * z) - (167 / 100 * B + q) *
            (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) * (condSelAlphaDeriv s / condSelAlpha s))
          have haff : (1 - 2 * z) * d +
              (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) *
                (q - d * (condSelAlphaDeriv s / condSelAlpha s))) =
              (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) * q) + A * d := by
            dsimp only [A]; ring
          have haff_q2 : (1 - 2 * z) * (q / 2) +
              (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) *
                (q - (q / 2) * (condSelAlphaDeriv s / condSelAlpha s))) =
              (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) * q) + A * (q / 2) := by
            dsimp only [A]; ring
          have hlin_bd : (167 / 100 * B + q) * (1 / 2 * η * (1 / (1 + Real.exp (-2 * s))) * q) + A * d ≤ q / 2 := by
            rcases le_or_gt A 0 with hA | hA
            · linarith only [h0, mul_nonpos_of_nonpos_of_nonneg hA hd0]
            · linarith only [hq2, haff_q2, mul_le_mul_of_nonneg_left hd1 hA.le]
          have hΔmul := mul_le_mul_of_nonneg_left hΔs_hi_d (show 0 ≤ 167 / 100 * B + q by positivity)
          linarith only [hlin_bd, haff, hΔmul]
        have hcross : (3 / 2 : ℝ) * B * Δs * (1 + (1 - 2 * z) * d) ≤ (167 / 100 : ℝ) * B * Δs := by
          have h1z : (1 - 2 * z) * d ≤ 11 / 100 :=
            (mul_le_mul_of_nonneg_right (by linarith only [hz_pos] : 1 - 2 * z ≤ 1) hd0).trans
              (by linarith only [hd1, hq_le])
          have hfac : (3 / 2 : ℝ) * (1 + (1 - 2 * z) * d) ≤ 167 / 100 := by linarith only [h1z]
          calc (3 / 2 : ℝ) * B * Δs * (1 + (1 - 2 * z) * d)
              = (B * Δs) * ((3 / 2 : ℝ) * (1 + (1 - 2 * z) * d)) := by ring
            _ ≤ (B * Δs) * (167 / 100) := mul_le_mul_of_nonneg_left hfac (mul_nonneg hB_pos.le hΔs_pos.le)
            _ = (167 / 100 : ℝ) * B * Δs := by ring
        have hexp : (1 + (1 - 2 * z) * d) * (1 + (3 / 2 : ℝ) * B * Δs) =
            1 + (1 - 2 * z) * d + (3 / 2 : ℝ) * B * Δs * (1 + (1 - 2 * z) * d) := by ring
        linarith only [hprod, hexp, hcross, hstep_lin, hB1_lo]
      exact ⟨hhi, fun _ => hlo⟩
    · set e : ℝ := 1 - y
      have he0 : 0 < e := by linarith only [hy1]
      have he1 : e ≤ 1 := by linarith only [hy_pos]
      have hg_le : y * (1 - z * (y - 1)) ^ 2 ≤ 1 - (1 - 2 * z) * e := by
        have hrew : y * (1 - z * (y - 1)) ^ 2 =
            1 - (1 - 2 * z) * e - z * (2 - z) * e ^ 2 - z ^ 2 * e ^ 3 := by
          have : y = 1 - e := by dsimp only [e]; ring
          rw [this, show 1 - e - 1 = -e by ring]; ring
        have h2nn : 0 ≤ z * (2 - z) * e ^ 2 :=
          mul_nonneg (mul_nonneg hz_pos.le (by linarith only [hz_lt_half])) (sq_nonneg e)
        have h3nn : 0 ≤ z ^ 2 * e ^ 3 :=
          mul_nonneg (sq_nonneg z) (pow_nonneg he0.le 3)
        rw [hrew]; linarith only [h2nn, h3nn]
      have hΔs_hi : Δs ≤ (1 / 2 : ℝ) * η * (q + B * e) := by
        rw [hΔs_eq, hgs_eq]
        have h1 : -q ≤ q * ((y - 1) ^ 2 - 1) := by
          linarith only [mul_nonneg hq_pos.le (sq_nonneg (y - 1))]
        have h2 : -B * e ≤ y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
          have hαB : condSelAlphaDeriv s / condSelAlpha s ≤ B := hα_bd s ⟨le_rfl, hs1_gt.le⟩
          have hy_le1 : y ≤ 1 := hy1.le
          have hs1_le : y * (-e) * B ≤ y * (-e) * (condSelAlphaDeriv s / condSelAlpha s) :=
            mul_le_mul_of_nonpos_left hαB (mul_nonpos_of_nonneg_of_nonpos hy_pos.le (by linarith only [he0]))
          have hs2_le : (-e) * B ≤ y * (-e) * B := by
            have hBe_nn : 0 ≤ e * B := mul_nonneg he0.le hB_pos.le
            have : y * (e * B) ≤ 1 * (e * B) := mul_le_mul_of_nonneg_right hy_le1 hBe_nn
            linarith only [this]
          have hye : y * (y - 1) = y * (-e) := by dsimp only [e]; ring
          rw [hye]; linarith only [hs1_le, hs2_le]
        have hbr : -(q + B * e) ≤
            q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s) := by
          linarith only [h1, h2]
        have hcoeff_nn : 0 ≤ η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) :=
          mul_nonneg hη.le (mul_nonneg (by norm_num) hinv_pos.le)
        have hmul := mul_le_mul_of_nonneg_left hbr hcoeff_nn
        have hinv_bd : η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) * (q + B * e) ≤
            (1 / 2 : ℝ) * η * (q + B * e) := by
          have hqBe : 0 ≤ q + B * e := add_nonneg hq_pos.le (mul_nonneg hB_pos.le he0.le)
          have hc : η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) ≤ (1 / 2 : ℝ) * η := by
            calc η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))))
                ≤ η * ((1 / 2 : ℝ) * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_hi (by norm_num)) hη.le
              _ = (1 / 2 : ℝ) * η := by ring
          exact mul_le_mul_of_nonneg_right hc hqBe
        have hl : -η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
              (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))) =
            -(η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) *
              (q * ((y - 1) ^ 2 - 1) + y * (y - 1) * (condSelAlphaDeriv s / condSelAlpha s))) := by ring
        have hr : -(η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) * -(q + B * e)) =
            η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s)))) * (q + B * e) := by ring
        linarith only [hmul, hinv_bd, hl, hr]
      have hΔs_ub : Δs ≤ (1 / 2 : ℝ) * η * (q + B) :=
        hΔs_hi.trans (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left he1 hB_pos.le])
          (mul_nonneg (by norm_num) hη.le))
      have hBΔs_le : B * Δs ≤ 1 / 2 := by
        have hqB : q + B ≤ 2 := by linarith only [hq_le, hB_hi]
        have hΔ1 : Δs ≤ 1 / 8 :=
          hΔs_ub.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hqB
            (add_nonneg hq_pos.le hB_pos.le) (by norm_num)).trans (by norm_num))
        exact (mul_le_mul hB_hi hΔ1 hΔs_pos.le (by norm_num)).trans (by norm_num)
      have hr_hi : r ≤ 1 + (3 / 2 : ℝ) * B * Δs := by
        have h1 := (hrat_exp_le B hα_bd).trans
          (exp_le_one_add_add_sq_a58 (mul_nonneg hB_pos.le hΔs_pos.le) hBΔs_le)
        have hsq : (B * Δs) ^ 2 ≤ (1 / 2 : ℝ) * (B * Δs) := by
          calc (B * Δs) ^ 2 = (B * Δs) * (B * Δs) := by ring
            _ ≤ (1 / 2 : ℝ) * (B * Δs) := mul_le_mul_of_nonneg_right hBΔs_le (mul_nonneg hB_pos.le hΔs_pos.le)
        linarith only [h1, hsq]
      have hhi : y * (1 - z * (y - 1)) ^ 2 * r ≤ 1 + condSelTubeRadius p₁.2 := by
        have h1me_nn : 0 ≤ 1 - (1 - 2 * z) * e := by
          have : (1 - 2 * z) * e ≤ 1 :=
            (mul_le_mul (by linarith only [hz_pos] : 1 - 2 * z ≤ 1) he1 he0.le zero_le_one).trans_eq (one_mul 1)
          linarith only [this]
        have hprod := mul_le_mul hg_le hr_hi (by linarith only [hrat_lo]) h1me_nn
        have hprod_le : (1 - (1 - 2 * z) * e) * (1 + (3 / 2 : ℝ) * B * Δs) ≤
            1 - (1 - 2 * z) * e + (3 / 2 : ℝ) * B * Δs := by
          have hdrop : 0 ≤ (1 - 2 * z) * e * ((3 / 2 : ℝ) * B * Δs) :=
            mul_nonneg (mul_nonneg (by linarith only [hz_lt_half]) he0.le)
              (mul_nonneg (mul_nonneg (by norm_num) hB_pos.le) hΔs_pos.le)
          linarith only [hdrop]
        have hBe : (3 / 4 : ℝ) * η * B ^ 2 ≤ 1 - 2 * z := by
          by_cases h3 : s ≤ 3
          · have hB2 : B ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hB_pos.le hB_hi 2
            have hl : (3 / 4 : ℝ) * η * B ^ 2 ≤ 1 / 4 :=
              (mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hB2 (sq_nonneg B) (by norm_num)).trans (by norm_num)
            exact hl.trans (h12z.1 h3)
          · push_neg at h3
            have hB3 : B ≤ 13 / 30 := by
              dsimp only [B]; rw [if_neg (by linarith only [h3])]
              have : 1 / s ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) h3.le
              linarith only [this]
            have hB2 : B ^ 2 ≤ (13 / 30 : ℝ) ^ 2 := pow_le_pow_left₀ hB_pos.le hB3 2
            have he4_hi : Real.exp 4 ≤ 55 := by
              have he1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              rw [show Real.exp 4 = Real.exp 1 ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
              exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 4).trans (by norm_num)
            have h56 : (1 / 56 : ℝ) ≤ 1 / (1 + Real.exp 4) :=
              one_div_le_one_div_of_le (by positivity) (by linarith only [he4_hi])
            have hl : (3 / 4 : ℝ) * η * B ^ 2 ≤ 1 / 56 :=
              (mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hB2 (sq_nonneg B) (by norm_num)).trans (by norm_num)
            exact hl.trans (h56.trans (h12z.2 h3.le))
        have hq_ok : (3 / 4 : ℝ) * η * B * q + q * Δs ≤ q / 2 := by
          have h1 : (3 / 4 : ℝ) * η * B ≤ 9 / 64 :=
            (mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num)) hB_hi hB_pos.le (by norm_num)).trans (by norm_num)
          have hΔ1 : Δs ≤ 1 / 8 :=
            hΔs_ub.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hη_hi (by norm_num))
              (by linarith only [hq_le, hB_hi] : q + B ≤ 2)
              (add_nonneg hq_pos.le hB_pos.le) (by norm_num)).trans (by norm_num))
          have hm := mul_le_mul_of_nonneg_right (by linarith only [h1, hΔ1] : (3 / 4 : ℝ) * η * B + Δs ≤ 1 / 2) hq_pos.le
          linarith only [hm]
        have h32Δ : (3 / 2 : ℝ) * B * Δs ≤ (3 / 4 : ℝ) * η * B * q + (3 / 4 : ℝ) * η * B ^ 2 * e := by
          have hm := mul_le_mul_of_nonneg_left hΔs_hi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hB_pos.le)
          linarith only [hm]
        have hBee : (3 / 4 : ℝ) * η * B ^ 2 * e ≤ (1 - 2 * z) * e :=
          mul_le_mul_of_nonneg_right hBe he0.le
        linarith only [hprod, hprod_le, h32Δ, hBee, hq_ok, hB1_lo]
      exact ⟨hhi, fun h => absurd h (not_le_of_gt hy1)⟩
  exact ⟨hc1_pos, hs1_gt, hgs_neg, hgs_hi_ge1, hBd_upper.1, hBd_upper.2⟩

set_option maxHeartbeats 600000 in
/-- **A58 Theorem 2 (`condSel_phase1_enters_s4_tube`)**:
For **ALL `0 < η ≤ 1 / 8`**, starting anywhere in `c₀ > 0`, `2 / 3 ≤ s₀ ≤ 1`,
`y₀ ≤ 1 + condSelTubeRadius s₀`, coupled 2D `SwiGLU` discrete GD unconditionally reaches
`s_T ≥ 4` in finite time while landing inside **`1 ≤ y_T ≤ 1 + condSelTubeRadius s_T`**
(hence inside `A57.condSelTubeRadius`!) with `condSelGradS < 0` at every step `t < T`! -/
theorem condSel_phase1_enters_s4_tube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hs₀ : 2 / 3 ≤ s₀) (hs₀_one : s₀ ≤ 1)
    (hy₀ : c₀ ^ 2 * condSelAlpha s₀ ≤ 1 + condSelTubeRadius s₀) :
    ∃ T : ℕ,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      0 < pT.1 ∧ 4 ≤ pT.2 ∧
      1 ≤ pT.1 ^ 2 * condSelAlpha pT.2 ∧
      pT.1 ^ 2 * condSelAlpha pT.2 ≤ 1 + condSelTubeRadius pT.2 ∧
      |pT.1 ^ 2 * condSelAlpha pT.2 - 1| ≤ condSelTubeRadius pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ 2 / 3 ≤ pt.2 ∧ pt.2 < 4 ∧
        pt.1 ^ 2 * condSelAlpha pt.2 ≤ 1 + condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 < 0) := by
  have hinv : ∀ t : ℕ, (∀ j < t, ((condSelGDStep η)^[j] (c₀, s₀)).2 < 4) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧ pt.1 ^ 2 * condSelAlpha pt.2 ≤ 1 + condSelTubeRadius pt.2 := by
    intro t; induction t with
    | zero => intro _; exact ⟨hc₀, le_rfl, hy₀⟩
    | succ t ih =>
      intro hlt
      have hp := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
      have hst := condSel_phase1_step hη hη_hi hp.1 (hs₀.trans hp.2.1)
        (hlt t (Nat.lt_succ_self t)) hp.2.2
      rw [Function.iterate_succ_apply']
      exact ⟨hst.1, hp.2.1.trans hst.2.1.le, hst.2.2.2.2.1⟩
  have hge1_inv : ∀ t k : ℕ,
      (∀ j < t + k, ((condSelGDStep η)^[j] (c₀, s₀)).2 < 4) →
      1 ≤ ((condSelGDStep η)^[t] (c₀, s₀)).1 ^ 2 *
        condSelAlpha ((condSelGDStep η)^[t] (c₀, s₀)).2 →
      1 ≤ ((condSelGDStep η)^[t + k] (c₀, s₀)).1 ^ 2 *
        condSelAlpha ((condSelGDStep η)^[t + k] (c₀, s₀)).2 := by
    intro t k; induction k with
    | zero => intro _ h; simpa using h
    | succ k ih =>
      intro hlt h1
      have hprev := ih (fun j hj => hlt j (by omega)) h1
      have hp := hinv (t + k) (fun j hj => hlt j (by omega))
      have hst := condSel_phase1_step hη hη_hi hp.1 (hs₀.trans hp.2.1)
        (hlt (t + k) (by omega)) hp.2.2
      rw [show t + (k + 1) = (t + k) + 1 by omega, Function.iterate_succ_apply']
      exact hst.2.2.2.2.2 hprev
  have hgrowth_half : ∀ c s : ℝ, 0 < c → 2 / 3 ≤ s → s < 4 →
      c ^ 2 * condSelAlpha s ≤ 1 / 2 →
      let p₁ := condSelGDStep η (c, s)
      p₁.2 - s ≤ p₁.1 ^ 2 - c ^ 2 ∧ η * c ^ 2 / 40 ≤ p₁.2 - s := by
    intro c s hc hs0 hs1 hyh
    have hs_pos : 0 < s := by linarith
    have hsilu_lo : (2 / 5 : ℝ) ≤ silu s :=
      condSelAlpha_stage_bounds.2.1.trans (silu_mono_nonneg (by norm_num) hs_pos.le hs0)
    have hsilu_pos : 0 < silu s := by linarith
    set y : ℝ := c ^ 2 * condSelAlpha s
    set z : ℝ := η * silu s
    set q : ℝ := 1 / (1 + Real.exp (2 * s))
    set a₀ : ℝ := condSelAlphaDeriv s / condSelAlpha s
    have hy_pos : 0 < y := mul_pos (sq_pos_of_pos hc) (condSelAlpha_pos hs_pos)
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hq_le : q ≤ 11 / 50 := by
      have he2 : (1.9 : ℝ) ^ 2 ≤ Real.exp (2 * s) := by
        rw [show Real.exp (2 * s) = Real.exp s ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith [exp_two_thirds_bounds.1.trans (Real.exp_le_exp.mpr hs0)]
      have h1 : 1 / (1 + Real.exp (2 * s)) ≤ 1 / (1 + (1.9 : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      exact h1.trans (by norm_num)
    have hαd_pos : 0 < a₀ := div_pos (condSelAlphaDeriv_pos hs_pos) (condSelAlpha_pos hs_pos)
    have hαd_lo : (1 / 4 : ℝ) ≤ a₀ := by
      by_cases h1 : s ≤ 1
      · have hge := condSelAlphaDeriv_div_ge_sub_tenth hs0
        have : (1 : ℝ) ≤ 1 / s := by rw [le_div_iff₀ hs_pos]; linarith
        linarith
      · push_neg at h1
        have hgt := condSelAlphaDeriv_div_gt_inv h1.le
        have : (1 / 4 : ℝ) ≤ 1 / s := one_div_le_one_div_of_le hs_pos hs1.le
        linarith
    have hdc2 : η * c ^ 2 * silu s ≤ (condSelGDStep η (c, s)).1 ^ 2 - c ^ 2 := by
      have heq : (condSelGDStep η (c, s)).1 = c * (1 + z * (1 - y)) := by
        dsimp only [condSelGDStep, z, y]; rw [condSelGradC_exact_factor]; ring
      rw [heq, mul_pow]
      have hz_nn : 0 ≤ z := mul_nonneg hη.le hsilu_pos.le
      have h1 : z ≤ (1 + z * (1 - y)) ^ 2 - 1 := by
        have hrew : (1 + z * (1 - y)) ^ 2 - 1 = 2 * z * (1 - y) + (z * (1 - y)) ^ 2 := by ring
        rw [hrew]; nlinarith [sq_nonneg (z * (1 - y))]
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      dsimp only [z] at hmul; linarith
    have hds_eq : (condSelGDStep η (c, s)).2 - s =
        η * c ^ 2 * silu s * (q * (2 - y) / 2 + (1 - y) * a₀ / 2) := by
      have hgs := condSelGradS_eq_fac (c := c) hs_pos
      have hinv_alpha : (1 / (1 + Real.exp (-2 * s))) * condSelAlpha s = silu s := by
        unfold condSelAlpha
        field_simp [(show 1 + Real.exp (-2 * s) ≠ 0 by positivity)]
      have hsub : (condSelGDStep η (c, s)).2 - s = -η * condSelGradS c s := by
        dsimp only [condSelGDStep]; ring
      rw [hsub, hgs]
      dsimp only [y, q, a₀]
      calc -η * ((1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * s))) *
              (q * ((c ^ 2 * condSelAlpha s - 1) ^ 2 - 1) +
                c ^ 2 * condSelAlpha s * (c ^ 2 * condSelAlpha s - 1) * a₀))
          = η * c ^ 2 * ((1 / (1 + Real.exp (-2 * s))) * condSelAlpha s) *
              (q * (2 - c ^ 2 * condSelAlpha s) / 2 + (1 - c ^ 2 * condSelAlpha s) * a₀ / 2) := by
            ring
        _ = η * c ^ 2 * silu s *
              (q * (2 - c ^ 2 * condSelAlpha s) / 2 + (1 - c ^ 2 * condSelAlpha s) * a₀ / 2) := by
            rw [hinv_alpha]
    have hqa_le1 : q + a₀ / 2 ≤ 1 := by
      by_cases h8 : s ≤ 4 / 5
      · have hα_hi : a₀ ≤ 3 / 2 := (condSelAlphaDeriv_div_le_sub_of_le_86 hs0 (by linarith)).trans
          (by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith)
        linarith
      · push_neg at h8
        have hα_hi : a₀ ≤ 27 / 20 := (condSelAlphaDeriv_div_le_phase1 hs0).trans
          (by have : 1 / s ≤ 5 / 4 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
              linarith)
        linarith
    have hds_hi : (condSelGDStep η (c, s)).2 - s ≤ η * c ^ 2 * silu s := by
      rw [hds_eq]
      have hfac : q * (2 - y) / 2 + (1 - y) * a₀ / 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hη.le (mul_nonneg (sq_nonneg c) hsilu_pos.le)]
    have hds_lo : η * c ^ 2 / 40 ≤ (condSelGDStep η (c, s)).2 - s := by
      rw [hds_eq]
      have hfac : (1 / 16 : ℝ) ≤ q * (2 - y) / 2 + (1 - y) * a₀ / 2 := by nlinarith
      have h1 : (2 / 5 : ℝ) * (1 / 16) ≤ silu s * (q * (2 - y) / 2 + (1 - y) * a₀ / 2) :=
        mul_le_mul hsilu_lo hfac (by norm_num) hsilu_pos.le
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hη.le (sq_nonneg c))
      linarith
    exact ⟨by linarith, hds_lo⟩
  -- Finite-time crossing of `s = 4`
  have hhex : ∃ T : ℕ, 4 ≤ ((condSelGDStep η)^[T] (c₀, s₀)).2 := by
    by_contra hno; push_neg at hno
    have hstep_lb : ∀ t : ℕ,
        min (η * c₀ ^ 2 / 40) (η / (24 * (1 + Real.exp 8))) ≤
          ((condSelGDStep η)^[t + 1] (c₀, s₀)).2 - ((condSelGDStep η)^[t] (c₀, s₀)).2 := by
      intro t
      have hp := hinv t (fun j _ => hno j)
      have hst := condSel_phase1_step hη hη_hi hp.1 (hs₀.trans hp.2.1) (hno t) hp.2.2
      rw [Function.iterate_succ_apply']
      set pt := (condSelGDStep η)^[t] (c₀, s₀)
      set y := pt.1 ^ 2 * condSelAlpha pt.2
      by_cases hyh : y ≤ 1 / 2
      · have hall_lt : ∀ k ≤ t, ((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[k] (c₀, s₀)).2 < 1 := fun k hk => by
          by_contra h1; push_neg at h1
          have hge := hge1_inv k (t - k) (fun i _ => hno i) h1
          rw [Nat.add_sub_cancel' hk] at hge
          dsimp only [y, pt] at hyh
          linarith
        have hc_ge_k : ∀ k ≤ t, c₀ ≤ ((condSelGDStep η)^[k] (c₀, s₀)).1 := fun k hk => by
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            have hpk := hinv k (fun j _ => hno j)
            have hcm : ((condSelGDStep η)^[k] (c₀, s₀)).1 ≤ ((condSelGDStep η)^[k + 1] (c₀, s₀)).1 := by
              rw [Function.iterate_succ_apply']; dsimp only [condSelGDStep]
              rw [condSelGradC_exact_factor]
              have hpos : 0 < η * ((condSelGDStep η)^[k] (c₀, s₀)).1 *
                  silu ((condSelGDStep η)^[k] (c₀, s₀)).2 :=
                mul_pos (mul_pos hη hpk.1) (silu_pos_of_pos (by linarith [hpk.2.1]))
              have hneg : ((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 *
                  condSelAlpha ((condSelGDStep η)^[k] (c₀, s₀)).2 - 1 < 0 := by
                linarith [hall_lt k (by omega)]
              have hprod : η * (((condSelGDStep η)^[k] (c₀, s₀)).1 *
                  silu ((condSelGDStep η)^[k] (c₀, s₀)).2 *
                  (((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 *
                    condSelAlpha ((condSelGDStep η)^[k] (c₀, s₀)).2 - 1)) < 0 := by
                rw [← mul_assoc, ← mul_assoc]
                exact mul_neg_of_pos_of_neg hpos hneg
              linarith
            exact (ih (by omega)).trans hcm
        have hc_ge : c₀ ≤ pt.1 := hc_ge_k t le_rfl
        have hgr := hgrowth_half pt.1 pt.2 hp.1 (hs₀.trans hp.2.1) (hno t) hyh
        have hcsq : c₀ ^ 2 ≤ pt.1 ^ 2 := pow_le_pow_left₀ hc₀.le hc_ge 2
        have hstep : η * c₀ ^ 2 / 40 ≤ η * pt.1 ^ 2 / 40 := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcsq hη.le) (by norm_num)
        exact (min_le_left _ _).trans (hstep.trans hgr.2)
      · push_neg at hyh
        have hgs_le : condSelGradS pt.1 pt.2 ≤ -(1 / (1 + Real.exp (2 * pt.2))) / 24 := by
          rcases le_or_gt 1 y with hy1 | hy1
          · exact hst.2.2.2.1 hy1
          · rw [condSelGradS_eq_fac (c := pt.1) (by linarith [hp.2.1])]
            have hq_pos : 0 < 1 / (1 + Real.exp (2 * pt.2)) := by positivity
            have hinv_lo : (1 / 2 : ℝ) ≤ 1 / (1 + Real.exp (-2 * pt.2)) := by
              have : Real.exp (-2 * pt.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hp.2.1])
              exact (show (1 / 2 : ℝ) = 1 / (1 + 1) by norm_num) ▸
                one_div_le_one_div_of_le (by positivity) (by linarith)
            have hneg2 : y * (y - 1) * (condSelAlphaDeriv pt.2 / condSelAlpha pt.2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
                (div_pos (condSelAlphaDeriv_pos (by linarith [hp.2.1]))
                  (condSelAlpha_pos (by linarith [hp.2.1]))).le
            have h1 : (y - 1) ^ 2 - 1 ≤ -(3 / 4 : ℝ) := by
              have : (y - 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith
              linarith
            have hbr : (1 / (1 + Real.exp (2 * pt.2))) * ((y - 1) ^ 2 - 1) +
                y * (y - 1) * (condSelAlphaDeriv pt.2 / condSelAlpha pt.2) ≤
                -(3 / 4 : ℝ) * (1 / (1 + Real.exp (2 * pt.2))) := by
              have hq1 := mul_le_mul_of_nonneg_left h1 hq_pos.le
              linarith
            have hmul := mul_le_mul_of_nonneg_left hbr
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith [hinv_lo] : 0 ≤ 1 / (1 + Real.exp (-2 * pt.2))))
            have hfin : (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * pt.2))) *
                (-(3 / 4 : ℝ) * (1 / (1 + Real.exp (2 * pt.2)))) ≤
                -(1 / (1 + Real.exp (2 * pt.2))) / 24 := by
              have hcoeff : (1 / 24 : ℝ) ≤ (1 / 2 : ℝ) * (1 / (1 + Real.exp (-2 * pt.2))) * (3 / 4) := by
                linarith
              have := mul_le_mul_of_nonneg_right hcoeff hq_pos.le
              linarith
            dsimp only [y] at hmul; linarith
        have hqm : 1 / (1 + Real.exp 8) ≤ 1 / (1 + Real.exp (2 * pt.2)) :=
          one_div_le_one_div_of_le (by positivity)
            (by linarith [Real.exp_le_exp.mpr (show 2 * pt.2 ≤ 8 by linarith [hno t])])
        have hds : η * (1 / (1 + Real.exp (2 * pt.2))) / 24 ≤
            (condSelGDStep η pt).2 - pt.2 := by
          have hsub : (condSelGDStep η pt).2 - pt.2 = -η * condSelGradS pt.1 pt.2 := by
            dsimp only [condSelGDStep]; ring
          rw [hsub]; have := mul_le_mul_of_nonneg_left hgs_le hη.le; linarith
        exact (min_le_right _ _).trans (by
          rw [show η / (24 * (1 + Real.exp 8)) = η * (1 / (1 + Real.exp 8)) / 24 by
            field_simp [(show 1 + Real.exp 8 ≠ 0 by positivity)]]
          have := mul_le_mul_of_nonneg_left hqm hη.le
          linarith)
    set δ := min (η * c₀ ^ 2 / 40) (η / (24 * (1 + Real.exp 8)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    set K : ℕ := Nat.ceil (4 / δ) + 1
    have htele : ∀ k : ℕ, s₀ + (k : ℝ) * δ ≤ ((condSelGDStep η)^[k] (c₀, s₀)).2 := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ]; linarith [ih, hstep_lb k]
    have hgt : 4 / δ < (K : ℝ) := by
      dsimp only [K]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (4 / δ)]
    linarith [htele K, (div_lt_iff₀ hδ_pos).mp hgt, hno K]
  let T := Nat.find hhex
  have hT_ge : 4 ≤ ((condSelGDStep η)^[T] (c₀, s₀)).2 := Nat.find_spec hhex
  have hT_min : ∀ j < T, ((condSelGDStep η)^[j] (c₀, s₀)).2 < 4 := fun j hj => by
    have := Nat.find_min hhex hj; push_neg at this; exact this
  have hinvT := hinv T hT_min
  have hyT_ge1 : 1 ≤ ((condSelGDStep η)^[T] (c₀, s₀)).1 ^ 2 *
      condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 := by
    by_contra hy_lt; push_neg at hy_lt
    have hall_lt : ∀ j ≤ T, ((condSelGDStep η)^[j] (c₀, s₀)).1 ^ 2 *
        condSelAlpha ((condSelGDStep η)^[j] (c₀, s₀)).2 < 1 := fun j hj => by
      by_contra h1; push_neg at h1
      have := hge1_inv j (T - j) (fun i hi => hT_min i (by omega)) h1
      rw [Nat.add_sub_cancel' hj] at this; linarith
    have hc_mono : ∀ j < T, ((condSelGDStep η)^[j] (c₀, s₀)).1 ≤
        ((condSelGDStep η)^[j + 1] (c₀, s₀)).1 := fun j hj => by
      have hp := hinv j (fun i hi => hT_min i (lt_trans hi hj))
      have hsj_pos : 0 < ((condSelGDStep η)^[j] (c₀, s₀)).2 := by linarith only [hs₀, hp.2.1]
      have hpos : 0 < η * (((condSelGDStep η)^[j] (c₀, s₀)).1 *
          silu ((condSelGDStep η)^[j] (c₀, s₀)).2) :=
        mul_pos hη (mul_pos hp.1 (silu_pos_of_pos hsj_pos))
      have hneg : ((condSelGDStep η)^[j] (c₀, s₀)).1 ^ 2 *
          condSelAlpha ((condSelGDStep η)^[j] (c₀, s₀)).2 - 1 < 0 := by
        linarith only [hall_lt j hj.le]
      have hprod : η * (((condSelGDStep η)^[j] (c₀, s₀)).1 *
          silu ((condSelGDStep η)^[j] (c₀, s₀)).2 *
          (((condSelGDStep η)^[j] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[j] (c₀, s₀)).2 - 1)) < 0 := by
        rw [← mul_assoc]; exact mul_neg_of_pos_of_neg hpos hneg
      rw [Function.iterate_succ_apply']; dsimp only [condSelGDStep]; rw [condSelGradC_exact_factor]
      linarith only [hprod]
    have hc_mono_le : ∀ i j, i ≤ j → j ≤ T →
        ((condSelGDStep η)^[i] (c₀, s₀)).1 ≤ ((condSelGDStep η)^[j] (c₀, s₀)).1 := by
      intro i j hij hj; induction hij with
      | refl => exact le_rfl
      | @step m _ ih => exact (ih (by omega)).trans (hc_mono m (by omega))
    by_cases hex_half : ∃ j ≤ T, (1 / 2 : ℝ) < ((condSelGDStep η)^[j] (c₀, s₀)).1 ^ 2 *
        condSelAlpha ((condSelGDStep η)^[j] (c₀, s₀)).2
    · let j₁ := Nat.find hex_half
      have hj1_le : j₁ ≤ T := (Nat.find_spec hex_half).1
      have hj1_gt : (1 / 2 : ℝ) < ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
          condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 := (Nat.find_spec hex_half).2
      have hp1 := hinv j₁ (fun i hi => hT_min i (by omega))
      by_cases hs2 : ((condSelGDStep η)^[j₁] (c₀, s₀)).2 ≤ 2
      · have hα_lo : condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 ≤ condSelAlpha 2 :=
          condSelAlpha_mono_nonneg (Set.mem_Ici.mpr (by linarith only [hs₀, hp1.2.1]))
            (Set.mem_Ici.mpr (by norm_num)) hs2
        have hα4_lo : (18 / 5 : ℝ) ≤ condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 :=
          condSelAlpha_stage_bounds.2.2.2.1.trans
            (condSelAlpha_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
              (Set.mem_Ici.mpr (by linarith only [hT_ge])) hT_ge)
        have hα2_hi : condSelAlpha 2 ≤ 9 / 5 := by
          have he2_hi : Real.exp 2 < 7.4 := by
            have he1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
            nlinarith [Real.exp_pos 1]
          have hsig2 : sigmoid 2 ≤ 7.4 / 8.4 := by
            rw [sigmoid_eq_exp_div, div_le_div_iff₀ (by linarith [Real.exp_pos 2]) (by norm_num)]; linarith
          have he_neg : Real.exp (-2 * (2 : ℝ)) ≤ 1 / 54 := by
            rw [show -2 * (2 : ℝ) = -4 by ring, Real.exp_neg, show (1 / 54 : ℝ) = (54 : ℝ)⁻¹ by norm_num]
            exact (inv_le_inv₀ (Real.exp_pos 4) (by norm_num)).mpr condSelAlpha_stage_bounds.2.2.2.2.2.2.1
          unfold condSelAlpha silu; nlinarith [sigmoid_pos' 2]
        have hc_ge : ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ≤ ((condSelGDStep η)^[T] (c₀, s₀)).1 :=
          hc_mono_le j₁ T hj1_le le_rfl
        have hαp : 0 < condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 :=
          condSelAlpha_pos (by linarith only [hs₀, hp1.2.1])
        have h2le : (2 : ℝ) ≤ condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 /
            condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 := (le_div_iff₀ hαp).mpr (by linarith only [hα_lo, hα4_lo, hα2_hi])
        have hrew : ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 * condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 *
            (condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 / condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2) =
            ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 * condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 := by
          field_simp [hαp.ne']
        have h1 : 1 < ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 * 2 := by linarith only [hj1_gt]
        have h2 : ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 * 2 ≤
            ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
              condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 := by
          calc ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
                condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 * 2
              ≤ ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
                  condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 *
                  (condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 /
                    condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2) :=
                mul_le_mul_of_nonneg_left h2le (mul_nonneg (sq_nonneg _) hαp.le)
            _ = ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
                  condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 := hrew
        have h3 : ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 ≤
            ((condSelGDStep η)^[T] (c₀, s₀)).1 ^ 2 *
              condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp1.1.le hc_ge 2) (by linarith only [hα4_lo])
        linarith only [h1, h2, h3, hy_lt]
      · push_neg at hs2
        have hlin : ∀ k ≤ j₁, ((condSelGDStep η)^[k] (c₀, s₀)).2 - s₀ ≤
            ((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 - c₀ ^ 2 := fun k hk => by
          induction k with
          | zero => simp
          | succ k ih =>
            have hkh : ((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 *
                condSelAlpha ((condSelGDStep η)^[k] (c₀, s₀)).2 ≤ 1 / 2 := by
              have := Nat.find_min hex_half (show k < j₁ by omega); push_neg at this
              exact this (by omega)
            have hpk := hinv k (fun i hi => hT_min i (by omega))
            have hgr := (hgrowth_half _ _ hpk.1 (hs₀.trans hpk.2.1) (hT_min k (by omega)) hkh).1
            rw [Function.iterate_succ_apply']; linarith [ih (by omega)]
        have hc2_ge1 : (1 : ℝ) ≤ ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 := by
          linarith only [hlin j₁ le_rfl, sq_pos_of_pos hc₀, hs2, hs₀_one]
        have hα2_ge : (3 / 2 : ℝ) ≤ condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 :=
          condSelAlpha_stage_bounds.2.2.1.trans
            (condSelAlpha_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
              (Set.mem_Ici.mpr (by linarith only [hs2])) hs2.le)
        have hy_ge1 : (1 : ℝ) ≤ ((condSelGDStep η)^[j₁] (c₀, s₀)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[j₁] (c₀, s₀)).2 :=
          (show (1 : ℝ) = 1 * 1 by norm_num).symm ▸
            mul_le_mul hc2_ge1 (by linarith only [hα2_ge]) zero_le_one (by linarith only [hc2_ge1])
        linarith only [hy_ge1, hall_lt j₁ hj1_le]
    · push_neg at hex_half
      have hlin : ∀ k ≤ T, ((condSelGDStep η)^[k] (c₀, s₀)).2 - s₀ ≤
          ((condSelGDStep η)^[k] (c₀, s₀)).1 ^ 2 - c₀ ^ 2 := fun k hk => by
        induction k with
        | zero => simp
        | succ k ih =>
          have hpk := hinv k (fun i hi => hT_min i (by omega))
          have hgr := (hgrowth_half _ _ hpk.1 (hs₀.trans hpk.2.1) (hT_min k (by omega))
            (hex_half k (by omega))).1
          rw [Function.iterate_succ_apply']; linarith [ih (by omega)]
      have hα4_ge : (18 / 5 : ℝ) ≤ condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 :=
        condSelAlpha_stage_bounds.2.2.2.1.trans
          (condSelAlpha_mono_nonneg (Set.mem_Ici.mpr (by norm_num))
            (Set.mem_Ici.mpr (by linarith only [hT_ge])) hT_ge)
      have hc2_ge1 : (1 : ℝ) ≤ ((condSelGDStep η)^[T] (c₀, s₀)).1 ^ 2 := by
        linarith only [hlin T le_rfl, sq_pos_of_pos hc₀, hT_ge, hs₀_one]
      have hy_ge1 : (1 : ℝ) ≤ ((condSelGDStep η)^[T] (c₀, s₀)).1 ^ 2 *
          condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 :=
        (show (1 : ℝ) = 1 * 1 by norm_num).symm ▸
          mul_le_mul hc2_ge1 (by linarith only [hα4_ge]) zero_le_one (by linarith only [hc2_ge1])
      linarith only [hy_ge1, hy_lt]
  have habs : |((condSelGDStep η)^[T] (c₀, s₀)).1 ^ 2 *
      condSelAlpha ((condSelGDStep η)^[T] (c₀, s₀)).2 - 1| ≤
      condSelTubeRadius ((condSelGDStep η)^[T] (c₀, s₀)).2 :=
    abs_le.mpr ⟨by linarith [condSelTubeRadius_pos ((condSelGDStep η)^[T] (c₀, s₀)).2],
      by linarith [hinvT.2.2]⟩
  exact ⟨T, hinvT.1, hT_ge, hyT_ge1, hinvT.2.2, habs, fun t ht =>
    let hp := hinv t (fun j hj => hT_min j (lt_trans hj ht))
    let hst := condSel_phase1_step hη hη_hi hp.1 (hs₀.trans hp.2.1) (hT_min t ht) hp.2.2
    ⟨hp.1, hs₀.trans hp.2.1, hT_min t ht, hp.2.2, hst.2.2.1⟩⟩

/-! ### 4. Exact Quasi-Steady Center `condSelRStar` & `1 - 1 / s_T³ < η * silu s_T` Sharpening -/

/-- Exact quasi-steady moving-ridge lag:
`r*(s) = (α'(s) / α(s)) * q(s) / (4 * (1 + exp (-2 * s)) * silu s)`. -/
noncomputable def condSelRStar (s : ℝ) : ℝ :=
  (condSelAlphaDeriv s / condSelAlpha s) * (1 / (1 + Real.exp (2 * s))) /
    (4 * (1 + Real.exp (-2 * s)) * silu s)

/-- Exact 2D Hessian ridge-coupling coefficient
`c_lin(s) = (α'(s) / α(s))² / (2 * (1 + exp (-2 * s)) * silu s)`. -/
noncomputable def condSelCLin (s : ℝ) : ℝ :=
  (condSelAlphaDeriv s / condSelAlpha s) ^ 2 /
    (2 * (1 + Real.exp (-2 * s)) * silu s)

lemma s_cube_mul_q_le_ge_four {s : ℝ} (hs : 4 ≤ s) :
    let q := 1 / (1 + Real.exp (2 * s))
    q ≤ 1 / 2900 ∧ s ^ 3 * q ≤ 1 / 40 ∧ s ^ 2 * q ≤ 1 / 160 ∧ s * q ≤ 1 / 640 := by
  intro q
  have he8 : (2916 : ℝ) ≤ Real.exp 8 := condSelAlpha_stage_bounds.2.2.2.2.2.2.2
  have hmono : MonotoneOn (fun t : ℝ => 2 * t - 3 * Real.log t) (Set.Ici 4) := by
    have hdg : ∀ t ∈ Set.Ici (4 : ℝ),
        HasDerivAt (fun x : ℝ => 2 * x - 3 * Real.log x) (2 - 3 / t) t := fun t ht =>
      (((hasDerivAt_id t).const_mul 2).congr_deriv (mul_one 2)).sub
        (((Real.hasDerivAt_log (by linarith [show 4 ≤ t from ht])).const_mul 3).congr_deriv (by ring))
    exact monotoneOn_of_deriv_nonneg (convex_Ici 4)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht4 : 4 ≤ t := interior_subset ht
        rw [(hdg t ht4).deriv]
        have : 3 / t ≤ 3 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht4
        linarith)
  have hlog_le : 2 * 4 - 3 * Real.log 4 ≤ 2 * s - 3 * Real.log s :=
    hmono (by norm_num : (4 : ℝ) ∈ Set.Ici 4) hs hs
  have hexp_ratio : (2916 : ℝ) / 64 * s ^ 3 ≤ Real.exp (2 * s) := by
    have hs_pos : 0 < s := by linarith
    have h1 := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_sub, Real.exp_sub,
      show Real.exp (3 * Real.log 4) = (4 : ℝ) ^ 3 by
        rw [show (3 : ℝ) * Real.log 4 = Real.log ((4 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num]
        exact Real.exp_log (by norm_num),
      show Real.exp (3 * Real.log s) = s ^ 3 by
        rw [show (3 : ℝ) * Real.log s = Real.log (s ^ 3) by rw [Real.log_pow]; norm_num]
        exact Real.exp_log (pow_pos hs_pos 3)] at h1
    have h4 : (2916 : ℝ) / 64 ≤ Real.exp (2 * 4) / (4 : ℝ) ^ 3 := by
      have : Real.exp (2 * 4) = Real.exp 8 := by norm_num
      rw [this]; linarith
    have := h4.trans h1
    rw [le_div_iff₀ (pow_pos hs_pos 3)] at this
    exact this
  have hsq3 : s ^ 3 * q ≤ 1 / 40 := by
    dsimp only [q]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_nonneg (show 0 ≤ s by linarith) 3]
  have hsq2 : s ^ 2 * q ≤ 1 / 160 := by
    have : 4 * (s ^ 2 * q) ≤ s ^ 3 * q := by nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ q by dsimp only [q]; positivity)]
    linarith
  have hsq1 : s * q ≤ 1 / 640 := by
    have : 4 * (s * q) ≤ s ^ 2 * q := by nlinarith [mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ q by dsimp only [q]; positivity)]
    linarith
  have hq0 : q ≤ 1 / 2900 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_le_exp.mpr (show 8 ≤ 2 * s by linarith)])
  exact ⟨hq0, hsq3, hsq2, hsq1⟩

lemma condSelRStar_and_cLin_bounds {s : ℝ} (hs : 4 ≤ s) :
    let q := 1 / (1 + Real.exp (2 * s))
    0 < condSelRStar s ∧
    condSelRStar s ≤ q / (2 * s ^ 2) ∧
    condSelRStar s ≤ q / 32 ∧
    0 < condSelCLin s ∧
    condSelCLin s ≤ 1 / s ^ 3 ∧
    (49 / 50 : ℝ) * s ≤ silu s := by
  intro q
  have hs_pos : 0 < s := by linarith
  have hsig : (49 / 50 : ℝ) ≤ sigmoid s := by
    refine condSelAlpha_stage_bounds.2.2.2.2.2.1.trans ?_
    unfold sigmoid
    exact inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr (show -s ≤ -4 by linarith)])
  have hsilu : (49 / 50 : ℝ) * s ≤ silu s := by unfold silu; nlinarith
  have hαd_pos : 0 < condSelAlphaDeriv s / condSelAlpha s :=
    div_pos (condSelAlphaDeriv_pos hs_pos) (condSelAlpha_pos hs_pos)
  have hαd_hi : condSelAlphaDeriv s / condSelAlpha s ≤ 5 / (4 * s) :=
    condSelAlphaDeriv_div_le_five_quarters hs
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hinv_ge1 : 1 ≤ 1 + Real.exp (-2 * s) := by linarith [Real.exp_pos (-2 * s)]
  have hden_r : 0 < 4 * (1 + Real.exp (-2 * s)) * silu s :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hden_c : 0 < 2 * (1 + Real.exp (-2 * s)) * silu s :=
    mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hr_pos : 0 < condSelRStar s := by
    unfold condSelRStar; exact div_pos (mul_pos hαd_pos hq_pos) hden_r
  have hr_hi : condSelRStar s ≤ q / (2 * s ^ 2) := by
    unfold condSelRStar
    rw [div_le_div_iff₀ hden_r (by positivity)]
    have h1 : (condSelAlphaDeriv s / condSelAlpha s) * (2 * s ^ 2) ≤ (5 / 2 : ℝ) * s := by
      have hmul := mul_le_mul_of_nonneg_right hαd_hi (by positivity : 0 ≤ 2 * s ^ 2)
      have hrew : 5 / (4 * s) * (2 * s ^ 2) = (5 / 2 : ℝ) * s := by field_simp [hs_pos.ne']; ring
      linarith
    have h2 : (5 / 2 : ℝ) * s ≤ 4 * silu s := by linarith
    calc (condSelAlphaDeriv s / condSelAlpha s) * q * (2 * s ^ 2)
        = (condSelAlphaDeriv s / condSelAlpha s) * (2 * s ^ 2) * q := by ring
      _ ≤ (5 / 2 : ℝ) * s * q := mul_le_mul_of_nonneg_right h1 hq_pos.le
      _ ≤ 4 * silu s * q := mul_le_mul_of_nonneg_right h2 hq_pos.le
      _ ≤ q * (4 * (1 + Real.exp (-2 * s)) * silu s) := by
          nlinarith [mul_nonneg hq_pos.le (show 0 ≤ silu s by linarith)]
  have hr_32 : condSelRStar s ≤ q / 32 :=
    hr_hi.trans (div_le_div_of_nonneg_left hq_pos.le (by norm_num) (by nlinarith))
  have hc_pos : 0 < condSelCLin s := by
    unfold condSelCLin; exact div_pos (sq_pos_of_pos hαd_pos) hden_c
  have hc_hi : condSelCLin s ≤ 1 / s ^ 3 := by
    unfold condSelCLin
    rw [div_le_div_iff₀ hden_c (by positivity)]
    have hsq : (condSelAlphaDeriv s / condSelAlpha s) ^ 2 ≤ (5 / (4 * s)) ^ 2 :=
      pow_le_pow_left₀ hαd_pos.le hαd_hi 2
    have h1 : (condSelAlphaDeriv s / condSelAlpha s) ^ 2 * s ^ 3 ≤ (25 / 16 : ℝ) * s := by
      have hmul := mul_le_mul_of_nonneg_right hsq (pow_nonneg hs_pos.le 3)
      have hrew : (5 / (4 * s)) ^ 2 * s ^ 3 = (25 / 16 : ℝ) * s := by field_simp [hs_pos.ne']; ring
      linarith
    have h2 : (25 / 16 : ℝ) * s ≤ 2 * silu s := by linarith
    nlinarith [show 0 ≤ silu s by linarith]
  exact ⟨hr_pos, hr_hi, hr_32, hc_pos, hc_hi, hsilu⟩

private lemma hasDerivAt_condSelLogAlphaDeriv (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun t => condSelAlphaDeriv t / condSelAlpha t)
      (-1 / s ^ 2 - Real.exp s / (1 + Real.exp s) ^ 2 +
        4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2) s := by
  have heq : (fun t => condSelAlphaDeriv t / condSelAlpha t) =ᶠ[nhds s]
      (fun t => 1 / t + 1 / (1 + Real.exp t) - 2 / (1 + Real.exp (2 * t))) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    exact condSelAlphaDeriv_div_eq_pos ht
  have hd1 : HasDerivAt (fun t : ℝ => 1 / t) (-1 / s ^ 2) s := by
    simpa [one_div, neg_div] using hasDerivAt_inv hs.ne'
  have hd2 : HasDerivAt (fun t : ℝ => 1 / (1 + Real.exp t))
      (-Real.exp s / (1 + Real.exp s) ^ 2) s := by
    have := (hasDerivAt_const s (1 : ℝ)).div ((Real.hasDerivAt_exp s).const_add 1) (by positivity)
    exact this.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ => 2 / (1 + Real.exp (2 * t)))
      (-4 * Real.exp (2 * s) / (1 + Real.exp (2 * s)) ^ 2) s := by
    have he2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * s) * 2) s :=
      (((hasDerivAt_id s).const_mul (2 : ℝ)).exp).congr_deriv (by simp)
    have := (hasDerivAt_const s (2 : ℝ)).div (he2.const_add 1) (by positivity)
    exact this.congr_deriv (by ring)
  exact ((hd1.add hd2).sub hd3).congr_of_eventuallyEq heq |>.congr_deriv (by ring)

private lemma logAlpha_second_deriv_bounds {t : ℝ} (ht : 4 ≤ t) :
    -2 / t ^ 2 ≤ -1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
        4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 ∧
    -1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
        4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 ≤ 0 := by
  have he_lo : (54 : ℝ) ≤ Real.exp t :=
    condSelAlpha_stage_bounds.2.2.2.2.2.2.1.trans (Real.exp_le_exp.mpr ht)
  have he2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have ht_pos : 0 < t := by linarith
  have h1 : Real.exp t / (1 + Real.exp t) ^ 2 ≤ 1 / t ^ 2 := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos.le 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hf3] at hsum
    have ht2_le_e : t ^ 2 ≤ Real.exp t := by nlinarith [pow_nonneg ht_pos.le 2]
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos ht_pos)]
    nlinarith [sq_nonneg (Real.exp t - t ^ 2), Real.exp_pos t]
  have h2 : 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 ≤ Real.exp t / (1 + Real.exp t) ^ 2 := by
    rw [he2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ Real.exp t * (Real.exp t ^ 4 - 4 * Real.exp t ^ 3 - 6 * Real.exp t ^ 2 - 4 * Real.exp t - 1) := by
      have : 0 ≤ Real.exp t ^ 2 * (Real.exp t - 5) := by nlinarith
      nlinarith [sq_nonneg (Real.exp t - 10)]
    linarith
  have hnn : 0 ≤ 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2 := by positivity
  have h1t2_nn : 0 ≤ 1 / t ^ 2 := by positivity
  constructor
  · have hrew : -2 / t ^ 2 = -(1 / t ^ 2) - 1 / t ^ 2 := by ring
    rw [hrew, neg_div]
    linarith
  · rw [neg_div]
    linarith

private lemma alpha_ratio_linear_error {s s₁ : ℝ} (hs : 4 ≤ s) (hss : s ≤ s₁)
    (hds : s₁ - s ≤ 1 / 4) :
    |(condSelAlpha s₁ / condSelAlpha s - 1) -
      (condSelAlphaDeriv s / condSelAlpha s) * (s₁ - s)| ≤
      2 * (s₁ - s) ^ 2 / s ^ 2 := by
  have hs_pos : 0 < s := by linarith
  set Δs := s₁ - s
  have hΔs_nn : 0 ≤ Δs := by linarith
  set a₀ := condSelAlphaDeriv s / condSelAlpha s
  have ha₀_pos : 0 < a₀ := div_pos (condSelAlphaDeriv_pos hs_pos) (condSelAlpha_pos hs_pos)
  have ha₀_hi : a₀ ≤ 5 / (4 * s) := condSelAlphaDeriv_div_le_five_quarters hs
  let gHi : ℝ → ℝ := fun t => Real.log (condSelAlpha t) - a₀ * t
  have hanti_a : AntitoneOn (fun t => condSelAlphaDeriv t / condSelAlpha t) (Set.Ici 4) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 4)
      (fun t ht => (hasDerivAt_condSelLogAlphaDeriv t (by linarith [show 4 ≤ t from ht])).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_condSelLogAlphaDeriv t (by linarith [show 4 ≤ t from interior_subset ht])).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht4 : 4 ≤ t := interior_subset ht
        rw [(hasDerivAt_condSelLogAlphaDeriv t (by linarith)).deriv]
        exact (logAlpha_second_deriv_bounds ht4).2)
  have hlo_a : ∀ t ∈ Set.Icc s s₁, a₀ - 2 * (t - s) / s ^ 2 ≤ condSelAlphaDeriv t / condSelAlpha t := by
    intro t ht
    let f : ℝ → ℝ := fun x => condSelAlphaDeriv x / condSelAlpha x + 2 * x / s ^ 2
    have hdf : ∀ x ∈ Set.Icc s t, HasDerivAt f
        ((-1 / x ^ 2 - Real.exp x / (1 + Real.exp x) ^ 2 +
          4 * Real.exp (2 * x) / (1 + Real.exp (2 * x)) ^ 2) + 2 / s ^ 2) x := fun x hx =>
      (hasDerivAt_condSelLogAlphaDeriv x (by linarith [hx.1])).add
        ((((hasDerivAt_id x).const_mul 2).div_const (s ^ 2)).congr_deriv (by ring))
    have hmo : MonotoneOn f (Set.Icc s t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc s t)
        (fun x hx => (hdf x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hdf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          have hxm := interior_subset hx
          rw [(hdf x hxm).deriv]
          have hlb := (logAlpha_second_deriv_bounds (hs.trans hxm.1)).1
          have hcmp : -2 / s ^ 2 ≤ -2 / x ^ 2 := by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hs_pos)
              (by nlinarith [hxm.1])
          have hsum0 : -2 / s ^ 2 + 2 / s ^ 2 = 0 := by ring
          linarith)
    have h := hmo ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp only [f] at h
    have hrew : 2 * t / s ^ 2 - 2 * s / s ^ 2 = 2 * (t - s) / s ^ 2 := by ring
    linarith
  have hlog_hi : Real.log (condSelAlpha s₁ / condSelAlpha s) ≤ a₀ * Δs := by
    have hdg : ∀ t ∈ Set.Icc s s₁, HasDerivAt gHi (condSelAlphaDeriv t / condSelAlpha t - a₀) t :=
      fun t ht => ((hasDerivAt_condSelAlpha t).log (condSelAlpha_pos (by linarith [ht.1])).ne').sub
        (((hasDerivAt_id t).const_mul a₀).congr_deriv (mul_one a₀))
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc s s₁)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hdg t (interior_subset ht)).deriv]
        linarith [hanti_a hs (hs.trans (interior_subset ht).1) (interior_subset ht).1])
    have h := hanti ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
    dsimp only [gHi] at h
    rw [Real.log_div (condSelAlpha_pos (by linarith)).ne' (condSelAlpha_pos hs_pos).ne']; linarith
  have hlog_lo : a₀ * Δs - Δs ^ 2 / s ^ 2 ≤ Real.log (condSelAlpha s₁ / condSelAlpha s) := by
    let gLo : ℝ → ℝ := fun t => Real.log (condSelAlpha t) - a₀ * t + (t - s) ^ 2 / s ^ 2
    have hdg : ∀ t ∈ Set.Icc s s₁, HasDerivAt gLo
        (condSelAlphaDeriv t / condSelAlpha t - a₀ + 2 * (t - s) / s ^ 2) t := fun t ht => by
      have h1 : HasDerivAt (fun x => Real.log (condSelAlpha x) - a₀ * x)
          (condSelAlphaDeriv t / condSelAlpha t - a₀) t :=
        ((hasDerivAt_condSelAlpha t).log (condSelAlpha_pos (by linarith [ht.1])).ne').sub
          (((hasDerivAt_id t).const_mul a₀).congr_deriv (mul_one a₀))
      have h2 : HasDerivAt (fun x => (x - s) ^ 2 / s ^ 2) (2 * (t - s) / s ^ 2) t :=
        (((((hasDerivAt_id t).sub_const s).pow 2).div_const (s ^ 2))).congr_deriv (by norm_num)
      exact h1.add h2
    have hmo := monotoneOn_of_deriv_nonneg (convex_Icc s s₁)
      (fun t ht => (hdg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hdg t (interior_subset ht)).deriv]; linarith [hlo_a t (interior_subset ht)])
    have h := hmo ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
    dsimp only [gLo] at h
    rw [Real.log_div (condSelAlpha_pos (by linarith)).ne' (condSelAlpha_pos hs_pos).ne']
    have h0 : (s - s) ^ 2 / s ^ 2 = 0 := by ring
    dsimp only [Δs]; linarith
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hα1_pos : 0 < condSelAlpha s₁ := condSelAlpha_pos (by linarith)
  have hr_eq : condSelAlpha s₁ / condSelAlpha s = Real.exp (Real.log (condSelAlpha s₁ / condSelAlpha s)) :=
    (Real.exp_log (div_pos hα1_pos hα_pos)).symm
  have hu_hi : a₀ * Δs ≤ 1 / 2 := by
    have : a₀ ≤ 5 / 16 := ha₀_hi.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
    nlinarith
  have hupper : condSelAlpha s₁ / condSelAlpha s ≤ 1 + a₀ * Δs + (a₀ * Δs) ^ 2 := by
    rw [hr_eq]; exact (Real.exp_le_exp.mpr hlog_hi).trans
      (exp_le_one_add_add_sq_a58 (mul_nonneg ha₀_pos.le hΔs_nn) hu_hi)
  have hlower : 1 + a₀ * Δs - Δs ^ 2 / s ^ 2 ≤ condSelAlpha s₁ / condSelAlpha s := by
    rw [hr_eq]; linarith [Real.add_one_le_exp (a₀ * Δs - Δs ^ 2 / s ^ 2),
      Real.exp_le_exp.mpr hlog_lo]
  have ha₀_sq : (a₀ * Δs) ^ 2 ≤ 2 * Δs ^ 2 / s ^ 2 := by
    have : a₀ ^ 2 ≤ (5 / (4 * s)) ^ 2 := pow_le_pow_left₀ ha₀_pos.le ha₀_hi 2
    have hmul := mul_le_mul_of_nonneg_right this (sq_nonneg Δs)
    rw [mul_pow]; nlinarith [show (5 / (4 * s)) ^ 2 * Δs ^ 2 = (25 / 16 : ℝ) * (Δs ^ 2 / s ^ 2) by ring,
      show 2 * Δs ^ 2 / s ^ 2 = 2 * (Δs ^ 2 / s ^ 2) by ring,
      div_nonneg (sq_nonneg Δs) (sq_nonneg s)]
  have hds2_nn : 0 ≤ Δs ^ 2 / s ^ 2 := div_nonneg (sq_nonneg Δs) (sq_nonneg s)
  have h2eq : 2 * Δs ^ 2 / s ^ 2 = 2 * (Δs ^ 2 / s ^ 2) := by ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma condSelRStar_drop_le {s s₁ : ℝ} (hs : 4 ≤ s) (hss : s ≤ s₁) :
    0 ≤ condSelRStar s - condSelRStar s₁ ∧
    condSelRStar s - condSelRStar s₁ ≤ 3 * condSelRStar s * (s₁ - s) := by
  have hrew : ∀ t : ℝ, 0 < t →
      condSelRStar t = (1 / 4 : ℝ) * (condSelAlphaDeriv t / condSelAlpha t) *
        (silu t)⁻¹ * (Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) := fun t ht => by
    unfold condSelRStar
    have hn : Real.exp (-2 * t) = (Real.exp (2 * t))⁻¹ := by
      rw [show (-2 * t : ℝ) = -(2 * t) by ring, Real.exp_neg]
    rw [hn]
    have hp : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
    have hs' : 0 < silu t := silu_pos_of_pos ht
    field_simp [hp.ne', hs'.ne', (show 1 + Real.exp (2 * t) ≠ 0 by positivity),
      (show 1 + (Real.exp (2 * t))⁻¹ ≠ 0 by positivity)]
    ring
  have hd_log : ∀ t : ℝ, 4 ≤ t →
      HasDerivAt (fun x => Real.log (condSelRStar x))
        ((-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
            4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
          (condSelAlphaDeriv t / condSelAlpha t) -
          siluDeriv t / silu t + 2 - 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t))) t := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have heq : (fun x => Real.log (condSelRStar x)) =ᶠ[nhds t]
        (fun x => Real.log (1 / 4 : ℝ) + Real.log (condSelAlphaDeriv x / condSelAlpha x) -
          Real.log (silu x) + 2 * x - 2 * Real.log (1 + Real.exp (2 * x))) := by
      filter_upwards [lt_mem_nhds ht_pos] with x hx
      have hαd : 0 < condSelAlphaDeriv x / condSelAlpha x :=
        div_pos (condSelAlphaDeriv_pos hx) (condSelAlpha_pos hx)
      have hsl : 0 < silu x := silu_pos_of_pos hx
      have he : 0 < Real.exp (2 * x) := Real.exp_pos (2 * x)
      have h1e : 0 < 1 + Real.exp (2 * x) := by positivity
      rw [hrew x hx, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hαd.ne',
        Real.log_inv, Real.log_div he.ne' (pow_ne_zero 2 h1e.ne'), Real.log_exp, Real.log_pow]
      push_cast; ring
    have hαd_pos : 0 < condSelAlphaDeriv t / condSelAlpha t :=
      div_pos (condSelAlphaDeriv_pos ht_pos) (condSelAlpha_pos ht_pos)
    have h1 := (hasDerivAt_const t (Real.log (1 / 4 : ℝ))).add
      ((hasDerivAt_condSelLogAlphaDeriv t ht_pos).log hαd_pos.ne')
    have h2 := (hasDerivAt_silu' t).log (silu_pos_of_pos ht_pos).ne'
    have h3 := ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (mul_one 2)
    have he2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * t) * 2) t :=
      (((hasDerivAt_id t).const_mul (2 : ℝ)).exp).congr_deriv (by simp)
    have h4 := ((he2.const_add 1).log (by positivity)).const_mul (2 : ℝ)
    exact ((((h1.sub h2).add h3).sub h4).congr_of_eventuallyEq heq).congr_deriv (by ring)
  have hderiv_bd : ∀ t : ℝ, 4 ≤ t →
      -3 ≤ (-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
              4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
            (condSelAlphaDeriv t / condSelAlpha t) -
            siluDeriv t / silu t + 2 - 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ∧
      (-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
              4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
            (condSelAlphaDeriv t / condSelAlpha t) -
            siluDeriv t / silu t + 2 - 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ≤ 0 := by
    intro t ht
    have ht_pos : 0 < t := by linarith
    have hd2 := logAlpha_second_deriv_bounds ht
    have hαd_lo : 1 / t < condSelAlphaDeriv t / condSelAlpha t :=
      condSelAlphaDeriv_div_gt_inv (by linarith)
    have hαd_pos : 0 < condSelAlphaDeriv t / condSelAlpha t := by linarith [div_pos one_pos ht_pos]
    have ht1 : (-2 / t ^ 2) / (1 / t) ≤
        (-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
          4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
        (condSelAlphaDeriv t / condSelAlpha t) := by
      have h1 := div_le_div_of_nonneg_right hd2.1 hαd_pos.le
      have h2 : (-2 / t ^ 2) / (1 / t) ≤ (-2 / t ^ 2) / (condSelAlphaDeriv t / condSelAlpha t) := by
        rw [show (-2 / t ^ 2) / (1 / t) = -(2 / t ^ 2 / (1 / t)) by ring,
          show (-2 / t ^ 2) / (condSelAlphaDeriv t / condSelAlpha t) =
            -(2 / t ^ 2 / (condSelAlphaDeriv t / condSelAlpha t)) by ring, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hαd_lo.le
      exact h2.trans h1
    have ht1_lo : -(1 / 2 : ℝ) ≤ (-2 / t ^ 2) / (1 / t) := by
      rw [show (-2 / t ^ 2) / (1 / t) = -2 / t by field_simp [ht_pos.ne'], neg_div, neg_le_neg_iff]
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht).trans (by norm_num)
    have ht1_hi : (-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
          4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
        (condSelAlphaDeriv t / condSelAlpha t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hd2.2 hαd_pos.le
    have hsilu_lo : (49 / 50 : ℝ) * t ≤ silu t := (condSelRStar_and_cLin_bounds ht).2.2.2.2.2
    have hsd_hi : siluDeriv t ≤ 5 / 4 := siluDeriv_le_five_quarters ht_pos.le
    have hsd_pos : 0 < siluDeriv t := siluDeriv_pos_of_nonneg ht_pos.le
    have ht2_lo : siluDeriv t / silu t ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have ht2_hi : 0 ≤ siluDeriv t / silu t := div_nonneg hsd_pos.le (by linarith)
    have he8 : (2916 : ℝ) ≤ Real.exp (2 * t) :=
      condSelAlpha_stage_bounds.2.2.2.2.2.2.2.trans (Real.exp_le_exp.mpr (by linarith))
    have ht3_lo : 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have ht3_hi : 2 ≤ 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    constructor <;> linarith
  have hrs_pos : 0 < condSelRStar s := (condSelRStar_and_cLin_bounds hs).1
  have hrs1_pos : 0 < condSelRStar s₁ := (condSelRStar_and_cLin_bounds (hs.trans hss)).1
  have hanti : AntitoneOn (fun x => Real.log (condSelRStar x)) (Set.Icc s s₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc s s₁)
      (fun t ht => (hd_log t (hs.trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => (hd_log t (hs.trans (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd_log t (hs.trans (interior_subset ht).1)).deriv]
        exact (hderiv_bd t (hs.trans (interior_subset ht).1)).2)
  have hmono : MonotoneOn (fun x => Real.log (condSelRStar x) + 3 * x) (Set.Icc s s₁) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s s₁)
      (fun t ht => ((hd_log t (hs.trans ht.1)).add
        (((hasDerivAt_id t).const_mul 3).congr_deriv (mul_one 3))).continuousAt.continuousWithinAt)
      (fun t ht => ((hd_log t (hs.trans (interior_subset ht).1)).add
        (((hasDerivAt_id t).const_mul 3).congr_deriv (mul_one 3))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht4 : 4 ≤ t := hs.trans (interior_subset ht).1
        have hsum : HasDerivAt (fun x => Real.log (condSelRStar x) + 3 * x)
            (((-1 / t ^ 2 - Real.exp t / (1 + Real.exp t) ^ 2 +
                4 * Real.exp (2 * t) / (1 + Real.exp (2 * t)) ^ 2) /
              (condSelAlphaDeriv t / condSelAlpha t) -
              siluDeriv t / silu t + 2 - 4 * Real.exp (2 * t) / (1 + Real.exp (2 * t))) + 3) t :=
          (hd_log t ht4).add (((hasDerivAt_id t).const_mul 3).congr_deriv (mul_one 3))
        rw [hsum.deriv]
        linarith [(hderiv_bd t ht4).1])
  have hlog_hi : Real.log (condSelRStar s₁) ≤ Real.log (condSelRStar s) :=
    hanti ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss
  have hlog_lo : Real.log (condSelRStar s) - 3 * (s₁ - s) ≤ Real.log (condSelRStar s₁) := by
    have := hmono ⟨le_rfl, hss⟩ ⟨hss, le_rfl⟩ hss; linarith
  constructor
  · have := Real.exp_le_exp.mpr hlog_hi
    rw [Real.exp_log hrs1_pos, Real.exp_log hrs_pos] at this; linarith
  · have h1 := Real.exp_le_exp.mpr hlog_lo
    rw [Real.exp_sub, Real.exp_log hrs_pos, Real.exp_log hrs1_pos] at h1
    have h2 : condSelRStar s * Real.exp (-3 * (s₁ - s)) ≤ condSelRStar s₁ := by
      rw [show -3 * (s₁ - s) = -(3 * (s₁ - s)) by ring, Real.exp_neg, ← div_eq_mul_inv]; exact h1
    have h3 : 1 - 3 * (s₁ - s) ≤ Real.exp (-3 * (s₁ - s)) := by
      linarith [Real.add_one_le_exp (-3 * (s₁ - s))]
    nlinarith

set_option maxHeartbeats 1600000 in
/-- **A58 Theorem 3 (`condSelRStar_tube_step`)**:
Exact 1-step contraction inside the `r*`-centered exponentially tight ridge tube
`|(c² α(s) - 1) - condSelRStar s| ≤ 1 / (2 * (1 + exp (2 * s)))` for **ALL `η > 0`**,
**ALL `s ≥ 4`**, and **ALL `0 < η * silu s ≤ 1 - 1 / s³`**!
Upgrades `A57.condSelTube_step`'s `3/4` cap to the sharp 2D Hessian EoS scaling `1 - 1 / s³`. -/
theorem condSelRStar_tube_step {η c s : ℝ}
    (hη : 0 < η) (hc : 0 < c) (hs : 4 ≤ s) (hz_hi : η * silu s ≤ 1 - 1 / s ^ 3)
    (htube : |c ^ 2 * condSelAlpha s - 1 - condSelRStar s| ≤ condSelTubeRadius s) :
    let p₁ := condSelGDStep η (c, s)
    let q := 1 / (1 + Real.exp (2 * s))
    0 < p₁.1 ∧
    s < p₁.2 ∧
    condSelGradS c s ≤ -q / 8 ∧
    η * q / 8 ≤ p₁.2 - s ∧
    p₁.2 - s ≤ (3 / 4 : ℝ) * η * q ∧
    |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1 - condSelRStar p₁.2| ≤ condSelTubeRadius p₁.2 := by
  intro p₁ q
  have hs_pos : 0 < s := by linarith
  have hα_pos : 0 < condSelAlpha s := condSelAlpha_pos hs_pos
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  obtain ⟨hq_le, hs3q, hs2q, hsq⟩ := s_cube_mul_q_le_ge_four hs
  obtain ⟨hr_pos, hr_hi, hr_32, hcl_pos, hcl_hi, hsilu_lo⟩ := condSelRStar_and_cLin_bounds hs
  have hsilu_pos : 0 < silu s := by linarith
  set z : ℝ := η * silu s
  have hz_pos : 0 < z := mul_pos hη hsilu_pos
  have hz_lt1 : z < 1 := by linarith [div_pos one_pos (pow_pos hs_pos 3)]
  set y : ℝ := c ^ 2 * condSelAlpha s
  set rs : ℝ := condSelRStar s
  set a₀ : ℝ := condSelAlphaDeriv s / condSelAlpha s
  set cl : ℝ := condSelCLin s
  set d : ℝ := y - 1
  set e : ℝ := d - rs
  have hBs_eq : condSelTubeRadius s = q / 2 := by
    dsimp only [condSelTubeRadius, q]; rw [div_div, mul_comm]
  have he_abs : |e| ≤ q / 2 := by rwa [hBs_eq] at htube
  have hd_abs : |d| ≤ (3 / 5 : ℝ) * q := by
    have : d = e + rs := by dsimp only [e]; ring
    rw [this]; exact (abs_add_le _ _).trans (by rw [abs_of_pos hr_pos]; linarith)
  have hy_pos : 0 < y := mul_pos (sq_pos_of_pos hc) hα_pos
  -- Step 1: exact `condSelGradS` two-sided bounds
  have hgs_eq := condSelGradS_eq_fac (c := c) hs_pos
  have hαd_pos : 0 < a₀ := div_pos (condSelAlphaDeriv_pos hs_pos) hα_pos
  have hαd_hi : a₀ ≤ 5 / (4 * s) := condSelAlphaDeriv_div_le_five_quarters hs
  have hαd_516 : a₀ ≤ 5 / 16 :=
    hαd_hi.trans (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hinv_pos : 0 < 1 / (1 + Real.exp (-2 * s)) := by positivity
  have hinv_hi : 1 / (1 + Real.exp (-2 * s)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Real.exp_pos (-2 * s)]) (by positivity)
  have hinv_lo : (1 / 2 : ℝ) ≤ 1 / (1 + Real.exp (-2 * s)) := by
    have : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (show (1 / 2 : ℝ) = 1 / (1 + 1) by norm_num) ▸
      one_div_le_one_div_of_le (by positivity) (by linarith)
  have hterm_abs : |y * d * a₀| ≤ (1 / 4 : ℝ) * q := by
    have hy_le : y ≤ 6 / 5 := by linarith [(abs_le.mp hd_abs).2]
    rw [abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos hαd_pos]
    exact (mul_le_mul (mul_le_mul hy_le hd_abs (abs_nonneg _) (by norm_num)) hαd_516
      hαd_pos.le (by positivity)).trans (by linarith)
  have hd_sq_le : d ^ 2 ≤ (q / 2 + q / 10) ^ 2 := by
    have : |d| ≤ (3 / 5 : ℝ) * q := hd_abs
    rw [← sq_abs]; nlinarith [abs_nonneg d]
  have hgs_hi : condSelGradS c s ≤ -q / 8 := by
    rw [hgs_eq]; dsimp only [y, q, d, a₀]
    have hbr : q * (d ^ 2 - 1) + y * d * a₀ ≤ -(1 / 2 : ℝ) * q := by
      have : d ^ 2 ≤ 1 / 5 := by nlinarith
      nlinarith [(abs_le.mp hterm_abs).2]
    nlinarith [mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hinv_pos.le)]
  have hgs_lo : -(3 / 4 : ℝ) * q ≤ condSelGradS c s := by
    rw [hgs_eq]; dsimp only [y, q, d, a₀]
    have hbr : -(3 / 2 : ℝ) * q ≤ q * (d ^ 2 - 1) + y * d * a₀ := by
      nlinarith [sq_nonneg d, (abs_le.mp hterm_abs).1]
    nlinarith [mul_le_mul_of_nonneg_left hbr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hinv_pos.le)]
  -- Step 2: `p₁` step bounds
  set Δs : ℝ := p₁.2 - s
  have hΔs_lo : η * q / 8 ≤ Δs := by dsimp only [Δs, p₁, condSelGDStep]; linarith [mul_le_mul_of_nonneg_left hgs_hi hη.le]
  have hΔs_hi : Δs ≤ (3 / 4 : ℝ) * η * q := by dsimp only [Δs, p₁, condSelGDStep]; linarith [mul_le_mul_of_nonneg_left hgs_lo hη.le]
  have hs1_gt : s < p₁.2 := by linarith [mul_pos hη hq_pos]
  have hc1_eq : p₁.1 = c * (1 - z * d) := by
    dsimp only [p₁, condSelGDStep, z, d, y]; rw [condSelGradC_exact_factor]; ring
  have hc1_pos : 0 < p₁.1 := by
    rw [hc1_eq]; exact mul_pos hc (by nlinarith [(abs_le.mp hd_abs).2])
  have hη_le : η ≤ (50 / 49 : ℝ) * z / s := by
    rw [le_div_iff₀ hs_pos]; dsimp only [z]; nlinarith
  have hΔs_zq : Δs ≤ z * q / s := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 3 / 4)) hq_pos.le
    have h2 : (3 / 4 : ℝ) * ((50 / 49 : ℝ) * z / s) * q ≤ z * q / s := by
      have hc : (3 / 4 : ℝ) * (50 / 49 : ℝ) ≤ 1 := by norm_num
      have hm := mul_le_mul_of_nonneg_right hc (div_nonneg (mul_nonneg hz_pos.le hq_pos.le) hs_pos.le)
      calc (3 / 4 : ℝ) * ((50 / 49 : ℝ) * z / s) * q
          = (3 / 4 : ℝ) * (50 / 49 : ℝ) * (z * q / s) := by ring
        _ ≤ 1 * (z * q / s) := hm
        _ = z * q / s := one_mul _
    exact hΔs_hi.trans (h1.trans h2)
  have hΔs_quarter : Δs ≤ 1 / 4 := by
    have hzq : z * q ≤ 1 * (1 / 2900) := mul_le_mul hz_lt1.le hq_le hq_pos.le zero_le_one
    have hd : z * q / s ≤ 1 * (1 / 2900) / 4 :=
      div_le_div₀ (by norm_num) hzq (by norm_num) hs
    linarith
  -- Step 3: Exact `e₁` decomposition & 6-term error budget!
  set r : ℝ := condSelAlpha p₁.2 / condSelAlpha s
  have hy1_eq : p₁.1 ^ 2 * condSelAlpha p₁.2 = y * (1 - z * d) ^ 2 * r := by
    rw [hc1_eq]; dsimp only [y, r]; field_simp [hα_pos.ne']
  have hαΔs_eq : a₀ * Δs =
      2 * z * rs - cl * z * rs - cl * z * e - (2 * z * rs + cl * z) * d ^ 2 := by
    have hΔs_raw : Δs = (η / (2 * (1 + Real.exp (-2 * s)))) * (q * (1 - d ^ 2) - (1 + d) * d * a₀) := by
      have : Δs = -η * condSelGradS c s := by dsimp only [Δs, p₁, condSelGDStep]; ring
      rw [this, hgs_eq]
      dsimp only [y, q, d, a₀]
      field_simp [hα_pos.ne', (show 1 + Real.exp (-2 * s) ≠ 0 by positivity),
        (show 1 + Real.exp (2 * s) ≠ 0 by positivity)]
      ring
    have h1 : a₀ * (η / (2 * (1 + Real.exp (-2 * s)))) * q = 2 * z * rs := by
      dsimp only [z, rs, condSelRStar, a₀, q]
      field_simp [hsilu_pos.ne', (show 1 + Real.exp (-2 * s) ≠ 0 by positivity)]
      ring
    have h2 : a₀ * (η / (2 * (1 + Real.exp (-2 * s)))) * a₀ = cl * z := by
      dsimp only [z, cl, condSelCLin, a₀]
      field_simp [hsilu_pos.ne', (show 1 + Real.exp (-2 * s) ≠ 0 by positivity)]
    have h3 : d = rs + e := by dsimp only [e]; ring
    rw [hΔs_raw]
    calc a₀ * ((η / (2 * (1 + Real.exp (-2 * s)))) * (q * (1 - d ^ 2) - (1 + d) * d * a₀))
        = (a₀ * (η / (2 * (1 + Real.exp (-2 * s)))) * q) * (1 - d ^ 2) -
            (a₀ * (η / (2 * (1 + Real.exp (-2 * s)))) * a₀) * (d + d ^ 2) := by ring
      _ = 2 * z * rs * (1 - d ^ 2) - cl * z * (rs + e + d ^ 2) := by rw [h1, h2, h3]
      _ = 2 * z * rs - cl * z * rs - cl * z * e - (2 * z * rs + cl * z) * d ^ 2 := by ring
  set Rα : ℝ := (r - 1) - a₀ * Δs
  set err : ℝ := (rs - condSelRStar p₁.2) - cl * z * rs - (2 * z * rs + cl * z) * d ^ 2 +
      (y * (1 - z * d) ^ 2 - 1) * (r - 1) + Rα - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3
  have he1_eq : p₁.1 ^ 2 * condSelAlpha p₁.2 - 1 - condSelRStar p₁.2 =
      (1 - 2 * z - cl * z) * e + err := by
    rw [hy1_eq]
    have hg_exp : y * (1 - z * d) ^ 2 =
        1 + (1 - 2 * z) * d - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3 := by
      have : y = 1 + d := by dsimp only [d]; ring
      rw [this]; ring
    have hr_exp : r - 1 = a₀ * Δs + Rα := by dsimp only [Rα]; ring
    have hd_exp : d = rs + e := by dsimp only [e]; ring
    dsimp only [err]
    calc y * (1 - z * d) ^ 2 * r - 1 - condSelRStar p₁.2
        = (y * (1 - z * d) ^ 2 - 1) + (r - 1) + (y * (1 - z * d) ^ 2 - 1) * (r - 1) -
            condSelRStar p₁.2 := by ring
      _ = ((1 - 2 * z) * (rs + e) - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3) +
            (2 * z * rs - cl * z * rs - cl * z * e - (2 * z * rs + cl * z) * d ^ 2 + Rα) +
            (y * (1 - z * d) ^ 2 - 1) * (r - 1) - condSelRStar p₁.2 := by
            rw [hg_exp, hr_exp, hαΔs_eq]; rw [hd_exp]; ring
      _ = (1 - 2 * z - cl * z) * e +
            ((rs - condSelRStar p₁.2) - cl * z * rs - (2 * z * rs + cl * z) * d ^ 2 +
              (y * (1 - z * d) ^ 2 - 1) * (r - 1) + Rα - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3) := by
            ring
  -- Bound the 6 error pieces against `z * (q / 2) / s³`!
  set unit : ℝ := z * (q / 2) / s ^ 3
  have hunit_pos : 0 < unit := by dsimp only [unit]; positivity
  have hzq2_le : z * q ^ 2 ≤ (1 / 20 : ℝ) * unit := by
    dsimp only [unit]; rw [show (1 / 20 : ℝ) * (z * (q / 2) / s ^ 3) = z * q / (40 * s ^ 3) by ring,
      le_div_iff₀ (by positivity)]
    have h40 : 40 * (s ^ 3 * q) ≤ 1 := by linarith
    calc z * q ^ 2 * (40 * s ^ 3) = (z * q) * (40 * (s ^ 3 * q)) := by ring
      _ ≤ (z * q) * 1 := mul_le_mul_of_nonneg_left h40 (mul_nonneg hz_pos.le hq_pos.le)
      _ = z * q := mul_one _
  have hE1 : |rs - condSelRStar p₁.2| ≤ (1 / 20 : ℝ) * unit := by
    obtain ⟨h0, hhi⟩ := condSelRStar_drop_le hs hs1_gt.le
    rw [abs_of_nonneg h0]
    have : 3 * rs * Δs ≤ 3 * (q / (2 * s ^ 2)) * (z * q / s) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr_hi (by norm_num)) hΔs_zq (by linarith) (by positivity)
    have hrew : 3 * (q / (2 * s ^ 2)) * (z * q / s) = (3 / 2 : ℝ) * z * q ^ 2 / s ^ 3 := by ring
    have hfin : (3 / 2 : ℝ) * z * q ^ 2 / s ^ 3 ≤ (1 / 20 : ℝ) * unit := by
      dsimp only [unit]; rw [show (1 / 20 : ℝ) * (z * (q / 2) / s ^ 3) = (1 / 40 : ℝ) * z * q / s ^ 3 by ring]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hz_pos.le hq_pos.le]) (by positivity)
    exact hhi.trans (this.trans (by linarith))
  have hE2 : |cl * z * rs| ≤ (1 / 16 : ℝ) * unit := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul (mul_le_mul_of_nonneg_right hcl_hi hz_pos.le) hr_32 hr_pos.le (by positivity)
    exact this.trans_eq (by dsimp only [unit]; ring)
  have hs2_ge16 : (16 : ℝ) ≤ s ^ 2 := by nlinarith only [hs]
  have hs3_ge64 : (64 : ℝ) ≤ s ^ 3 := by nlinarith only [hs, hs2_ge16]
  have hs4_ge256 : (256 : ℝ) ≤ s ^ 4 := by nlinarith only [hs2_ge16]
  have hd_le_q : |d| ≤ q := by linarith only [hd_abs, hq_pos]
  have hd2_le_q2 : d ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg d) hd_le_q 2
  have hE3 : |(2 * z * rs + cl * z) * d ^ 2| ≤ (1 / 20 : ℝ) * unit := by
    rw [abs_of_nonneg (by positivity)]
    have hcl64 : cl ≤ 1 / 64 := hcl_hi.trans (one_div_le_one_div_of_le (by norm_num) hs3_ge64)
    have hcoef : 2 * z * rs + cl * z ≤ z := by
      have h1 : 2 * rs + cl ≤ 1 := by linarith only [hr_32, hq_le, hcl64]
      calc 2 * z * rs + cl * z = z * (2 * rs + cl) := by ring
        _ ≤ z * 1 := mul_le_mul_of_nonneg_left h1 hz_pos.le
        _ = z := mul_one z
    exact (mul_le_mul hcoef hd2_le_q2 (sq_nonneg d) hz_pos.le).trans hzq2_le
  have hRα : |Rα| ≤ (1 / 20 : ℝ) * unit := by
    have h1 := alpha_ratio_linear_error hs hs1_gt.le hΔs_quarter
    have hΔs_nn : 0 ≤ Δs := by linarith only [hΔs_lo, mul_pos hη hq_pos]
    have h2 : 2 * Δs ^ 2 / s ^ 2 ≤ 2 * (z * q / s) ^ 2 / s ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔs_nn hΔs_zq 2) (by norm_num))
        (sq_pos_of_pos hs_pos).le
    have h3 : 2 * (z * q / s) ^ 2 / s ^ 2 ≤ z * q ^ 2 := by
      rw [show 2 * (z * q / s) ^ 2 / s ^ 2 = (2 * z / s ^ 4) * (z * q ^ 2) by ring]
      have hdiv : 2 * z / s ^ 4 ≤ 1 :=
        div_le_one_of_le₀ (by linarith only [hz_lt1, hs4_ge256]) (pow_pos hs_pos 4).le
      exact (mul_le_mul_of_nonneg_right hdiv (mul_nonneg hz_pos.le (sq_nonneg q))).trans_eq (one_mul _)
    exact h1.trans (h2.trans (h3.trans hzq2_le))
  have hE4 : |(y * (1 - z * d) ^ 2 - 1) * (r - 1)| ≤ (1 / 20 : ℝ) * unit := by
    have hfac : |y * (1 - z * d) ^ 2 - 1| ≤ 2 * q := by
      have hg_exp : y * (1 - z * d) ^ 2 - 1 = (1 - 2 * z) * d - z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3 := by
        have : y = 1 + d := by dsimp only [d]; ring
        rw [this]; ring
      rw [hg_exp]
      have h1 : |(1 - 2 * z) * d| ≤ q := by
        have h12 : |1 - 2 * z| ≤ 1 := abs_le.mpr ⟨by linarith only [hz_lt1], by linarith only [hz_pos]⟩
        rw [abs_mul]
        exact (mul_le_mul h12 hd_le_q (abs_nonneg d) zero_le_one).trans_eq (one_mul q)
      have h2 : |z * (2 - z) * d ^ 2| ≤ q / 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hz_pos.le (by linarith only [hz_lt1])) (sq_nonneg d))]
        have h2z : z * (2 - z) ≤ 2 := by
          calc z * (2 - z) ≤ 1 * 2 := mul_le_mul hz_lt1.le (by linarith only [hz_pos]) (by linarith only [hz_lt1]) zero_le_one
            _ = 2 := by norm_num
        have hq2_hi : 2 * q ^ 2 ≤ q / 2 := by
          have hq4 : q ≤ 1 / 4 := hq_le.trans (by norm_num)
          calc 2 * q ^ 2 = (2 * q) * q := by ring
            _ ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right (by linarith only [hq4]) hq_pos.le
            _ = q / 2 := by ring
        exact (mul_le_mul h2z hd2_le_q2 (sq_nonneg d) (by norm_num)).trans hq2_hi
      have h3 : |z ^ 2 * d ^ 3| ≤ q / 2 := by
        have hd3 : |d ^ 3| ≤ q ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le_q 3
        have hz2 : z ^ 2 ≤ 1 := by
          calc z ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hz_pos.le hz_lt1.le 2
            _ = 1 := one_pow 2
        have hq3_hi : q ^ 3 ≤ q / 2 := by
          have hq2 : q ^ 2 ≤ 1 / 2 := by
            calc q ^ 2 ≤ (1 : ℝ) * q := by
                  rw [sq]; exact mul_le_mul_of_nonneg_right (hq_le.trans (by norm_num)) hq_pos.le
              _ = q := one_mul q
              _ ≤ 1 / 2 := hq_le.trans (by norm_num)
          calc q ^ 3 = q ^ 2 * q := by ring
            _ ≤ (1 / 2) * q := mul_le_mul_of_nonneg_right hq2 hq_pos.le
            _ = q / 2 := by ring
        rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
        exact (mul_le_mul hz2 hd3 (abs_nonneg _) zero_le_one).trans (by rw [one_mul]; exact hq3_hi)
      exact ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)).trans
        (by linarith only [])
    have hr1 : |r - 1| ≤ 2 * z * q / s ^ 2 := by
      have hΔs_nn : 0 ≤ Δs := by linarith only [hΔs_lo, mul_pos hη hq_pos]
      have haΔ : a₀ * Δs ≤ (5 / 4 : ℝ) * z * q / s ^ 2 := by
        have := mul_le_mul hαd_hi hΔs_zq hΔs_nn (by positivity)
        exact this.trans_eq (by ring)
      have hR_le : |Rα| ≤ (1 / 2 : ℝ) * z * q / s ^ 2 := by
        refine hRα.trans ?_
        dsimp only [unit]
        rw [show (1 / 20 : ℝ) * (z * (q / 2) / s ^ 3) = z * q / (40 * s ^ 3) by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcoef : s ^ 2 ≤ 20 * s ^ 3 := by
          calc s ^ 2 = 1 * s ^ 2 := (one_mul _).symm
            _ ≤ (4 * s) * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg s)
            _ = 4 * s ^ 3 := by ring
            _ ≤ 20 * s ^ 3 := by linarith only [pow_pos hs_pos 3]
        calc z * q * s ^ 2
            ≤ z * q * (20 * s ^ 3) := mul_le_mul_of_nonneg_left hcoef (mul_nonneg hz_pos.le hq_pos.le)
          _ = 1 / 2 * z * q * (40 * s ^ 3) := by ring
      have hr_eq : r - 1 = a₀ * Δs + Rα := by dsimp only [Rα]; ring
      rw [hr_eq]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (mul_nonneg hαd_pos.le hΔs_nn)]
        have hpos_t : 0 ≤ z * q / s ^ 2 := div_nonneg (mul_nonneg hz_pos.le hq_pos.le) (sq_nonneg s)
        have hsum : (5 / 4 : ℝ) * z * q / s ^ 2 + (1 / 2 : ℝ) * z * q / s ^ 2 = (7 / 4 : ℝ) * (z * q / s ^ 2) := by ring
        have h2 : 2 * z * q / s ^ 2 = 2 * (z * q / s ^ 2) := by ring
        linarith only [haΔ, hR_le, hsum, h2, hpos_t])
    rw [abs_mul]
    have hmul := mul_le_mul hfac hr1 (abs_nonneg _) (by positivity)
    have hfin : 2 * q * (2 * z * q / s ^ 2) ≤ (1 / 20 : ℝ) * unit := by
      dsimp only [unit]
      rw [show 2 * q * (2 * z * q / s ^ 2) = 4 * (s * q) * (z * q / s ^ 3) by field_simp [hs_pos.ne']; ring,
        show (1 / 20 : ℝ) * (z * (q / 2) / s ^ 3) = (1 / 40 : ℝ) * (z * q / s ^ 3) by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
    exact hmul.trans hfin
  have hE6 : |-z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3| ≤ (1 / 10 : ℝ) * unit := by
    have hd2t : d ^ 2 ≤ (9 / 25 : ℝ) * q ^ 2 := by
      rw [← sq_abs]
      calc |d| ^ 2 ≤ ((3 / 5 : ℝ) * q) ^ 2 := pow_le_pow_left₀ (abs_nonneg d) hd_abs 2
        _ = (9 / 25 : ℝ) * q ^ 2 := by ring
    have h1t : |-z * (2 - z) * d ^ 2| ≤ (18 / 25 : ℝ) * z * q ^ 2 := by
      rw [show -z * (2 - z) * d ^ 2 = -(z * (2 - z) * d ^ 2) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg hz_pos.le (by linarith only [hz_lt1])) (sq_nonneg d))]
      have h2z : z * (2 - z) ≤ 2 * z := by
        calc z * (2 - z) ≤ z * 2 := mul_le_mul_of_nonneg_left (by linarith only [hz_pos]) hz_pos.le
          _ = 2 * z := by ring
      calc z * (2 - z) * d ^ 2
          ≤ (2 * z) * ((9 / 25 : ℝ) * q ^ 2) := mul_le_mul h2z hd2t (sq_nonneg d) (by linarith only [hz_pos])
        _ = (18 / 25 : ℝ) * z * q ^ 2 := by ring
    have h2t : |z ^ 2 * d ^ 3| ≤ (1 / 25 : ℝ) * z * q ^ 2 := by
      have hd3 : |d ^ 3| ≤ q ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le_q 3
      rw [abs_mul, abs_of_nonneg (sq_nonneg z)]
      have hzq : z * q ≤ 1 / 25 := by
        calc z * q ≤ 1 * (1 / 2900) := mul_le_mul hz_lt1.le hq_le hq_pos.le zero_le_one
          _ ≤ 1 / 25 := by norm_num
      calc z ^ 2 * |d ^ 3|
          ≤ z ^ 2 * q ^ 3 := mul_le_mul_of_nonneg_left hd3 (sq_nonneg z)
        _ = (z * q) * (z * q ^ 2) := by ring
        _ ≤ (1 / 25 : ℝ) * (z * q ^ 2) := mul_le_mul_of_nonneg_right hzq (mul_nonneg hz_pos.le (sq_nonneg q))
        _ = (1 / 25 : ℝ) * z * q ^ 2 := by ring
    have hzq2_nn : 0 ≤ z * q ^ 2 := mul_nonneg hz_pos.le (sq_nonneg q)
    exact ((abs_add_le _ _).trans (add_le_add h1t h2t)).trans
      (by linarith only [hzq2_le, hzq2_nn, hunit_pos])
  have herr_abs : |err| ≤ (1 / 2 : ℝ) * unit := by
    have hsum : err = (rs - condSelRStar p₁.2) + (-(cl * z * rs)) + (-((2 * z * rs + cl * z) * d ^ 2)) +
        (y * (1 - z * d) ^ 2 - 1) * (r - 1) + Rα + (-z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3) := by
      dsimp only [err]; ring
    rw [hsum]
    have t1 := abs_add_le ((rs - condSelRStar p₁.2) + (-(cl * z * rs)) + (-((2 * z * rs + cl * z) * d ^ 2)) +
        (y * (1 - z * d) ^ 2 - 1) * (r - 1) + Rα) (-z * (2 - z) * d ^ 2 + z ^ 2 * d ^ 3)
    have t2 := abs_add_le ((rs - condSelRStar p₁.2) + (-(cl * z * rs)) + (-((2 * z * rs + cl * z) * d ^ 2)) +
        (y * (1 - z * d) ^ 2 - 1) * (r - 1)) Rα
    have t3 := abs_add_le ((rs - condSelRStar p₁.2) + (-(cl * z * rs)) + (-((2 * z * rs + cl * z) * d ^ 2)))
        ((y * (1 - z * d) ^ 2 - 1) * (r - 1))
    have t4 := abs_add_le ((rs - condSelRStar p₁.2) + (-(cl * z * rs))) (-((2 * z * rs + cl * z) * d ^ 2))
    have t5 := abs_add_le (rs - condSelRStar p₁.2) (-(cl * z * rs))
    simp only [abs_neg] at t4 t5
    linarith only [t1, t2, t3, t4, t5, hE1, hE2, hE3, hE4, hRα, hE6, hunit_pos]
  -- Step 4: Contraction `|1 - 2 z - cl * z| ≤ 1 - z / s³` & tube radius drop `≤ (1/4) * unit`!
  have hcontr : |1 - 2 * z - cl * z| ≤ 1 - z / s ^ 3 := by
    have hclz_le : cl * z ≤ z / s ^ 3 := by
      have := mul_le_mul_of_nonneg_right hcl_hi hz_pos.le
      calc cl * z ≤ (1 / s ^ 3) * z := this
        _ = z / s ^ 3 := by ring
    rcases le_or_gt 0 (1 - 2 * z - cl * z) with hnn | hneg
    · rw [abs_of_nonneg hnn]
      have h1s3 : 1 / s ^ 3 ≤ 2 := div_le_of_le_mul₀ (pow_pos hs_pos 3).le (by norm_num) (by linarith only [hs3_ge64])
      have hzs3 : z / s ^ 3 ≤ 2 * z := by
        calc z / s ^ 3 = (1 / s ^ 3) * z := by ring
          _ ≤ 2 * z := mul_le_mul_of_nonneg_right h1s3 hz_pos.le
      linarith only [hzs3, mul_pos hcl_pos hz_pos]
    · rw [abs_of_neg hneg]
      have h1 : 1 / s ^ 3 ≤ 1 - z := by linarith only [hz_hi]
      have h2 : z / s ^ 3 ≤ 1 / s ^ 3 := div_le_div_of_nonneg_right hz_lt1.le (pow_pos hs_pos 3).le
      linarith only [hclz_le, h1, h2]
  have hdrop : q / 2 - condSelTubeRadius p₁.2 ≤ (1 / 4 : ℝ) * unit := by
    have hΔs_nn : 0 ≤ Δs := by linarith only [hΔs_lo, mul_pos hη hq_pos]
    have he_diff : Real.exp (2 * p₁.2) - Real.exp (2 * s) ≤ 4 * Δs * Real.exp (2 * s) := by
      have hmul : Real.exp (2 * p₁.2) - Real.exp (2 * s) =
          Real.exp (2 * s) * (Real.exp (2 * Δs) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show 2 * s + 2 * Δs = 2 * p₁.2 by dsimp only [Δs]; ring]
      have he := exp_le_one_add_add_sq_a58 (by linarith only [hΔs_nn] : 0 ≤ 2 * Δs) (by linarith only [hΔs_quarter])
      have hsq : (2 * Δs) ^ 2 ≤ 2 * Δs := by
        calc (2 * Δs) ^ 2 = (2 * Δs) * (2 * Δs) := by ring
          _ ≤ 1 * (2 * Δs) := mul_le_mul_of_nonneg_right (by linarith only [hΔs_quarter]) (by linarith only [hΔs_nn])
          _ = 2 * Δs := one_mul _
      rw [hmul]
      calc Real.exp (2 * s) * (Real.exp (2 * Δs) - 1)
          ≤ Real.exp (2 * s) * (4 * Δs) := mul_le_mul_of_nonneg_left (by linarith only [he, hsq]) (Real.exp_pos _).le
        _ = 4 * Δs * Real.exp (2 * s) := by ring
    have hsub : q / 2 - condSelTubeRadius p₁.2 =
        (Real.exp (2 * p₁.2) - Real.exp (2 * s)) /
          (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * p₁.2))) := by
      dsimp only [q, condSelTubeRadius]
      field_simp [(show 1 + Real.exp (2 * s) ≠ 0 by positivity),
        (show 1 + Real.exp (2 * p₁.2) ≠ 0 by positivity)]; ring
    have hstep1 : q / 2 - condSelTubeRadius p₁.2 ≤ 4 * Δs * (q / 2) := by
      rw [hsub]
      have h1 := div_le_div_of_nonneg_right he_diff (by positivity : 0 ≤ 2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * p₁.2)))
      have hfac : Real.exp (2 * s) ≤ 1 + Real.exp (2 * p₁.2) := by
        linarith [Real.exp_le_exp.mpr (show 2 * s ≤ 2 * p₁.2 by linarith only [hs1_gt])]
      have h2 : 4 * Δs * Real.exp (2 * s) /
          (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * p₁.2))) ≤ 2 * Δs / (1 + Real.exp (2 * s)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos_d : 0 ≤ 4 * Δs * (1 + Real.exp (2 * s)) := by positivity
        calc 4 * Δs * Real.exp (2 * s) * (1 + Real.exp (2 * s))
            = (4 * Δs * (1 + Real.exp (2 * s))) * Real.exp (2 * s) := by ring
          _ ≤ (4 * Δs * (1 + Real.exp (2 * s))) * (1 + Real.exp (2 * p₁.2)) :=
              mul_le_mul_of_nonneg_left hfac hpos_d
          _ = 2 * Δs * (2 * (1 + Real.exp (2 * s)) * (1 + Real.exp (2 * p₁.2))) := by ring
      exact h1.trans (h2.trans_eq (by dsimp only [q]; ring))
    have hstep2 : 4 * Δs * (q / 2) ≤ (1 / 4 : ℝ) * unit := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΔs_zq (by norm_num : (0 : ℝ) ≤ 4)) (half_pos hq_pos).le
      have hrew : 4 * (z * q / s) * (q / 2) = 4 * (s ^ 2 * q) * unit := by
        dsimp only [unit]; field_simp [hs_pos.ne']
      exact hm.trans (hrew ▸ (mul_le_mul_of_nonneg_right (by linarith only [hs2_ge16, hs2q] : 4 * (s ^ 2 * q) ≤ 1 / 4) hunit_pos.le))
    exact hstep1.trans hstep2
  have habs_e1 : |p₁.1 ^ 2 * condSelAlpha p₁.2 - 1 - condSelRStar p₁.2| ≤ condSelTubeRadius p₁.2 := by
    rw [he1_eq]
    have h1 := abs_add_le ((1 - 2 * z - cl * z) * e) err
    rw [abs_mul] at h1
    have hcoeff_nn : 0 ≤ 1 - z / s ^ 3 := by
      have hdiv : z / s ^ 3 ≤ 1 := div_le_one_of_le₀ (by linarith only [hz_lt1, hs3_ge64]) (pow_pos hs_pos 3).le
      linarith only [hdiv]
    have h2 : |1 - 2 * z - cl * z| * |e| ≤ (1 - z / s ^ 3) * (q / 2) :=
      mul_le_mul hcontr he_abs (abs_nonneg _) hcoeff_nn
    have heq_u : (1 - z / s ^ 3) * (q / 2) = q / 2 - unit := by dsimp only [unit]; ring
    linarith only [h1, h2, heq_u, herr_abs, hdrop, hunit_pos]
  exact ⟨hc1_pos, hs1_gt, hgs_hi, hΔs_lo, hΔs_hi, habs_e1⟩

/-- Inductive preservation of the `r*`-centered ridge tube while `η * silu s_t ≤ 1 - 1 / s_t³`. -/
theorem condSelRStar_tube_invariant {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    ∀ t : ℕ,
      (∀ j < t,
        let pj := (condSelGDStep η)^[j] (c₀, s₀)
        η * silu pj.2 ≤ 1 - 1 / pj.2 ^ 3) →
      let pt := (condSelGDStep η)^[t] (c₀, s₀)
      0 < pt.1 ∧ s₀ ≤ pt.2 ∧
      |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2 := by
  intro t; induction t with
  | zero => intro _; exact ⟨hc₀, le_rfl, htube₀⟩
  | succ t ih =>
    intro hlt
    have hp := ih (fun j hj => hlt j (Nat.lt_succ_of_lt hj))
    have hst := condSelRStar_tube_step hη hp.1 (hs₀.trans hp.2.1)
      (hlt t (Nat.lt_succ_self t)) hp.2.2
    rw [Function.iterate_succ_apply']
    exact ⟨hst.1, hp.2.1.trans hst.2.1.le, hst.2.2.2.2.2⟩

/-- **A58 Theorem 4 (`condSel_uncond_crosses_one_sub_inv_cube`)**:
Upgrades `A57.condSel_uncond_crosses_three_quarters_eos`'s `3/4` threshold all the way to the
sharp 2D Hessian EoS scaling **`1 - 1 / s_T³ < η * silu s_T`** (which approaches `1` as `η → 0⁺`!)
for **ALL `η > 0`**, **ALL `s₀ ≥ 4`**, and **ALL `c₀ > 0`** with
`|c₀² * α(s₀) - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀`! -/
theorem condSel_uncond_crosses_one_sub_inv_cube {η c₀ s₀ : ℝ}
    (hη : 0 < η) (hc₀ : 0 < c₀) (hs₀ : 4 ≤ s₀)
    (htube₀ : |c₀ ^ 2 * condSelAlpha s₀ - 1 - condSelRStar s₀| ≤ condSelTubeRadius s₀) :
    let sHi := max s₀ (50 / (49 * η))
    let TMax := Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) + 1
    ∃ T ≤ TMax,
      let pT := (condSelGDStep η)^[T] (c₀, s₀)
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, s₀)
        0 < pt.1 ∧ s₀ ≤ pt.2 ∧
        |pt.1 ^ 2 * condSelAlpha pt.2 - 1 - condSelRStar pt.2| ≤ condSelTubeRadius pt.2 ∧
        condSelGradS pt.1 pt.2 ≤ -1 / (8 * (1 + Real.exp (2 * pt.2)))) := by
  intro sHi TMax
  have hbelow_lt : ∀ s : ℝ, 4 ≤ s → η * silu s ≤ 1 - 1 / s ^ 3 → s < sHi := fun s hs hle => by
    have hsilu := (condSelRStar_and_cLin_bounds hs).2.2.2.2.2
    have h1 : (49 / 50 : ℝ) * η * s < 1 := by
      have : 0 < 1 / s ^ 3 := div_pos one_pos (pow_pos (by linarith) 3)
      nlinarith
    have h2 : s < 50 / (49 * η) := by rw [lt_div_iff₀ (by positivity)]; linarith
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  by_contra hno
  have hall : ∀ t ≤ TMax,
      η * silu ((condSelGDStep η)^[t] (c₀, s₀)).2 ≤
        1 - 1 / ((condSelGDStep η)^[t] (c₀, s₀)).2 ^ 3 := by
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht; by_contra hgt; push_neg at hgt
      apply hno
      refine ⟨t, ht, hgt, fun j hj => ?_⟩
      have hinv := condSelRStar_tube_invariant hη hc₀ hs₀ htube₀ j
        (fun i hi => ih i (lt_trans hi hj) (by omega))
      have hst := condSelRStar_tube_step hη hinv.1 (hs₀.trans hinv.2.1)
        (ih j hj (by omega)) hinv.2.2
      have hrew : -(1 / (1 + Real.exp (2 * ((condSelGDStep η)^[j] (c₀, s₀)).2))) / 8 =
          -1 / (8 * (1 + Real.exp (2 * ((condSelGDStep η)^[j] (c₀, s₀)).2))) := by
        rw [neg_div, div_div, mul_comm (1 + _), ← neg_div]
      have hgs := hst.2.2.1
      rw [hrew] at hgs
      exact ⟨hinv.1, hinv.2.1, hinv.2.2, hgs⟩
  have hstep_lb : ∀ t < TMax,
      η / (8 * (1 + Real.exp (2 * sHi))) ≤
        ((condSelGDStep η)^[t + 1] (c₀, s₀)).2 - ((condSelGDStep η)^[t] (c₀, s₀)).2 := by
    intro t ht
    have hinv := condSelRStar_tube_invariant hη hc₀ hs₀ htube₀ t (fun j hj => hall j (by omega))
    have hst := condSelRStar_tube_step hη hinv.1 (hs₀.trans hinv.2.1) (hall t ht.le) hinv.2.2
    have hlt_hi := hbelow_lt _ (hs₀.trans hinv.2.1) (hall t ht.le)
    have hden_le : 8 * (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2)) ≤
        8 * (1 + Real.exp (2 * sHi)) := by
      linarith [Real.exp_le_exp.mpr (show 2 * ((condSelGDStep η)^[t] (c₀, s₀)).2 ≤ 2 * sHi by linarith)]
    have hmono := div_le_div_of_nonneg_left hη.le (by positivity) hden_le
    rw [Function.iterate_succ_apply']
    have heq : η * (1 / (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2))) / 8 =
        η / (8 * (1 + Real.exp (2 * ((condSelGDStep η)^[t] (c₀, s₀)).2))) := by
      rw [mul_one_div, div_div, mul_comm]
    exact hmono.trans (by linarith [hst.2.2.2.1, heq])
  have htele : ∀ k ≤ TMax,
      s₀ + (k : ℝ) * (η / (8 * (1 + Real.exp (2 * sHi)))) ≤
        ((condSelGDStep η)^[k] (c₀, s₀)).2 := fun k hk => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ]; linarith [ih (by omega), hstep_lb k (by omega)]
  have hinvT := condSelRStar_tube_invariant hη hc₀ hs₀ htube₀ TMax (fun j hj => hall j hj.le)
  have hltT := hbelow_lt _ (hs₀.trans hinvT.2.1) (hall TMax le_rfl)
  set step := η / (8 * (1 + Real.exp (2 * sHi)))
  have hstep_pos : 0 < step := by dsimp only [step]; positivity
  have hceil : (sHi - s₀) / step ≤ (Nat.ceil ((sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η) : ℝ) := by
    rw [show (sHi - s₀) / step = (sHi - s₀) * 8 * (1 + Real.exp (2 * sHi)) / η by
      dsimp only [step]; field_simp [hη.ne', (show 0 < 1 + Real.exp (2 * sHi) by positivity).ne']]
    exact Nat.le_ceil _
  have hT_gt : (sHi - s₀) / step < (TMax : ℝ) := by
    dsimp only [TMax]; rw [Nat.cast_add, Nat.cast_one]; linarith
  linarith [htele TMax le_rfl, (div_lt_iff₀ hstep_pos).mp hT_gt]

/-! ### 5. End-to-End `s₀ = 0 → 3/4 → 1 - 1 / s_T³` Theorem & Concrete Witness -/

/-- **A58 Main End-to-End Theorem (`condSel_phase0_to_near_eos_main`)**:
Starting from exact symmetric gate init **`(c₀, 0)`** with **ALL `0 < c₀ ≤ 1 / 2`** (zero lower
bound on `c₀`!) and **ALL `0 < η ≤ 1 / 8`**, zero-assumption coupled 2D `SwiGLU` discrete GD:
1. Enters `A57.condSelTubeRadius` at `s_{T_e} ≥ 4` (with `1 ≤ y_{T_e} ≤ 1 + condSelTubeRadius s_{T_e}`);
2. Crosses `A57`'s `3 / 4 < η * silu s_{T_1}` milestone;
3. Continues sharpening unconditionally past **`1 - 1 / s_T³ < η * silu s_T`** (e.g. `> 511/512`
   at `η = 1/8`!), maintaining `c_t > 0` and strictly negative gate gradient `condSelGradS < 0`
   at **every single step** `t < T`! -/
theorem condSel_phase0_to_near_eos_main {η c₀ : ℝ}
    (hη : 0 < η) (hη_hi : η ≤ 1 / 8) (hc₀ : 0 < c₀) (hc₀_hi : c₀ ≤ 1 / 2) :
    ∃ T_e T₁ T : ℕ,
      T_e ≤ T₁ ∧ T₁ ≤ T ∧
      let pE := (condSelGDStep η)^[T_e] (c₀, 0)
      let p1 := (condSelGDStep η)^[T₁] (c₀, 0)
      let pT := (condSelGDStep η)^[T] (c₀, 0)
      4 ≤ pE.2 ∧
      |pE.1 ^ 2 * condSelAlpha pE.2 - 1| ≤ condSelTubeRadius pE.2 ∧
      (3 / 4 : ℝ) < η * silu p1.2 ∧
      1 - 1 / pT.2 ^ 3 < η * silu pT.2 ∧
      (∀ t < T,
        let pt := (condSelGDStep η)^[t] (c₀, 0)
        0 < pt.1 ∧ condSelGradS pt.1 pt.2 < 0) := by
  obtain ⟨T₀, hT₀_lo, hT₀_hi, hc₀_le, hy₀_bd, htrack0⟩ :=
    condSel_phase0_reaches_two_thirds hη hη_hi hc₀ hc₀_hi
  set p0 := (condSelGDStep η)^[T₀] (c₀, 0)
  have hp0_pos : 0 < p0.1 := lt_of_lt_of_le hc₀ hc₀_le
  have hT₀_one : p0.2 ≤ 1 := by linarith
  obtain ⟨T₁', hc1_pos, hT1'_ge4, hy1_ge1, hy1_hi, htube1, htrack1⟩ :=
    condSel_phase1_enters_s4_tube hη hη_hi hp0_pos hT₀_lo hT₀_one hy₀_bd
  set T_e := T₀ + T₁'
  have hpE_eq : (condSelGDStep η)^[T_e] (c₀, 0) = (condSelGDStep η)^[T₁'] p0 := by
    dsimp only [T_e, p0]; rw [add_comm, Function.iterate_add_apply]
  set pE := (condSelGDStep η)^[T_e] (c₀, 0)
  have hpE_pos : 0 < pE.1 := by rwa [hpE_eq]
  have hpE_ge4 : 4 ≤ pE.2 := by rwa [hpE_eq]
  have hpE_tube : |pE.1 ^ 2 * condSelAlpha pE.2 - 1| ≤ condSelTubeRadius pE.2 := by rwa [hpE_eq]
  have hpE_rs_tube : |pE.1 ^ 2 * condSelAlpha pE.2 - 1 - condSelRStar pE.2| ≤
      condSelTubeRadius pE.2 := by
    have hge1 : 1 ≤ pE.1 ^ 2 * condSelAlpha pE.2 := by rwa [hpE_eq]
    have hle : pE.1 ^ 2 * condSelAlpha pE.2 ≤ 1 + condSelTubeRadius pE.2 := by rwa [hpE_eq]
    have hrs_pos : 0 < condSelRStar pE.2 := (condSelRStar_and_cLin_bounds hpE_ge4).1
    have hrs_hi : condSelRStar pE.2 ≤ condSelTubeRadius pE.2 := by
      have h32 := (condSelRStar_and_cLin_bounds hpE_ge4).2.2.1
      rw [show condSelTubeRadius pE.2 = (1 / (1 + Real.exp (2 * pE.2))) / 2 by
        unfold condSelTubeRadius; rw [div_div, mul_comm]]
      linarith [show 0 < 1 / (1 + Real.exp (2 * pE.2)) by positivity]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Invoke `A57` for the `3/4` crossing!
  obtain ⟨k₁, _, hcross34, _⟩ :=
    condSel_uncond_crosses_three_quarters_eos hη hpE_pos (by linarith) hpE_tube
  -- Invoke `condSel_uncond_crosses_one_sub_inv_cube` for the `1 - 1 / s_T³` crossing!
  obtain ⟨k₂, _, hcross1, htrack2⟩ :=
    condSel_uncond_crosses_one_sub_inv_cube hη hpE_pos hpE_ge4 hpE_rs_tube
  have hge4_k2 : 4 ≤ ((condSelGDStep η)^[k₂] pE).2 := by
    cases k₂ with
    | zero => exact hpE_ge4
    | succ j =>
      have hprev := htrack2 j (Nat.lt_succ_self j)
      have hgs_neg : condSelGradS ((condSelGDStep η)^[j] pE).1 ((condSelGDStep η)^[j] pE).2 < 0 :=
        lt_of_le_of_lt hprev.2.2.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      rw [Function.iterate_succ_apply']; dsimp only [condSelGDStep]
      linarith [hpE_ge4.trans hprev.2.1, mul_pos hη (neg_pos.mpr hgs_neg)]
  have hcross34_at_k2 : (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[k₂] pE).2 := by
    have : (3 / 4 : ℝ) ≤ 1 - 1 / ((condSelGDStep η)^[k₂] pE).2 ^ 3 := by
      have h64 : (64 : ℝ) ≤ ((condSelGDStep η)^[k₂] pE).2 ^ 3 := by
        calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
          _ ≤ ((condSelGDStep η)^[k₂] pE).2 ^ 3 := pow_le_pow_left₀ (by norm_num) hge4_k2 3
      have hinv : 1 / ((condSelGDStep η)^[k₂] pE).2 ^ 3 ≤ 1 / 64 :=
        one_div_le_one_div_of_le (by norm_num) h64
      linarith
    linarith
  have hk1_choice : ∃ k₁' ≤ k₂, (3 / 4 : ℝ) < η * silu ((condSelGDStep η)^[k₁'] pE).2 := by
    by_cases hle : k₁ ≤ k₂
    · exact ⟨k₁, hle, hcross34⟩
    · exact ⟨k₂, le_rfl, hcross34_at_k2⟩
  obtain ⟨k₁', hk1'_le, hcross34'⟩ := hk1_choice
  refine ⟨T_e, T_e + k₁', T_e + k₂, Nat.le_add_right _ _, Nat.add_le_add_left hk1'_le _,
    hpE_ge4, hpE_tube, ?_, ?_, ?_⟩
  · rwa [add_comm, Function.iterate_add_apply]
  · rwa [add_comm, Function.iterate_add_apply]
  · intro t ht
    by_cases h0 : t < T₀
    · have ht0 := htrack0 t h0
      exact ⟨lt_of_lt_of_le hc₀ ht0.1, ht0.2.2.2.2⟩
    · push_neg at h0
      by_cases h1 : t < T_e
      · have hsub : t = (t - T₀) + T₀ := by omega
        have hlt1 : t - T₀ < T₁' := by omega
        have heq : (condSelGDStep η)^[t] (c₀, 0) = (condSelGDStep η)^[t - T₀] p0 := by
          conv_lhs => rw [hsub, Function.iterate_add_apply]
        have ht1 := htrack1 (t - T₀) hlt1
        rw [heq]; exact ⟨ht1.1, ht1.2.2.2.2⟩
      · push_neg at h1
        have hsub : t = (t - T_e) + T_e := by omega
        have hlt2 : t - T_e < k₂ := by omega
        have heq : (condSelGDStep η)^[t] (c₀, 0) = (condSelGDStep η)^[t - T_e] pE := by
          conv_lhs => rw [hsub, Function.iterate_add_apply]
        have ht2 := htrack2 (t - T_e) hlt2
        rw [heq]
        exact ⟨ht2.1, lt_of_le_of_lt ht2.2.2.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))⟩

/-- **A58 Witness (`a58_swiglu_phase0_to_eos_witness`)**:
Bundles exact symmetric gate init `(1/2, 0)` (and tiny-init `(1/100, 0)`) across ALL
`0 < η ≤ 1 / 8`: unconditional entry into `A57.condSelTubeRadius` at `s ≥ 4`, crossing of
`3 / 4 < η * silu s_{T₁}`, and continued progressive sharpening past
**`1 - 1 / s_T³ < η * silu s_T`** (hence `> 63 / 64 > 98 / 100`!) with `condSelGradS < 0`
at every single step `t < T`! -/
theorem a58_swiglu_phase0_to_eos_witness :
    (∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
      ∃ T_e T : ℕ, T_e ≤ T ∧
        4 ≤ ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        |((condSelGDStep η)^[T_e] (1 / 2, 0)).1 ^ 2 *
            condSelAlpha ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 - 1| ≤
          condSelTubeRadius ((condSelGDStep η)^[T_e] (1 / 2, 0)).2 ∧
        (63 / 64 : ℝ) < η * silu ((condSelGDStep η)^[T] (1 / 2, 0)).2 ∧
        (∀ t < T, condSelGradS ((condSelGDStep η)^[t] (1 / 2, 0)).1
            ((condSelGDStep η)^[t] (1 / 2, 0)).2 < 0)) ∧
    (∃ T : ℕ,
      (63 / 64 : ℝ) < (1 / 8 : ℝ) * silu ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 ∧
      (∀ t < T, condSelGradS ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).1
          ((condSelGDStep (1 / 8))^[t] (1 / 100, 0)).2 < 0)) := by
  have hs_mono : ∀ (η c₀ : ℝ) (T_e T : ℕ), 0 < η → T_e ≤ T →
      (∀ t < T, condSelGradS ((condSelGDStep η)^[t] (c₀, 0)).1
          ((condSelGDStep η)^[t] (c₀, 0)).2 < 0) →
      ((condSelGDStep η)^[T_e] (c₀, 0)).2 ≤ ((condSelGDStep η)^[T] (c₀, 0)).2 := by
    intro η c₀ T_e T hη hle hneg
    have hgo : ∀ k, T_e ≤ k → k ≤ T →
        ((condSelGDStep η)^[T_e] (c₀, 0)).2 ≤ ((condSelGDStep η)^[k] (c₀, 0)).2 := by
      intro k hlo hhi; induction hlo with
      | refl => exact le_rfl
      | @step m hm ih =>
        have hstep := hneg m (by omega)
        rw [Function.iterate_succ_apply']; dsimp only [condSelGDStep]
        linarith [ih (by omega), mul_pos hη (neg_pos.mpr hstep)]
    exact hgo T hle le_rfl
  constructor
  · intro η hη hη_hi
    obtain ⟨T_e, _, T, h1, h2, h4, htube, _, hcross, htrack⟩ :=
      condSel_phase0_to_near_eos_main hη hη_hi (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    have hsT4 : 4 ≤ ((condSelGDStep η)^[T] (1 / 2, 0)).2 :=
      h4.trans (hs_mono η (1 / 2) T_e T hη (h1.trans h2) (fun t ht => (htrack t ht).2))
    have h63 : (63 / 64 : ℝ) < η * silu ((condSelGDStep η)^[T] (1 / 2, 0)).2 := by
      have h1s : (64 : ℝ) ≤ ((condSelGDStep η)^[T] (1 / 2, 0)).2 ^ 3 := by
        calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
          _ ≤ ((condSelGDStep η)^[T] (1 / 2, 0)).2 ^ 3 := pow_le_pow_left₀ (by norm_num) hsT4 3
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) h1s]
    exact ⟨T_e, T, h1.trans h2, h4, htube, h63, fun t ht => (htrack t ht).2⟩
  · obtain ⟨T_e, _, T, h1, h2, h4, _, _, hcross, htrack⟩ :=
      condSel_phase0_to_near_eos_main (by norm_num : (0 : ℝ) < 1 / 8) le_rfl
        (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num)
    have hsT4 : 4 ≤ ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 :=
      h4.trans (hs_mono (1 / 8) (1 / 100) T_e T (by norm_num) (h1.trans h2) (fun t ht => (htrack t ht).2))
    have h63 : (63 / 64 : ℝ) < (1 / 8 : ℝ) * silu ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 := by
      have h1s : (64 : ℝ) ≤ ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 ^ 3 := by
        calc (64 : ℝ) = (4 : ℝ) ^ 3 := by norm_num
          _ ≤ ((condSelGDStep (1 / 8))^[T] (1 / 100, 0)).2 ^ 3 := pow_le_pow_left₀ (by norm_num) hsT4 3
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 64) h1s]
    exact ⟨T, h63, fun t ht => (htrack t ht).2⟩

end TheoryLab.NNSubRiemannian.A58SwiGLUPhase0ToEoS
