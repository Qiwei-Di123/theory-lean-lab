import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A51CoupledSoftGateMoEAndRate

/-!
# A52 (`A-5` | `A51`):
# Off-Manifold Asymmetric Coupled Soft-Gate MoE (`r₀ ∈ ℝ, w₀ + w₁ ≠ 0`):
# Global Discrete-GD Convergence, Exact Two-Sided `Θ(1/k)` Rate, and Role-Swap Counterexample

Closes the #1 open gap of `FRAMEWORK.md` **`A-5`** left by `A51.softMoe_gd_global_conv`
(*"off-manifold asymmetric initializations `r₀ ≠ 0, w₀ + w₁ ≠ 0`"*):

1. **Exact 45°-Rotated `(u, v) = (r₀ + β, r₀ - β)` Coordinates & Decoupled Monotonicity**:
   - `softMoeGDStep_uv`: under `softMoeGDStep η`,
     `u' = u + (η/2) * d * (1 - s) * (1 - gateT u ^ 2)`,
     `v' = v - (η/2) * d * (1 + s) * (1 - gateT v ^ 2)`
     — the two input-gate logits decouple completely in sign whenever `d > 0` and `|s| < 1`!
   - `softMoeGDStep_box_invariant`: for ALL `0 < η ≤ 1`, ALL `r₀ ∈ ℝ` (arbitrarily large
     collapse bias, e.g. `r₀ = 1000`), ALL `β > 0`, and ALL `w₀ ∈ [0, 1], w₁ ∈ [-1, 0]`,
     one step strictly enters `{0 < w₀ < 1, -1 < w₁ < 0, β > 0}` and preserves it forever,
     with `u_k` monotone increasing (`strict` for `k ≥ 1`), `v_k` monotone decreasing (`strict`
     for `k ≥ 1`), and `β_k` monotone increasing (`strict` for `k ≥ 1`)!

2. **Global Off-Manifold Asymmetric Discrete-GD Convergence (`softMoe_off_manifold_global_conv`)**:
   - For ALL `0 < η ≤ 1`, ALL `(r₀, β₀) ∈ ℝ × (0, ∞)`, and ALL `(w₀, w₁) ∈ [0, 1] × [-1, 0]`
     (including exact `w₀ = w₁ = 0`, arbitrary `w₀ + w₁ ≠ 0`, and arbitrary huge `r₀ = 100`!):
     proves `u_k → +∞`, `v_k → -∞`, `β_k → +∞`, `β_k - |r₀(k)| → +∞`,
     `selSigmoid u_k → 1`, `selSigmoid v_k → 0`, `w₀(k) → +1`, `w₁(k) → -1`, and **`L_k → 0`**!

3. **Two-Sided Off-Manifold `Θ(1/k)` Rate (`softMoe_off_manifold_two_sided_inv_k_rate`)**:
   - For ALL `0 < η ≤ 1/4`, ALL `(r₀, β₀) ∈ ℝ × (0, ∞)`, and ALL `(w₀, w₁) ∈ [0, 1] × [-1, 0]`:
     proves global lower bound `1 / (4 (1 + e^{r₀ + β₀} + 8 η k)) ≤ L_k` AND matching upper bound
     `∃ C > 0, ∀ k, L_k ≤ C / (k + 1)`!

4. **Sharp Boundary / Role-Swap Counterexample & Witness (`a52_role_swap_and_witness`)**:
   - At `(r₀, β, w₀, w₁) = (10, 1, 1, 1)` (`β > 0, |w_i| ≤ 1, w₁ ≤ w₀`, violating `w₁ ≤ 0`),
     for ALL `η > 0`, 1 step of `softMoeGDStep` flips **`w₀(1) < w₁(1)` (`d₁ < 0`)** (expert
     0 loses `+1` and begins swapping roles with expert 1!);
   - Off-manifold collapsed witness `(r₀, β₀, w₀, w₁) = (100, 1, 1/2, 0)` at `η = 1/4`:
     `r₀ = 100`, `w₀ + w₁ = 1/2 ≠ 0`, yet `L_k → 0` with exact two-sided `Θ(1/k)` rate!
-/

open Filter Topology
open TheoryLab.NNSubRiemannian.A42MoESSM
open TheoryLab.NNSubRiemannian.A50SelSSMAndMoE
open TheoryLab.NNSubRiemannian.A51CoupledSoftMoE

namespace TheoryLab.NNSubRiemannian.A52OffManifoldMoE

/-! ### 1. Exact `(u, v) = (r₀ + β, r₀ - β)` Coordinates & Box Invariance -/

lemma selSigmoid_strictMono : StrictMono selSigmoid := fun _ _ hxy => by
  have h := gateT_strictMono hxy
  unfold gateT at h; linarith

lemma one_sub_selSigmoid_eq (x : ℝ) : 1 - selSigmoid x = (1 + Real.exp x)⁻¹ := by
  rw [one_sub_selSigmoid x]; unfold selSigmoid; simp

lemma selSigmoid_eq_exp_div (x : ℝ) : selSigmoid x = Real.exp x / (1 + Real.exp x) := by
  have h := one_sub_selSigmoid_eq x
  have hpos : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
  field_simp [hpos.ne'] at h ⊢; linarith

lemma selSigmoid_neg_eq (x : ℝ) : selSigmoid (-x) = (1 + Real.exp x)⁻¹ := by
  rw [← one_sub_selSigmoid x, one_sub_selSigmoid_eq]

lemma tendsto_selSigmoid_atTop : Tendsto selSigmoid atTop (𝓝 1) := by
  have h := tendsto_gateT_atTop
  have heq : selSigmoid = fun x => (gateT x + 1) / 2 := by funext x; unfold gateT; ring
  rw [heq]
  simpa using (h.add_const (1 : ℝ)).div_const 2

lemma tendsto_selSigmoid_atBot : Tendsto selSigmoid atBot (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 1 - selSigmoid (-x)) atBot (𝓝 0) := by
    have hneg : Tendsto (fun x : ℝ => -x) atBot atTop := tendsto_neg_atBot_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_selSigmoid_atTop.comp hneg)
  refine h.congr fun x => ?_
  rw [one_sub_selSigmoid (-x), neg_neg]

lemma exp_le_one_add_two_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t ≤ 1 + 2 * t := by
  have hb := Real.exp_bound (x := t) (by rw [abs_of_nonneg h0]; exact h1) (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hb
  have habs := (abs_le.mp hb).2
  rw [abs_of_nonneg h0] at habs
  norm_num at habs
  nlinarith

/-- Elementary affine contraction: if `a_{n+1} ≤ (1 - q) a_n + q ε` with `0 < q ≤ 1, 0 ≤ ε`,
then `a_n ≤ (1 - q)^n a_0 + ε`. -/
lemma affine_contraction_bound {a : ℕ → ℝ} {q ε : ℝ} (_hq0 : 0 < q) (hq1 : q ≤ 1) (hε : 0 ≤ ε)
    (hstep : ∀ n, a (n + 1) ≤ (1 - q) * a n + q * ε) :
    ∀ n, a n ≤ (1 - q) ^ n * a 0 + ε := by
  intro n; induction n with
  | zero => simp; linarith
  | succ n ih =>
      have h1 : (1 - q) * a n ≤ (1 - q) * ((1 - q) ^ n * a 0 + ε) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have h2 := hstep n
      have h3 : (1 - q) * ((1 - q) ^ n * a 0 + ε) + q * ε = (1 - q) ^ (n + 1) * a 0 + ε := by ring
      linarith

/-- If `0 ≤ a k ≤ 1` and `a (k+1) ≤ (1 - η/4) a k + η * Cb / (k + 1)` for `k ≥ K0`,
then `a k = O(1 / (k + 1))`. -/
lemma affine_inv_k_bound {a : ℕ → ℝ} {η Cb : ℝ} {K0 : ℕ}
    (hη0 : 0 < η) (hη1 : η ≤ 4) (_hCb : 0 < Cb)
    (ha_hi : ∀ k, a k ≤ 1)
    (hstep : ∀ k, K0 ≤ k → a (k + 1) ≤ (1 - η / 4) * a k + η * (Cb / ((k : ℝ) + 1))) :
    ∃ Cw : ℝ, 0 < Cw ∧ ∀ k : ℕ, a k ≤ Cw / ((k : ℝ) + 1) := by
  let K1 : ℕ := max K0 ⌈8 / η⌉₊
  let Cw : ℝ := max (8 * Cb) ((K1 : ℝ) + 1)
  have hCw_pos : 0 < Cw := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Cw, hCw_pos, fun k => ?_⟩
  induction k with
  | zero =>
      simp only [Nat.cast_zero, zero_add, div_one]
      have h1 : (1 : ℝ) ≤ (K1 : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K1]
      exact (ha_hi 0).trans (h1.trans (le_max_right _ _))
  | succ k ih =>
      by_cases hlt : k + 1 ≤ K1
      · have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ Cw := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (K1 : ℝ) := by exact_mod_cast hlt
          linarith [le_max_right (8 * Cb) ((K1 : ℝ) + 1)]
        exact (ha_hi (k + 1)).trans ((one_le_div (by positivity)).mpr hle)
      · push_neg at hlt
        have hk_ge : K1 ≤ k := Nat.le_of_lt_succ hlt
        have hk_K0 : K0 ≤ k := le_trans (le_max_left _ _) hk_ge
        have hk_ceil : 8 / η ≤ (k : ℝ) := by
          have h1 : ⌈8 / η⌉₊ ≤ k := le_trans (le_max_right _ _) hk_ge
          exact (Nat.le_ceil (8 / η)).trans (by exact_mod_cast h1)
        have hCb_le : η * (Cb / ((k : ℝ) + 1)) ≤ (η / 8) * (Cw / ((k : ℝ) + 1)) := by
          have h1 : Cb ≤ Cw / 8 := by linarith [le_max_left (8 * Cb) ((K1 : ℝ) + 1)]
          have h2 : Cb / ((k : ℝ) + 1) ≤ (Cw / 8) / ((k : ℝ) + 1) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          have h3 := mul_le_mul_of_nonneg_left h2 hη0.le
          linarith [show η * ((Cw / 8) / ((k : ℝ) + 1)) = (η / 8) * (Cw / ((k : ℝ) + 1)) by ring]
        have hst := hstep k hk_K0
        have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - η / 4 by linarith)
        have hcomb : a (k + 1) ≤ (1 - η / 8) * (Cw / ((k : ℝ) + 1)) := by linarith
        refine hcomb.trans ?_
        push_cast
        have hp1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hp2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [add_assoc, show (1 : ℝ) + 1 = 2 by norm_num,
          show (1 - η / 8) * (Cw / ((k : ℝ) + 1)) = ((1 - η / 8) * Cw) / ((k : ℝ) + 1) by ring,
          div_le_div_iff₀ hp1 hp2]
        have hηk : 8 ≤ η * (k : ℝ) := (div_le_iff₀ hη0).mp hk_ceil |>.trans_eq (mul_comm _ _)
        nlinarith [hCw_pos]

/-- Exact 45°-rotated logit update under `softMoeGDStep η`. -/
theorem softMoeGDStep_uv (η r β w0 w1 : ℝ) :
    let st' := softMoeGDStep η (r, β, w0, w1)
    let u := r + β; let v := r - β
    let s := (w0 + w1) / 2; let d := (w0 - w1) / 2
    st'.1 + st'.2.1 = u + (η / 2) * d * (1 - s) * (1 - gateT u ^ 2) ∧
    st'.1 - st'.2.1 = v - (η / 2) * d * (1 + s) * (1 - gateT v ^ 2) ∧
    st'.2.2.1 = (1 - (η / 2) * (selSigmoid u + selSigmoid v)) * w0 +
      (η / 2) * (selSigmoid u - selSigmoid v) ∧
    st'.2.2.2 = (1 - (η / 2) * (2 - selSigmoid u - selSigmoid v)) * w1 -
      (η / 2) * (selSigmoid u - selSigmoid v) := by
  dsimp only [softMoeGDStep, softMoeGradR, softMoeGradB, softMoeGradW0, softMoeGradW1]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Strict one-step invariance of `{0 < w₀ < 1, -1 < w₁ < 0, β > 0}` from `{0 ≤ w₀ ≤ 1, -1 ≤ w₁ ≤ 0, β > 0}`
for ALL `0 < η ≤ 1` and ALL `r₀ ∈ ℝ`! -/
theorem softMoeGDStep_box_invariant {η r β w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hβ : 0 < β)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st' := softMoeGDStep η (r, β, w0, w1)
    0 < st'.2.2.1 ∧ st'.2.2.1 < 1 ∧ -1 < st'.2.2.2 ∧ st'.2.2.2 < 0 ∧
    β ≤ st'.2.1 ∧ r + β ≤ st'.1 + st'.2.1 ∧ st'.1 - st'.2.1 ≤ r - β ∧
    (w1 < w0 → β < st'.2.1 ∧ r + β < st'.1 + st'.2.1 ∧ st'.1 - st'.2.1 < r - β) := by
  have huv := softMoeGDStep_uv η r β w0 w1
  dsimp only at huv ⊢
  obtain ⟨hu_eq, hv_eq, hw0_eq, hw1_eq⟩ := huv
  set u := r + β; set v := r - β
  set pp := selSigmoid u; set pm := selSigmoid v
  have hpp := selSigmoid_bounds u
  have hpm := selSigmoid_bounds v
  have hdiff : 0 < pp - pm := sub_pos.mpr (selSigmoid_strictMono (by linarith : v < u))
  have ha0 : 0 ≤ 1 - (η / 2) * (pp + pm) := by
    have : (η / 2) * (pp + pm) ≤ (η / 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have ha1 : 0 ≤ 1 - (η / 2) * (2 - pp - pm) := by
    have : (η / 2) * (2 - pp - pm) ≤ (η / 2) * 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hw0_pos : 0 < (softMoeGDStep η (r, β, w0, w1)).2.2.1 := by
    rw [hw0_eq]
    have h1 : 0 ≤ (1 - (η / 2) * (pp + pm)) * w0 := mul_nonneg ha0 hw0_lo
    have h2 : 0 < (η / 2) * (pp - pm) := mul_pos (by linarith) hdiff
    linarith
  have hw0_lt1 : (softMoeGDStep η (r, β, w0, w1)).2.2.1 < 1 := by
    rw [hw0_eq]
    have h1 : (1 - (η / 2) * (pp + pm)) * w0 ≤ (1 - (η / 2) * (pp + pm)) * 1 :=
      mul_le_mul_of_nonneg_left hw0_hi ha0
    have h2 : 0 < η * pm := mul_pos hη0 hpm.1
    linarith
  have hw1_gt : -1 < (softMoeGDStep η (r, β, w0, w1)).2.2.2 := by
    rw [hw1_eq]
    have h1 : (1 - (η / 2) * (2 - pp - pm)) * (-1) ≤ (1 - (η / 2) * (2 - pp - pm)) * w1 :=
      mul_le_mul_of_nonneg_left hw1_lo ha1
    have h2 : 0 < η * (1 - pp) := mul_pos hη0 (by linarith)
    linarith
  have hw1_neg : (softMoeGDStep η (r, β, w0, w1)).2.2.2 < 0 := by
    rw [hw1_eq]
    have h1 : (1 - (η / 2) * (2 - pp - pm)) * w1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha1 hw1_hi
    have h2 : 0 < (η / 2) * (pp - pm) := mul_pos (by linarith) hdiff
    linarith
  have hd_nn : 0 ≤ (w0 - w1) / 2 := by linarith
  have hs_lo : 0 ≤ 1 + (w0 + w1) / 2 := by linarith
  have hs_hi : 0 ≤ 1 - (w0 + w1) / 2 := by linarith
  have hu_ge : u ≤ (softMoeGDStep η (r, β, w0, w1)).1 + (softMoeGDStep η (r, β, w0, w1)).2.1 := by
    rw [hu_eq]
    have ht : 0 ≤ (η / 2) * ((w0 - w1) / 2) * (1 - (w0 + w1) / 2) * (1 - gateT u ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hd_nn) hs_hi) (one_sub_gateT_sq_pos u).le
    linarith
  have hv_le : (softMoeGDStep η (r, β, w0, w1)).1 - (softMoeGDStep η (r, β, w0, w1)).2.1 ≤ v := by
    rw [hv_eq]
    have ht : 0 ≤ (η / 2) * ((w0 - w1) / 2) * (1 + (w0 + w1) / 2) * (1 - gateT v ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hd_nn) hs_lo) (one_sub_gateT_sq_pos v).le
    linarith
  have hβ_ge : β ≤ (softMoeGDStep η (r, β, w0, w1)).2.1 := by linarith
  refine ⟨hw0_pos, hw0_lt1, hw1_gt, hw1_neg, hβ_ge, hu_ge, hv_le, fun hlt => ?_⟩
  have hd_pos : 0 < (w0 - w1) / 2 := by linarith
  have hs_lo_pos : 0 < 1 + (w0 + w1) / 2 := by linarith
  have hs_hi_pos : 0 < 1 - (w0 + w1) / 2 := by linarith
  have htu : 0 < (η / 2) * ((w0 - w1) / 2) * (1 - (w0 + w1) / 2) * (1 - gateT u ^ 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) hd_pos) hs_hi_pos) (one_sub_gateT_sq_pos u)
  have htv : 0 < (η / 2) * ((w0 - w1) / 2) * (1 + (w0 + w1) / 2) * (1 - gateT v ^ 2) :=
    mul_pos (mul_pos (mul_pos (by linarith) hd_pos) hs_lo_pos) (one_sub_gateT_sq_pos v)
  exact ⟨by linarith, by rw [hu_eq]; linarith, by rw [hv_eq]; linarith⟩

/-! ### 2. Global Off-Manifold Asymmetric Discrete-GD Convergence (`0 < η ≤ 1`) -/

/-- Trajectory helper lemmas for `softMoeGDIter`. -/
lemma softMoeGDIter_succ (η : ℝ) (st₀ : ℝ × ℝ × ℝ × ℝ) (k : ℕ) :
    softMoeGDIter η st₀ (k + 1) = softMoeGDStep η (softMoeGDIter η st₀ k) :=
  Function.iterate_succ_apply' (softMoeGDStep η) k st₀

set_option maxHeartbeats 800000 in
/-- **Global Off-Manifold Asymmetric Coupled Soft-Gate MoE Convergence**:
For ALL `0 < η ≤ 1`, ALL `(r₀, β₀) ∈ ℝ × (0, ∞)` (arbitrary huge collapse bias `r₀`!),
and ALL `(w₀, w₁) ∈ [0, 1] × [-1, 0]` (incl. `w₀ = w₁ = 0` and arbitrary `w₀ + w₁ ≠ 0`):
- Box `{0 ≤ w₀ ≤ 1, -1 ≤ w₁ ≤ 0}` preserved ∀ `k` (strict interior ∀ `k ≥ 1`);
- `u_k = r_k + β_k → +∞`, `v_k = r_k - β_k → -∞`, `β_k → +∞`, `β_k - |r_k| → +∞`;
- `w₀(k) → +1`, `w₁(k) → -1`, and `softMoeSwitchLoss → 0`! -/
theorem softMoe_off_manifold_global_conv {η r0 β0 w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hβ0 : 0 < β0)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st := softMoeGDIter η (r0, β0, w0, w1)
    let u := fun k => (st k).1 + (st k).2.1
    let v := fun k => (st k).1 - (st k).2.1
    let W0 := fun k => (st k).2.2.1
    let W1 := fun k => (st k).2.2.2
    let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (W0 k) (W1 k)
    (∀ k : ℕ, 0 ≤ W0 k ∧ W0 k ≤ 1 ∧ -1 ≤ W1 k ∧ W1 k ≤ 0 ∧ 0 < (st k).2.1 ∧
      u k ≤ u (k + 1) ∧ v (k + 1) ≤ v k) ∧
    Tendsto u atTop atTop ∧ Tendsto v atTop atBot ∧
    Tendsto (fun k => (st k).2.1) atTop atTop ∧
    Tendsto (fun k => (st k).2.1 - |(st k).1|) atTop atTop ∧
    Tendsto W0 atTop (𝓝 1) ∧ Tendsto W1 atTop (𝓝 (-1)) ∧
    Tendsto L atTop (𝓝 0) := by
  intro st u v W0 W1 L
  have hinv : ∀ k : ℕ, 0 ≤ W0 k ∧ W0 k ≤ 1 ∧ -1 ≤ W1 k ∧ W1 k ≤ 0 ∧ 0 < (st k).2.1 := by
    intro k; induction k with
    | zero => exact ⟨hw0_lo, hw0_hi, hw1_lo, hw1_hi, hβ0⟩
    | succ k ih =>
        have hs := softMoeGDStep_box_invariant (r := (st k).1) hη0 hη1 ih.2.2.2.2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
        have hst_eq : ((st k).1, (st k).2.1, W0 k, W1 k) = st k := by
          dsimp only [W0, W1]
        rw [hst_eq] at hs
        dsimp only [W0, W1, st] at hs ⊢
        rw [softMoeGDIter_succ]
        exact ⟨hs.1.le, hs.2.1.le, hs.2.2.1.le, hs.2.2.2.1.le, lt_of_lt_of_le ih.2.2.2.2 hs.2.2.2.2.1⟩
  have hstep_all : ∀ k : ℕ, u k ≤ u (k + 1) ∧ v (k + 1) ≤ v k ∧ (st k).2.1 ≤ (st (k + 1)).2.1 := fun k => by
    have ih := hinv k
    have hs := softMoeGDStep_box_invariant (r := (st k).1) hη0 hη1 ih.2.2.2.2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1
    dsimp only [u, v, st]
    rw [softMoeGDIter_succ]
    exact ⟨hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.1⟩
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun k => (hstep_all k).1
  have hv_anti : Antitone v := antitone_nat_of_succ_le fun k => (hstep_all k).2.1
  -- Uniform lower bound on `W0 k` and upper bound on `W1 k` for all `k ≥ 1`!
  set δ : ℝ := selSigmoid (u 0) - selSigmoid (v 0)
  have hδ_pos : 0 < δ := sub_pos.mpr (selSigmoid_strictMono (by
    change r0 - β0 < r0 + β0; linarith))
  have hdiff_ge : ∀ k : ℕ, δ ≤ selSigmoid (u k) - selSigmoid (v k) := fun k => by
    have h1 : selSigmoid (u 0) ≤ selSigmoid (u k) :=
      selSigmoid_strictMono.monotone (hu_mono (Nat.zero_le k))
    have h2 : selSigmoid (v k) ≤ selSigmoid (v 0) :=
      selSigmoid_strictMono.monotone (hv_anti (Nat.zero_le k))
    dsimp only [δ]; linarith
  have hW_gap : ∀ k : ℕ, (η / 2) * δ ≤ W0 (k + 1) ∧ W1 (k + 1) ≤ -((η / 2) * δ) := by
    intro k; induction k with
    | zero =>
        have huv := softMoeGDStep_uv η (st 0).1 (st 0).2.1 (W0 0) (W1 0)
        dsimp only at huv
        have hp := selSigmoid_bounds (u 0); have hm := selSigmoid_bounds (v 0)
        have hW0_1 : W0 1 = (1 - (η / 2) * (selSigmoid (u 0) + selSigmoid (v 0))) * W0 0 +
            (η / 2) * (selSigmoid (u 0) - selSigmoid (v 0)) := by
          change (softMoeGDIter η (r0, β0, w0, w1) 1).2.2.1 = _
          rw [softMoeGDIter_succ]; exact huv.2.2.1
        have hW1_1 : W1 1 = (1 - (η / 2) * (2 - selSigmoid (u 0) - selSigmoid (v 0))) * W1 0 -
            (η / 2) * (selSigmoid (u 0) - selSigmoid (v 0)) := by
          change (softMoeGDIter η (r0, β0, w0, w1) 1).2.2.2 = _
          rw [softMoeGDIter_succ]; exact huv.2.2.2
        have h1 : 0 ≤ (1 - (η / 2) * (selSigmoid (u 0) + selSigmoid (v 0))) * W0 0 :=
          mul_nonneg (by nlinarith) hw0_lo
        have h2 : (1 - (η / 2) * (2 - selSigmoid (u 0) - selSigmoid (v 0))) * W1 0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hw1_hi
        exact ⟨by rw [hW0_1]; dsimp only [δ]; linarith, by rw [hW1_1]; dsimp only [δ]; linarith⟩
    | succ k ih =>
        have huv := softMoeGDStep_uv η (st (k + 1)).1 (st (k + 1)).2.1 (W0 (k + 1)) (W1 (k + 1))
        dsimp only at huv
        have hp := selSigmoid_bounds (u (k + 1)); have hm := selSigmoid_bounds (v (k + 1))
        have hW0_s : W0 (k + 2) = (1 - (η / 2) * (selSigmoid (u (k + 1)) + selSigmoid (v (k + 1)))) * W0 (k + 1) +
            (η / 2) * (selSigmoid (u (k + 1)) - selSigmoid (v (k + 1))) := by
          change (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).2.2.1 = _
          rw [softMoeGDIter_succ]; exact huv.2.2.1
        have hW1_s : W1 (k + 2) = (1 - (η / 2) * (2 - selSigmoid (u (k + 1)) - selSigmoid (v (k + 1)))) * W1 (k + 1) -
            (η / 2) * (selSigmoid (u (k + 1)) - selSigmoid (v (k + 1))) := by
          change (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).2.2.2 = _
          rw [softMoeGDIter_succ]; exact huv.2.2.2
        have hd := hdiff_ge (k + 1)
        have h0_nn : 0 ≤ W0 (k + 1) := (hinv (k + 1)).1
        have h1_np : W1 (k + 1) ≤ 0 := (hinv (k + 1)).2.2.2.1
        have hlo0 : (1 - η) * W0 (k + 1) + (η / 2) * δ ≤ W0 (k + 2) := by
          rw [hW0_s]
          have hc : 1 - η ≤ 1 - (η / 2) * (selSigmoid (u (k + 1)) + selSigmoid (v (k + 1))) := by
            have := mul_le_mul_of_nonneg_left (show selSigmoid (u (k + 1)) + selSigmoid (v (k + 1)) ≤ 2 by linarith) (by linarith : 0 ≤ η / 2)
            linarith
          have h1 := mul_le_mul_of_nonneg_right hc h0_nn
          have h2 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ η / 2)
          linarith
        have hhi1 : W1 (k + 2) ≤ (1 - η) * W1 (k + 1) - (η / 2) * δ := by
          rw [hW1_s]
          have hc : 1 - η ≤ 1 - (η / 2) * (2 - selSigmoid (u (k + 1)) - selSigmoid (v (k + 1))) := by
            have := mul_le_mul_of_nonneg_left (show 2 - selSigmoid (u (k + 1)) - selSigmoid (v (k + 1)) ≤ 2 by linarith) (by linarith : 0 ≤ η / 2)
            linarith
          have h1 := mul_le_mul_of_nonpos_right hc h1_np
          have h2 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ η / 2)
          linarith
        have h1m0 : 0 ≤ 1 - η := by linarith
        have hnn : 0 ≤ (1 - η) * ((η / 2) * δ) := mul_nonneg h1m0 (mul_nonneg (by linarith) hδ_pos.le)
        exact ⟨by linarith [mul_le_mul_of_nonneg_left ih.1 h1m0, hnn],
               by linarith [mul_le_mul_of_nonneg_left ih.2 h1m0, hnn]⟩
  -- Prove `u → +∞` by contradiction with linear drift!
  have hu_top : Tendsto u atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun B => ?_
    by_contra hno
    push_neg at hno
    have hbdd : ∀ k : ℕ, u k < B := fun k => by
      obtain ⟨m, hm, hlt⟩ := hno k
      exact lt_of_le_of_lt (hu_mono hm) hlt
    set M : ℝ := max |u 0| |B|
    have hgate_lb : ∀ k : ℕ, 1 - gateT M ^ 2 ≤ 1 - gateT (u k) ^ 2 := fun k => by
      have hlo : -M ≤ u k := by
        have := hu_mono (Nat.zero_le k)
        have := neg_abs_le (u 0); have := le_max_left |u 0| |B|; linarith
      have hhi : u k ≤ M := by
        have := (hbdd k).le; have := le_abs_self B; have := le_max_right |u 0| |B|; linarith
      have h1 : gateT (-M) ≤ gateT (u k) := gateT_strictMono.monotone hlo
      have h2 : gateT (u k) ≤ gateT M := gateT_strictMono.monotone hhi
      rw [gateT_neg] at h1
      nlinarith
    set c : ℝ := (η / 2) * ((η / 2) * δ) * (1 / 2) * (1 - gateT M ^ 2)
    have hc_pos : 0 < c := by
      dsimp only [c]; exact mul_pos (mul_pos (mul_pos (by linarith) (by positivity)) (by norm_num))
        (one_sub_gateT_sq_pos M)
    have hstep_u : ∀ k : ℕ, c ≤ u (k + 2) - u (k + 1) := fun k => by
      have huv := softMoeGDStep_uv η (st (k + 1)).1 (st (k + 1)).2.1 (W0 (k + 1)) (W1 (k + 1))
      dsimp only at huv
      have hu_s : u (k + 2) = u (k + 1) + (η / 2) * ((W0 (k + 1) - W1 (k + 1)) / 2) *
          (1 - (W0 (k + 1) + W1 (k + 1)) / 2) * (1 - gateT (u (k + 1)) ^ 2) := by
        change (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).1 +
          (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).2.1 = _
        rw [softMoeGDIter_succ]; exact huv.1
      clear huv
      have hd_lb : (η / 2) * δ ≤ (W0 (k + 1) - W1 (k + 1)) / 2 := by linarith only [(hW_gap k).1, (hW_gap k).2]
      have hs_lb : (1 / 2 : ℝ) ≤ 1 - (W0 (k + 1) + W1 (k + 1)) / 2 := by
        linarith only [(hinv (k + 1)).2.1, (hinv (k + 1)).2.2.2.1]
      have hg_lb := hgate_lb (k + 1)
      have hgt_nn : 0 ≤ 1 - gateT M ^ 2 := (one_sub_gateT_sq_pos M).le
      have hη2_nn : 0 ≤ η / 2 := by linarith only [hη0]
      have hηd_nn : 0 ≤ (η / 2) * δ := mul_nonneg hη2_nn hδ_pos.le
      have h1 := mul_le_mul_of_nonneg_left hd_lb hη2_nn
      have h2 := mul_le_mul h1 hs_lb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [mul_nonneg hη2_nn hηd_nn, h1])
      have h3 := mul_le_mul h2 hg_lb hgt_nn (by linarith only [mul_nonneg (mul_nonneg hη2_nn hηd_nn) (by norm_num : (0 : ℝ) ≤ 1 / 2), h2])
      rw [hu_s]; dsimp only [c]; linarith only [h3]
    have hlin : ∀ j : ℕ, u 1 + (j : ℝ) * c ≤ u (j + 1) := fun j => by
      induction j with
      | zero => simp
      | succ j ih => push_cast; linarith [hstep_u j]
    obtain ⟨j, hj⟩ := exists_nat_gt ((B - u 1) / c)
    have hgt : B < u (j + 1) := by
      have : B - u 1 < (j : ℝ) * c := (div_lt_iff₀ hc_pos).mp hj
      linarith [hlin j]
    linarith [hbdd (j + 1)]
  -- Symmetrically prove `v → -∞`!
  have hv_bot : Tendsto v atTop atBot := by
    refine tendsto_atTop_atBot.mpr fun B => ?_
    by_contra hno
    push_neg at hno
    have hbdd : ∀ k : ℕ, B < v k := fun k => by
      obtain ⟨m, hm, hgt⟩ := hno k
      exact lt_of_lt_of_le hgt (hv_anti hm)
    set M : ℝ := max |v 0| |B|
    have hgate_lb : ∀ k : ℕ, 1 - gateT M ^ 2 ≤ 1 - gateT (v k) ^ 2 := fun k => by
      have hlo : -M ≤ v k := by
        have := (hbdd k).le; have := neg_abs_le B; have := le_max_right |v 0| |B|; linarith
      have hhi : v k ≤ M := by
        have := hv_anti (Nat.zero_le k); have := le_abs_self (v 0); have := le_max_left |v 0| |B|; linarith
      have h1 : gateT (-M) ≤ gateT (v k) := gateT_strictMono.monotone hlo
      have h2 : gateT (v k) ≤ gateT M := gateT_strictMono.monotone hhi
      rw [gateT_neg] at h1
      nlinarith
    set c : ℝ := (η / 2) * ((η / 2) * δ) * (1 / 2) * (1 - gateT M ^ 2)
    have hc_pos : 0 < c := by
      dsimp only [c]; exact mul_pos (mul_pos (mul_pos (by linarith) (by positivity)) (by norm_num))
        (one_sub_gateT_sq_pos M)
    have hstep_v : ∀ k : ℕ, c ≤ v (k + 1) - v (k + 2) := fun k => by
      have huv := softMoeGDStep_uv η (st (k + 1)).1 (st (k + 1)).2.1 (W0 (k + 1)) (W1 (k + 1))
      dsimp only at huv
      have hv_s : v (k + 2) = v (k + 1) - (η / 2) * ((W0 (k + 1) - W1 (k + 1)) / 2) *
          (1 + (W0 (k + 1) + W1 (k + 1)) / 2) * (1 - gateT (v (k + 1)) ^ 2) := by
        change (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).1 -
          (softMoeGDIter η (r0, β0, w0, w1) (k + 2)).2.1 = _
        rw [softMoeGDIter_succ]; exact huv.2.1
      clear huv
      have hd_lb : (η / 2) * δ ≤ (W0 (k + 1) - W1 (k + 1)) / 2 := by linarith only [(hW_gap k).1, (hW_gap k).2]
      have hs_lb : (1 / 2 : ℝ) ≤ 1 + (W0 (k + 1) + W1 (k + 1)) / 2 := by
        linarith only [(hinv (k + 1)).1, (hinv (k + 1)).2.2.1]
      have hg_lb := hgate_lb (k + 1)
      have hgt_nn : 0 ≤ 1 - gateT M ^ 2 := (one_sub_gateT_sq_pos M).le
      have hη2_nn : 0 ≤ η / 2 := by linarith only [hη0]
      have hηd_nn : 0 ≤ (η / 2) * δ := mul_nonneg hη2_nn hδ_pos.le
      have h1 := mul_le_mul_of_nonneg_left hd_lb hη2_nn
      have h2 := mul_le_mul h1 hs_lb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [mul_nonneg hη2_nn hηd_nn, h1])
      have h3 := mul_le_mul h2 hg_lb hgt_nn (by linarith only [mul_nonneg (mul_nonneg hη2_nn hηd_nn) (by norm_num : (0 : ℝ) ≤ 1 / 2), h2])
      rw [hv_s]; dsimp only [c]; linarith only [h3]
    have hlin : ∀ j : ℕ, v (j + 1) ≤ v 1 - (j : ℝ) * c := fun j => by
      induction j with
      | zero => simp
      | succ j ih => push_cast; linarith [hstep_v j]
    obtain ⟨j, hj⟩ := exists_nat_gt ((v 1 - B) / c)
    have hlt : v (j + 1) < B := by
      have : v 1 - B < (j : ℝ) * c := (div_lt_iff₀ hc_pos).mp hj
      linarith [hlin j]
    linarith [hbdd (j + 1)]
  have hβ_top : Tendsto (fun k => (st k).2.1) atTop atTop :=
    tendsto_atTop.mpr fun B =>
      ((hu_top.eventually_ge_atTop B).and
        ((tendsto_neg_atBot_atTop.comp hv_bot).eventually_ge_atTop B)).mono fun k hk => by
        have h1 : B ≤ (st k).1 + (st k).2.1 := hk.1
        have h2 : B ≤ -((st k).1 - (st k).2.1) := hk.2
        linarith
  have hmargin_top : Tendsto (fun k => (st k).2.1 - |(st k).1|) atTop atTop := by
    have hmin_top : Tendsto (fun k => min (u k) (-v k)) atTop atTop :=
      tendsto_atTop.mpr fun B => (hu_top.eventually_ge_atTop B).and
        ((tendsto_neg_atBot_atTop.comp hv_bot).eventually_ge_atTop B) |>.mono fun k hk => le_min hk.1 hk.2
    refine tendsto_atTop_mono (fun k => ?_) hmin_top
    dsimp only [u, v]
    rcases le_total 0 (st k).1 with hr | hr
    · rw [abs_of_nonneg hr]; exact (min_le_right _ _).trans (by linarith)
    · rw [abs_of_nonpos hr]; exact (min_le_left _ _).trans (by linarith)
  have hpp_lim : Tendsto (fun k => selSigmoid (u k)) atTop (𝓝 1) := tendsto_selSigmoid_atTop.comp hu_top
  have hpm_lim : Tendsto (fun k => selSigmoid (v k)) atTop (𝓝 0) := tendsto_selSigmoid_atBot.comp hv_bot
  -- Prove `W0 → 1` and `W1 → -1` via `affine_contraction_bound`!
  have hW0_lim : Tendsto W0 atTop (𝓝 1) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have h1 : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ selSigmoid (u k) :=
      hpp_lim.eventually (Ici_mem_nhds (by norm_num))
    have h2 : ∀ᶠ k in atTop, selSigmoid (v k) ≤ ε / 8 :=
      hpm_lim.eventually (Iic_mem_nhds (by linarith))
    obtain ⟨K, hK⟩ := (h1.and h2).exists_forall_of_atTop
    have haff : ∀ j : ℕ, 1 - W0 (K + j + 1) ≤ (1 - η / 4) * (1 - W0 (K + j)) + (η / 4) * (ε / 2) := fun j => by
      have huv := softMoeGDStep_uv η (st (K + j)).1 (st (K + j)).2.1 (W0 (K + j)) (W1 (K + j))
      dsimp only at huv
      have hW0_s : W0 (K + j + 1) = (1 - (η / 2) * (selSigmoid (u (K + j)) + selSigmoid (v (K + j)))) * W0 (K + j) +
          (η / 2) * (selSigmoid (u (K + j)) - selSigmoid (v (K + j))) := by
        change (softMoeGDIter η (r0, β0, w0, w1) (K + j + 1)).2.2.1 = _
        rw [softMoeGDIter_succ]; exact huv.2.2.1
      have hppK := (hK (K + j) (Nat.le_add_right K j)).1
      have hpmK := (hK (K + j) (Nat.le_add_right K j)).2
      have hpm_nn := (selSigmoid_bounds (v (K + j))).1
      have hw_gap : 0 ≤ 1 - W0 (K + j) := by linarith [(hinv (K + j)).2.1]
      have hcoef : 1 - (η / 2) * (selSigmoid (u (K + j)) + selSigmoid (v (K + j))) ≤ 1 - η / 4 := by
        have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ selSigmoid (u (K + j)) + selSigmoid (v (K + j)) by linarith) (by linarith : 0 ≤ η / 2)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hw_gap
      have hpm_mul := mul_le_mul_of_nonneg_left hpmK hη0.le
      rw [hW0_s]; linarith
    have hbd := affine_contraction_bound (a := fun j => 1 - W0 (K + j)) (q := η / 4) (ε := ε / 2)
      (by linarith) (by linarith) (by linarith) haff
    have ht : Tendsto (fun j : ℕ => (1 - η / 4) ^ j * (1 - W0 K)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - η / 4)
        (by linarith : 1 - η / 4 < 1)).mul_const (1 - W0 K)
    obtain ⟨J, hJ⟩ := (ht.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists_forall_of_atTop
    refine ⟨K + J, fun k hk => ?_⟩
    have hkj : k = K + (k - K) := (Nat.add_sub_of_le (le_trans (Nat.le_add_right K J) hk)).symm
    rw [hkj]
    have hjJ : J ≤ k - K := by omega
    have h1 := hbd (k - K); dsimp only at h1; rw [Nat.add_zero] at h1
    have h2 : (1 - η / 4) ^ (k - K) * (1 - W0 K) < ε / 2 := hJ (k - K) hjJ
    have hdist : 1 - W0 (K + (k - K)) < ε := by linarith
    rw [Real.dist_eq, abs_of_nonpos (by linarith [(hinv (K + (k - K))).2.1])]
    linarith
  have hW1_lim : Tendsto W1 atTop (𝓝 (-1)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have h1 : ∀ᶠ k in atTop, selSigmoid (v k) ≤ 1 / 2 :=
      hpm_lim.eventually (Iic_mem_nhds (by norm_num))
    have h2 : ∀ᶠ k in atTop, 1 - selSigmoid (u k) ≤ ε / 8 :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpp_lim).eventually
        (by simpa using Iic_mem_nhds (by linarith : (0 : ℝ) < ε / 8))
    obtain ⟨K, hK⟩ := (h1.and h2).exists_forall_of_atTop
    have haff : ∀ j : ℕ, 1 + W1 (K + j + 1) ≤ (1 - η / 4) * (1 + W1 (K + j)) + (η / 4) * (ε / 2) := fun j => by
      have huv := softMoeGDStep_uv η (st (K + j)).1 (st (K + j)).2.1 (W0 (K + j)) (W1 (K + j))
      dsimp only at huv
      have hW1_s : W1 (K + j + 1) = (1 - (η / 2) * (2 - selSigmoid (u (K + j)) - selSigmoid (v (K + j)))) * W1 (K + j) -
          (η / 2) * (selSigmoid (u (K + j)) - selSigmoid (v (K + j))) := by
        change (softMoeGDIter η (r0, β0, w0, w1) (K + j + 1)).2.2.2 = _
        rw [softMoeGDIter_succ]; exact huv.2.2.2
      have hpmK := (hK (K + j) (Nat.le_add_right K j)).1
      have hppK := (hK (K + j) (Nat.le_add_right K j)).2
      have h1pp_nn : 0 ≤ 1 - selSigmoid (u (K + j)) := by linarith [(selSigmoid_bounds (u (K + j))).2]
      have hw_gap : 0 ≤ 1 + W1 (K + j) := by linarith [(hinv (K + j)).2.2.1]
      have hcoef : 1 - (η / 2) * (2 - selSigmoid (u (K + j)) - selSigmoid (v (K + j))) ≤ 1 - η / 4 := by
        have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 2 - selSigmoid (u (K + j)) - selSigmoid (v (K + j)) by linarith) (by linarith : 0 ≤ η / 2)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hcoef hw_gap
      have hpp_mul := mul_le_mul_of_nonneg_left hppK hη0.le
      rw [hW1_s]; linarith
    have hbd := affine_contraction_bound (a := fun j => 1 + W1 (K + j)) (q := η / 4) (ε := ε / 2)
      (by linarith) (by linarith) (by linarith) haff
    have ht : Tendsto (fun j : ℕ => (1 - η / 4) ^ j * (1 + W1 K)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - η / 4)
        (by linarith : 1 - η / 4 < 1)).mul_const (1 + W1 K)
    obtain ⟨J, hJ⟩ := (ht.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).exists_forall_of_atTop
    refine ⟨K + J, fun k hk => ?_⟩
    have hkj : k = K + (k - K) := (Nat.add_sub_of_le (le_trans (Nat.le_add_right K J) hk)).symm
    rw [hkj]
    have hjJ : J ≤ k - K := by omega
    have h1 := hbd (k - K); dsimp only at h1; rw [Nat.add_zero] at h1
    have h2 : (1 - η / 4) ^ (k - K) * (1 + W1 K) < ε / 2 := hJ (k - K) hjJ
    have hdist : 1 + W1 (K + (k - K)) < ε := by linarith
    rw [Real.dist_eq, show W1 (K + (k - K)) - -1 = 1 + W1 (K + (k - K)) by ring,
      abs_of_nonneg (by linarith [(hinv (K + (k - K))).2.2.1])]
    exact hdist
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    have heq : L = fun k => (1 / 4 : ℝ) *
        (selSigmoid (u k) * (W0 k - 1) ^ 2 + (1 - selSigmoid (u k)) * (W1 k - 1) ^ 2 +
         selSigmoid (v k) * (W0 k + 1) ^ 2 + (1 - selSigmoid (v k)) * (W1 k + 1) ^ 2) :=
      funext fun k => softMoeSwitchLoss_eq_sig _ _ _ _
    rw [heq]
    have ht1 : Tendsto (fun k => selSigmoid (u k) * (W0 k - 1) ^ 2) atTop (𝓝 (1 * (1 - 1) ^ 2)) :=
      hpp_lim.mul ((hW0_lim.sub_const 1).pow 2)
    have ht2 : Tendsto (fun k => (1 - selSigmoid (u k)) * (W1 k - 1) ^ 2) atTop (𝓝 ((1 - 1) * (-1 - 1) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpp_lim).mul ((hW1_lim.sub_const 1).pow 2)
    have ht3 : Tendsto (fun k => selSigmoid (v k) * (W0 k + 1) ^ 2) atTop (𝓝 (0 * (1 + 1) ^ 2)) :=
      hpm_lim.mul ((hW0_lim.add_const 1).pow 2)
    have ht4 : Tendsto (fun k => (1 - selSigmoid (v k)) * (W1 k + 1) ^ 2) atTop (𝓝 ((1 - 0) * (-1 + 1) ^ 2)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpm_lim).mul ((hW1_lim.add_const 1).pow 2)
    simpa using (((ht1.add ht2).add ht3).add ht4).const_mul (1 / 4 : ℝ)
  exact ⟨fun k => ⟨(hinv k).1, (hinv k).2.1, (hinv k).2.2.1, (hinv k).2.2.2.1, (hinv k).2.2.2.2,
    (hstep_all k).1, (hstep_all k).2.1⟩,
    hu_top, hv_bot, hβ_top, hmargin_top, hW0_lim, hW1_lim, hL_lim⟩

/-! ### 3. Exact Off-Manifold Two-Sided `Θ(1/k)` Rate (`0 < η ≤ 1/4`) -/

set_option maxHeartbeats 800000 in
/-- **Two-Sided Off-Manifold `Θ(1/k)` Softmax-Router Saturation Rate**:
For ALL `0 < η ≤ 1/4`, ALL `(r₀, β₀) ∈ ℝ × (0, ∞)`, and ALL `(w₀, w₁) ∈ [0, 1] × [-1, 0]`:
- Global lower bound: `∀ k, 1 / (4 * (1 + exp(r₀ + β₀) + 8 * η * k)) ≤ L_k`;
- Global upper bound: `∃ C > 0, ∀ k, L_k ≤ C / (k + 1)`! -/
theorem softMoe_off_manifold_two_sided_inv_k_rate {η r0 β0 w0 w1 : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hβ0 : 0 < β0)
    (hw0_lo : 0 ≤ w0) (hw0_hi : w0 ≤ 1) (hw1_lo : -1 ≤ w1) (hw1_hi : w1 ≤ 0) :
    let st := softMoeGDIter η (r0, β0, w0, w1)
    let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2
    (∀ k : ℕ, 1 / (4 * (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ))) ≤ L k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, L k ≤ C / ((k : ℝ) + 1)) := by
  intro st L
  set u := fun k => (st k).1 + (st k).2.1
  set v := fun k => (st k).1 - (st k).2.1
  set W0 := fun k => (st k).2.2.1
  set W1 := fun k => (st k).2.2.2
  have hconv := softMoe_off_manifold_global_conv (r0 := r0) hη0 (by linarith) hβ0 hw0_lo hw0_hi hw1_lo hw1_hi
  dsimp only at hconv
  obtain ⟨hinv, hu_top, hv_bot, _, _, hW0_lim, hW1_lim, _⟩ := hconv
  -- Global lower bound `1 + e^{u k} ≤ 1 + e^{u 0} + 8 η k`
  have hu_exp_ub : ∀ k : ℕ, 1 + Real.exp (u k) ≤ 1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ) := by
    intro k; induction k with
    | zero => simp [u, st, softMoeGDIter]
    | succ k ih =>
        have huv := softMoeGDStep_uv η (st k).1 (st k).2.1 (W0 k) (W1 k)
        dsimp only at huv
        have hu_s : u (k + 1) = u k + (η / 2) * ((W0 k - W1 k) / 2) *
            (1 - (W0 k + W1 k) / 2) * (1 - gateT (u k) ^ 2) := by
          change (softMoeGDIter η (r0, β0, w0, w1) (k + 1)).1 +
            (softMoeGDIter η (r0, β0, w0, w1) (k + 1)).2.1 = _
          rw [softMoeGDIter_succ]; exact huv.1
        set Δ := u (k + 1) - u k
        have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (hinv k).2.2.2.2.2.1
        have hgate_le : 1 - gateT (u k) ^ 2 ≤ 4 * (1 - selSigmoid (u k)) := by
          rw [one_sub_gateT_sq]
          have := selSigmoid_bounds (u k)
          nlinarith
        have hd_le : (W0 k - W1 k) / 2 ≤ 1 := by linarith [(hinv k).2.1, (hinv k).2.2.1]
        have hs_le : 1 - (W0 k + W1 k) / 2 ≤ 3 / 2 := by linarith [(hinv k).1, (hinv k).2.2.1]
        have hd_nn : 0 ≤ (W0 k - W1 k) / 2 := by linarith [(hinv k).1, (hinv k).2.2.2.1]
        have hs_nn : 0 ≤ 1 - (W0 k + W1 k) / 2 := by linarith [(hinv k).2.1, (hinv k).2.2.2.1]
        have hΔ_bd : Δ ≤ 4 * η * (1 - selSigmoid (u k)) := by
          dsimp only [Δ]; rw [hu_s]
          have h1 : (η / 2) * ((W0 k - W1 k) / 2) * (1 - (W0 k + W1 k) / 2) ≤ η := by
            have ha := mul_le_mul_of_nonneg_left hd_le (by linarith : 0 ≤ η / 2)
            have hb := mul_le_mul ha hs_le hs_nn (by linarith)
            linarith
          have h2 : 0 ≤ 1 - gateT (u k) ^ 2 := (one_sub_gateT_sq_pos _).le
          have hc := mul_le_mul h1 hgate_le h2 hη0.le
          linarith
        have hΔ1 : Δ ≤ 1 := by
          have hs := mul_le_mul_of_nonneg_left (show 1 - selSigmoid (u k) ≤ 1 by linarith [(selSigmoid_bounds (u k)).1]) (by linarith : 0 ≤ 4 * η)
          linarith
        have hexp_Δ : Real.exp Δ ≤ 1 + 2 * Δ := exp_le_one_add_two_mul hΔ0 hΔ1
        have hexp_step : Real.exp (u (k + 1)) ≤ Real.exp (u k) + 8 * η := by
          have h1 : Real.exp (u (k + 1)) = Real.exp (u k) * Real.exp Δ := by
            rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
          have hfrac : Real.exp (u k) * (1 - selSigmoid (u k)) ≤ 1 := by
            rw [one_sub_selSigmoid_eq]
            have hpos : 0 < 1 + Real.exp (u k) := by linarith [Real.exp_pos (u k)]
            rw [← div_eq_mul_inv, div_le_one hpos]; linarith
          have hprod := mul_le_mul_of_nonneg_left hexp_Δ (Real.exp_pos (u k)).le
          have hstep := mul_le_mul_of_nonneg_left hΔ_bd (Real.exp_pos (u k)).le
          have hηf := mul_le_mul_of_nonneg_left hfrac (by linarith : 0 ≤ 8 * η)
          rw [h1]; linarith
        push_cast; linarith
  have hlb : ∀ k : ℕ, 1 / (4 * (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ))) ≤ L k := fun k => by
    have hL_ge : (1 / 4 : ℝ) * (1 - selSigmoid (u k)) ≤ L k := by
      dsimp only [L]; rw [softMoeSwitchLoss_eq_sig]
      have hp := selSigmoid_bounds (u k); have hm := selSigmoid_bounds (v k)
      have hsq : 1 ≤ (W1 k - 1) ^ 2 := by nlinarith [(hinv k).2.2.2.1]
      have h1 : 0 ≤ selSigmoid (u k) * (W0 k - 1) ^ 2 := mul_nonneg hp.1.le (sq_nonneg _)
      have h2 : 0 ≤ selSigmoid (v k) * (W0 k + 1) ^ 2 := mul_nonneg hm.1.le (sq_nonneg _)
      have h3 : 0 ≤ (1 - selSigmoid (v k)) * (W1 k + 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 1 - selSigmoid (u k))
      linarith
    have hsig_ge : 1 / (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ)) ≤ 1 - selSigmoid (u k) := by
      rw [one_sub_selSigmoid_eq, one_div]
      exact inv_anti₀ (by linarith [Real.exp_pos (u k)]) (hu_exp_ub k)
    refine le_trans ?_ hL_ge
    rw [show 1 / (4 * (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ))) =
        (1 / 4 : ℝ) * (1 / (1 + Real.exp (r0 + β0) + 8 * η * (k : ℝ))) by rw [one_div_mul_one_div]]
    exact mul_le_mul_of_nonneg_left hsig_ge (by norm_num)
  -- Matching upper bound `L k ≤ C / (k + 1)`
  have hev_u0 : ∀ᶠ k in atTop, 0 ≤ u k := hu_top.eventually_ge_atTop 0
  have hev_v0 : ∀ᶠ k in atTop, v k ≤ 0 := hv_bot.eventually_le_atBot 0
  have hev_w0 : ∀ᶠ k in atTop, (1 / 2 : ℝ) ≤ W0 k := hW0_lim.eventually (Ici_mem_nhds (by norm_num))
  have hev_w1 : ∀ᶠ k in atTop, W1 k ≤ -(1 / 2 : ℝ) := hW1_lim.eventually (Iic_mem_nhds (by norm_num))
  obtain ⟨K0, hK0⟩ := ((hev_u0.and hev_v0).and (hev_w0.and hev_w1)).exists_forall_of_atTop
  -- Lower bound `e^{u k}` and `e^{-v k}` linearly for `k ≥ K0`
  have hu_exp_lb : ∀ j : ℕ, 1 + (η / 8) * (j : ℝ) ≤ Real.exp (u (K0 + j)) := by
    intro j; induction j with
    | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact Real.one_le_exp (hK0 K0 le_rfl).1.1
    | succ j ih =>
        have hinfo := hK0 (K0 + j) (Nat.le_add_right K0 j)
        have huv := softMoeGDStep_uv η (st (K0 + j)).1 (st (K0 + j)).2.1 (W0 (K0 + j)) (W1 (K0 + j))
        dsimp only at huv
        have hu_s : u (K0 + j + 1) = u (K0 + j) + (η / 2) * ((W0 (K0 + j) - W1 (K0 + j)) / 2) *
            (1 - (W0 (K0 + j) + W1 (K0 + j)) / 2) * (1 - gateT (u (K0 + j)) ^ 2) := by
          change (softMoeGDIter η (r0, β0, w0, w1) (K0 + j + 1)).1 +
            (softMoeGDIter η (r0, β0, w0, w1) (K0 + j + 1)).2.1 = _
          rw [softMoeGDIter_succ]; exact huv.1
        have hd_ge : (1 / 2 : ℝ) ≤ (W0 (K0 + j) - W1 (K0 + j)) / 2 := by linarith [hinfo.2.1, hinfo.2.2]
        have hs_ge : (1 / 2 : ℝ) ≤ 1 - (W0 (K0 + j) + W1 (K0 + j)) / 2 := by
          linarith [(hinv (K0 + j)).2.1, (hinv (K0 + j)).2.2.2.1]
        have hsig_ge : (1 / 2 : ℝ) ≤ selSigmoid (u (K0 + j)) := by
          have : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
          exact this ▸ selSigmoid_strictMono.monotone hinfo.1.1
        clear huv
        have hg_ge : 2 * (1 - selSigmoid (u (K0 + j))) ≤ 1 - gateT (u (K0 + j)) ^ 2 := by
          rw [one_sub_gateT_sq]
          have h1 : 0 ≤ 4 * (1 - selSigmoid (u (K0 + j))) := by linarith only [(selSigmoid_bounds (u (K0 + j))).2]
          have hm := mul_le_mul_of_nonneg_right hsig_ge h1
          linarith only [hm]
        have hΔ_ge : (η / 4) * (1 - selSigmoid (u (K0 + j))) ≤ u (K0 + j + 1) - u (K0 + j) := by
          rw [hu_s]
          have h1 : 0 ≤ 1 - selSigmoid (u (K0 + j)) := by linarith [(selSigmoid_bounds (u (K0 + j))).2]
          have hds : (η / 8) ≤ (η / 2) * ((W0 (K0 + j) - W1 (K0 + j)) / 2) * (1 - (W0 (K0 + j) + W1 (K0 + j)) / 2) := by
            have ha := mul_le_mul_of_nonneg_left hd_ge (by linarith only [hη0] : 0 ≤ η / 2)
            have hb := mul_le_mul ha hs_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [ha, hη0])
            linarith only [hb]
          have hc := mul_le_mul hds hg_ge (by linarith only [h1]) (by linarith only [hds, hη0])
          linarith only [hc]
        have he_ge1 : 1 ≤ Real.exp (u (K0 + j)) := Real.one_le_exp hinfo.1.1
        have hexp_s : Real.exp (u (K0 + j)) + η / 8 ≤ Real.exp (u (K0 + j + 1)) := by
          have h1 : Real.exp (u (K0 + j + 1)) = Real.exp (u (K0 + j)) * Real.exp (u (K0 + j + 1) - u (K0 + j)) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : 1 + (u (K0 + j + 1) - u (K0 + j)) ≤ Real.exp (u (K0 + j + 1) - u (K0 + j)) := by
            linarith [Real.add_one_le_exp (u (K0 + j + 1) - u (K0 + j))]
          have h3 : (1 / 2 : ℝ) ≤ Real.exp (u (K0 + j)) * (1 - selSigmoid (u (K0 + j))) := by
            rw [one_sub_selSigmoid_eq, ← div_eq_mul_inv, le_div_iff₀ (by linarith)]
            linarith
          have hprod := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (u (K0 + j))).le
          have hstep := mul_le_mul_of_nonneg_left hΔ_ge (Real.exp_pos (u (K0 + j))).le
          have hη3 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ η / 4)
          rw [h1]; linarith
        rw [show K0 + (j + 1) = K0 + j + 1 by omega]; push_cast; linarith
  have hv_exp_lb : ∀ j : ℕ, 1 + (η / 8) * (j : ℝ) ≤ Real.exp (-v (K0 + j)) := by
    intro j; induction j with
    | zero =>
        simp only [Nat.cast_zero, mul_zero, add_zero]
        exact Real.one_le_exp (by linarith [(hK0 K0 le_rfl).1.2])
    | succ j ih =>
        have hinfo := hK0 (K0 + j) (Nat.le_add_right K0 j)
        have huv := softMoeGDStep_uv η (st (K0 + j)).1 (st (K0 + j)).2.1 (W0 (K0 + j)) (W1 (K0 + j))
        dsimp only at huv
        have hv_s : v (K0 + j + 1) = v (K0 + j) - (η / 2) * ((W0 (K0 + j) - W1 (K0 + j)) / 2) *
            (1 + (W0 (K0 + j) + W1 (K0 + j)) / 2) * (1 - gateT (v (K0 + j)) ^ 2) := by
          change (softMoeGDIter η (r0, β0, w0, w1) (K0 + j + 1)).1 -
            (softMoeGDIter η (r0, β0, w0, w1) (K0 + j + 1)).2.1 = _
          rw [softMoeGDIter_succ]; exact huv.2.1
        have hd_ge : (1 / 2 : ℝ) ≤ (W0 (K0 + j) - W1 (K0 + j)) / 2 := by linarith only [hinfo.2.1, hinfo.2.2]
        have hs_ge : (1 / 2 : ℝ) ≤ 1 + (W0 (K0 + j) + W1 (K0 + j)) / 2 := by
          linarith only [(hinv (K0 + j)).1, (hinv (K0 + j)).2.2.1]
        have h1sig_ge : (1 / 2 : ℝ) ≤ 1 - selSigmoid (v (K0 + j)) := by
          have : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
          linarith [this ▸ selSigmoid_strictMono.monotone hinfo.1.2]
        clear huv
        have hg_ge : 2 * selSigmoid (v (K0 + j)) ≤ 1 - gateT (v (K0 + j)) ^ 2 := by
          rw [one_sub_gateT_sq]
          have h1 : 0 ≤ 4 * selSigmoid (v (K0 + j)) := by linarith only [(selSigmoid_bounds (v (K0 + j))).1]
          have hm := mul_le_mul_of_nonneg_right h1sig_ge h1
          linarith only [hm]
        have hΔ_ge : (η / 4) * selSigmoid (v (K0 + j)) ≤ (-v (K0 + j + 1)) - (-v (K0 + j)) := by
          rw [hv_s]
          have h1 : 0 ≤ selSigmoid (v (K0 + j)) := (selSigmoid_bounds (v (K0 + j))).1.le
          have hds : (η / 8) ≤ (η / 2) * ((W0 (K0 + j) - W1 (K0 + j)) / 2) * (1 + (W0 (K0 + j) + W1 (K0 + j)) / 2) := by
            have ha := mul_le_mul_of_nonneg_left hd_ge (by linarith only [hη0] : 0 ≤ η / 2)
            have hb := mul_le_mul ha hs_ge (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith only [ha, hη0])
            linarith only [hb]
          have hc := mul_le_mul hds hg_ge (by linarith only [h1]) (by linarith only [hds, hη0])
          linarith only [hc]
        have he_ge1 : 1 ≤ Real.exp (-v (K0 + j)) := Real.one_le_exp (by linarith [hinfo.1.2])
        have hexp_s : Real.exp (-v (K0 + j)) + η / 8 ≤ Real.exp (-v (K0 + j + 1)) := by
          have h1 : Real.exp (-v (K0 + j + 1)) = Real.exp (-v (K0 + j)) *
              Real.exp ((-v (K0 + j + 1)) - (-v (K0 + j))) := by
            rw [← Real.exp_add]; congr 1; ring
          have h2 : 1 + ((-v (K0 + j + 1)) - (-v (K0 + j))) ≤
              Real.exp ((-v (K0 + j + 1)) - (-v (K0 + j))) := by
            linarith [Real.add_one_le_exp ((-v (K0 + j + 1)) - (-v (K0 + j)))]
          have h3 : (1 / 2 : ℝ) ≤ Real.exp (-v (K0 + j)) * selSigmoid (v (K0 + j)) := by
            have hneg : selSigmoid (v (K0 + j)) = (1 + Real.exp (-v (K0 + j)))⁻¹ := by
              have h := selSigmoid_neg_eq (-v (K0 + j))
              rwa [neg_neg] at h
            rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (by linarith [he_ge1])]
            linarith [he_ge1]
          have hprod := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-v (K0 + j))).le
          have hstep := mul_le_mul_of_nonneg_left hΔ_ge (Real.exp_pos (-v (K0 + j))).le
          have hη3 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ η / 4)
          rw [h1]; linarith
        rw [show K0 + (j + 1) = K0 + j + 1 by omega]; push_cast; linarith
  -- Deduce `1 - σ(u k) ≤ Cu / (k + 1)` and `σ(v k) ≤ Cu / (k + 1)` for ALL `k`!
  set Cu : ℝ := max ((K0 : ℝ) + 1) (8 / η)
  have hCu_pos : 0 < Cu := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hpp_ub : ∀ k : ℕ, 1 - selSigmoid (u k) ≤ Cu / ((k : ℝ) + 1) := fun k => by
    by_cases hk : k ≤ K0
    · have hle : (k : ℝ) + 1 ≤ Cu := by
        have : (k : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hk
        linarith [le_max_left ((K0 : ℝ) + 1) (8 / η)]
      exact (by linarith [(selSigmoid_bounds (u k)).1] : 1 - selSigmoid (u k) ≤ 1).trans
        ((one_le_div (by positivity)).mpr hle)
    · push_neg at hk
      set j := k - K0
      have hkj : k = K0 + j := (Nat.add_sub_of_le hk.le).symm
      rw [hkj, one_sub_selSigmoid_eq, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl := hu_exp_lb j
      have h1 : (K0 : ℝ) + 1 ≤ Cu := le_max_left _ _
      have h2 : 8 ≤ η * Cu := ((div_le_iff₀ hη0).mp (le_max_right ((K0 : ℝ) + 1) (8 / η))).trans_eq (mul_comm _ _)
      push_cast; nlinarith
  have hpm_ub : ∀ k : ℕ, selSigmoid (v k) ≤ Cu / ((k : ℝ) + 1) := fun k => by
    by_cases hk : k ≤ K0
    · have hle : (k : ℝ) + 1 ≤ Cu := by
        have : (k : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hk
        linarith [le_max_left ((K0 : ℝ) + 1) (8 / η)]
      exact (selSigmoid_bounds (v k)).2.le.trans ((one_le_div (by positivity)).mpr hle)
    · push_neg at hk
      set j := k - K0
      have hkj : k = K0 + j := (Nat.add_sub_of_le hk.le).symm
      have hneg : selSigmoid (v (K0 + j)) = (1 + Real.exp (-v (K0 + j)))⁻¹ := by
        have h := selSigmoid_neg_eq (-v (K0 + j))
        rwa [neg_neg] at h
      rw [hkj, hneg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hl := hv_exp_lb j
      have h1 : (K0 : ℝ) + 1 ≤ Cu := le_max_left _ _
      have h2 : 8 ≤ η * Cu := ((div_le_iff₀ hη0).mp (le_max_right ((K0 : ℝ) + 1) (8 / η))).trans_eq (mul_comm _ _)
      push_cast; nlinarith
  -- Deduce `1 - W0 k ≤ Cw0 / (k + 1)` and `1 + W1 k ≤ Cw1 / (k + 1)` via `affine_inv_k_bound`!
  have hW0_step : ∀ k, K0 ≤ k → 1 - W0 (k + 1) ≤ (1 - η / 4) * (1 - W0 k) + η * (Cu / ((k : ℝ) + 1)) := fun k hk => by
    have huv := softMoeGDStep_uv η (st k).1 (st k).2.1 (W0 k) (W1 k)
    dsimp only at huv
    have hW0_s : W0 (k + 1) = (1 - (η / 2) * (selSigmoid (u k) + selSigmoid (v k))) * W0 k +
        (η / 2) * (selSigmoid (u k) - selSigmoid (v k)) := by
      change (softMoeGDIter η (r0, β0, w0, w1) (k + 1)).2.2.1 = _
      rw [softMoeGDIter_succ]; exact huv.2.2.1
    have hsig_ge : (1 / 2 : ℝ) ≤ selSigmoid (u k) := by
      have : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
      exact this ▸ selSigmoid_strictMono.monotone (hK0 k hk).1.1
    have hpm_nn : 0 ≤ selSigmoid (v k) := (selSigmoid_bounds (v k)).1.le
    have hgap : 0 ≤ 1 - W0 k := by linarith [(hinv k).2.1]
    have hcoef : 1 - (η / 2) * (selSigmoid (u k) + selSigmoid (v k)) ≤ 1 - η / 4 := by
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ selSigmoid (u k) + selSigmoid (v k) by linarith) (by linarith : 0 ≤ η / 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hgap
    have hpm_mul := mul_le_mul_of_nonneg_left (hpm_ub k) hη0.le
    rw [hW0_s]; linarith
  have hW1_step : ∀ k, K0 ≤ k → 1 + W1 (k + 1) ≤ (1 - η / 4) * (1 + W1 k) + η * (Cu / ((k : ℝ) + 1)) := fun k hk => by
    have huv := softMoeGDStep_uv η (st k).1 (st k).2.1 (W0 k) (W1 k)
    dsimp only at huv
    have hW1_s : W1 (k + 1) = (1 - (η / 2) * (2 - selSigmoid (u k) - selSigmoid (v k))) * W1 k -
        (η / 2) * (selSigmoid (u k) - selSigmoid (v k)) := by
      change (softMoeGDIter η (r0, β0, w0, w1) (k + 1)).2.2.2 = _
      rw [softMoeGDIter_succ]; exact huv.2.2.2
    have h1sig_ge : (1 / 2 : ℝ) ≤ 1 - selSigmoid (v k) := by
      have : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
      linarith [this ▸ selSigmoid_strictMono.monotone (hK0 k hk).1.2]
    have h1pp_nn : 0 ≤ 1 - selSigmoid (u k) := by linarith [(selSigmoid_bounds (u k)).2]
    have hgap : 0 ≤ 1 + W1 k := by linarith [(hinv k).2.2.1]
    have hcoef : 1 - (η / 2) * (2 - selSigmoid (u k) - selSigmoid (v k)) ≤ 1 - η / 4 := by
      have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 2 - selSigmoid (u k) - selSigmoid (v k) by linarith) (by linarith : 0 ≤ η / 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef hgap
    have hpp_mul := mul_le_mul_of_nonneg_left (hpp_ub k) hη0.le
    rw [hW1_s]; linarith
  obtain ⟨Cw0, hCw0_pos, hW0_ub⟩ := affine_inv_k_bound (a := fun k => 1 - W0 k) (K0 := K0)
    hη0 (by linarith) hCu_pos (fun k => by linarith [(hinv k).1]) hW0_step
  obtain ⟨Cw1, hCw1_pos, hW1_ub⟩ := affine_inv_k_bound (a := fun k => 1 + W1 k) (K0 := K0)
    hη0 (by linarith) hCu_pos (fun k => by linarith [(hinv k).2.2.2.1]) hW1_step
  refine ⟨hlb, 2 * Cu + Cw0 / 4 + Cw1 / 4, by positivity, fun k => ?_⟩
  have hL_le : L k ≤ (1 - selSigmoid (u k)) + selSigmoid (v k) +
      (1 - W0 k) / 4 + (1 + W1 k) / 4 := by
    dsimp only [L]; rw [softMoeSwitchLoss_eq_sig]
    have hp := selSigmoid_bounds (u k); have hm := selSigmoid_bounds (v k)
    have hsq0 : (W0 k - 1) ^ 2 ≤ 1 - W0 k := by nlinarith [(hinv k).1, (hinv k).2.1]
    have hsq1 : (W1 k - 1) ^ 2 ≤ 4 := by nlinarith [(hinv k).2.2.1, (hinv k).2.2.2.1]
    have hsq2 : (W0 k + 1) ^ 2 ≤ 4 := by nlinarith [(hinv k).1, (hinv k).2.1]
    have hsq3 : (W1 k + 1) ^ 2 ≤ 1 + W1 k := by nlinarith [(hinv k).2.2.1, (hinv k).2.2.2.1]
    nlinarith
  have hcomb : (1 - selSigmoid (u k)) + selSigmoid (v k) + (1 - W0 k) / 4 + (1 + W1 k) / 4 ≤
      Cu / ((k : ℝ) + 1) + Cu / ((k : ℝ) + 1) + (Cw0 / ((k : ℝ) + 1)) / 4 + (Cw1 / ((k : ℝ) + 1)) / 4 := by
    linarith [hpp_ub k, hpm_ub k, hW0_ub k, hW1_ub k]
  refine hL_le.trans (hcomb.trans_eq ?_); ring

/-! ### 4. Sharp Role-Swap Counterexample & Collapsed Off-Manifold Witness -/

/-- **A52 Role-Swap Counterexample & Collapsed Off-Manifold Witness**:
1. **Role-Swap Counterexample** (`r₀ = 10, β = 1, w₀ = 1, w₁ = 1`): although `β > 0`,
   `|w_i| ≤ 1`, and `w₁ ≤ w₀`, violating `w₁ ≤ 0` causes 1 step of `softMoeGDStep η`
   to flip **`w₀(1) < w₁(1)` (`d₁ < 0`)** for ALL `η > 0`!
2. **Off-Manifold Collapsed Witness** (`r₀ = 100, β₀ = 1, w₀ = 1/2, w₁ = 0, η = 1/4`):
   extreme bias `r₀ = 100` and nonzero mean `w₀ + w₁ = 1/2 ≠ 0`, yet `w₀(k) → +1, w₁(k) → -1,
   β_k - |r_k| → +∞`, and `L_k = Θ(1/k)`! -/
theorem a52_role_swap_and_witness :
    (∀ η : ℝ, 0 < η →
      let st1 := softMoeGDStep η (10, 1, 1, 1)
      st1.2.2.1 < st1.2.2.2) ∧
    (let st := softMoeGDIter (1 / 4) (100, 1, 1 / 2, 0)
     let L := fun k => softMoeSwitchLoss (st k).1 (st k).2.1 (st k).2.2.1 (st k).2.2.2
     Tendsto (fun k => (st k).2.1 - |(st k).1|) atTop atTop ∧
     Tendsto (fun k => (st k).2.2.1) atTop (𝓝 1) ∧
     Tendsto (fun k => (st k).2.2.2) atTop (𝓝 (-1)) ∧
     Tendsto L atTop (𝓝 0) ∧
     (∀ k : ℕ, 1 / (4 * (1 + Real.exp 101 + 2 * (k : ℝ))) ≤ L k) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, L k ≤ C / ((k : ℝ) + 1))) := by
  refine ⟨fun η hη => ?_, ?_⟩
  · dsimp only [softMoeGDStep, softMoeGradW0, softMoeGradW1]
    have hpm : (1 / 2 : ℝ) < selSigmoid 9 := by
      have : selSigmoid 0 = 1 / 2 := by unfold selSigmoid; norm_num
      exact this ▸ selSigmoid_strictMono (by norm_num : (0 : ℝ) < 9)
    nlinarith
  · have hc := softMoe_off_manifold_global_conv (η := 1 / 4) (r0 := 100) (β0 := 1)
      (w0 := 1 / 2) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hr := softMoe_off_manifold_two_sided_inv_k_rate (η := 1 / 4) (r0 := 100) (β0 := 1)
      (w0 := 1 / 2) (w1 := 0) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, ?_, hr.2⟩
    intro k
    have h := hr.1 k
    have heq : 4 * (1 + Real.exp 101 + 2 * (k : ℝ)) = 4 * (1 + Real.exp (100 + 1) + 8 * (1 / 4) * (k : ℝ)) := by
      rw [show (100 : ℝ) + 1 = 101 by norm_num]; ring
    rw [heq]; exact h

end TheoryLab.NNSubRiemannian.A52OffManifoldMoE

