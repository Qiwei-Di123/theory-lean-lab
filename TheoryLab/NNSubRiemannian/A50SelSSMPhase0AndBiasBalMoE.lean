import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A47MultiChannelSelSSMAndTop1MoE

/-!
# A50 (`A-5` | `A42 × A47`):
# Unconditional `w₀ = 1` Selective-SSM Phase-0 Wiener Shrinkage Into the `Ω((8/5)^{2T}/(η T))`
# Starvation Plateau & Coupled DeepSeek-V3 Bias-Balanced / Soft-Gate Top-1 MoE Trajectories

Closes both remaining open gaps of `FRAMEWORK.md` **`A-5`** left by `A47`:

1. **Unconditional Phase-0 Wiener Shrinkage From `b₀ = c₀ = 1, α₀ = 0` (`jointSel_from_unit_init_full_plateau`)**:
   - Uses the exact discrete Lyapunov potential
     `Φ(α, u) = α + (2/5) u + 200 (T + 1) B log u` (`u = w²`, `B = (5/8)^{T+1}`).
   - Proves that for ALL `T ≥ 35`, ALL `0 < η ≤ 1/8`, starting from exact unit initialization
     `(0, 1, 1)` (NO `w₀² ≤ 8 B` pre-assumption as in `A47`!):
     * **Phase 0 (Wiener shrinkage)**: `u_t = w_t²` decreases strictly and enters `{u ≤ 8 B}`
       within exact finite time **`t₀ ≤ ⌈12 / (7 η B)⌉`**, while `α` stays uniformly trapped at
       **`α_t ≤ 9/20 < 1/2`**!
     * **Phase 1 (`A47` plateau continuation)**: From `t₀`, traps `u_t ≤ 8 B`, `α_t ≤ 1/2`, and
       `|∂L/∂α| ≤ M = 200 (T + 1) (5/8)^{2T+2}` for all `t` with `η (t - t₀) M ≤ 1/20`.
     * **Unbroken loss floor**: **`jointSelLoss ≥ 1/3`** holds at EVERY single step
       `0 ≤ t` with `t ≤ t₀` or `η (t - t₀) M ≤ 1/20` (both Phase 0 and the `Ω((8/5)^{2T} / (η T))` plateau!).

2. **Coupled DeepSeek-V3 Auxiliary-Loss-Free Bias-Balanced Top-1 MoE `(r₀, β, b, w₀, w₁)`**:
   - Models exact hard Top-1 dispatch `0 ≤ r₀ + b + β x₁` (zero task gradient through dispatch!)
     paired with DeepSeek-V3's load-error bias update `b' = b + γ (load₁ - load₀)` (zero auxiliary
     loss!) and exact hard Top-1 expert SGD `w_e' = w_e - η ∂L_task / ∂w_e`.
   - `deepseek_bias_bal_top1_moe_global_conv`: For ALL `β > 0`, ALL `0 < γ ≤ 2 β` (exact sharp
     window width!), ALL `0 < η < 4`, and **ALL** `(r₀, b₀, w₀, w₁) ∈ ℝ⁴` (zero exclusions!):
     escapes collapse in finite time `T_esc` into `-β ≤ r₀ + b_{T_esc} < β`, permanently freezes `b`
     with load `1/2`, and drives **`L_t = (1 - η/2)^{2(t - T_esc)} L_{T_esc} → 0`**!
   - `deepseek_bias_bal_overshoot_counterexample`: Sharp failure of `γ ≤ 2 β`! At `β = 1, γ = 3,
     r₀ = 3/2, b₀ = 0`, the net score oscillates `3/2 ↔ -3/2` forever (alternating expert-0 collapse
     and expert-1 collapse!), trapping **`L_task ≥ 1/2` forever**!

3. **Coupled Soft-Gate MoE Rich-Get-Richer Collapse & Specialization Emergence**:
   - `softMoe_router_bias_collapse`: On uniform target `y = s`, whenever expert 0 beats expert 1
     (`(w₀ - 1)² < (w₁ - 1)²`), exact softmax-router gradient satisfies `∂L/∂r₀ < 0` for ALL `r₀ : ℝ`
     (rich-get-richer collapse toward expert 0!).
   - `softMoe_coupled_specialization_derivs`: On `switchX/switchY` (`y = s · c`), at unbiased router
     `r₀ = 0` with antisymmetric experts `w₀ = w, w₁ = -w` (`p = σ(β)`), proves exact coupled
     derivatives `∂L/∂β = -2 w p (1 - p)`, `∂L/∂r₀ = 0`, `∂L/∂w₀ = ½(w - (2p - 1))`, and
     `∂L/∂w₁ = -½(w - (2p - 1))` (for `w > 0`: `β` rises immediately, then once `2p - 1 > w`,
     experts accelerate toward `(1, -1)`!).

4. **Concrete Witness (`a50_selssm_phase0_and_moe_witness`)**.
-/

open scoped BigOperators
open Real Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.A47SelSSMTop1MoE

namespace TheoryLab.NNSubRiemannian.A50SelSSMAndMoE

/-! ### 1. Unconditional `w₀ = 1` Selective-SSM Phase-0 Wiener Shrinkage & Full Plateau -/

private lemma selSigmoid_le_five_eighths_a50 {α : ℝ} (hα : α ≤ 1 / 2) :
    A42MoESSM.selSigmoid α ≤ 5 / 8 := by
  have hexp_half : Real.exp (1 / 2) < 5 / 3 := by
    have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; norm_num
    have he : Real.exp 1 < 25 / 9 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hneg_ge : Real.exp (-1 / 2) ≥ 3 / 5 := by
    have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (-1 / 2), Real.exp_pos (1 / 2)]
  have hmono : Real.exp (-1 / 2) ≤ Real.exp (-α) := Real.exp_le_exp.mpr (by linarith)
  unfold A42MoESSM.selSigmoid
  have hden : (8 / 5 : ℝ) ≤ 1 + Real.exp (-α) := by linarith
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 8 / 5) hden
  linarith

private lemma selDistVar_ge_one_sixth_a50 {T : ℕ} (hT : 4 ≤ T) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 5 / 8) :
    1 / 6 ≤ selDistVar T p := by
  unfold selDistVar
  have hrat : (3 / 13 : ℝ) ≤ (1 - p) / (1 + p) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hpow : p ^ (2 * T) ≤ (5 / 8 : ℝ) ^ 4 :=
    calc p ^ (2 * T) ≤ (5 / 8 : ℝ) ^ (2 * T) := pow_le_pow_left₀ hp0.le hp1 (2 * T)
      _ ≤ (5 / 8 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1mp : (5 / 6 : ℝ) ≤ 1 - p ^ (2 * T) := by norm_num at hpow; linarith
  nlinarith

private lemma selDistVar_le_one_a50 {T : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    selDistVar T p ≤ 1 := by
  unfold selDistVar
  have h1 : (1 - p) / (1 + p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have h2 : 1 - p ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hp0.le (2 * T)]
  have h3 : 0 ≤ 1 - p ^ (2 * T) := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]
  exact (mul_le_mul h1 h2 h3 (by norm_num)).trans_eq (mul_one 1)

private lemma tail_poly_le_twentieth {T : ℕ} (hT : 35 ≤ T) :
    200 * ((T : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ (T + 1) ≤ 1 / 20 := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      have hratio : ((m : ℝ) + 2) ^ 2 * (5 / 8 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
        have hm' : (35 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        nlinarith
      calc 200 * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ (m + 1 + 1)
          = 200 * (((m : ℝ) + 2) ^ 2 * (5 / 8 : ℝ)) * (5 / 8 : ℝ) ^ (m + 1) := by
            push_cast; rw [pow_succ]; ring
        _ ≤ 200 * ((m : ℝ) + 1) ^ 2 * (5 / 8 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by norm_num)) (by positivity)
        _ ≤ 1 / 20 := ih

private lemma neg_jointSelGradAlpha_le {T : ℕ} (hT : 1 ≤ T) {α w : ℝ}
    (hw_sq1 : w ^ 2 ≤ 1) (hp : A42MoESSM.selSigmoid α ≤ 5 / 8) :
    let p := A42MoESSM.selSigmoid α;
    let u := w ^ 2;
    let B : ℝ := (5 / 8 : ℝ) ^ (T + 1);
    (-jointSelGradAlpha T α w w) ≤
      2 * u * ((T : ℝ) + 1) * B + (5 / 13 : ℝ) * u ^ 2 * selDistVar T p := by
  intro p u B
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
  have hu0 : 0 ≤ u := sq_nonneg w
  have hpB : p ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp (T + 1)
  have h1p_pos : 0 < 1 + p := by linarith
  have hrew : -jointSelGradAlpha T α w w =
      (1 - u * p ^ (T + 1)) * u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p)) +
      u ^ 2 * (p / (1 + p)) * selDistVar T p +
      u ^ 2 * ((1 - p) ^ 2 / (1 + p)) * ((T : ℝ) * p ^ (2 * T)) := by
    unfold jointSelGradAlpha selDistVar
    have hww : w * w = u := by dsimp only [u]; ring
    have hpow2 : p ^ (2 * T - 1) * p = p ^ (2 * T) := by
      rw [← pow_succ]; congr 1; omega
    have h1 : p ^ T * p = p ^ (T + 1) := by rw [pow_succ]
    dsimp only [p] at hpow2 h1 ⊢
    rw [hww]
    field_simp [h1p_pos.ne']
    linear_combination
      (1 - u * A42MoESSM.selSigmoid α ^ (T + 1)) * u * ((T : ℝ) + 1) *
        (1 - A42MoESSM.selSigmoid α) * (1 + A42MoESSM.selSigmoid α) ^ 2 * h1 +
      u ^ 2 * (1 - A42MoESSM.selSigmoid α) ^ 2 * (1 + A42MoESSM.selSigmoid α) * (T : ℝ) * hpow2
  rw [hrew]
  have hterm1 : (1 - u * p ^ (T + 1)) * u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p)) ≤
      u * ((T : ℝ) + 1) * B := by
    have h1 : 1 - u * p ^ (T + 1) ≤ 1 := by
      linarith [mul_nonneg hu0 (pow_nonneg hp0.le (T + 1))]
    have h2 : p ^ (T + 1) * (1 - p) ≤ B := by
      nlinarith [pow_nonneg hp0.le (T + 1), hpB]
    have h3 : (1 - u * p ^ (T + 1)) * u * ((T : ℝ) + 1) ≤ u * ((T : ℝ) + 1) := by
      have : 0 ≤ u * ((T : ℝ) + 1) := by positivity
      nlinarith
    exact mul_le_mul h3 h2 (mul_nonneg (pow_nonneg hp0.le _) (by linarith)) (by positivity)
  have hterm2 : u ^ 2 * (p / (1 + p)) * selDistVar T p ≤ (5 / 13 : ℝ) * u ^ 2 * selDistVar T p := by
    have hfrac : p / (1 + p) ≤ 5 / 13 := by
      rw [div_le_div_iff₀ h1p_pos (by norm_num)]; linarith
    have hd_nn : 0 ≤ selDistVar T p := by
      unfold selDistVar
      exact mul_nonneg (div_nonneg (by linarith) h1p_pos.le)
        (by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)])
    have h2 : u ^ 2 * (p / (1 + p)) * selDistVar T p ≤ u ^ 2 * (5 / 13 : ℝ) * selDistVar T p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (sq_nonneg u)) hd_nn
    linarith only [h2]
  have hterm3 : u ^ 2 * ((1 - p) ^ 2 / (1 + p)) * ((T : ℝ) * p ^ (2 * T)) ≤
      u * ((T : ℝ) + 1) * B := by
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have hfrac : (1 - p) ^ 2 / (1 + p) ≤ 1 := by
      rw [div_le_one h1p_pos]; nlinarith
    have hp2T : p ^ (2 * T) ≤ B :=
      calc p ^ (2 * T) ≤ (5 / 8 : ℝ) ^ (2 * T) := pow_le_pow_left₀ hp0.le hp (2 * T)
        _ ≤ (5 / 8 : ℝ) ^ (T + 1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hT_le : (T : ℝ) * p ^ (2 * T) ≤ ((T : ℝ) + 1) * B := by
      have : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
      nlinarith [show 0 ≤ B by dsimp only [B]; positivity]
    have hl : u ^ 2 * ((1 - p) ^ 2 / (1 + p)) ≤ u := by
      have := mul_le_mul hu2 hfrac (by positivity) hu0; linarith
    rw [mul_assoc u]
    exact mul_le_mul hl hT_le (by positivity) hu0
  linarith

set_option maxHeartbeats 400000 in
private lemma abs_jointSelGradAlpha_bound_a50 {T : ℕ} (hT : 4 ≤ T) {α b c q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hp : A42MoESSM.selSigmoid α ≤ q)
    (hu0 : 0 ≤ b * c) (hu_hi : b * c ≤ 8 * q ^ (T + 1)) :
    |jointSelGradAlpha T α b c| ≤ 200 * ((T : ℝ) + 1) * q ^ (2 * T + 2) := by
  set p := A42MoESSM.selSigmoid α
  set u := b * c
  set B : ℝ := q ^ (T + 1)
  have hB_pos : 0 < B := pow_pos hq0 (T + 1)
  have hB2 : B ^ 2 = q ^ (2 * T + 2) := by dsimp only [B]; rw [← pow_mul]; congr 1; ring
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
  have hp_pow_le : p ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp (T + 1)
  have h1p_ge1 : (1 : ℝ) ≤ 1 + p := by linarith
  have hdg_abs : |-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))| ≤ 2 * ((T : ℝ) + 1) := by
    have hA1 : 0 ≤ 2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) :=
      mul_nonneg (by positivity) (by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)])
    have hA1_le : 2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) ≤ 2 := by
      have h1 : 2 / (1 + p) ^ 2 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ h1p_ge1)
      have h2 : 1 - p ^ (2 * T) ≤ 1 := by linarith [pow_nonneg hp0.le (2 * T)]
      have h3 : 0 ≤ 1 - p ^ (2 * T) := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]
      exact (mul_le_mul h1 h2 h3 (by norm_num)).trans_eq (mul_one 2)
    have hA2 : 0 ≤ ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) :=
      mul_nonneg (div_nonneg (by linarith) (by linarith)) (mul_nonneg (by positivity) (pow_nonneg hp0.le _))
    have hA2_le : ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) ≤ 2 * (T : ℝ) := by
      have h1 : (1 - p) / (1 + p) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h2 : 2 * (T : ℝ) * p ^ (2 * T - 1) ≤ 2 * (T : ℝ) := by
        have := pow_le_one₀ hp0.le hp1.le (n := 2 * T - 1)
        nlinarith [Nat.cast_nonneg (α := ℝ) T]
      exact (mul_le_mul h1 h2 (by positivity) (by norm_num)).trans_eq (one_mul _)
    rw [show -2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
        ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1)) =
        -(2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) +
          ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) by ring,
      abs_neg, abs_of_nonneg (add_nonneg hA1 hA2)]
    linarith
  have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hu2 : u ^ 2 ≤ 64 * B ^ 2 := by nlinarith
  have ht1 : |u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p))| ≤ 64 * ((T : ℝ) + 1) * B ^ 2 := by
    rw [abs_of_nonneg (by have := sub_pos.mpr hp1; positivity)]
    have hp_le : p ^ (2 * T + 1) * (p * (1 - p)) ≤ 1 := by
      have h1 : p ^ (2 * T + 1) ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have h2 : p * (1 - p) ≤ 1 := by nlinarith
      exact (mul_le_mul h1 h2 (by nlinarith) (by norm_num)).trans_eq (mul_one 1)
    calc u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p))
        = (u ^ 2 * ((T : ℝ) + 1)) * (p ^ (2 * T + 1) * (p * (1 - p))) := by ring
      _ ≤ (64 * B ^ 2 * ((T : ℝ) + 1)) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu2 hT1_pos.le) hp_le
            (mul_nonneg (pow_nonneg hp0.le _) (mul_nonneg hp0.le (by linarith))) (by positivity)
      _ = 64 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have ht2 : |u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p))| ≤ 8 * ((T : ℝ) + 1) * B ^ 2 := by
    rw [abs_of_nonneg (by have := sub_pos.mpr hp1; positivity)]
    have hpow_merge : p ^ T * (p * (1 - p)) = p ^ (T + 1) * (1 - p) := by rw [pow_succ]; ring
    rw [show u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)) =
        u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p)) by rw [← hpow_merge]; ring]
    have hpp : p ^ (T + 1) * (1 - p) ≤ B := by nlinarith [pow_nonneg hp0.le (T + 1)]
    calc u * ((T : ℝ) + 1) * (p ^ (T + 1) * (1 - p))
        ≤ (8 * B * ((T : ℝ) + 1)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu_hi hT1_pos.le) hpp
            (mul_nonneg (pow_nonneg hp0.le _) (by linarith)) (by positivity)
      _ = 8 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have ht3 : |(1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p))| ≤
      64 * ((T : ℝ) + 1) * B ^ 2 := by
    set dg : ℝ := -2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * u ^ 2),
        abs_of_nonneg (by nlinarith : 0 ≤ p * (1 - p))]
    have hpp1 : p * (1 - p) ≤ 1 := by nlinarith
    have h12 : (1 / 2 : ℝ) * u ^ 2 * |dg| ≤ (1 / 2 : ℝ) * (64 * B ^ 2) * (2 * ((T : ℝ) + 1)) :=
      mul_le_mul (by linarith) hdg_abs (abs_nonneg dg) (by positivity)
    calc (1 / 2 : ℝ) * u ^ 2 * |dg| * (p * (1 - p))
        ≤ (1 / 2 : ℝ) * (64 * B ^ 2) * (2 * ((T : ℝ) + 1)) * 1 :=
          mul_le_mul h12 hpp1 (by nlinarith) (by positivity)
      _ = 64 * ((T : ℝ) + 1) * B ^ 2 := by ring
  have hrewrite : jointSelGradAlpha T α b c =
      u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)) -
      u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)) +
      (1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
        ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p)) := by
    unfold jointSelGradAlpha; dsimp only [p, u]
    have hp_add : p ^ (T + 1) * p ^ T = p ^ (2 * T + 1) := by rw [← pow_add]; congr 1; ring
    linear_combination u ^ 2 * ((T : ℝ) + 1) * (p * (1 - p)) * hp_add
  rw [hrewrite, ← hB2]
  have htri1 := abs_add_le
    (u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)) -
      u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)))
    ((1 / 2 : ℝ) * u ^ 2 * (-2 / (1 + p) ^ 2 * (1 - p ^ (2 * T)) -
      ((1 - p) / (1 + p)) * (2 * (T : ℝ) * p ^ (2 * T - 1))) * (p * (1 - p)))
  have htri2 := abs_sub
    (u ^ 2 * ((T : ℝ) + 1) * p ^ (2 * T + 1) * (p * (1 - p)))
    (u * ((T : ℝ) + 1) * p ^ T * (p * (1 - p)))
  nlinarith [sq_nonneg B]

set_option maxHeartbeats 800000 in
/-- **A50 Theorem 1 (End-to-End Unconditional Phase-0 Wiener Shrinkage & Exponential Plateau From `w₀ = 1`)**:
Starting from exact unit initialization `(α₀, b₀, c₀) = (0, 1, 1)` (removing `A47`'s `w₀² ≤ 8 B`
pre-assumption!), for ALL horizons `T ≥ 35` and ALL step sizes `0 < η ≤ 1/8`:
1. There exists an explicit Phase-0 capture time `t₀ ≤ 12 / (7 η B) + 1` (`B = (5/8)^{T+1}`)
   such that for ALL `t ≤ t₀`: `b_t = c_t ≥ 0`, `w_t² ≤ 1`, and `α_t ≤ 9/20 < 1/2`;
2. At `t₀`: `w_{t₀}² ≤ 8 B`;
3. For ALL `t ≥ t₀` with `η (t - t₀) M ≤ 1/20` (`M = 200 (T + 1) (5/8)^{2T+2}`):
   `w_t² ≤ 8 B`, `α_t ≤ 1/2`, `|∂L/∂α| ≤ M`, and `jointSelLoss ≥ 1/3`;
4. **`jointSelLoss ≥ 1/3` holds UNBROKEN across every single step with `t ≤ t₀` or
   `η (t - t₀) M ≤ 1/20` (both Phase 0 and the `Ω((8/5)^{2T} / (η T))` starvation plateau)!** -/
theorem jointSel_from_unit_init_full_plateau {T : ℕ} (hT : 35 ≤ T) {η : ℝ}
    (hη0 : 0 < η) (hη_hi : η ≤ 1 / 8) :
    let B : ℝ := (5 / 8 : ℝ) ^ (T + 1)
    let M : ℝ := 200 * ((T : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * T + 2)
    ∃ t₀ : ℕ,
      (t₀ : ℝ) ≤ 12 / (7 * η * B) + 1 ∧
      (∀ t : ℕ, t ≤ t₀ →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 1 ∧ s.1 ≤ 9 / 20) ∧
      ((jointSelStep T η)^[t₀] (0, 1, 1)).2.1 ^ 2 ≤ 8 * B ∧
      (∀ t : ℕ, t₀ ≤ t → η * ((t - t₀ : ℕ) : ℝ) * M ≤ 1 / 20 →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 8 * B ∧ s.1 ≤ 1 / 2 ∧
        |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M ∧
        1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2) ∧
      (∀ t : ℕ, (t ≤ t₀ ∨ η * ((t - t₀ : ℕ) : ℝ) * M ≤ 1 / 20) →
        let s := (jointSelStep T η)^[t] (0, 1, 1)
        1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2) := by
  intro B M
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_le : B ≤ 1 / 10 := by
    have : B ≤ (5 / 8 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at this; linarith
  have hT_poly : 200 * ((T : ℝ) + 1) ^ 2 * B ≤ 1 / 20 := tail_poly_le_twentieth hT
  have hlogB : -Real.log B ≤ (T : ℝ) + 1 := by
    have h1 : Real.log B = ((T + 1 : ℕ) : ℝ) * Real.log (5 / 8) := Real.log_pow (5 / 8) (T + 1)
    have h2 : Real.log (8 / 5 : ℝ) ≤ 8 / 5 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : -Real.log (5 / 8 : ℝ) = Real.log (8 / 5 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    rw [h1]; push_cast; nlinarith
  let Φ : ℝ → ℝ → ℝ := fun α u => α + (2 / 5 : ℝ) * u + 200 * ((T : ℝ) + 1) * B * Real.log u
  have hphase0_step : ∀ (α w : ℝ),
      α ≤ 9 / 20 → 0 ≤ w → w ^ 2 ≤ 1 → 8 * B < w ^ 2 →
      let s' := jointSelStep T η (α, w, w)
      s'.2.1 = s'.2.2 ∧ 0 ≤ s'.2.1 ∧ s'.2.1 ^ 2 < w ^ 2 ∧
      B ≤ s'.2.1 ^ 2 ∧
      Φ s'.1 (s'.2.1 ^ 2) ≤ Φ α (w ^ 2) ∧
      (w ^ 2)⁻¹ + (7 / 96 : ℝ) * η ≤ (s'.2.1 ^ 2)⁻¹ := by
    intro α w hα hw0 hw1 hw_gt
    set u := w ^ 2
    set p := A42MoESSM.selSigmoid α
    obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
    have hp_hi : p ≤ 5 / 8 := selSigmoid_le_five_eighths_a50 (by linarith)
    have hpB : p ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp_hi (T + 1)
    have hd_lo : 1 / 6 ≤ selDistVar T p := selDistVar_ge_one_sixth_a50 (by omega) hp0 hp_hi
    have hd_hi : selDistVar T p ≤ 1 := selDistVar_le_one_a50 hp0 hp1
    set D := p ^ (2 * T + 2) + selDistVar T p
    have hD_lo : 1 / 6 ≤ D := by linarith [pow_nonneg hp0.le (2 * T + 2)]
    have hD_hi : D ≤ 2 := by linarith [pow_le_one₀ hp0.le hp1.le (n := 2 * T + 2)]
    set gU := jointSelGradU T α (w * w)
    have hgU_eq : gU = u * D - p ^ (T + 1) := by dsimp only [gU, jointSelGradU, u, D, p]; ring
    have hgU_lo_D : (1 / 4 : ℝ) * u * D ≤ gU := by rw [hgU_eq]; nlinarith
    have hgU_lo_u : u / 24 ≤ gU := by nlinarith
    have hgU_hi : gU ≤ 2 := by rw [hgU_eq]; nlinarith [pow_nonneg hp0.le (T + 1)]
    have hu_pos : 0 < u := by linarith only [hB_pos, hw_gt]
    have hηg_pos : 0 < η * gU := mul_pos hη0 (lt_of_lt_of_le (by positivity) hgU_lo_u)
    have hηg_le : η * gU ≤ 1 / 4 := by
      have h1 : η * gU ≤ (1 / 8 : ℝ) * 2 := mul_le_mul hη_hi hgU_hi (le_trans (by positivity) hgU_lo_u) (by norm_num)
      linarith only [h1]
    have hfac_ge : 3 / 4 ≤ 1 - η * gU := by linarith only [hηg_le]
    have hfac_pos : 0 < 1 - η * gU := by linarith only [hfac_ge]
    have hfac_lt1 : 1 - η * gU < 1 := by linarith only [hηg_pos]
    set s' := jointSelStep T η (α, w, w)
    have hs'_eq : s' = (α - η * jointSelGradAlpha T α w w, w * (1 - η * gU), w * (1 - η * gU)) := by
      dsimp only [s', jointSelStep, gU]; exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    rw [hs'_eq]
    set u' := (w * (1 - η * gU)) ^ 2
    have hu'_ge_B : B ≤ u' := by
      dsimp only [u']; rw [mul_pow]
      have hsq : (9 / 16 : ℝ) ≤ (1 - η * gU) ^ 2 := by nlinarith only [hfac_ge]
      nlinarith only [hw_gt, hsq, hB_pos]
    have hu'_pos : 0 < u' := lt_of_lt_of_le hB_pos hu'_ge_B
    have hΔu_eq : u - u' = η * u * gU * (2 - η * gU) := by dsimp only [u', u]; ring
    have h2g : 7 / 4 ≤ 2 - η * gU := by linarith only [hηg_le]
    have hgU_pos : 0 < gU := lt_of_lt_of_le (by positivity) hgU_lo_u
    have hΔu_pos : 0 < u - u' := by
      rw [hΔu_eq]; exact mul_pos (mul_pos (mul_pos hη0 hu_pos) hgU_pos) (by linarith only [h2g])
    have hΔu_lo_gU : (7 / 4 : ℝ) * η * u * gU ≤ u - u' := by
      rw [hΔu_eq]
      have := mul_le_mul_of_nonneg_left h2g (mul_nonneg (mul_nonneg hη0.le hu_pos.le) hgU_pos.le)
      linarith only [this]
    have hΔu_lo_u2 : (7 / 96 : ℝ) * η * u ^ 2 ≤ u - u' := by
      have := mul_le_mul_of_nonneg_left hgU_lo_u (by positivity : 0 ≤ (7 / 4 : ℝ) * η * u)
      linarith only [hΔu_lo_gU, this]
    have hlog_drop : (u - u') / u ≤ Real.log u - Real.log u' := by
      have h := Real.log_le_sub_one_of_pos (div_pos hu'_pos hu_pos)
      rw [Real.log_div hu'_pos.ne' hu_pos.ne'] at h
      have : u' / u - 1 = -((u - u') / u) := by field_simp [hu_pos.ne']; ring
      linarith only [h, this]
    have hlog_lo_u : (7 / 96 : ℝ) * η * u ≤ Real.log u - Real.log u' := by
      have h1 : (7 / 96 : ℝ) * η * u ≤ (u - u') / u := by
        rw [le_div_iff₀ hu_pos]; linarith only [hΔu_lo_u2]
      exact h1.trans hlog_drop
    have hlog_nn : 0 ≤ Real.log u - Real.log u' := le_trans (by positivity) hlog_lo_u
    have hΔα : -jointSelGradAlpha T α w w ≤
        2 * u * ((T : ℝ) + 1) * B + (5 / 13 : ℝ) * u ^ 2 * selDistVar T p :=
      neg_jointSelGradAlpha_le (Nat.le_trans (by decide : 1 ≤ 35) hT) hw1 hp_hi
    have hΦ_le : Φ (α - η * jointSelGradAlpha T α w w) u' ≤ Φ α u := by
      have hdiff_Φ : Φ (α - η * jointSelGradAlpha T α w w) u' - Φ α u =
          η * (-jointSelGradAlpha T α w w) - (2 / 5 : ℝ) * (u - u') -
          200 * ((T : ℝ) + 1) * B * (Real.log u - Real.log u') := by dsimp only [Φ]; ring
      have hTB_nn : 0 ≤ ((T : ℝ) + 1) * B := by positivity
      have hterm_lin : η * (2 * u * ((T : ℝ) + 1) * B) ≤
          28 * ((T : ℝ) + 1) * B * (Real.log u - Real.log u') := by
        have h1 : 2 * η * u ≤ (192 / 7 : ℝ) * (Real.log u - Real.log u') := by
          linarith only [hlog_lo_u]
        have h2 : (192 / 7 : ℝ) * (Real.log u - Real.log u') ≤ 28 * (Real.log u - Real.log u') := by
          linarith only [hlog_nn]
        have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) hTB_nn
        linarith only [h3]
      have hterm_quad : η * ((5 / 13 : ℝ) * u ^ 2 * selDistVar T p) ≤
          (2 / 5 : ℝ) * (u - u') + 172 * ((T : ℝ) + 1) * B * (Real.log u - Real.log u') := by
        rcases le_or_gt (16 * B) u with hbig | hmid
        · have hgU_big : (5 / 8 : ℝ) * u * D ≤ gU := by
            rw [hgU_eq]
            have h1 : p ^ (T + 1) ≤ (1 / 16 : ℝ) * u := by linarith only [hpB, hbig]
            have h2 : (1 / 16 : ℝ) * u ≤ (3 / 8 : ℝ) * u * D := by
              have := mul_le_mul_of_nonneg_left hD_lo (by positivity : 0 ≤ (3 / 8 : ℝ) * u)
              linarith only [this]
            linarith only [h1, h2]
          have hΔu_big : (35 / 32 : ℝ) * η * u ^ 2 * D ≤ u - u' := by
            have := mul_le_mul_of_nonneg_left hgU_big (by positivity : 0 ≤ (7 / 4 : ℝ) * η * u)
            linarith only [hΔu_lo_gU, this]
          have h1 : η * ((5 / 13 : ℝ) * u ^ 2 * selDistVar T p) ≤
              η * ((5 / 13 : ℝ) * u ^ 2 * D) := by
            have hsd : selDistVar T p ≤ D := by linarith only [pow_nonneg hp0.le (2 * T + 2)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsd (by positivity)) hη0.le
          have h2 : η * ((5 / 13 : ℝ) * u ^ 2 * D) ≤ (2 / 5 : ℝ) * (u - u') := by
            have hcoef : (5 / 13 : ℝ) ≤ (2 / 5 : ℝ) * (35 / 32 : ℝ) := by norm_num
            have hm := mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ η * u ^ 2 * D)
            linarith only [hΔu_big, hm]
          have h3 : 0 ≤ 172 * ((T : ℝ) + 1) * B * (Real.log u - Real.log u') := by positivity
          linarith only [h1, h2, h3]
        · have h1 : η * ((5 / 13 : ℝ) * u ^ 2 * selDistVar T p) ≤
              (80 / 13 : ℝ) * B * (η * u) := by
            have hu2d : u ^ 2 * selDistVar T p ≤ u * (16 * B) := by
              have hsd1 : u * selDistVar T p ≤ u * 1 := mul_le_mul_of_nonneg_left hd_hi hu_pos.le
              have hstep : u * (u * selDistVar T p) ≤ u * (16 * B) :=
                mul_le_mul_of_nonneg_left (hsd1.trans (by linarith only [hmid])) hu_pos.le
              calc u ^ 2 * selDistVar T p = u * (u * selDistVar T p) := by ring
                _ ≤ u * (16 * B) := hstep
            have := mul_le_mul_of_nonneg_left hu2d (by positivity : 0 ≤ (5 / 13 : ℝ) * η)
            linarith only [this]
          have h2 : η * u ≤ (96 / 7 : ℝ) * (Real.log u - Real.log u') := by
            linarith only [hlog_lo_u]
          have h3 : (80 / 13 : ℝ) * (96 / 7 : ℝ) ≤ 172 * ((T : ℝ) + 1) := by
            have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) T]
            linarith only [hT1]
          have h4 : (80 / 13 : ℝ) * B * (η * u) ≤
              (80 / 13 : ℝ) * (96 / 7 : ℝ) * B * (Real.log u - Real.log u') := by
            have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (80 / 13 : ℝ) * B)
            linarith only [this]
          have h5 : (80 / 13 : ℝ) * (96 / 7 : ℝ) * B * (Real.log u - Real.log u') ≤
              172 * ((T : ℝ) + 1) * B * (Real.log u - Real.log u') :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hB_pos.le) hlog_nn
          have h6 : 0 ≤ (2 / 5 : ℝ) * (u - u') := by linarith only [hΔu_pos]
          linarith only [h1, h4, h5, h6]
      have hΔα_mul := mul_le_mul_of_nonneg_left hΔα hη0.le
      linarith only [hdiff_Φ, hΔα_mul, hterm_lin, hterm_quad]
    have hinv_step : u⁻¹ + (7 / 96 : ℝ) * η ≤ u'⁻¹ := by
      have h1 : u'⁻¹ - u⁻¹ = (u - u') / (u * u') := by field_simp [hu_pos.ne', hu'_pos.ne']
      have h2 : (7 / 96 : ℝ) * η * (u * u') ≤ u - u' := by
        have hmul : u * u' ≤ u ^ 2 := by
          have := mul_le_mul_of_nonneg_left (show u' ≤ u by linarith only [hΔu_pos]) hu_pos.le
          linarith only [this]
        have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (7 / 96 : ℝ) * η)
        linarith only [hΔu_lo_u2, this]
      have h3 : (7 / 96 : ℝ) * η ≤ (u - u') / (u * u') := by
        rw [le_div_iff₀ (mul_pos hu_pos hu'_pos)]; exact h2
      linarith only [h1, h3]
    exact ⟨rfl, mul_nonneg hw0 hfac_pos.le, by linarith only [hΔu_pos], hu'_ge_B, hΦ_le, hinv_step⟩
  have hphase0_inv : ∀ k : ℕ,
      (∀ j : ℕ, j < k → 8 * B < ((jointSelStep T η)^[j] (0, 1, 1)).2.1 ^ 2) →
      let sk := (jointSelStep T η)^[k] (0, 1, 1)
      sk.2.1 = sk.2.2 ∧ 0 ≤ sk.2.1 ∧ sk.2.1 ^ 2 ≤ 1 ∧ sk.1 ≤ 9 / 20 ∧
      Φ sk.1 (sk.2.1 ^ 2) ≤ 2 / 5 ∧
      1 + (7 / 96 : ℝ) * η * (k : ℝ) ≤ (sk.2.1 ^ 2)⁻¹ := by
    intro k
    induction k with
    | zero => intro _; simp [Φ]; norm_num
    | succ m ih =>
        intro hall
        have hm := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
        set sm := (jointSelStep T η)^[m] (0, 1, 1)
        have hgt : 8 * B < sm.2.1 ^ 2 := hall m (Nat.lt_succ_self m)
        have hst := hphase0_step sm.1 sm.2.1 hm.2.2.2.1 hm.2.1 hm.2.2.1 hgt
        have hsucc : (jointSelStep T η)^[m + 1] (0, 1, 1) = jointSelStep T η (sm.1, sm.2.1, sm.2.2) := by
          rw [Function.iterate_succ_apply']
        rw [hsucc, ← hm.1]
        dsimp only at hst
        set s' := jointSelStep T η (sm.1, sm.2.1, sm.2.1)
        have hΦ' : Φ s'.1 (s'.2.1 ^ 2) ≤ 2 / 5 := hst.2.2.2.2.1.trans hm.2.2.2.2.1
        have hα' : s'.1 ≤ 9 / 20 := by
          have hlog_ge : -((T : ℝ) + 1) ≤ Real.log (s'.2.1 ^ 2) := by
            have := Real.log_le_log hB_pos hst.2.2.2.1
            linarith
          dsimp only [Φ] at hΦ'
          have hpos_u : 0 ≤ (2 / 5 : ℝ) * s'.2.1 ^ 2 := by positivity
          have hbd : -200 * ((T : ℝ) + 1) * B * Real.log (s'.2.1 ^ 2) ≤ 200 * ((T : ℝ) + 1) ^ 2 * B := by
            have : 0 ≤ 200 * ((T : ℝ) + 1) * B := by positivity
            nlinarith
          linarith [hT_poly]
        have hinv' : 1 + (7 / 96 : ℝ) * η * ((m + 1 : ℕ) : ℝ) ≤ (s'.2.1 ^ 2)⁻¹ := by
          push_cast; linarith [hm.2.2.2.2.2, hst.2.2.2.2.2]
        exact ⟨hst.1, hst.2.1, hst.2.2.1.le.trans hm.2.2.1, hα', hΦ', hinv'⟩
  let Nmax : ℕ := Nat.ceil (12 / (7 * η * B))
  have hex : ∃ t : ℕ, t ≤ Nmax ∧ ((jointSelStep T η)^[t] (0, 1, 1)).2.1 ^ 2 ≤ 8 * B := by
    by_contra hno; push_neg at hno
    have hinv := (hphase0_inv Nmax (fun j hj => hno j hj.le)).2.2.2.2.2
    have hgt := hno Nmax le_rfl
    have hinv_lt : (((jointSelStep T η)^[Nmax] (0, 1, 1)).2.1 ^ 2)⁻¹ < (8 * B)⁻¹ :=
      inv_strictAnti₀ (by positivity) hgt
    have hN_ge : 12 / (7 * η * B) ≤ (Nmax : ℝ) := Nat.le_ceil _
    have hcalc : (8 * B)⁻¹ ≤ 1 + (7 / 96 : ℝ) * η * (Nmax : ℝ) := by
      have h1 : (7 / 96 : ℝ) * η * (12 / (7 * η * B)) = (8 * B)⁻¹ := by
        field_simp [hη0.ne', hB_pos.ne']; ring
      have h2 : (7 / 96 : ℝ) * η * (12 / (7 * η * B)) ≤ (7 / 96 : ℝ) * η * (Nmax : ℝ) :=
        mul_le_mul_of_nonneg_left hN_ge (by positivity)
      linarith
    linarith
  let t₀ : ℕ := Nat.find hex
  have ht₀_spec := Nat.find_spec hex
  have ht₀_le : (t₀ : ℝ) ≤ 12 / (7 * η * B) + 1 := by
    have h1 : (t₀ : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast ht₀_spec.1
    have h2 : (Nmax : ℝ) < 12 / (7 * η * B) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hbefore : ∀ j : ℕ, j < t₀ → 8 * B < ((jointSelStep T η)^[j] (0, 1, 1)).2.1 ^ 2 := by
    intro j hj; by_contra hle; push_neg at hle
    exact Nat.find_min hex hj ⟨hj.le.trans ht₀_spec.1, hle⟩
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hphase1 : ∀ k : ℕ,
      η * (k : ℝ) * M ≤ 1 / 20 →
      let sk := (jointSelStep T η)^[t₀ + k] (0, 1, 1)
      sk.2.1 = sk.2.2 ∧ 0 ≤ sk.2.1 ∧ sk.2.1 ^ 2 ≤ 8 * B ∧ sk.1 ≤ 9 / 20 + η * (k : ℝ) * M := by
    intro k
    induction k with
    | zero =>
        intro _
        have h0 := hphase0_inv t₀ hbefore
        simpa using ⟨h0.1, h0.2.1, ht₀_spec.2, h0.2.2.2.1⟩
    | succ m ih =>
        intro hm1
        have hm : η * (m : ℝ) * M ≤ 1 / 20 := by
          have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          calc η * (m : ℝ) * M = (η * M) * (m : ℝ) := by ring
            _ ≤ (η * M) * ((m + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hle (mul_nonneg hη0.le hM_nn)
            _ = η * ((m + 1 : ℕ) : ℝ) * M := by ring
            _ ≤ 1 / 20 := hm1
        obtain ⟨hbc, hb0, hb_hi, hα_hi⟩ := ih hm
        set sm := (jointSelStep T η)^[t₀ + m] (0, 1, 1)
        have hα_half : sm.1 ≤ 1 / 2 := by linarith
        have hp_hi : A42MoESSM.selSigmoid sm.1 ≤ 5 / 8 := selSigmoid_le_five_eighths_a50 hα_half
        obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds sm.1
        have hg_abs : |jointSelGradAlpha T sm.1 sm.2.1 sm.2.2| ≤ M :=
          abs_jointSelGradAlpha_bound_a50 (by omega) (by norm_num) (by norm_num) hp_hi
            (by rw [← hbc]; exact mul_self_nonneg _) (by rw [← hbc, ← sq]; exact hb_hi)
        have hB_cur : A42MoESSM.selSigmoid sm.1 ^ (T + 1) ≤ B :=
          pow_le_pow_left₀ hp0.le hp_hi (T + 1)
        have hA_lo : 1 / 6 ≤ A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1) := by
          have hd := selDistVar_ge_one_sixth_a50 (T := T) (Nat.le_trans (by decide : 4 ≤ 35) hT) hp0 hp_hi
          linarith only [hd, pow_nonneg hp0.le (2 * T + 2)]
        have hA_hi : A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1) ≤ 2 := by
          have h1 : A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) ≤ 1 := pow_le_one₀ hp0.le hp1.le
          have h2 : selDistVar T (A42MoESSM.selSigmoid sm.1) ≤ 1 := selDistVar_le_one_a50 hp0 hp1
          linarith only [h1, h2]
        set gU := jointSelGradU T sm.1 (sm.2.1 * sm.2.2)
        have hgU_eq : gU = sm.2.1 ^ 2 * (A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
            selDistVar T (A42MoESSM.selSigmoid sm.1)) - A42MoESSM.selSigmoid sm.1 ^ (T + 1) := by
          dsimp only [gU, jointSelGradU]; rw [← hbc]; ring
        have hstep_eq : (jointSelStep T η)^[t₀ + (m + 1)] (0, 1, 1) =
            (sm.1 - η * jointSelGradAlpha T sm.1 sm.2.1 sm.2.2,
              sm.2.1 * (1 - η * gU), sm.2.1 * (1 - η * gU)) := by
          rw [show t₀ + (m + 1) = (t₀ + m) + 1 by omega, Function.iterate_succ_apply']
          change jointSelStep T η (sm.1, sm.2.1, sm.2.2) = _
          dsimp only [jointSelStep, gU]; rw [← hbc]
          exact Prod.ext rfl (Prod.ext (by ring) (by ring))
        rw [hstep_eq]
        have hgU_hi : gU ≤ 2 := by
          rw [hgU_eq]
          have hprod_hi : sm.2.1 ^ 2 * (A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
              selDistVar T (A42MoESSM.selSigmoid sm.1)) ≤ (8 * B) * 2 :=
            mul_le_mul hb_hi hA_hi (by linarith only [hA_lo]) (by positivity)
          linarith only [hprod_hi, hB_le, pow_nonneg hp0.le (T + 1)]
        have hηg_hi : η * gU ≤ 1 / 4 := by
          rcases le_or_gt 0 gU with hg0 | hg_neg
          · have := mul_le_mul hη_hi hgU_hi hg0 (by norm_num); linarith only [this]
          · have : η * gU < 0 := mul_neg_of_pos_of_neg hη0 hg_neg; linarith only [this]
        have hfac_nn : 0 ≤ 1 - η * gU := by linarith only [hηg_hi]
        have hb'_hi : (sm.2.1 * (1 - η * gU)) ^ 2 ≤ 8 * B := by
          rcases le_or_gt (6 * B) (sm.2.1 ^ 2) with hbig | hsmall
          · have hgU_nn : 0 ≤ gU := by
              rw [hgU_eq]
              have hm : (6 * B) * (1 / 6) ≤ sm.2.1 ^ 2 * (A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
                  selDistVar T (A42MoESSM.selSigmoid sm.1)) :=
                mul_le_mul hbig hA_lo (by norm_num) (sq_nonneg _)
              linarith only [hm, hB_cur]
            have hηg_nn : 0 ≤ η * gU := mul_nonneg hη0.le hgU_nn
            have hsq1 : (1 - η * gU) ^ 2 ≤ 1 := by nlinarith only [hfac_nn, hηg_nn]
            rw [mul_pow]
            calc sm.2.1 ^ 2 * (1 - η * gU) ^ 2 ≤ sm.2.1 ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
              _ ≤ 8 * B := by linarith only [hb_hi]
          · have hgU_lo : -B ≤ gU := by
              rw [hgU_eq]
              have hm : 0 ≤ sm.2.1 ^ 2 * (A42MoESSM.selSigmoid sm.1 ^ (2 * T + 2) +
                  selDistVar T (A42MoESSM.selSigmoid sm.1)) :=
                mul_nonneg (sq_nonneg _) (by linarith only [hA_lo])
              linarith only [hm, hB_cur]
            have hηg_lo : -(1 / 80 : ℝ) ≤ η * gU := by
              have hm1 : η * (-B) ≤ η * gU := mul_le_mul_of_nonneg_left hgU_lo hη0.le
              have hm2 : η * B ≤ (1 / 8 : ℝ) * (1 / 10) := mul_le_mul hη_hi hB_le hB_pos.le (by norm_num)
              linarith only [hm1, hm2]
            have hsq2 : (1 - η * gU) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by nlinarith only [hfac_nn, hηg_lo]
            rw [mul_pow]
            calc sm.2.1 ^ 2 * (1 - η * gU) ^ 2 ≤ (6 * B) * (21 / 20 : ℝ) ^ 2 :=
                  mul_le_mul hsmall.le hsq2 (sq_nonneg _) (by positivity)
              _ ≤ 8 * B := by linarith only [hB_pos]
        have hα'_hi : sm.1 - η * jointSelGradAlpha T sm.1 sm.2.1 sm.2.2 ≤
            9 / 20 + η * ((m + 1 : ℕ) : ℝ) * M := by
          have habs : -jointSelGradAlpha T sm.1 sm.2.1 sm.2.2 ≤ M := by linarith only [(abs_le.mp hg_abs).1]
          have hm := mul_le_mul_of_nonneg_left habs hη0.le
          push_cast; linarith only [hα_hi, hm]
        exact ⟨rfl, mul_nonneg hb0 hfac_nn, hb'_hi, hα'_hi⟩
  have hloss_ge : ∀ (α w : ℝ), α ≤ 1 / 2 → w ^ 2 ≤ 1 → 1 / 3 ≤ jointSelLoss T α w w := by
    intro α w hα hw1
    obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds α
    have hp_hi : A42MoESSM.selSigmoid α ≤ 5 / 8 := selSigmoid_le_five_eighths_a50 hα
    have hprod : w * w * A42MoESSM.selSigmoid α ^ (T + 1) ≤ 1 / 10 := by
      have hpB : A42MoESSM.selSigmoid α ^ (T + 1) ≤ B := pow_le_pow_left₀ hp0.le hp_hi (T + 1)
      calc w * w * A42MoESSM.selSigmoid α ^ (T + 1)
          = w ^ 2 * A42MoESSM.selSigmoid α ^ (T + 1) := by ring
        _ ≤ 1 * B := mul_le_mul hw1 hpB (pow_nonneg hp0.le _) (by norm_num)
        _ ≤ 1 / 10 := by linarith only [hB_le]
    have hd_nn : 0 ≤ (1 / 2 : ℝ) * (w * w) ^ 2 * selDistVar T (A42MoESSM.selSigmoid α) := by
      unfold selDistVar
      exact mul_nonneg (by positivity)
        (mul_nonneg (div_nonneg (by linarith only [hp1]) (by linarith only [hp0]))
          (by linarith only [pow_le_one₀ hp0.le hp1.le (n := 2 * T)]))
    unfold jointSelLoss
    have hlo : 9 / 10 ≤ 1 - w * w * A42MoESSM.selSigmoid α ^ (T + 1) := by linarith only [hprod]
    nlinarith only [hlo, hd_nn]
  have hp0_all : ∀ t : ℕ, t ≤ t₀ →
      let s := (jointSelStep T η)^[t] (0, 1, 1)
      s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 1 ∧ s.1 ≤ 9 / 20 := fun t ht => by
    have h := hphase0_inv t (fun j hj => hbefore j (lt_of_lt_of_le hj ht))
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hp1_all : ∀ t : ℕ, t₀ ≤ t → η * ((t - t₀ : ℕ) : ℝ) * M ≤ 1 / 20 →
      let s := (jointSelStep T η)^[t] (0, 1, 1)
      s.2.1 = s.2.2 ∧ 0 ≤ s.2.1 ∧ s.2.1 ^ 2 ≤ 8 * B ∧ s.1 ≤ 1 / 2 ∧
      |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M ∧
      1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2 := fun t ht hm => by
    have h := hphase1 (t - t₀) hm
    rw [show t₀ + (t - t₀) = t by omega] at h
    set s := (jointSelStep T η)^[t] (0, 1, 1)
    have hα_half : s.1 ≤ 1 / 2 := by linarith [h.2.2.2]
    have hp_hi : A42MoESSM.selSigmoid s.1 ≤ 5 / 8 := selSigmoid_le_five_eighths_a50 hα_half
    have hg_abs : |jointSelGradAlpha T s.1 s.2.1 s.2.2| ≤ M :=
      abs_jointSelGradAlpha_bound_a50 (by omega) (by norm_num) (by norm_num) hp_hi
        (by rw [← h.1]; exact mul_self_nonneg _) (by rw [← h.1, ← sq]; exact h.2.2.1)
    have hloss : 1 / 3 ≤ jointSelLoss T s.1 s.2.1 s.2.2 := by
      rw [← h.1]; exact hloss_ge s.1 s.2.1 hα_half (by linarith [h.2.2.1, hB_le])
    exact ⟨h.1, h.2.1, h.2.2.1, hα_half, hg_abs, hloss⟩
  refine ⟨t₀, ht₀_le, hp0_all, ht₀_spec.2, hp1_all, fun t ht => ?_⟩
  rcases le_or_gt t t₀ with hle | hgt
  · have h := hp0_all t hle
    dsimp only; rw [← h.1]; exact hloss_ge _ _ (by linarith [h.2.2.2]) h.2.2.1
  · exact (hp1_all t hgt.le (ht.resolve_left (not_le.mpr hgt))).2.2.2.2.2

/-! ### 2. Coupled DeepSeek-V3 Auxiliary-Loss-Free Bias-Balanced Top-1 MoE -/

/-- Exact empirical load of expert 0 under hard Top-1 dispatch `0 ≤ s + β x₁` on `switchX`. -/
noncomputable def top1Load0 (s β : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ i : Fin 4, if 0 ≤ s + β * A42MoESSM.switchX i 1 then (1 : ℝ) else 0

/-- Exact coupled DeepSeek-V3 auxiliary-loss-free bias-balanced Top-1 MoE step on `(b, w₀, w₁)`
with fixed router `(r₀, β)`, bias rate `γ`, and expert LR `η` (`b' = b + γ (load₁ - load₀)`). -/
noncomputable def deepseekMoEStep (r0 β γ η : ℝ) (st : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (b, w0, w1) := st
  let s := r0 + b
  let l0 := top1Load0 s β
  let b' := b + γ * (1 - 2 * l0)
  let g0 := (1 / 4 : ℝ) * ∑ i : Fin 4,
    if 0 ≤ s + β * A42MoESSM.switchX i 1 then
      (w0 * A42MoESSM.switchX i 0 - A42MoESSM.switchY i) * A42MoESSM.switchX i 0 else 0
  let g1 := (1 / 4 : ℝ) * ∑ i : Fin 4,
    if 0 ≤ s + β * A42MoESSM.switchX i 1 then 0 else
      (w1 * A42MoESSM.switchX i 0 - A42MoESSM.switchY i) * A42MoESSM.switchX i 0
  (b', w0 - η * g0, w1 - η * g1)

lemma top1Load0_cases {s β : ℝ} (hβ : 0 < β) :
    (β ≤ s → top1Load0 s β = 1) ∧
    (-β ≤ s ∧ s < β → top1Load0 s β = 1 / 2) ∧
    (s < -β → top1Load0 s β = 0) := by
  refine ⟨fun h => ?_, fun ⟨hlo, hhi⟩ => ?_, fun h => ?_⟩
  · have h1 : 0 ≤ s + β * 1 := by linarith
    have h2 : 0 ≤ s + β * (-1) := by linarith
    unfold top1Load0; rw [Fin.sum_univ_four]
    change (1 / 4 : ℝ) * ((if 0 ≤ s + β * 1 then 1 else 0) + (if 0 ≤ s + β * 1 then 1 else 0) +
      (if 0 ≤ s + β * (-1) then 1 else 0) + (if 0 ≤ s + β * (-1) then 1 else 0)) = 1
    rw [if_pos h1, if_pos h2]; norm_num
  · have h1 : 0 ≤ s + β * 1 := by linarith
    have h2 : ¬ (0 ≤ s + β * (-1)) := by linarith
    unfold top1Load0; rw [Fin.sum_univ_four]
    change (1 / 4 : ℝ) * ((if 0 ≤ s + β * 1 then 1 else 0) + (if 0 ≤ s + β * 1 then 1 else 0) +
      (if 0 ≤ s + β * (-1) then 1 else 0) + (if 0 ≤ s + β * (-1) then 1 else 0)) = 1 / 2
    rw [if_pos h1, if_neg h2]; norm_num
  · have h1 : ¬ (0 ≤ s + β * 1) := by linarith
    have h2 : ¬ (0 ≤ s + β * (-1)) := by linarith
    unfold top1Load0; rw [Fin.sum_univ_four]
    change (1 / 4 : ℝ) * ((if 0 ≤ s + β * 1 then 1 else 0) + (if 0 ≤ s + β * 1 then 1 else 0) +
      (if 0 ≤ s + β * (-1) then 1 else 0) + (if 0 ≤ s + β * (-1) then 1 else 0)) = 0
    rw [if_neg h1, if_neg h2]; norm_num

lemma deepseekMoEStep_collapse0 {r0 β γ η b w0 w1 : ℝ} (hβ : 0 < β) (h : β ≤ r0 + b) :
    deepseekMoEStep r0 β γ η (b, w0, w1) = (b - γ, w0 - η * w0, w1) := by
  have h1 : 0 ≤ r0 + b + β * 1 := by linarith
  have h2 : 0 ≤ r0 + b + β * (-1) := by linarith
  have hl := (top1Load0_cases hβ).1 h
  unfold deepseekMoEStep; dsimp only; rw [hl]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change (b + γ * (1 - 2 * 1),
    w0 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then (w0 * 1 - 1) * 1 else 0) +
      (if 0 ≤ r0 + b + β * 1 then (w0 * (-1) - (-1)) * (-1) else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * 1 - (-1)) * 1 else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * (-1) - 1) * (-1) else 0))),
    w1 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * 1 - 1) * 1) +
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * (-1) - (-1)) * (-1)) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * 1 - (-1)) * 1) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * (-1) - 1) * (-1))))) = _
  simp only [if_pos h1, if_pos h2]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma deepseekMoEStep_collapse1 {r0 β γ η b w0 w1 : ℝ} (hβ : 0 < β) (h : r0 + b < -β) :
    deepseekMoEStep r0 β γ η (b, w0, w1) = (b + γ, w0, w1 - η * w1) := by
  have h1 : ¬ (0 ≤ r0 + b + β * 1) := by linarith
  have h2 : ¬ (0 ≤ r0 + b + β * (-1)) := by linarith
  have hl := (top1Load0_cases hβ).2.2 h
  unfold deepseekMoEStep; dsimp only; rw [hl]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change (b + γ * (1 - 2 * 0),
    w0 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then (w0 * 1 - 1) * 1 else 0) +
      (if 0 ≤ r0 + b + β * 1 then (w0 * (-1) - (-1)) * (-1) else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * 1 - (-1)) * 1 else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * (-1) - 1) * (-1) else 0))),
    w1 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * 1 - 1) * 1) +
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * (-1) - (-1)) * (-1)) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * 1 - (-1)) * 1) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * (-1) - 1) * (-1))))) = _
  simp only [if_neg h1, if_neg h2]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma deepseekMoEStep_active {r0 β γ η b w0 w1 : ℝ} (hβ : 0 < β)
    (hlo : -β ≤ r0 + b) (hhi : r0 + b < β) :
    deepseekMoEStep r0 β γ η (b, w0, w1) =
      (b, w0 - η * ((w0 - 1) / 2), w1 - η * ((w1 + 1) / 2)) := by
  have h1 : 0 ≤ r0 + b + β * 1 := by linarith
  have h2 : ¬ (0 ≤ r0 + b + β * (-1)) := by linarith
  have hl := (top1Load0_cases hβ).2.1 ⟨hlo, hhi⟩
  unfold deepseekMoEStep; dsimp only; rw [hl]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change (b + γ * (1 - 2 * (1 / 2)),
    w0 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then (w0 * 1 - 1) * 1 else 0) +
      (if 0 ≤ r0 + b + β * 1 then (w0 * (-1) - (-1)) * (-1) else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * 1 - (-1)) * 1 else 0) +
      (if 0 ≤ r0 + b + β * (-1) then (w0 * (-1) - 1) * (-1) else 0))),
    w1 - η * ((1 / 4 : ℝ) * (
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * 1 - 1) * 1) +
      (if 0 ≤ r0 + b + β * 1 then 0 else (w1 * (-1) - (-1)) * (-1)) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * 1 - (-1)) * 1) +
      (if 0 ≤ r0 + b + β * (-1) then 0 else (w1 * (-1) - 1) * (-1))))) = _
  simp only [if_pos h1, if_neg h2]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- **A50 Theorem 2a (DeepSeek-V3 Auxiliary-Loss-Free Bias Balancing Global Escape & Convergence)**:
For ALL `β > 0`, ALL bias step sizes `0 < γ ≤ 2 β` (exact sharp window width!), ALL expert LRs
`0 < η < 4`, and **ALL** initial states `(r₀, b₀, w₀, w₁) ∈ ℝ⁴` (zero initial exclusions!):
1. Escapes expert-0 or expert-1 collapse in finite time `T_esc` into the exact balanced `(2, 2)`
   window **`-β ≤ r₀ + b_{T_esc} < β`**;
2. Permanently freezes `b_t = b_{T_esc}` with balanced load `load₀ = 1/2` for ALL `t ≥ T_esc`;
3. Achieves exact global geometric convergence
   **`L_t = (1 - η / 2)^{2(t - T_esc)} L_{T_esc} → 0`**! -/
theorem deepseek_bias_bal_top1_moe_global_conv {r0 β γ η b0 w0 w1 : ℝ}
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ_le : γ ≤ 2 * β) (hη0 : 0 < η) (hη4 : η < 4) :
    ∃ Tesc : ℕ,
      let stT := (deepseekMoEStep r0 β γ η)^[Tesc] (b0, w0, w1)
      (-β ≤ r0 + stT.1 ∧ r0 + stT.1 < β) ∧
      (∀ t : ℕ,
        let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
        st.1 = stT.1 ∧ top1Load0 (r0 + st.1) β = 1 / 2 ∧
        top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2 =
          (1 - η / 2) ^ (2 * t) * top1MoeTaskLoss (r0 + stT.1) β stT.2.1 stT.2.2) ∧
      Tendsto (fun t =>
        let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
        top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2) atTop (nhds 0) := by
  have hfind : ∃ Tesc : ℕ,
      -β ≤ r0 + ((deepseekMoEStep r0 β γ η)^[Tesc] (b0, w0, w1)).1 ∧
      r0 + ((deepseekMoEStep r0 β γ η)^[Tesc] (b0, w0, w1)).1 < β := by
    by_cases hlo : -β ≤ r0 + b0
    · by_cases hhi : r0 + b0 < β
      · exact ⟨0, hlo, hhi⟩
      · push_neg at hhi
        have hstep_up : ∀ k : ℕ, (∀ j < k, β ≤ r0 + b0 - γ * (j : ℝ)) →
            ((deepseekMoEStep r0 β γ η)^[k] (b0, w0, w1)).1 = b0 - γ * (k : ℝ) := by
          intro k
          induction k with
          | zero => intro _; simp
          | succ m ih =>
              intro hall
              have hm := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
              rw [Function.iterate_succ_apply']
              rcases h : (deepseekMoEStep r0 β γ η)^[m] (b0, w0, w1) with ⟨bm, um0, um1⟩
              rw [h] at hm; dsimp only at hm
              have hge : β ≤ r0 + bm := by rw [hm]; linarith [hall m (Nat.lt_succ_self m)]
              rw [deepseekMoEStep_collapse0 hβ hge, hm]; dsimp only; push_cast; ring
        have hex_lt : ∃ k : ℕ, r0 + b0 - γ * (k : ℝ) < β := by
          refine ⟨Nat.ceil ((r0 + b0 - β) / γ) + 1, ?_⟩
          have h1 : (r0 + b0 - β) / γ ≤ (Nat.ceil ((r0 + b0 - β) / γ) : ℝ) := Nat.le_ceil _
          have h2 : r0 + b0 - β ≤ γ * (Nat.ceil ((r0 + b0 - β) / γ) : ℝ) := by
            have := (div_le_iff₀ hγ0).mp h1; linarith
          push_cast; linarith
        let k0 : ℕ := Nat.find hex_lt
        have hk0_lt : r0 + b0 - γ * (k0 : ℝ) < β := Nat.find_spec hex_lt
        have hk0_pos : 0 < k0 := by
          by_contra h0; have : k0 = 0 := by omega
          rw [this] at hk0_lt; simp at hk0_lt; linarith
        have hk0_prev : β ≤ r0 + b0 - γ * ((k0 - 1 : ℕ) : ℝ) := by
          by_contra hlt; push_neg at hlt
          exact Nat.find_min hex_lt (by omega : k0 - 1 < k0) hlt
        have hk0_ge_neg : -β ≤ r0 + b0 - γ * (k0 : ℝ) := by
          have : (k0 : ℝ) = ((k0 - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k0 = (k0 - 1) + 1 by omega)
          rw [this]; linarith
        have hb_k0 : ((deepseekMoEStep r0 β γ η)^[k0] (b0, w0, w1)).1 = b0 - γ * (k0 : ℝ) :=
          hstep_up k0 (fun j hj => by
            by_contra hlt; push_neg at hlt; exact Nat.find_min hex_lt hj hlt)
        exact ⟨k0, by rw [hb_k0]; linarith, by rw [hb_k0]; linarith⟩
    · push_neg at hlo
      have hstep_down : ∀ k : ℕ, (∀ j < k, r0 + b0 + γ * (j : ℝ) < -β) →
          ((deepseekMoEStep r0 β γ η)^[k] (b0, w0, w1)).1 = b0 + γ * (k : ℝ) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ m ih =>
            intro hall
            have hm := ih (fun j hj => hall j (Nat.lt_succ_of_lt hj))
            rw [Function.iterate_succ_apply']
            rcases h : (deepseekMoEStep r0 β γ η)^[m] (b0, w0, w1) with ⟨bm, um0, um1⟩
            rw [h] at hm; dsimp only at hm
            have hcol : r0 + bm < -β := by rw [hm]; linarith [hall m (Nat.lt_succ_self m)]
            rw [deepseekMoEStep_collapse1 hβ hcol, hm]; dsimp only; push_cast; ring
      have hex_ge : ∃ k : ℕ, -β ≤ r0 + b0 + γ * (k : ℝ) := by
        refine ⟨Nat.ceil ((-β - (r0 + b0)) / γ) + 1, ?_⟩
        have h1 : (-β - (r0 + b0)) / γ ≤ (Nat.ceil ((-β - (r0 + b0)) / γ) : ℝ) := Nat.le_ceil _
        have h2 : -β - (r0 + b0) ≤ γ * (Nat.ceil ((-β - (r0 + b0)) / γ) : ℝ) := by
          have := (div_le_iff₀ hγ0).mp h1; linarith
        push_cast; linarith
      let k0 : ℕ := Nat.find hex_ge
      have hk0_ge : -β ≤ r0 + b0 + γ * (k0 : ℝ) := Nat.find_spec hex_ge
      have hk0_pos : 0 < k0 := by
        by_contra h0; have : k0 = 0 := by omega
        rw [this] at hk0_ge; simp at hk0_ge; linarith
      have hk0_prev : r0 + b0 + γ * ((k0 - 1 : ℕ) : ℝ) < -β := by
        by_contra hge; push_neg at hge
        exact Nat.find_min hex_ge (by omega : k0 - 1 < k0) hge
      have hk0_lt_pos : r0 + b0 + γ * (k0 : ℝ) < β := by
        have : (k0 : ℝ) = ((k0 - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show k0 = (k0 - 1) + 1 by omega)
        rw [this]; linarith
      have hb_k0 : ((deepseekMoEStep r0 β γ η)^[k0] (b0, w0, w1)).1 = b0 + γ * (k0 : ℝ) :=
        hstep_down k0 (fun j hj => by
          by_contra hge; push_neg at hge; exact Nat.find_min hex_ge hj hge)
      exact ⟨k0, by rw [hb_k0]; linarith, by rw [hb_k0]; linarith⟩
  obtain ⟨Tesc, hloT, hhiT⟩ := hfind
  set stT := (deepseekMoEStep r0 β γ η)^[Tesc] (b0, w0, w1)
  have hloss_eq : ∀ u0 u1 : ℝ,
      top1MoeTaskLoss (r0 + stT.1) β u0 u1 = (1 / 4 : ℝ) * ((u0 - 1) ^ 2 + (u1 + 1) ^ 2) := by
    intro u0 u1
    have h1 : 0 ≤ r0 + stT.1 + β := by linarith
    have h2 : ¬ (0 ≤ r0 + stT.1 + -β) := by linarith
    unfold top1MoeTaskLoss top1MoePred
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY, h1, h2]; ring
  have hiter : ∀ t : ℕ,
      let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
      st.1 = stT.1 ∧
      st.2.1 - 1 = (1 - η / 2) ^ t * (stT.2.1 - 1) ∧
      st.2.2 + 1 = (1 - η / 2) ^ t * (stT.2.2 + 1) := by
    intro t
    induction t with
    | zero => simp [stT]
    | succ m ih =>
        rw [show Tesc + (m + 1) = (Tesc + m) + 1 by omega, Function.iterate_succ_apply']
        rcases h : (deepseekMoEStep r0 β γ η)^[Tesc + m] (b0, w0, w1) with ⟨bm, um0, um1⟩
        rw [h] at ih
        dsimp only at ih
        have hlo' : -β ≤ r0 + bm := by rw [ih.1]; exact hloT
        have hhi' : r0 + bm < β := by rw [ih.1]; exact hhiT
        rw [deepseekMoEStep_active hβ hlo' hhi']
        refine ⟨ih.1, ?_, ?_⟩
        · calc um0 - η * ((um0 - 1) / 2) - 1 = (1 - η / 2) * (um0 - 1) := by ring
            _ = (1 - η / 2) * ((1 - η / 2) ^ m * (stT.2.1 - 1)) := by rw [ih.2.1]
            _ = (1 - η / 2) ^ (m + 1) * (stT.2.1 - 1) := by rw [pow_succ]; ring
        · calc um1 - η * ((um1 + 1) / 2) + 1 = (1 - η / 2) * (um1 + 1) := by ring
            _ = (1 - η / 2) * ((1 - η / 2) ^ m * (stT.2.2 + 1)) := by rw [ih.2.2]
            _ = (1 - η / 2) ^ (m + 1) * (stT.2.2 + 1) := by rw [pow_succ]; ring
  have hdecay : ∀ t : ℕ,
      let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
      st.1 = stT.1 ∧ top1Load0 (r0 + st.1) β = 1 / 2 ∧
      top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2 =
        (1 - η / 2) ^ (2 * t) * top1MoeTaskLoss (r0 + stT.1) β stT.2.1 stT.2.2 := fun t => by
    have ht := hiter t
    refine ⟨ht.1, by rw [ht.1]; exact (top1Load0_cases hβ).2.1 ⟨hloT, hhiT⟩, ?_⟩
    rw [ht.1, hloss_eq, hloss_eq, ht.2.1, ht.2.2, mul_pow, mul_pow, ← pow_mul, mul_comm t 2]
    ring
  have htend : Tendsto (fun t =>
      let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
      top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2) atTop (nhds 0) := by
    have hrew : (fun t =>
        let st := (deepseekMoEStep r0 β γ η)^[Tesc + t] (b0, w0, w1)
        top1MoeTaskLoss (r0 + st.1) β st.2.1 st.2.2) =
        fun t => ((1 - η / 2) ^ 2) ^ t * top1MoeTaskLoss (r0 + stT.1) β stT.2.1 stT.2.2 := by
      ext t; rw [(hdecay t).2.2, ← pow_mul]
    rw [hrew]
    have hr_nn : 0 ≤ (1 - η / 2) ^ 2 := sq_nonneg _
    have hr_lt1 : (1 - η / 2) ^ 2 < 1 := by nlinarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).mul_const
      (top1MoeTaskLoss (r0 + stT.1) β stT.2.1 stT.2.2)
  exact ⟨Tesc, ⟨hloT, hhiT⟩, hdecay, htend⟩

/-- **A50 Theorem 2b (Sharp Bias-Rate Overshoot Ping-Pong Counterexample)**:
When `γ = 3 > 2 β = 2` (violating `γ ≤ 2 β`) at `β = 1, r₀ = 3/2, b₀ = 0`, for **ALL** `η, w₀, w₁ ∈ ℝ`,
the bias oscillates `b_t = 0 ↔ -3` (net score **`3/2 ↔ -3/2`**!), alternating strict expert-0 and
expert-1 collapse forever with **`top1MoeTaskLoss ≥ 1/2`** at every step `t : ℕ`! -/
theorem deepseek_bias_bal_overshoot_counterexample (η w0 w1 : ℝ) :
    ∀ t : ℕ,
      let st := (deepseekMoEStep (3 / 2) 1 3 η)^[t] (0, w0, w1)
      (st.1 = if Even t then 0 else -3) ∧
      1 / 2 ≤ top1MoeTaskLoss ((3 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2 := by
  have hcyc : ∀ t : ℕ,
      ((deepseekMoEStep (3 / 2) 1 3 η)^[t] (0, w0, w1)).1 = if Even t then 0 else -3 := by
    intro t
    induction t with
    | zero => simp
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases h : (deepseekMoEStep (3 / 2) 1 3 η)^[m] (0, w0, w1) with ⟨bm, um0, um1⟩
        rw [h] at ih
        by_cases hm : Even m
        · have hbm : bm = 0 := by simpa [hm] using ih
          rw [hbm, deepseekMoEStep_collapse0 one_pos (by norm_num : (1 : ℝ) ≤ 3 / 2 + 0)]
          have hno : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
          simp [hno]
        · have hbm : bm = -3 := by simpa [hm] using ih
          rw [hbm, deepseekMoEStep_collapse1 one_pos (by norm_num : (3 / 2 : ℝ) + (-3) < -1)]
          have hev : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
          simp [hev]
  intro t
  have hb := hcyc t
  refine ⟨hb, ?_⟩
  set st := (deepseekMoEStep (3 / 2) 1 3 η)^[t] (0, w0, w1)
  by_cases ht : Even t
  · have hbt : st.1 = 0 := by simpa [ht] using hb
    rw [hbt]
    unfold top1MoeTaskLoss top1MoePred
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY]
    norm_num; nlinarith [sq_nonneg st.2.1]
  · have hbt : st.1 = -3 := by simpa [ht] using hb
    rw [hbt]
    unfold top1MoeTaskLoss top1MoePred
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY]
    norm_num; nlinarith [sq_nonneg st.2.2]

/-! ### 3. Coupled Soft-Gate MoE Rich-Get-Richer Collapse & Specialization Emergence -/

/-- Soft-gate 2-expert MoE loss on uniform target `y = s` (`switchX` first coord). -/
noncomputable def softMoeUniformLoss (r0 w0 w1 : ℝ) : ℝ :=
  let p := A42MoESSM.selSigmoid r0
  (1 / 2 : ℝ) * (p * (w0 - 1) ^ 2 + (1 - p) * (w1 - 1) ^ 2)

/-- **A50 Theorem 3a (Soft-Gate Rich-Get-Richer Router Collapse)**:
On uniform target `y = s`, whenever expert 0 beats expert 1 (`(w₀ - 1)² < (w₁ - 1)²`),
the exact softmax-router bias derivative satisfies **`∂L/∂r₀ < 0` for ALL `r₀ : ℝ`**,
driving `r₀` monotonically upward toward complete collapse onto expert 0! -/
theorem softMoe_router_bias_collapse (r0 w0 w1 : ℝ)
    (hwin : (w0 - 1) ^ 2 < (w1 - 1) ^ 2) :
    let p := A42MoESSM.selSigmoid r0
    let dr := (1 / 2 : ℝ) * ((w0 - 1) ^ 2 - (w1 - 1) ^ 2) * (p * (1 - p))
    HasDerivAt (fun r => softMoeUniformLoss r w0 w1) dr r0 ∧ dr < 0 := by
  intro p dr
  obtain ⟨hp0, hp1⟩ := A42MoESSM.selSigmoid_bounds r0
  have hd : HasDerivAt (fun r => softMoeUniformLoss r w0 w1) dr r0 := by
    unfold softMoeUniformLoss
    have hs := A42MoESSM.hasDerivAt_selSigmoid r0
    refine (((hs.mul_const ((w0 - 1) ^ 2)).add
      ((hs.const_sub 1).mul_const ((w1 - 1) ^ 2))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    dsimp only [dr, p]; ring
  have hneg : dr < 0 := mul_neg_of_neg_of_pos (by linarith) (mul_pos hp0 (by linarith))
  exact ⟨hd, hneg⟩

/-- Soft-gate 2-expert MoE expected squared-error mixture loss on `switchX/switchY` (`y = s · c`). -/
noncomputable def softMoeSwitchLoss (r0 β w0 w1 : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∑ i : Fin 4,
    let p := A42MoESSM.selSigmoid (r0 + β * A42MoESSM.switchX i 1)
    p * (w0 * A42MoESSM.switchX i 0 - A42MoESSM.switchY i) ^ 2 +
    (1 - p) * (w1 * A42MoESSM.switchX i 0 - A42MoESSM.switchY i) ^ 2

/-- **A50 Theorem 3b (Coupled Soft-Gate MoE Specialization Emergence)**:
For unbiased router `r₀ = 0`, arbitrary slope `β : ℝ` (`p = σ(β)`), and antisymmetric experts
`w₀ = w, w₁ = -w`, proves ALL four exact coupled partial derivatives:
- `∂L/∂β = -2 w p (1 - p)` (`< 0` for `w > 0`, opening `β > 0` to route `c = +1 → expert 0`);
- `∂L/∂r₀ = 0` (symmetry preserves unbiased load!);
- `∂L/∂w₀ = (1/2) (w - (2 p - 1))` and `∂L/∂w₁ = -(1/2) (w - (2 p - 1))` (once `2 p - 1 > w`,
  experts accelerate symmetrically toward `(1, -1)`!). -/
theorem softMoe_coupled_specialization_derivs (β w : ℝ) :
    let p := A42MoESSM.selSigmoid β
    HasDerivAt (fun b => softMoeSwitchLoss 0 b w (-w)) (-2 * w * p * (1 - p)) β ∧
    HasDerivAt (fun r => softMoeSwitchLoss r β w (-w)) 0 0 ∧
    HasDerivAt (fun u => softMoeSwitchLoss 0 β u (-w)) ((1 / 2 : ℝ) * (w - (2 * p - 1))) w ∧
    HasDerivAt (fun v => softMoeSwitchLoss 0 β w v) (-(1 / 2 : ℝ) * (w - (2 * p - 1))) (-w) := by
  intro p
  have hsig_neg : ∀ x : ℝ, A42MoESSM.selSigmoid (-x) = 1 - A42MoESSM.selSigmoid x := fun x => by
    unfold A42MoESSM.selSigmoid
    have h1 : 0 < Real.exp x := Real.exp_pos x
    have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hmul : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    field_simp [(by linarith : 1 + Real.exp (-x) ≠ 0), (by linarith : 1 + Real.exp x ≠ 0)]
    linarith
  have hloss_simp : ∀ r b u v : ℝ,
      softMoeSwitchLoss r b u v =
        (1 / 4 : ℝ) * (A42MoESSM.selSigmoid (r + b) * (u - 1) ^ 2 +
          (1 - A42MoESSM.selSigmoid (r + b)) * (v - 1) ^ 2 +
          A42MoESSM.selSigmoid (r - b) * (u + 1) ^ 2 +
          (1 - A42MoESSM.selSigmoid (r - b)) * (v + 1) ^ 2) := fun r b u v => by
    unfold softMoeSwitchLoss
    simp [Fin.sum_univ_four, A42MoESSM.switchX, A42MoESSM.switchY]; ring
  have hdb : HasDerivAt (fun b => softMoeSwitchLoss 0 b w (-w)) (-2 * w * p * (1 - p)) β := by
    have hfn : (fun b => softMoeSwitchLoss 0 b w (-w)) =
        fun b => (1 / 2 : ℝ) * (w ^ 2 + 1) - w * (2 * A42MoESSM.selSigmoid b - 1) := by
      ext b; rw [hloss_simp, zero_add, zero_sub, hsig_neg]; ring
    rw [hfn]
    refine ((hasDerivAt_const β ((1 / 2 : ℝ) * (w ^ 2 + 1))).sub
      ((((A42MoESSM.hasDerivAt_selSigmoid β).const_mul 2).sub_const 1).const_mul w)).congr_deriv ?_
    dsimp only [p]; ring
  have hdr : HasDerivAt (fun r => softMoeSwitchLoss r β w (-w)) 0 0 := by
    have hfn : (fun r => softMoeSwitchLoss r β w (-w)) =
        fun r => (1 / 2 : ℝ) * (w ^ 2 + 1) - w * (A42MoESSM.selSigmoid (r + β) - A42MoESSM.selSigmoid (r - β)) := by
      ext r; rw [hloss_simp]; ring
    rw [hfn]
    have h1 := (A42MoESSM.hasDerivAt_selSigmoid (0 + β)).comp 0 ((hasDerivAt_id 0).add_const β)
    have h2 := (A42MoESSM.hasDerivAt_selSigmoid (0 - β)).comp 0 ((hasDerivAt_id 0).sub_const β)
    refine ((hasDerivAt_const 0 ((1 / 2 : ℝ) * (w ^ 2 + 1))).sub ((h1.sub h2).const_mul w)).congr_deriv ?_
    simp only [zero_add, zero_sub, hsig_neg]; ring
  have hdw0 : HasDerivAt (fun u => softMoeSwitchLoss 0 β u (-w))
      ((1 / 2 : ℝ) * (w - (2 * p - 1))) w := by
    have hfn : (fun u => softMoeSwitchLoss 0 β u (-w)) =
        fun u => (1 / 4 : ℝ) * (p * (u - 1) ^ 2 + (1 - p) * (-w - 1) ^ 2 +
          (1 - p) * (u + 1) ^ 2 + p * (-w + 1) ^ 2) := by
      ext u; rw [hloss_simp, zero_add, zero_sub, hsig_neg]; dsimp only [p]; ring
    rw [hfn]
    have hd1 := (((hasDerivAt_id w).sub_const 1).pow 2).const_mul p
    have hd2 := (((hasDerivAt_id w).add_const 1).pow 2).const_mul (1 - p)
    refine (((hd1.add_const _).add hd2).add_const _ |>.const_mul (1 / 4 : ℝ)).congr_deriv ?_
    dsimp only [id]; norm_num; ring
  have hdw1 : HasDerivAt (fun v => softMoeSwitchLoss 0 β w v)
      (-(1 / 2 : ℝ) * (w - (2 * p - 1))) (-w) := by
    have hfn : (fun v => softMoeSwitchLoss 0 β w v) =
        fun v => (1 / 4 : ℝ) * (p * (w - 1) ^ 2 + (1 - p) * (v - 1) ^ 2 +
          (1 - p) * (w + 1) ^ 2 + p * (v + 1) ^ 2) := by
      ext v; rw [hloss_simp, zero_add, zero_sub, hsig_neg]; dsimp only [p]; ring
    rw [hfn]
    have hd1 := (((hasDerivAt_id (-w)).sub_const 1).pow 2).const_mul (1 - p)
    have hd2 := (((hasDerivAt_id (-w)).add_const 1).pow 2).const_mul p
    refine ((((hd1.const_add (p * (w - 1) ^ 2)).add_const ((1 - p) * (w + 1) ^ 2)).add hd2).const_mul (1 / 4 : ℝ)).congr_deriv ?_
    dsimp only [id]; norm_num; ring
  exact ⟨hdb, hdr, hdw0, hdw1⟩

/-! ### 4. Concrete Quantitative Witness -/

/-- **A50 Comprehensive Witness**:
1. `T = 35, η = 1/8`: from exact unit init `(0, 1, 1)`, Phase-0 shrinks `w²` below `8 (5/8)^36`
   while maintaining `α ≤ 9/20`, then holds `jointSelLoss ≥ 1/3` unbroken for ALL
   `t ≤ t₀ + 10000000` (over `10^7` steps!).
2. DeepSeek-V3 bias balancing at `β = 1, γ = 1/2, r₀ = 5/2, b₀ = 0, η = 1`: escapes expert-0
   collapse into `-1 ≤ 5/2 + b_T < 1`, freezes `load₀ = 1/2`, and converges `L_t → 0` —
   contrasted against overshoot `γ = 3` (`L_t ≥ 1/2` forever!).
3. Soft-gate MoE rich-get-richer collapse (`∂L/∂r₀ < 0` at `w₀ = 1/2, w₁ = 0`) and coupled
   specialization (`β = 0, w = 1/2 ⇒ ∂L/∂β = -1/4 < 0, ∂L/∂r₀ = 0`). -/
theorem a50_selssm_phase0_and_moe_witness :
    (∃ t₀ : ℕ, ∀ t : ℕ, t ≤ t₀ + 10000000 →
      let s := (jointSelStep 35 (1 / 8))^[t] (0, 1, 1)
      1 / 3 ≤ jointSelLoss 35 s.1 s.2.1 s.2.2) ∧
    (∃ Tesc : ℕ,
      let stT := (deepseekMoEStep (5 / 2) 1 (1 / 2) 1)^[Tesc] (0, 0, 0)
      (-1 ≤ (5 / 2 : ℝ) + stT.1 ∧ (5 / 2 : ℝ) + stT.1 < 1) ∧
      Tendsto (fun t =>
        let st := (deepseekMoEStep (5 / 2) 1 (1 / 2) 1)^[Tesc + t] (0, 0, 0)
        top1MoeTaskLoss ((5 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2) atTop (nhds 0)) ∧
    (∀ t : ℕ,
      let st := (deepseekMoEStep (3 / 2) 1 3 1)^[t] (0, 0, 0)
      1 / 2 ≤ top1MoeTaskLoss ((3 / 2 : ℝ) + st.1) 1 st.2.1 st.2.2) ∧
    (HasDerivAt (fun r => softMoeUniformLoss r (1 / 2) 0) (-3 / 32) 0) ∧
    (HasDerivAt (fun b => softMoeSwitchLoss 0 b (1 / 2) (-1 / 2)) (-1 / 4) 0 ∧
     HasDerivAt (fun r => softMoeSwitchLoss r 0 (1 / 2) (-1 / 2)) 0 0) := by
  have hs0 : A42MoESSM.selSigmoid 0 = 1 / 2 := by unfold A42MoESSM.selSigmoid; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t₀, _, _, _, _, hfloor⟩ :=
      jointSel_from_unit_init_full_plateau (T := 35) (by norm_num) (η := 1 / 8) (by norm_num) (by norm_num)
    refine ⟨t₀, fun t ht => hfloor t ?_⟩
    rcases le_or_gt t t₀ with hle | hgt
    · exact Or.inl hle
    · right
      have hsub : ((t - t₀ : ℕ) : ℝ) ≤ 10000000 := by exact_mod_cast (by omega : t - t₀ ≤ 10000000)
      have hM : (1 / 8 : ℝ) * 10000000 * (200 * ((35 : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * 35 + 2)) ≤ 1 / 20 := by
        norm_num
      nlinarith [show (0 : ℝ) ≤ 200 * ((35 : ℝ) + 1) * (5 / 8 : ℝ) ^ (2 * 35 + 2) by positivity]
  · obtain ⟨Tesc, hwin, _, htend⟩ :=
      deepseek_bias_bal_top1_moe_global_conv (r0 := 5 / 2) (β := 1) (γ := 1 / 2) (η := 1)
        (b0 := 0) (w0 := 0) (w1 := 0) one_pos (by norm_num) (by norm_num) one_pos (by norm_num)
    exact ⟨Tesc, hwin, htend⟩
  · intro t; exact (deepseek_bias_bal_overshoot_counterexample 1 0 0 t).2
  · have h := (softMoe_router_bias_collapse 0 (1 / 2) 0 (by norm_num)).1
    exact h.congr_deriv (by rw [hs0]; norm_num)
  · have h := softMoe_coupled_specialization_derivs 0 (1 / 2)
    have hneg : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
    refine ⟨?_, ?_⟩
    · rw [← hneg]; exact h.1.congr_deriv (by rw [hs0]; norm_num)
    · rw [← hneg]; exact h.2.1

end TheoryLab.NNSubRiemannian.A50SelSSMAndMoE
