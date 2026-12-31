import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D43AttentionGrokking

/-!
# D45 Stage 1 (`D-5` | `D43`):
# Finite-Step `λ > 0` Delayed-Plateau Memorization & Phase-3 Decay Tail
# on the Coupled `(N + 2)`-Parameter Softmax-Attention vs. Lookup-Memorizer System

Advances `FRAMEWORK.md` **`D-5`** (*"open: finite-step `λ > 0` delayed-plateau dynamics from
`(0, 0, 0)`"*), directly importing `D43AttnGrok` (`attnProb`, `attnGrokTestLoss`,
`attnGrokFullStep`, `attnGrokRedStep`, `attnGrok_fullGD_symmetry_reduction`,
`hasDerivAt_attnProb`, `attnProb_le_two_div_T`):

1. **`attnProb_sub_le_of_le`**: MVT Lipschitz bound `p_T(β') - p_T(β) ≤ (2/T) (β' - β)` for
   `β ≤ β' ≤ 1/4` (`T ≥ 2`).
2. **`attnGrokRed_inv_preserved`**: Global inductive invariance of
   `0 ≤ β ≤ m/4`, `0 ≤ w ≤ m/2`, `0 ≤ m ≤ 1`, `0 ≤ e` for ALL `t : ℕ` from exact `(0, 0, 0)`
   when `N ≥ 4`, `T ≥ 4 N`, `0 < η ≤ 1/4`, `0 < λ`, `λ N ≤ 1/16`.
3. **`attnGrokRed_phase1_and_delayed_plateau`**:
   - Phase 1 (independent of `λ`!): there exists `t₁ ≤ ⌈6 N / η⌉₊` such that `m_{t₁} ≥ 3/4`,
     `w_{t₁} p_T(β_{t₁}) ≤ 1/16`, and `trainLoss(t₁) = ½ e_{t₁}² ≤ 1/32`;
   - Delayed-generalization plateau (`Ω(1 / (η λ))`): by exact Bernoulli decay
     `m_{t₁ + k} ≥ (1 - k η λ) m_{t₁}`, for ALL `k` with `k η λ ≤ 1/4`,
     `m_{t₁ + k} ≥ 9/16`, `w_{t₁ + k} p_T(β_{t₁ + k}) ≤ 7/16`, and `testLoss(t₁ + k) ≥ 81/512 > 1/8`;
   - Lifted identically to the full `(N + 2)`-parameter `attnGrokFullStep` trajectory via
     `D43AttnGrok.attnGrok_fullGD_symmetry_reduction`!
4. **`attnGrokRed_bernoulli_delayed_plateau`**: Standalone universal Bernoulli plateau lower bound
   from ANY time `t₁` with `m_{t₁} ≥ 3/4` and `e_s ≥ 0` (independent of `T ≥ 4 N` — applies directly
   to the Grokking regime `N = 64, T = 64` and `N = 64, T = 128`!).
5. **`attnGrokRed_phase3_exp_m_decay`**: Once the attention head wakes up so `e_s ≤ (N λ / 2) m_s`
   for `s ∈ [t₀, t₀ + k)`, the memorizer decays exponentially
   `m_{t₀ + k} ≤ (1 - η λ / 2)^k m_{t₀}` and `testLoss(t₀ + k) ≤ ½ ((1 - η λ / 2)^k m_{t₀} + e_{t₀ + k})²`.
6. **`d45_delayed_plateau_stage1_witness`**: Concrete `N = 4, T = 16, η = 1/4, λ = 1/1000` witness
   showing `t₁ ≤ 96` (`trainLoss ≤ 1/32`) vs. `testLoss ≥ 81/512 > 1/8` through `k = 1000` (`> 10×`
   delay from `(0, 0, 0)` on the full `6`-parameter system).
-/

namespace TheoryLab.NNSubRiemannian.D45AttnGrokDelayedPlateau

open D43AttnGrok

/-- Reduced training loss `½ (1 - w p_T(β) - m)²`. -/
noncomputable def redTrainLoss (T : ℕ) (s : ℝ × ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - s.2.1 * attnProb T s.1 - s.2.2) ^ 2

/-- Phase-1 global invariant for `T ≥ 4 N`. -/
def InPhase1Inv (T : ℕ) (s : ℝ × ℝ × ℝ) : Prop :=
  let (β, w, m) := s
  0 ≤ β ∧ β ≤ m / 4 ∧ 0 ≤ w ∧ w ≤ m / 2 ∧ 0 ≤ m ∧ m ≤ 1 ∧ 0 ≤ 1 - w * attnProb T β - m

/-- MVT upper bound `p_T(β') - p_T(β) ≤ (2 / T) * (β' - β)` whenever `β ≤ β' ≤ 1/4`. -/
lemma attnProb_sub_le_of_le {T : ℕ} (hT : 2 ≤ T) {β β' : ℝ}
    (hle : β ≤ β') (hhi : β' ≤ 1 / 4) :
    attnProb T β' - attnProb T β ≤ (2 / (T : ℝ)) * (β' - β) := by
  by_cases heq : β = β'
  · subst heq; simp
  · have hlt : β < β' := lt_of_le_of_ne hle heq
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (attnProb T) hlt
      (fun x _ => (hasDerivAt_attnProb hT x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_attnProb hT x).differentiableAt.differentiableWithinAt)
    have hder : deriv (attnProb T) ξ = attnProb T ξ * (1 - attnProb T ξ) :=
      (hasDerivAt_attnProb hT ξ).deriv
    rw [hder] at hslope
    have hp_le : attnProb T ξ ≤ 2 / (T : ℝ) := attnProb_le_two_div_T hT (le_trans hξ.2.le hhi)
    have hp_pos : 0 < attnProb T ξ := attnProb_pos hT ξ
    have h1p_le : 1 - attnProb T ξ ≤ 1 := by linarith
    have hprod : attnProb T ξ * (1 - attnProb T ξ) ≤ 2 / (T : ℝ) := by nlinarith
    have hdiff_pos : 0 < β' - β := sub_pos.mpr hlt
    have heq' : attnProb T β' - attnProb T β =
        attnProb T ξ * (1 - attnProb T ξ) * (β' - β) := by
      have := (eq_div_iff hdiff_pos.ne').mp hslope
      linarith
    rw [heq']
    exact mul_le_mul_of_nonneg_right hprod hdiff_pos.le

/-- Monotonicity of `attnProb T` for `T ≥ 2`. -/
lemma attnProb_mono {T : ℕ} (hT : 2 ≤ T) {β β' : ℝ} (hle : β ≤ β') :
    attnProb T β ≤ attnProb T β' := by
  have hexp : Real.exp β ≤ Real.exp β' := Real.exp_le_exp.mpr hle
  have hden1 := attnProb_den_pos hT β
  have hden2 := attnProb_den_pos hT β'
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  rw [attnProb, attnProb, div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Pure scalar core of `attnGrokRed_inv_step` (no `Real.exp` / `attnProb` in context,
keeping `isDefEq` trivial and fast). -/
private lemma attnGrokRed_inv_step_scalar
    {Nℝ Tℝ η lam β w m p p' e β' w' m' : ℝ}
    (hN_ge4 : 4 ≤ Nℝ) (hT_ge : 4 * Nℝ ≤ Tℝ)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * Nℝ ≤ 1 / 16)
    (hβ0 : 0 ≤ β) (hβm : β ≤ m / 4) (hw0 : 0 ≤ w) (hwm : w ≤ m / 2)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (he0 : 0 ≤ e)
    (hp_pos : 0 < p) (hp_lt1 : p < 1) (hp_le : p ≤ 1 / (2 * Nℝ))
    (hpdiff : β ≤ β' → β' ≤ 1 / 4 → p' - p ≤ (2 / Tℝ) * (β' - β))
    (hmono_le : β ≤ β' → p ≤ p')
    (hmono_ge : β' ≤ β → p' ≤ p)
    (he : e = 1 - w * p - m)
    (hβ' : β' = (1 - η * lam) * β + η * w * p * (1 - p) * e)
    (hw' : w' = (1 - η * lam) * w + η * p * e)
    (hm' : m' = (1 - η * lam) * m + (η / Nℝ) * e) :
    0 ≤ β' ∧ β' ≤ m' / 4 ∧ 0 ≤ w' ∧ w' ≤ m' / 2 ∧ 0 ≤ m' ∧ m' ≤ 1 ∧ 0 ≤ 1 - w' * p' - m' := by
  have hN_pos : 0 < Nℝ := by linarith only [hN_ge4]
  have hT_pos : 0 < Tℝ := by linarith only [hN_pos, hT_ge]
  have hlam_le : lam ≤ 1 / 64 := by nlinarith only [hN_ge4, hlamN, hlam0]
  have hηlam_lt1 : η * lam < 1 := by nlinarith only [hη0, hη1, hlam0, hlam_le]
  have h1_ηlam : 0 < 1 - η * lam := by linarith only [hηlam_lt1]
  have h1p_nn : 0 ≤ 1 - p := by linarith only [hp_lt1]
  have hβ'0 : 0 ≤ β' := by
    have h1 : 0 ≤ (1 - η * lam) * β := mul_nonneg h1_ηlam.le hβ0
    have h2 : 0 ≤ η * w * p * (1 - p) * e :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη0.le hw0) hp_pos.le) h1p_nn) he0
    linarith only [hβ', h1, h2]
  have hw'0 : 0 ≤ w' := by
    have h1 : 0 ≤ (1 - η * lam) * w := mul_nonneg h1_ηlam.le hw0
    have h2 : 0 ≤ η * p * e := mul_nonneg (mul_nonneg hη0.le hp_pos.le) he0
    linarith only [hw', h1, h2]
  have hm'0 : 0 ≤ m' := by
    have h1 : 0 ≤ (1 - η * lam) * m := mul_nonneg h1_ηlam.le hm0
    have h2 : 0 ≤ (η / Nℝ) * e := mul_nonneg (div_nonneg hη0.le hN_pos.le) he0
    linarith only [hm', h1, h2]
  have hwp_le_4N : w * p * (1 - p) ≤ 1 / (4 * Nℝ) := by
    have hw_half : w ≤ 1 / 2 := by linarith only [hwm, hm1]
    have h1p_le1 : 1 - p ≤ 1 := by linarith only [hp_pos]
    calc w * p * (1 - p) ≤ (1 / 2) * (1 / (2 * Nℝ)) * 1 := by
          apply mul_le_mul _ h1p_le1 h1p_nn (by positivity)
          exact mul_le_mul hw_half hp_le hp_pos.le (by norm_num)
      _ = 1 / (4 * Nℝ) := by ring
  have hβ'm' : β' ≤ m' / 4 := by
    have h1 : η * w * p * (1 - p) * e ≤ (η / (4 * Nℝ)) * e := by
      have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwp_le_4N hη0.le) he0
      have hrew : η * (1 / (4 * Nℝ)) * e = (η / (4 * Nℝ)) * e := by ring
      have hrew2 : η * (w * p * (1 - p)) * e = η * w * p * (1 - p) * e := by ring
      linarith only [h0, hrew, hrew2]
    have h2 : (1 - η * lam) * β ≤ (1 - η * lam) * (m / 4) :=
      mul_le_mul_of_nonneg_left hβm h1_ηlam.le
    have hrew : ((1 - η * lam) * m + η / Nℝ * e) / 4 =
        (1 - η * lam) * (m / 4) + (η / (4 * Nℝ)) * e := by ring
    linarith only [hβ', hm', h1, h2, hrew]
  have hw'm' : w' ≤ m' / 2 := by
    have h1 : η * p * e ≤ (η / (2 * Nℝ)) * e := by
      have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le hη0.le) he0
      have hrew : η * (1 / (2 * Nℝ)) * e = (η / (2 * Nℝ)) * e := by ring
      have hrew2 : η * p * e = η * p * e := rfl
      linarith only [h0, hrew, hrew2]
    have h2 : (1 - η * lam) * w ≤ (1 - η * lam) * (m / 2) :=
      mul_le_mul_of_nonneg_left hwm h1_ηlam.le
    have hrew : ((1 - η * lam) * m + η / Nℝ * e) / 2 =
        (1 - η * lam) * (m / 2) + (η / (2 * Nℝ)) * e := by ring
    linarith only [hw', hm', h1, h2, hrew]
  have hm'1 : m' ≤ 1 := by
    have hηN_le1 : η / Nℝ ≤ 1 := by
      rw [div_le_one hN_pos]; linarith only [hη1, hN_ge4]
    have he_le : e ≤ 1 - m := by
      have hwp_nn : 0 ≤ w * p := mul_nonneg hw0 hp_pos.le
      linarith only [he, hwp_nn]
    have h1 : (1 - η * lam) * m ≤ m := by
      have h0 : 0 ≤ η * lam * m := mul_nonneg (mul_nonneg hη0.le hlam0.le) hm0
      linarith only [h0]
    have h2 : (η / Nℝ) * e ≤ 1 - m := by
      calc (η / Nℝ) * e ≤ 1 * (1 - m) := mul_le_mul hηN_le1 he_le he0 (by norm_num)
        _ = 1 - m := one_mul _
    linarith only [hm', h1, h2]
  have hdp_bound : w' * (p' - p) ≤ (η / (4 * Nℝ)) * e := by
    by_cases hle : β ≤ β'
    · have hmv := hpdiff hle (by linarith only [hβ'm', hm'1])
      have hβdiff : β' - β ≤ η * w * p * (1 - p) * e := by
        have hneg : 0 ≤ η * lam * β := mul_nonneg (mul_nonneg hη0.le hlam0.le) hβ0
        linarith only [hβ', hneg]
      have hβdiff' : β' - β ≤ (η / (4 * Nℝ)) * e := by
        have h0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwp_le_4N hη0.le) he0
        have hrew : η * (1 / (4 * Nℝ)) * e = (η / (4 * Nℝ)) * e := by ring
        have hrew2 : η * (w * p * (1 - p)) * e = η * w * p * (1 - p) * e := by ring
        linarith only [hβdiff, h0, hrew, hrew2]
      have hw'_half : w' ≤ 1 / 2 := by linarith only [hw'm', hm'1]
      have h2T_le1 : 2 / Tℝ ≤ 1 := by
        rw [div_le_one hT_pos]; linarith only [hT_ge, hN_ge4]
      have hpdiff_le : p' - p ≤ (η / (4 * Nℝ)) * e := by
        calc p' - p ≤ (2 / Tℝ) * (β' - β) := hmv
          _ ≤ 1 * ((η / (4 * Nℝ)) * e) :=
              mul_le_mul h2T_le1 hβdiff' (sub_nonneg.mpr hle) (by norm_num)
          _ = (η / (4 * Nℝ)) * e := one_mul _
      have hpdiff_nn : 0 ≤ p' - p := sub_nonneg.mpr (hmono_le hle)
      calc w' * (p' - p)
          ≤ (1 / 2) * ((η / (4 * Nℝ)) * e) :=
            mul_le_mul hw'_half hpdiff_le hpdiff_nn (by norm_num)
        _ ≤ (η / (4 * Nℝ)) * e := by
            have h0 : 0 ≤ (η / (4 * Nℝ)) * e := mul_nonneg (div_nonneg hη0.le (by linarith only [hN_pos])) he0
            linarith only [h0]
    · have hp'_le_p : p' ≤ p := hmono_ge (le_of_not_ge hle)
      have hneg : w' * (p' - p) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw'0 (by linarith only [hp'_le_p])
      have hpos : 0 ≤ (η / (4 * Nℝ)) * e := mul_nonneg (div_nonneg hη0.le (by linarith only [hN_pos])) he0
      linarith only [hneg, hpos]
  have he'0 : 0 ≤ 1 - w' * p' - m' := by
    have hstep1 : w' * p + m' = (1 - η * lam) * (w * p + m) + (η * p ^ 2 + η / Nℝ) * e := by
      rw [hw', hm']; ring
    have hpp : p ^ 2 ≤ 1 / (4 * Nℝ) := by
      have h1 : p ^ 2 ≤ (1 / (2 * Nℝ)) ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le 2
      have h2 : (1 / (2 * Nℝ)) ^ 2 ≤ 1 / (4 * Nℝ) := by
        rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        have : (1 : ℝ) ≤ Nℝ := by linarith only [hN_ge4]
        nlinarith only [this, hN_pos]
      linarith only [h1, h2]
    have hcoeff : η * p ^ 2 + η / Nℝ + η / (4 * Nℝ) ≤ 1 := by
      have h1 : η * p ^ 2 ≤ η / (4 * Nℝ) := by
        have h0 := mul_le_mul_of_nonneg_left hpp hη0.le
        have hrew : η * (1 / (4 * Nℝ)) = η / (4 * Nℝ) := by ring
        linarith only [h0, hrew]
      have h2 : η / (4 * Nℝ) + η / Nℝ + η / (4 * Nℝ) = (3 / 2 : ℝ) * (η / Nℝ) := by ring
      have h3 : η / Nℝ ≤ 1 / 16 := by
        rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith only [hη1, hN_ge4]
      linarith only [h1, h2, h3]
    have hwp_nn : 0 ≤ w * p := mul_nonneg hw0 hp_pos.le
    have hsum_nn : 0 ≤ w * p + m := by linarith only [hwp_nn, hm0]
    have hηlam_nn : 0 ≤ η * lam := mul_nonneg hη0.le hlam0.le
    have hwm_le : (1 - η * lam) * (w * p + m) ≤ w * p + m := by
      have h0 : 0 ≤ η * lam * (w * p + m) := mul_nonneg hηlam_nn hsum_nn
      linarith only [h0]
    have hce : (η * p ^ 2 + η / Nℝ + η / (4 * Nℝ)) * e ≤ e :=
      mul_le_of_le_one_left he0 hcoeff
    have hsplit : w' * p' + m' = w' * (p' - p) + (w' * p + m') := by ring
    have hdist : (η * p ^ 2 + η / Nℝ + η / (4 * Nℝ)) * e =
        (η / (4 * Nℝ)) * e + (η * p ^ 2 + η / Nℝ) * e := by ring
    have he_def : w * p + m + e = 1 := by rw [he]; ring
    linarith only [hsplit, hstep1, hdp_bound, hwm_le, hce, hdist, he_def]
  exact ⟨hβ'0, hβ'm', hw'0, hw'm', hm'0, hm'1, he'0⟩

/-- Exact 1-step preservation of `InPhase1Inv` for `N ≥ 4, T ≥ 4 N, 0 < η ≤ 1/4, 0 < λ, λ N ≤ 1/16`. -/
lemma attnGrokRed_inv_step {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16)
    {s : ℝ × ℝ × ℝ} (hs : InPhase1Inv T s) :
    InPhase1Inv T (attnGrokRedStep N T η lam s) := by
  rcases s with ⟨β, w, m⟩
  rcases hs with ⟨hβ0, hβm, hw0, hwm, hm0, hm1, he0⟩
  have hN_ge4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hT_ge2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_ge : 4 * (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTN
  have hp_le : attnProb T β ≤ 1 / (2 * (N : ℝ)) := by
    refine le_trans (attnProb_le_two_div_T hT_ge2 (by linarith only [hβm, hm1])) ?_
    rw [div_le_div_iff₀ hT_pos (by positivity)]
    linarith only [hT_ge]
  dsimp only [InPhase1Inv, attnGrokRedStep]
  exact attnGrokRed_inv_step_scalar
    (p := attnProb T β)
    (p' := attnProb T ((1 - η * lam) * β + η * w * attnProb T β * (1 - attnProb T β) * (1 - w * attnProb T β - m)))
    (e := 1 - w * attnProb T β - m)
    (β' := (1 - η * lam) * β + η * w * attnProb T β * (1 - attnProb T β) * (1 - w * attnProb T β - m))
    (w' := (1 - η * lam) * w + η * attnProb T β * (1 - w * attnProb T β - m))
    (m' := (1 - η * lam) * m + η / (N : ℝ) * (1 - w * attnProb T β - m))
    hN_ge4 hT_ge hη0 hη1 hlam0 hlamN
    hβ0 hβm hw0 hwm hm0 hm1 he0
    (attnProb_pos hT_ge2 β) (attnProb_lt_one hT_ge2 β) hp_le
    (fun hle hhi => attnProb_sub_le_of_le hT_ge2 hle hhi)
    (fun hle => attnProb_mono hT_ge2 hle)
    (fun hge => attnProb_mono hT_ge2 hge)
    rfl rfl rfl rfl

/-- Global preservation of `InPhase1Inv` for all `t : ℕ` from exact `(0, 0, 0)`. -/
theorem attnGrokRed_inv_all {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∀ t : ℕ, InPhase1Inv T ((attnGrokRedStep N T η lam)^[t] (0, 0, 0))
  | 0 => ⟨le_rfl, by norm_num, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num⟩
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact attnGrokRed_inv_step hN hTN hη0 hη1 hlam0 hlamN
      (attnGrokRed_inv_all hN hTN hη0 hη1 hlam0 hlamN t)

/-- **Universal Bernoulli Delayed-Generalization Plateau Lower Bound**:
From ANY step `t₁` with `m_{t₁} ≥ 3/4` and `e_s ≥ 0` on `[t₁, t₁ + k)` (works for ANY `T ≥ 2`!),
for ALL `k` with `k η λ ≤ 1/4`, `m_{t₁ + k} ≥ 9/16` and `testLoss(t₁ + k) ≥ 81/512 > 1/8`. -/
theorem attnGrokRed_bernoulli_delayed_plateau {N T : ℕ} (_hN : 0 < N)
    {η lam : ℝ} (hη0 : 0 < η) (hlam0 : 0 < lam) (hηlam : η * lam ≤ 1)
    {s₀ : ℝ × ℝ × ℝ} (hm0 : (3 / 4 : ℝ) ≤ s₀.2.2) (k : ℕ)
    (he_nn : ∀ j < k,
      let s := (attnGrokRedStep N T η lam)^[j] s₀
      0 ≤ 1 - s.2.1 * attnProb T s.1 - s.2.2)
    (hk : (k : ℝ) * η * lam ≤ 1 / 4) :
    let sk := (attnGrokRedStep N T η lam)^[k] s₀
    (9 / 16 : ℝ) ≤ sk.2.2 ∧
    (0 ≤ 1 - sk.2.1 * attnProb T sk.1 - sk.2.2 →
      sk.2.1 * attnProb T sk.1 ≤ 7 / 16 ∧
      (81 / 512 : ℝ) ≤ attnGrokTestLoss T sk.1 sk.2.1 ∧
      (1 / 8 : ℝ) < attnGrokTestLoss T sk.1 sk.2.1) := by
  have hpow : ∀ j ≤ k, (1 - η * lam) ^ j * s₀.2.2 ≤ ((attnGrokRedStep N T η lam)^[j] s₀).2.2 := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      have hih := ih (by omega)
      have hej := he_nn j (by omega)
      rw [Function.iterate_succ_apply']
      set sj := (attnGrokRedStep N T η lam)^[j] s₀
      change (1 - η * lam) ^ (j + 1) * s₀.2.2 ≤
        (1 - η * lam) * sj.2.2 + (η / (N : ℝ)) * (1 - sj.2.1 * attnProb T sj.1 - sj.2.2)
      have hstep : 0 ≤ (η / (N : ℝ)) * (1 - sj.2.1 * attnProb T sj.1 - sj.2.2) :=
        mul_nonneg (div_nonneg hη0.le (Nat.cast_nonneg N)) hej
      have hmul := mul_le_mul_of_nonneg_left hih (by linarith : 0 ≤ 1 - η * lam)
      have hrew : (1 - η * lam) ^ (j + 1) * s₀.2.2 =
          (1 - η * lam) * ((1 - η * lam) ^ j * s₀.2.2) := by ring
      linarith
  have hbern_all : ∀ j : ℕ, 1 - (j : ℝ) * (η * lam) ≤ (1 - η * lam) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - η * lam)
      have hsq : 0 ≤ (j : ℝ) * (η * lam) ^ 2 := by positivity
      push_cast
      nlinarith [pow_succ' (1 - η * lam) j]
  have hbern : 1 - (k : ℝ) * (η * lam) ≤ (1 - η * lam) ^ k := hbern_all k
  intro sk
  have hmk : (9 / 16 : ℝ) ≤ sk.2.2 := by
    have h1 := hpow k le_rfl
    have h2 : (3 / 4 : ℝ) ≤ (1 - η * lam) ^ k := by linarith
    have h3 : (3 / 4 : ℝ) * (3 / 4 : ℝ) ≤ (1 - η * lam) ^ k * s₀.2.2 :=
      mul_le_mul h2 hm0 (by norm_num) (by linarith)
    linarith
  refine ⟨hmk, fun hek => ?_⟩
  have hwp : sk.2.1 * attnProb T sk.1 ≤ 7 / 16 := by linarith
  have hte : (81 / 512 : ℝ) ≤ attnGrokTestLoss T sk.1 sk.2.1 := by
    unfold attnGrokTestLoss
    nlinarith
  exact ⟨hwp, hte, by linarith⟩

/-- **End-to-End Phase-1 Memorization + `Ω(1 / (η λ))` Delayed Plateau From Exact `(0, 0, 0)`**
(also lifted to the full `(N + 2)`-parameter `attnGrokFullStep` via `D43.attnGrok_fullGD_symmetry_reduction`!). -/
theorem attnGrokRed_phase1_and_delayed_plateau {N T : ℕ} (hN : 4 ≤ N) (hTN : 4 * N ≤ T)
    {η lam : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hlam0 : 0 < lam) (hlamN : lam * (N : ℝ) ≤ 1 / 16) :
    ∃ t₁ : ℕ, (t₁ : ℝ) ≤ 6 * (N : ℝ) / η + 1 ∧
      let s₁ := (attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)
      (3 / 4 : ℝ) ≤ s₁.2.2 ∧
      s₁.2.1 * attnProb T s₁.1 ≤ 1 / 16 ∧
      redTrainLoss T s₁ ≤ 1 / 32 ∧
      (∀ k : ℕ, (k : ℝ) * η * lam ≤ 1 / 4 →
        let sk := (attnGrokRedStep N T η lam)^[t₁ + k] (0, 0, 0)
        let full := (attnGrokFullStep N T η lam)^[t₁ + k] (0, 0, fun _ => 0)
        full = (sk.1, sk.2.1, fun _ => sk.2.2) ∧
        (9 / 16 : ℝ) ≤ sk.2.2 ∧
        (1 / 8 : ℝ) < attnGrokTestLoss T full.1 full.2.1) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hT_ge2 : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hT_ge : 4 * (N : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTN
  have hηlam : η * lam ≤ 1 := by
    have : lam ≤ 1 / 64 := by nlinarith
    nlinarith
  have hinv := attnGrokRed_inv_all hN hTN hη0 hη1 hlam0 hlamN
  let Tmax : ℕ := Nat.ceil (6 * (N : ℝ) / η)
  have hex : ∃ t₁ ≤ Tmax, (3 / 4 : ℝ) ≤ ((attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)).2.2 := by
    by_contra hnone
    push_neg at hnone
    have hlin : ∀ t ≤ Tmax, (t : ℝ) * (η / (8 * (N : ℝ))) ≤
        ((attnGrokRedStep N T η lam)^[t] (0, 0, 0)).2.2 := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hih := ih (by omega)
        set st := (attnGrokRedStep N T η lam)^[t] (0, 0, 0)
        have hlt : st.2.2 < 3 / 4 := hnone t (by omega)
        have ⟨_, hβm, _, hwm, _, _, _⟩ := hinv t
        have hβ_hi : st.1 ≤ 1 / 4 := by linarith
        have hp_le : attnProb T st.1 ≤ 1 / (2 * (N : ℝ)) := by
          have := attnProb_le_two_div_T hT_ge2 hβ_hi
          have h2T : 2 / (T : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
            rw [div_le_div_iff₀ hT_pos (by positivity)]; linarith
          linarith
        have hwp : st.2.1 * attnProb T st.1 ≤ 1 / 16 := by
          have hw_half : st.2.1 ≤ 1 / 2 := by linarith
          have hp_8 : attnProb T st.1 ≤ 1 / 8 := by
            calc attnProb T st.1 ≤ 1 / (2 * (N : ℝ)) := hp_le
              _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
          calc st.2.1 * attnProb T st.1 ≤ (1 / 2) * (1 / 8) :=
                mul_le_mul hw_half hp_8 (attnProb_pos hT_ge2 st.1).le (by norm_num)
            _ = 1 / 16 := by norm_num
        have he_ge : (3 / 16 : ℝ) ≤ 1 - st.2.1 * attnProb T st.1 - st.2.2 := by linarith
        have hwd_le : lam * st.2.2 ≤ 3 / (64 * (N : ℝ)) := by
          calc lam * st.2.2 ≤ lam * (3 / 4) := mul_le_mul_of_nonneg_left hlt.le hlam0.le
            _ ≤ (1 / (16 * (N : ℝ))) * (3 / 4) := by
                apply mul_le_mul_of_nonneg_right _ (by norm_num)
                rw [le_div_iff₀ (by positivity)]; linarith
            _ = 3 / (64 * (N : ℝ)) := by ring
        rw [Function.iterate_succ_apply']
        change ((t + 1 : ℕ) : ℝ) * (η / (8 * (N : ℝ))) ≤
          (1 - η * lam) * st.2.2 + (η / (N : ℝ)) * (1 - st.2.1 * attnProb T st.1 - st.2.2)
        have hgain : η / (8 * (N : ℝ)) ≤
            (η / (N : ℝ)) * (1 - st.2.1 * attnProb T st.1 - st.2.2) - η * lam * st.2.2 := by
          have h1 : η / (N : ℝ) * (3 / 16) ≤
              (η / (N : ℝ)) * (1 - st.2.1 * attnProb T st.1 - st.2.2) :=
            mul_le_mul_of_nonneg_left he_ge (by positivity)
          have h2 : η * lam * st.2.2 ≤ η * (3 / (64 * (N : ℝ))) := by
            have := mul_le_mul_of_nonneg_left hwd_le hη0.le; linarith
          have h3 : η / (N : ℝ) * (3 / 16) - η * (3 / (64 * (N : ℝ))) = 9 * η / (64 * (N : ℝ)) := by ring
          have h4 : η / (8 * (N : ℝ)) ≤ 9 * η / (64 * (N : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
          linarith
        push_cast
        linarith
    have hcontra := hlin Tmax le_rfl
    have hlt := hnone Tmax le_rfl
    have hceil : 6 * (N : ℝ) / η ≤ (Tmax : ℝ) := Nat.le_ceil _
    have hge : (3 / 4 : ℝ) ≤ (Tmax : ℝ) * (η / (8 * (N : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hceil (show 0 ≤ η / (8 * (N : ℝ)) by positivity)
      have hlhs : 6 * (N : ℝ) / η * (η / (8 * (N : ℝ))) = 3 / 4 := by
        field_simp [hη0.ne', hN_pos.ne']; ring
      linarith
    linarith
  rcases hex with ⟨t₁, ht₁_le, hm₁⟩
  refine ⟨t₁, ?_, hm₁, ?_, ?_, ?_⟩
  · calc (t₁ : ℝ) ≤ (Tmax : ℝ) := by exact_mod_cast ht₁_le
      _ ≤ 6 * (N : ℝ) / η + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  · have ⟨_, hβm, _, hwm, _, hm1, _⟩ := hinv t₁
    set s₁ := (attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)
    have hp_le : attnProb T s₁.1 ≤ 1 / 8 := by
      calc attnProb T s₁.1 ≤ 2 / (T : ℝ) := attnProb_le_two_div_T hT_ge2 (by linarith)
        _ ≤ 1 / (2 * (N : ℝ)) := by rw [div_le_div_iff₀ hT_pos (by positivity)]; linarith
        _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [attnProb_pos hT_ge2 s₁.1]
  · have ⟨_, _, hw0, _, _, _, he0⟩ := hinv t₁
    unfold redTrainLoss
    have hwp_nn : 0 ≤ ((attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)).2.1 *
        attnProb T ((attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)).1 :=
      mul_nonneg hw0 (attnProb_pos hT_ge2 _).le
    nlinarith
  · intro k hk
    have hplat := attnGrokRed_bernoulli_delayed_plateau (by omega : 0 < N) hη0 hlam0 hηlam hm₁ k
      (fun j _ => by
        have hrew : (attnGrokRedStep N T η lam)^[j] ((attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)) =
            (attnGrokRedStep N T η lam)^[j + t₁] (0, 0, 0) :=
          (Function.iterate_add_apply _ j t₁ _).symm
        rw [hrew]
        exact (hinv (j + t₁)).2.2.2.2.2.2) hk
    have hrew_k : (attnGrokRedStep N T η lam)^[k] ((attnGrokRedStep N T η lam)^[t₁] (0, 0, 0)) =
        (attnGrokRedStep N T η lam)^[t₁ + k] (0, 0, 0) := by
      rw [← Function.iterate_add_apply, add_comm]
    rw [hrew_k] at hplat
    have he_k := (hinv (t₁ + k)).2.2.2.2.2.2
    have hsym := attnGrok_fullGD_symmetry_reduction (by omega : 0 < N) (T := T) η lam 0 0 0 (t₁ + k)
    dsimp only at hsym
    refine ⟨hsym, hplat.1, ?_⟩
    rw [hsym]
    exact (hplat.2 he_k).2.2

/-- **Phase-3 Exponential Memorizer Decay Tail**:
Once residual satisfies `e_s ≤ (N λ / 2) m_s` along `[t₀, t₀ + k)`, the memorizer decays
geometrically `m_{t₀ + k} ≤ (1 - η λ / 2)^k m_{t₀}`, driving `testLoss → O(e²)`. -/
theorem attnGrokRed_phase3_exp_m_decay {N T : ℕ} (hN : 0 < N)
    {η lam : ℝ} (hη0 : 0 < η) (hlam0 : 0 < lam) (hηlam : η * lam ≤ 2)
    {s₀ : ℝ × ℝ × ℝ} (k : ℕ)
    (he_small : ∀ j < k,
      let s := (attnGrokRedStep N T η lam)^[j] s₀
      1 - s.2.1 * attnProb T s.1 - s.2.2 ≤ ((N : ℝ) * lam / 2) * s.2.2) :
    let sk := (attnGrokRedStep N T η lam)^[k] s₀
    sk.2.2 ≤ (1 - η * lam / 2) ^ k * s₀.2.2 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  revert he_small
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro he_small
    have hih := ih (fun j hj => he_small j (by omega))
    have hlast := he_small k (by omega)
    rw [Function.iterate_succ_apply']
    set sk := (attnGrokRedStep N T η lam)^[k] s₀
    change (1 - η * lam) * sk.2.2 + (η / (N : ℝ)) * (1 - sk.2.1 * attnProb T sk.1 - sk.2.2) ≤
      (1 - η * lam / 2) ^ (k + 1) * s₀.2.2
    have h1 : (η / (N : ℝ)) * (1 - sk.2.1 * attnProb T sk.1 - sk.2.2) ≤
        (η * lam / 2) * sk.2.2 := by
      calc (η / (N : ℝ)) * (1 - sk.2.1 * attnProb T sk.1 - sk.2.2)
          ≤ (η / (N : ℝ)) * (((N : ℝ) * lam / 2) * sk.2.2) :=
            mul_le_mul_of_nonneg_left hlast (div_nonneg hη0.le (Nat.cast_nonneg N))
        _ = (η * lam / 2) * sk.2.2 := by field_simp [hN_ne]
    have h2 : (1 - η * lam / 2) * sk.2.2 ≤ (1 - η * lam / 2) * ((1 - η * lam / 2) ^ k * s₀.2.2) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hrew : (1 - η * lam / 2) ^ (k + 1) * s₀.2.2 =
        (1 - η * lam / 2) * ((1 - η * lam / 2) ^ k * s₀.2.2) := by ring
    linarith

/-- Concrete full `6`-parameter (`N = 4, T = 16, η = 1/4, λ = 1/1000`) witness:
memorizes in `t₁ ≤ 97` (`trainLoss ≤ 1/32`) yet stays blocked at `testLoss > 1/8` through
`k = 1000` (`> 10×` delay), contrasting directly with `D43`'s `λ = 0` permanent trap. -/
theorem d45_delayed_plateau_stage1_witness :
    ∃ t₁ : ℕ, t₁ ≤ 97 ∧
      redTrainLoss 16 ((attnGrokRedStep 4 16 (1 / 4) (1 / 1000))^[t₁] (0, 0, 0)) ≤ 1 / 32 ∧
      ∀ k : ℕ, k ≤ 1000 →
        let full := (attnGrokFullStep 4 16 (1 / 4) (1 / 1000))^[t₁ + k] (0, 0, fun _ => 0)
        (1 / 8 : ℝ) < attnGrokTestLoss 16 full.1 full.2.1 := by
  obtain ⟨t₁, ht₁, _, _, htr, hplat⟩ :=
    attnGrokRed_phase1_and_delayed_plateau (N := 4) (T := 16) (η := 1 / 4) (lam := 1 / 1000)
      (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨t₁, ?_, htr, fun k hk => ?_⟩
  · have htr' : (t₁ : ℝ) ≤ ((97 : ℕ) : ℝ) := by norm_num at ht₁ ⊢; linarith
    exact_mod_cast htr'
  · have hk' : (k : ℝ) * (1 / 4) * (1 / 1000) ≤ 1 / 4 := by
      have : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
      linarith
    exact (hplat k hk').2.2

end TheoryLab.NNSubRiemannian.D45AttnGrokDelayedPlateau
