import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D53AllKStaircaseUnconditional

/-!
# D55 (`D-1` | `D40 × D41 × D50 × D52 × D53`):
# All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Convergence,
# Uniform Two-Sided Bounds, `K`-Independent Quadratic Lower Barrier & Doubly-Exponential Small-Time Profile

Closes the main open continuous-time gap left by `D53` (arbitrary `K ≥ 1`, removing `hnn`, `hbound`,
`htail`, and `hL_hit` for EVERY `K ≥ 1` simultaneously — given only `hode` and `w(0) = 0`):

1. **Universal All-`K` Uniform Upper Bound (`staircase_all_K_gf_uniform_upper`)**:
   For ALL `K : ℕ` and ANY `C¹` GF trajectory from `w(0) = 0`,
   `∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ≤ √(i + 1) * (1 + √K) ≤ √K * (1 + √K)`.

2. **Universal All-`K` Explicit Uniform Lower Bound (`staircase_all_K_gf_uniform_lower`)**:
   For ALL `K ≥ 1`, with `B = √K * (1 + √K)` and `ε = 1 / (2 * B ^ K)`, defines explicit
   finite entry times `stairLowerTime ε i` such that
   `∀ t ≥ stairLowerTime ε i.val, ε ≤ w t i ∧ w t i ≤ B`.

3. **All-`K` Zero-Hypothesis Global GF Convergence (`staircase_all_K_gf_zero_hyp_global_conv`)**:
   For ALL `K : ℕ`, given ONLY `hode` and `w(0) = 0`, uses compactness + `L' = -‖∇L‖₂²` +
   `D40.staircase_unique_crit_pt_ones` + `D53.staircase_all_K_sublevel_global_exp_conv` (`δ = 1/2`)
   to prove finite-time entry into `{L ≤ 1/8}`, `K`-independent tail decay
   `L(t) ≤ L(T₀) * exp(-(t - T₀) / 72)` (`μ = 1/144`), `L(t) → 0`, and `∀ i, w t i → 1`.

4. **`K`-Independent Phase-1 Quadratic Lower Barrier (`staircase_all_K_gf_quad_lower_barrier`)**:
   For ALL `K : ℕ` and any `[0, T]` with `w₀ ≤ 1`, proves the exact `K`-independent barrier
   `w_i² / 3 ≤ w_{i+1}` (using `D41.staircase_adj_balance_diff` and the uniform margin `1/9`)
   and its cascade corollary `3 * (w₀ / 3) ^ (2 ^ i) ≤ w_i`.

5. **All-`K` Doubly-Exponential Small-Time Upper Profile (`staircase_all_K_gf_double_exp_upper`)**:
   For ALL `K ≥ 1` and ALL `t ∈ [0, 1 / K]`, proves `w₀(t) ≤ 1` and
   `0 ≤ w_i(t) ≤ (K * t) ^ (2 ^ i) / 2 ^ i`.

6. **Concrete Witnesses (`d55_all_k_staircase_witness`)**:
   Explicit instantiations at `K = 4` (`B = 6`, `ε = 1 / 2592`, `3 * (w₀ / 3)^8 ≤ w₃`,
   zero-hypothesis global convergence with `μ = 1/144`) and `K = 5` (`w₄(1/10) ≤ 1 / 1048576`).

Note on trajectory existence: all continuous-time theorems take a global `C¹` GF trajectory
`w` satisfying `hode` as input (Picard–Lindelöf global existence is not re-derived here).
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D40Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D53StaircaseUncond

namespace TheoryLab.NNSubRiemannian.D55AllKStaircaseGlobalGF

/-! ### 0. Reusable Helpers -/

private lemma hasDerivAt_posPartSq_d55 (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max 0 t) ^ 2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_left (le_of_lt ht)]; norm_num
    rw [max_eq_left hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero, max_self, mul_zero]
    simp only [zero_add, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hnn : 0 ≤ max 0 h := le_max_left 0 h
    have hle : max 0 h ≤ |h| := max_le (abs_nonneg h) (le_abs_self h)
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h))]
    nlinarith [sq_abs h]
  · have hev : (fun t : ℝ => (max 0 t) ^ 2) =ᶠ[𝓝 x] fun t => t ^ 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by
        dsimp only; rw [max_eq_right (le_of_lt ht)]
    rw [max_eq_right hx.le]
    exact ((hasDerivAt_pow 2 x).congr_deriv (by norm_num)).congr_of_eventuallyEq hev

private lemma hasDerivAt_posPartSq_comp_d55 {f : ℝ → ℝ} {f' : ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s : ℝ => (max 0 (f s)) ^ 2) (2 * max 0 (f x) * f') x :=
  (hasDerivAt_posPartSq_d55 (f x)).comp x hf

private lemma prefixProdW_eq_mul_prodExcept_d55 {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K)
    (hi : i.val ≤ m) :
    prefixProdW w m = w i * prodExcept w m i := by
  unfold prefixProdW prodExcept
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · intro _ _; rfl

private lemma prefixProdW_step_mul_d55 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi : i.val ≠ 0) :
    prefixProdW w i.val = w i * prefixProdW w (i.val - 1) := by
  unfold prefixProdW
  rw [← Finset.prod_filter, ← Finset.prod_filter]
  have hmem : i ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ i.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  congr 1; apply Finset.prod_congr
  · ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hle⟩
      have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
    · intro hle
      exact ⟨fun h => by have := congr_arg Fin.val h; omega, by omega⟩
  · intro _ _; rfl

private lemma prefixProdW_zero_eq_d55 {K : ℕ} (w : Fin K → ℝ) (hK : 0 < K) :
    prefixProdW w 0 = w ⟨0, hK⟩ := by
  let z : Fin K := ⟨0, hK⟩
  unfold prefixProdW; rw [← Finset.prod_filter, Finset.prod_eq_single z]
  · intro j hj hne
    have hle : j.val ≤ 0 := (Finset.mem_filter.mp hj).2
    exact absurd (Fin.ext (by change j.val = 0; omega)) hne
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl 0⟩) h

private lemma prefixProdW_continuous_d55 {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hcont : ∀ i : Fin K, Continuous (fun t => w t i)) (m : ℕ) :
    Continuous (fun t => prefixProdW (w t) m) := by
  unfold prefixProdW
  refine continuous_finset_prod _ fun j _ => ?_
  by_cases h : j.val ≤ m
  · simp only [h, ↓reduceIte]; exact hcont j
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma stairNegGrad_continuous_d55 {K : ℕ} (i : Fin K) :
    Continuous (fun w : Fin K → ℝ => stairNegGrad (fun _ => 1) w i) := by
  unfold stairNegGrad
  refine continuous_finset_sum _ fun m _ => ?_
  by_cases h : i.val ≤ m.val
  · simp only [h, ↓reduceIte]
    have hp : Continuous (fun w : Fin K → ℝ => prefixProdW w m.val) := by
      unfold prefixProdW
      refine continuous_finset_prod _ fun j _ => ?_
      by_cases hj : j.val ≤ m.val
      · simp only [hj, ↓reduceIte]; exact continuous_apply j
      · simp only [hj, ↓reduceIte]; exact continuous_const
    have hq : Continuous (fun w : Fin K → ℝ => prodExcept w m.val i) := by
      unfold prodExcept
      refine continuous_finset_prod _ fun j _ => ?_
      by_cases hj : j.val ≤ m.val ∧ j ≠ i
      · simp only [if_pos hj]; exact continuous_apply j
      · simp only [if_neg hj]; exact continuous_const
    exact (continuous_const.sub hp).mul hq
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma staircaseLoss_continuous_d55 {K : ℕ} :
    Continuous (fun w : Fin K → ℝ => staircaseLoss (fun _ => 1) w) := by
  unfold staircaseLoss
  refine continuous_const.mul (continuous_finset_sum _ fun m _ => ?_)
  have hp : Continuous (fun w : Fin K → ℝ => prefixProdW w m.val) := by
    unfold prefixProdW
    refine continuous_finset_prod _ fun j _ => ?_
    by_cases hj : j.val ≤ m.val
    · simp only [hj, ↓reduceIte]; exact continuous_apply j
    · simp only [hj, ↓reduceIte]; exact continuous_const
  exact (hp.sub continuous_const).pow 2

private lemma hasDerivAt_loss_ode_d55 {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (t : ℝ) :
    HasDerivAt (fun τ => staircaseLoss (fun _ => 1) (w τ))
      (- ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2) t :=
  (hasDerivAt_staircaseLoss_comp (fun _ => 1) (hode t)).congr_deriv (by
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)

private lemma staircaseLoss_nonincreasing_d55 {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    Antitone (fun t => staircaseLoss (fun _ => 1) (w t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (hasDerivAt_loss_ode_d55 hode t).differentiableAt) fun t => ?_
  rw [(hasDerivAt_loss_ode_d55 hode t).deriv]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma prefixProdW_le_mul_pow_d55 {K : ℕ} {w : Fin K → ℝ} {B ε : ℝ}
    (hB : 1 ≤ B) (hw_nn : ∀ j : Fin K, 0 ≤ w j) (hw_hi : ∀ j : Fin K, w j ≤ B)
    (i m : Fin K) (him : i.val ≤ m.val) (hwi : w i ≤ ε) :
    prefixProdW w m.val ≤ ε * B ^ K := by
  rw [prefixProdW_eq_mul_prodExcept_d55 w m.val i him]
  have hq_nn : 0 ≤ prodExcept w m.val i := prodExcept_nonneg_of_nonneg hw_nn m.val i
  have hq_le : prodExcept w m.val i ≤ B ^ K := by
    unfold prodExcept
    rw [← Finset.prod_filter]
    set S := Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)
    calc ∏ j ∈ S, w j ≤ ∏ _j ∈ S, B :=
          Finset.prod_le_prod (fun j _ => hw_nn j) (fun j _ => hw_hi j)
      _ = B ^ S.card := by simp
      _ ≤ B ^ K := pow_le_pow_right₀ hB (le_trans (Finset.card_le_univ _) (by simp))
  exact mul_le_mul hwi hq_le hq_nn (le_trans (hw_nn i) hwi)

private lemma stairNegGrad_ge_single_term_d55 {K : ℕ} {w : Fin K → ℝ}
    (hw_nn : ∀ j : Fin K, 0 ≤ w j) (i : Fin K)
    (hp_le : ∀ m : Fin K, i.val ≤ m.val → prefixProdW w m.val ≤ 1 / 2) :
    (1 / 2 : ℝ) * prodExcept w i.val i ≤ stairNegGrad (fun _ => 1) w i := by
  unfold stairNegGrad
  rw [← Finset.sum_filter]
  have hmem : i ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl _⟩
  have hsingle := Finset.single_le_sum
    (f := fun m : Fin K => (1 - prefixProdW w m.val) * prodExcept w m.val i)
    (fun m hm => mul_nonneg (by linarith [hp_le m (Finset.mem_filter.mp hm).2])
      (prodExcept_nonneg_of_nonneg hw_nn m.val i))
    hmem
  have hq_nn : 0 ≤ prodExcept w i.val i := prodExcept_nonneg_of_nonneg hw_nn i.val i
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hp_le i (le_refl _)]) hq_nn) hsingle

private lemma prodExcept_self_eq_prev_d55 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) :
    prodExcept w i.val i = stairPrevProd w i := by
  unfold prodExcept stairPrevProd
  apply Finset.prod_congr rfl; intro j _
  have hiff : (j.val ≤ i.val ∧ j ≠ i) ↔ j.val < i.val := by
    constructor
    · rintro ⟨hle, hne⟩
      have : j.val ≠ i.val := fun h => hne (Fin.ext h); omega
    · intro hlt
      exact ⟨hlt.le, fun h => by have := congr_arg Fin.val h; omega⟩
  simp only [hiff]

private lemma prodExcept_succ_self_eq_prefix_d55 {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
    (hs : i.val + 1 < K) :
    prodExcept w (i.val + 1) ⟨i.val + 1, hs⟩ = prefixProdW w i.val := by
  unfold prodExcept prefixProdW
  apply Finset.prod_congr rfl; intro j _
  have hiff : (j.val ≤ i.val + 1 ∧ j ≠ ⟨i.val + 1, hs⟩) ↔ j.val ≤ i.val := by
    constructor
    · rintro ⟨hle, hne⟩
      have : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h); omega
    · intro hle
      exact ⟨by omega, fun h => by have := congr_arg Fin.val h; dsimp only at this; omega⟩
  simp only [hiff]

private lemma prefixProdW_ge_pow_d55 {K : ℕ} {w : Fin K → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk : k < K)
    (hw : ∀ j : Fin K, j.val ≤ k → ε ≤ w j) :
    ε ^ (k + 1) ≤ prefixProdW w k := by
  unfold prefixProdW
  rw [← Finset.prod_filter]
  set S := Finset.univ.filter (fun j : Fin K => j.val ≤ k)
  have hcard : S.card = k + 1 := by
    have hbij : S.card = (Finset.univ : Finset (Fin (k + 1))).card := by
      refine Finset.card_bij (fun (j : Fin K) hj => ⟨j.val, by
        have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        have hval := congr_arg Fin.val hab; dsimp only at hval; exact Fin.ext hval
      · intro r _
        refine ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
        ext; rfl
    simpa using hbij
  calc ε ^ (k + 1) = ∏ _j ∈ S, ε := by simp [hcard]
    _ ≤ ∏ j ∈ S, w j := Finset.prod_le_prod (fun _ _ => hε)
        (fun j hj => hw j (Finset.mem_filter.mp hj).2)

private lemma stairNegGrad_le_K_prev_d55 {K : ℕ} {w : Fin K → ℝ}
    (hw01 : ∀ j : Fin K, 0 ≤ w j ∧ w j ≤ 1) (i : Fin K) :
    stairNegGrad (fun _ => 1) w i ≤ (K : ℝ) * stairPrevProd w i := by
  unfold stairNegGrad
  rw [← Finset.sum_filter]
  have hprev_nn : 0 ≤ stairPrevProd w i := by
    unfold stairPrevProd
    refine Finset.prod_nonneg fun j _ => ?_
    by_cases h : j.val < i.val
    · simp only [h, ↓reduceIte]; exact (hw01 j).1
    · simp only [h, ↓reduceIte]; norm_num
  have hcard : (Finset.univ.filter (fun m : Fin K => i.val ≤ m.val)).card ≤ K :=
    le_trans (Finset.card_le_univ _) (by simp)
  calc ∑ m ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val),
          (1 - prefixProdW w m.val) * prodExcept w m.val i
      ≤ ∑ _m ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val), stairPrevProd w i := by
        apply Finset.sum_le_sum; intro m hm
        have him : i.val ≤ m.val := (Finset.mem_filter.mp hm).2
        have hp_nn : 0 ≤ prefixProdW w m.val :=
          prefixProdW_nonneg_of_nonneg (fun j => (hw01 j).1) m.val
        have htail_le : stairTailProd w i m.val ≤ 1 := by
          unfold stairTailProd
          refine Finset.prod_le_one (fun j _ => by
            by_cases h : i.val < j.val ∧ j.val ≤ m.val
            · simp only [h]; exact (hw01 j).1
            · simp only [h]; norm_num) fun j _ => by
            by_cases h : i.val < j.val ∧ j.val ≤ m.val
            · simp only [h]; exact (hw01 j).2
            · simp only [h]; norm_num
        have hq_le : prodExcept w m.val i ≤ stairPrevProd w i := by
          rw [prodExcept_eq_prev_mul_tail w i him]
          calc stairPrevProd w i * stairTailProd w i m.val
              ≤ stairPrevProd w i * 1 := mul_le_mul_of_nonneg_left htail_le hprev_nn
            _ = stairPrevProd w i := mul_one _
        have hq_nn : 0 ≤ prodExcept w m.val i :=
          prodExcept_nonneg_of_nonneg (fun j => (hw01 j).1) m.val i
        calc (1 - prefixProdW w m.val) * prodExcept w m.val i
            ≤ 1 * prodExcept w m.val i := mul_le_mul_of_nonneg_right (by linarith) hq_nn
          _ = prodExcept w m.val i := one_mul _
          _ ≤ stairPrevProd w i := hq_le
    _ = ((Finset.univ.filter (fun m : Fin K => i.val ≤ m.val)).card : ℝ) * stairPrevProd w i := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * stairPrevProd w i :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hprev_nn

/-! ### 1. Universal All-`K` Uniform Upper Bound (`CONDITIONAL` on `hode`) -/

/-- **Universal All-`K` Uniform Upper Bound (`CONDITIONAL` on global `C¹` trajectory `hode`)**:
For ALL `K : ℕ` and ANY `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` of the unit-target
`K`-staircase from `w(0) = 0`, proves
`∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ≤ √(i + 1) * (1 + √K)`.
Uses `L(t) ≤ L(0) = K / 2`, `D41.staircase_adj_balance_diff`, and a last-crossing `sSup` argument. -/
theorem staircase_all_K_gf_uniform_upper {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ)) := by
  have hnn : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i :=
    staircase_all_K_gf_nonneg hode (fun i => by rw [hw0 i])
  have hL_anti := staircaseLoss_nonincreasing_d55 hode
  set M : ℝ := 1 + Real.sqrt (K : ℝ)
  have hM_ge1 : 1 ≤ M := by dsimp only [M]; linarith [Real.sqrt_nonneg (K : ℝ)]
  have hM_nn : 0 ≤ M := by linarith
  have hL0 : staircaseLoss (fun _ => 1) (w 0) = (K : ℝ) / 2 := by
    unfold staircaseLoss
    have hp0 : ∀ m : Fin K, prefixProdW (w 0) m.val = 0 := fun m => by
      unfold prefixProdW
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      simp [hw0 m]
    simp only [hp0, zero_sub, neg_sq, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hp_le_M : ∀ t ≥ 0, ∀ m : Fin K, prefixProdW (w t) m.val ≤ M := fun t ht m => by
    have hL_le : staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 := by
      rw [← hL0]; exact hL_anti ht
    have hsq : (prefixProdW (w t) m.val - 1) ^ 2 ≤ (K : ℝ) := by
      have h1 := Finset.single_le_sum (f := fun j : Fin K => (prefixProdW (w t) j.val - 1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      unfold staircaseLoss at hL_le; dsimp only at h1; linarith
    have habs : |prefixProdW (w t) m.val - 1| ≤ Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    dsimp only [M]; linarith [(abs_le.mp habs).2]
  have hcont_i : ∀ i : Fin K, Continuous (fun t => w t i) :=
    fun i => continuous_iff_continuousAt.mpr fun t => (hode t i).continuousAt
  have hbd_nat : ∀ k : ℕ, ∀ (hk : k < K), ∀ t ≥ 0,
      w t ⟨k, hk⟩ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * M := by
    intro k; induction k with
    | zero =>
      intro hk t ht
      have h := hp_le_M t ht ⟨0, hk⟩
      rw [prefixProdW_zero_eq_d55 (w t) hk] at h
      simpa using h
    | succ k ih =>
      intro hsk t ht
      have hk : k < K := Nat.lt_of_succ_lt hsk
      have hsqrt_mono : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
      by_cases hge1 : 1 ≤ prefixProdW (w t) k
      · have hfac := prefixProdW_step_mul_d55 (w t) ⟨k + 1, hsk⟩ (by dsimp only; omega)
        have hpm := hp_le_M t ht ⟨k + 1, hsk⟩
        have hfac' : prefixProdW (w t) (k + 1) = w t ⟨k + 1, hsk⟩ * prefixProdW (w t) k := by
          simpa using hfac
        rw [hfac'] at hpm
        have hleM : w t ⟨k + 1, hsk⟩ ≤ M := by nlinarith [hnn t ht ⟨k + 1, hsk⟩]
        calc w t ⟨k + 1, hsk⟩ ≤ M := hleM
          _ = 1 * M := (one_mul M).symm
          _ ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_cast; omega)) hM_nn
      · push_neg at hge1
        set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | 1 ≤ prefixProdW (w s) k}
        have hcont_p : Continuous (fun s => prefixProdW (w s) k) := prefixProdW_continuous_d55 hcont_i k
        have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont_p)
        have hbal_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
            (∀ s ∈ Set.Icc a b, prefixProdW (w s) k ≤ 1) →
            w a ⟨k, hk⟩ ^ 2 - w a ⟨k + 1, hsk⟩ ^ 2 ≤ w b ⟨k, hk⟩ ^ 2 - w b ⟨k + 1, hsk⟩ ^ 2 := by
          intro a b ha hab hple
          have hd_bal : ∀ τ : ℝ, HasDerivAt (fun s => w s ⟨k, hk⟩ ^ 2 - w s ⟨k + 1, hsk⟩ ^ 2)
              (2 * (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k) τ := fun τ => by
            have h1 : HasDerivAt (fun s => w s ⟨k, hk⟩ ^ 2)
                (2 * w τ ⟨k, hk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k, hk⟩) τ :=
              ((hode τ ⟨k, hk⟩).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
            have h2 : HasDerivAt (fun s => w s ⟨k + 1, hsk⟩ ^ 2)
                (2 * w τ ⟨k + 1, hsk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k + 1, hsk⟩) τ :=
              ((hode τ ⟨k + 1, hsk⟩).pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
            refine (h1.sub h2).congr_deriv ?_
            have hbal := staircase_adj_balance_diff (fun _ => 1) (w τ) ⟨k, hk⟩ hsk
            change w τ ⟨k, hk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k, hk⟩ -
                w τ ⟨k + 1, hsk⟩ * stairNegGrad (fun _ => 1) (w τ) ⟨k + 1, hsk⟩ =
              (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k at hbal
            linarith
          have hmono : MonotoneOn (fun s => w s ⟨k, hk⟩ ^ 2 - w s ⟨k + 1, hsk⟩ ^ 2) (Set.Icc a b) :=
            monotoneOn_of_deriv_nonneg (convex_Icc a b)
              (fun τ _ => (hd_bal τ).continuousAt.continuousWithinAt)
              (fun τ _ => (hd_bal τ).differentiableAt.differentiableWithinAt) fun τ hτ => by
                have hτI : τ ∈ Set.Icc a b := interior_subset hτ
                rw [(hd_bal τ).deriv]
                have hp_nn : 0 ≤ prefixProdW (w τ) k :=
                  prefixProdW_nonneg_of_nonneg (hnn τ (le_trans ha hτI.1)) k
                nlinarith [hple τ hτI]
          exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
        by_cases hSne : S.Nonempty
        · have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
          set ts : ℝ := sSup S
          have htsS : ts ∈ S := hS_closed.csSup_mem hSne hS_bdd
          have hts_lt : ts < t := lt_of_le_of_ne htsS.1.2 fun h => by
            rw [h] at htsS; linarith [htsS.2]
          have hple1 : ∀ s ∈ Set.Icc ts t, prefixProdW (w s) k ≤ 1 := fun s hs => by
            rcases hs.1.eq_or_lt with rfl | hgt
            · by_contra hgt1; push_neg at hgt1
              obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont_p.continuousAt
                (prefixProdW (w ts) k - 1) (by linarith)
              set u := ts + min (δ / 2) ((t - ts) / 2)
              have hu_gt : ts < u := by
                dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (t - ts) / 2)]
              have hu_le : u ≤ t := by
                dsimp only [u]; linarith [min_le_right (δ / 2) ((t - ts) / 2)]
              have hdist : dist u ts < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [u]; linarith [min_le_left (δ / 2) ((t - ts) / 2)]
              have hu_ge1 : 1 ≤ prefixProdW (w u) k := by
                have := hb hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
              exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hu_gt.le, hu_le⟩, hu_ge1⟩)
                (not_le.mpr hu_gt)
            · by_contra hgt1; push_neg at hgt1
              exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hgt.le, hs.2⟩, hgt1.le⟩)
                (not_le.mpr hgt)
          have hpts_eq : prefixProdW (w ts) k = 1 :=
            le_antisymm (hple1 ts (Set.left_mem_Icc.mpr hts_lt.le)) htsS.2
          have hw_ts_le : w ts ⟨k + 1, hsk⟩ ≤ M := by
            have hfac : prefixProdW (w ts) (k + 1) = w ts ⟨k + 1, hsk⟩ * prefixProdW (w ts) k := by
              simpa using prefixProdW_step_mul_d55 (w ts) ⟨k + 1, hsk⟩ (by dsimp only; omega)
            have hpm := hp_le_M ts htsS.1.1 ⟨k + 1, hsk⟩
            rw [hfac, hpts_eq, mul_one] at hpm; exact hpm
          have hbal := hbal_mono ts t htsS.1.1 hts_lt.le hple1
          have hwi_le := ih hk t ht
          have hwi_sq : w t ⟨k, hk⟩ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * M ^ 2 := by
            calc w t ⟨k, hk⟩ ^ 2
                ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) * M) ^ 2 :=
                  pow_le_pow_left₀ (hnn t ht ⟨k, hk⟩) hwi_le 2
              _ = ((k + 1 : ℕ) : ℝ) * M ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hwts_sq : w ts ⟨k + 1, hsk⟩ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (hnn ts htsS.1.1 ⟨k + 1, hsk⟩) hw_ts_le 2
          have htot_sq : w t ⟨k + 1, hsk⟩ ^ 2 ≤ (Real.sqrt ((k + 2 : ℕ) : ℝ) * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            push_cast at hwi_sq ⊢
            nlinarith [sq_nonneg (w ts ⟨k, hk⟩)]
          nlinarith [hnn t ht ⟨k + 1, hsk⟩, mul_nonneg (Real.sqrt_nonneg ((k + 2 : ℕ) : ℝ)) hM_nn]
        · have hple1 : ∀ s ∈ Set.Icc (0 : ℝ) t, prefixProdW (w s) k ≤ 1 := fun s hs => by
            by_contra hgt; push_neg at hgt
            exact hSne ⟨s, hs, hgt.le⟩
          have hbal := hbal_mono 0 t (le_refl 0) ht hple1
          simp only [hw0] at hbal
          have hle_prev : w t ⟨k + 1, hsk⟩ ≤ w t ⟨k, hk⟩ := by
            nlinarith [hnn t ht ⟨k, hk⟩, hnn t ht ⟨k + 1, hsk⟩]
          exact le_trans hle_prev (le_trans (ih hk t ht) (mul_le_mul_of_nonneg_right hsqrt_mono hM_nn))
  intro t ht i
  exact ⟨hnn t ht i, hbd_nat i.val i.isLt t ht⟩

/-! ### 2. Universal All-`K` Explicit Uniform Lower Bound (`CONDITIONAL` on `hode`) -/

/-- Explicit finite entry time for coordinate `i` to permanently stay above `ε = 1 / (2 B^K)`. -/
noncomputable def stairLowerTime (ε : ℝ) : ℕ → ℝ
  | 0 => 2 * ε
  | k + 1 => stairLowerTime ε k + 2 / ε ^ k

private lemma stairLowerTime_nonneg {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    0 ≤ stairLowerTime ε k := by
  induction k with
  | zero => dsimp only [stairLowerTime]; linarith
  | succ k ih => dsimp only [stairLowerTime]; positivity

private lemma stairLowerTime_mono {ε : ℝ} (hε : 0 < ε) {a b : ℕ} (hab : a ≤ b) :
    stairLowerTime ε a ≤ stairLowerTime ε b := by
  induction b with
  | zero => have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; exact le_refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have h1 := ih (Nat.lt_succ_iff.mp hlt)
      dsimp only [stairLowerTime]
      linarith [show 0 ≤ 2 / ε ^ b by positivity]

/-- **Universal All-`K` Explicit Uniform Lower Bound (`CONDITIONAL` on `hode`)**:
For ALL `K ≥ 1`, with `B = √K * (1 + √K)` and `ε = 1 / (2 * B ^ K)`:
every coordinate `i` permanently enters `[ε, B]` by explicit finite time `stairLowerTime ε i.val`. -/
theorem staircase_all_K_gf_uniform_lower {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    0 < ε ∧ 1 ≤ B ∧
    (∀ i : Fin K, ∀ t ≥ stairLowerTime ε i.val, ε ≤ w t i ∧ w t i ≤ B) ∧
    (∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B) := by
  intro B ε
  have hsqrtK_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
  have hB_ge1 : 1 ≤ B := by dsimp only [B]; nlinarith
  have hB_pos : 0 < B := by linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hεB_eq : ε * B ^ K = 1 / 2 := by
    dsimp only [ε]; field_simp [pow_ne_zero K hB_pos.ne']
  have hupper_raw := staircase_all_K_gf_uniform_upper hode hw0
  have hupper : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B := fun t ht i => by
    obtain ⟨h0, h1⟩ := hupper_raw t ht i
    refine ⟨h0, le_trans h1 (mul_le_mul_of_nonneg_right ?_ (by linarith [Real.sqrt_nonneg (K : ℝ)]))⟩
    exact Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)
  -- Reusable trapping helper: if `w' ≥ c > 0` whenever `t ≥ t_start` and `w ≤ ε`, then
  -- `w` crosses `ε` on `[t_start, t_start + ε / c]` and stays `≥ ε` forever after.
  have htrap : ∀ (i : Fin K) (t_start c : ℝ), 0 ≤ t_start → 0 < c →
      (∀ t ≥ t_start, w t i ≤ ε → c ≤ stairNegGrad (fun _ => 1) (w t) i) →
      ∀ t ≥ t_start + ε / c, ε ≤ w t i := by
    intro i t_start c ht0 hc hderiv_lb
    set t_end : ℝ := t_start + ε / c
    have hhit : ∃ ts ∈ Set.Icc t_start t_end, ε ≤ w ts i := by
      by_contra hlt; push_neg at hlt
      have hmono : MonotoneOn (fun s => w s i - c * s) (Set.Icc t_start t_end) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t_start t_end)
          (fun s _ => ((hode s i).fun_sub ((hasDerivAt_id s).const_mul c)).continuousAt.continuousWithinAt)
          (fun s _ => ((hode s i).fun_sub ((hasDerivAt_id s).const_mul c)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc t_start t_end := interior_subset hs
            have hlin : HasDerivAt (fun u => c * u) c s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul c
            rw [((hode s i).fun_sub hlin).deriv]
            linarith [hderiv_lb s hsI.1 (hlt s hsI).le]
      have ht_le : t_start ≤ t_end := by dsimp only [t_end]; linarith [div_pos hε_pos hc]
      have hstep := hmono (Set.left_mem_Icc.mpr ht_le) (Set.right_mem_Icc.mpr ht_le) ht_le
      have hc_mul : c * (t_end - t_start) = ε := by dsimp only [t_end]; field_simp [hc.ne']; ring
      linarith [(hupper t_start ht0 i).1, hlt t_end (Set.right_mem_Icc.mpr ht_le)]
    obtain ⟨ts, htsI, hts_ge⟩ := hhit
    let φ : ℝ → ℝ := fun s => (max 0 (ε - w s i)) ^ 2
    have hφd : ∀ s, HasDerivAt φ
        (2 * max 0 (ε - w s i) * (-(stairNegGrad (fun _ => 1) (w s) i))) s := fun s =>
      hasDerivAt_posPartSq_comp_d55 ((hasDerivAt_const s ε).fun_sub (hode s i) |>.congr_deriv (by ring))
    have hanti : AntitoneOn φ (Set.Ici ts) :=
      antitoneOn_of_deriv_nonpos (convex_Ici ts)
        (fun s _ => (hφd s).continuousAt.continuousWithinAt)
        (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s hs => by
          have hs_ge : ts ≤ s := interior_subset hs
          rw [(hφd s).deriv]
          by_cases hge : ε ≤ w s i
          · rw [max_eq_left (by linarith)]; norm_num
          · push_neg at hge
            have hg := hderiv_lb s (le_trans htsI.1 hs_ge) hge.le
            nlinarith [le_max_left 0 (ε - w s i)]
    intro t ht
    have hle := hanti Set.left_mem_Ici (le_trans htsI.2 ht) (le_trans htsI.2 ht)
    have hφts : φ ts = 0 := by dsimp only [φ]; rw [max_eq_left (by linarith)]; norm_num
    rw [hφts] at hle
    linarith [le_max_right 0 (ε - w t i), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
  have hind : ∀ k : ℕ, ∀ j : Fin K, j.val ≤ k → ∀ t ≥ stairLowerTime ε k, ε ≤ w t j := by
    intro k; induction k with
    | zero =>
      intro j hj t ht
      have hjeq : j = ⟨0, hK⟩ := Fin.ext (by change j.val = 0; omega)
      rw [hjeq]
      refine htrap ⟨0, hK⟩ 0 (1 / 2) (le_refl 0) (by norm_num) (fun s hs hwi => ?_)
        t (by dsimp only [stairLowerTime] at ht; linarith)
      have hp_le : ∀ m : Fin K, (0 : ℕ) ≤ m.val → prefixProdW (w s) m.val ≤ 1 / 2 := fun m hm => by
        have h := prefixProdW_le_mul_pow_d55 hB_ge1 (fun l => (hupper s hs l).1)
          (fun l => (hupper s hs l).2) ⟨0, hK⟩ m hm hwi
        linarith
      have hsing := stairNegGrad_ge_single_term_d55 (fun l => (hupper s hs l).1) ⟨0, hK⟩ hp_le
      have hprev0 : prodExcept (w s) (⟨0, hK⟩ : Fin K).val ⟨0, hK⟩ = 1 := by
        rw [prodExcept_self_eq_prev_d55]; unfold stairPrevProd
        exact Finset.prod_eq_one fun l _ => by simp
      rw [hprev0, mul_one] at hsing; exact hsing
    | succ k ih =>
      intro j hj t ht
      rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
      · have hsk : k + 1 < K := by omega
        have hk : k < K := Nat.lt_of_succ_lt hsk
        have hje : j = ⟨k + 1, hsk⟩ := Fin.ext hjeq
        rw [hje]
        have htk_nn : 0 ≤ stairLowerTime ε k := stairLowerTime_nonneg hε_pos k
        have hc_pos : 0 < (1 / 2 : ℝ) * ε ^ (k + 1) := by positivity
        have hdiv_eq : ε / ((1 / 2 : ℝ) * ε ^ (k + 1)) = 2 / ε ^ k := by
          rw [pow_succ]; field_simp [hε_pos.ne']
        refine htrap ⟨k + 1, hsk⟩ (stairLowerTime ε k) ((1 / 2 : ℝ) * ε ^ (k + 1)) htk_nn hc_pos
          (fun s hs hwi => ?_) t (by dsimp only [stairLowerTime] at ht; linarith)
        have hs0 : 0 ≤ s := le_trans htk_nn hs
        have hp_le : ∀ m : Fin K, k + 1 ≤ m.val → prefixProdW (w s) m.val ≤ 1 / 2 := fun m hm => by
          have h := prefixProdW_le_mul_pow_d55 hB_ge1 (fun l => (hupper s hs0 l).1)
            (fun l => (hupper s hs0 l).2) ⟨k + 1, hsk⟩ m hm hwi
          linarith
        have hsing := stairNegGrad_ge_single_term_d55 (fun l => (hupper s hs0 l).1) ⟨k + 1, hsk⟩ hp_le
        rw [prodExcept_succ_self_eq_prefix_d55 (w s) ⟨k, hk⟩ hsk] at hsing
        have hp_prev : ε ^ (k + 1) ≤ prefixProdW (w s) k :=
          prefixProdW_ge_pow_d55 hε_pos.le k hk fun l hl => ih l hl s hs
        linarith
      · exact ih j (Nat.lt_succ_iff.mp hjlt) t (le_trans (stairLowerTime_mono hε_pos (Nat.le_succ k)) ht)
  refine ⟨hε_pos, hB_ge1,
    fun i t ht => ⟨hind i.val i (le_refl _) t ht, (hupper t (le_trans (stairLowerTime_nonneg hε_pos i.val) ht) i).2⟩,
    fun t ht i => ?_⟩
  have hle : i.val ≤ K - 1 := Nat.le_sub_one_of_lt i.isLt
  have ht_i : stairLowerTime ε i.val ≤ t := le_trans (stairLowerTime_mono hε_pos hle) ht
  exact ⟨hind i.val i (le_refl _) t ht_i, (hupper t (le_trans (stairLowerTime_nonneg hε_pos i.val) ht_i) i).2⟩

/-! ### 3. Zero-Hypothesis All-`K` Global GF Convergence (`CONDITIONAL` on `hode`) -/

/-- **All-`K` Zero-Hypothesis Global Staircase Gradient-Flow Convergence (`CONDITIONAL` on `hode`)**:
For ALL `K : ℕ` and ANY global `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` from `w(0) = 0`
(ZERO `hnn`, `hbound`, `htail`, or `hL_hit` hypotheses!): proves uniform upper bounds, finite-time
entry into `{L ≤ 1/8}`, `K`-independent exponential tail decay `L(t) ≤ L(T₀) * exp(-(t - T₀) / 72)`
(`μ = 1/144`), `L(t) → 0`, and `∀ i : Fin K, w t i → 1`. -/
theorem staircase_all_K_gf_zero_hyp_global_conv {K : ℕ} {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    (∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
    (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
      (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) := by
  have hupper_raw := staircase_all_K_gf_uniform_upper hode hw0
  by_cases hK0 : K = 0
  · subst hK0
    refine ⟨hupper_raw, ⟨0, le_refl 0, by unfold staircaseLoss; simp, fun t _ => by
      unfold staircaseLoss; simp⟩, ?_, fun i => Fin.elim0 i⟩
    have : (fun t => staircaseLoss (fun _ => 1) (w t)) = fun _ => 0 := by
      ext t; unfold staircaseLoss; simp
    rw [this]; exact tendsto_const_nhds
  · have hK : 0 < K := Nat.pos_of_ne_zero hK0
    set B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    have hupper : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B := fun t ht i =>
      ⟨(hupper_raw t ht i).1, le_trans (hupper_raw t ht i).2
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast i.isLt))
          (by linarith [Real.sqrt_nonneg (K : ℝ)]))⟩
    have hL_nn : ∀ t, 0 ≤ staircaseLoss (fun _ => 1) (w t) := fun t => by
      unfold staircaseLoss
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hL0_pos : 0 < staircaseLoss (fun _ => 1) (w 0) := by
      unfold staircaseLoss
      have hp0 : ∀ m : Fin K, prefixProdW (w 0) m.val = 0 := fun m => by
        unfold prefixProdW; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hw0 m])
      simp only [hp0, zero_sub, neg_sq, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : (0 : ℝ) < K := by exact_mod_cast hK
      linarith
    have hL_anti := staircaseLoss_nonincreasing_d55 hode
    set L0 : ℝ := staircaseLoss (fun _ => 1) (w 0)
    -- For every `n : ℕ`, there exists `t_n ∈ [n, 2n + 1]` where `‖∇L(w(t_n))‖₂² ≤ 2 L0 / (n + 1)`.
    have hgrad_small : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
        ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w t) i) ^ 2 ≤ 2 * L0 / ((n : ℝ) + 1) := by
      intro n
      by_contra hbig; push_neg at hbig
      set c : ℝ := 2 * L0 / ((n : ℝ) + 1)
      have hanti_lin : AntitoneOn (fun s => staircaseLoss (fun _ => 1) (w s) + c * s)
          (Set.Icc (n : ℝ) (2 * (n : ℝ) + 1)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (n : ℝ) (2 * (n : ℝ) + 1))
          (fun s _ => ((hasDerivAt_loss_ode_d55 hode s).fun_add ((hasDerivAt_id s).const_mul c)).continuousAt.continuousWithinAt)
          (fun s _ => ((hasDerivAt_loss_ode_d55 hode s).fun_add ((hasDerivAt_id s).const_mul c)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc (n : ℝ) (2 * (n : ℝ) + 1) := interior_subset hs
            have hlin : HasDerivAt (fun u => c * u) c s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul c
            rw [((hasDerivAt_loss_ode_d55 hode s).fun_add hlin).deriv]
            linarith [hbig s hsI.1]
      have hle := hanti_lin (Set.left_mem_Icc.mpr (by linarith))
        (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
      have hc_mul : c * ((2 * (n : ℝ) + 1) - (n : ℝ)) = 2 * L0 := by
        dsimp only [c]; have hden : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hden]; ring
      have hLn_le : staircaseLoss (fun _ => 1) (w (n : ℝ)) ≤ L0 := hL_anti (Nat.cast_nonneg n)
      linarith [hL_nn (2 * (n : ℝ) + 1)]
    choose tseq htseq_ge htseq_grad using hgrad_small
    -- Compactness of `[0, B]^K` produces a convergent subsequence `w(tseq(φ k)) → wStar`.
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin K => Set.Icc (0 : ℝ) B) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hmem : ∀ n : ℕ, w (tseq n) ∈ Set.univ.pi fun _ : Fin K => Set.Icc (0 : ℝ) B :=
      fun n i _ => hupper (tseq n) (le_trans (Nat.cast_nonneg n) (htseq_ge n)) i
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hwStar_lim⟩ := hcomp.tendsto_subseq hmem
    have hgn_cont : Continuous (fun u : Fin K → ℝ => ∑ i : Fin K, (stairNegGrad (fun _ => 1) u i) ^ 2) :=
      continuous_finset_sum _ fun i _ => (stairNegGrad_continuous_d55 i).pow 2
    have hgn_lim1 : Tendsto (fun k => ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w (tseq (φ k))) i) ^ 2)
        atTop (𝓝 (∑ i : Fin K, (stairNegGrad (fun _ => 1) wStar i) ^ 2)) :=
      (hgn_cont.tendsto wStar).comp hwStar_lim
    have hgn_lim2 : Tendsto (fun k => ∑ i : Fin K, (stairNegGrad (fun _ => 1) (w (tseq (φ k))) i) ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k : ℕ => 2 * L0 / ((k : ℝ) + 1))
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun k => ?_) ?_
      · exact le_trans (htseq_grad (φ k)) (by
          have hk_le : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ_mono.id_le k
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      · have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [div_eq_mul_inv] using ht.const_mul (2 * L0)
    have hgn_zero : ∑ i : Fin K, (stairNegGrad (fun _ => 1) wStar i) ^ 2 = 0 :=
      tendsto_nhds_unique hgn_lim1 hgn_lim2
    have hgrad_zero : ∀ i : Fin K, stairNegGrad (fun _ => 1) wStar i = 0 := fun i =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp
        hgn_zero i (Finset.mem_univ i))
    have hwStar_ones : ∀ i : Fin K, wStar i = 1 :=
      (staircase_unique_crit_pt_ones wStar (fun j => (hwStar_mem j (Set.mem_univ j)).1)).mp hgrad_zero
    have hL_star : staircaseLoss (fun _ => 1) wStar = 0 := by
      unfold staircaseLoss
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => ?_)
      have hp1 : prefixProdW wStar m.val = 1 := by
        unfold prefixProdW
        exact Finset.prod_eq_one fun j _ => by split_ifs <;> simp [hwStar_ones j]
      simp [hp1]
    have hL_sub_lim : Tendsto (fun k => staircaseLoss (fun _ => 1) (w (tseq (φ k)))) atTop (𝓝 0) := by
      rw [← hL_star]; exact (staircaseLoss_continuous_d55.tendsto wStar).comp hwStar_lim
    obtain ⟨k0, hk0⟩ := (hL_sub_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
    set T₀ : ℝ := tseq (φ k0)
    have hT₀_nn : 0 ≤ T₀ := le_trans (Nat.cast_nonneg (φ k0)) (htseq_ge (φ k0))
    have hL_T₀ : staircaseLoss (fun _ => 1) (w T₀) ≤ (1 / 2 : ℝ) ^ 2 / 2 := by
      dsimp only [T₀]; linarith
    obtain ⟨_, _, _, hL_exp, hL_lim, hw_lim⟩ :=
      staircase_all_K_sublevel_global_exp_conv hode (δ := 1 / 2) (T₀ := T₀)
        (by norm_num) (by norm_num) hL_T₀ (fun i => (hupper T₀ hT₀_nn i).1)
    have hL_exp' : ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
        staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)) := fun t ht => by
      have h := hL_exp t ht
      have harg : -(2 * ((1 - (1 / 2 : ℝ)) ^ 4 / (4 * (1 + 1 / 2) ^ 2)) * (t - T₀)) =
          -((t - T₀) / 72) := by ring
      rwa [harg] at h
    exact ⟨hupper_raw, ⟨T₀, hT₀_nn, by linarith, hL_exp'⟩, hL_lim, hw_lim⟩

/-! ### 4. `K`-Independent Phase-1 Quadratic Lower Barrier (`CONDITIONAL` on `hode`) -/

/-- **`K`-Independent All-`K` Phase-1 Quadratic Lower Barrier (`CONDITIONAL` on `hode`)**:
For ALL `K : ℕ` and any `[0, T]` where `w₀(s) ≤ 1`:
- `∀ i, i + 1 < K, w_i(s)^2 / 3 ≤ w_{i+1}(s)` (uniform margin `1/9`, completely `K`-independent!),
- `∀ i, 3 * (w₀(s) / 3) ^ (2 ^ i) ≤ w_i(s)` (exact cascade lower bound). -/
theorem staircase_all_K_gf_quad_lower_barrier {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
      (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i) := by
  have hord := staircase_all_K_gf_phase1_ordering hode hw0 hT hw0_le1
  have hadj : ∀ (i : Fin K) (hs : i.val + 1 < K), ∀ s ∈ Set.Icc (0 : ℝ) T,
      w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩ := by
    intro i hs
    let j : Fin K := ⟨i.val + 1, hs⟩
    let φ : ℝ → ℝ := fun s => (max 0 (w s i ^ 2 / 3 - w s j)) ^ 2
    have hφd : ∀ s, HasDerivAt φ
        (2 * max 0 (w s i ^ 2 / 3 - w s j) *
          ((2 / 3 : ℝ) * w s i * stairNegGrad (fun _ => 1) (w s) i -
            stairNegGrad (fun _ => 1) (w s) j)) s := fun s => by
      have hsq : HasDerivAt (fun u => w u i ^ 2 / 3)
          ((2 / 3 : ℝ) * w s i * stairNegGrad (fun _ => 1) (w s) i) s :=
        (((hode s i).pow 2).div_const 3).congr_deriv (by norm_num; ring)
      exact (hasDerivAt_posPartSq_comp_d55 (hsq.sub (hode s j))).congr_deriv (by simp only [Pi.sub_apply])
    have hanti : AntitoneOn φ (Set.Icc 0 T) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun s _ => (hφd s).continuousAt.continuousWithinAt)
        (fun s _ => (hφd s).differentiableAt.differentiableWithinAt) fun s hsI => by
          have hs' : s ∈ Set.Icc 0 T := interior_subset hsI
          rw [(hφd s).deriv]
          by_cases hge : w s i ^ 2 / 3 ≤ w s j
          · rw [max_eq_left (by linarith)]; norm_num
          · push_neg at hge
            have ho := hord s hs'
            have hwi_le1 : w s i ≤ 1 := (ho.1 i).2
            have hwj_nn : 0 ≤ w s j := (ho.1 j).1
            have hwj_le : w s j ≤ 1 / 3 := by nlinarith [(ho.1 i).1]
            have hp_nn : 0 ≤ prefixProdW (w s) i.val := (ho.2.2 i.val).1
            have hp_le1 : prefixProdW (w s) i.val ≤ 1 := (ho.2.2 i.val).2
            have hbal := staircase_adj_balance_diff (fun _ => 1) (w s) i hs
            change w s i * stairNegGrad (fun _ => 1) (w s) i -
                w s j * stairNegGrad (fun _ => 1) (w s) j =
              (1 - prefixProdW (w s) i.val) * prefixProdW (w s) i.val at hbal
            have hgj_lb : (1 - prefixProdW (w s) i.val * w s j) * prefixProdW (w s) i.val ≤
                stairNegGrad (fun _ => 1) (w s) j := by
              have hfac : prefixProdW (w s) (i.val + 1) = w s j * prefixProdW (w s) i.val := by
                simpa [j] using prefixProdW_step_mul_d55 (w s) j (by dsimp only [j]; omega)
              unfold stairNegGrad; rw [← Finset.sum_filter]
              have hmem : j ∈ Finset.univ.filter (fun m : Fin K => j.val ≤ m.val) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_refl _⟩
              have hsing := Finset.single_le_sum
                (f := fun m : Fin K => (1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val j)
                (fun m _ => mul_nonneg (by linarith [(ho.2.2 m.val).2])
                  (prodExcept_nonneg_of_nonneg (fun k => (ho.1 k).1) m.val j))
                hmem
              have hpe : prodExcept (w s) j.val j = prefixProdW (w s) i.val := by
                simpa [j] using prodExcept_succ_self_eq_prefix_d55 (w s) i hs
              dsimp only at hsing; rw [hpe] at hsing
              have hp_eq : prefixProdW (w s) j.val = prefixProdW (w s) i.val * w s j := by
                dsimp only [j]; rw [hfac]; ring
              rwa [hp_eq] at hsing
            have hbracket : 0 ≤ (1 - (2 / 3 : ℝ) * w s j) * (1 - prefixProdW (w s) i.val * w s j) -
                (2 / 3 : ℝ) * (1 - prefixProdW (w s) i.val) := by
              have h1 : (7 / 9 : ℝ) ≤ 1 - (2 / 3 : ℝ) * w s j := by linarith
              have h2 : 1 - (1 / 3 : ℝ) * prefixProdW (w s) i.val ≤
                  1 - prefixProdW (w s) i.val * w s j := by nlinarith
              have hm : (7 / 9 : ℝ) * (1 - (1 / 3 : ℝ) * prefixProdW (w s) i.val) ≤
                  (1 - (2 / 3 : ℝ) * w s j) * (1 - prefixProdW (w s) i.val * w s j) :=
                mul_le_mul h1 h2 (by nlinarith) (by linarith)
              linarith
            have hdiff_le : (2 / 3 : ℝ) * w s i * stairNegGrad (fun _ => 1) (w s) i -
                stairNegGrad (fun _ => 1) (w s) j ≤ 0 := by
              have hwi_eq : (2 / 3 : ℝ) * w s i * stairNegGrad (fun _ => 1) (w s) i =
                  (2 / 3 : ℝ) * ((1 - prefixProdW (w s) i.val) * prefixProdW (w s) i.val +
                    w s j * stairNegGrad (fun _ => 1) (w s) j) := by linarith
              rw [hwi_eq]
              have hcoef_nn : 0 ≤ 1 - (2 / 3 : ℝ) * w s j := by linarith
              have hmul := mul_le_mul_of_nonneg_left hgj_lb hcoef_nn
              nlinarith
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (by norm_num) (le_max_left 0 _)) hdiff_le
    intro s hsI
    have hle := hanti (Set.left_mem_Icc.mpr hT) hsI hsI.1
    have h0 : φ 0 = 0 := by dsimp only [φ]; simp [hw0]
    rw [h0] at hle
    linarith [le_max_right 0 (w s i ^ 2 / 3 - w s j), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
  intro s hsI
  refine ⟨fun i hs => hadj i hs s hsI, fun i hK => ?_⟩
  have hcasc : ∀ k : ℕ, ∀ hk : k < K,
      3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k) ≤ w s ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro hk; simp only [pow_zero, pow_one]; linarith
    | succ k ih =>
      intro hsk
      have hk : k < K := Nat.lt_of_succ_lt hsk
      have hprev := ih hk
      have hstep := hadj ⟨k, hk⟩ hsk s hsI
      have hbase_nn : 0 ≤ 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k) :=
        mul_nonneg (by norm_num) (pow_nonneg (div_nonneg ((hord s hsI).1 ⟨0, hK⟩).1 (by norm_num)) _)
      have hsq : (3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k)) ^ 2 ≤ w s ⟨k, hk⟩ ^ 2 :=
        pow_le_pow_left₀ hbase_nn hprev 2
      have hpow : (3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k)) ^ 2 / 3 =
          3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ (k + 1)) := by
        rw [mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]; ring
      linarith
  exact hcasc i.val i.isLt

/-! ### 5. All-`K` Doubly-Exponential Small-Time Upper Profile (`CONDITIONAL` on `hode`) -/

/-- **All-`K` Doubly-Exponential Small-Time Upper Profile (`CONDITIONAL` on `hode`)**:
For ALL `K ≥ 1` and ALL `t ∈ [0, 1 / K]`, proves `w₀(t) ≤ 1` and
`0 ≤ w_i(t) ≤ (K * t) ^ (2 ^ i) / 2 ^ i`. -/
theorem staircase_all_K_gf_double_exp_upper {K : ℕ} (hK : 0 < K) {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)),
      w t ⟨0, hK⟩ ≤ 1 ∧
      (∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val) := by
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hinv_nn : 0 ≤ 1 / (K : ℝ) := by positivity
  have hcont0 : Continuous (fun s => w s ⟨0, hK⟩) :=
    continuous_iff_continuousAt.mpr fun s => (hode s ⟨0, hK⟩).continuousAt
  -- First prove `w s 0 ≤ 1` on all of `[0, 1 / K]`.
  have hw0_le1 : ∀ s ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)), w s ⟨0, hK⟩ ≤ 1 := by
    by_contra hnot; push_neg at hnot
    obtain ⟨sb, hsb, hgt1⟩ := hnot
    set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)) | 1 ≤ w s ⟨0, hK⟩}
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont0)
    have hS_bdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
    set t₁ : ℝ := sInf S
    have ht₁S : t₁ ∈ S := hS_closed.csInf_mem ⟨sb, hsb, hgt1.le⟩ hS_bdd
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁S.1.1 fun heq => by
      have hge := ht₁S.2; rw [← heq, hw0] at hge; linarith
    have ht₁_le : ∀ s ∈ Set.Icc (0 : ℝ) t₁, w s ⟨0, hK⟩ ≤ 1 := fun s hs => by
      rcases hs.2.eq_or_lt with rfl | hlt
      · by_contra hgt; push_neg at hgt
        obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hcont0.continuousAt
          (w t₁ ⟨0, hK⟩ - 1) (by linarith)
        set u := t₁ - min (δ / 2) (t₁ / 2)
        have hu0 : 0 ≤ u := by dsimp only [u]; linarith [min_le_right (δ / 2) (t₁ / 2)]
        have hult : u < t₁ := by
          dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < t₁ / 2)]
        have hd : dist u t₁ < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [u]; linarith [min_le_left (δ / 2) (t₁ / 2)]
        have hu_ge : 1 ≤ w u ⟨0, hK⟩ := by
          have := hb hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
        exact absurd (csInf_le hS_bdd ⟨⟨hu0, le_trans hult.le ht₁S.1.2⟩, hu_ge⟩) (not_le.mpr hult)
      · by_contra hgt; push_neg at hgt
        exact absurd (csInf_le hS_bdd ⟨⟨hs.1, le_trans hlt.le ht₁S.1.2⟩, hgt.le⟩) (not_le.mpr hlt)
    have hwt₁_eq : w t₁ ⟨0, hK⟩ = 1 := le_antisymm (ht₁_le t₁ (Set.right_mem_Icc.mpr ht₁S.1.1)) ht₁S.2
    have ht₁_lt_inv : t₁ < 1 / (K : ℝ) := lt_of_le_of_ne ht₁S.1.2 fun heq => by
      have := ht₁_le sb (by rwa [heq]); linarith
    have hord₁ := staircase_all_K_gf_phase1_ordering hode hw0 ht₁S.1.1 (fun s hs _ => ht₁_le s hs)
    have hmono : MonotoneOn (fun s => (K : ℝ) * s - w s ⟨0, hK⟩) (Set.Icc 0 t₁) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
        (fun s _ => (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub (hode s ⟨0, hK⟩)).continuousAt.continuousWithinAt)
        (fun s _ => (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub (hode s ⟨0, hK⟩)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hsI : s ∈ Set.Icc 0 t₁ := interior_subset hs
          have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
            simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
          rw [(hlin.fun_sub (hode s ⟨0, hK⟩)).deriv]
          have hg := stairNegGrad_le_K_prev_d55 (hord₁ s hsI).1 ⟨0, hK⟩
          have hprev0 : stairPrevProd (w s) ⟨0, hK⟩ = 1 := by
            unfold stairPrevProd; exact Finset.prod_eq_one fun j _ => by simp
          rw [hprev0, mul_one] at hg; linarith
    have hle := hmono (Set.left_mem_Icc.mpr ht₁S.1.1) (Set.right_mem_Icc.mpr ht₁S.1.1) ht₁S.1.1
    simp only [mul_zero, hw0, sub_zero] at hle
    have hKt_lt : (K : ℝ) * t₁ < 1 := by
      have := mul_lt_mul_of_pos_left ht₁_lt_inv hKpos
      rwa [mul_one_div_cancel hKpos.ne'] at this
    linarith
  have hord := staircase_all_K_gf_phase1_ordering hode hw0 hinv_nn (fun s hs _ => hw0_le1 s hs)
  have hind : ∀ k : ℕ, ∀ hk : k < K, ∀ s ∈ Set.Icc (0 : ℝ) (1 / (K : ℝ)),
      w s ⟨k, hk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ k) / (2 : ℝ) ^ k ∧
      prefixProdW (w s) k ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1) - 1) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hmono : MonotoneOn (fun s => (K : ℝ) * s - w s ⟨0, hk⟩) (Set.Icc 0 (1 / (K : ℝ))) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (K : ℝ)))
          (fun s _ => (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub (hode s ⟨0, hk⟩)).continuousAt.continuousWithinAt)
          (fun s _ => (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub (hode s ⟨0, hk⟩)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc 0 (1 / (K : ℝ)) := interior_subset hs
            have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
            rw [(hlin.fun_sub (hode s ⟨0, hk⟩)).deriv]
            have hg := stairNegGrad_le_K_prev_d55 (hord s hsI).1 ⟨0, hk⟩
            have hprev0 : stairPrevProd (w s) ⟨0, hk⟩ = 1 := by
              unfold stairPrevProd; exact Finset.prod_eq_one fun j _ => by simp
            rw [hprev0, mul_one] at hg; linarith
      intro s hs
      have hle := hmono (Set.left_mem_Icc.mpr hinv_nn) hs hs.1
      simp only [mul_zero, hw0, sub_zero] at hle
      have hw_le : w s ⟨0, hk⟩ ≤ (K : ℝ) * s := by linarith
      refine ⟨by simpa using hw_le, ?_⟩
      rw [prefixProdW_zero_eq_d55 (w s) hk]
      simpa using hw_le
    | succ k ih =>
      intro hsk
      have hk : k < K := Nat.lt_of_succ_lt hsk
      set n : ℕ := 2 ^ (k + 1)
      have hn_pos : 0 < n := by dsimp only [n]; positivity
      have hn_cast : (n : ℝ) = (2 : ℝ) ^ (k + 1) := by dsimp only [n]; push_cast; rfl
      have hmono : MonotoneOn (fun s => ((K : ℝ) * s) ^ n / (2 : ℝ) ^ (k + 1) - w s ⟨k + 1, hsk⟩)
          (Set.Icc 0 (1 / (K : ℝ))) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (K : ℝ)))
          (fun s _ => (((((hasDerivAt_id s).const_mul (K : ℝ)).pow n).div_const _).fun_sub
            (hode s ⟨k + 1, hsk⟩)).continuousAt.continuousWithinAt)
          (fun s _ => (((((hasDerivAt_id s).const_mul (K : ℝ)).pow n).div_const _).fun_sub
            (hode s ⟨k + 1, hsk⟩)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hsI : s ∈ Set.Icc 0 (1 / (K : ℝ)) := interior_subset hs
            have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
            have hpow : HasDerivAt (fun u : ℝ => ((K : ℝ) * u) ^ n / (2 : ℝ) ^ (k + 1))
                ((K : ℝ) * ((K : ℝ) * s) ^ (n - 1)) s :=
              ((hlin.pow n).div_const ((2 : ℝ) ^ (k + 1))).congr_deriv (by
                rw [← hn_cast]
                have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
                field_simp [hn_ne])
            rw [(hpow.fun_sub (hode s ⟨k + 1, hsk⟩)).deriv]
            have hg := stairNegGrad_le_K_prev_d55 (hord s hsI).1 ⟨k + 1, hsk⟩
            have hprev_eq : stairPrevProd (w s) ⟨k + 1, hsk⟩ = prefixProdW (w s) k := by
              rw [← prodExcept_self_eq_prev_d55]
              exact prodExcept_succ_self_eq_prefix_d55 (w s) ⟨k, hk⟩ hsk
            rw [hprev_eq] at hg
            have hpk := (ih hk s hsI).2
            nlinarith
      intro s hs
      have hle := hmono (Set.left_mem_Icc.mpr hinv_nn) hs hs.1
      simp only [mul_zero, zero_pow hn_pos.ne', zero_div, hw0, sub_zero] at hle
      have hw_le : w s ⟨k + 1, hsk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) / (2 : ℝ) ^ (k + 1) := by
        dsimp only [n] at hle; linarith
      refine ⟨hw_le, ?_⟩
      have hfac : prefixProdW (w s) (k + 1) = w s ⟨k + 1, hsk⟩ * prefixProdW (w s) k := by
        simpa using prefixProdW_step_mul_d55 (w s) ⟨k + 1, hsk⟩ (by dsimp only; omega)
      rw [hfac]
      have hKs_nn : 0 ≤ (K : ℝ) * s := mul_nonneg hKpos.le hs.1
      have hden_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      have hw_le' : w s ⟨k + 1, hsk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) :=
        le_trans hw_le (div_le_self (pow_nonneg hKs_nn _) hden_ge1)
      have hpk := (ih hk s hs).2
      have hpk_nn : 0 ≤ prefixProdW (w s) k := (hord s hs).2.2 k |>.1
      calc w s ⟨k + 1, hsk⟩ * prefixProdW (w s) k
          ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) * ((K : ℝ) * s) ^ (2 ^ (k + 1) - 1) :=
            mul_le_mul hw_le' hpk hpk_nn (pow_nonneg hKs_nn _)
        _ = ((K : ℝ) * s) ^ (2 ^ (k + 1) + (2 ^ (k + 1) - 1)) := (pow_add _ _ _).symm
        _ = ((K : ℝ) * s) ^ (2 ^ (k + 2) - 1) := by
            congr 1
            have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
            have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
            omega
  intro t ht
  exact ⟨hw0_le1 t ht, fun i => ⟨(hord t ht).1 i |>.1, (hind i.val i.isLt t ht).1⟩⟩

/-! ### 6. Concrete Witnesses (`CONCRETE_INSTANCE`) -/

/-- **Concrete `K = 4` & `K = 5` Witness (`CONCRETE_INSTANCE`)**:
Instantiates all 5 general theorems explicitly:
1. `K = 4`: uniform upper bound `B = 6`, explicit lower bound `ε = 1 / 2592`, zero-hypothesis
   global convergence (`μ = 1/144`), and Phase-1 cascade barrier `3 * (w₀ / 3)^8 ≤ w₃`.
2. `K = 5`: at `t = 1/10 ∈ [0, 1/5]`, `w₄(1/10) ≤ 1 / 1048576`. -/
theorem d55_all_k_staircase_witness :
    (∀ {w : ℝ → Fin 4 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 4, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 4, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72)))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Set.Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∀ {w : ℝ → Fin 5 → ℝ},
      (∀ t : ℝ, ∀ i : Fin 5, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 5, w 0 i = 0) →
      w (1 / 10) 4 ≤ 1 / 1048576) := by
  constructor
  · intro w hode hw0
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    obtain ⟨hup, hconv, hL_lim, hw_lim⟩ := staircase_all_K_gf_zero_hyp_global_conv hode hw0
    have hlo := staircase_all_K_gf_uniform_lower (K := 4) (by norm_num) hode hw0
    have hlo_all : ∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4,
        (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6 := by
      have h4 := hlo.2.2.2
      have hB4 : Real.sqrt ((4 : ℕ) : ℝ) * (1 + Real.sqrt ((4 : ℕ) : ℝ)) = 6 := by
        rw [Nat.cast_ofNat, hsqrt4]; norm_num
      have hε4 : (1 : ℝ) / (2 * (6 : ℝ) ^ 4) = 1 / 2592 := by norm_num
      simpa only [hB4, hε4, show 4 - 1 = 3 by norm_num] using h4
    refine ⟨fun t ht i => ⟨(hup t ht i).1, le_trans (hup t ht i).2 (by
        have h1 : Real.sqrt ((i.val + 1 : ℕ) : ℝ) ≤ 2 := by
          rw [← hsqrt4]; exact Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)
        have h2 : 1 + Real.sqrt ((4 : ℕ) : ℝ) = 3 := by rw [Nat.cast_ofNat, hsqrt4]; norm_num
        rw [h2]; linarith)⟩,
      hlo_all, hconv, hL_lim, hw_lim,
      fun T hT hle1 s hs => ?_⟩
    have hb := (staircase_all_K_gf_quad_lower_barrier hode hw0 hT
      (fun u hu _ => hle1 u hu) s hs).2 3 (by norm_num)
    simpa using hb
  · intro w hode hw0
    have h := (staircase_all_K_gf_double_exp_upper (K := 5) (by norm_num) hode hw0
      (1 / 10) ⟨by norm_num, by norm_num⟩).2 4 |>.2
    norm_num at h; exact h

end TheoryLab.NNSubRiemannian.D55AllKStaircaseGlobalGF
