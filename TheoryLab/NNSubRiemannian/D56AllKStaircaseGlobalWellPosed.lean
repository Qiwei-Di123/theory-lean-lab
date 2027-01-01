import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D55AllKStaircaseGlobalGF

/-!
# D56 (`D-1` | `D40 × D41 × D50 × D53 × D55`):
# Unconditional All-`K` Staircase Global Forward-Time Picard–Lindelöf Well-Posedness,
# `FULL_TARGET` Global Convergence from Zero, and Sharp `K ≥ 2` Negative-Time Blowup Counterexample

Closes the exact formal gap discovered during `D55`'s Dual-Axis audit:
1. **Sharp `K = 1` vs. `K ≥ 2` Two-Sided ODE Boundary**:
   - `staircase_k1_global_twosided_exists`: At `K = 1`, `w(t) = 1 - exp(-t)` satisfies
     `w 0 = 0` and `∀ t : ℝ, HasDerivAt w (stairField 1 w t) t` (global on all of `ℝ`).
   - `staircase_all_K_ge2_no_global_twosided_ode_from_zero`: **Counterexample refuting the
     global two-sided `∀ t : ℝ` ODE hypothesis used in `D53` (`K = 2, 3`) and `D55` (`K ≥ 2`)!**
     For ALL `K ≥ 2`, NO function `w : ℝ → Fin K → ℝ` satisfies
     `w 0 = 0 ∧ ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t`,
     because sign-flipping `ψ_0(s) = -w_0(-s)`, `ψ_j(s) = w_j(-s)` (`j ≥ 1`) gives a positive-sign
     ODE whose product `z = ψ_0 ψ_1` satisfies `z' ≥ 2 z²` (by AM–GM) and blows up before `t = -3`.
2. **Explicit Hypercube Norm & Lipschitz Bounds (`∀ K : ℕ, 1 ≤ R`)**:
   - `stairField_norm_le_closedBall`: `‖stairField K w‖ ≤ K * (1 + R^K) * R^K` on `closedBall 0 R`.
   - `stairField_lipschitzOnWith_closedBall`: `LipschitzOnWith (K² * R^K * (1 + 2 R^K))` on `closedBall 0 R`.
3. **Unconditional Global Forward-Time Picard–Lindelöf Existence & Uniqueness (`∀ K : ℕ`)**:
   - `staircase_all_K_gf_exists_unique_forward`: Uses Mathlib's `IsPicardLindelof.of_time_independent`,
     `IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀`, `Nat.rec` gluing with uniform
     step `Δ = 1 / (stairFieldBound K (B + 1) + 1)`, finite-interval `L(t) ≤ L(0) = K/2` a priori
     confinement `0 ≤ w_i(t) ≤ √(i+1) (1 + √K) ≤ B`, and `ODE_solution_unique_of_mem_Icc_right`
     to construct the **unique** global forward-time trajectory `w` on `[0, ∞)` from `w 0 = 0`.
4. **Unconditional `FULL_TARGET` All-`K` Global Convergence & Profiles (`∀ K : ℕ`, ZERO `hode`!)**:
   - `staircase_all_K_gf_full_target`: Removes `hode`, `hnn`, `hbound`, `htail`, and `hL_hit`
     completely! Proves existence, uniqueness, uniform `[0, √(i+1)(1+√K)]` upper bound, explicit
     `stairLowerTime ε (K-1)` uniform lower bound `ε = 1/(2 B^K)`, finite-time `{L ≤ 1/8}` capture
     with `K`-independent `exp(-(t - T₀)/72)` decay (`μ = 1/144`), `L(t) → 0`, `w_i(t) → 1`,
     `K`-independent Phase-1 quadratic barrier `w_i²/3 ≤ w_{i+1}` & `3(w₀/3)^{2^i} ≤ w_i`,
     and small-time doubly-exponential upper profile `0 ≤ w_i(t) ≤ (K t)^{2^i} / 2^i` on `[0, 1/K]`.
5. **Concrete Non-Vacuous Witnesses (`d56_all_k_staircase_full_target_witness`)**:
   - `K = 1` two-sided existence; `K = 2, 3, 4` two-sided non-existence (finite negative-time blowup);
   - `K = 4` (`B = 6`, `ε = 1/2592`, `μ = 1/144`, `3(w₀/3)^8 ≤ w₃`) and `K = 5` (`w₄(1/10) ≤ 1/1048576`)
     **unconditional `∃` forward-time witnesses**.
-/

open scoped BigOperators NNReal
open Filter Topology Metric Set
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D40Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D55AllKStaircaseGlobalGF

namespace TheoryLab.NNSubRiemannian.D56AllKStaircaseGlobalWellPosed

/-- Unit-target `K`-staircase negative-gradient vector field on `Fin K → ℝ`. -/
def stairField (K : ℕ) (w : Fin K → ℝ) : Fin K → ℝ :=
  stairNegGrad (fun _ => 1) w

/-- Explicit uniform norm bound for `stairField K` on `closedBall 0 R` (`1 ≤ R`). -/
def stairFieldBound (K : ℕ) (R : ℝ) : ℝ :=
  (K : ℝ) * (1 + R ^ K) * R ^ K

/-- Explicit Lipschitz constant for `stairField K` on `closedBall 0 R` (`1 ≤ R`). -/
def stairFieldLip (K : ℕ) (R : ℝ) : ℝ :=
  (K : ℝ) ^ 2 * R ^ K * (1 + 2 * R ^ K)

/-! ### 0. Reusable Elementary Helpers -/

private lemma hasDerivAt_posPartSq_d56 (x : ℝ) :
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

private lemma hasDerivAt_posPartSq_comp_d56 {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun τ => (max 0 (g τ)) ^ 2) (2 * max 0 (g x) * g') x :=
  (hasDerivAt_posPartSq_d56 (g x)).comp x hg

private lemma prefixProdW_eq_mul_prodExcept_d56 {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K)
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

private lemma prefixProdW_step_mul_d56 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi : i.val ≠ 0) :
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

private lemma prefixProdW_zero_eq_d56 {K : ℕ} (w : Fin K → ℝ) (hK : 0 < K) :
    prefixProdW w 0 = w ⟨0, hK⟩ := by
  let z : Fin K := ⟨0, hK⟩
  unfold prefixProdW; rw [← Finset.prod_filter, Finset.prod_eq_single z]
  · intro j hj hne
    have hle : j.val ≤ 0 := (Finset.mem_filter.mp hj).2
    exact absurd (Fin.ext (by change j.val = 0; omega)) hne
  · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, le_refl 0⟩) h

private lemma prodExcept_self_eq_prev_d56 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) :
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

private lemma prodExcept_succ_self_eq_prefix_d56 {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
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

private lemma prodExcept_factor_prev_d56 {K : ℕ} (w : Fin K → ℝ) (i m : Fin K)
    (him : i.val ≤ m.val) :
    prodExcept w m.val i =
      stairPrevProd w i * ∏ j : Fin K, if i.val < j.val ∧ j.val ≤ m.val then w j else 1 := by
  unfold prodExcept stairPrevProd
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro j _
  by_cases h1 : j.val < i.val
  · have ha : j.val ≤ m.val ∧ j ≠ i := ⟨by omega, fun h => by have := congr_arg Fin.val h; omega⟩
    have hb : ¬ (i.val < j.val ∧ j.val ≤ m.val) := by omega
    simp only [if_pos ha, if_pos h1, if_neg hb, mul_one]
  · by_cases h2 : j.val = i.val
    · have hj : j = i := Fin.ext h2
      simp [hj]
    · have hgt : i.val < j.val := by omega
      by_cases h3 : j.val ≤ m.val
      · have ha : j.val ≤ m.val ∧ j ≠ i := ⟨h3, fun h => h2 (congr_arg Fin.val h)⟩
        have hb : i.val < j.val ∧ j.val ≤ m.val := ⟨hgt, h3⟩
        simp only [if_pos ha, if_neg h1, if_pos hb, one_mul]
      · simp only [show ¬(j.val ≤ m.val ∧ j ≠ i) by tauto, if_neg h1,
          show ¬(i.val < j.val ∧ j.val ≤ m.val) by tauto, ↓reduceIte, mul_one]

private lemma prefixProdW_ge_pow_d56 {K : ℕ} {w : Fin K → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (k : ℕ) (hk : k < K)
    (hw : ∀ j : Fin K, j.val ≤ k → ε ≤ w j) :
    ε ^ (k + 1) ≤ prefixProdW w k := by
  unfold prefixProdW
  rw [← Finset.prod_filter]
  set S := Finset.univ.filter (fun j : Fin K => j.val ≤ k)
  have hcard : S.card = k + 1 := by
    have hbij : S.card = (Finset.univ : Finset (Fin (k + 1))).card :=
      Finset.card_bij (fun (j : Fin K) (hj : j ∈ S) =>
        (⟨j.val, Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2⟩ : Fin (k + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa only [Fin.val_mk] using congr_arg Fin.val h))
        (fun a _ => ⟨⟨a.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ a.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  calc ε ^ (k + 1) = ∏ _j ∈ S, ε := by simp [hcard]
    _ ≤ ∏ j ∈ S, w j := Finset.prod_le_prod (fun _ _ => hε)
        (fun j hj => hw j (Finset.mem_filter.mp hj).2)

private lemma stairPrevProd_ge_pow_d56 {K : ℕ} {w : Fin K → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (i : Fin K) (hw : ∀ j : Fin K, j.val < i.val → ε ≤ w j) :
    ε ^ i.val ≤ stairPrevProd w i := by
  unfold stairPrevProd
  rw [← Finset.prod_filter]
  set S := Finset.univ.filter (fun j : Fin K => j.val < i.val)
  have hcard : S.card = i.val := by
    have hbij : S.card = (Finset.univ : Finset (Fin i.val)).card :=
      Finset.card_bij (fun (j : Fin K) (hj : j ∈ S) =>
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin i.val))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => Fin.ext (by simpa only [Fin.val_mk] using congr_arg Fin.val h))
        (fun a _ => ⟨⟨a.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩)
    simpa using hbij
  calc ε ^ i.val = ∏ _j ∈ S, ε := by simp [hcard]
    _ ≤ ∏ j ∈ S, w j := Finset.prod_le_prod (fun _ _ => hε)
        (fun j hj => hw j (Finset.mem_filter.mp hj).2)

private lemma prefixProdW_le_mul_pow_d56 {K : ℕ} {w : Fin K → ℝ} {B ε : ℝ}
    (hB : 1 ≤ B) (hw_nn : ∀ j : Fin K, 0 ≤ w j) (hw_hi : ∀ j : Fin K, w j ≤ B)
    (i m : Fin K) (him : i.val ≤ m.val) (hwi : w i ≤ ε) :
    prefixProdW w m.val ≤ ε * B ^ K := by
  rw [prefixProdW_eq_mul_prodExcept_d56 w m.val i him]
  have hq_nn : 0 ≤ prodExcept w m.val i := prodExcept_nonneg_of_nonneg hw_nn m.val i
  have hq_le : prodExcept w m.val i ≤ B ^ K := by
    unfold prodExcept; rw [← Finset.prod_filter]
    set S := Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)
    calc ∏ j ∈ S, w j ≤ ∏ _j ∈ S, B :=
          Finset.prod_le_prod (fun j _ => hw_nn j) (fun j _ => hw_hi j)
      _ = B ^ S.card := by simp
      _ ≤ B ^ K := pow_le_pow_right₀ hB (le_trans (Finset.card_le_univ _) (by simp))
  exact mul_le_mul hwi hq_le hq_nn (le_trans (hw_nn i) hwi)

private lemma stairNegGrad_ge_single_term_d56 {K : ℕ} {w : Fin K → ℝ}
    (hw_nn : ∀ j : Fin K, 0 ≤ w j) (i : Fin K)
    (hp_le : ∀ m : Fin K, i.val ≤ m.val → prefixProdW w m.val ≤ 1 / 2) :
    (1 / 2 : ℝ) * prodExcept w i.val i ≤ stairField K w i := by
  unfold stairField stairNegGrad; rw [← Finset.sum_filter]
  have hmem : i ∈ Finset.univ.filter (fun m : Fin K => i.val ≤ m.val) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_refl _⟩
  have hsingle := Finset.single_le_sum
    (f := fun m : Fin K => (1 - prefixProdW w m.val) * prodExcept w m.val i)
    (fun m hm => mul_nonneg (by linarith [hp_le m (Finset.mem_filter.mp hm).2])
      (prodExcept_nonneg_of_nonneg hw_nn m.val i))
    hmem
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [hp_le i (le_refl _)])
    (prodExcept_nonneg_of_nonneg hw_nn i.val i)) hsingle

private lemma stairNegGrad_le_K_prev_d56 {K : ℕ} {w : Fin K → ℝ}
    (hw : ∀ j : Fin K, 0 ≤ w j ∧ w j ≤ 1) (i : Fin K) :
    stairField K w i ≤ (K : ℝ) * stairPrevProd w i := by
  unfold stairField stairNegGrad
  have hterm : ∀ m : Fin K,
      (if i.val ≤ m.val then (1 - prefixProdW w m.val) * prodExcept w m.val i else 0) ≤
        stairPrevProd w i := fun m => by
    have hprev_nn : 0 ≤ stairPrevProd w i :=
      Finset.prod_nonneg fun j _ => by split_ifs; exact (hw j).1; exact zero_le_one
    by_cases h : i.val ≤ m.val
    · simp only [h, ↓reduceIte]
      have hp_nn : 0 ≤ prefixProdW w m.val := prefixProdW_nonneg_of_nonneg (fun j => (hw j).1) m.val
      have hfac := prodExcept_factor_prev_d56 w i m h
      have htail_le : (∏ j : Fin K, if i.val < j.val ∧ j.val ≤ m.val then w j else 1) ≤ 1 :=
        Finset.prod_le_one (fun j _ => by split_ifs; exact (hw j).1; exact zero_le_one)
          (fun j _ => by split_ifs; exact (hw j).2; exact le_rfl)
      have hq_nn : 0 ≤ prodExcept w m.val i := prodExcept_nonneg_of_nonneg (fun j => (hw j).1) m.val i
      have hq_le : prodExcept w m.val i ≤ stairPrevProd w i := by
        rw [hfac]; exact mul_le_of_le_one_right hprev_nn htail_le
      calc (1 - prefixProdW w m.val) * prodExcept w m.val i
          ≤ 1 * prodExcept w m.val i := mul_le_mul_of_nonneg_right (by linarith) hq_nn
        _ = prodExcept w m.val i := one_mul _
        _ ≤ stairPrevProd w i := hq_le
    · simp only [h, ↓reduceIte]; exact hprev_nn
  calc ∑ m : Fin K, (if i.val ≤ m.val then (1 - prefixProdW w m.val) * prodExcept w m.val i else 0)
      ≤ ∑ _m : Fin K, stairPrevProd w i := Finset.sum_le_sum fun m _ => hterm m
    _ = (K : ℝ) * stairPrevProd w i := by simp

private lemma prefixProdW_continuousOn_d56 {K : ℕ} {w : ℝ → Fin K → ℝ} {s : Set ℝ}
    (hcont : ∀ i : Fin K, ContinuousOn (fun t => w t i) s) (m : ℕ) :
    ContinuousOn (fun t => prefixProdW (w t) m) s := by
  unfold prefixProdW
  refine continuousOn_finset_prod _ fun j _ => ?_
  by_cases h : j.val ≤ m
  · simp only [h, ↓reduceIte]; exact hcont j
  · simp only [h, ↓reduceIte]; exact continuousOn_const

private lemma stairField_continuous_d56 {K : ℕ} (i : Fin K) :
    Continuous (fun w : Fin K → ℝ => stairField K w i) := by
  unfold stairField stairNegGrad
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

private lemma staircaseLoss_continuous_d56 {K : ℕ} :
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

private lemma hasDerivAt_loss_d56 {K : ℕ} {w : ℝ → Fin K → ℝ} {t : ℝ}
    (hd : ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t) :
    HasDerivAt (fun τ => staircaseLoss (fun _ => 1) (w τ))
      (- ∑ i : Fin K, (stairField K (w t) i) ^ 2) t :=
  (hasDerivAt_staircaseLoss_comp (fun _ => 1) hd).congr_deriv (by
    congr 1; exact Finset.sum_congr rfl fun _ _ => by dsimp only [stairField]; ring)

private lemma hasDerivWithinAt_glue_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g f' g' : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hmatch : f b = g b) (hf'b : f' b = g' b)
    (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hg : ∀ t ∈ Icc b c, HasDerivWithinAt g (g' t) (Icc b c) t) :
    let h : ℝ → E := fun t => if t ≤ b then f t else g t
    ∀ t ∈ Icc a c, HasDerivWithinAt h (if t ≤ b then f' t else g' t) (Icc a c) t := by
  intro h t ht
  rcases lt_trichotomy t b with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hf_ac : HasDerivWithinAt f (f' t) (Icc a c) t :=
      (hf t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hxc.1, hx.le⟩)
    exact hf_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx
      simp [h, (mem_Iio.mp hx).le]) (by simp [h, hlt.le])
  · simp only [le_refl, ↓reduceIte]
    have h1 : HasDerivWithinAt h (f' t) (Icc a t) t :=
      (hf t ⟨hab, le_rfl⟩).congr (fun x hx => by simp [h, hx.2]) (by simp [h])
    have h2 : HasDerivWithinAt h (f' t) (Icc t c) t := by
      rw [hf'b]
      refine (hg t ⟨le_rfl, hbc⟩).congr (fun x hx => ?_) (by simp [h, hmatch])
      by_cases hxb : x ≤ t
      · have : x = t := le_antisymm hxb hx.1; subst this; simp [h, hmatch]
      · simp [h, hxb]
    simpa [Icc_union_Icc_eq_Icc hab hbc] using h1.union h2
  · simp only [not_le.mpr hgt, ↓reduceIte]
    have hg_ac : HasDerivWithinAt g (g' t) (Icc a c) t :=
      (hg t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with x hx hxc
        exact ⟨hx.le, hxc.2⟩)
    exact hg_ac.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx
      simp [h, not_le.mpr (mem_Ioi.mp hx)]) (by simp [h, not_le.mpr hgt])

/-! ### 1. Explicit Hypercube Norm & Lipschitz Bounds (`∀ K : ℕ, 1 ≤ R`) -/

private lemma finset_prod_abs_le_pow {α : Type*} (S : Finset α) {u : α → ℝ} {R : ℝ}
    (_hR : 1 ≤ R) (hu : ∀ j ∈ S, |u j| ≤ R) :
    |∏ j ∈ S, u j| ≤ R ^ S.card := by
  rw [Finset.abs_prod]
  calc ∏ j ∈ S, |u j| ≤ ∏ _j ∈ S, R := Finset.prod_le_prod (fun _ _ => abs_nonneg _) hu
    _ = R ^ S.card := by simp

private lemma finset_prod_sub_abs_le {α : Type*} [DecidableEq α] (S : Finset α)
    {u v : α → ℝ} {R D : ℝ} (hR : 1 ≤ R) (hD : 0 ≤ D)
    (hu : ∀ j ∈ S, |u j| ≤ R) (hv : ∀ j ∈ S, |v j| ≤ R)
    (huv : ∀ j ∈ S, |u j - v j| ≤ D) :
    |∏ j ∈ S, u j - ∏ j ∈ S, v j| ≤ (S.card : ℝ) * R ^ S.card * D := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hua := hu a (Finset.mem_insert_self a s)
    have hva := hv a (Finset.mem_insert_self a s)
    have huva := huv a (Finset.mem_insert_self a s)
    have hpu := finset_prod_abs_le_pow s hR (fun j hj => hu j (Finset.mem_insert_of_mem hj))
    have hsub := ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))
      (fun j hj => hv j (Finset.mem_insert_of_mem hj))
      (fun j hj => huv j (Finset.mem_insert_of_mem hj))
    have hsplit : u a * (∏ j ∈ s, u j) - v a * (∏ j ∈ s, v j) =
        (u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - (∏ j ∈ s, v j)) := by ring
    rw [hsplit]
    have hpow_le : R ^ s.card ≤ R ^ (s.card + 1) :=
      pow_le_pow_right₀ hR (Nat.le_succ _)
    calc |(u a - v a) * (∏ j ∈ s, u j) + v a * ((∏ j ∈ s, u j) - (∏ j ∈ s, v j))|
        ≤ |(u a - v a) * (∏ j ∈ s, u j)| + |v a * ((∏ j ∈ s, u j) - (∏ j ∈ s, v j))| :=
          abs_add_le _ _
      _ = |u a - v a| * |∏ j ∈ s, u j| + |v a| * |(∏ j ∈ s, u j) - (∏ j ∈ s, v j)| := by
          rw [abs_mul, abs_mul]
      _ ≤ D * R ^ s.card + R * ((s.card : ℝ) * R ^ s.card * D) := by gcongr
      _ = D * R ^ s.card + (s.card : ℝ) * R ^ (s.card + 1) * D := by rw [pow_succ]; ring
      _ ≤ D * R ^ (s.card + 1) + (s.card : ℝ) * R ^ (s.card + 1) * D := by gcongr
      _ = ((s.card + 1 : ℕ) : ℝ) * R ^ (s.card + 1) * D := by push_cast; ring

/-- Explicit sup-norm bound for `stairField K` on `closedBall (0 : Fin K → ℝ) R` (`1 ≤ R`). -/
theorem stairField_norm_le_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {w : Fin K → ℝ} (hw : w ∈ closedBall (0 : Fin K → ℝ) R) :
    ‖stairField K w‖ ≤ stairFieldBound K R := by
  have hw_i : ∀ j : Fin K, |w j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm w j) (mem_closedBall_zero_iff.mp hw)
  have hbd_nn : 0 ≤ stairFieldBound K R := by unfold stairFieldBound; positivity
  refine (pi_norm_le_iff_of_nonneg hbd_nn).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  unfold stairField stairNegGrad stairFieldBound
  calc |∑ m : Fin K, if i.val ≤ m.val then (1 - prefixProdW w m.val) * prodExcept w m.val i else 0|
      ≤ ∑ m : Fin K, |if i.val ≤ m.val then (1 - prefixProdW w m.val) * prodExcept w m.val i else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin K, (1 + R ^ K) * R ^ K := Finset.sum_le_sum fun m _ => by
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte, abs_mul]
          have hp : |prefixProdW w m.val| ≤ R ^ K := by
            unfold prefixProdW; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow _ hR fun j _ => hw_i j)
              (pow_le_pow_right₀ hR (le_trans (Finset.card_le_univ _) (by simp)))
          have hq : |prodExcept w m.val i| ≤ R ^ K := by
            unfold prodExcept; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow _ hR fun j _ => hw_i j)
              (pow_le_pow_right₀ hR (le_trans (Finset.card_le_univ _) (by simp)))
          have h1p : |1 - prefixProdW w m.val| ≤ 1 + R ^ K :=
            le_trans (abs_sub 1 _) (by rw [abs_one]; linarith)
          exact mul_le_mul h1p hq (abs_nonneg _) (by positivity)
        · simp only [h, ↓reduceIte, abs_zero]; positivity
    _ = (K : ℝ) * (1 + R ^ K) * R ^ K := by simp [mul_assoc]

/-- Explicit Lipschitz constant for `stairField K` on `closedBall (0 : Fin K → ℝ) R` (`1 ≤ R`). -/
theorem stairField_lipschitzOnWith_closedBall {K : ℕ} {R : ℝ} (hR : 1 ≤ R) :
    LipschitzOnWith ⟨stairFieldLip K R, by unfold stairFieldLip; positivity⟩
      (stairField K) (closedBall (0 : Fin K → ℝ) R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
  have hu_i : ∀ j : Fin K, |u j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm u j) (mem_closedBall_zero_iff.mp hu)
  have hv_i : ∀ j : Fin K, |v j| ≤ R := fun j =>
    le_trans (norm_le_pi_norm v j) (mem_closedBall_zero_iff.mp hv)
  set D : ℝ := dist u v
  have hD_nn : 0 ≤ D := dist_nonneg
  have huv_i : ∀ j : Fin K, |u j - v j| ≤ D := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist u v j
  have hlip_nn : 0 ≤ stairFieldLip K R := by unfold stairFieldLip; positivity
  refine (dist_pi_le_iff (mul_nonneg hlip_nn hD_nn)).mpr fun i => ?_
  rw [Real.dist_eq]
  unfold stairField stairNegGrad stairFieldLip
  rw [← Finset.sum_sub_distrib]
  calc |∑ m : Fin K,
        ((if i.val ≤ m.val then (1 - prefixProdW u m.val) * prodExcept u m.val i else 0) -
         (if i.val ≤ m.val then (1 - prefixProdW v m.val) * prodExcept v m.val i else 0))|
      ≤ ∑ m : Fin K,
        |(if i.val ≤ m.val then (1 - prefixProdW u m.val) * prodExcept u m.val i else 0) -
         (if i.val ≤ m.val then (1 - prefixProdW v m.val) * prodExcept v m.val i else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin K, (K : ℝ) * R ^ K * (1 + 2 * R ^ K) * D := Finset.sum_le_sum fun m _ => by
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte]
          have hcard_p : (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card ≤ K :=
            le_trans (Finset.card_le_univ _) (by simp)
          have hcard_q : (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card ≤ K :=
            le_trans (Finset.card_le_univ _) (by simp)
          have hpv_abs : |prefixProdW v m.val| ≤ R ^ K := by
            unfold prefixProdW; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow _ hR fun j _ => hv_i j)
              (pow_le_pow_right₀ hR hcard_p)
          have hqu_abs : |prodExcept u m.val i| ≤ R ^ K := by
            unfold prodExcept; rw [← Finset.prod_filter]
            exact le_trans (finset_prod_abs_le_pow _ hR fun j _ => hu_i j)
              (pow_le_pow_right₀ hR hcard_q)
          have hdp : |prefixProdW u m.val - prefixProdW v m.val| ≤ (K : ℝ) * R ^ K * D := by
            unfold prefixProdW; rw [← Finset.prod_filter, ← Finset.prod_filter]
            refine le_trans (finset_prod_sub_abs_le _ hR hD_nn
              (fun j _ => hu_i j) (fun j _ => hv_i j) (fun j _ => huv_i j)) ?_
            have hc : ((Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast hcard_p
            have hpw : R ^ (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val)).card ≤ R ^ K :=
              pow_le_pow_right₀ hR hcard_p
            gcongr
          have hdq : |prodExcept u m.val i - prodExcept v m.val i| ≤ (K : ℝ) * R ^ K * D := by
            unfold prodExcept; rw [← Finset.prod_filter, ← Finset.prod_filter]
            refine le_trans (finset_prod_sub_abs_le _ hR hD_nn
              (fun j _ => hu_i j) (fun j _ => hv_i j) (fun j _ => huv_i j)) ?_
            have hc : ((Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast hcard_q
            have hpw : R ^ (Finset.univ.filter (fun j : Fin K => j.val ≤ m.val ∧ j ≠ i)).card ≤ R ^ K :=
              pow_le_pow_right₀ hR hcard_q
            gcongr
          have hsplit : (1 - prefixProdW u m.val) * prodExcept u m.val i -
              (1 - prefixProdW v m.val) * prodExcept v m.val i =
              -(prefixProdW u m.val - prefixProdW v m.val) * prodExcept u m.val i +
              (1 - prefixProdW v m.val) * (prodExcept u m.val i - prodExcept v m.val i) := by ring
          rw [hsplit]
          have h1v : |1 - prefixProdW v m.val| ≤ 1 + R ^ K :=
            le_trans (abs_sub 1 _) (by rw [abs_one]; linarith)
          calc |-(prefixProdW u m.val - prefixProdW v m.val) * prodExcept u m.val i +
                (1 - prefixProdW v m.val) * (prodExcept u m.val i - prodExcept v m.val i)|
              ≤ |prefixProdW u m.val - prefixProdW v m.val| * |prodExcept u m.val i| +
                |1 - prefixProdW v m.val| * |prodExcept u m.val i - prodExcept v m.val i| := by
                refine le_trans (abs_add_le _ _) ?_; rw [abs_mul, abs_neg, abs_mul]
            _ ≤ ((K : ℝ) * R ^ K * D) * R ^ K + (1 + R ^ K) * ((K : ℝ) * R ^ K * D) := by gcongr
            _ = (K : ℝ) * R ^ K * (1 + 2 * R ^ K) * D := by ring
        · simp only [h, ↓reduceIte, sub_self, abs_zero]; positivity
    _ = (K : ℝ) ^ 2 * R ^ K * (1 + 2 * R ^ K) * D := by simp; ring

/-! ### 2. Sharp `K = 1` vs. `K ≥ 2` Two-Sided Global ODE Boundary -/

/-- **Sharp `K = 1` Two-Sided Existence**: for `K = 1`, `w(t) = fun _ => 1 - exp(-t)` exists
globally on ALL of `ℝ` (contrast with `staircase_all_K_ge2_no_global_twosided_ode_from_zero`). -/
theorem staircase_k1_global_twosided_exists :
    ∃ w : ℝ → Fin 1 → ℝ,
      (∀ i : Fin 1, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin 1, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t) := by
  refine ⟨fun t _ => 1 - Real.exp (-t), fun _ => by simp, fun t i => ?_⟩
  have hi : i = 0 := Fin.ext (by omega)
  subst hi
  have hd : HasDerivAt (fun τ : ℝ => 1 - Real.exp (-τ)) (Real.exp (-t)) t := by
    have h1 := ((hasDerivAt_neg t).exp).const_sub 1
    simpa only [neg_neg, mul_neg, mul_one] using h1
  refine hd.congr_deriv ?_
  unfold stairField stairNegGrad prefixProdW prodExcept
  simp

/-- **COUNTEREXAMPLE (Finite Negative-Time Blowup for ALL `K ≥ 2`)**:
Refutes the global two-sided `∀ t : ℝ` ODE existence hypothesis used in `D53` (`K = 2, 3`) and
`D55` (`K ≥ 2`). Starting from `w 0 = 0`, NO function `w : ℝ → Fin K → ℝ` satisfies the
unit-target `K`-staircase gradient-flow ODE for all `t : ℝ` (backward time blows up before `t = -3`). -/
theorem staircase_all_K_ge2_no_global_twosided_ode_from_zero {K : ℕ} (hK : 2 ≤ K) :
    ¬ ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairField K (w t) i) t) := by
  rintro ⟨w, hw0, hode⟩
  let ψ : ℝ → Fin K → ℝ := fun s j => if j.val = 0 then -w (-s) j else w (-s) j
  have hψ0 : ∀ j : Fin K, ψ 0 j = 0 := fun j => by
    dsimp only [ψ]; simp [hw0 j]
  have hψ_ode : ∀ s : ℝ, ∀ j : Fin K,
      HasDerivAt (fun τ => ψ τ j)
        (∑ m : Fin K, if j.val ≤ m.val
          then (1 + prefixProdW (ψ s) m.val) * prodExcept (ψ s) m.val j else 0) s := by
    intro s j
    have hcomp : HasDerivAt (fun τ => w (-τ) j) (-stairField K (w (-s)) j) s :=
      ((hode (-s) j).comp s (hasDerivAt_neg s)).congr_deriv (by ring)
    have hprod_flip : ∀ m : Fin K, j.val ≤ m.val →
        prefixProdW (w (-s)) m.val = -prefixProdW (ψ s) m.val := fun m _ => by
      let z0 : Fin K := ⟨0, by omega⟩
      have h0 := prefixProdW_eq_mul_prodExcept_d56 (w (-s)) m.val z0 (Nat.zero_le _)
      have h0' := prefixProdW_eq_mul_prodExcept_d56 (ψ s) m.val z0 (Nat.zero_le _)
      rw [h0, h0']
      have hqeq : prodExcept (w (-s)) m.val z0 = prodExcept (ψ s) m.val z0 := by
        unfold prodExcept; apply Finset.prod_congr rfl; intro r _
        by_cases hr : r.val ≤ m.val ∧ r ≠ z0
        · have hr0 : r.val ≠ 0 := fun h => hr.2 (Fin.ext h)
          simp only [if_pos hr, ψ, if_neg hr0]
        · simp only [if_neg hr]
      have hz0 : ψ s z0 = -w (-s) z0 := by simp [ψ, z0]
      rw [hqeq, hz0]; ring
    by_cases hj0 : j.val = 0
    · have hd : HasDerivAt (fun τ => ψ τ j) (stairField K (w (-s)) j) s := by
        simpa [ψ, hj0] using hcomp.neg
      refine hd.congr_deriv ?_
      unfold stairField stairNegGrad
      apply Finset.sum_congr rfl; intro m _
      by_cases hjm : j.val ≤ m.val
      · simp only [hjm, ↓reduceIte, hprod_flip m hjm, sub_neg_eq_add]
        congr 1; unfold prodExcept; apply Finset.prod_congr rfl; intro r _
        by_cases hr : r.val ≤ m.val ∧ r ≠ j
        · have hr0 : r.val ≠ 0 := fun h => hr.2 (Fin.ext (by omega))
          simp only [if_pos hr, ψ, if_neg hr0]
        · simp only [if_neg hr]
      · simp [hjm]
    · have hd : HasDerivAt (fun τ => ψ τ j) (-stairField K (w (-s)) j) s := by
        simpa [ψ, hj0] using hcomp
      refine hd.congr_deriv ?_
      unfold stairField stairNegGrad
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro m _
      by_cases hjm : j.val ≤ m.val
      · simp only [hjm, ↓reduceIte, hprod_flip m hjm, sub_neg_eq_add]
        let z0 : Fin K := ⟨0, by omega⟩
        have hz0_mem : z0 ∈ Finset.univ.filter (fun r : Fin K => r.val ≤ m.val ∧ r ≠ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _,
            fun h => hj0 (by have := congr_arg Fin.val h; exact this.symm)⟩
        have hqflip : prodExcept (w (-s)) m.val j = -prodExcept (ψ s) m.val j := by
          unfold prodExcept; rw [← Finset.prod_filter, ← Finset.prod_filter]
          rw [← Finset.mul_prod_erase _ _ hz0_mem, ← Finset.mul_prod_erase _ _ hz0_mem]
          have hz0 : ψ s z0 = -w (-s) z0 := by simp [ψ, z0]
          have hrest :
              ∏ r ∈ (Finset.univ.filter (fun r : Fin K => r.val ≤ m.val ∧ r ≠ j)).erase z0, w (-s) r =
              ∏ r ∈ (Finset.univ.filter (fun r : Fin K => r.val ≤ m.val ∧ r ≠ j)).erase z0, ψ s r := by
            apply Finset.prod_congr rfl; intro r hr
            have hrne : r ≠ z0 := (Finset.mem_erase.mp hr).1
            have hr0 : r.val ≠ 0 := fun h => hrne (Fin.ext h)
            simp [ψ, hr0]
          rw [hz0, hrest]; ring
        rw [hqflip]; ring
      · simp [hjm]
  have hψ_cont : ∀ j : Fin K, Continuous (fun s => ψ s j) := fun j =>
    continuous_iff_continuousAt.mpr fun s => (hψ_ode s j).continuousAt
  -- Step 1: Small-time strict positivity `∀ j, 0 < ψ δ j` for some `δ ∈ (0, 1]`.
  set ε : ℝ := min (1 / 2) (1 / (8 * (K : ℝ)))
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hKε : (K : ℝ) * ε ≤ 1 / 8 := by
    have h1 : ε ≤ 1 / (8 * (K : ℝ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hKpos.le
    calc (K : ℝ) * ε ≤ (K : ℝ) * (1 / (8 * (K : ℝ))) := h2
      _ = 1 / 8 := by field_simp [hKpos.ne']
  have hev_all : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j : Fin K, |ψ s j| < ε := by
    rw [Filter.eventually_all]
    intro j
    have hc := (hψ_cont j).continuousAt (x := 0)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δj, hδj, hbj⟩ := hc ε hε_pos
    exact Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδj) fun s hs => by
      have := hbj hs; rw [Real.dist_eq, hψ0 j, sub_zero] at this; exact this
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  set δ : ℝ := min (δ₀ / 2) 1
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hsmall : ∀ s ∈ Icc (0 : ℝ) δ, ∀ j : Fin K, |ψ s j| ≤ ε := fun s hs j => by
    have hdist : dist s 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2, min_le_left (δ₀ / 2) 1]
    exact (hδ₀ s hdist j).le
  have hψ_bracket_lb : ∀ s ∈ Icc (0 : ℝ) δ, ∀ j : Fin K,
      (1 / 4 : ℝ) ≤ ∑ m : Fin K, if j.val ≤ m.val
        then (1 + prefixProdW (ψ s) m.val) *
          ∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1
        else 0 := fun s hs j => by
    have hP_abs : ∀ m : Fin K, |prefixProdW (ψ s) m.val| ≤ 1 / 2 := fun m => by
      unfold prefixProdW; rw [← Finset.prod_filter]
      have hcard : (Finset.univ.filter (fun r : Fin K => r.val ≤ m.val)).Nonempty :=
        ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      calc |∏ r ∈ Finset.univ.filter (fun r : Fin K => r.val ≤ m.val), ψ s r|
          ≤ ε ^ (Finset.univ.filter (fun r : Fin K => r.val ≤ m.val)).card := by
            rw [Finset.abs_prod]
            calc ∏ r ∈ _, |ψ s r| ≤ ∏ _r ∈ _, ε :=
                  Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun r _ => hsmall s hs r)
              _ = ε ^ _ := by simp
        _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le (by linarith) (Finset.card_pos.mpr hcard)
        _ ≤ 1 / 2 := by simpa using hε_le_half
    have hsum_eq : (∑ m : Fin K, if j.val ≤ m.val
        then (1 + prefixProdW (ψ s) m.val) *
          ∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1
        else 0) =
      (1 + prefixProdW (ψ s) j.val) +
      ∑ m ∈ Finset.univ.filter (fun m : Fin K => j.val < m.val),
        (1 + prefixProdW (ψ s) m.val) *
          ∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1 := by
      rw [← Finset.sum_filter]
      have hmem : j ∈ Finset.univ.filter (fun m : Fin K => j.val ≤ m.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      · have hemp : (∏ r : Fin K, if j.val < r.val ∧ r.val ≤ j.val then ψ s r else 1) = 1 :=
          Finset.prod_eq_one fun r _ => by simp
        rw [hemp, mul_one]
      · apply Finset.sum_congr
        · ext m; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hle⟩; have : m.val ≠ j.val := fun h => hne (Fin.ext h); omega
          · intro hlt; exact ⟨fun h => by have := congr_arg Fin.val h; omega, hlt.le⟩
        · intro _ _; rfl
    rw [hsum_eq]
    have hhead : (1 / 2 : ℝ) ≤ 1 + prefixProdW (ψ s) j.val := by
      linarith [(abs_le.mp (hP_abs j)).1]
    have htail_abs : |∑ m ∈ Finset.univ.filter (fun m : Fin K => j.val < m.val),
        (1 + prefixProdW (ψ s) m.val) *
          ∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1| ≤
        (K : ℝ) * (2 * ε) := by
      calc |∑ m ∈ _, _| ≤ ∑ m ∈ _, |(1 + prefixProdW (ψ s) m.val) *
            ∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.univ.filter (fun m : Fin K => j.val < m.val), (2 * ε) :=
            Finset.sum_le_sum fun m hm => by
              have hlt : j.val < m.val := (Finset.mem_filter.mp hm).2
              rw [abs_mul]
              have h1 : |1 + prefixProdW (ψ s) m.val| ≤ 2 :=
                le_trans (abs_add_le 1 _) (by rw [abs_one]; linarith [hP_abs m])
              have h2 : |∏ r : Fin K, if j.val < r.val ∧ r.val ≤ m.val then ψ s r else 1| ≤ ε := by
                rw [← Finset.prod_filter, Finset.abs_prod]
                have hne : (Finset.univ.filter (fun r : Fin K => j.val < r.val ∧ r.val ≤ m.val)).Nonempty :=
                  ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_rfl⟩⟩
                calc ∏ r ∈ _, |ψ s r| ≤ ∏ _r ∈ _, ε :=
                      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun r _ => hsmall s hs r)
                  _ = ε ^ _ := by simp
                  _ ≤ ε ^ 1 := pow_le_pow_of_le_one hε_pos.le (by linarith) (Finset.card_pos.mpr hne)
                  _ = ε := pow_one ε
              exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = ((Finset.univ.filter (fun m : Fin K => j.val < m.val)).card : ℝ) * (2 * ε) := by simp
        _ ≤ (K : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast le_trans (Finset.card_le_univ _) (by simp)) (by linarith)
    linarith [(abs_le.mp htail_abs).1]
  have hψ_pos_small : ∀ k : ℕ, ∀ hk : k < K, ∀ s ∈ Ioc (0 : ℝ) δ, 0 < ψ s ⟨k, hk⟩ := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk s hs
      have hmono : StrictMonoOn (fun τ => ψ τ ⟨k, hk⟩) (Icc 0 δ) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (hψ_cont ⟨k, hk⟩).continuousOn fun τ hτ => by
          have hτo : τ ∈ Ioo 0 δ := by rwa [interior_Icc] at hτ
          rw [(hψ_ode τ ⟨k, hk⟩).deriv]
          have hfac : (∑ m : Fin K, if k ≤ m.val
              then (1 + prefixProdW (ψ τ) m.val) * prodExcept (ψ τ) m.val ⟨k, hk⟩ else 0) =
            stairPrevProd (ψ τ) ⟨k, hk⟩ *
              ∑ m : Fin K, if k ≤ m.val
                then (1 + prefixProdW (ψ τ) m.val) *
                  ∏ r : Fin K, if k < r.val ∧ r.val ≤ m.val then ψ τ r else 1
                else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
            by_cases hm : k ≤ m.val
            · simp only [if_pos hm]
              rw [prodExcept_factor_prev_d56 (ψ τ) ⟨k, hk⟩ m hm]; ring
            · simp only [if_neg hm, mul_zero]
          dsimp only at hfac ⊢
          rw [hfac]
          have hprev_pos : 0 < stairPrevProd (ψ τ) ⟨k, hk⟩ :=
            Finset.prod_pos fun r _ => by
              by_cases hr : r.val < k
              · simp only [if_pos hr]
                exact ih r.val hr r.isLt τ ⟨hτo.1, hτo.2.le⟩
              · simp only [if_neg hr, zero_lt_one]
          exact mul_pos hprev_pos (by linarith [hψ_bracket_lb τ ⟨hτo.1.le, hτo.2.le⟩ ⟨k, hk⟩])
      have hlt := hmono (Set.left_mem_Icc.mpr hδ_pos.le) ⟨hs.1.le, hs.2⟩ hs.1
      dsimp only at hlt; rwa [hψ0] at hlt
  have hψ_δ_pos : ∀ j : Fin K, 0 < ψ δ j := fun j =>
    hψ_pos_small j.val j.isLt δ ⟨hδ_pos, le_rfl⟩
  -- Step 2: Nonnegativity on `[0, 3]` via first-exit contradiction on `[δ, 3]`.
  have hψ_nn_03 : ∀ s ∈ Icc (0 : ℝ) 3, ∀ j : Fin K, 0 ≤ ψ s j := by
    have hnn_d3 : ∀ s ∈ Icc δ 3, ∀ j : Fin K, 0 ≤ ψ s j := by
      by_contra hnot; push_neg at hnot
      obtain ⟨sb, hsb, jb, hjb_neg⟩ := hnot
      set S : Set ℝ := {s ∈ Icc δ 3 | ∃ j : Fin K, ψ s j ≤ 0}
      have hS_closed : IsClosed S :=
        isClosed_Icc.inter (by
          have hcl : IsClosed (⋃ j : Fin K, {s : ℝ | ψ s j ≤ (0 : ℝ)}) :=
            isClosed_iUnion_of_finite fun j => isClosed_le (hψ_cont j) continuous_const
          convert hcl using 1
          ext s
          change (∃ j : Fin K, ψ s j ≤ (0 : ℝ)) ↔ s ∈ ⋃ j : Fin K, {s : ℝ | ψ s j ≤ (0 : ℝ)}
          rw [Set.mem_iUnion]; rfl)
      have hS_bdd : BddBelow S := ⟨δ, fun _ hs => hs.1.1⟩
      set s₁ : ℝ := sInf S
      have hs₁S : s₁ ∈ S := hS_closed.csInf_mem ⟨sb, hsb, jb, hjb_neg.le⟩ hS_bdd
      have hs₁_gt : δ < s₁ := lt_of_le_of_ne hs₁S.1.1 fun heq => by
        obtain ⟨j, hj⟩ := hs₁S.2; rw [← heq] at hj; linarith [hψ_δ_pos j]
      have hnn_sub : ∀ s ∈ Icc δ s₁, ∀ j : Fin K, 0 ≤ ψ s j := fun s hs j => by
        rcases hs.2.eq_or_lt with rfl | hlt
        · by_contra hneg; push_neg at hneg
          obtain ⟨η, hη, hb⟩ := Metric.continuousAt_iff.mp (hψ_cont j).continuousAt (-ψ s₁ j) (by linarith)
          set u := s₁ - min (η / 2) ((s₁ - δ) / 2)
          have hu_ge : δ ≤ u := by dsimp only [u]; linarith [min_le_right (η / 2) ((s₁ - δ) / 2)]
          have hu_lt : u < s₁ := by dsimp only [u]; linarith [lt_min (by linarith : 0 < η / 2) (by linarith : 0 < (s₁ - δ) / 2)]
          have hdist : dist u s₁ < η := by
            rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [u]; linarith [min_le_left (η / 2) ((s₁ - δ) / 2)]
          have hu_le0 : ψ u j ≤ 0 := by
            have := hb hdist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
          exact absurd (csInf_le hS_bdd ⟨⟨hu_ge, le_trans hu_lt.le hs₁S.1.2⟩, j, hu_le0⟩) (not_le.mpr hu_lt)
        · by_contra hneg; push_neg at hneg
          exact absurd (csInf_le hS_bdd ⟨⟨hs.1, le_trans hlt.le hs₁S.1.2⟩, j, hneg.le⟩) (not_le.mpr hlt)
      obtain ⟨j0, hj0⟩ := hs₁S.2
      have hmono : MonotoneOn (fun s => ψ s j0) (Icc δ s₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc δ s₁) (hψ_cont j0).continuousOn
          (fun τ _ => (hψ_ode τ j0).differentiableAt.differentiableWithinAt) fun τ hτ => by
            have hτI : τ ∈ Icc δ s₁ := interior_subset hτ
            rw [(hψ_ode τ j0).deriv]
            exact Finset.sum_nonneg fun m _ => by
              split_ifs
              · exact mul_nonneg (by linarith [prefixProdW_nonneg_of_nonneg (hnn_sub τ hτI) m.val])
                  (prodExcept_nonneg_of_nonneg (hnn_sub τ hτI) m.val j0)
              · exact le_rfl
      have hle := hmono (Set.left_mem_Icc.mpr hs₁_gt.le) (Set.right_mem_Icc.mpr hs₁_gt.le) hs₁_gt.le
      linarith [hψ_δ_pos j0]
    intro s hs j
    rcases le_or_gt s δ with hle | hgt
    · rcases hs.1.eq_or_lt with rfl | hpos
      · rw [hψ0 j]
      · exact (hψ_pos_small j.val j.isLt s ⟨hpos, hle⟩).le
    · exact hnn_d3 s ⟨hgt.le, hs.2⟩ j
  -- Step 3: AM–GM Riccati blowup on `[2, 3]` for `z(s) = ψ₀(s) * ψ₁(s)`.
  let j0 : Fin K := ⟨0, by omega⟩
  let j1 : Fin K := ⟨1, by omega⟩
  have hψ0_deriv_lb : ∀ s ∈ Icc (0 : ℝ) 3,
      1 + ψ s j0 * ψ s j1 ^ 2 ≤
        ∑ m : Fin K, if j0.val ≤ m.val
          then (1 + prefixProdW (ψ s) m.val) * prodExcept (ψ s) m.val j0 else 0 := fun s hs => by
    have hnn := hψ_nn_03 s hs
    have h01_ne : j0 ≠ j1 := fun h => by have := congr_arg Fin.val h; dsimp [j0, j1] at this; omega
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun m : Fin K => if j0.val ≤ m.val
        then (1 + prefixProdW (ψ s) m.val) * prodExcept (ψ s) m.val j0 else 0)
      (Finset.subset_univ ({j0, j1} : Finset (Fin K)))
      fun m _ _ => by
        dsimp only; split_ifs
        · exact mul_nonneg (by linarith [prefixProdW_nonneg_of_nonneg hnn m.val])
            (prodExcept_nonneg_of_nonneg hnn m.val j0)
        · exact le_rfl
    rw [Finset.sum_pair h01_ne] at hsum
    have ht0 : (1 + prefixProdW (ψ s) 0) * prodExcept (ψ s) 0 j0 = 1 + ψ s j0 := by
      have hp0 := prefixProdW_zero_eq_d56 (ψ s) (by omega)
      have hq0 : prodExcept (ψ s) 0 j0 = 1 :=
        Finset.prod_eq_one fun r _ => by
          by_cases hr : r.val ≤ 0 ∧ r ≠ j0
          · exact absurd (Fin.ext (by change r.val = 0; omega)) hr.2
          · simp only [if_neg hr]
      rw [hp0, hq0, mul_one]
    have ht1 : (1 + prefixProdW (ψ s) 1) * prodExcept (ψ s) 1 j0 =
        (1 + ψ s j0 * ψ s j1) * ψ s j1 := by
      have hp1 : prefixProdW (ψ s) 1 = ψ s j1 * ψ s j0 := by
        have h := prefixProdW_step_mul_d56 (ψ s) j1 (by dsimp [j1]; omega)
        have hp0 := prefixProdW_zero_eq_d56 (ψ s) (by omega)
        change prefixProdW (ψ s) 1 = ψ s j1 * prefixProdW (ψ s) 0 at h
        rw [hp0] at h; exact h
      have hq1 : prodExcept (ψ s) 1 j0 = ψ s j1 := by
        unfold prodExcept; rw [← Finset.prod_filter, Finset.prod_eq_single j1]
        · intro r hr hne
          have hle : r.val ≤ 1 := (Finset.mem_filter.mp hr).2.1
          have hne0 : r.val ≠ 0 := fun h => (Finset.mem_filter.mp hr).2.2 (Fin.ext h)
          exact absurd (Fin.ext (by change r.val = 1; omega)) hne
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j1, by dsimp [j1]; omega, h01_ne.symm⟩) h
      rw [hp1, hq1]; ring
    dsimp [j0, j1] at hsum ⊢
    rw [ht0, ht1] at hsum
    nlinarith [hnn j0, hnn j1, sq_nonneg (ψ s j1)]
  have hψ1_deriv_lb : ∀ s ∈ Icc (0 : ℝ) 3,
      ψ s j0 + ψ s j0 ^ 2 * ψ s j1 ≤
        ∑ m : Fin K, if j1.val ≤ m.val
          then (1 + prefixProdW (ψ s) m.val) * prodExcept (ψ s) m.val j1 else 0 := fun s hs => by
    have hnn := hψ_nn_03 s hs
    have hsing := Finset.single_le_sum
      (f := fun m : Fin K => if j1.val ≤ m.val
        then (1 + prefixProdW (ψ s) m.val) * prodExcept (ψ s) m.val j1 else 0)
      (fun m _ => by
        dsimp only; split_ifs
        · exact mul_nonneg (by linarith [prefixProdW_nonneg_of_nonneg hnn m.val])
            (prodExcept_nonneg_of_nonneg hnn m.val j1)
        · exact le_rfl)
      (Finset.mem_univ j1)
    simp only [le_refl, ↓reduceIte] at hsing
    have hp1 : prefixProdW (ψ s) 1 = ψ s j1 * ψ s j0 := by
      have h := prefixProdW_step_mul_d56 (ψ s) j1 (by dsimp [j1]; omega)
      have hp0 := prefixProdW_zero_eq_d56 (ψ s) (by omega)
      change prefixProdW (ψ s) 1 = ψ s j1 * prefixProdW (ψ s) 0 at h
      rw [hp0] at h; exact h
    have hq1 : prodExcept (ψ s) 1 j1 = ψ s j0 := by
      rw [prodExcept_succ_self_eq_prefix_d56 (ψ s) j0 (by dsimp [j0]; omega)]
      exact prefixProdW_zero_eq_d56 (ψ s) (by omega)
    change (1 + prefixProdW (ψ s) 1) * prodExcept (ψ s) 1 j1 ≤ _ at hsing
    rw [hp1, hq1] at hsing
    linarith
  have hψ0_ge_s : ∀ s ∈ Icc (0 : ℝ) 3, s ≤ ψ s j0 := by
    have hmono : MonotoneOn (fun s => ψ s j0 - s) (Icc 0 3) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
        ((hψ_cont j0).continuousOn.sub continuousOn_id)
        (fun τ _ => ((hψ_ode τ j0).fun_sub (hasDerivAt_id τ)).differentiableAt.differentiableWithinAt)
        fun τ hτ => by
          have hτI : τ ∈ Icc 0 3 := interior_subset hτ
          have hid : HasDerivAt (fun x : ℝ => x) 1 τ := hasDerivAt_id τ
          rw [((hψ_ode τ j0).fun_sub hid).deriv]
          have hlb := hψ0_deriv_lb τ hτI
          nlinarith [hψ_nn_03 τ hτI j0, sq_nonneg (ψ τ j1)]
    intro s hs
    have hle := hmono (Set.left_mem_Icc.mpr (by norm_num)) hs hs.1
    dsimp only at hle; rw [hψ0 j0] at hle; linarith
  have hψ1_ge_sq : ∀ s ∈ Icc (0 : ℝ) 3, s ^ 2 / 2 ≤ ψ s j1 := by
    have hmono : MonotoneOn (fun s => ψ s j1 - s ^ 2 / 2) (Icc 0 3) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 3)
        ((hψ_cont j1).continuousOn.sub ((continuousOn_id.pow 2).div_const 2))
        (fun τ _ => ((hψ_ode τ j1).fun_sub ((hasDerivAt_pow 2 τ).div_const 2)).differentiableAt.differentiableWithinAt)
        fun τ hτ => by
          have hτI : τ ∈ Icc 0 3 := interior_subset hτ
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) τ τ :=
            ((hasDerivAt_pow 2 τ).div_const 2).congr_deriv (by norm_num)
          rw [((hψ_ode τ j1).fun_sub hsq).deriv]
          have hlb := hψ1_deriv_lb τ hτI
          have h0 := hψ0_ge_s τ hτI
          nlinarith [hψ_nn_03 τ hτI j0, hψ_nn_03 τ hτI j1, sq_nonneg (ψ τ j0)]
    intro s hs
    have hle := hmono (Set.left_mem_Icc.mpr (by norm_num)) hs hs.1
    simp only [hψ0 j1] at hle; linarith
  let z : ℝ → ℝ := fun s => ψ s j0 * ψ s j1
  have hz_ge4 : ∀ s ∈ Icc (2 : ℝ) 3, 4 ≤ z s := fun s hs => by
    have h0 : 2 ≤ ψ s j0 := le_trans hs.1 (hψ0_ge_s s ⟨by linarith [hs.1], hs.2⟩)
    have h1 : 2 ≤ ψ s j1 := le_trans (by nlinarith [hs.1]) (hψ1_ge_sq s ⟨by linarith [hs.1], hs.2⟩)
    dsimp only [z]; nlinarith
  have hz_deriv : ∀ s : ℝ, ∃ z' : ℝ, HasDerivAt z z' s ∧
      (s ∈ Icc (2 : ℝ) 3 → 2 * z s ^ 2 ≤ z') := fun s => by
    refine ⟨_, (hψ_ode s j0).fun_mul (hψ_ode s j1), fun hs => ?_⟩
    have hs03 : s ∈ Icc (0 : ℝ) 3 := ⟨by linarith [hs.1], hs.2⟩
    have hlb0 := hψ0_deriv_lb s hs03
    have hlb1 := hψ1_deriv_lb s hs03
    have h0nn := hψ_nn_03 s hs03 j0
    have h1nn := hψ_nn_03 s hs03 j1
    dsimp only [z]
    nlinarith [mul_nonneg (mul_nonneg h0nn h1nn) (sq_nonneg (ψ s j0 - ψ s j1))]
  have hriccati : MonotoneOn (fun s => -(z s)⁻¹ - 2 * s) (Icc (2 : ℝ) 3) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 2 3)
      (fun s hs => by
        have hzc : ContinuousAt z s := (hψ_cont j0).continuousAt.mul (hψ_cont j1).continuousAt
        exact ((hzc.inv₀ (by linarith [hz_ge4 s hs])).neg.sub (continuousAt_id.const_mul 2)).continuousWithinAt)
      (fun s hs => by
        have hsI : s ∈ Icc (2 : ℝ) 3 := interior_subset hs
        obtain ⟨z', hzd, _⟩ := hz_deriv s
        exact ((hzd.fun_inv (by linarith [hz_ge4 s hsI])).fun_neg.fun_sub ((hasDerivAt_id s).const_mul 2)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsI : s ∈ Icc (2 : ℝ) 3 := interior_subset hs
        obtain ⟨z', hzd, hzb⟩ := hz_deriv s
        have hzpos : 0 < z s := by linarith [hz_ge4 s hsI]
        have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by
          simpa only [mul_one] using (hasDerivAt_id s).const_mul 2
        rw [((hzd.fun_inv hzpos.ne').fun_neg.fun_sub hlin).deriv]
        have hrew : -(-z' / z s ^ 2) - 2 = (z' - 2 * z s ^ 2) / z s ^ 2 := by
          field_simp [hzpos.ne']
        rw [hrew]; exact div_nonneg (by linarith [hzb hsI]) (sq_nonneg _)
  have hcontra := hriccati (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hz2_ge4 : 4 ≤ z 2 := hz_ge4 2 (Set.left_mem_Icc.mpr (by norm_num))
  have hz3_pos : 0 < z 3 := by linarith [hz_ge4 3 (Set.right_mem_Icc.mpr (by norm_num))]
  have hinv2 : (z 2)⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hz2_ge4
  have hinv3_pos : 0 < (z 3)⁻¹ := inv_pos.mpr hz3_pos
  linarith

/-! ### 3. Finite-Interval A Priori Bounds & Global Forward-Time Picard–Lindelöf Well-Posedness -/

private lemma staircase_forward_Icc_nonneg {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K,
      HasDerivWithinAt (fun τ => w τ i) (stairField K (w t) i) (Icc 0 T) t)
    (hw0 : ∀ i : Fin K, 0 ≤ w 0 i) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K, 0 ≤ w t i := by
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Icc 0 T) :=
    fun i s hs => (hode s hs i).continuousWithinAt
  have hbd_each : ∀ i : Fin K, ∃ M : ℝ, ∀ s ∈ Icc (0 : ℝ) T, |w s i| ≤ M := fun i => by
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) (hcont_i i).abs
    exact ⟨|w s₀ i|, fun s hs => hs₀ hs⟩
  choose M hM using hbd_each
  set B : ℝ := 1 + ∑ i : Fin K, |M i|
  have hB1 : 1 ≤ B := by
    dsimp only [B]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (M i)]
  have hw_le_B : ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Fin K, |w s i| ≤ B := fun s hs i => by
    have h1 : |w s i| ≤ M i := hM i s hs
    have h2 : M i ≤ |M i| := le_abs_self _
    have h3 : |M i| ≤ ∑ j : Fin K, |M j| := Finset.single_le_sum (f := fun j : Fin K => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp only [B]; linarith
  set C : ℝ := 2 * (K : ℝ) ^ 2 * B ^ K
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let E : ℝ → ℝ := fun s => ∑ i : Fin K, (max 0 (-w s i)) ^ 2
  let φ : ℝ → ℝ := fun s => Real.exp (-C * s) * E s
  have hφ_cont : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_finset_sum _ fun i _ => (ContinuousOn.sup continuousOn_const (hcont_i i).neg).pow 2)
  have hφ_anti : AntitoneOn φ (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont
      (fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        have hEd : HasDerivAt E (∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i)) s :=
          HasDerivAt.fun_sum fun i _ =>
            hasDerivAt_posPartSq_comp_d56 (((hode s hsI i).hasDerivAt hmem).fun_neg)
        have hexpd : HasDerivAt (fun τ => Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s :=
          (((hasDerivAt_id s).const_mul (-C)).exp).congr_deriv (by dsimp only [id]; ring)
        exact (hexpd.fun_mul hEd).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        have hEd : HasDerivAt E (∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i)) s :=
          HasDerivAt.fun_sum fun i _ =>
            hasDerivAt_posPartSq_comp_d56 (((hode s hsI i).hasDerivAt hmem).fun_neg)
        have hexpd : HasDerivAt (fun τ => Real.exp (-C * τ)) (-C * Real.exp (-C * s)) s :=
          (((hasDerivAt_id s).const_mul (-C)).exp).congr_deriv (by dsimp only [id]; ring)
        rw [(hexpd.fun_mul hEd).deriv]
        have hE_bound : ∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i) ≤ C * E s := by
          have hcoord : ∀ i : Fin K,
              2 * max 0 (-w s i) * (-stairField K (w s) i) ≤
                (K : ℝ) * B ^ K * ((K : ℝ) * (max 0 (-w s i)) ^ 2 + E s) := fun i => by
            by_cases hneg : w s i < 0
            · have hmax_eq : max 0 (-w s i) = -w s i := max_eq_right (by linarith)
              have hgrad_bd : -stairField K (w s) i ≤
                  (K : ℝ) * B ^ K * ∑ r : Fin K, max 0 (-w s r) := by
                unfold stairField stairNegGrad
                rw [← Finset.sum_neg_distrib]
                calc ∑ m : Fin K, -(if i.val ≤ m.val then (1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i else 0)
                    ≤ ∑ _m : Fin K, B ^ K * ∑ r : Fin K, max 0 (-w s r) := Finset.sum_le_sum fun m _ => by
                      have hsum_nn : 0 ≤ B ^ K * ∑ r : Fin K, max 0 (-w s r) :=
                        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_max_left 0 _)
                      by_cases h : i.val ≤ m.val
                      · simp only [h, ↓reduceIte]
                        have hfac := prefixProdW_eq_mul_prodExcept_d56 (w s) m.val i h
                        have hdrop : -(1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i ≤
                            -prodExcept (w s) m.val i := by
                          rw [hfac]; nlinarith [sq_nonneg (prodExcept (w s) m.val i)]
                        have hq_lb : -prodExcept (w s) m.val i ≤ B ^ K * ∑ r : Fin K, max 0 (-w s r) := by
                          set S := Finset.univ.filter (fun r : Fin K => r.val ≤ m.val ∧ r ≠ i)
                          by_cases hall : ∀ r ∈ S, 0 ≤ w s r
                          · have hq_nn : 0 ≤ prodExcept (w s) m.val i := by
                              unfold prodExcept; rw [← Finset.prod_filter]
                              exact Finset.prod_nonneg hall
                            linarith
                          · push_neg at hall
                            obtain ⟨j, hjS, hjneg⟩ := hall
                            have hq_eq : prodExcept (w s) m.val i = w s j * ∏ r ∈ S.erase j, w s r := by
                              unfold prodExcept; rw [← Finset.prod_filter]
                              exact (Finset.mul_prod_erase S (fun r => w s r) hjS).symm
                            have hrest : |∏ r ∈ S.erase j, w s r| ≤ B ^ K :=
                              le_trans (finset_prod_abs_le_pow _ hB1 fun r _ => hw_le_B s hsI r)
                                (pow_le_pow_right₀ hB1 (le_trans (Finset.card_le_univ _) (by simp)))
                            have hq_abs : -prodExcept (w s) m.val i ≤ B ^ K * max 0 (-w s j) := by
                              calc -prodExcept (w s) m.val i ≤ |prodExcept (w s) m.val i| := neg_le_abs _
                                _ = |w s j| * |∏ r ∈ S.erase j, w s r| := by rw [hq_eq, abs_mul]
                                _ = (-w s j) * |∏ r ∈ S.erase j, w s r| := by rw [abs_of_neg hjneg]
                                _ ≤ max 0 (-w s j) * B ^ K :=
                                    mul_le_mul (le_max_right 0 _) hrest (abs_nonneg _) (le_max_left 0 _)
                                _ = B ^ K * max 0 (-w s j) := mul_comm _ _
                            have hsing := Finset.single_le_sum (f := fun r : Fin K => max 0 (-w s r))
                              (fun _ _ => le_max_left 0 _) (Finset.mem_univ j)
                            exact le_trans hq_abs (mul_le_mul_of_nonneg_left hsing (by positivity))
                        rw [show -((1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i) =
                          -(1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val i by ring]
                        exact le_trans hdrop hq_lb
                      · simp only [h, ↓reduceIte, neg_zero]; exact hsum_nn
                  _ = (K : ℝ) * B ^ K * ∑ r : Fin K, max 0 (-w s r) := by simp [mul_assoc]
              have hprod : 2 * max 0 (-w s i) * ∑ r : Fin K, max 0 (-w s r) ≤
                  (K : ℝ) * (max 0 (-w s i)) ^ 2 + E s := by
                rw [Finset.mul_sum]
                calc ∑ r : Fin K, 2 * max 0 (-w s i) * max 0 (-w s r)
                    ≤ ∑ r : Fin K, ((max 0 (-w s i)) ^ 2 + (max 0 (-w s r)) ^ 2) :=
                      Finset.sum_le_sum fun r _ => by nlinarith [sq_nonneg (max 0 (-w s i) - max 0 (-w s r))]
                  _ = (K : ℝ) * (max 0 (-w s i)) ^ 2 + E s := by
                      rw [Finset.sum_add_distrib]; simp [E]
              calc 2 * max 0 (-w s i) * (-stairField K (w s) i)
                  ≤ 2 * max 0 (-w s i) * ((K : ℝ) * B ^ K * ∑ r : Fin K, max 0 (-w s r)) :=
                    mul_le_mul_of_nonneg_left hgrad_bd (by linarith [le_max_left 0 (-w s i)])
                _ = (K : ℝ) * B ^ K * (2 * max 0 (-w s i) * ∑ r : Fin K, max 0 (-w s r)) := by ring
                _ ≤ (K : ℝ) * B ^ K * ((K : ℝ) * (max 0 (-w s i)) ^ 2 + E s) :=
                    mul_le_mul_of_nonneg_left hprod (by positivity)
            · rw [max_eq_left (by linarith)]; simp only [mul_zero, zero_mul]
              exact mul_nonneg (by positivity) (add_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          calc ∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i)
              ≤ ∑ i : Fin K, (K : ℝ) * B ^ K * ((K : ℝ) * (max 0 (-w s i)) ^ 2 + E s) :=
                Finset.sum_le_sum fun i _ => hcoord i
            _ = (K : ℝ) * B ^ K * ((K : ℝ) * E s + (K : ℝ) * E s) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
                simp [E]
            _ = C * E s := by dsimp only [C]; ring
        have hrew : -C * Real.exp (-C * s) * E s +
            Real.exp (-C * s) * ∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i) =
            Real.exp (-C * s) * ((∑ i : Fin K, 2 * max 0 (-w s i) * (-stairField K (w s) i)) - C * E s) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  intro t ht i
  have hle := hφ_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun j _ => by
    rw [max_eq_left (by linarith [hw0 j])]; norm_num
  have hφ0 : φ 0 = 0 := by dsimp only [φ]; rw [hE0, mul_zero]
  rw [hφ0] at hle
  have hEt_le : E t ≤ 0 := nonpos_of_mul_nonpos_right hle (Real.exp_pos _)
  have hterm_le : (max 0 (-w t i)) ^ 2 ≤ 0 :=
    le_trans (Finset.single_le_sum (f := fun j : Fin K => (max 0 (-w t j)) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hEt_le
  have hzero : max 0 (-w t i) = 0 := sq_eq_zero_iff.mp (le_antisymm hterm_le (sq_nonneg _))
  linarith [le_max_right 0 (-w t i)]

private lemma staircase_forward_Icc_uniform_upper {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hode : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K,
      HasDerivWithinAt (fun τ => w τ i) (stairField K (w t) i) (Icc 0 T) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ)) := by
  have hnn := staircase_forward_Icc_nonneg hT hode (fun i => by rw [hw0 i])
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Icc 0 T) :=
    fun i s hs => (hode s hs i).continuousWithinAt
  have hL_anti : AntitoneOn (fun s => staircaseLoss (fun _ => 1) (w s)) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (staircaseLoss_continuous_d56.comp_continuousOn (continuousOn_pi.mpr hcont_i))
      (fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        exact (hasDerivAt_loss_d56 fun i => (hode s hsI i).hasDerivAt hmem).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsI : s ∈ Icc 0 T := interior_subset hs
        have hmem : Icc 0 T ∈ 𝓝 s := by rw [interior_Icc] at hs; exact Icc_mem_nhds hs.1 hs.2
        rw [(hasDerivAt_loss_d56 fun i => (hode s hsI i).hasDerivAt hmem).deriv]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set M : ℝ := 1 + Real.sqrt (K : ℝ)
  have hM_nn : 0 ≤ M := by dsimp only [M]; linarith [Real.sqrt_nonneg (K : ℝ)]
  have hL0 : staircaseLoss (fun _ => 1) (w 0) = (K : ℝ) / 2 := by
    unfold staircaseLoss
    have hp0 : ∀ m : Fin K, prefixProdW (w 0) m.val = 0 := fun m => by
      unfold prefixProdW; exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hw0 m])
    simp only [hp0, zero_sub, neg_sq, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]; ring
  have hp_le_M : ∀ t ∈ Icc (0 : ℝ) T, ∀ m : Fin K, prefixProdW (w t) m.val ≤ M := fun t ht m => by
    have hL_le : staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 := by
      rw [← hL0]; exact hL_anti (Set.left_mem_Icc.mpr hT) ht ht.1
    have hsq : (prefixProdW (w t) m.val - 1) ^ 2 ≤ (K : ℝ) := by
      have h1 := Finset.single_le_sum (f := fun j : Fin K => (prefixProdW (w t) j.val - 1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      unfold staircaseLoss at hL_le; dsimp only at h1; linarith
    have habs : |prefixProdW (w t) m.val - 1| ≤ Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    dsimp only [M]; linarith [(abs_le.mp habs).2]
  have hbd_nat : ∀ k : ℕ, ∀ (hk : k < K), ∀ t ∈ Icc (0 : ℝ) T,
      w t ⟨k, hk⟩ ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * M := by
    intro k; induction k with
    | zero =>
      intro hk t ht
      have h := hp_le_M t ht ⟨0, hk⟩
      rw [prefixProdW_zero_eq_d56 (w t) hk] at h; simpa using h
    | succ k ih =>
      intro hsk t ht
      have hk : k < K := Nat.lt_of_succ_lt hsk
      have hsqrt_mono : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (k + 1))
      by_cases hge1 : 1 ≤ prefixProdW (w t) k
      · have hfac : prefixProdW (w t) (k + 1) = w t ⟨k + 1, hsk⟩ * prefixProdW (w t) k := by
          simpa using prefixProdW_step_mul_d56 (w t) ⟨k + 1, hsk⟩ (by dsimp only; omega)
        have hpm := hp_le_M t ht ⟨k + 1, hsk⟩
        rw [hfac] at hpm
        have hleM : w t ⟨k + 1, hsk⟩ ≤ M := by nlinarith [hnn t ht ⟨k + 1, hsk⟩]
        calc w t ⟨k + 1, hsk⟩ ≤ M := hleM
          _ = 1 * M := (one_mul M).symm
          _ ≤ Real.sqrt ((k + 2 : ℕ) : ℝ) * M := mul_le_mul_of_nonneg_right
              (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_cast; omega)) hM_nn
      · push_neg at hge1
        set S : Set ℝ := {s ∈ Icc (0 : ℝ) t | 1 ≤ prefixProdW (w s) k}
        have hcont_p : ContinuousOn (fun s => prefixProdW (w s) k) (Icc 0 T) :=
          prefixProdW_continuousOn_d56 hcont_i k
        have hS_closed : IsClosed S :=
          IsSeqClosed.isClosed fun u y hu hy => by
            have hy_it : y ∈ Icc 0 t := isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun n => (hu n).1)
            have hlim := (hcont_p y ⟨hy_it.1, le_trans hy_it.2 ht.2⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
                (Eventually.of_forall fun n => ⟨(hu n).1.1, le_trans (hu n).1.2 ht.2⟩))
            exact ⟨hy_it, ge_of_tendsto hlim (Eventually.of_forall fun n => (hu n).2)⟩
        have hbal_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T →
            (∀ s ∈ Icc a b, prefixProdW (w s) k ≤ 1) →
            w a ⟨k, hk⟩ ^ 2 - w a ⟨k + 1, hsk⟩ ^ 2 ≤ w b ⟨k, hk⟩ ^ 2 - w b ⟨k + 1, hsk⟩ ^ 2 := by
          intro a b ha hab hbT hple
          have hsub : Icc a b ⊆ Icc 0 T := fun s hs => ⟨le_trans ha hs.1, le_trans hs.2 hbT⟩
          have hmono : MonotoneOn (fun s => w s ⟨k, hk⟩ ^ 2 - w s ⟨k + 1, hsk⟩ ^ 2) (Icc a b) :=
            monotoneOn_of_deriv_nonneg (convex_Icc a b)
              (((hcont_i ⟨k, hk⟩).mono hsub |>.pow 2).sub ((hcont_i ⟨k + 1, hsk⟩).mono hsub |>.pow 2))
              (fun τ hτ => by
                have hτI : τ ∈ Icc a b := interior_subset hτ
                have hτo : τ ∈ Ioo a b := by rwa [interior_Icc] at hτ
                have hmem : Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds (lt_of_le_of_lt ha hτo.1) (lt_of_lt_of_le hτo.2 hbT)
                exact ((((hode τ (hsub hτI) ⟨k, hk⟩).hasDerivAt hmem).pow 2).sub
                  (((hode τ (hsub hτI) ⟨k + 1, hsk⟩).hasDerivAt hmem).pow 2)).differentiableAt.differentiableWithinAt)
              fun τ hτ => by
                have hτI : τ ∈ Icc a b := interior_subset hτ
                have hτo : τ ∈ Ioo a b := by rwa [interior_Icc] at hτ
                have hmem : Icc 0 T ∈ 𝓝 τ := Icc_mem_nhds (lt_of_le_of_lt ha hτo.1) (lt_of_lt_of_le hτo.2 hbT)
                have h1 : HasDerivAt (fun s => w s ⟨k, hk⟩ ^ 2)
                    (2 * w τ ⟨k, hk⟩ * stairField K (w τ) ⟨k, hk⟩) τ :=
                  (((hode τ (hsub hτI) ⟨k, hk⟩).hasDerivAt hmem).pow 2).congr_deriv (by norm_num)
                have h2 : HasDerivAt (fun s => w s ⟨k + 1, hsk⟩ ^ 2)
                    (2 * w τ ⟨k + 1, hsk⟩ * stairField K (w τ) ⟨k + 1, hsk⟩) τ :=
                  (((hode τ (hsub hτI) ⟨k + 1, hsk⟩).hasDerivAt hmem).pow 2).congr_deriv (by norm_num)
                rw [(h1.fun_sub h2).deriv]
                have hbal := staircase_adj_balance_diff (fun _ => 1) (w τ) ⟨k, hk⟩ hsk
                change w τ ⟨k, hk⟩ * stairField K (w τ) ⟨k, hk⟩ -
                    w τ ⟨k + 1, hsk⟩ * stairField K (w τ) ⟨k + 1, hsk⟩ =
                  (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k at hbal
                have hp_nn : 0 ≤ prefixProdW (w τ) k :=
                  prefixProdW_nonneg_of_nonneg (hnn τ (hsub hτI)) k
                nlinarith [hple τ hτI]
          exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
        by_cases hSne : S.Nonempty
        · have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
          set ts : ℝ := sSup S
          have htsS : ts ∈ S := hS_closed.csSup_mem hSne hS_bdd
          have hts_lt : ts < t := lt_of_le_of_ne htsS.1.2 fun h => by
            rw [h] at htsS; linarith [htsS.2]
          have hple1 : ∀ s ∈ Icc ts t, prefixProdW (w s) k ≤ 1 := fun s hs => by
            rcases hs.1.eq_or_lt with rfl | hgt
            · by_contra hgt1; push_neg at hgt1
              have hc : ContinuousWithinAt (fun τ => prefixProdW (w τ) k) (Icc 0 T) ts :=
                hcont_p ts ⟨htsS.1.1, le_trans htsS.1.2 ht.2⟩
              obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp hc
                (prefixProdW (w ts) k - 1) (by linarith)
              set u := ts + min (δ / 2) ((t - ts) / 2)
              have hu_gt : ts < u := by
                dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (t - ts) / 2)]
              have hu_le : u ≤ t := by dsimp only [u]; linarith [min_le_right (δ / 2) ((t - ts) / 2)]
              have hdist : dist u ts < δ := by
                rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [u]; linarith [min_le_left (δ / 2) ((t - ts) / 2)]
              have hu_ge1 : 1 ≤ prefixProdW (w u) k := by
                have := hb ⟨le_trans htsS.1.1 hu_gt.le, le_trans hu_le ht.2⟩ hdist
                rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
              exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hu_gt.le, hu_le⟩, hu_ge1⟩)
                (not_le.mpr hu_gt)
            · by_contra hgt1; push_neg at hgt1
              exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hgt.le, hs.2⟩, hgt1.le⟩)
                (not_le.mpr hgt)
          have hpts_eq : prefixProdW (w ts) k = 1 :=
            le_antisymm (hple1 ts (Set.left_mem_Icc.mpr hts_lt.le)) htsS.2
          have hw_ts_le : w ts ⟨k + 1, hsk⟩ ≤ M := by
            have hfac : prefixProdW (w ts) (k + 1) = w ts ⟨k + 1, hsk⟩ * prefixProdW (w ts) k := by
              simpa using prefixProdW_step_mul_d56 (w ts) ⟨k + 1, hsk⟩ (by dsimp only; omega)
            have hpm := hp_le_M ts ⟨htsS.1.1, le_trans htsS.1.2 ht.2⟩ ⟨k + 1, hsk⟩
            rw [hfac, hpts_eq, mul_one] at hpm; exact hpm
          have hbal := hbal_mono ts t htsS.1.1 hts_lt.le ht.2 hple1
          have hwi_le := ih hk t ht
          have hwi_sq : w t ⟨k, hk⟩ ^ 2 ≤ ((k + 1 : ℕ) : ℝ) * M ^ 2 := by
            calc w t ⟨k, hk⟩ ^ 2 ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ) * M) ^ 2 :=
                  pow_le_pow_left₀ (hnn t ht ⟨k, hk⟩) hwi_le 2
              _ = ((k + 1 : ℕ) : ℝ) * M ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hwts_sq : w ts ⟨k + 1, hsk⟩ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (hnn ts ⟨htsS.1.1, le_trans htsS.1.2 ht.2⟩ ⟨k + 1, hsk⟩) hw_ts_le 2
          have htot_sq : w t ⟨k + 1, hsk⟩ ^ 2 ≤ (Real.sqrt ((k + 2 : ℕ) : ℝ) * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            push_cast at hwi_sq ⊢
            nlinarith [sq_nonneg (w ts ⟨k, hk⟩)]
          nlinarith [hnn t ht ⟨k + 1, hsk⟩, mul_nonneg (Real.sqrt_nonneg ((k + 2 : ℕ) : ℝ)) hM_nn]
        · have hple1 : ∀ s ∈ Icc (0 : ℝ) t, prefixProdW (w s) k ≤ 1 := fun s hs => by
            by_contra hgt; push_neg at hgt; exact hSne ⟨s, hs, hgt.le⟩
          have hbal := hbal_mono 0 t le_rfl ht.1 ht.2 hple1
          simp only [hw0] at hbal
          have hle_prev : w t ⟨k + 1, hsk⟩ ≤ w t ⟨k, hk⟩ := by
            nlinarith [hnn t ht ⟨k, hk⟩, hnn t ht ⟨k + 1, hsk⟩]
          exact le_trans hle_prev (le_trans (ih hk t ht) (mul_le_mul_of_nonneg_right hsqrt_mono hM_nn))
  intro t ht i
  exact ⟨hnn t ht i, hbd_nat i.val i.isLt t ht⟩

private structure StairSolPrefix (K : ℕ) (B Δ : ℝ) (n : ℕ) where
  fn : ℝ → Fin K → ℝ
  h0 : fn 0 = 0
  hderiv : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ),
    HasDerivWithinAt fn (stairField K (fn t)) (Icc 0 ((n : ℝ) * Δ)) t
  hbd : ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), ∀ i : Fin K, 0 ≤ fn t i ∧ fn t i ≤ B

/-- **Unconditional Global Forward-Time Picard–Lindelöf Existence & Uniqueness (`∀ K : ℕ`)**:
For ALL `K : ℕ`, there exists a **UNIQUE** global forward-time trajectory `w : ℝ → Fin K → ℝ`
on `[0, ∞)` satisfying `w 0 = 0`, `HasDerivWithinAt w (stairField K (w t)) (Ici 0) t` for all `t ≥ 0`
(and genuine `HasDerivAt` for all `t > 0`), and uniform confinement
`0 ≤ w t i ≤ √(i + 1) * (1 + √K) ≤ √K * (1 + √K)`. -/
theorem staircase_all_K_gf_exists_unique_forward (K : ℕ) :
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) := by
  set B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  set R : ℝ := B + 1
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith
  set L : ℝ := stairFieldBound K R
  have hL_nn : 0 ≤ L := by dsimp only [L]; unfold stairFieldBound; positivity
  set Δ : ℝ := 1 / (L + 1)
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hLΔ_le1 : L * Δ ≤ 1 := by
    dsimp only [Δ]; rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hbd_step : ∀ x : Fin K → ℝ, (∀ i : Fin K, 0 ≤ x i ∧ x i ≤ B) →
      ∀ t₀ : ℝ, ∃ α : ℝ → Fin K → ℝ, α t₀ = x ∧
        ∀ t ∈ Icc t₀ (t₀ + Δ), HasDerivWithinAt α (stairField K (α t)) (Icc t₀ (t₀ + Δ)) t := by
    intro x hx t₀
    have hx_norm : ‖x‖ ≤ B := (pi_norm_le_iff_of_nonneg hB_nn).mpr fun i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]; exact (hx i).2
    have hsub : closedBall x (1 : ℝ≥0) ⊆ closedBall (0 : Fin K → ℝ) R := fun y hy => by
      rw [mem_closedBall_zero_iff]
      calc ‖y‖ = ‖(y - x) + x‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add (by simpa [dist_eq_norm] using mem_closedBall.mp hy) hx_norm
        _ = R := by dsimp only [R]; ring
    have hpl : IsPicardLindelof (fun _ => stairField K)
        (tmin := t₀) (tmax := t₀ + Δ) ⟨t₀, le_rfl, by linarith⟩
        x 1 0 ⟨L, hL_nn⟩ ⟨stairFieldLip K R, by unfold stairFieldLip; positivity⟩ :=
      IsPicardLindelof.of_time_independent
        (fun y hy => stairField_norm_le_closedBall hR_ge1 (hsub hy))
        ((stairField_lipschitzOnWith_closedBall hR_ge1).mono hsub)
        (by
          simp only [NNReal.coe_mk, NNReal.coe_one, NNReal.coe_zero, sub_zero,
            add_sub_cancel_left, sub_self, max_eq_left hΔ_pos.le]
          exact hLΔ_le1)
    exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ hpl
  let stepFn : ∀ (n : ℕ) (prev : StairSolPrefix K B Δ n),
      {s : StairSolPrefix K B Δ (n + 1) // ∀ t ≤ (n : ℝ) * Δ, s.fn t = prev.fn t} := fun n prev => by
    let t₀ : ℝ := (n : ℝ) * Δ
    let t₁ : ℝ := ((n + 1 : ℕ) : ℝ) * Δ
    have ht₀_nn : 0 ≤ t₀ := by dsimp only [t₀]; positivity
    have ht₁_eq : t₁ = t₀ + Δ := by dsimp only [t₀, t₁]; push_cast; ring
    have hex := hbd_step (prev.fn t₀) (prev.hbd t₀ (Set.right_mem_Icc.mpr ht₀_nn)) t₀
    let α : ℝ → Fin K → ℝ := Classical.choose hex
    have hα_spec := Classical.choose_spec hex
    let h : ℝ → Fin K → ℝ := fun t => if t ≤ t₀ then prev.fn t else α t
    have hh_deriv : ∀ t ∈ Icc (0 : ℝ) t₁,
        HasDerivWithinAt h (stairField K (h t)) (Icc 0 t₁) t := by
      have hg := hasDerivWithinAt_glue_Icc (a := 0) (b := t₀) (c := t₁)
        (f' := fun t => stairField K (prev.fn t)) (g' := fun t => stairField K (α t))
        ht₀_nn (by linarith) hα_spec.1.symm (by dsimp only [α]; rw [hα_spec.1])
        prev.hderiv (by simpa only [ht₁_eq] using hα_spec.2)
      intro t ht
      refine (hg t ht).congr_deriv ?_
      by_cases hle : t ≤ t₀ <;> simp [h, hle]
    have hh0 : h 0 = 0 := by dsimp only [h]; rw [if_pos ht₀_nn]; exact prev.h0
    have hup := staircase_forward_Icc_uniform_upper (K := K) (w := h) (T := t₁)
      (by dsimp only [t₁]; positivity)
      (fun t ht i => hasDerivWithinAt_pi.mp (hh_deriv t ht) i)
      (fun i => by rw [hh0]; rfl)
    have hh_bd : ∀ t ∈ Icc (0 : ℝ) t₁, ∀ i : Fin K, 0 ≤ h t i ∧ h t i ≤ B := fun t ht i => by
      refine ⟨(hup t ht i).1, le_trans (hup t ht i).2 ?_⟩
      exact mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)) (by linarith [Real.sqrt_nonneg (K : ℝ)])
    exact ⟨⟨h, hh0, hh_deriv, hh_bd⟩, fun t ht => by dsimp only [h]; exact if_pos ht⟩
  let base : StairSolPrefix K B Δ 0 :=
    ⟨fun _ => 0, rfl,
      fun t ht => by
        have ht0 : t = 0 := le_antisymm (by simpa using ht.2) ht.1
        subst ht0
        have : Icc (0 : ℝ) ((0 : ℕ) * Δ) = {0} := by simp
        rw [this, hasDerivWithinAt_iff_tendsto_slope]; simp,
      fun _ _ _ => ⟨le_rfl, hB_nn⟩⟩
  let seq : ∀ n : ℕ, StairSolPrefix K B Δ n :=
    Nat.rec base (fun n prev => (stepFn n prev).val)
  have hseq_agree_step : ∀ n : ℕ, ∀ t ≤ (n : ℝ) * Δ, (seq (n + 1)).fn t = (seq n).fn t :=
    fun n t ht => (stepFn n (seq n)).property t ht
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ t ≤ (m : ℝ) * Δ, (seq n).fn t = (seq m).fn t := by
    intro m n hmn; induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro t ht
      have htk : t ≤ (k : ℝ) * Δ := le_trans ht (mul_le_mul_of_nonneg_right (by exact_mod_cast hmk) hΔ_pos.le)
      rw [hseq_agree_step k t htk, ih t ht]
  let w : ℝ → Fin K → ℝ := fun t => if t ≤ 0 then 0 else (seq ⌈t / Δ⌉₊).fn t
  have hw_eq_seq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ), w t = (seq n).fn t := by
    intro n t ht
    by_cases ht0 : t ≤ 0
    · have : t = 0 := le_antisymm ht0 ht.1; subst this
      simp [w, (seq n).h0]
    · simp only [w, ht0, ↓reduceIte]
      have hm_le_n : ⌈t / Δ⌉₊ ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hΔ_pos).mpr ht.2)
      have ht_le_m : t ≤ (⌈t / Δ⌉₊ : ℝ) * Δ := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil (t / Δ))
      exact (hseq_agree hm_le_n t ht_le_m).symm
  have hw0 : ∀ i : Fin K, w 0 i = 0 := fun i => by simp [w]
  have hw_deriv_Ici : ∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t := by
    intro t ht
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_lt : t < (n : ℝ) * Δ := by
      have h1 : t / Δ < (n : ℝ) := by
        dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)]
      exact (div_lt_iff₀ hΔ_pos).mp h1
    have hmem_t : t ∈ Icc (0 : ℝ) ((n : ℝ) * Δ) := ⟨ht, ht_lt.le⟩
    have hseq_d : HasDerivWithinAt (seq n).fn (stairField K ((seq n).fn t)) (Icc 0 ((n : ℝ) * Δ)) t :=
      (seq n).hderiv t hmem_t
    have hseq_Ici : HasDerivWithinAt (seq n).fn (stairField K ((seq n).fn t)) (Ici 0) t :=
      hseq_d.mono_of_mem_nhdsWithin (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
        exact ⟨hxi, hx.le⟩)
    rw [hw_eq_seq n t hmem_t]
    refine hseq_Ici.congr_of_eventuallyEq ?_ (hw_eq_seq n t hmem_t)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht_lt), self_mem_nhdsWithin] with x hx hxi
    exact hw_eq_seq n x ⟨hxi, hx.le⟩
  have hw_deriv_pos : ∀ t > 0, HasDerivAt w (stairField K (w t)) t :=
    fun t ht => (hw_deriv_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hw_upper : ∀ t ≥ 0, ∀ i : Fin K,
      0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ)) := by
    intro t ht i
    set n : ℕ := ⌈t / Δ⌉₊ + 1
    have ht_le : t ≤ (n : ℝ) * Δ := by
      have h1 : t / Δ ≤ (n : ℝ) := by dsimp only [n]; push_cast; linarith [Nat.le_ceil (t / Δ)]
      exact (div_le_iff₀ hΔ_pos).mp h1
    have hup := staircase_forward_Icc_uniform_upper (K := K) (w := w) (T := (n : ℝ) * Δ)
      (by positivity)
      (fun s hs j => hasDerivWithinAt_pi.mp ((hw_deriv_Ici s hs.1).mono (Icc_subset_Ici_self)) j)
      hw0
    exact hup t ⟨ht, ht_le⟩ i
  have hw_unique : ∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
      ∀ t ≥ 0, u t = w t := by
    intro u hu0 hu_d t ht
    set T : ℝ := t + 1
    have hT_pos : 0 < T := by linarith
    have hu_pi : ∀ s ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (stairField K (u s)) (Ici 0) s :=
      fun s hs => hasDerivWithinAt_pi.mpr (hu_d s hs.1)
    have hu_cont : ContinuousOn u (Icc 0 T) := fun s hs =>
      ((hu_pi s hs).mono Icc_subset_Ici_self).continuousWithinAt
    have hw_cont : ContinuousOn w (Icc 0 T) := fun s hs =>
      ((hw_deriv_Ici s hs.1).mono Icc_subset_Ici_self).continuousWithinAt
    obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT_pos.le) hu_cont.norm
    set Rbig : ℝ := max R ‖u s₀‖
    have hRbig_ge1 : 1 ≤ Rbig := le_trans hR_ge1 (le_max_left _ _)
    have hu_mem : ∀ s ∈ Ico (0 : ℝ) T, u s ∈ closedBall (0 : Fin K → ℝ) Rbig := fun s hs => by
      rw [mem_closedBall_zero_iff]; exact le_trans (hs₀ ⟨hs.1, hs.2.le⟩) (le_max_right _ _)
    have hw_mem : ∀ s ∈ Ico (0 : ℝ) T, w s ∈ closedBall (0 : Fin K → ℝ) Rbig := fun s hs => by
      rw [mem_closedBall_zero_iff]
      refine le_trans ((pi_norm_le_iff_of_nonneg hB_nn).mpr fun i => ?_) (le_trans (by dsimp [R]; linarith) (le_max_left _ _))
      have hb := hw_upper s hs.1 i
      rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
      exact le_trans hb.2 (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)) (by linarith [Real.sqrt_nonneg (K : ℝ)]))
    have heq := ODE_solution_unique_of_mem_Icc_right (a := 0) (b := T)
      (v := fun _ => stairField K) (s := fun _ => closedBall 0 Rbig)
      (K := ⟨stairFieldLip K Rbig, by unfold stairFieldLip; positivity⟩)
      (fun _ _ => stairField_lipschitzOnWith_closedBall hRbig_ge1)
      hu_cont (fun s hs => (hu_pi s ⟨hs.1, hs.2.le⟩).mono (Ici_subset_Ici.mpr hs.1)) hu_mem
      hw_cont (fun s hs => (hw_deriv_Ici s hs.1).mono (Ici_subset_Ici.mpr hs.1)) hw_mem
      (funext fun i => by rw [hu0 i, hw0 i])
    exact heq ⟨ht, by linarith⟩
  exact ⟨w, hw0, hw_deriv_Ici, hw_deriv_pos, hw_upper, hw_unique⟩

/-! ### 4. Unconditional `FULL_TARGET` All-`K` Convergence & Profiles (`∀ K : ℕ`, ZERO `hode`!) -/

/-- Forward-time sublevel exponential convergence on `[T₀, ∞)` (`μ = (1-δ)⁴ / (4(1+δ)²)`). -/
private lemma staircase_forward_sublevel_exp_conv {K : ℕ} {w : ℝ → Fin K → ℝ} {δ T₀ : ℝ}
    (hw_d : ∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => w τ i) (stairField K (w t) i) (Ici 0) t)
    (hw_nn : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i)
    (hT₀ : 0 ≤ T₀) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL_init : staircaseLoss (fun _ => 1) (w T₀) ≤ δ ^ 2 / 2) :
    let μ : ℝ := (1 - δ) ^ 4 / (4 * (1 + δ) ^ 2)
    0 < μ ∧
    (∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
      staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀)))) ∧
    Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
    (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) := by
  intro μ
  have h1m_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have hμ_pos : 0 < μ := by dsimp only [μ]; positivity
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Ici 0) :=
    fun i s hs => (hw_d s hs i).continuousWithinAt
  have hL_cont : ContinuousOn (fun s => staircaseLoss (fun _ => 1) (w s)) (Ici 0) :=
    staircaseLoss_continuous_d56.comp_continuousOn (continuousOn_pi.mpr hcont_i)
  have hL_anti : AntitoneOn (fun s => staircaseLoss (fun _ => 1) (w s)) (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hL_cont
      (fun s hs => by
        have hsp : 0 < s := by rwa [interior_Ici] at hs
        exact (hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsp : 0 < s := by rwa [interior_Ici] at hs
        rw [(hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).deriv]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set Bsub : ℝ := (1 + δ) / (1 - δ)
  have hBsub_pos : 0 < Bsub := by dsimp only [Bsub]; positivity
  have hbox : ∀ t ≥ T₀,
      (∀ m : Fin K, 1 - δ ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val ≤ 1 + δ) ∧
      (∀ i : Fin K, |w t i| ≤ Bsub) := fun t ht => by
    have ht0 : 0 ≤ t := le_trans hT₀ ht
    have hLt : staircaseLoss (fun _ => 1) (w t) ≤ δ ^ 2 / 2 :=
      le_trans (hL_anti hT₀ ht0 ht) hL_init
    have hp := staircase_all_K_sublevel_box hδ0.le (w t) hLt
    refine ⟨hp, fun i => ?_⟩
    rw [abs_of_nonneg (hw_nn t ht0 i)]
    by_cases hi0 : i.val = 0
    · have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hieq : i = ⟨0, hK⟩ := Fin.ext hi0
      rw [hieq, ← prefixProdW_zero_eq_d56 (w t) hK]
      have h1 := (hp ⟨0, hK⟩).2
      dsimp only [Bsub]; rw [le_div_iff₀ h1m_pos]; nlinarith
    · have hfac := prefixProdW_step_mul_d56 (w t) i hi0
      have hprev_lb := (hp ⟨i.val - 1, by omega⟩).1
      have hcur_ub := (hp i).2
      dsimp only [Bsub]; rw [le_div_iff₀ h1m_pos]
      have : w t i * (1 - δ) ≤ w t i * prefixProdW (w t) (i.val - 1) :=
        mul_le_mul_of_nonneg_left hprev_lb (hw_nn t ht0 i)
      linarith
  have hsub : Ici T₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hT₀
  have hgron_anti : AntitoneOn (fun t => Real.exp (2 * μ * (t - T₀)) * staircaseLoss (fun _ => 1) (w t)) (Ici T₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul (hL_cont.mono hsub))
      (fun s hs => by
        have hsT : T₀ < s := by rwa [interior_Ici] at hs
        have hsp : 0 < s := lt_of_le_of_lt hT₀ hsT
        have hLd := hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)
        have hEd : HasDerivAt (fun τ => Real.exp (2 * μ * (τ - T₀))) (2 * μ * Real.exp (2 * μ * (s - T₀))) s :=
          ((((hasDerivAt_id s).sub_const T₀).const_mul (2 * μ)).exp).congr_deriv (by dsimp only [id]; ring)
        exact (hEd.fun_mul hLd).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hsT : T₀ < s := by rwa [interior_Ici] at hs
        have hsp : 0 < s := lt_of_le_of_lt hT₀ hsT
        have hLd := hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)
        have hEd : HasDerivAt (fun τ => Real.exp (2 * μ * (τ - T₀))) (2 * μ * Real.exp (2 * μ * (s - T₀))) s :=
          ((((hasDerivAt_id s).sub_const T₀).const_mul (2 * μ)).exp).congr_deriv (by dsimp only [id]; ring)
        rw [(hEd.fun_mul hLd).deriv]
        obtain ⟨hp, hwb⟩ := hbox s hsT.le
        have hpl_or := staircase_K_indep_pl_of_floor (fun _ => 1) (w s) hBsub_pos.le h1m_pos hwb
          fun m => by
            have := (hp m).1
            rw [abs_of_nonneg (by linarith)]; exact this
        have hpl : 2 * μ * staircaseLoss (fun _ => 1) (w s) ≤ ∑ i : Fin K, stairField K (w s) i ^ 2 := by
          rcases hpl_or with h | h0
          · have hcoef : (1 - δ) ^ 2 / (2 * Bsub ^ 2) = 2 * μ := by
              dsimp only [Bsub, μ]; field_simp [h1m_pos.ne', h1p_pos.ne']; ring
            rwa [hcoef] at h
          · linarith
        have hrew : 2 * μ * Real.exp (2 * μ * (s - T₀)) * staircaseLoss (fun _ => 1) (w s) +
            Real.exp (2 * μ * (s - T₀)) * (-∑ i : Fin K, stairField K (w s) i ^ 2) =
            Real.exp (2 * μ * (s - T₀)) * (2 * μ * staircaseLoss (fun _ => 1) (w s) - ∑ i : Fin K, stairField K (w s) i ^ 2) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hL_exp : ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
      staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀))) := fun t ht => by
    have hle := hgron_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(2 * μ * (t - T₀)))).le
    rw [mul_assoc, mul_comm (staircaseLoss _ _) _, ← mul_assoc, ← Real.exp_add] at this
    simp only [add_neg_cancel, Real.exp_zero, one_mul] at this
    exact this
  have hL_lim : Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t => staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-(2 * μ * (t - T₀))))
      (Eventually.of_forall fun t => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Filter.eventually_of_mem (Ici_mem_atTop T₀) fun t ht => hL_exp t ht) ?_
    have harg : Tendsto (fun t : ℝ => -(2 * μ * (t - T₀))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity : 0 < 2 * μ))
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul (staircaseLoss (fun _ => 1) (w T₀))
  have hp_lim : ∀ m : Fin K, Tendsto (fun t => prefixProdW (w t) m.val) atTop (𝓝 1) := fun m => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun t => Real.sqrt (2 * staircaseLoss (fun _ => 1) (w t)))
      (fun _ => norm_nonneg _) (fun t => ?_) ?_
    · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have h1 := Finset.single_le_sum (f := fun j : Fin K => (prefixProdW (w t) j.val - 1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      unfold staircaseLoss; dsimp only at h1; linarith
    · have h2 : Tendsto (fun t => 2 * staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hL_lim.const_mul 2
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
  have hw_lim : ∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1) := fun i => by
    by_cases hi0 : i.val = 0
    · have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) i.isLt
      have hieq : i = ⟨0, hK⟩ := Fin.ext hi0
      rw [hieq]
      exact (hp_lim ⟨0, hK⟩).congr fun t => prefixProdW_zero_eq_d56 (w t) hK
    · have hdiv : Tendsto (fun t => prefixProdW (w t) i.val / prefixProdW (w t) (i.val - 1)) atTop (𝓝 1) := by
        simpa using (hp_lim i).div (hp_lim ⟨i.val - 1, by omega⟩) one_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [Filter.eventually_of_mem (Ici_mem_atTop T₀) fun t ht => ht] with t ht
      have hprev_ne : prefixProdW (w t) (i.val - 1) ≠ 0 := by
        linarith [(hbox t ht).1 ⟨i.val - 1, by omega⟩ |>.1]
      rw [prefixProdW_step_mul_d56 (w t) i hi0, mul_div_cancel_right₀ _ hprev_ne]
  exact ⟨hμ_pos, hL_exp, hL_lim, hw_lim⟩

/-- Forward-time Phase-1 monotonicity & prefix-product bound on `[0, T]` when `w₀ ≤ 1`. -/
private lemma staircase_forward_phase1_ordering {K : ℕ} {w : ℝ → Fin K → ℝ} {T : ℝ}
    (hw_d : ∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => w τ i) (stairField K (w t) i) (Ici 0) t)
    (hw_nn : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (hT : 0 ≤ T)
    (hw0_le1 : ∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) :
    ∀ s ∈ Icc (0 : ℝ) T,
      (∀ i : Fin K, 0 ≤ w s i ∧ w s i ≤ 1) ∧
      (∀ i j : Fin K, i.val ≤ j.val → w s j ≤ w s i) ∧
      (∀ m : ℕ, 0 ≤ prefixProdW (w s) m ∧ prefixProdW (w s) m ≤ 1) := by
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Icc 0 T) :=
    fun i s hs => ((hw_d s hs.1 i).mono Icc_subset_Ici_self).continuousWithinAt
  have hbal_ind : ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) T,
      (∀ j : Fin K, j.val ≤ k → w s j ≤ 1) ∧
      (∀ h : k < K, prefixProdW (w s) k ≤ 1) ∧
      (∀ i j : Fin K, i.val ≤ j.val → j.val ≤ k → w s j ≤ w s i) := by
    intro k; induction k with
    | zero =>
      intro s hs
      have hle1 : ∀ j : Fin K, j.val ≤ 0 → w s j ≤ 1 := fun j hj => by
        have hK : 0 < K := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        rw [show j = ⟨0, hK⟩ from Fin.ext (by change j.val = 0; omega)]; exact hw0_le1 s hs hK
      refine ⟨hle1, fun _ => ?_, fun i j hij hjk => by
        rw [show i = j from Fin.ext (by omega)]⟩
      unfold prefixProdW; rw [← Finset.prod_filter]
      exact Finset.prod_le_one (fun j _ => hw_nn s hs.1 j) (fun j hj => hle1 j (Finset.mem_filter.mp hj).2)
    | succ k ih =>
      intro s hs
      have hord_step : ∀ hsk : k + 1 < K, ∀ u ∈ Icc (0 : ℝ) T,
          w u ⟨k + 1, hsk⟩ ≤ w u ⟨k, Nat.lt_of_succ_lt hsk⟩ := fun hsk u hu => by
        have hk : k < K := Nat.lt_of_succ_lt hsk
        have hmono : MonotoneOn (fun t => w t ⟨k, hk⟩ ^ 2 - w t ⟨k + 1, hsk⟩ ^ 2) (Icc 0 T) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
            (((hcont_i ⟨k, hk⟩).pow 2).sub ((hcont_i ⟨k + 1, hsk⟩).pow 2))
            (fun τ hτ => by
              have hτo : τ ∈ Ioo 0 T := by rwa [interior_Icc] at hτ
              exact ((((hw_d τ hτo.1.le ⟨k, hk⟩).hasDerivAt (Ici_mem_nhds hτo.1)).pow 2).sub
                (((hw_d τ hτo.1.le ⟨k + 1, hsk⟩).hasDerivAt (Ici_mem_nhds hτo.1)).pow 2)).differentiableAt.differentiableWithinAt)
            fun τ hτ => by
              have hτo : τ ∈ Ioo 0 T := by rwa [interior_Icc] at hτ
              have h1 : HasDerivAt (fun t => w t ⟨k, hk⟩ ^ 2)
                  (2 * w τ ⟨k, hk⟩ * stairField K (w τ) ⟨k, hk⟩) τ :=
                (((hw_d τ hτo.1.le ⟨k, hk⟩).hasDerivAt (Ici_mem_nhds hτo.1)).pow 2).congr_deriv (by norm_num)
              have h2 : HasDerivAt (fun t => w t ⟨k + 1, hsk⟩ ^ 2)
                  (2 * w τ ⟨k + 1, hsk⟩ * stairField K (w τ) ⟨k + 1, hsk⟩) τ :=
                (((hw_d τ hτo.1.le ⟨k + 1, hsk⟩).hasDerivAt (Ici_mem_nhds hτo.1)).pow 2).congr_deriv (by norm_num)
              rw [(h1.fun_sub h2).deriv]
              have hbal := staircase_adj_balance_diff (fun _ => 1) (w τ) ⟨k, hk⟩ hsk
              change w τ ⟨k, hk⟩ * stairField K (w τ) ⟨k, hk⟩ -
                  w τ ⟨k + 1, hsk⟩ * stairField K (w τ) ⟨k + 1, hsk⟩ =
                (1 - prefixProdW (w τ) k) * prefixProdW (w τ) k at hbal
              have hp_le : prefixProdW (w τ) k ≤ 1 := (ih τ ⟨hτo.1.le, hτo.2.le⟩).2.1 hk
              have hp_nn : 0 ≤ prefixProdW (w τ) k := prefixProdW_nonneg_of_nonneg (hw_nn τ hτo.1.le) k
              nlinarith
        have hle := hmono (Set.left_mem_Icc.mpr hT) hu hu.1
        simp only [hw0] at hle
        nlinarith [hw_nn u hu.1 ⟨k, hk⟩, hw_nn u hu.1 ⟨k + 1, hsk⟩]
      have hle1 : ∀ j : Fin K, j.val ≤ k + 1 → w s j ≤ 1 := fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with hjeq | hjlt
        · have hk : k < K := by omega
          have hsk : k + 1 < K := by omega
          exact le_trans (by rw [show j = ⟨k + 1, hsk⟩ from Fin.ext hjeq]; exact hord_step hsk s hs)
            ((ih s hs).1 ⟨k, hk⟩ le_rfl)
        · exact (ih s hs).1 j (Nat.lt_succ_iff.mp hjlt)
      refine ⟨hle1, fun _ => ?_, fun i j hij hjk => ?_⟩
      · unfold prefixProdW; rw [← Finset.prod_filter]
        exact Finset.prod_le_one (fun j _ => hw_nn s hs.1 j) (fun j hj => hle1 j (Finset.mem_filter.mp hj).2)
      · rcases Nat.eq_or_lt_of_le hjk with hjeq | hjlt
        · rcases Nat.eq_or_lt_of_le hij with hieq | hilt
          · rw [show i = j from Fin.ext hieq]
          · have hk : k < K := by omega
            have hsk : k + 1 < K := by omega
            have h1 : w s j ≤ w s ⟨k, hk⟩ := by rw [show j = ⟨k + 1, hsk⟩ from Fin.ext hjeq]; exact hord_step hsk s hs
            exact le_trans h1 ((ih s hs).2.2 i ⟨k, hk⟩ (by change i.val ≤ k; omega) le_rfl)
        · exact (ih s hs).2.2 i j hij (Nat.lt_succ_iff.mp hjlt)
  intro s hs
  refine ⟨fun i => ⟨hw_nn s hs.1 i, (hbal_ind i.val s hs).1 i le_rfl⟩,
    fun i j hij => (hbal_ind j.val s hs).2.2 i j hij le_rfl,
    fun m => ⟨prefixProdW_nonneg_of_nonneg (hw_nn s hs.1) m, by
      unfold prefixProdW; rw [← Finset.prod_filter]
      exact Finset.prod_le_one (fun j _ => hw_nn s hs.1 j) fun j hj =>
        (hbal_ind j.val s hs).1 j le_rfl⟩⟩

/-- **UNCONDITIONAL `FULL_TARGET` ALL-`K` STAIRCASE GRADIENT-FLOW THEOREM (`∀ K : ℕ`, ZERO `hode`!)**:
Removes `hode`, `hnn`, `hbound`, `htail`, and `hL_hit` completely!
For ALL `K : ℕ`, constructs the **unique** global forward-time trajectory `w : ℝ → Fin K → ℝ` on
`[0, ∞)` from `w 0 = 0` and unconditionally establishes:
1. Forward-time ODE on `Ici 0` (true `HasDerivAt` for all `t > 0`) and uniqueness;
2. Uniform upper bound `0 ≤ w t i ≤ √(i + 1) * (1 + √K) ≤ B := √K * (1 + √K)`;
3. Explicit finite entry time `stairLowerTime ε (K - 1)` keeping all coordinates in `[ε, B]`
   (`ε = 1 / (2 * B ^ K)`, for `K ≥ 1`);
4. Finite-time capture of `{L ≤ 1/8}`, `K`-independent `exp(-(t - T₀) / 72)` decay (`μ = 1/144`),
   `L(w t) → 0`, and `∀ i, w t i → 1`;
5. `K`-independent Phase-1 quadratic barrier `w_i(s)^2 / 3 ≤ w_{i+1}(s)` & `3 * (w₀(s)/3)^(2^i) ≤ w_i(s)`
   on any `[0, T]` with `w₀ ≤ 1`;
6. Small-time doubly-exponential upper profile `0 ≤ w_i(t) ≤ (K * t)^(2^i) / 2^i` on `[0, 1 / K]`. -/
theorem staircase_all_K_gf_full_target (K : ℕ) :
    let B : ℝ := Real.sqrt (K : ℝ) * (1 + Real.sqrt (K : ℝ))
    let ε : ℝ := 1 / (2 * B ^ K)
    ∃ w : ℝ → Fin K → ℝ,
      (∀ i : Fin K, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField K (w t)) (Ici 0) t) ∧
      (∀ t > 0, HasDerivAt w (stairField K (w t)) t) ∧
      (∀ u : ℝ → Fin K → ℝ, (∀ i : Fin K, u 0 i = 0) →
        (∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => u τ i) (stairField K (u t) i) (Ici 0) t) →
        ∀ t ≥ 0, u t = w t) ∧
      (∀ t ≥ 0, ∀ i : Fin K,
        0 ≤ w t i ∧ w t i ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) * (1 + Real.sqrt (K : ℝ))) ∧
      (∀ (_ : 0 < K), 0 < ε ∧ 1 ≤ B ∧
        ∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T,
          (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
          (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i)) ∧
      (∀ hK : 0 < K, ∀ t ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
        w t ⟨0, hK⟩ ≤ 1 ∧
        ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val) := by
  intro B ε
  obtain ⟨w, hw0, hw_d_pi, hw_pos, hw_up, hw_uniq⟩ := staircase_all_K_gf_exists_unique_forward K
  have hw_d : ∀ t ≥ 0, ∀ i : Fin K, HasDerivWithinAt (fun τ => w τ i) (stairField K (w t) i) (Ici 0) t :=
    fun t ht i => hasDerivWithinAt_pi.mp (hw_d_pi t ht) i
  have hw_nn : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i := fun t ht i => (hw_up t ht i).1
  have hcont_i : ∀ i : Fin K, ContinuousOn (fun s => w s i) (Ici 0) :=
    fun i s hs => (hw_d s hs i).continuousWithinAt
  have hw_B : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B := fun t ht i =>
    ⟨(hw_up t ht i).1, le_trans (hw_up t ht i).2
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast i.isLt))
        (by linarith [Real.sqrt_nonneg (K : ℝ)]))⟩
  -- Part A: Uniform lower bound via `stairLowerTime`.
  have hlower : ∀ (_ : 0 < K), 0 < ε ∧ 1 ≤ B ∧
      ∀ t ≥ stairLowerTime ε (K - 1), ∀ i : Fin K, ε ≤ w t i ∧ w t i ≤ B := by
    intro hK
    have hsqrtK_ge1 : 1 ≤ Real.sqrt (K : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hK)
    have hB_ge1 : 1 ≤ B := by dsimp only [B]; nlinarith
    have hB_pos : 0 < B := by linarith
    have hε_pos : 0 < ε := by dsimp only [ε]; positivity
    have hεB_eq : ε * B ^ K = 1 / 2 := by dsimp only [ε]; field_simp [pow_ne_zero K hB_pos.ne']
    have htrap : ∀ (i : Fin K) (t_start c : ℝ), 0 ≤ t_start → 0 < c →
        (∀ t ≥ t_start, w t i ≤ ε → c ≤ stairField K (w t) i) →
        ∀ t ≥ t_start + ε / c, ε ≤ w t i := fun i t_start c hts hc hslope => by
      have hhit : ∃ t₁ ∈ Icc t_start (t_start + ε / c), ε ≤ w t₁ i := by
        by_contra hnone; push_neg at hnone
        have hmono : MonotoneOn (fun s => w s i - c * s) (Icc t_start (t_start + ε / c)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (((hcont_i i).mono fun s hs => le_trans hts hs.1).sub (continuousOn_const.mul continuousOn_id))
            (fun s hs => by
              have hso : s ∈ Ioo t_start (t_start + ε / c) := by rwa [interior_Icc] at hs
              have hsp : 0 < s := lt_of_le_of_lt hts hso.1
              exact (((hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).fun_sub ((hasDerivAt_id s).const_mul c)).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hso : s ∈ Ioo t_start (t_start + ε / c) := by rwa [interior_Icc] at hs
              have hsp : 0 < s := lt_of_le_of_lt hts hso.1
              have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
                simpa only [mul_one] using (hasDerivAt_id s).const_mul c
              rw [(((hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).fun_sub hlin).deriv]
              linarith [hslope s hso.1.le (hnone s ⟨hso.1.le, hso.2.le⟩).le]
        have hec : 0 ≤ ε / c := div_nonneg hε_pos.le hc.le
        have hle := hmono (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
        have hmul : c * (t_start + ε / c - t_start) = ε := by field_simp [hc.ne']; ring
        have h_end := hnone (t_start + ε / c) (Set.right_mem_Icc.mpr (by linarith))
        linarith [hw_nn t_start hts i]
      obtain ⟨t₁, ht₁, hwt₁⟩ := hhit
      intro t ht
      have ht₁_le_t : t₁ ≤ t := le_trans ht₁.2 ht
      by_contra hlt; push_neg at hlt
      set S : Set ℝ := {s ∈ Icc t₁ t | ε ≤ w s i}
      have hS_closed : IsClosed S :=
        IsSeqClosed.isClosed fun u y hu hy => by
          have hyI : y ∈ Icc t₁ t := isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun n => (hu n).1)
          have hlim := (hcont_i i y (le_trans (le_trans hts ht₁.1) hyI.1)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy
              (Eventually.of_forall fun n => le_trans (le_trans hts ht₁.1) (hu n).1.1))
          exact ⟨hyI, ge_of_tendsto hlim (Eventually.of_forall fun n => (hu n).2)⟩
      set ts : ℝ := sSup S
      have hS_bdd : BddAbove S := ⟨t, fun _ hs => hs.1.2⟩
      have htsS : ts ∈ S := hS_closed.csSup_mem ⟨t₁, Set.left_mem_Icc.mpr ht₁_le_t, hwt₁⟩ hS_bdd
      have hts_lt : ts < t := lt_of_le_of_ne htsS.1.2 fun h => by rw [h] at htsS; linarith [htsS.2]
      have hle_on : ∀ s ∈ Icc ts t, w s i ≤ ε := fun s hs => by
        rcases hs.1.eq_or_lt with rfl | hgt
        · by_contra hgt1; push_neg at hgt1
          obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp
            (hcont_i i ts (le_trans (le_trans hts ht₁.1) htsS.1.1)) (w ts i - ε) (by linarith)
          set u := ts + min (δ / 2) ((t - ts) / 2)
          have hu_gt : ts < u := by dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (t - ts) / 2)]
          have hu_le : u ≤ t := by dsimp only [u]; linarith [min_le_right (δ / 2) ((t - ts) / 2)]
          have hd : dist u ts < δ := by rw [Real.dist_eq, abs_of_pos (by linarith)]; dsimp only [u]; linarith [min_le_left (δ / 2) ((t - ts) / 2)]
          have hu_ge : ε ≤ w u i := by
            have := hb (le_trans (le_trans hts ht₁.1) (le_trans htsS.1.1 hu_gt.le)) hd
            rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hu_gt.le, hu_le⟩, hu_ge⟩) (not_le.mpr hu_gt)
        · by_contra hgt1; push_neg at hgt1
          exact absurd (le_csSup hS_bdd ⟨⟨le_trans htsS.1.1 hgt.le, hs.2⟩, hgt1.le⟩) (not_le.mpr hgt)
      have hmono : MonotoneOn (fun s => w s i) (Icc ts t) :=
        monotoneOn_of_deriv_nonneg (convex_Icc ts t)
          ((hcont_i i).mono fun s hs => le_trans (le_trans hts ht₁.1) (le_trans htsS.1.1 hs.1))
          (fun s hs => by
            have hso : s ∈ Ioo ts t := by rwa [interior_Icc] at hs
            have hsp : 0 < s := lt_of_le_of_lt (le_trans (le_trans hts ht₁.1) htsS.1.1) hso.1
            exact ((hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hso : s ∈ Ioo ts t := by rwa [interior_Icc] at hs
            have hsp : 0 < s := lt_of_le_of_lt (le_trans (le_trans hts ht₁.1) htsS.1.1) hso.1
            rw [((hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).deriv]
            linarith [hslope s (le_trans ht₁.1 (le_trans htsS.1.1 hso.1.le)) (hle_on s ⟨hso.1.le, hso.2.le⟩)]
      linarith [hmono (Set.left_mem_Icc.mpr hts_lt.le) (Set.right_mem_Icc.mpr hts_lt.le) hts_lt.le, htsS.2]
    have htime_nn : ∀ k : ℕ, 0 ≤ stairLowerTime ε k := by
      intro k; induction k with
      | zero => dsimp [stairLowerTime]; linarith
      | succ k ih => dsimp [stairLowerTime]; positivity
    have htime_mono : ∀ {a b : ℕ}, a ≤ b → stairLowerTime ε a ≤ stairLowerTime ε b := by
      intro a b hab; induction b with
      | zero => rw [Nat.eq_zero_of_le_zero hab]
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · dsimp [stairLowerTime]; linarith [ih (Nat.lt_succ_iff.mp hlt), show 0 ≤ 2 / ε ^ b by positivity]
    have hind : ∀ k : ℕ, ∀ hk : k < K, ∀ t ≥ stairLowerTime ε k, ε ≤ w t ⟨k, hk⟩ := by
      intro k; induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk t ht
        cases k with
        | zero =>
          have hstep : stairLowerTime ε 0 = 0 + ε / (1 / 2) := by dsimp [stairLowerTime]; ring
          exact htrap ⟨0, hk⟩ 0 (1 / 2) le_rfl (by norm_num) (fun s hs hle => by
            have hp_le : ∀ m : Fin K, (0 : ℕ) ≤ m.val → prefixProdW (w s) m.val ≤ 1 / 2 := fun m hm => by
              calc prefixProdW (w s) m.val ≤ ε * B ^ K :=
                    prefixProdW_le_mul_pow_d56 hB_ge1 (hw_nn s hs) (fun j => (hw_B s hs j).2) ⟨0, hk⟩ m hm hle
                _ = 1 / 2 := hεB_eq
            have hg := stairNegGrad_ge_single_term_d56 (hw_nn s hs) ⟨0, hk⟩ hp_le
            have hq : prodExcept (w s) 0 ⟨0, hk⟩ = 1 :=
              Finset.prod_eq_one fun j _ => by
                by_cases hj : j.val ≤ 0 ∧ j ≠ ⟨0, hk⟩
                · exact absurd (Fin.ext (by change j.val = 0; omega)) hj.2
                · simp only [if_neg hj]
            rw [hq, mul_one] at hg; exact hg) t (by rwa [← hstep])
        | succ k =>
          have hstep : stairLowerTime ε (k + 1) = stairLowerTime ε k + ε / (ε ^ (k + 1) / 2) := by
            dsimp [stairLowerTime]; have : ε ≠ 0 := hε_pos.ne'; field_simp [this]; ring
          exact htrap ⟨k + 1, hk⟩ (stairLowerTime ε k) (ε ^ (k + 1) / 2) (htime_nn k) (by positivity)
            (fun s hs hle => by
              have hs0 : 0 ≤ s := le_trans (htime_nn k) hs
              have hp_le : ∀ m : Fin K, k + 1 ≤ m.val → prefixProdW (w s) m.val ≤ 1 / 2 := fun m hm => by
                calc prefixProdW (w s) m.val ≤ ε * B ^ K :=
                      prefixProdW_le_mul_pow_d56 hB_ge1 (hw_nn s hs0) (fun j => (hw_B s hs0 j).2) ⟨k + 1, hk⟩ m hm hle
                  _ = 1 / 2 := hεB_eq
              have hg := stairNegGrad_ge_single_term_d56 (hw_nn s hs0) ⟨k + 1, hk⟩ hp_le
              rw [prodExcept_self_eq_prev_d56] at hg
              have hprev := stairPrevProd_ge_pow_d56 hε_pos.le ⟨k + 1, hk⟩ fun j hj =>
                ih j.val hj j.isLt s (le_trans (htime_mono (by change j.val < k + 1 at hj; omega)) hs)
              dsimp only at hprev; linarith) t (by rwa [← hstep])
    refine ⟨hε_pos, hB_ge1, fun t ht i => ?_⟩
    exact ⟨hind i.val i.isLt t (le_trans (htime_mono (by omega)) ht),
      (hw_B t (le_trans (htime_nn (K - 1)) ht) i).2⟩
  -- Part B: Unconditional zero-hypothesis global convergence (`μ = 1/144`, `2μ = 1/72`).
  have hconv_all :
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (𝓝 1)) := by
    have hL_anti : AntitoneOn (fun s => staircaseLoss (fun _ => 1) (w s)) (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (staircaseLoss_continuous_d56.comp_continuousOn (continuousOn_pi.mpr hcont_i))
        (fun s hs => by
          have hsp : 0 < s := by rwa [interior_Ici] at hs
          exact (hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hsp : 0 < s := by rwa [interior_Ici] at hs
          rw [(hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).deriv]
          exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    set L0 : ℝ := staircaseLoss (fun _ => 1) (w 0)
    have hL_nn : ∀ t, 0 ≤ staircaseLoss (fun _ => 1) (w t) :=
      fun _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    by_cases hL0_zero : L0 = 0
    · obtain ⟨_, hL_exp, hL_lim, hw_lim⟩ := staircase_forward_sublevel_exp_conv hw_d hw_nn le_rfl
        (δ := 1 / 2) (by norm_num) (by norm_num) (by change L0 ≤ _; linarith)
      exact ⟨⟨0, le_rfl, by change L0 ≤ _; linarith, fun t ht => by
        have h := hL_exp t ht
        have harg : -(2 * ((1 - (1 / 2 : ℝ)) ^ 4 / (4 * (1 + 1 / 2) ^ 2)) * (t - 0)) = -((t - 0) / 72) := by ring
        rwa [harg] at h⟩, hL_lim, hw_lim⟩
    have hL0_pos : 0 < L0 := lt_of_le_of_ne (hL_nn 0) (Ne.symm hL0_zero)
    have hgrad_small : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
        ∑ i : Fin K, (stairField K (w t) i) ^ 2 ≤ 2 * L0 / ((n : ℝ) + 1) := by
      intro n; by_contra hbig; push_neg at hbig
      set c : ℝ := 2 * L0 / ((n : ℝ) + 1)
      have hsub : Icc (n : ℝ) (2 * (n : ℝ) + 1) ⊆ Ici 0 := fun s hs => le_trans (Nat.cast_nonneg n) hs.1
      have hanti_lin : AntitoneOn (fun s => staircaseLoss (fun _ => 1) (w s) + c * s)
          (Icc (n : ℝ) (2 * (n : ℝ) + 1)) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (((staircaseLoss_continuous_d56.comp_continuousOn (continuousOn_pi.mpr hcont_i)).mono hsub).add
            (continuousOn_const.mul continuousOn_id))
          (fun s hs => by
            have hso : s ∈ Ioo (n : ℝ) (2 * (n : ℝ) + 1) := by rwa [interior_Icc] at hs
            have hsp : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg n) hso.1
            exact ((hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).fun_add
              ((hasDerivAt_id s).const_mul c)).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hso : s ∈ Ioo (n : ℝ) (2 * (n : ℝ) + 1) := by rwa [interior_Icc] at hs
            have hsp : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg n) hso.1
            have hlin : HasDerivAt (fun u => c * u) c s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul c
            rw [((hasDerivAt_loss_d56 fun i => (hw_d s hsp.le i).hasDerivAt (Ici_mem_nhds hsp)).fun_add hlin).deriv]
            linarith [hbig s hso.1.le]
      have hle := hanti_lin (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
      have hc_mul : c * ((2 * (n : ℝ) + 1) - (n : ℝ)) = 2 * L0 := by
        dsimp only [c]; have : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [this]; ring
      have hLn_le : staircaseLoss (fun _ => 1) (w (n : ℝ)) ≤ L0 :=
        hL_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Nat.cast_nonneg n)) (Nat.cast_nonneg n)
      dsimp only at hle; linarith [hL_nn (2 * (n : ℝ) + 1)]
    choose tseq htseq_ge htseq_grad using hgrad_small
    have hcomp : IsCompact (Set.univ.pi fun _ : Fin K => Icc (0 : ℝ) B) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨wStar, hwStar_mem, φ, hφ_mono, hwStar_lim⟩ :=
      hcomp.tendsto_subseq fun n i _ => hw_B (tseq n) (le_trans (Nat.cast_nonneg n) (htseq_ge n)) i
    have hgn_cont : Continuous (fun u : Fin K → ℝ => ∑ i : Fin K, (stairField K u i) ^ 2) :=
      continuous_finset_sum _ fun i _ => (stairField_continuous_d56 i).pow 2
    have hgn_lim2 : Tendsto (fun k => ∑ i : Fin K, (stairField K (w (tseq (φ k))) i) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k : ℕ => 2 * L0 / ((k : ℝ) + 1))
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun k => le_trans (htseq_grad (φ k)) (div_le_div_of_nonneg_left (by linarith [hL_nn 0]) (by positivity)
          (add_le_add (Nat.cast_le.mpr (hφ_mono.id_le k)) le_rfl))) ?_
      have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [div_eq_mul_inv] using ht.const_mul (2 * L0)
    have hgn_zero : ∑ i : Fin K, (stairField K wStar i) ^ 2 = 0 :=
      tendsto_nhds_unique ((hgn_cont.tendsto wStar).comp hwStar_lim) hgn_lim2
    have hwStar_ones : ∀ i : Fin K, wStar i = 1 :=
      (staircase_unique_crit_pt_ones wStar fun j => (hwStar_mem j (Set.mem_univ j)).1).mp fun i =>
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hgn_zero i (Finset.mem_univ i))
    have hL_star : staircaseLoss (fun _ => 1) wStar = 0 := by
      unfold staircaseLoss
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => by
        have hp1 : prefixProdW wStar m.val = 1 :=
          Finset.prod_eq_one fun j _ => by split_ifs <;> simp [hwStar_ones j]
        simp [hp1])
    have hL_sub_lim : Tendsto (fun k => staircaseLoss (fun _ => 1) (w (tseq (φ k)))) atTop (𝓝 0) := by
      rw [← hL_star]; exact (staircaseLoss_continuous_d56.tendsto wStar).comp hwStar_lim
    obtain ⟨k0, hk0⟩ := (hL_sub_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
    set T₀ : ℝ := tseq (φ k0)
    have hT₀_nn : 0 ≤ T₀ := le_trans (Nat.cast_nonneg (φ k0)) (htseq_ge (φ k0))
    obtain ⟨_, hL_exp, hL_lim, hw_lim⟩ := staircase_forward_sublevel_exp_conv hw_d hw_nn hT₀_nn
      (δ := 1 / 2) (by norm_num) (by norm_num) (by dsimp [T₀]; linarith)
    exact ⟨⟨T₀, hT₀_nn, by dsimp [T₀]; linarith, fun t ht => by
      have h := hL_exp t ht
      have harg : -(2 * ((1 - (1 / 2 : ℝ)) ^ 4 / (4 * (1 + 1 / 2) ^ 2)) * (t - T₀)) = -((t - T₀) / 72) := by ring
      rwa [harg] at h⟩, hL_lim, hw_lim⟩
  -- Part C: `K`-independent Phase-1 quadratic lower barrier.
  have hquad : ∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, ∀ hK : 0 < K, w s ⟨0, hK⟩ ≤ 1) →
      ∀ s ∈ Icc (0 : ℝ) T,
        (∀ (i : Fin K) (hs : i.val + 1 < K), w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩) ∧
        (∀ (i : Fin K) (hK : 0 < K), 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ i.val) ≤ w s i) := by
    intro T hT hw0_le1
    have hord := staircase_forward_phase1_ordering hw_d hw_nn hw0 hT hw0_le1
    have hadj : ∀ (i : Fin K) (hs : i.val + 1 < K), ∀ s ∈ Icc (0 : ℝ) T,
        w s i ^ 2 / 3 ≤ w s ⟨i.val + 1, hs⟩ := by
      intro i hs
      let j : Fin K := ⟨i.val + 1, hs⟩
      let φ : ℝ → ℝ := fun s => (max 0 (w s i ^ 2 / 3 - w s j)) ^ 2
      have hanti : AntitoneOn φ (Icc 0 T) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
          ((ContinuousOn.sup continuousOn_const ((((hcont_i i).mono Icc_subset_Ici_self).pow 2 |>.div_const 3).sub
            ((hcont_i j).mono Icc_subset_Ici_self))).pow 2)
          (fun s hsI => by
            have hso : s ∈ Ioo 0 T := by rwa [interior_Icc] at hsI
            have hd_i := (hw_d s hso.1.le i).hasDerivAt (Ici_mem_nhds hso.1)
            have hd_j := (hw_d s hso.1.le j).hasDerivAt (Ici_mem_nhds hso.1)
            exact ((hasDerivAt_posPartSq_d56 _).comp s (((hd_i.pow 2).div_const 3).fun_sub hd_j)).differentiableAt.differentiableWithinAt)
          fun s hsI => by
            have hso : s ∈ Ioo 0 T := by rwa [interior_Icc] at hsI
            have hs' : s ∈ Icc 0 T := ⟨hso.1.le, hso.2.le⟩
            have hd_i := (hw_d s hso.1.le i).hasDerivAt (Ici_mem_nhds hso.1)
            have hd_j := (hw_d s hso.1.le j).hasDerivAt (Ici_mem_nhds hso.1)
            have hsq : HasDerivAt (fun u => w u i ^ 2 / 3) ((2 / 3 : ℝ) * w s i * stairField K (w s) i) s :=
              ((hd_i.pow 2).div_const 3).congr_deriv (by norm_num; ring)
            rw [show deriv φ s = _ from ((hasDerivAt_posPartSq_d56 _).comp s (hsq.fun_sub hd_j)).deriv]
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
              change w s i * stairField K (w s) i - w s j * stairField K (w s) j =
                (1 - prefixProdW (w s) i.val) * prefixProdW (w s) i.val at hbal
              have hgj_lb : (1 - prefixProdW (w s) i.val * w s j) * prefixProdW (w s) i.val ≤
                  stairField K (w s) j := by
                have hfac : prefixProdW (w s) (i.val + 1) = w s j * prefixProdW (w s) i.val := by
                  simpa [j] using prefixProdW_step_mul_d56 (w s) j (by dsimp [j]; omega)
                unfold stairField stairNegGrad; rw [← Finset.sum_filter]
                have hsing := Finset.single_le_sum
                  (f := fun m : Fin K => (1 - prefixProdW (w s) m.val) * prodExcept (w s) m.val j)
                  (fun m _ => mul_nonneg (by linarith [(ho.2.2 m.val).2])
                    (prodExcept_nonneg_of_nonneg (fun k => (ho.1 k).1) m.val j))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩)
                dsimp only at hsing
                rw [show prodExcept (w s) j.val j = prefixProdW (w s) i.val from
                  by simpa [j] using prodExcept_succ_self_eq_prefix_d56 (w s) i hs] at hsing
                have hp_eq : prefixProdW (w s) j.val = prefixProdW (w s) i.val * w s j := by
                  dsimp [j]; rw [hfac]; ring
                rwa [hp_eq] at hsing
              have hbracket : 0 ≤ (1 - (2 / 3 : ℝ) * w s j) * (1 - prefixProdW (w s) i.val * w s j) -
                  (2 / 3 : ℝ) * (1 - prefixProdW (w s) i.val) := by
                have h1 : (7 / 9 : ℝ) ≤ 1 - (2 / 3 : ℝ) * w s j := by linarith
                have h2 : 1 - (1 / 3 : ℝ) * prefixProdW (w s) i.val ≤ 1 - prefixProdW (w s) i.val * w s j := by nlinarith
                have hm := mul_le_mul h1 h2 (by nlinarith) (by linarith)
                linarith
              have hdiff_le : (2 / 3 : ℝ) * w s i * stairField K (w s) i - stairField K (w s) j ≤ 0 := by
                have hwi_eq : (2 / 3 : ℝ) * w s i * stairField K (w s) i =
                    (2 / 3 : ℝ) * ((1 - prefixProdW (w s) i.val) * prefixProdW (w s) i.val +
                      w s j * stairField K (w s) j) := by linarith
                rw [hwi_eq]
                have hmul := mul_le_mul_of_nonneg_left hgj_lb (by linarith : 0 ≤ 1 - (2 / 3 : ℝ) * w s j)
                nlinarith
              exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (le_max_left 0 _)) hdiff_le
      intro s hsI
      have hle := hanti (Set.left_mem_Icc.mpr hT) hsI hsI.1
      rw [show φ 0 = 0 by dsimp [φ]; simp [hw0]] at hle
      linarith [le_max_right 0 (w s i ^ 2 / 3 - w s j), sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))]
    intro s hsI
    refine ⟨fun i hs => hadj i hs s hsI, fun i hK => ?_⟩
    have hcasc : ∀ k : ℕ, ∀ hk : k < K, 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k) ≤ w s ⟨k, hk⟩ := by
      intro k; induction k with
      | zero => intro hk; simp only [pow_zero, pow_one]; linarith
      | succ k ih =>
        intro hsk
        have hk : k < K := Nat.lt_of_succ_lt hsk
        have hsq := pow_le_pow_left₀
          (mul_nonneg (by norm_num) (pow_nonneg (div_nonneg ((hord s hsI).1 ⟨0, hK⟩).1 (by norm_num)) _))
          (ih hk) 2
        have hpow : (3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ k)) ^ 2 / 3 = 3 * (w s ⟨0, hK⟩ / 3) ^ (2 ^ (k + 1)) := by
          rw [mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring]; ring
        linarith [hadj ⟨k, hk⟩ hsk s hsI]
    exact hcasc i.val i.isLt
  -- Part D: Small-time doubly-exponential upper profile on `[0, 1 / K]`.
  have hdexp : ∀ hK : 0 < K, ∀ t ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
      w t ⟨0, hK⟩ ≤ 1 ∧ ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ ((K : ℝ) * t) ^ (2 ^ i.val) / (2 : ℝ) ^ i.val := by
    intro hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hinv_nn : 0 ≤ 1 / (K : ℝ) := by positivity
    have hcont0 : ContinuousOn (fun s => w s ⟨0, hK⟩) (Icc 0 (1 / (K : ℝ))) :=
      (hcont_i ⟨0, hK⟩).mono Icc_subset_Ici_self
    have hw0_le1 : ∀ s ∈ Icc (0 : ℝ) (1 / (K : ℝ)), w s ⟨0, hK⟩ ≤ 1 := by
      by_contra hnot; push_neg at hnot
      obtain ⟨sb, hsb, hgt1⟩ := hnot
      set S : Set ℝ := {s ∈ Icc (0 : ℝ) (1 / (K : ℝ)) | 1 ≤ w s ⟨0, hK⟩}
      have hS_closed : IsClosed S :=
        IsSeqClosed.isClosed fun u y hu hy => by
          have hyI : y ∈ Icc (0 : ℝ) (1 / (K : ℝ)) := isClosed_Icc.mem_of_tendsto hy (Eventually.of_forall fun n => (hu n).1)
          have hlim := (hcont0 y hyI).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy (Eventually.of_forall fun n => (hu n).1))
          exact ⟨hyI, ge_of_tendsto hlim (Eventually.of_forall fun n => (hu n).2)⟩
      have hS_bdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
      set t₁ : ℝ := sInf S
      have ht₁S : t₁ ∈ S := hS_closed.csInf_mem ⟨sb, hsb, hgt1.le⟩ hS_bdd
      have ht₁_le : ∀ s ∈ Icc (0 : ℝ) t₁, w s ⟨0, hK⟩ ≤ 1 := fun s hs => by
        rcases hs.2.eq_or_lt with rfl | hlt
        · by_contra hgt; push_neg at hgt
          obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.mp (hcont0 t₁ ht₁S.1) (w t₁ ⟨0, hK⟩ - 1) (by linarith)
          have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁S.1.1 fun heq => by
            have := ht₁S.2; rw [← heq, hw0] at this; linarith
          set u := t₁ - min (δ / 2) (t₁ / 2)
          have hu0 : 0 ≤ u := by dsimp only [u]; linarith [min_le_right (δ / 2) (t₁ / 2)]
          have hult : u < t₁ := by dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < t₁ / 2)]
          have hd : dist u t₁ < δ := by rw [Real.dist_eq, abs_of_neg (by linarith)]; dsimp only [u]; linarith [min_le_left (δ / 2) (t₁ / 2)]
          have hu_ge : 1 ≤ w u ⟨0, hK⟩ := by
            have := hb ⟨hu0, le_trans hult.le ht₁S.1.2⟩ hd; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
          exact absurd (csInf_le hS_bdd ⟨⟨hu0, le_trans hult.le ht₁S.1.2⟩, hu_ge⟩) (not_le.mpr hult)
        · by_contra hgt; push_neg at hgt
          exact absurd (csInf_le hS_bdd ⟨⟨hs.1, le_trans hlt.le ht₁S.1.2⟩, hgt.le⟩) (not_le.mpr hlt)
      have hwt₁_eq : w t₁ ⟨0, hK⟩ = 1 := le_antisymm (ht₁_le t₁ (Set.right_mem_Icc.mpr ht₁S.1.1)) ht₁S.2
      have ht₁_lt_inv : t₁ < 1 / (K : ℝ) := lt_of_le_of_ne ht₁S.1.2 fun heq => by
        have := ht₁_le sb (by rwa [heq]); linarith
      have hord₁ := staircase_forward_phase1_ordering hw_d hw_nn hw0 ht₁S.1.1 (fun s hs _ => ht₁_le s hs)
      have hmono : MonotoneOn (fun s => (K : ℝ) * s - w s ⟨0, hK⟩) (Icc 0 t₁) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t₁)
          ((continuousOn_const.mul continuousOn_id).sub (hcont0.mono (Icc_subset_Icc_right ht₁S.1.2)))
          (fun s hs => by
            have hso : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
            exact (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub ((hw_d s hso.1.le ⟨0, hK⟩).hasDerivAt (Ici_mem_nhds hso.1))).differentiableAt.differentiableWithinAt)
          fun s hs => by
            have hso : s ∈ Ioo 0 t₁ := by rwa [interior_Icc] at hs
            have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
              simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
            rw [(hlin.fun_sub ((hw_d s hso.1.le ⟨0, hK⟩).hasDerivAt (Ici_mem_nhds hso.1))).deriv]
            have hg := stairNegGrad_le_K_prev_d56 (hord₁ s ⟨hso.1.le, hso.2.le⟩).1 ⟨0, hK⟩
            have hprev0 : stairPrevProd (w s) ⟨0, hK⟩ = 1 := Finset.prod_eq_one fun _ _ => by simp
            rw [hprev0, mul_one] at hg; linarith
      have hle := hmono (Set.left_mem_Icc.mpr ht₁S.1.1) (Set.right_mem_Icc.mpr ht₁S.1.1) ht₁S.1.1
      simp only [mul_zero, hw0, sub_zero] at hle
      have hKt_lt : (K : ℝ) * t₁ < 1 := by
        have := mul_lt_mul_of_pos_left ht₁_lt_inv hKpos
        rwa [mul_one_div_cancel hKpos.ne'] at this
      linarith
    have hord := staircase_forward_phase1_ordering hw_d hw_nn hw0 hinv_nn (fun s hs _ => hw0_le1 s hs)
    have hind : ∀ k : ℕ, ∀ hk : k < K, ∀ s ∈ Icc (0 : ℝ) (1 / (K : ℝ)),
        w s ⟨k, hk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ k) / (2 : ℝ) ^ k ∧
        prefixProdW (w s) k ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1) - 1) := by
      intro k; induction k with
      | zero =>
        intro hk
        have hmono : MonotoneOn (fun s => (K : ℝ) * s - w s ⟨0, hk⟩) (Icc 0 (1 / (K : ℝ))) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (K : ℝ)))
            ((continuousOn_const.mul continuousOn_id).sub ((hcont_i ⟨0, hk⟩).mono Icc_subset_Ici_self))
            (fun s hs => by
              have hso : s ∈ Ioo 0 (1 / (K : ℝ)) := by rwa [interior_Icc] at hs
              exact (((hasDerivAt_id s).const_mul (K : ℝ)).fun_sub ((hw_d s hso.1.le ⟨0, hk⟩).hasDerivAt (Ici_mem_nhds hso.1))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hso : s ∈ Ioo 0 (1 / (K : ℝ)) := by rwa [interior_Icc] at hs
              have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
                simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
              rw [(hlin.fun_sub ((hw_d s hso.1.le ⟨0, hk⟩).hasDerivAt (Ici_mem_nhds hso.1))).deriv]
              have hg := stairNegGrad_le_K_prev_d56 (hord s ⟨hso.1.le, hso.2.le⟩).1 ⟨0, hk⟩
              have hprev0 : stairPrevProd (w s) ⟨0, hk⟩ = 1 := Finset.prod_eq_one fun _ _ => by simp
              rw [hprev0, mul_one] at hg; linarith
        intro s hs
        have hle := hmono (Set.left_mem_Icc.mpr hinv_nn) hs hs.1
        simp only [mul_zero, hw0, sub_zero] at hle
        have hw_le : w s ⟨0, hk⟩ ≤ (K : ℝ) * s := by linarith
        exact ⟨by simpa using hw_le, by rw [prefixProdW_zero_eq_d56 (w s) hk]; simpa using hw_le⟩
      | succ k ih =>
        intro hsk
        have hk : k < K := Nat.lt_of_succ_lt hsk
        set n : ℕ := 2 ^ (k + 1)
        have hn_pos : 0 < n := by dsimp [n]; positivity
        have hn_cast : (n : ℝ) = (2 : ℝ) ^ (k + 1) := by dsimp [n]; push_cast; rfl
        have hmono : MonotoneOn (fun s => ((K : ℝ) * s) ^ n / (2 : ℝ) ^ (k + 1) - w s ⟨k + 1, hsk⟩)
            (Icc 0 (1 / (K : ℝ))) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (K : ℝ)))
            ((((continuousOn_const.mul continuousOn_id).pow n).div_const _).sub ((hcont_i ⟨k + 1, hsk⟩).mono Icc_subset_Ici_self))
            (fun s hs => by
              have hso : s ∈ Ioo 0 (1 / (K : ℝ)) := by rwa [interior_Icc] at hs
              exact (((((hasDerivAt_id s).const_mul (K : ℝ)).pow n).div_const _).fun_sub
                ((hw_d s hso.1.le ⟨k + 1, hsk⟩).hasDerivAt (Ici_mem_nhds hso.1))).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hso : s ∈ Ioo 0 (1 / (K : ℝ)) := by rwa [interior_Icc] at hs
              have hlin : HasDerivAt (fun u : ℝ => (K : ℝ) * u) (K : ℝ) s := by
                simpa only [mul_one] using (hasDerivAt_id s).const_mul (K : ℝ)
              have hpow : HasDerivAt (fun u : ℝ => ((K : ℝ) * u) ^ n / (2 : ℝ) ^ (k + 1))
                  ((K : ℝ) * ((K : ℝ) * s) ^ (n - 1)) s :=
                ((hlin.pow n).div_const ((2 : ℝ) ^ (k + 1))).congr_deriv (by
                  rw [← hn_cast]; have : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
                  field_simp [this])
              rw [(hpow.fun_sub ((hw_d s hso.1.le ⟨k + 1, hsk⟩).hasDerivAt (Ici_mem_nhds hso.1))).deriv]
              have hg := stairNegGrad_le_K_prev_d56 (hord s ⟨hso.1.le, hso.2.le⟩).1 ⟨k + 1, hsk⟩
              have hprev_eq : stairPrevProd (w s) ⟨k + 1, hsk⟩ = prefixProdW (w s) k := by
                rw [← prodExcept_self_eq_prev_d56]
                exact prodExcept_succ_self_eq_prefix_d56 (w s) ⟨k, hk⟩ hsk
              rw [hprev_eq] at hg
              nlinarith [(ih hk s ⟨hso.1.le, hso.2.le⟩).2]
        intro s hs
        have hle := hmono (Set.left_mem_Icc.mpr hinv_nn) hs hs.1
        simp only [mul_zero, zero_pow hn_pos.ne', zero_div, hw0, sub_zero] at hle
        have hw_le : w s ⟨k + 1, hsk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) / (2 : ℝ) ^ (k + 1) := by
          dsimp [n] at hle; linarith
        refine ⟨hw_le, ?_⟩
        have hfac : prefixProdW (w s) (k + 1) = w s ⟨k + 1, hsk⟩ * prefixProdW (w s) k := by
          simpa using prefixProdW_step_mul_d56 (w s) ⟨k + 1, hsk⟩ (by dsimp only; omega)
        rw [hfac]
        have hKs_nn : 0 ≤ (K : ℝ) * s := mul_nonneg hKpos.le hs.1
        have hw_le' : w s ⟨k + 1, hsk⟩ ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) :=
          le_trans hw_le (div_le_self (pow_nonneg hKs_nn _) (one_le_pow₀ (by norm_num)))
        calc w s ⟨k + 1, hsk⟩ * prefixProdW (w s) k
            ≤ ((K : ℝ) * s) ^ (2 ^ (k + 1)) * ((K : ℝ) * s) ^ (2 ^ (k + 1) - 1) :=
              mul_le_mul hw_le' (ih hk s hs).2 ((hord s hs).2.2 k).1 (pow_nonneg hKs_nn _)
          _ = ((K : ℝ) * s) ^ (2 ^ (k + 1) + (2 ^ (k + 1) - 1)) := (pow_add _ _ _).symm
          _ = ((K : ℝ) * s) ^ (2 ^ (k + 2) - 1) := by
              congr 1
              have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
              have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
              omega
    intro t ht
    exact ⟨hw0_le1 t ht, fun i => ⟨((hord t ht).1 i).1, (hind i.val i.isLt t ht).1⟩⟩
  exact ⟨w, hw0, hw_d_pi, hw_pos, hw_uniq, hw_up, hlower, hconv_all.1, hconv_all.2.1, hconv_all.2.2, hquad, hdexp⟩

/-! ### 5. Concrete Non-Vacuous Witnesses (`CONCRETE_INSTANCE` + `COUNTEREXAMPLE`) -/

/-- **Concrete Non-Vacuous Witness (`K = 1` vs. `K = 2, 3, 4` Blowup + `K = 4, 5` `FULL_TARGET`)**:
1. `K = 1`: global two-sided solution exists on all of `ℝ` (`w(t) = 1 - exp(-t)`).
2. `K = 2, 3, 4`: NO global two-sided solution exists on all of `ℝ` (finite negative-time blowup!).
3. `K = 4`: **unconditional `∃ w`** global forward-time solution with `B = 6`, `ε = 1/2592`,
   `μ = 1/144` (`exp(-(t - T₀)/72)`), `L → 0`, `w_i → 1`, and `3(w₀/3)^8 ≤ w₃`.
4. `K = 5`: **unconditional `∃ w`** global forward-time solution with `w₄(1/10) ≤ 1/1048576`. -/
theorem d56_all_k_staircase_full_target_witness :
    (∃ w : ℝ → Fin 1 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 1 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 2 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 2 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 3 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 3 (w t) i) t) ∧
    (¬ ∃ w : ℝ → Fin 4 → ℝ, (∀ i, w 0 i = 0) ∧
      ∀ t : ℝ, ∀ i, HasDerivAt (fun τ => w τ i) (stairField 4 (w t) i) t) ∧
    (∃ w : ℝ → Fin 4 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 4 (w t)) (Ici 0) t) ∧
      (∀ t ≥ 0, ∀ i : Fin 4, 0 ≤ w t i ∧ w t i ≤ 6) ∧
      (∀ t ≥ stairLowerTime (1 / 2592) 3, ∀ i : Fin 4, (1 / 2592 : ℝ) ≤ w t i ∧ w t i ≤ 6) ∧
      (∃ T₀ : ℝ, 0 ≤ T₀ ∧ staircaseLoss (fun _ => 1) (w T₀) ≤ 1 / 8 ∧
        ∀ t ≥ T₀, staircaseLoss (fun _ => 1) (w t) ≤
          staircaseLoss (fun _ => 1) (w T₀) * Real.exp (-((t - T₀) / 72))) ∧
      Tendsto (fun t => staircaseLoss (fun _ => 1) (w t)) atTop (𝓝 0) ∧
      (∀ i : Fin 4, Tendsto (fun t => w t i) atTop (𝓝 1)) ∧
      (∀ T ≥ 0, (∀ s ∈ Icc (0 : ℝ) T, w s 0 ≤ 1) →
        ∀ s ∈ Icc (0 : ℝ) T, 3 * (w s 0 / 3) ^ 8 ≤ w s 3)) ∧
    (∃ w : ℝ → Fin 5 → ℝ,
      (∀ i, w 0 i = 0) ∧
      (∀ t ≥ 0, HasDerivWithinAt w (stairField 5 (w t)) (Ici 0) t) ∧
      w (1 / 10) 4 ≤ 1 / 1048576) := by
  refine ⟨staircase_k1_global_twosided_exists,
    staircase_all_K_ge2_no_global_twosided_ode_from_zero (by norm_num),
    staircase_all_K_ge2_no_global_twosided_ode_from_zero (by norm_num),
    staircase_all_K_ge2_no_global_twosided_ode_from_zero (by norm_num),
    ?_, ?_⟩
  · obtain ⟨w, hw0, hw_d, _, _, hw_up, hlo, hconv, hL_lim, hw_lim, hquad, _⟩ :=
      staircase_all_K_gf_full_target 4
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hB4 : Real.sqrt ((4 : ℕ) : ℝ) * (1 + Real.sqrt ((4 : ℕ) : ℝ)) = 6 := by
      rw [Nat.cast_ofNat, hsqrt4]; norm_num
    have hε4 : (1 : ℝ) / (2 * (6 : ℝ) ^ 4) = 1 / 2592 := by norm_num
    refine ⟨w, hw0, hw_d,
      fun t ht i => ⟨(hw_up t ht i).1, le_trans (hw_up t ht i).2 (by
        have h1 : Real.sqrt ((i.val + 1 : ℕ) : ℝ) ≤ 2 := by
          rw [← hsqrt4]; exact Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)
        rw [Nat.cast_ofNat, hsqrt4]; linarith)⟩,
      by simpa only [hB4, hε4, show 4 - 1 = 3 by norm_num] using (hlo (by norm_num)).2.2,
      hconv, hL_lim, hw_lim,
      fun T hT hle1 s hs => by simpa using (hquad T hT (fun u hu _ => hle1 u hu) s hs).2 3 (by norm_num)⟩
  · obtain ⟨w, hw0, hw_d, _, _, _, _, _, _, _, _, hdexp⟩ :=
      staircase_all_K_gf_full_target 5
    refine ⟨w, hw0, hw_d, ?_⟩
    have h := (hdexp (by norm_num) (1 / 10) ⟨by norm_num, by norm_num⟩).2 4 |>.2
    norm_num at h; exact h

end TheoryLab.NNSubRiemannian.D56AllKStaircaseGlobalWellPosed
