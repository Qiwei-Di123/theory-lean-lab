import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D50AllKStaircaseBalancePLAndEscape

/-!
# D52 (`D-1` | `D38 × D40 × D41 × D50`):
# All-`K` Exact Sequential-Unlocking Discrete GD, Sharp `w₀ ≤ (1 + √K)/2` Ceiling,
# and Complete Zero-Hypothesis `K = 2` Discharge of `D50` (`B = 5/4, p₁ ≤ 1`)

Advances `FRAMEWORK.md` **`D-1`** along three orthogonal fronts left open by `D50`:

1. **Exact All-`K` Discrete-GD Sequential Monomial Unlocking (`staircase_all_K_discrete_sequential_unlock`)**:
   Starting from exact zero `w(0) = 0` with ANY `0 < η < 1 / K²` and ANY `K ≥ 1`:
   - `w(t)_k = 0` identically for ALL `t ≤ k` (monomial `x_0 ⋯ x_k` stays strictly zero before step `k + 1`);
   - `0 < w(t)_k < 1` strictly for ALL `k < t ≤ K` (exact emergence time = `k + 1` steps, in stark
     contrast to leap-`K` parity `χ_{[K]}` which stays frozen at `0` forever via `D38.leap_zero_trap`!).

2. **Sharp Unconditional All-`K` Continuous-GF `w₀` Overshoot Ceiling (`staircase_all_K_gf_w0_ceiling`)**:
   For ANY `K ≥ 1` and ANY `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` from `w(0) = 0`
   (zero upper-bound or nonnegativity hypothesis!):
   **`∀ t ≥ 0, w t 0 ≤ (1 + √K) / 2`** (proved via a clean `first_exit_deriv_nonneg` barrier lemma
   applied to `(1 + √K)/2 + ε` and letting `ε → 0⁺`!).

3. **Zero-Hypothesis `K = 2` Discharge of `D50`'s `hbound` & `htail` (`staircase_k2_gf_discharges_d50`)**:
   From exact zero `w(0) = (0, 0)` (with zero assumed upper bounds `hbound` or tail bounds `htail`!),
   proves for ALL `t ≥ 0`:
   - `0 ≤ w t 0 ≤ 5 / 4`, `0 ≤ w t 1 ≤ 1 ≤ 5 / 4`, and `prefixProdW (w t) 1 = w t 0 * w t 1 ≤ 1`;
   - Feeds directly into `D50.staircase_all_K_global_gf_exp_conv` (`B = 5/4`) to obtain
     **unconditional** capture `L(T) ≤ 1/8` in **`T ≤ 100`**, global exponential decay
     `L(t) ≤ (1/8) e^{-2(t - T)/25} → 0`, and coordinatewise convergence `w(t) → (1, 1)`!

4. **Concrete Witness (`d52_staircase_witness`)**:
   - `K = 4, η = 1/32 < 1/16`: exact sequential activation schedule across all 4 coordinates
     (`w_k(t) = 0` for `t ≤ k`, `0 < w_k(k + 1) < 1` for `k = 0, 1, 2, 3`);
   - `K = 4` sharp `w₀` ceiling `(1 + √4) / 2 = 3/2`;
   - `K = 2` unconditional `D50` capture bound `T ≤ 100` and `L(t) ≤ (1/8) e^{-2(t - T)/25}`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D40Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase

namespace TheoryLab.NNSubRiemannian.D52StaircaseFull

/-! ### Helper: Reusable First-Exit Derivative Barrier Lemma -/

/-- If `f` is `C¹` with `f 0 < B` and `B < f t` (`t ≥ 0`), then there exists a first-crossing time
`t₀ ∈ (0, t)` such that `f t₀ = B`, **`∀ s ∈ [0, t₀], f s ≤ B`**, and **`0 ≤ f' t₀`**. -/
lemma exists_first_exit_deriv_nonneg {f f' : ℝ → ℝ} {B t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ s, HasDerivAt f (f' s) s) (h0 : f 0 < B) (hgt : B < f t) :
    ∃ t0 : ℝ, 0 < t0 ∧ t0 < t ∧ f t0 = B ∧ (∀ s ∈ Set.Icc (0 : ℝ) t0, f s ≤ B) ∧ 0 ≤ f' t0 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  set S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | B ≤ f s}
  have htS : t ∈ S := ⟨⟨ht, le_rfl⟩, hgt.le⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
  set t0 : ℝ := sInf S
  have hclosed : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have ht0S : t0 ∈ S := hclosed.csInf_mem ⟨t, htS⟩ hSbdd
  have ht0_pos : 0 < t0 := lt_of_le_of_ne ht0S.1.1 fun heq => by rw [← heq] at ht0S; linarith [ht0S.2]
  have hbelow : ∀ s ∈ Set.Ico (0 : ℝ) t0, f s < B := fun s hs => by
    by_contra hge; push_neg at hge
    exact absurd (csInf_le hSbdd ⟨⟨hs.1, le_trans hs.2.le ht0S.1.2⟩, hge⟩) (not_le.mpr hs.2)
  have hft0 : f t0 = B := by
    refine le_antisymm ?_ ht0S.2
    by_contra hgt'; push_neg at hgt'
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (f t0 - B) (by linarith)
    set s := t0 - min (δ / 2) (t0 / 2)
    have hs_mem : s ∈ Set.Ico (0 : ℝ) t0 := ⟨by linarith [min_le_right (δ / 2) (t0 / 2)],
      by linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < t0 / 2)]⟩
    have hdist : dist s t0 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hs_mem.2])]
      dsimp only [s]; linarith [min_le_left (δ / 2) (t0 / 2)]
    have hws := hball hdist
    rw [Real.dist_eq] at hws
    linarith [(abs_lt.mp hws).1, hbelow s hs_mem]
  have ht0_lt : t0 < t := lt_of_le_of_ne ht0S.1.2 fun heq => by rw [heq] at hft0; linarith
  have hle_all : ∀ s ∈ Set.Icc (0 : ℝ) t0, f s ≤ B := fun s hs => by
    rcases hs.2.eq_or_lt with rfl | hlt
    · exact hft0.le
    · exact (hbelow s ⟨hs.1, hlt⟩).le
  have hderiv_nn : 0 ≤ f' t0 := by
    by_contra hneg; push_neg at hneg
    have hmem_ev := (hf t0).tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)
    rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hmem_ev
    obtain ⟨δ, hδ, hmem⟩ := hmem_ev
    set ε := min (δ / 2) (t0 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    have hball_mem : -ε ∈ Metric.ball (0 : ℝ) δ ∩ Set.Iio 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hε_pos]
          dsimp only [ε]; linarith [min_le_left (δ / 2) (t0 / 2)], Set.mem_Iio.mpr (neg_lt_zero.mpr hε_pos)⟩
    have hslope_neg : (-ε)⁻¹ * (f (t0 + -ε) - f t0) < 0 := by
      have h := hmem hball_mem
      simpa [smul_eq_mul] using h
    have hslope_nn : 0 ≤ (-ε)⁻¹ * (f (t0 + -ε) - f t0) := by
      have h1 : f (t0 + -ε) ≤ B := hle_all (t0 + -ε) ⟨by linarith [min_le_right (δ / 2) (t0 / 2)], by linarith⟩
      rw [hft0, inv_neg, neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hε_pos.le) (by linarith))
    linarith
  exact ⟨t0, ht0_pos, ht0_lt, hft0, hle_all, hderiv_nn⟩

/-! ### 1. Exact All-`K` Discrete-GD Sequential Monomial Unlocking -/

/-- Exact `stairNegGrad` formula in terms of `stairPrevProd` and `stairTailProd`. -/
lemma stairNegGrad_eq_prev_sum {K : ℕ} (w : Fin K → ℝ) (i : Fin K) :
    stairNegGrad (fun _ => 1) w i =
      stairPrevProd w i * ∑ m : Fin K,
        if i.val ≤ m.val then (1 - prefixProdW w m.val) * stairTailProd w i m.val else 0 := by
  unfold stairNegGrad; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases him : i.val ≤ m.val
  · simp only [him, ↓reduceIte]; rw [prodExcept_eq_prev_mul_tail w i him]; ring
  · simp [him]

lemma stairPrevProd_eq_zero_of_lt {K : ℕ} (w : Fin K → ℝ) {i j : Fin K}
    (hji : j.val < i.val) (hz : w j = 0) : stairPrevProd w i = 0 := by
  unfold stairPrevProd; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hji, hz])

lemma prefixProdW_eq_zero_of_le {K : ℕ} (w : Fin K → ℝ) {i : Fin K} {m : ℕ}
    (him : i.val ≤ m) (hz : w i = 0) : prefixProdW w m = 0 := by
  unfold prefixProdW; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [him, hz])

/-- **Exact All-`K` Sequential Monomial Unlocking**:
Under discrete fixed-step GD `w_{t+1} = stairGDStep 1 η w_t` from exact zero `w_0 = 0`
with ANY `0 < η < 1 / K²` and ANY `K ≥ 1`:
1. `w_t k = 0` identically for ALL `t ≤ k.val`;
2. `0 < w_t k ≤ t * η * K < 1` strictly for ALL `k.val < t ≤ K`! -/
theorem staircase_all_K_discrete_sequential_unlock {K : ℕ} (hK : 1 ≤ K) {η : ℝ}
    (hη0 : 0 < η) (hηK : η < 1 / ((K : ℝ) ^ 2)) :
    let w : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] (fun _ => 0)
    ∀ t : ℕ, t ≤ K →
      (∀ k : Fin K, t ≤ k.val → w t k = 0) ∧
      (∀ k : Fin K, k.val < t → 0 < w t k ∧ w t k ≤ (t : ℝ) * (η * (K : ℝ)) ∧ w t k < 1) := by
  intro w t ht
  have hw_succ : ∀ s, w (s + 1) = stairGDStep (fun _ => 1) η (w s) := fun s =>
    Function.iterate_succ_apply' (stairGDStep (fun _ => 1) η) s (fun _ => 0)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hK2η : (K : ℝ) * (η * (K : ℝ)) < 1 := by
    have := (lt_div_iff₀ (pow_pos hK_pos 2)).mp hηK; nlinarith
  induction t with
  | zero => exact ⟨fun _ _ => rfl, fun _ h => by omega⟩
  | succ t ih =>
      obtain ⟨hzero, hpos⟩ := ih (Nat.le_of_succ_le ht)
      have hw_nonneg : ∀ j : Fin K, 0 ≤ w t j ∧ w t j < 1 := fun j => by
        by_cases hj : j.val < t
        · exact ⟨(hpos j hj).1.le, (hpos j hj).2.2⟩
        · have hz := hzero j (by omega); exact ⟨hz.ge, by linarith⟩
      have hp_bd : ∀ m : Fin K, 0 ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val < 1 := fun m => by
        refine ⟨prefixProdW_nonneg_of_nonneg (fun j => (hw_nonneg j).1) m.val, ?_⟩
        unfold prefixProdW
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        simp only [le_refl, ↓reduceIte]
        have hrest_nn : 0 ≤ ∏ j ∈ Finset.univ.erase m, (if j.val ≤ m.val then w t j else 1) :=
          Finset.prod_nonneg fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num
        have hrest_le : ∏ j ∈ Finset.univ.erase m, (if j.val ≤ m.val then w t j else 1) ≤ 1 :=
          Finset.prod_le_one (fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num)
            (fun j _ => by split_ifs; exact (hw_nonneg j).2.le; norm_num)
        nlinarith [(hw_nonneg m).1, (hw_nonneg m).2]
      have hgrad_bd : ∀ k : Fin K,
          0 ≤ stairNegGrad (fun _ => 1) (w t) k ∧ stairNegGrad (fun _ => 1) (w t) k ≤ (K : ℝ) := fun k => by
        rw [stairNegGrad_eq_prev_sum]
        have hprev_nn : 0 ≤ stairPrevProd (w t) k :=
          Finset.prod_nonneg fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num
        have hprev_le : stairPrevProd (w t) k ≤ 1 :=
          Finset.prod_le_one (fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num)
            (fun j _ => by split_ifs; exact (hw_nonneg j).2.le; norm_num)
        have hterm : ∀ m : Fin K,
            0 ≤ (if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0) ∧
            (if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0) ≤ 1 :=
          fun m => by
            split_ifs
            · have ht_nn : 0 ≤ stairTailProd (w t) k m.val :=
                Finset.prod_nonneg fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num
              have ht_le : stairTailProd (w t) k m.val ≤ 1 :=
                Finset.prod_le_one (fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num)
                  (fun j _ => by split_ifs; exact (hw_nonneg j).2.le; norm_num)
              exact ⟨mul_nonneg (by linarith [(hp_bd m).2]) ht_nn,
                by nlinarith [(hp_bd m).1, (hp_bd m).2]⟩
            · exact ⟨le_rfl, zero_le_one⟩
        have hsum_nn : 0 ≤ ∑ m : Fin K,
            if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0 :=
          Finset.sum_nonneg fun m _ => (hterm m).1
        have hsum_le : ∑ m : Fin K,
            (if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0) ≤ (K : ℝ) := by
          calc _ ≤ ∑ _m : Fin K, (1 : ℝ) := Finset.sum_le_sum fun m _ => (hterm m).2
            _ = (K : ℝ) := by simp
        exact ⟨mul_nonneg hprev_nn hsum_nn, by nlinarith⟩
      constructor
      · intro k hk
        rw [hw_succ t]; unfold stairGDStep
        have hk0 : w t k = 0 := hzero k (by omega)
        have htK : t < K := by omega
        have hprev0 : stairPrevProd (w t) k = 0 :=
          stairPrevProd_eq_zero_of_lt (w t) (j := ⟨t, htK⟩) (by dsimp only; omega) (hzero ⟨t, htK⟩ le_rfl)
        rw [hk0, stairNegGrad_eq_prev_sum, hprev0, zero_mul, mul_zero, add_zero]
      · intro k hk
        rw [hw_succ t]; unfold stairGDStep
        have hg := hgrad_bd k
        have hw_le_prev : w t k ≤ (t : ℝ) * (η * (K : ℝ)) := by
          by_cases hk_eq : k.val = t
          · rw [hzero k (by omega)]; positivity
          · exact (hpos k (by omega)).2.1
        have hw_ub : w t k + η * stairNegGrad (fun _ => 1) (w t) k ≤ ((t + 1 : ℕ) : ℝ) * (η * (K : ℝ)) := by
          push_cast; nlinarith [hg.2, hη0]
        have hlt1 : ((t + 1 : ℕ) : ℝ) * (η * (K : ℝ)) < 1 := by
          have htK : ((t + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast ht
          nlinarith [mul_pos hη0 hK_pos]
        refine ⟨?_, hw_ub, lt_of_le_of_lt hw_ub hlt1⟩
        by_cases hk_eq : k.val = t
        · rw [hzero k (by omega), zero_add, stairNegGrad_eq_prev_sum]
          have hprev_pos : 0 < stairPrevProd (w t) k := by
            unfold stairPrevProd
            refine Finset.prod_pos fun j _ => ?_
            split_ifs with hjk
            · exact (hpos j (by omega)).1
            · norm_num
          have hsum_pos : 0 < ∑ m : Fin K,
              if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0 := by
            refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun m : Fin K =>
              if k.val ≤ m.val then (1 - prefixProdW (w t) m.val) * stairTailProd (w t) k m.val else 0)
              (fun m _ => by
                dsimp only; split_ifs
                · exact mul_nonneg (by linarith [(hp_bd m).2])
                    (Finset.prod_nonneg fun j _ => by split_ifs; exact (hw_nonneg j).1; norm_num)
                · exact le_rfl) (Finset.mem_univ k))
            simp only [le_refl, ↓reduceIte]
            have hpk0 : prefixProdW (w t) k.val = 0 := prefixProdW_eq_zero_of_le (w t) le_rfl (hzero k (by omega))
            have htail1 : stairTailProd (w t) k k.val = 1 :=
              Finset.prod_eq_one fun j _ => by split_ifs with h; omega; rfl
            rw [hpk0, htail1]; norm_num
          exact mul_pos hη0 (mul_pos hprev_pos hsum_pos)
        · linarith [(hpos k (by omega)).1, mul_nonneg hη0.le hg.1]

/-! ### 2. Sharp Unconditional All-`K` `w₀ ≤ (1 + √K) / 2` Overshoot Ceiling -/

/-- **Sharp Unconditional All-`K` `w₀` Ceiling**:
Along ANY `C¹` gradient-flow trajectory of the `α = 1` staircase from `w(0) = 0`
(for ANY `K ≥ 1`, zero assumed bounds!), **`∀ t ≥ 0, w t 0 ≤ (1 + √K) / 2`**. -/
theorem staircase_all_K_gf_w0_ceiling {K : ℕ} (hK : 0 < K)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin K, w 0 i = 0) (t : ℝ) (ht : 0 ≤ t) :
    w t ⟨0, hK⟩ ≤ (1 + Real.sqrt (K : ℝ)) / 2 := by
  set B₀ : ℝ := (1 + Real.sqrt (K : ℝ)) / 2
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hB₀_ge1 : 1 ≤ B₀ := by
    have : 1 ≤ Real.sqrt (K : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK_ge1
    dsimp only [B₀]; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set B : ℝ := B₀ + ε
  by_contra hgt; push_neg at hgt
  obtain ⟨t0, _, _, hwt0, _, hderiv_nn⟩ := exists_first_exit_deriv_nonneg ht
    (fun s => hode s ⟨0, hK⟩) (by rw [hw0]; linarith) hgt
  have hce := staircase_coord_energy_eq (fun _ => 1) (w t0) ⟨0, hK⟩
  dsimp only at hce; rw [hwt0] at hce
  have hp0 : prefixProdW (w t0) 0 = B := by
    unfold prefixProdW
    rw [Finset.prod_eq_single ⟨0, hK⟩]
    · simp [hwt0]
    · intro j _ hj; have : ¬ (j.val ≤ 0) := fun h => hj (Fin.ext (by dsimp only; omega)); simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_neg : ∑ m : Fin K, (if (0 : ℕ) ≤ m.val then (1 - prefixProdW (w t0) m.val) *
      prefixProdW (w t0) m.val else 0) < 0 := by
    have hsplit : ∑ m : Fin K, (if (0 : ℕ) ≤ m.val then (1 - prefixProdW (w t0) m.val) *
        prefixProdW (w t0) m.val else 0) =
        (B - B ^ 2) + ∑ m ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K),
          (1 - prefixProdW (w t0) m.val) * prefixProdW (w t0) m.val := by
      simp only [Nat.zero_le, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hK⟩), hp0]; ring
    rw [hsplit]
    have hrest : ∑ m ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K),
        (1 - prefixProdW (w t0) m.val) * prefixProdW (w t0) m.val ≤ ((K : ℝ) - 1) / 4 := by
      calc _ ≤ ∑ _m ∈ Finset.univ.erase (⟨0, hK⟩ : Fin K), (1 / 4 : ℝ) :=
              Finset.sum_le_sum fun m _ => by nlinarith [sq_nonneg (prefixProdW (w t0) m.val - 1 / 2)]
        _ = ((Finset.univ.erase (⟨0, hK⟩ : Fin K)).card : ℝ) * (1 / 4 : ℝ) := by simp [nsmul_eq_mul]
        _ = ((K : ℝ) - 1) / 4 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub hK]; norm_num; ring
    have hB₀sq : B₀ - B₀ ^ 2 + ((K : ℝ) - 1) / 4 = 0 := by
      dsimp only [B₀]; nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) K)]
    dsimp only [B] at *; nlinarith
  nlinarith

/-! ### 3. Zero-Hypothesis `K = 2` Discharge of `D50` (`B = 5/4, p₁ ≤ 1`) -/

/-- Exact `K = 2` `stairNegGrad` formulas. -/
lemma k2_grad_exact (w : Fin 2 → ℝ) :
    stairNegGrad (fun _ => 1) w 0 = (1 - w 0) + w 1 * (1 - w 0 * w 1) ∧
    stairNegGrad (fun _ => 1) w 1 = w 0 * (1 - w 0 * w 1) ∧
    prefixProdW w 0 = w 0 ∧ prefixProdW w 1 = w 0 * w 1 := by
  have hp0 : prefixProdW w 0 = w 0 := by unfold prefixProdW; rw [Fin.prod_univ_two]; norm_num
  have hp1 : prefixProdW w 1 = w 0 * w 1 := by unfold prefixProdW; rw [Fin.prod_univ_two]; norm_num
  refine ⟨?_, ?_, hp0, hp1⟩
  · simp only [stairNegGrad, prodExcept, Fin.sum_univ_two, Fin.prod_univ_two,
      Fin.val_zero, Fin.val_one, hp0, hp1]; norm_num; ring
  · simp only [stairNegGrad, prodExcept, Fin.sum_univ_two, Fin.prod_univ_two,
      Fin.val_zero, Fin.val_one, hp0, hp1]; norm_num; ring

/-- **Complete Zero-Hypothesis `K = 2` Discharge of `D50`**:
From exact zero `w(0) = (0, 0)` with only `∀ t ≥ 0, ∀ i, 0 ≤ w t i` (ZERO upper bounds `hbound`
and ZERO tail bounds `htail` assumed!), proves:
1. `0 ≤ w t 0 ≤ 5/4`, `0 ≤ w t 1 ≤ 1 ≤ 5/4`, and `prefixProdW (w t) 1 ≤ 1` for ALL `t ≥ 0`;
2. Directly invokes `D50.staircase_all_K_global_gf_exp_conv` (`B = 5/4`): capture `L(T) ≤ 1/8` in
   **`T ≤ 100`**, global decay `L(t) ≤ (1/8) e^{-2(t - T)/25} → 0`, and `w(t) → (1, 1)`! -/
theorem staircase_k2_gf_discharges_d50 {w : ℝ → Fin 2 → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hw0 : ∀ i : Fin 2, w 0 i = 0)
    (hnn : ∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    (∀ t ≥ 0, w t 0 ≤ 5 / 4 ∧ w t 1 ≤ 5 / 4 ∧ prefixProdW (w t) 1 ≤ 1) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) ∧
      Tendsto L atTop (𝓝 0) ∧
      (∀ i : Fin 2, Tendsto (fun t => w t i) atTop (𝓝 1))) := by
  intro L
  have hx_ode : ∀ t, HasDerivAt (fun s => w s 0) ((1 - w t 0) + w t 1 * (1 - w t 0 * w t 1)) t :=
    fun t => (k2_grad_exact (w t)).1 ▸ hode t 0
  have hy_ode : ∀ t, HasDerivAt (fun s => w s 1) (w t 0 * (1 - w t 0 * w t 1)) t :=
    fun t => (k2_grad_exact (w t)).2.1 ▸ hode t 1
  have hp1_ode : ∀ t, HasDerivAt (fun s => w s 0 * w s 1)
      (w t 1 * (1 - w t 0) + (w t 0 ^ 2 + w t 1 ^ 2) * (1 - w t 0 * w t 1)) t :=
    fun t => ((hx_ode t).mul (hy_ode t)).congr_deriv (by ring)
  have hbal_ode : ∀ t, HasDerivAt (fun s => w s 0 ^ 2 - w s 1 ^ 2)
      (2 * (1 - w t 0) * w t 0) t :=
    fun t => (((hx_ode t).pow 2).sub ((hy_ode t).pow 2)).congr_deriv (by ring)
  have hL_d : ∀ t : ℝ, HasDerivAt L (- ∑ i : Fin 2, stairNegGrad (fun _ => 1) (w t) i ^ 2) t :=
    fun t => (hasDerivAt_staircaseLoss_comp (fun _ => 1) (hode t)).congr_deriv (by
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hL_anti : AntitoneOn L (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hL_d t).continuousAt).continuousOn
      (fun t _ => (hL_d t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hL_d t).deriv]; exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hL_eq_zero : ∀ s ≥ 0, w s 0 = 1 → w s 1 = 1 → ∀ u ≥ s, w u 0 * w u 1 = 1 := by
    intro s hs hx1 hy1 u hu
    have hLs : L s = 0 := by
      dsimp only [L]; unfold staircaseLoss
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, (k2_grad_exact _).2.2.1,
        (k2_grad_exact _).2.2.2, hx1, hy1]; norm_num
    have hLu_le : L u ≤ 0 := (hL_anti hs (le_trans hs hu) hu).trans_eq hLs
    have hterm : (w u 0 * w u 1 - 1) ^ 2 ≤ 0 := by
      dsimp only [L] at hLu_le; unfold staircaseLoss at hLu_le
      rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, (k2_grad_exact _).2.2.1, (k2_grad_exact _).2.2.2] at hLu_le
      nlinarith [sq_nonneg (w u 0 - 1)]
    nlinarith [sq_nonneg (w u 0 * w u 1 - 1)]
  -- (1) `w t 0 ≤ 5/4` for all `t ≥ 0`
  have hx_ub : ∀ t ≥ 0, w t 0 ≤ 5 / 4 := fun t ht => by
    by_contra hgt; push_neg at hgt
    obtain ⟨t0, ht0_nn, _, hxt0, _, hd_nn⟩ := exists_first_exit_deriv_nonneg ht hx_ode
      (by rw [hw0]; norm_num) hgt
    have hyt0 := hnn t0 ht0_nn.le 1
    rw [hxt0] at hd_nn
    nlinarith [sq_nonneg (w t0 1 - 2 / 5)]
  -- (2) `w t 0 * w t 1 ≤ 1` for all `t ≥ 0`
  have hp1_ub : ∀ t ≥ 0, w t 0 * w t 1 ≤ 1 := fun t ht => by
    by_contra hgt; push_neg at hgt
    obtain ⟨t0, ht0_nn, ht0_lt, hp1t0, hp1_le_all, hd_nn⟩ := exists_first_exit_deriv_nonneg ht hp1_ode
      (by rw [hw0 0, hw0 1]; norm_num) hgt
    have ht0_nn' : 0 ≤ t0 := ht0_nn.le
    rw [hp1t0] at hd_nn
    have hyt0_pos : 0 < w t0 1 := by
      by_contra hle; push_neg at hle
      have := hnn t0 ht0_nn' 1; have hy0 : w t0 1 = 0 := le_antisymm hle this
      rw [hy0, mul_zero] at hp1t0; norm_num at hp1t0
    have hxt0_le1 : w t0 0 ≤ 1 := by nlinarith [hyt0_pos, hd_nn]
    rcases hxt0_le1.eq_or_lt with hxeq1 | hxt0_lt1
    · have hyt0_eq1 : w t0 1 = 1 := by rw [hxeq1, one_mul] at hp1t0; exact hp1t0
      have := hL_eq_zero t0 ht0_nn' hxeq1 hyt0_eq1 t ht0_lt.le
      linarith
    · have hbal_neg : w t0 0 ^ 2 - w t0 1 ^ 2 < 0 := by nlinarith [hnn t0 ht0_nn' 0]
      by_cases hall1 : ∀ s ∈ Set.Icc (0 : ℝ) t0, w s 0 ≤ 1
      · have hmono : MonotoneOn (fun s => w s 0 ^ 2 - w s 1 ^ 2) (Set.Icc 0 t0) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t0)
            (continuous_iff_continuousAt.mpr fun s => (hbal_ode s).continuousAt).continuousOn
            (fun s _ => (hbal_ode s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hbal_ode s).deriv]
              have hsI := interior_subset hs
              nlinarith [hall1 s hsI, hnn s hsI.1 0])
        have hge := hmono ⟨le_rfl, ht0_nn'⟩ ⟨ht0_nn', le_rfl⟩ ht0_nn'
        dsimp only at hge; rw [hw0 0, hw0 1] at hge; norm_num at hge; linarith
      · push_neg at hall1
        obtain ⟨s1, hs1, hxs1⟩ := hall1
        set R : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t0 | 1 ≤ w s 0}
        have hclosedR : IsClosed R := isClosed_Icc.inter
          (isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun s => (hx_ode s).continuousAt))
        have hRbdd : BddAbove R := ⟨t0, fun _ hs => hs.1.2⟩
        set s0 : ℝ := sSup R
        have hs0R : s0 ∈ R := hclosedR.csSup_mem ⟨s1, hs1, hxs1.le⟩ hRbdd
        have hs0_lt : s0 < t0 := lt_of_le_of_ne hs0R.1.2 fun heq => by rw [heq] at hs0R; linarith [hs0R.2]
        have hbelow : ∀ s ∈ Set.Ioc s0 t0, w s 0 < 1 := fun s hs => by
          by_contra hge; push_neg at hge
          exact absurd (le_csSup hRbdd ⟨⟨le_trans hs0R.1.1 hs.1.le, hs.2⟩, hge⟩) (not_le.mpr hs.1)
        have hxs0 : w s0 0 = 1 := by
          refine le_antisymm ?_ hs0R.2
          by_contra hgt1; push_neg at hgt1
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hx_ode s0).continuousAt (w s0 0 - 1) (by linarith)
          set u := s0 + min (δ / 2) ((t0 - s0) / 2)
          have hu_mem : u ∈ Set.Ioc s0 t0 :=
            ⟨by dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (t0 - s0) / 2)],
             by dsimp only [u]; linarith [min_le_right (δ / 2) ((t0 - s0) / 2)]⟩
          have hdist : dist u s0 < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith [hu_mem.1])]
            dsimp only [u]; linarith [min_le_left (δ / 2) ((t0 - s0) / 2)]
          have hwu := hball hdist
          rw [Real.dist_eq] at hwu
          linarith [(abs_lt.mp hwu).1, hbelow u hu_mem]
        have hmono : MonotoneOn (fun s => w s 0 ^ 2 - w s 1 ^ 2) (Set.Icc s0 t0) :=
          monotoneOn_of_deriv_nonneg (convex_Icc s0 t0)
            (continuous_iff_continuousAt.mpr fun s => (hbal_ode s).continuousAt).continuousOn
            (fun s _ => (hbal_ode s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hbal_ode s).deriv]
              have hsI := interior_subset hs
              rw [interior_Icc] at hs
              have hlt1 : w s 0 < 1 := hbelow s ⟨hs.1, hsI.2⟩
              nlinarith [hnn s (le_trans hs0R.1.1 hsI.1) 0])
        have hbal_ge : w s0 0 ^ 2 - w s0 1 ^ 2 ≤ w t0 0 ^ 2 - w t0 1 ^ 2 :=
          hmono ⟨le_rfl, hs0_lt.le⟩ ⟨hs0_lt.le, le_rfl⟩ hs0_lt.le
        have hys0_gt1 : 1 < w s0 1 := by
          rw [hxs0] at hbal_ge; nlinarith [hnn s0 hs0R.1.1 1]
        have hps0 : w s0 0 * w s0 1 ≤ 1 := hp1_le_all s0 hs0R.1
        rw [hxs0, one_mul] at hps0; linarith
  -- (3) `w t 1 ≤ 5/4` for all `t ≥ 0`
  have hy_ub : ∀ t ≥ 0, w t 1 ≤ 5 / 4 := fun t ht => by
    by_cases h1 : 1 ≤ w t 0
    · nlinarith [hp1_ub t ht, hnn t ht 1]
    · push_neg at h1
      by_cases hall1 : ∀ s ∈ Set.Icc (0 : ℝ) t, w s 0 ≤ 1
      · have hmono : MonotoneOn (fun s => w s 0 ^ 2 - w s 1 ^ 2) (Set.Icc 0 t) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (continuous_iff_continuousAt.mpr fun s => (hbal_ode s).continuousAt).continuousOn
            (fun s _ => (hbal_ode s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hbal_ode s).deriv]
              have hsI := interior_subset hs
              nlinarith [hall1 s hsI, hnn s hsI.1 0])
        have hge := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        dsimp only at hge; rw [hw0 0, hw0 1] at hge; norm_num at hge; nlinarith [hnn t ht 0, hnn t ht 1]
      · push_neg at hall1
        obtain ⟨s1, hs1, hxs1⟩ := hall1
        set R : Set ℝ := {s ∈ Set.Icc (0 : ℝ) t | 1 ≤ w s 0}
        have hclosedR : IsClosed R := isClosed_Icc.inter
          (isClosed_le continuous_const (continuous_iff_continuousAt.mpr fun s => (hx_ode s).continuousAt))
        have hRbdd : BddAbove R := ⟨t, fun _ hs => hs.1.2⟩
        set s0 : ℝ := sSup R
        have hs0R : s0 ∈ R := hclosedR.csSup_mem ⟨s1, hs1, hxs1.le⟩ hRbdd
        have hs0_lt : s0 < t := lt_of_le_of_ne hs0R.1.2 fun heq => by rw [heq] at hs0R; linarith [hs0R.2]
        have hbelow : ∀ s ∈ Set.Ioc s0 t, w s 0 < 1 := fun s hs => by
          by_contra hge; push_neg at hge
          exact absurd (le_csSup hRbdd ⟨⟨le_trans hs0R.1.1 hs.1.le, hs.2⟩, hge⟩) (not_le.mpr hs.1)
        have hxs0 : w s0 0 = 1 := by
          refine le_antisymm ?_ hs0R.2
          by_contra hgt1; push_neg at hgt1
          obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hx_ode s0).continuousAt (w s0 0 - 1) (by linarith)
          set u := s0 + min (δ / 2) ((t - s0) / 2)
          have hu_mem : u ∈ Set.Ioc s0 t :=
            ⟨by dsimp only [u]; linarith [lt_min (by linarith : 0 < δ / 2) (by linarith : 0 < (t - s0) / 2)],
             by dsimp only [u]; linarith [min_le_right (δ / 2) ((t - s0) / 2)]⟩
          have hdist : dist u s0 < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith [hu_mem.1])]
            dsimp only [u]; linarith [min_le_left (δ / 2) ((t - s0) / 2)]
          have hwu := hball hdist
          rw [Real.dist_eq] at hwu
          linarith [(abs_lt.mp hwu).1, hbelow u hu_mem]
        have hys0 : w s0 1 ≤ 1 := by have := hp1_ub s0 hs0R.1.1; rw [hxs0, one_mul] at this; exact this
        have hmono : MonotoneOn (fun s => w s 0 ^ 2 - w s 1 ^ 2) (Set.Icc s0 t) :=
          monotoneOn_of_deriv_nonneg (convex_Icc s0 t)
            (continuous_iff_continuousAt.mpr fun s => (hbal_ode s).continuousAt).continuousOn
            (fun s _ => (hbal_ode s).differentiableAt.differentiableWithinAt)
            (fun s hs => by
              rw [(hbal_ode s).deriv]
              have hsI := interior_subset hs
              rw [interior_Icc] at hs
              have hlt1 : w s 0 < 1 := hbelow s ⟨hs.1, hsI.2⟩
              nlinarith [hnn s (le_trans hs0R.1.1 hsI.1) 0])
        have hge := hmono ⟨le_rfl, hs0_lt.le⟩ ⟨hs0_lt.le, le_rfl⟩ hs0_lt.le
        dsimp only at hge; rw [hxs0] at hge; nlinarith [hnn s0 hs0R.1.1 1, hnn t ht 0, hnn t ht 1]
  have hbound : ∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i ∧ w t i ≤ 5 / 4 := fun t ht i => by
    fin_cases i
    · exact ⟨hnn t ht 0, hx_ub t ht⟩
    · exact ⟨hnn t ht 1, hy_ub t ht⟩
  have htail : ∀ t ≥ 0, ∀ r : Fin 2, prefixProdW (w t) r.val < 1 / 2 →
      ∀ m : Fin 2, r.val ≤ m.val → prefixProdW (w t) m.val ≤ 1 := fun t ht r hr m hrm => by
    fin_cases m
    · change r.val ≤ 0 at hrm; change prefixProdW (w t) 0 ≤ 1
      have hr0 : r = 0 := Fin.ext (by change r.val = 0; omega)
      subst hr0; change prefixProdW (w t) 0 < 1 / 2 at hr; linarith
    · change prefixProdW (w t) 1 ≤ 1; rw [(k2_grad_exact (w t)).2.2.2]; exact hp1_ub t ht
  have hd50 := staircase_all_K_global_gf_exp_conv (K := 2) (by norm_num) (B := 5 / 4) (by norm_num)
    hode hbound htail
  have hL0 : L 0 = 1 := by
    dsimp only [L]; unfold staircaseLoss
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, (k2_grad_exact _).2.2.1, (k2_grad_exact _).2.2.2, hw0 0, hw0 1]; norm_num
  obtain ⟨T, hT0, hTbd, hLT, hdec, hLlim, hwlim⟩ := hd50.2
  refine ⟨fun t ht => ⟨hx_ub t ht, hy_ub t ht, by rw [(k2_grad_exact (w t)).2.2.2]; exact hp1_ub t ht⟩,
    T, hT0, by dsimp only [L] at hL0; dsimp only at hTbd; rw [hL0] at hTbd; norm_num at hTbd; exact hTbd, hLT,
    fun t ht => by simpa [show (t - T) / (8 * ((5 / 4 : ℝ) ^ 2)) = (2 * (t - T)) / 25 by ring] using hdec t ht,
    hLlim, hwlim⟩

/-! ### 4. Concrete Witnesses (`K = 4` Unlocking & Ceiling, `K = 2` Unconditional `D50`) -/

/-- **D52 Concrete Witnesses**:
1. `K = 4, η = 1/32`: exact step-by-step monomial unlocking schedule
   (`w_k(t) = 0` for `t ≤ k`, `0 < w_k(k + 1) < 1` for `k = 0, 1, 2, 3`);
2. `K = 4` sharp `w₀` overshoot ceiling: `(1 + √4) / 2 = 3 / 2`;
3. `K = 2` unconditional `D50` capture bound `T ≤ 100` and decay `L(t) ≤ (1/8) e^{-2(t-T)/25}`. -/
theorem d52_staircase_witness :
    (let w : ℕ → Fin 4 → ℝ := fun t => (stairGDStep (fun _ => 1) (1 / 32))^[t] (fun _ => 0)
     w 1 1 = 0 ∧ w 1 2 = 0 ∧ w 1 3 = 0 ∧ 0 < w 1 0 ∧ w 1 0 < 1 ∧
     w 2 2 = 0 ∧ w 2 3 = 0 ∧ 0 < w 2 1 ∧ w 2 1 < 1 ∧
     w 3 3 = 0 ∧ 0 < w 3 2 ∧ w 3 2 < 1 ∧
     0 < w 4 3 ∧ w 4 3 < 1) ∧
    (1 + Real.sqrt (4 : ℝ)) / 2 = 3 / 2 ∧
    (∀ w : ℝ → Fin 2 → ℝ,
      (∀ t : ℝ, ∀ i : Fin 2, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) →
      (∀ i : Fin 2, w 0 i = 0) →
      (∀ t ≥ 0, ∀ i : Fin 2, 0 ≤ w t i) →
      ∃ T : ℝ, 0 ≤ T ∧ T ≤ 100 ∧ staircaseLoss (fun _ => 1) (w T) ≤ 1 / 8 ∧
        ∀ t ≥ T, staircaseLoss (fun _ => 1) (w t) ≤ (1 / 8 : ℝ) * Real.exp (-((2 * (t - T)) / 25))) := by
  have hu := staircase_all_K_discrete_sequential_unlock (K := 4) (by norm_num) (η := 1 / 32)
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, fun w hode hw0 hnn => ?_⟩
  · have h1 := hu 1 (by norm_num)
    have h2 := hu 2 (by norm_num)
    have h3 := hu 3 (by norm_num)
    have h4 := hu 4 (by norm_num)
    exact ⟨h1.1 1 (by norm_num), h1.1 2 (by norm_num), h1.1 3 (by norm_num),
      (h1.2 0 (by norm_num)).1, (h1.2 0 (by norm_num)).2.2,
      h2.1 2 (by norm_num), h2.1 3 (by norm_num),
      (h2.2 1 (by norm_num)).1, (h2.2 1 (by norm_num)).2.2,
      h3.1 3 (by norm_num), (h3.2 2 (by norm_num)).1, (h3.2 2 (by norm_num)).2.2,
      (h4.2 3 (by norm_num)).1, (h4.2 3 (by norm_num)).2.2⟩
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · obtain ⟨T, hT0, hTbd, hLT, hdec, _, _⟩ := (staircase_k2_gf_discharges_d50 hode hw0 hnn).2
    exact ⟨T, hT0, hTbd, hLT, hdec⟩

end TheoryLab.NNSubRiemannian.D52StaircaseFull
