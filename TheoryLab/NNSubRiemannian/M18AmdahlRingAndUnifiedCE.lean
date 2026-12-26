import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D17ProperStabilityAndSqrtLR
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi

/-!
# M18 (`M04 × M12 × M13 × M14 × M15 × M16 × M17 × D15 × D17` | Deepens `M-1`, `M-4`, `M-5`):
# `Amdahl` vs. `Gustafson` Scaling, `Ring All-Reduce` Bandwidth Optimality & Unified `crossEnt = H + KL` Top-1 Argmax Law

Formalizes three macroscopic distributed-systems & information-theoretic unification laws:

1. **`Amdahl` vs. `Gustafson` Parallel Speedup Laws (`amdahl_vs_gustafson_law`)**:
   - For serial fraction `s ∈ [0, 1]` and `N ≥ 1` accelerators:
     - `1 ≤ amdahl s N ≤ N`;
     - Hard asymptotic ceiling (`0 < s`): `amdahl s N ≤ 1 / s` (strict `<` if `s < 1`),
       and `Tendsto (amdahl s) atTop (nhds (1 / s))`;
     - Exact weak-scaling dominance: **`amdahl s N ≤ gustafson s N`** (via the exact algebraic
       identity `(s + (1 - s)/N)(N - s(N - 1)) = 1 + s(1 - s)(N - 1)²/N`, strictly `<` whenever
       `0 < s < 1 ∧ 2 ≤ N`!)!

2. **`Ring All-Reduce` Bandwidth-Optimality Law (`ring_allreduce_bandwidth_law`)**:
   - For message size `M > 0`, link bandwidth `B > 0`, and `N ≥ 2` GPUs, defines
     `ringVol M N = 2 * ((N - 1) / N) * M` and `ringTime M N B = ringVol M N / B`.
   - Proves cluster-size-independent bound **`0 < ringVol M N < 2 * M`**, exact step time
     `< 2 * M / B`, naive parameter-server reduction ratio `2 * (N - 1) / N²`, strict monotonicity
     in `N`, and `Tendsto (ringVol M) atTop (nhds (2 * M))`!

3. **Unified `crossEnt = shannonEnt + klDiv` Identity & Unique Top-1 Argmax
   (`unified_crossent_entropy_kl_and_top1`)**:
   - Directly unifies **`D17.crossEnt`**, **`M17.shannonEnt`**, and **`D15.klDiv`** in one exact
     cross-pillar identity: **`crossEnt p q = shannonEnt p + klDiv p q`**!
   - Also proves the NLL miss-error surrogate `1 - p y ≤ -log (p y)` and unique top-1 argmax
     guarantee `1 / 2 < p y → ∀ j ≠ y, p j < p y`!

4. **Concrete Quantitative Witnesses (`amdahl_ring_ce_m18_witness`)**:
   - `Amdahl`/`Gustafson` (`s = 1/10, N = 10`): `100/19 < 91/10 < 10`;
   - `Ring All-Reduce` (`M = 8, B = 2, N = 8`): `vol = 14 < 16`, `time = 7 < 8`, `N = 64 → 63/4 < 16`;
   - 3-token `p = (3/5, 1/4, 3/20), q = (1/2, 1/4, 1/4)`: exact `crossEnt = shannonEnt + klDiv`
     and unique argmax at index `0`!
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Amdahl` vs. `Gustafson` Parallel Speedup Laws (`M12 × M15 × M17`) -/

section AmdahlGustafson

/-- Amdahl's strong-scaling speedup `1 / (s + (1 - s) / N)`. -/
noncomputable def amdahl (s : ℝ) (N : ℕ) : ℝ :=
  1 / (s + (1 - s) / (N : ℝ))

/-- Gustafson's weak-scaling speedup `N - s * (N - 1)`. -/
noncomputable def gustafson (s : ℝ) (N : ℕ) : ℝ :=
  (N : ℝ) - s * ((N : ℝ) - 1)

/-- **M18 Theorem 1 (`Amdahl` Ceiling, Asymptotic Limit & `Gustafson` Exact Dominance)**:
For serial fraction `0 ≤ s ≤ 1` and `N ≥ 1` GPUs:
1. `1 ≤ amdahl s N ≤ N`;
2. Hard ceiling (`0 < s`): `amdahl s N ≤ 1 / s` (strict `<` if `s < 1`);
3. Exact weak-scaling dominance: `amdahl s N ≤ gustafson s N` (strict `<` if `0 < s < 1 ∧ 2 ≤ N`);
4. Exact asymptotic ceiling limit (`0 < s`): `Tendsto (amdahl s) atTop (nhds (1 / s))`. -/
theorem amdahl_vs_gustafson_law {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ N : ℕ, 1 ≤ N →
      1 ≤ amdahl s N ∧
      amdahl s N ≤ (N : ℝ) ∧
      (0 < s → amdahl s N ≤ 1 / s ∧ (s < 1 → amdahl s N < 1 / s)) ∧
      amdahl s N ≤ gustafson s N ∧
      (0 < s → s < 1 → 2 ≤ N → amdahl s N < gustafson s N)) ∧
    (0 < s → Tendsto (fun N : ℕ => amdahl s N) atTop (nhds (1 / s))) := by
  refine ⟨?_, ?_⟩
  · intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hden_pos : 0 < s + (1 - s) / (N : ℝ) := by
      have : 0 < (N : ℝ) := hN_pos
      have h1 : 0 ≤ s := hs0
      have h2 : 0 ≤ (1 - s) / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
      by_cases hs : s = 0
      · subst hs; simp [hN_pos]
      · linarith [lt_of_le_of_ne hs0 (Ne.symm hs)]
    have hden_le1 : s + (1 - s) / (N : ℝ) ≤ 1 := by
      have hdiv : (1 - s) / (N : ℝ) ≤ 1 - s := by
        rw [div_le_iff₀ hN_pos]; nlinarith
      linarith
    have hden_ge_invN : 1 / (N : ℝ) ≤ s + (1 - s) / (N : ℝ) := by
      rw [div_le_iff₀ hN_pos]
      have : (s + (1 - s) / (N : ℝ)) * (N : ℝ) = s * (N : ℝ) + (1 - s) := by
        field_simp [hN_pos.ne']
      rw [this]; nlinarith
    have hge1 : 1 ≤ amdahl s N := by
      unfold amdahl; exact (one_le_div hden_pos).mpr hden_le1
    have hleN : amdahl s N ≤ (N : ℝ) := by
      unfold amdahl
      rw [div_le_iff₀ hden_pos]
      have := (div_le_iff₀ hN_pos).mp hden_ge_invN
      linarith
    have hprod_eq : (s + (1 - s) / (N : ℝ)) * gustafson s N =
        1 + s * (1 - s) * ((N : ℝ) - 1) ^ 2 / (N : ℝ) := by
      unfold gustafson; field_simp [hN_pos.ne']; ring
    have hdom : amdahl s N ≤ gustafson s N := by
      unfold amdahl
      rw [div_le_iff₀ hden_pos]
      have hnn : 0 ≤ s * (1 - s) * ((N : ℝ) - 1) ^ 2 / (N : ℝ) := by
        have h1 : 0 ≤ 1 - s := by linarith
        positivity
      nlinarith [hprod_eq, hnn]
    refine ⟨hge1, hleN, ?_, hdom, ?_⟩
    · intro hsp
      have hle : amdahl s N ≤ 1 / s := by
        unfold amdahl
        exact one_div_le_one_div_of_le hsp (by linarith [div_nonneg (by linarith : 0 ≤ 1 - s) hN_pos.le])
      refine ⟨hle, fun hslt => ?_⟩
      unfold amdahl
      exact one_div_lt_one_div_of_lt hsp (by linarith [div_pos (by linarith : 0 < 1 - s) hN_pos])
    · intro hsp hslt hN2
      unfold amdahl
      rw [div_lt_iff₀ hden_pos]
      have hN2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hpos : 0 < s * (1 - s) * ((N : ℝ) - 1) ^ 2 / (N : ℝ) :=
        div_pos (mul_pos (mul_pos hsp (by linarith)) (sq_pos_of_pos (by linarith))) hN_pos
      nlinarith [hprod_eq, hpos]
  · intro hsp
    have hdiv0 : Tendsto (fun N : ℕ => (1 - s) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Tendsto (fun N : ℕ => s + (1 - s) / (N : ℝ)) atTop (nhds (s + 0)) :=
      tendsto_const_nhds.add hdiv0
    have hden_s : Tendsto (fun N : ℕ => s + (1 - s) / (N : ℝ)) atTop (nhds s) := by
      simpa using hden
    exact tendsto_const_nhds.div hden_s hsp.ne'

end AmdahlGustafson

/-! ### 2. `Ring All-Reduce` Bandwidth-Optimality Law (`M12 × M15 × M17`) -/

section RingAllReduce

/-- Per-GPU communication volume in Ring All-Reduce: `2 * ((N - 1) / N) * M`. -/
noncomputable def ringVol (M : ℝ) (N : ℕ) : ℝ :=
  2 * (((N : ℝ) - 1) / (N : ℝ)) * M

/-- Per-GPU Ring All-Reduce wall-clock communication time at link bandwidth `B`. -/
noncomputable def ringTime (M : ℝ) (N : ℕ) (B : ℝ) : ℝ :=
  ringVol M N / B

/-- **M18 Theorem 2 (`Ring All-Reduce` Cluster-Size-Independent `2M` Cap & Monotonicity)**:
For message size `M > 0`, link bandwidth `B > 0`, and `N ≥ 2` GPUs:
1. `0 < ringVol M N ∧ ringVol M N < 2 * M`;
2. `ringTime M N B < 2 * M / B`;
3. Ratio vs. naive parameter server (`N * M`): `ringVol M N / (N * M) = 2 * (N - 1) / N²`;
4. Strict monotonicity in cluster size: `2 ≤ N₁ < N₂ → ringVol M N₁ < ringVol M N₂`;
5. Asymptotic limit: `Tendsto (ringVol M) atTop (nhds (2 * M))`. -/
theorem ring_allreduce_bandwidth_law {M B : ℝ} (hM : 0 < M) (hB : 0 < B) :
    (∀ N : ℕ, 2 ≤ N →
      0 < ringVol M N ∧
      ringVol M N < 2 * M ∧
      ringTime M N B < 2 * M / B ∧
      ringVol M N / ((N : ℝ) * M) = 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2) ∧
    (∀ N₁ N₂ : ℕ, 2 ≤ N₁ → N₁ < N₂ → ringVol M N₁ < ringVol M N₂) ∧
    Tendsto (fun N : ℕ => ringVol M N) atTop (nhds (2 * M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hpos : 0 < ringVol M N := by
      unfold ringVol
      exact mul_pos (mul_pos (by norm_num) (div_pos (by linarith) hN_pos)) hM
    have hlt : ringVol M N < 2 * M := by
      unfold ringVol
      have hf : ((N : ℝ) - 1) / (N : ℝ) < 1 := (div_lt_one hN_pos).mpr (by linarith)
      nlinarith
    have htime : ringTime M N B < 2 * M / B := by
      unfold ringTime; exact div_lt_div_of_pos_right hlt hB
    have hratio : ringVol M N / ((N : ℝ) * M) = 2 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
      unfold ringVol; field_simp [hM.ne', hN_pos.ne']
    exact ⟨hpos, hlt, htime, hratio⟩
  · intro N₁ N₂ hN₁ hlt
    have h1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (by omega : 0 < N₁)
    have h2 : (0 : ℝ) < (N₂ : ℝ) := by exact_mod_cast (by omega : 0 < N₂)
    have hcast : (N₁ : ℝ) < (N₂ : ℝ) := by exact_mod_cast hlt
    have hf : ((N₁ : ℝ) - 1) / (N₁ : ℝ) < ((N₂ : ℝ) - 1) / (N₂ : ℝ) := by
      rw [div_lt_div_iff₀ h1 h2]; nlinarith
    unfold ringVol; nlinarith
  · have hdiv0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun N : ℕ => 2 * (1 - (1 : ℝ) / (N : ℝ)) * M) atTop
        (nhds (2 * (1 - 0) * M)) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub hdiv0)).mul tendsto_const_nhds
    have heq : ∀ᶠ N : ℕ in atTop, ringVol M N = 2 * (1 - (1 : ℝ) / (N : ℝ)) * M := by
      refine (eventually_ge_atTop 1).mono fun N hN => ?_
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      unfold ringVol; field_simp [hN_pos.ne']
    exact Tendsto.congr' (heq.mono fun _ h => h.symm) (by simpa using hlim)

end RingAllReduce

/-! ### 3. Unified `crossEnt = shannonEnt + klDiv` & Top-1 Argmax (`M14 × M15 × M17 × D15 × D17`) -/

section UnifiedCrossEnt

/-- **M18 Theorem 3 (Cross-Pillar `crossEnt = shannonEnt + klDiv` & Unique Top-1 Argmax)**:
Directly reusing `D17.crossEnt`, `M17.shannonEnt`, and `D15.klDiv`, for ANY `K : ℕ` and strictly
positive probability vectors `p, q : Fin K → ℝ`:
1. Exact three-pillar decomposition: **`crossEnt p q = shannonEnt p + klDiv p q`**;
2. NLL miss-error surrogate bound: `∀ y : Fin K, 1 - p y ≤ -Real.log (p y)`;
3. Unique top-1 argmax guarantee: `∑ p_i = 1 → 1 / 2 < p y → ∀ j ≠ y, p j < p y`! -/
theorem unified_crossent_entropy_kl_and_top1 {K : ℕ} (p q : Fin K → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    crossEnt p q = shannonEnt p + klDiv p q ∧
    (∀ y : Fin K, 1 - p y ≤ -Real.log (p y)) ∧
    (∑ i : Fin K, p i = 1 → ∀ y : Fin K, 1 / 2 < p y → ∀ j : Fin K, j ≠ y → p j < p y) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold crossEnt shannonEnt klDiv
    have hrew : ∑ i : Fin K, p i * Real.log (p i / q i) =
        (∑ i : Fin K, p i * Real.log (p i)) - (∑ i : Fin K, p i * Real.log (q i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.log_div (hp i).ne' (hq i).ne']; ring
    linarith
  · intro y
    linarith [Real.log_le_sub_one_of_pos (hp y)]
  · intro hsum y hy j hj
    have hpair : p y + p j ≤ ∑ i : Fin K, p i := by
      have hsub : ({y, j} : Finset (Fin K)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := p) hsub (fun i _ _ => (hp i).le)
      rwa [Finset.sum_pair hj.symm] at this
    linarith

end UnifiedCrossEnt

/-! ### 4. Concrete Quantitative Witnesses (`amdahl_ring_ce_m18_witness`) -/

section Witnesses

/-- **M18 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `Amdahl` vs. `Gustafson` (`s = 1/10, N = 10`): `100/19 < 91/10 < 10`;
2. `Ring All-Reduce` (`M = 8, B = 2`): `N = 8 → vol = 14 < 16, time = 7 < 8`, `N = 64 → 63/4 < 16`;
3. 3-token `p = (3/5, 1/4, 3/20), q = (1/2, 1/4, 1/4)`: exact `crossEnt = shannonEnt + klDiv`
   and strict unique top-1 argmax at index `0`. -/
theorem amdahl_ring_ce_m18_witness :
    (amdahl (1 / 10) 10 = 100 / 19 ∧
     gustafson (1 / 10) 10 = 91 / 10 ∧
     amdahl (1 / 10) 10 < gustafson (1 / 10) 10 ∧
     gustafson (1 / 10) 10 < 1 / (1 / 10 : ℝ)) ∧
    (ringVol 8 8 = 14 ∧ ringTime 8 8 2 = 7 ∧
     ringVol 8 64 = 63 / 4 ∧ ringVol 8 64 < 16) ∧
    (let p : Fin 3 → ℝ := ![3 / 5, 1 / 4, 3 / 20]
     let q : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     crossEnt p q = shannonEnt p + klDiv p q ∧
     ∀ j : Fin 3, j ≠ 0 → p j < p 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have ha : amdahl (1 / 10) 10 = 100 / 19 := by unfold amdahl; norm_num
    have hg : gustafson (1 / 10) 10 = 91 / 10 := by unfold gustafson; norm_num
    exact ⟨ha, hg, by rw [ha, hg]; norm_num, by rw [hg]; norm_num⟩
  · exact ⟨by unfold ringVol; norm_num, by unfold ringTime ringVol; norm_num,
      by unfold ringVol; norm_num, by unfold ringVol; norm_num⟩
  · intro p q
    have hU := unified_crossent_entropy_kl_and_top1 p q
      (fun i => by fin_cases i <;> simp [p])
      (fun i => by fin_cases i <;> simp [q])
    exact ⟨hU.1, hU.2.2 (by simp [p, Fin.sum_univ_three]; norm_num) 0 (by simp [p]; norm_num)⟩

end Witnesses

end TheoryLab.NNSubRiemannian
