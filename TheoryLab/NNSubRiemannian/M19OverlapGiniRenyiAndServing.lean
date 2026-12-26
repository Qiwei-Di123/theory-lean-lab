import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M18AmdahlRingAndUnifiedCE
import TheoryLab.NNSubRiemannian.D18BrierAndPolyakRuppert
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA

/-!
# M19 (`M04 × M15 × M16 × M17 × M18 × D15 × D17 × D18 × A18` | Deepens `M-1`, `M-4`, `M-5`):
# `Ring All-Reduce` Compute–Comm Overlap Critical Batch, Unified `Gini–Rényi₂–Shannon–Perplexity` Hierarchy & `GQA × INT4` Serving Concurrency

Closes Round 10 (`A18 → O19 → D18 → M19`) by uniting the systems (`M16`, `M18`, `A18`),
calibration (`D18`), and entropy (`M17`) tracks into three exact macroscopic theorems:

1. **`Ring All-Reduce` Async Overlap Critical Batch (`dp_overlap_efficiency_law`)**:
   - Reuses `M18.ringTime` & `M18.ringVol` & `M18.ring_allreduce_bandwidth_law`.
   - With forward/backward compute time `dpCompTime M B_tok F = 6 * M * B_tok / F` and
     `T_comm = ringTime M N B` (`M, F, B, B_tok > 0, N ≥ 2`):
     - Critical per-GPU batch size **`B_crit = F / (3 * B)`** (cancels parameter count `M`!);
     - For ALL `N ≥ 2` and `B_tok ≥ B_crit`: **`ringTime M N B < dpCompTime M B_tok F`**
       (100% hidden communication, exact step efficiency `= 1`);
     - Unconditionally for ALL `N ≥ 2` and `B_tok > 0`:
       **`min 1 (B_tok / B_crit) ≤ dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B)`**!

2. **Unified `Gini–Rényi₂–Shannon–Perplexity` 4-Layer Hierarchy (`gini_renyi_shannon_perplexity_law`)**:
   - Reuses `D18.brierLoss`, `M17.collProb`, `M17.renyi2`, `M17.shannonEnt`, and
     `M17.renyi2_shannon_perplexity_sandwich`.
   - For ANY `K ≥ 1` and strictly positive `p : Fin K → ℝ` (`∑ p_i = 1`):
     - Exact 4-layer entropy chain:
       **`brierLoss p p ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log K`**;
     - Exact effective-support chain:
       **`1 / (1 - brierLoss p p) = 1 / collProb p ∧ 1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ K`**;
     - Exact uniform saturation at `u_i = 1 / K`:
       `brierLoss u u = 1 - 1 / K ∧ renyi2 u = Real.log K ∧ shannonEnt u = Real.log K ∧ Real.exp (shannonEnt u) = K`!

3. **`GQA × INT4` Linear Serving Concurrency Multiplier (`serving_kv_concurrency_law`)**:
   - Reuses `M16.kvCompRatio`, `M16.kvEffBits`, and `A18.gqa_int4_kv_compression`.
   - For `M_gpu > M_wt, M_kv_base > 0, R > 0`, defines
     `maxConcSeq M_gpu M_wt M_kv_base R = R * (M_gpu - M_wt) / M_kv_base`.
   - Proves exact memory saturation `M_wt + maxConcSeq * (M_kv_base / R) = M_gpu`, exact linear
     scaling `maxConcSeq ... R = R * maxConcSeq ... 1`, strict monotonicity in `R`, AND exact
     `GQA × INT4` combined multiplier formula!

4. **Concrete Quantitative Witnesses (`overlap_gini_serving_m19_witness`)**:
   - `F = 1000, B = 1, M = 7, N = 64, B_tok = 400 ≥ 1000/3`: `ringTime = 441/32 < 84/5 = T_comp`, efficiency `= 1`;
   - `K = 4` uniform: `3/4 ≤ log 4`;
   - Llama-3-70B-style `80GB` GPU (`70GB` weights, `1GB` base KV/seq) with `GQA(64, 8) × INT4/FP16@G=128`:
     concurrency jumps `10 → 10240 / 33 > 310`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Ring All-Reduce` Compute–Communication Overlap Critical Batch (`M15 × M18`) -/

section DPOverlap

/-- Per-GPU forward/backward step compute time `6 * M * B_tok / F`. -/
noncomputable def dpCompTime (M B_tok F : ℝ) : ℝ :=
  6 * M * B_tok / F

/-- **M19 Theorem 1 (`Ring All-Reduce` Async Overlap Critical Batch & Step Efficiency)**:
Reusing `M18.ringTime` and `M18.ring_allreduce_bandwidth_law`, for `M, F, B, B_tok > 0` and `N ≥ 2`:
Let `B_crit = F / (3 * B)` (independent of parameter count `M`!).
1. Compute-bound regime (`B_crit ≤ B_tok`):
   `ringTime M N B < dpCompTime M B_tok F` AND
   `dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B) = 1`;
2. Universal efficiency floor:
   **`min 1 (B_tok / B_crit) ≤ dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B)`**. -/
theorem dp_overlap_efficiency_law {M F B B_tok : ℝ} {N : ℕ}
    (hM : 0 < M) (hF : 0 < F) (hB : 0 < B) (hBt : 0 < B_tok) (hN : 2 ≤ N) :
    let B_crit := F / (3 * B)
    (B_crit ≤ B_tok →
      ringTime M N B < dpCompTime M B_tok F ∧
      dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B) = 1) ∧
    (min 1 (B_tok / B_crit) ≤
      dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B)) := by
  intro B_crit
  have hring := (ring_allreduce_bandwidth_law hM hB).1 N hN
  have hcomm_pos : 0 < ringTime M N B := by
    unfold ringTime; exact div_pos hring.1 hB
  have hcomm_lt : ringTime M N B < 2 * M / B := hring.2.2.1
  have hcomp_pos : 0 < dpCompTime M B_tok F := by
    unfold dpCompTime; positivity
  have hhid : B_crit ≤ B_tok →
      ringTime M N B < dpCompTime M B_tok F ∧
      dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N B) = 1 := by
    intro hge
    have h2MB : 2 * M / B ≤ dpCompTime M B_tok F := by
      unfold dpCompTime
      have hcrit_eq : 2 * M / B = 6 * M * B_crit / F := by
        dsimp only [B_crit]; field_simp [hB.ne', hF.ne']; ring
      rw [hcrit_eq]
      exact div_le_div_of_nonneg_right (by nlinarith) hF.le
    have hlt : ringTime M N B < dpCompTime M B_tok F := lt_of_lt_of_le hcomm_lt h2MB
    exact ⟨hlt, by rw [max_eq_left hlt.le, div_self hcomp_pos.ne']⟩
  refine ⟨hhid, ?_⟩
  by_cases hle : ringTime M N B ≤ dpCompTime M B_tok F
  · rw [max_eq_left hle, div_self hcomp_pos.ne']
    exact min_le_left _ _
  · push_neg at hle
    rw [max_eq_right hle.le]
    have hrat : dpCompTime M B_tok F / (2 * M / B) = B_tok / B_crit := by
      unfold dpCompTime; dsimp only [B_crit]
      field_simp [hM.ne', hB.ne', hF.ne']; ring
    have hstep : dpCompTime M B_tok F / (2 * M / B) ≤ dpCompTime M B_tok F / ringTime M N B :=
      div_le_div_of_nonneg_left hcomp_pos.le hcomm_pos hcomm_lt.le
    have hmin : min 1 (B_tok / B_crit) ≤ B_tok / B_crit := min_le_right _ _
    linarith

end DPOverlap

/-! ### 2. Unified `Gini–Rényi₂–Shannon–Perplexity` 4-Layer Hierarchy (`M17 × D18 × D15`) -/

section GiniRenyiShannon

/-- **M19 Theorem 2 (Unified `Gini–Rényi₂–Shannon–Perplexity` 4-Layer Hierarchy & Uniform Saturation)**:
Reusing `D18.brierLoss`, `M17.collProb`, `M17.renyi2`, `M17.shannonEnt`, and
`M17.renyi2_shannon_perplexity_sandwich`:
1. For ANY `K ≥ 1` and strictly positive probability vector `p : Fin K → ℝ` (`∑ p_i = 1`):
   - `brierLoss p p ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log K`;
   - `1 / (1 - brierLoss p p) = 1 / collProb p ∧ 1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ K`;
2. Exact uniform saturation at `u_i = 1 / K`:
   `brierLoss u u = 1 - 1 / K ∧ renyi2 u = Real.log K ∧ shannonEnt u = Real.log K ∧ Real.exp (shannonEnt u) = K`. -/
theorem gini_renyi_shannon_perplexity_law {K : ℕ} (hK : 1 ≤ K) :
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      (brierLoss p p ≤ renyi2 p ∧ renyi2 p ≤ shannonEnt p ∧ shannonEnt p ≤ Real.log K) ∧
      (1 / (1 - brierLoss p p) = 1 / collProb p ∧
        1 / collProb p ≤ Real.exp (shannonEnt p) ∧ Real.exp (shannonEnt p) ≤ (K : ℝ))) ∧
    (let u : Fin K → ℝ := fun _ => 1 / (K : ℝ)
     brierLoss u u = 1 - 1 / (K : ℝ) ∧
     renyi2 u = Real.log K ∧
     shannonEnt u = Real.log K ∧
     Real.exp (shannonEnt u) = (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · intro p hp hsp
    have hm17 := renyi2_shannon_perplexity_sandwich hK p hp hsp
    have hd18 := (brier_strictly_proper_and_kl_bound hK p p (fun i => (hp i).le)
      (fun i => (hp i).le) hsp hsp).2.2.1.1
    have hcpos : 0 < collProb p := lt_of_lt_of_le (by positivity) hm17.1.1
    have hg_le_r : brierLoss p p ≤ renyi2 p := by
      rw [hd18]; unfold renyi2
      linarith [Real.log_le_sub_one_of_pos hcpos]
    exact ⟨⟨hg_le_r, hm17.2.1.2.1, hm17.2.1.2.2⟩,
      ⟨by rw [hd18]; ring_nf, hm17.2.2.1, hm17.2.2.2⟩⟩
  · intro u
    have hcu : collProb u = 1 / (K : ℝ) := by
      unfold collProb; simp [u, Finset.sum_const]
      field_simp [hKpos.ne']
    have hsu : ∑ i : Fin K, u i = 1 := by
      simp [u, Finset.sum_const, mul_inv_cancel₀ hKpos.ne']
    have hbu : brierLoss u u = 1 - 1 / (K : ℝ) := by
      have hd18 := (brier_strictly_proper_and_kl_bound hK u u (fun _ => by positivity)
        (fun _ => by positivity) hsu hsu).2.2.1.1
      rw [hd18, hcu]
    have hru : renyi2 u = Real.log K := by
      unfold renyi2; rw [hcu, one_div, Real.log_inv, neg_neg]
    have hshu : shannonEnt u = Real.log K := by
      unfold shannonEnt
      simp [u, Finset.sum_const, Real.log_inv]
      field_simp [hKpos.ne']
    exact ⟨hbu, hru, hshu, by rw [hshu, Real.exp_log hKpos]⟩

end GiniRenyiShannon

/-! ### 3. `GQA × INT4` Linear Serving Concurrency Multiplier (`M16 × A18`) -/

section ServingConcurrency

/-- Maximum concurrent sequences fitting in GPU memory `M_gpu` with weights `M_wt`,
base KV footprint per sequence `M_kv_base`, and combined KV compression factor `R`. -/
noncomputable def maxConcSeq (M_gpu M_wt M_kv_base R : ℝ) : ℝ :=
  R * (M_gpu - M_wt) / M_kv_base

/-- **M19 Theorem 3 (`GQA × INT4` Linear Serving Concurrency Multiplier)**:
Reusing `M16.kvCompRatio`, `M16.kvEffBits`, and `A18.gqa_int4_kv_compression`:
For `M_wt < M_gpu` and `0 < M_kv_base`:
1. Exact memory saturation: `∀ R > 0, M_wt + maxConcSeq M_gpu M_wt M_kv_base R * (M_kv_base / R) = M_gpu`;
2. Exact linear multiplier: `∀ R : ℝ, maxConcSeq M_gpu M_wt M_kv_base R = R * maxConcSeq M_gpu M_wt M_kv_base 1`;
3. Strict monotonicity: `R₁ < R₂ → maxConcSeq M_gpu M_wt M_kv_base R₁ < maxConcSeq M_gpu M_wt M_kv_base R₂`;
4. Combined `GQA × INT4` exact concurrency law:
   `maxConcSeq M_gpu M_wt M_kv_base ((H_q / H_kv) * kvCompRatio b₀ b_q b_s G) = ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * maxConcSeq M_gpu M_wt M_kv_base 1`. -/
theorem serving_kv_concurrency_law {M_gpu M_wt M_kv_base : ℝ}
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base) :
    (∀ R : ℝ, 0 < R →
      M_wt + maxConcSeq M_gpu M_wt M_kv_base R * (M_kv_base / R) = M_gpu) ∧
    (∀ R : ℝ, maxConcSeq M_gpu M_wt M_kv_base R = R * maxConcSeq M_gpu M_wt M_kv_base 1) ∧
    (∀ R₁ R₂ : ℝ, R₁ < R₂ →
      maxConcSeq M_gpu M_wt M_kv_base R₁ < maxConcSeq M_gpu M_wt M_kv_base R₂) ∧
    (∀ (H_q H_kv b₀ b_q b_s : ℝ) (G : ℕ),
      0 < H_q → 0 < H_kv → 0 < b₀ → 0 < kvEffBits b_q b_s G →
      maxConcSeq M_gpu M_wt M_kv_base ((H_q / H_kv) * kvCompRatio b₀ b_q b_s G) =
        ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * maxConcSeq M_gpu M_wt M_kv_base 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R hR
    unfold maxConcSeq
    field_simp [hR.ne', hkvb.ne']; ring
  · intro R
    unfold maxConcSeq; ring
  · intro R₁ R₂ hlt
    unfold maxConcSeq
    exact div_lt_div_of_pos_right (by nlinarith) hkvb
  · intro H_q H_kv b₀ b_q b_s G hq hkv hb₀ heff
    have hg := gqa_int4_kv_compression.2 H_q H_kv b₀ b_q b_s G hq hkv hb₀ heff
    rw [hg]; unfold maxConcSeq; ring

end ServingConcurrency

/-! ### 4. Concrete Quantitative Witnesses (`overlap_gini_serving_m19_witness`) -/

section Witnesses

/-- **M19 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `Ring All-Reduce` overlap (`F = 1000, B = 1, M = 7, N = 64, B_tok = 400 ≥ 1000/3`):
   `ringTime 7 64 1 = 441 / 32 < 84 / 5 = dpCompTime 7 400 1000` and step efficiency `= 1`;
2. `K = 4` uniform distribution: `brierLoss u u = 3/4 ≤ log 4 = renyi2 u = shannonEnt u`;
3. Llama-3-70B-style `80GB` GPU (`70GB` weights, `1GB` base KV/seq) with `GQA(64, 8) × INT4/FP16@G=128`:
   concurrency jumps from `10` to **`10240 / 33 > 310`**. -/
theorem overlap_gini_serving_m19_witness :
    (ringTime 7 64 1 = 441 / 32 ∧ dpCompTime 7 400 1000 = 84 / 5 ∧
     ringTime 7 64 1 < dpCompTime 7 400 1000 ∧
     dpCompTime 7 400 1000 / max (dpCompTime 7 400 1000) (ringTime 7 64 1) = 1) ∧
    (let u : Fin 4 → ℝ := fun _ => 1 / 4
     brierLoss u u = 3 / 4 ∧ renyi2 u = Real.log 4 ∧ shannonEnt u = Real.log 4 ∧
     (3 / 4 : ℝ) ≤ Real.log 4) ∧
    (maxConcSeq 80 70 1 1 = 10 ∧
     maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) = 10240 / 33 ∧
     (310 : ℝ) < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hr : ringTime 7 64 1 = 441 / 32 := by unfold ringTime ringVol; norm_num
    have hc : dpCompTime 7 400 1000 = 84 / 5 := by unfold dpCompTime; norm_num
    have hov := (dp_overlap_efficiency_law (M := 7) (F := 1000) (B := 1) (B_tok := 400) (N := 64)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 (by norm_num)
    exact ⟨hr, hc, hov.1, hov.2⟩
  · intro u
    have hu_eq : (fun _ : Fin 4 => (1 : ℝ) / ((4 : ℕ) : ℝ)) = u := by
      funext _; simp [u]
    have hsat := (gini_renyi_shannon_perplexity_law (K := 4) (by norm_num)).2
    have hchain := (gini_renyi_shannon_perplexity_law (K := 4) (by norm_num)).1 u
      (fun _ => by norm_num) (by simp [u, Finset.sum_const])
    have hbu : brierLoss u u = 3 / 4 := by
      have h := hsat.1; rw [show (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) = u from hu_eq] at h
      norm_num at h; exact h
    have hru : renyi2 u = Real.log 4 := by
      have h := hsat.2.1; rw [show (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) = u from hu_eq] at h
      norm_num at h; exact h
    have hshu : shannonEnt u = Real.log 4 := by
      have h := hsat.2.2.1; rw [show (fun _ : Fin 4 => 1 / ((4 : ℕ) : ℝ)) = u from hu_eq] at h
      norm_num at h; exact h
    exact ⟨hbu, hru, hshu, by linarith [hchain.1.1]⟩
  · have hs := (serving_kv_concurrency_law (M_gpu := 80) (M_wt := 70) (M_kv_base := 1)
      (by norm_num) (by norm_num)).2.2.2 64 8 16 4 16 128
      (by norm_num) (by norm_num) (by norm_num) (by unfold kvEffBits; norm_num)
    have hbase : maxConcSeq 80 70 1 1 = 10 := by unfold maxConcSeq; norm_num
    have hcomp : maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) = 10240 / 33 := by
      rw [hs, hbase]; unfold kvEffBits; norm_num
    exact ⟨hbase, hcomp, by rw [hcomp]; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
