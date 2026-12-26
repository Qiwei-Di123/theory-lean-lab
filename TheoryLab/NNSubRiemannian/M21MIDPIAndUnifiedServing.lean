import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.A18SphereSoftplusGQA
import TheoryLab.NNSubRiemannian.M19OverlapGiniRenyiAndServing
import TheoryLab.NNSubRiemannian.M20TP3DPrefixAndMI
import TheoryLab.NNSubRiemannian.D20ChainRuleJSDAndProxIter

/-!
# M21 (`M15 × M16 × M17 × M18 × M19 × M20 × A18 × D15 × D20` | Deepens `M-1`, `M-4`, `M-5`):
# `Mutual Information` Data-Processing Inequality (`I(X; Z) ≤ I(X; Y)`), Unified `GQA × INT4 × Prefix` Serving Concurrency (`> 123×`) & `Spec × Prefix` Latency Law

Closes Round 12 (`A20 → O21 → D20 → M21`) by unifying Information Theory (`D15`, `M20`, `D20`)
and LLM Serving Systems (`M15`, `M16`, `A18`, `M19`, `M20`):

1. **`Mutual Information` Data-Processing Inequality (`mi_data_processing_ineq`)**:
   - Reuses `D15.klDiv`, `D15.markovPush`, `D15.kl_data_processing_ineq`,
     `M20.finEnt`, `M20.margX`, `M20.margY`, `M20.prodDist`, and
     `M20.mutual_info_kl_and_subadditivity`.
   - For ANY finite Markov chain `X → Y → Z` with strictly positive joint `p : Fin m × Fin n → ℝ`
     (`∑ p = 1`) and strictly positive row-stochastic kernel `T : Fin n → Fin k → ℝ` (`m, n, k ≥ 1`):
     - Exact lifted kernel `liftKernel T (i₁, j) (i₂, l) = if i₁ = i₂ then T j l else 0` pushes
       `p ↦ pXZ` and **`prodDist p ↦ prodDist pXZ`**;
     - Exact **Mutual Information DPI**:
       **`klDiv pXZ (prodDist pXZ) ≤ klDiv p (prodDist p)`**
       (`finEnt (margX pXZ) + finEnt (margY pXZ) - finEnt pXZ ≤ finEnt (margX p) + finEnt (margY p) - finEnt p`);
     - Exact **Conditional-Entropy Monotonicity** (`H(X | Y) ≤ H(X | Z)`):
       **`finEnt (margX p) - klDiv p (prodDist p) ≤ finEnt (margX pXZ) - klDiv pXZ (prodDist pXZ)`**!

2. **Unified `GQA × INT4 × Prefix Caching` Serving Concurrency Hierarchy
   (`serving_prefix_gqa_unified_law`)**:
   - Reuses `M16.kvEffBits`, `M16.kvCompRatio`, `A18.gqa_int4_kv_compression`, `M19.maxConcSeq`,
     and `M20.prefix_cache_memory_and_prefill_law`.
   - Proves exact combined concurrency `S_total = (R_gqa_int4 * S_base - α) / (1 - α)` saturates
     GPU memory exactly AND satisfies strict hierarchy **`S_base < S_gqa_int4 < S_total`**
     (for `1 < R_gqa_int4, 1 < S_base, 0 < α < 1`)!

3. **`Speculative` × `Prefix-Cache` Weighted Serving Latency Law (`spec_prefix_latency_law`)**:
   - Reuses `M20.prefixRatio`.
   - With prefill weight `w_p > 0`, decode weight `w_d > 0` (`w_p + w_d = 1`), prefix sharing
     `0 < α_p < 1, 2 ≤ S`, and speculative acceptance `0 < α_d < 1, 1 ≤ γ`:
     proves total latency factor `w_p * prefixRatio α_p S + w_d * ((1 - α_d) / (1 - α_d ^ (γ + 1)))`
     is strictly positive and **strictly beats** naive (`1`), prefix-only, and speculative-only!

4. **Concrete Quantitative Witnesses (`dpi_unified_serving_m21_witness`)**:
   - `2×2` correlated `p_corr` through BSC `T = [[3/4, 1/4], [1/4, 3/4]]`: `I(X; Z) ≤ I(X; Y)`;
   - Llama-3-70B `80GB` card (`70GB` weights, `1GB` base KV/seq):
     **`10 < 10240 / 33 < 40861 / 33`** and **`1238 < 40861 / 33`** (`> 123×` concurrency!);
   - Combined `prefill (α_p = 3/4, S = 10)` + `speculative (α_d = 1/2, γ = 2)` latency `< 1/2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Mutual Information` Data-Processing Inequality (`D15 × M20 × D20`) -/

section MIDPI

/-- Lift a channel `T : Fin n → Fin k → ℝ` to a joint Markov kernel acting on the second coordinate
of `Fin m × Fin n → Fin m × Fin k` (leaving `X` fixed). -/
def liftKernel {m n k : ℕ} (T : Fin n → Fin k → ℝ) :
    (Fin m × Fin n) → (Fin m × Fin k) → ℝ :=
  fun ij il => if ij.1 = il.1 then T ij.2 il.2 else 0

/-- **M21 Theorem 1 (`Mutual Information` Data-Processing Inequality `I(X; Z) ≤ I(X; Y)`)**:
Reusing `D15.klDiv`, `D15.markovPush`, `D15.kl_data_processing_ineq`, `M20.finEnt`, `M20.margX`,
`M20.margY`, `M20.prodDist`, and `M20.mutual_info_kl_and_subadditivity`:
For ANY finite Markov chain `X → Y → Z` (`m, n, k ≥ 1`) with strictly positive joint
`p : Fin m × Fin n → ℝ` (`∑ p = 1`) and strictly positive row-stochastic kernel
`T : Fin n → Fin k → ℝ`:
Let `pXZ = markovPush (liftKernel T) p`. Then:
1. Exact marginal preservation: `margX pXZ = margX p`;
2. Exact product pushforward: `markovPush (liftKernel T) (prodDist p) = prodDist pXZ`;
3. **`I(X; Z) ≤ I(X; Y)`**: **`klDiv pXZ (prodDist pXZ) ≤ klDiv p (prodDist p)`**;
4. **Entropy form**:
   `finEnt (margX pXZ) + finEnt (margY pXZ) - finEnt pXZ ≤ finEnt (margX p) + finEnt (margY p) - finEnt p`;
5. **Conditional-entropy monotonicity** (`H(X | Y) ≤ H(X | Z)`):
   `finEnt (margX p) - klDiv p (prodDist p) ≤ finEnt (margX pXZ) - klDiv pXZ (prodDist pXZ)`! -/
theorem mi_data_processing_ineq {m n k : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Fin m × Fin n → ℝ) (T : Fin n → Fin k → ℝ)
    (hp : ∀ ij, 0 < p ij) (hsp : ∑ ij : Fin m × Fin n, p ij = 1)
    (hT_pos : ∀ j l, 0 < T j l) (hT_row : ∀ j, ∑ l : Fin k, T j l = 1) :
    let pXZ : Fin m × Fin k → ℝ := markovPush (liftKernel T) p
    margX pXZ = margX p ∧
    markovPush (liftKernel T) (prodDist p) = prodDist pXZ ∧
    klDiv pXZ (prodDist pXZ) ≤ klDiv p (prodDist p) ∧
    (finEnt (margX pXZ) + finEnt (margY pXZ) - finEnt pXZ ≤
      finEnt (margX p) + finEnt (margY p) - finEnt p) ∧
    (finEnt (margX p) - klDiv p (prodDist p) ≤
      finEnt (margX pXZ) - klDiv pXZ (prodDist pXZ)) := by
  intro pXZ
  have hne_m : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hne_n : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpx_pos : ∀ i : Fin m, 0 < margX p i := fun i =>
    Finset.sum_pos (fun j _ => hp (i, j)) Finset.univ_nonempty
  have hpy_pos : ∀ j : Fin n, 0 < margY p j := fun j =>
    Finset.sum_pos (fun i _ => hp (i, j)) Finset.univ_nonempty
  have hprod_pos : ∀ ij : Fin m × Fin n, 0 < prodDist p ij := fun ij =>
    mul_pos (hpx_pos ij.1) (hpy_pos ij.2)
  have hpXZ_eq : ∀ i l, pXZ (i, l) = ∑ j : Fin n, p (i, j) * T j l := by
    intro i l
    dsimp only [pXZ]; unfold markovPush liftKernel
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i₁ : Fin m,
        ∑ j : Fin n, p (i₁, j) * (if i₁ = i then T j l else 0) =
          if i₁ = i then ∑ j : Fin n, p (i, j) * T j l else 0 := by
      intro i₁; split_ifs with h
      · subst h; rfl
      · simp
    simp_rw [h1]; simp
  have hmargX_eq : margX pXZ = margX p := by
    funext i; unfold margX
    simp_rw [hpXZ_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, hT_row j, mul_one]
  have hmargY_eq : ∀ l : Fin k, margY pXZ l = ∑ j : Fin n, margY p j * T j l := by
    intro l; unfold margY
    simp_rw [hpXZ_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
  have hpush_prod : markovPush (liftKernel T) (prodDist p) = prodDist pXZ := by
    funext ⟨i, l⟩
    unfold markovPush liftKernel prodDist
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i₁ : Fin m,
        ∑ j : Fin n, margX p i₁ * margY p j * (if i₁ = i then T j l else 0) =
          if i₁ = i then ∑ j : Fin n, margX p i * (margY p j * T j l) else 0 := by
      intro i₁; split_ifs with h
      · subst h; refine Finset.sum_congr rfl fun j _ => by ring
      · simp
    simp_rw [h1]; simp
    rw [← Finset.mul_sum, hmargX_eq, hmargY_eq l]
  have hK_nn : ∀ ij il, 0 ≤ liftKernel (m := m) T ij il := fun ij il => by
    unfold liftKernel; split_ifs
    · exact (hT_pos ij.2 il.2).le
    · exact le_rfl
  have hK_row : ∀ ij, ∑ il : Fin m × Fin k, liftKernel (m := m) T ij il = 1 := fun ⟨i, j⟩ => by
    unfold liftKernel
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i₂ : Fin m,
        ∑ l : Fin k, (if i = i₂ then T j l else 0) = if i = i₂ then 1 else 0 := by
      intro i₂; split_ifs
      · exact hT_row j
      · simp
    simp_rw [h1]; simp
  have hpXZ_pos : ∀ il, 0 < pXZ il := fun ⟨i, l⟩ => by
    rw [hpXZ_eq]
    exact Finset.sum_pos (fun j _ => mul_pos (hp (i, j)) (hT_pos j l)) Finset.univ_nonempty
  have hprodXZ_pos : ∀ il, 0 < prodDist pXZ il := fun ⟨i, l⟩ => by
    unfold prodDist
    rw [hmargX_eq, hmargY_eq l]
    exact mul_pos (hpx_pos i)
      (Finset.sum_pos (fun j _ => mul_pos (hpy_pos j) (hT_pos j l)) Finset.univ_nonempty)
  have hsum_pXZ : ∑ il : Fin m × Fin k, pXZ il = 1 := by
    have : ∑ il : Fin m × Fin k, pXZ il = ∑ i : Fin m, margX pXZ i := by
      rw [Fintype.sum_prod_type]; rfl
    rw [this, hmargX_eq]; unfold margX; rw [← Fintype.sum_prod_type]; exact hsp
  have hdpi := (kl_data_processing_ineq (liftKernel T) p (prodDist p)
    hp hprod_pos hK_nn hK_row hpXZ_pos (by rwa [hpush_prod])).2.2
  rw [hpush_prod] at hdpi
  have hmi1 := (mutual_info_kl_and_subadditivity.2 hm hn p hp hsp).1
  have hmi2 := (mutual_info_kl_and_subadditivity.2 hm hk pXZ hpXZ_pos hsum_pXZ).1
  refine ⟨hmargX_eq, hpush_prod, hdpi, by linarith, by rw [hmargX_eq]; linarith⟩

end MIDPI

/-! ### 2. Unified `GQA × INT4 × Prefix Caching` Serving Concurrency (`M16 × A18 × M19 × M20`) -/

section UnifiedServing

/-- **M21 Theorem 2 (Unified `GQA × INT4 × Prefix Caching` Serving Concurrency Hierarchy)**:
Reusing `M16.kvEffBits`, `M16.kvCompRatio`, `A18.gqa_int4_kv_compression`, `M19.maxConcSeq`,
and `M20.prefix_cache_memory_and_prefill_law`:
For `M_wt < M_gpu, M_kv_base > 0`, `H_q, H_kv, b₀ > 0`, `kvEffBits b_q b_s G > 0`, `0 < α < 1`:
Let `R = (H_q / H_kv) * kvCompRatio b₀ b_q b_s G`, `S_base = maxConcSeq M_gpu M_wt M_kv_base 1`,
`S_gqa_int4 = maxConcSeq M_gpu M_wt M_kv_base R`, and `S_total = (S_gqa_int4 - α) / (1 - α)`.
1. Exact multiplier formula: `S_gqa_int4 = ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * S_base`;
2. Exact GPU memory saturation:
   `M_wt + (M_kv_base / R) * (α + S_total * (1 - α)) = M_gpu`;
3. Strict 3-tier concurrency hierarchy: `1 < R → 1 < S_base → S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total`! -/
theorem serving_prefix_gqa_unified_law
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α : ℝ} {G : ℕ}
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α) (hα1 : α < 1) :
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α) / (1 - α)
    S_gqa_int4 = ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * S_base ∧
    M_wt + (M_kv_base / R) * (α + S_total * (1 - α)) = M_gpu ∧
    (1 < R → 1 < S_base → S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total) := by
  intro R S_base S_gqa_int4 S_total
  have hR_eq : R = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G) :=
    gqa_int4_kv_compression.2 H_q H_kv b₀ b_q b_s G hq hkv hb₀ heff
  have hR_pos : 0 < R := by rw [hR_eq]; positivity
  have hs := serving_kv_concurrency_law hmem hkvb
  have h1 : S_gqa_int4 = ((H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) * S_base :=
    hs.2.2.2 H_q H_kv b₀ b_q b_s G hq hkv hb₀ heff
  have hp := prefix_cache_memory_and_prefill_law.2.2 M_gpu M_wt M_kv_base R α hmem hkvb hR_pos hα0 hα1
  refine ⟨h1, hp.1, ?_⟩
  intro hR1 hSb1
  have hlt1 : S_base < S_gqa_int4 := hs.2.2.1 1 R hR1
  exact ⟨hlt1, hp.2 (lt_trans hSb1 hlt1)⟩

end UnifiedServing

/-! ### 3. `Speculative` × `Prefix-Cache` Weighted Serving Latency Law (`M15 × M20`) -/

section SpecPrefixLatency

/-- Reciprocal speculative-decoding latency factor `(1 - α_d) / (1 - α_d ^ (γ + 1))`. -/
noncomputable def specLat (α_d : ℝ) (γ : ℕ) : ℝ :=
  (1 - α_d) / (1 - α_d ^ (γ + 1))

/-- **M21 Theorem 3 (`Speculative` × `Prefix-Cache` Weighted Serving Latency Law)**:
Reusing `M20.prefixRatio`, for prefill/decode weights `w_p > 0, w_d > 0` (`w_p + w_d = 1`),
prefix share `0 < α_p < 1, 2 ≤ S`, and speculative acceptance `0 < α_d < 1, 1 ≤ γ`:
1. `0 < specLat α_d γ ∧ specLat α_d γ < 1`;
2. `0 < w_p * prefixRatio α_p S + w_d * specLat α_d γ`;
3. Combined latency strictly beats naive (`1`), prefix-only, AND speculative-only! -/
theorem spec_prefix_latency_law {w_p w_d α_p S α_d : ℝ} {γ : ℕ}
    (hwp : 0 < w_p) (hwd : 0 < w_d) (hwsum : w_p + w_d = 1)
    (hαp0 : 0 < α_p) (hαp1 : α_p < 1) (hS2 : 2 ≤ S)
    (hαd0 : 0 < α_d) (hαd1 : α_d < 1) (hγ1 : 1 ≤ γ) :
    (0 < specLat α_d γ ∧ specLat α_d γ < 1) ∧
    0 < w_p * prefixRatio α_p S + w_d * specLat α_d γ ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < 1 ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < w_p * prefixRatio α_p S + w_d ∧
    w_p * prefixRatio α_p S + w_d * specLat α_d γ < w_p + w_d * specLat α_d γ := by
  have hpow_lt : α_d ^ (γ + 1) < α_d := by
    have h1 : α_d ^ (γ + 1) ≤ α_d ^ 2 :=
      pow_le_pow_of_le_one hαd0.le hαd1.le (by omega)
    have h2 : α_d ^ 2 < α_d := by nlinarith
    linarith
  have hspec_pos : 0 < specLat α_d γ := by
    unfold specLat
    have hpow_lt1 : α_d ^ (γ + 1) < 1 := lt_trans hpow_lt hαd1
    exact div_pos (by linarith) (by linarith)
  have hspec_lt1 : specLat α_d γ < 1 := by
    unfold specLat
    have hpow_lt1 : α_d ^ (γ + 1) < 1 := lt_trans hpow_lt hαd1
    exact (div_lt_one (by linarith)).mpr (by linarith)
  have hpr := prefix_cache_memory_and_prefill_law.1 α_p S hαp0.le hαp1 (by linarith)
  have hpr_lt1 : prefixRatio α_p S < 1 := by
    rw [hpr.1]
    have hdiv : 1 / S < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have hpos : 0 < w_p * prefixRatio α_p S + w_d * specLat α_d γ :=
    add_pos (mul_pos hwp hpr.2.1) (mul_pos hwd hspec_pos)
  exact ⟨⟨hspec_pos, hspec_lt1⟩, hpos, by nlinarith, by nlinarith, by nlinarith⟩

end SpecPrefixLatency

/-! ### 4. Concrete Quantitative Witnesses (`dpi_unified_serving_m21_witness`) -/

section Witnesses

/-- **M21 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `2×2` correlated `p_corr` through BSC `T = [[3/4, 1/4], [1/4, 3/4]]`:
   `I(X; Z) ≤ I(X; Y)`;
2. Llama-3-70B `80GB` card (`70GB` weights, `1GB` base KV/seq) with `GQA(64, 8) × INT4/FP16@G=128 × Prefix(α = 3/4)`:
   exact 3-tier hierarchy **`10 < 10240 / 33 < 40861 / 33`** and **`1238 < 40861 / 33`** (`> 123×`!);
3. Weighted serving latency (`w_p = w_d = 1/2, α_p = 3/4, S = 10, α_d = 1/2, γ = 2`):
   **`totalLat = 251 / 560 < 1 / 2`**! -/
theorem dpi_unified_serving_m21_witness :
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     let T : Fin 2 → Fin 2 → ℝ := fun j l => if j = l then 3 / 4 else 1 / 4
     let pXZ := markovPush (liftKernel T) p_corr
     klDiv pXZ (prodDist pXZ) ≤ klDiv p_corr (prodDist p_corr)) ∧
    (let R := (64 / 8 : ℝ) * kvCompRatio 16 4 16 128
     let S_base := maxConcSeq 80 70 1 1
     let S_gqa_int4 := maxConcSeq 80 70 1 R
     let S_total := (S_gqa_int4 - 3 / 4) / (1 - 3 / 4)
     S_base = 10 ∧ S_gqa_int4 = 10240 / 33 ∧ S_total = 40861 / 33 ∧
     S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total ∧ (1238 : ℝ) < S_total) ∧
    ((1 / 2 : ℝ) * prefixRatio (3 / 4) 10 + (1 / 2 : ℝ) * specLat (1 / 2) 2 = 251 / 560 ∧
     (1 / 2 : ℝ) * prefixRatio (3 / 4) 10 + (1 / 2 : ℝ) * specLat (1 / 2) 2 < 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p_corr T pXZ
    exact (mi_data_processing_ineq (m := 2) (n := 2) (k := 2) (by norm_num) (by norm_num)
      (by norm_num) p_corr T
      (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> norm_num [p_corr])
      (by rw [Fintype.sum_prod_type]; simp [p_corr, Fin.sum_univ_two]; norm_num)
      (fun j l => by fin_cases j <;> fin_cases l <;> norm_num [T])
      (fun j => by fin_cases j <;> simp [T, Fin.sum_univ_two] <;> norm_num)).2.2.1
  · intro R S_base S_gqa_int4 S_total
    have hu := serving_prefix_gqa_unified_law
      (M_gpu := 80) (M_wt := 70) (M_kv_base := 1)
      (H_q := 64) (H_kv := 8) (b₀ := 16) (b_q := 4) (b_s := 16) (G := 128) (α := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold kvEffBits; norm_num) (by norm_num) (by norm_num)
    have hb : S_base = 10 := by dsimp only [S_base]; unfold maxConcSeq; norm_num
    have hg : S_gqa_int4 = 10240 / 33 := by
      dsimp only [S_gqa_int4, R]
      rw [hu.1]; unfold maxConcSeq kvEffBits; norm_num
    have ht : S_total = 40861 / 33 := by
      dsimp only [S_total]; rw [hg]; norm_num
    exact ⟨hb, hg, ht, by rw [hb, hg]; norm_num, by rw [hg, ht]; norm_num,
      by rw [ht]; norm_num⟩
  · have hv : (1 / 2 : ℝ) * prefixRatio (3 / 4) 10 + (1 / 2 : ℝ) * specLat (1 / 2) 2 = 251 / 560 := by
      unfold prefixRatio specLat; norm_num
    exact ⟨hv, by rw [hv]; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
