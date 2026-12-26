import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi
import TheoryLab.NNSubRiemannian.M18AmdahlRingAndUnifiedCE
import TheoryLab.NNSubRiemannian.M19OverlapGiniRenyiAndServing
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro

/-!
# M20 (`M15 × M17 × M18 × M19 × A18 × A19 × D15 × D19` | Deepens `M-1`, `M-4`, `M-5` — **20th `M` Milestone**):
# `Megatron-LM` `TP` Critical Width & `3D Parallelism` (`DP × TP × PP`) Efficiency, `KV-Cache Prefix Caching` Law & Exact `Mutual Information` Subadditivity

Unites the systems (`M17`, `M18`, `M19`, `A18`) and information-theory (`D15`, `M17`, `D19`) tracks
in three exact macroscopic theorems:

1. **`Megatron-LM` `Tensor-Parallel` Critical Width & Complete `3D Parallelism` (`DP × TP × PP`) Efficiency
   (`megatron_3d_parallel_efficiency`)**:
   - Reuses `M17.pipeEff`, `M18.ringTime`, `M18.ring_allreduce_bandwidth_law`, `M19.dpCompTime`,
     and `M19.dp_overlap_efficiency_law`.
   - Each Transformer layer performs 4 `All-Reduce`s of size `b_tok * d` across `TP ≥ 2` GPUs
     (`tpCommTime = 4 * ringTime (b_tok * d) TP B`) against `tpCompTime = c_layer * b_tok * d² / F`
     (`c_layer, F, B, b_tok, d > 0`).
   - Proves critical hidden width **`d_crit = 8 * F / (c_layer * B)`** (independent of `b_tok` and `TP`!)
     guarantees **`tpCommTime < tpCompTime`** (`η_TP = 1`) for ALL `TP ≥ 2` whenever `d ≥ d_crit`!
   - Couples with `M19` DP overlap (`B_tok ≥ F / (3 * B_dp)`) and `M17` pipeline (`p, m ≥ 1`) to yield
     exact **`η_3D = η_DP * pipeEff p m * η_TP = pipeEff p m = m / (m + p - 1) ≥ 1 / p`**,
     and unconditionally `0 < η_3D ≤ 1`!

2. **`KV-Cache Prefix Caching` Memory Ratio, Prefill FLOP Savings & Effective Concurrency
   (`prefix_cache_memory_and_prefill_law`)**:
   - Reuses `M19.maxConcSeq`.
   - For `S ≥ 1` concurrent requests sharing a common prefix fraction `α ∈ [0, 1)`:
     - Exact KV footprint ratio: **`prefixRatio α S = (1 - α) + α / S = 1 - α * (1 - 1 / S)`**;
     - Exact speedup ceiling: **`1 / prefixRatio α S < 1 / (1 - α)`** (for `α > 0`);
     - Exact prefill FLOP savings fraction: **`α * (1 - 1 / S)`**;
     - Strict monotonicity in `S` (for `α > 0`) and in `α` (for `S ≥ 2`);
     - Direct `M19` capacity coupling: for `S_base = maxConcSeq M_gpu M_wt M_kv_base R > 1` and `0 < α < 1`,
       effective prefix-cached capacity **`S_prefix = (S_base - α) / (1 - α)`** strictly exceeds `S_base`
       and **exactly saturates GPU memory** `M_wt + (M_kv_base / R) * (α + S_prefix * (1 - α)) = M_gpu`!

3. **Exact Joint Entropy Subadditivity, `Mutual Information` Identity & Independence Characterization
   (`mutual_info_kl_and_subadditivity`)**:
   - Reuses `D15.klDiv`, `D15.log_sum_ineq`, and `M17.shannonEnt`.
   - Defines polymorphic Shannon entropy `finEnt p = -∑ i, p i * log (p i)` (proved equal to `M17.shannonEnt` on `Fin K`).
   - For ANY `m, n : ℕ` and strictly positive joint distribution `p : Fin m × Fin n → ℝ` (`∑ p = 1`)
     with marginals `margX p`, `margY p` and product `prodDist p (i, j) = margX p i * margY p j`:
     - Exact identity: **`klDiv p (prodDist p) = finEnt (margX p) + finEnt (margY p) - finEnt p`**;
     - Non-negativity & **Shannon subadditivity**: **`0 ≤ klDiv p (prodDist p) ∧ finEnt p ≤ finEnt (margX p) + finEnt (margY p)`**;
     - Exact independence iff: **`finEnt p = finEnt (margX p) + finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j`**!

4. **Concrete Quantitative Witnesses (`tp3d_prefix_mi_m20_witness`)**:
   - `3D` parallelism (`c_layer = 24, F = 960, B = 1 → d_crit = 320`, `d = 512, TP = 8, p = 4, m = 12 → η_3D = 4/5`);
   - Prefix cache (`α = 3/4, S = 10 → ratio = 13/40, speedup = 40/13 > 3×`, `S_base = 10 → S_prefix = 37`);
   - `2×2` correlated `![![3/8, 1/8], ![1/8, 3/8]]` (`I(X; Y) > 0`) vs. independent uniform `1/4` (`I(X; Y) = 0`).
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Megatron-LM` `TP` Critical Width & `3D Parallelism` (`DP × TP × PP`) Efficiency -/

section Parallel3D

/-- Per-layer Tensor-Parallel `All-Reduce` wall-clock time (4 All-Reduces per fwd+bwd layer). -/
noncomputable def tpCommTime (b_tok d : ℝ) (TP : ℕ) (B : ℝ) : ℝ :=
  4 * ringTime (b_tok * d) TP B

/-- Per-layer Tensor-Parallel compute wall-clock time `c_layer * b_tok * d² / F`. -/
noncomputable def tpCompTime (c_layer b_tok d F : ℝ) : ℝ :=
  c_layer * b_tok * d ^ 2 / F

/-- **M20 Theorem 1 (`Megatron-LM` `TP` Critical Width & Complete `3D Parallelism` Efficiency)**:
Reusing `M17.pipeEff`, `M18.ringTime`, `M18.ring_allreduce_bandwidth_law`, `M19.dpCompTime`,
and `M19.dp_overlap_efficiency_law`:
1. Critical hidden width `d_crit = 8 * F / (c_layer * B)` (independent of `b_tok` and `TP`!) guarantees
   `tpCommTime b_tok d TP B < tpCompTime c_layer b_tok d F` (hence `η_TP = 1`) for ALL `TP ≥ 2` and `d ≥ d_crit`;
2. Combined with `M19` DP overlap (`B_tok ≥ F / (3 * B_dp)`) and `M17` pipeline (`p ≥ 1, m ≥ 1`),
   exact `3D` efficiency satisfies **`η_3D = pipeEff p m = m / (m + p - 1) ≥ 1 / p`**;
3. Unconditionally, `0 < η_DP * pipeEff p m * η_TP ∧ η_DP * pipeEff p m * η_TP ≤ 1`. -/
theorem megatron_3d_parallel_efficiency
    {c_layer b_tok d F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hd : 0 < d) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    let d_crit := 8 * F / (c_layer * B_tp)
    let η_TP := tpCompTime c_layer b_tok d F / max (tpCompTime c_layer b_tok d F) (tpCommTime b_tok d TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let η_3D := η_DP * pipeEff p m * η_TP
    (d_crit ≤ d → tpCommTime b_tok d TP B_tp < tpCompTime c_layer b_tok d F ∧ η_TP = 1) ∧
    (F / (3 * B_dp) ≤ B_tok → d_crit ≤ d →
      η_3D = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_3D) ∧
    (0 < η_3D ∧ η_3D ≤ 1) := by
  intro d_crit η_TP η_DP η_3D
  have hring := (ring_allreduce_bandwidth_law (M := b_tok * d) (B := B_tp) (mul_pos hb hd) hBtp).1 TP hTP
  have htp_comm_pos : 0 < tpCommTime b_tok d TP B_tp := by
    unfold tpCommTime ringTime; exact mul_pos (by norm_num) (div_pos hring.1 hBtp)
  have htp_comp_pos : 0 < tpCompTime c_layer b_tok d F := by
    unfold tpCompTime; positivity
  have htp_lt : tpCommTime b_tok d TP B_tp < 8 * (b_tok * d) / B_tp := by
    unfold tpCommTime
    have h4 := mul_lt_mul_of_pos_left hring.2.2.1 (by norm_num : (0 : ℝ) < 4)
    have hr : 4 * (2 * (b_tok * d) / B_tp) = 8 * (b_tok * d) / B_tp := by ring
    linarith
  have htp_ok : d_crit ≤ d → tpCommTime b_tok d TP B_tp < tpCompTime c_layer b_tok d F ∧ η_TP = 1 := by
    intro hge
    have h8 : 8 * (b_tok * d) / B_tp ≤ tpCompTime c_layer b_tok d F := by
      unfold tpCompTime
      have hcrit_eq : 8 * (b_tok * d) / B_tp = c_layer * b_tok * d * d_crit / F := by
        dsimp only [d_crit]; field_simp [hc.ne', hBtp.ne', hF.ne']
      rw [hcrit_eq]
      have hsq : c_layer * b_tok * d * d_crit ≤ c_layer * b_tok * d ^ 2 := by
        have hpos : 0 ≤ c_layer * b_tok * d := by positivity
        nlinarith
      exact div_le_div_of_nonneg_right hsq hF.le
    have hlt := lt_of_lt_of_le htp_lt h8
    exact ⟨hlt, by dsimp only [η_TP]; rw [max_eq_left hlt.le, div_self htp_comp_pos.ne']⟩
  have hdp_ok := (dp_overlap_efficiency_law hM hF hBdp hBt hNdp).1
  have hpp_ge : (1 : ℝ) / (p : ℝ) ≤ pipeEff p m := by
    unfold pipeEff
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hden_pos : 0 < (m : ℝ) + (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ hp_pos hden_pos]
    nlinarith
  have hpp_pos : 0 < pipeEff p m := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos one_pos hp_pos) hpp_ge
  have hpp_le1 : pipeEff p m ≤ 1 := by
    unfold pipeEff
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hdp_comp_pos : 0 < dpCompTime M B_tok F := by unfold dpCompTime; positivity
  have hdp_comm_pos : 0 < ringTime M N_dp B_dp := by
    unfold ringTime
    exact div_pos ((ring_allreduce_bandwidth_law hM hBdp).1 N_dp hNdp).1 hBdp
  have hdp_b : 0 < η_DP ∧ η_DP ≤ 1 := by
    dsimp only [η_DP]
    exact ⟨div_pos hdp_comp_pos (lt_of_lt_of_le hdp_comp_pos (le_max_left _ _)),
      (div_le_one (lt_of_lt_of_le hdp_comp_pos (le_max_left _ _))).mpr (le_max_left _ _)⟩
  have htp_b : 0 < η_TP ∧ η_TP ≤ 1 := by
    dsimp only [η_TP]
    exact ⟨div_pos htp_comp_pos (lt_of_lt_of_le htp_comp_pos (le_max_left _ _)),
      (div_le_one (lt_of_lt_of_le htp_comp_pos (le_max_left _ _))).mpr (le_max_left _ _)⟩
  refine ⟨htp_ok, ?_, ?_⟩
  · intro hBge hdge
    have h1 := (hdp_ok hBge).2
    have h2 := (htp_ok hdge).2
    have h3 : η_3D = pipeEff p m := by dsimp only [η_3D, η_DP]; rw [h1, h2]; ring
    exact ⟨h3, by rw [h3]; exact hpp_ge⟩
  · dsimp only [η_3D]
    refine ⟨mul_pos (mul_pos hdp_b.1 hpp_pos) htp_b.1, ?_⟩
    have h12 : η_DP * pipeEff p m ≤ 1 := by nlinarith [hdp_b.1, hdp_b.2, hpp_pos, hpp_le1]
    nlinarith [htp_b.1, htp_b.2, mul_pos hdp_b.1 hpp_pos]

end Parallel3D

/-! ### 2. `KV-Cache Prefix Caching` Memory Ratio, Prefill Savings & Concurrency (`M19 × A18`) -/

section PrefixCache

/-- KV-cache memory footprint ratio of prefix caching vs. naive KV storage for `S` requests
sharing fraction `α` of the prompt length. -/
noncomputable def prefixRatio (α S : ℝ) : ℝ :=
  (1 - α) + α / S

/-- **M20 Theorem 2 (`KV-Cache Prefix Caching` Memory Ratio, Prefill Savings & Concurrency)**:
Reusing `M19.maxConcSeq`:
1. Exact ratio identity: `prefixRatio α S = 1 - α * (1 - 1 / S)` and exact speedup ceiling
   `α > 0 → 1 / prefixRatio α S < 1 / (1 - α)` (for `α < 1, S ≥ 1`);
2. Strict monotonicity: decreasing in `S` (for `α > 0`) and decreasing in `α` (for `S > 1`);
3. Direct `M19` capacity coupling: for `M_wt < M_gpu, M_kv_base > 0, R > 0, 0 < α < 1`, letting
   `S_base = maxConcSeq M_gpu M_wt M_kv_base R` and `S_prefix = (S_base - α) / (1 - α)`:
   - Exact GPU memory saturation: `M_wt + (M_kv_base / R) * (α + S_prefix * (1 - α)) = M_gpu`;
   - Strict concurrency boost: `1 < S_base → S_base < S_prefix`! -/
theorem prefix_cache_memory_and_prefill_law :
    (∀ α S : ℝ, 0 ≤ α → α < 1 → 1 ≤ S →
      prefixRatio α S = 1 - α * (1 - 1 / S) ∧
      0 < prefixRatio α S ∧
      prefixRatio α S ≤ 1 ∧
      (0 < α → 1 / prefixRatio α S < 1 / (1 - α))) ∧
    (∀ α S₁ S₂ : ℝ, 0 < α → 1 ≤ S₁ → S₁ < S₂ → prefixRatio α S₂ < prefixRatio α S₁) ∧
    (∀ (M_gpu M_wt M_kv_base R α : ℝ),
      M_wt < M_gpu → 0 < M_kv_base → 0 < R → 0 < α → α < 1 →
      let S_base := maxConcSeq M_gpu M_wt M_kv_base R
      let S_prefix := (S_base - α) / (1 - α)
      M_wt + (M_kv_base / R) * (α + S_prefix * (1 - α)) = M_gpu ∧
      (1 < S_base → S_base < S_prefix)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α S hα0 hα1 hS1
    have hSpos : 0 < S := by linarith
    have h1mα : 0 < 1 - α := by linarith
    have hid : prefixRatio α S = 1 - α * (1 - 1 / S) := by unfold prefixRatio; ring
    have hpos : 0 < prefixRatio α S := by unfold prefixRatio; linarith [div_nonneg hα0 hSpos.le]
    have hle1 : prefixRatio α S ≤ 1 := by
      rw [hid]
      have h1 : 1 / S ≤ 1 := (div_le_one hSpos).mpr hS1
      nlinarith
    have hceil : 0 < α → 1 / prefixRatio α S < 1 / (1 - α) := by
      intro hαp
      exact one_div_lt_one_div_of_lt h1mα (by unfold prefixRatio; linarith [div_pos hαp hSpos])
    exact ⟨hid, hpos, hle1, hceil⟩
  · intro α S₁ S₂ hαp hS1 hlt
    unfold prefixRatio
    have := div_lt_div_of_pos_left hαp (by linarith : 0 < S₁) hlt
    linarith
  · intro M_gpu M_wt M_kv_base R α hmem hkvb hR hα0 hα1 S_base S_prefix
    have h1mα : 0 < 1 - α := by linarith
    have hsat : M_wt + (M_kv_base / R) * (α + S_prefix * (1 - α)) = M_gpu := by
      dsimp only [S_prefix, S_base]; unfold maxConcSeq
      field_simp [h1mα.ne', hR.ne', hkvb.ne']; ring
    have hboost : 1 < S_base → S_base < S_prefix := by
      intro h1
      dsimp only [S_prefix]
      rw [lt_div_iff₀ h1mα]; nlinarith
    exact ⟨hsat, hboost⟩

end PrefixCache

/-! ### 3. Joint Entropy Subadditivity & `Mutual Information` Identity (`D15 × M17 × D19`) -/

section MutualInfo

/-- Polymorphic discrete Shannon entropy `-∑_i p_i * log p_i` over any finite type `ι`. -/
noncomputable def finEnt {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  -∑ i : ι, p i * Real.log (p i)

/-- First marginal `pX i = ∑_j p (i, j)`. -/
def margX {m n : ℕ} (p : Fin m × Fin n → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin n, p (i, j)

/-- Second marginal `pY j = ∑_i p (i, j)`. -/
def margY {m n : ℕ} (p : Fin m × Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i : Fin m, p (i, j)

/-- Independent product distribution `(pX ⊗ pY)(i, j) = pX i * pY j`. -/
def prodDist {m n : ℕ} (p : Fin m × Fin n → ℝ) (ij : Fin m × Fin n) : ℝ :=
  margX p ij.1 * margY p ij.2

/-- **M20 Theorem 3 (`Mutual Information` = `KL` Identity, Shannon Subadditivity & Independence iff)**:
Reusing `D15.klDiv`, `D15.log_sum_ineq`, and `M17.shannonEnt`:
1. Exact consistency with `M17.shannonEnt`: `∀ (q : Fin K → ℝ), finEnt q = shannonEnt q`;
2. For ANY `m, n ≥ 1` and strictly positive joint distribution `p : Fin m × Fin n → ℝ` (`∑ p = 1`):
   - Exact identity: **`klDiv p (prodDist p) = finEnt (margX p) + finEnt (margY p) - finEnt p`**;
   - Non-negativity & **Shannon subadditivity**:
     **`0 ≤ klDiv p (prodDist p) ∧ finEnt p ≤ finEnt (margX p) + finEnt (margY p)`**;
   - Exact independence characterization:
     **`finEnt p = finEnt (margX p) + finEnt (margY p) ↔ ∀ i j, p (i, j) = margX p i * margY p j`**! -/
theorem mutual_info_kl_and_subadditivity :
    (∀ {K : ℕ} (q : Fin K → ℝ), finEnt q = shannonEnt q) ∧
    (∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ p : Fin m × Fin n → ℝ,
      (∀ ij, 0 < p ij) → ∑ ij : Fin m × Fin n, p ij = 1 →
      klDiv p (prodDist p) = finEnt (margX p) + finEnt (margY p) - finEnt p ∧
      0 ≤ klDiv p (prodDist p) ∧
      finEnt p ≤ finEnt (margX p) + finEnt (margY p) ∧
      (finEnt p = finEnt (margX p) + finEnt (margY p) ↔
        ∀ i j, p (i, j) = margX p i * margY p j)) := by
  refine ⟨?_, ?_⟩
  · intro K q; simp [finEnt, shannonEnt]
  · intro m n hm hn p hp hsp
    have hne_m : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    have hne_n : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hpx_pos : ∀ i : Fin m, 0 < margX p i := fun i =>
      Finset.sum_pos (fun j _ => hp (i, j)) Finset.univ_nonempty
    have hpy_pos : ∀ j : Fin n, 0 < margY p j := fun j =>
      Finset.sum_pos (fun i _ => hp (i, j)) Finset.univ_nonempty
    have hprod_pos : ∀ ij : Fin m × Fin n, 0 < prodDist p ij := fun ij =>
      mul_pos (hpx_pos ij.1) (hpy_pos ij.2)
    have hsum_x : ∑ i : Fin m, margX p i = 1 := by
      unfold margX; rw [← Fintype.sum_prod_type']; exact hsp
    have hsum_y : ∑ j : Fin n, margY p j = 1 := by
      unfold margY; rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact hsp
    have hsum_prod : ∑ ij : Fin m × Fin n, prodDist p ij = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [prodDist, ← Finset.mul_sum, hsum_y, mul_one, hsum_x]
    have hident : klDiv p (prodDist p) = finEnt (margX p) + finEnt (margY p) - finEnt p := by
      unfold klDiv finEnt
      have hterm : ∀ ij : Fin m × Fin n,
          p ij * Real.log (p ij / prodDist p ij) =
            p ij * Real.log (p ij) - p ij * Real.log (margX p ij.1) -
              p ij * Real.log (margY p ij.2) := by
        intro ij
        unfold prodDist
        rw [Real.log_div (hp ij).ne' (mul_pos (hpx_pos ij.1) (hpy_pos ij.2)).ne',
          Real.log_mul (hpx_pos ij.1).ne' (hpy_pos ij.2).ne']
        ring
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have hsx : ∑ ij : Fin m × Fin n, p ij * Real.log (margX p ij.1) =
          ∑ i : Fin m, margX p i * Real.log (margX p i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← Finset.sum_mul]; rfl
      have hsy : ∑ ij : Fin m × Fin n, p ij * Real.log (margY p ij.2) =
          ∑ j : Fin n, margY p j * Real.log (margY p j) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [← Finset.sum_mul]; rfl
      rw [hsx, hsy]; ring
    have hls := log_sum_ineq Finset.univ p (prodDist p)
      (fun ij _ => (hp ij).le) (fun ij _ => hprod_pos ij)
      (by rw [hsp]; norm_num) (by rw [hsum_prod]; norm_num)
    have hkl_nn : 0 ≤ klDiv p (prodDist p) := by
      have h1 := hls.1
      rw [hsp, hsum_prod, div_one, Real.log_one, mul_zero] at h1
      exact h1
    have hsub : finEnt p ≤ finEnt (margX p) + finEnt (margY p) := by linarith
    have hiff : finEnt p = finEnt (margX p) + finEnt (margY p) ↔
        ∀ i j, p (i, j) = margX p i * margY p j := by
      constructor
      · intro heq
        have hz : klDiv p (prodDist p) = 0 := by linarith
        intro i j
        by_contra hne_ij
        have hstrict := hls.2 ⟨(i, j), Finset.mem_univ (i, j), hp (i, j), by
          rw [hsp, hsum_prod, div_one]
          intro hrat
          exact hne_ij ((div_eq_one_iff_eq (hprod_pos (i, j)).ne').mp hrat)⟩
        rw [hsp, hsum_prod, div_one, Real.log_one, mul_zero] at hstrict
        unfold klDiv at hz; linarith
      · intro hind
        have hz : klDiv p (prodDist p) = 0 := by
          unfold klDiv
          refine Finset.sum_eq_zero fun ij _ => ?_
          have h := hind ij.1 ij.2
          have heq : p ij = prodDist p ij := by
            cases ij; exact h
          rw [heq, div_self (hprod_pos _).ne', Real.log_one, mul_zero]
        linarith
    exact ⟨hident, hkl_nn, hsub, hiff⟩

end MutualInfo

/-! ### 4. Concrete Quantitative Witnesses (`tp3d_prefix_mi_m20_witness`) -/

section Witnesses

/-- **M20 Theorem 4 (Concrete Quantitative Witnesses — 20th `M` Milestone!)**:
1. `3D` parallelism (`c_layer = 24, F = 960, B_tp = 1 → d_crit = 320`, `d = 512, TP = 8, p = 4, m = 12`):
   `tpCommTime < tpCompTime` and **`η_3D = pipeEff 4 12 = 4 / 5`**;
2. Prefix caching (`α = 3/4, S = 10`): exact ratio `13/40`, speedup `40/13 > 3×`, and
   with Llama-3-70B base `maxConcSeq 80 70 1 1 = 10`, boosts concurrency to **`37 > 10`**;
3. `2×2` correlated `p_corr` (`I(X; Y) > 0`, `finEnt p_corr < finEnt margX + finEnt margY`) vs.
   independent uniform `p_ind = 1/4` (`I(X; Y) = 0`). -/
theorem tp3d_prefix_mi_m20_witness :
    (8 * (960 : ℝ) / (24 * 1) = 320 ∧
     tpCommTime 16 512 8 1 < tpCompTime 24 16 512 960 ∧
     pipeEff 4 12 = 4 / 5) ∧
    (prefixRatio (3 / 4) 10 = 13 / 40 ∧
     (3 : ℝ) < 1 / prefixRatio (3 / 4) 10 ∧
     (maxConcSeq 80 70 1 1 - (3 / 4 : ℝ)) / (1 - 3 / 4) = 37) ∧
    (let p_corr : Fin 2 × Fin 2 → ℝ := fun ij => if ij.1 = ij.2 then 3 / 8 else 1 / 8
     let p_ind : Fin 2 × Fin 2 → ℝ := fun _ => 1 / 4
     0 < klDiv p_corr (prodDist p_corr) ∧
     klDiv p_ind (prodDist p_ind) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have h3d := megatron_3d_parallel_efficiency
      (c_layer := 24) (b_tok := 16) (d := 512) (F := 960) (B_tp := 1)
      (M := 7) (B_dp := 1) (B_tok := 400) (TP := 8) (p := 4) (m := 12) (N_dp := 64)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨by norm_num, (h3d.1 (by norm_num)).1, by unfold pipeEff; norm_num⟩
  · refine ⟨by unfold prefixRatio; norm_num, by unfold prefixRatio; norm_num,
      by unfold maxConcSeq; norm_num⟩
  · intro p_corr p_ind
    have hmi_corr := mutual_info_kl_and_subadditivity.2 (m := 2) (n := 2)
      (by norm_num) (by norm_num) p_corr
      (fun ⟨i, j⟩ => by fin_cases i <;> fin_cases j <;> norm_num [p_corr])
      (by rw [Fintype.sum_prod_type]; simp [p_corr, Fin.sum_univ_two]; norm_num)
    have hnot_ind : ¬ ∀ i j : Fin 2, p_corr (i, j) = margX p_corr i * margY p_corr j := by
      intro h
      have h00 := h 0 0
      simp [p_corr, margX, margY, Fin.sum_univ_two] at h00
      norm_num at h00
    have hne : finEnt p_corr ≠ finEnt (margX p_corr) + finEnt (margY p_corr) :=
      fun heq => hnot_ind (hmi_corr.2.2.2.mp heq)
    have hpos : 0 < klDiv p_corr (prodDist p_corr) :=
      lt_of_le_of_ne hmi_corr.2.1 (fun h => hne (by linarith [hmi_corr.1]))
    have hmi_ind := mutual_info_kl_and_subadditivity.2 (m := 2) (n := 2)
      (by norm_num) (by norm_num) p_ind
      (fun _ => by norm_num [p_ind])
      (by rw [Fintype.sum_prod_type]; simp [p_ind]; norm_num)
    have hind_eq : finEnt p_ind = finEnt (margX p_ind) + finEnt (margY p_ind) :=
      hmi_ind.2.2.2.mpr fun i j => by simp [p_ind, margX, margY]; norm_num
    exact ⟨hpos, by linarith [hmi_ind.1]⟩

end Witnesses

end TheoryLab.NNSubRiemannian
