import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro
import TheoryLab.NNSubRiemannian.D18BrierAndPolyakRuppert
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi
import TheoryLab.NNSubRiemannian.M19OverlapGiniRenyiAndServing
import TheoryLab.NNSubRiemannian.M20TP3DPrefixAndMI
import TheoryLab.NNSubRiemannian.M21MIDPIAndUnifiedServing
import TheoryLab.NNSubRiemannian.O20CoCoerciveFWAndKLProx

/-!
# M22 (`M15 × M16 × M17 × M18 × M19 × M20 × M21 × D15 × D18 × D21 × O20` | Deepens `M-1`, `M-4`, `M-5`):
# Exact `LogSumExp–Entropy` Legendre Duality, Ensemble `Gini–Rényi₂–Shannon` Diversity Hierarchy & Unified Train–Serve Scaling Law

Closes Round 13 (`A21 → O22 → D21 → M22`) by unifying convex duality (`O20`, `D15`, `M20`),
ensemble entropy spectra (`D18`, `M17`, `M19`), and 3D training / serving systems (`M20`, `M21`):

1. **Exact `LogSumExp–Entropy` Legendre / Fenchel–Young Duality (`lse_entropy_legendre_duality`)**:
   - Reuses `O20.kl_prox_exact_softmax`, `O20.klProxDist`, `D15.klDiv`, and `M20.finEnt`.
   - Defines `lseVec z = Real.log (∑ j, Real.exp (z j))` and `smaxVec z i = Real.exp (z i) / ∑ j, Real.exp (z j)`.
   - For ANY `K ≥ 1`, logits `z : Fin K → ℝ`, and strictly positive `p ∈ Δ_K`:
     - Exact Fenchel–Young gap: **`lseVec z - (∑ i, p i * z i + finEnt p) = klDiv p (smaxVec z)`**;
     - Global variational characterization: **`∑ i, p i * z i + finEnt p ≤ lseVec z`**;
     - Exact uniqueness: **`∑ i, p i * z i + finEnt p = lseVec z ↔ p = smaxVec z`**!

2. **Ensemble `Collision-Probability` Shrinkage & `Gini–Rényi₂–Shannon` Boost (`brier_ensemble_and_renyi_law`)**:
   - Reuses `D18.brierLoss`, `M17.collProb`, `M17.renyi2`, `M17.shannonEnt`, and
     `M19.gini_renyi_shannon_perplexity_law`.
   - For ANY `M ≥ 1, K ≥ 1`, convex weights `w ∈ Δ_M`, strictly positive distributions `q_s ∈ Δ_K`,
     and merged `qBar i = ∑_s w_s * q s i`:
     - Exact collision-probability shrinkage:
       **`collProb qBar = (∑_s w_s * collProb (q s)) - ∑_s w_s * ∑_i (q s i - qBar i) ^ 2`**;
     - Exact 5-layer entropy boost chain:
       **`∑_s w_s * brierLoss (q s) (q s) ≤ brierLoss qBar qBar ≤ renyi2 qBar ≤ shannonEnt qBar ≤ log K`**;
     - Exact effective-support expansion:
       **`1 / (∑_s w_s * collProb (q s)) ≤ 1 / collProb qBar ≤ exp (shannonEnt qBar) ≤ K`**!

3. **Unified `3D` Training + `GQA × INT4 × Prefix` Serving Law (`unified_train_infer_scaling_law`)**:
   - Composes `M20.megatron_3d_parallel_efficiency` with `M21.serving_prefix_gqa_unified_law`.
   - Certifies simultaneous `η_3D = pipeEff p m ≥ 1 / p` during training and strict 3-tier
     serving concurrency `S_base < S_gqa_int4 < S_total` with exact GPU memory saturation!

4. **Concrete Quantitative Witnesses (`lse_duality_ensemble_m22_witness`)**:
   - `K = 2` `lse` duality (`z = (0, log 2), p = (1/2, 1/2)`): `lse = log 3`, `smax = (1/3, 2/3)`,
     exact Fenchel–Young gap `klDiv p smax = Real.log 3 - (Real.log 2 / 2 + Real.log 2) = Real.log 3 - (3 / 2) * Real.log 2`;
   - `M = 2, K = 2` ensemble (`q₀ = (3/4, 1/4), q₁ = (1/4, 3/4), w = (1/2, 1/2)`):
     `collProb` drops `5/8 → 1/2`, Gini rises `3/8 → 1/2`;
   - Simultaneous `3D` (`η_3D = 4/5`) + Serving (`10 < 10240/33 < 40861/33`) witness!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `LogSumExp–Entropy` Legendre / Fenchel–Young Duality (`O20 × D15 × M20`) -/

section LSEDuality

/-- Log-sum-exp partition potential `log (∑_j exp (z_j))`. -/
noncomputable def lseVec {K : ℕ} (z : Fin K → ℝ) : ℝ :=
  Real.log (∑ j : Fin K, Real.exp (z j))

/-- Softmax probability vector `exp (z_i) / ∑_j exp (z_j)`. -/
noncomputable def smaxVec {K : ℕ} (z : Fin K → ℝ) (i : Fin K) : ℝ :=
  Real.exp (z i) / ∑ j : Fin K, Real.exp (z j)

/-- **M22 Theorem 1 (Exact `LogSumExp–Entropy` Legendre / Fenchel–Young Duality)**:
Reusing `O20.kl_prox_exact_softmax`, `O20.klProxDist`, `D15.klDiv`, and `M20.finEnt`:
For ANY `K ≥ 1`, logits `z : Fin K → ℝ`, and strictly positive `p ∈ Δ_K`:
1. `smaxVec z` is strictly positive and sums to `1`;
2. Exact Fenchel–Young gap: **`lseVec z - (∑ i, p i * z i + finEnt p) = klDiv p (smaxVec z)`**;
3. Global variational bound: **`∑ i, p i * z i + finEnt p ≤ lseVec z`**;
4. Exact uniqueness: **`∑ i, p i * z i + finEnt p = lseVec z ↔ p = smaxVec z`**! -/
theorem lse_entropy_legendre_duality {K : ℕ} (hK : 1 ≤ K) (z : Fin K → ℝ) :
    ((∀ i, 0 < smaxVec z i) ∧ ∑ i : Fin K, smaxVec z i = 1) ∧
    (∀ p : Fin K → ℝ, (∀ i, 0 < p i) → ∑ i : Fin K, p i = 1 →
      lseVec z - (∑ i : Fin K, p i * z i + finEnt p) = klDiv p (smaxVec z) ∧
      ∑ i : Fin K, p i * z i + finEnt p ≤ lseVec z ∧
      (∑ i : Fin K, p i * z i + finEnt p = lseVec z ↔ p = smaxVec z)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hZpos : 0 < ∑ j : Fin K, Real.exp (z j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  let q : Fin K → ℝ := fun _ => 1 / (K : ℝ)
  have hq_pos : ∀ i : Fin K, 0 < q i := fun _ => by dsimp only [q]; positivity
  have hsq : ∑ i : Fin K, q i = 1 := by
    simp [q, Finset.sum_const, mul_inv_cancel₀ hKpos.ne']
  have hprox_eq : klProxDist q (fun i => -z i) 1 = smaxVec z := by
    funext i
    unfold klProxDist klProxZ smaxVec
    have hneg : ∀ j : Fin K, -(1 : ℝ) * (-z j) = z j := fun j => by ring
    simp_rw [hneg]
    dsimp only [q]
    rw [← Finset.mul_sum]
    field_simp [hKpos.ne', hZpos.ne']
  have hkl := kl_prox_exact_softmax hK q (fun i => -z i) 1 hq_pos hsq
  have hsmax_pos : ∀ i : Fin K, 0 < smaxVec z i := fun i => by rw [← hprox_eq]; exact hkl.1.2.1 i
  have hssmax : ∑ i : Fin K, smaxVec z i = 1 := by rw [← hprox_eq]; exact hkl.1.2.2
  refine ⟨⟨hsmax_pos, hssmax⟩, ?_⟩
  intro p hp hsp
  have hfy : ∀ r : Fin K → ℝ, (∀ i, 0 < r i) → ∑ i : Fin K, r i = 1 →
      lseVec z - (∑ i : Fin K, r i * z i + finEnt r) = klDiv r (smaxVec z) := by
    intro r hr hsr
    unfold lseVec finEnt klDiv smaxVec
    have hterm : ∀ i : Fin K,
        r i * Real.log (r i / (Real.exp (z i) / ∑ j : Fin K, Real.exp (z j))) =
          r i * Real.log (r i) - r i * z i +
            r i * Real.log (∑ j : Fin K, Real.exp (z j)) := by
      intro i
      rw [Real.log_div (hr i).ne' (div_pos (Real.exp_pos _) hZpos).ne',
        Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsr, one_mul]
    ring
  have hgap := hfy p hp hsp
  have hp_kl := hkl.2 p hp hsp
  rw [hprox_eq] at hp_kl
  refine ⟨hgap, by linarith [hp_kl.2.1], ?_⟩
  constructor
  · intro heq; exact hp_kl.2.2.mp (by linarith)
  · intro hpS; rw [hpS]
    have hself := hfy (smaxVec z) hsmax_pos hssmax
    have hz : klDiv (smaxVec z) (smaxVec z) = 0 := by
      unfold klDiv; refine Finset.sum_eq_zero fun i _ => ?_
      rw [div_self (hsmax_pos i).ne', Real.log_one, mul_zero]
    linarith

end LSEDuality

/-! ### 2. Ensemble `Collision-Probability` Shrinkage & `Gini–Rényi₂–Shannon` Boost -/

section EnsembleRenyi

/-- **M22 Theorem 2 (Ensemble `Collision-Probability` Shrinkage & `Gini–Rényi₂–Shannon` Boost)**:
Reusing `D18.brierLoss`, `M17.collProb`, `M17.renyi2`, `M17.shannonEnt`, and
`M19.gini_renyi_shannon_perplexity_law`:
For ANY `M ≥ 1, K ≥ 1`, convex weights `w ∈ Δ_M`, strictly positive `q : Fin M → Fin K → ℝ`
(`∑_i q s i = 1`), and merged `qBar i = ∑_s w_s * q s i`:
1. Exact collision-probability shrinkage:
   `collProb qBar = (∑_s w_s * collProb (q s)) - ∑_s w_s * ∑_i (q s i - qBar i) ^ 2`;
2. Exact 5-layer entropy boost chain:
   `∑_s w_s * brierLoss (q s) (q s) ≤ brierLoss qBar qBar ∧ brierLoss qBar qBar ≤ renyi2 qBar ∧ renyi2 qBar ≤ shannonEnt qBar ∧ shannonEnt qBar ≤ Real.log K`;
3. Exact effective-support expansion:
   `1 / (∑_s w_s * collProb (q s)) ≤ 1 / collProb qBar ∧ 1 / collProb qBar ≤ exp (shannonEnt qBar) ∧ exp (shannonEnt qBar) ≤ K`! -/
theorem brier_ensemble_and_renyi_law {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (w : Fin M → ℝ) (hw0 : ∀ s, 0 ≤ w s) (hsw : ∑ s : Fin M, w s = 1)
    (q : Fin M → Fin K → ℝ) (hq_pos : ∀ s i, 0 < q s i) (hsq : ∀ s, ∑ i : Fin K, q s i = 1) :
    let qBar : Fin K → ℝ := fun i => ∑ s : Fin M, w s * q s i
    (collProb qBar = (∑ s : Fin M, w s * collProb (q s)) -
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2) ∧
    (∑ s : Fin M, w s * brierLoss (q s) (q s) ≤ brierLoss qBar qBar ∧
      brierLoss qBar qBar ≤ renyi2 qBar ∧
      renyi2 qBar ≤ shannonEnt qBar ∧
      shannonEnt qBar ≤ Real.log K) ∧
    (1 / (∑ s : Fin M, w s * collProb (q s)) ≤ 1 / collProb qBar ∧
      1 / collProb qBar ≤ Real.exp (shannonEnt qBar) ∧
      Real.exp (shannonEnt qBar) ≤ (K : ℝ)) := by
  intro qBar
  have hne_M : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hne_K : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hex_w : ∃ s₀ : Fin M, 0 < w s₀ := by
    by_contra hall; push_neg at hall
    have : ∑ s : Fin M, w s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (hw0 s)
    linarith
  have hqb_pos : ∀ i : Fin K, 0 < qBar i := fun i => by
    rcases hex_w with ⟨s₀, hs₀⟩
    exact lt_of_lt_of_le (mul_pos hs₀ (hq_pos s₀ i))
      (Finset.single_le_sum (fun s _ => mul_nonneg (hw0 s) (hq_pos s i).le) (Finset.mem_univ s₀))
  have hsqb : ∑ i : Fin K, qBar i = 1 := by
    dsimp only [qBar]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hsq, mul_one]; exact hsw
  have hcoll_id : collProb qBar = (∑ s : Fin M, w s * collProb (q s)) -
      ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 := by
    unfold collProb
    have hswap1 : ∑ s : Fin M, w s * ∑ i : Fin K, q s i ^ 2 =
        ∑ i : Fin K, ∑ s : Fin M, w s * q s i ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hswap2 : ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 =
        ∑ i : Fin K, ∑ s : Fin M, w s * (q s i - qBar i) ^ 2 := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap1, hswap2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : ∀ s : Fin M, w s * (q s i - qBar i) ^ 2 =
        w s * q s i ^ 2 - 2 * qBar i * (w s * q s i) + w s * qBar i ^ 2 := fun s => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      hsw, one_mul]
    have hqb_def : ∑ s : Fin M, w s * q s i = qBar i := rfl
    rw [hqb_def]; ring
  have hvar_nn : 0 ≤ ∑ s : Fin M, w s * ∑ i : Fin K, (q s i - qBar i) ^ 2 :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hw0 s) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hcoll_le : collProb qBar ≤ ∑ s : Fin M, w s * collProb (q s) := by linarith
  have hb_s : ∀ s : Fin M, brierLoss (q s) (q s) = 1 - collProb (q s) := fun s =>
    (brier_strictly_proper_and_kl_bound hK (q s) (q s)
      (fun i => (hq_pos s i).le) (fun i => (hq_pos s i).le) (hsq s) (hsq s)).2.2.1.1
  have hb_bar : brierLoss qBar qBar = 1 - collProb qBar :=
    (brier_strictly_proper_and_kl_bound hK qBar qBar
      (fun i => (hqb_pos i).le) (fun i => (hqb_pos i).le) hsqb hsqb).2.2.1.1
  have hg_boost : ∑ s : Fin M, w s * brierLoss (q s) (q s) ≤ brierLoss qBar qBar := by
    simp_rw [hb_s]; rw [hb_bar]
    have hrew : ∑ s : Fin M, w s * (1 - collProb (q s)) =
        1 - ∑ s : Fin M, w s * collProb (q s) := by
      have : ∀ s : Fin M, w s * (1 - collProb (q s)) = w s - w s * collProb (q s) := fun s => by ring
      simp_rw [this]; rw [Finset.sum_sub_distrib, hsw]
    linarith
  have hm19 := (gini_renyi_shannon_perplexity_law hK).1 qBar hqb_pos hsqb
  have hcoll_pos : 0 < collProb qBar := by
    unfold collProb; exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hqb_pos i)) Finset.univ_nonempty
  have hinv_le : 1 / (∑ s : Fin M, w s * collProb (q s)) ≤ 1 / collProb qBar :=
    one_div_le_one_div_of_le hcoll_pos hcoll_le
  exact ⟨hcoll_id, ⟨hg_boost, hm19.1.1, hm19.1.2.1, hm19.1.2.2⟩,
    ⟨hinv_le, hm19.2.2.1, hm19.2.2.2⟩⟩

end EnsembleRenyi

/-! ### 3. Unified `3D` Training + `GQA × INT4 × Prefix` Serving Law (`M20 × M21`) -/

section UnifiedTrainServe

/-- **M22 Theorem 3 (Unified `3D` Training + `GQA × INT4 × Prefix` Serving Certification)**:
Composes `M20.megatron_3d_parallel_efficiency` with `M21.serving_prefix_gqa_unified_law`:
simultaneously guarantees `η_3D = pipeEff p m ≥ 1 / p` during distributed training AND
strict 3-tier serving concurrency `S_base < S_gqa_int4 < S_total` with exact GPU memory saturation! -/
theorem unified_train_infer_scaling_law
    {c_layer b_tok d F B_tp M B_dp B_tok : ℝ} {TP p m N_dp : ℕ}
    {M_gpu M_wt M_kv_base H_q H_kv b₀ b_q b_s α : ℝ} {G : ℕ}
    (hc : 0 < c_layer) (hb : 0 < b_tok) (hd : 0 < d) (hF : 0 < F) (hBtp : 0 < B_tp)
    (hTP : 2 ≤ TP) (hM : 0 < M) (hBdp : 0 < B_dp) (hBt : 0 < B_tok)
    (hNdp : 2 ≤ N_dp) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hB_ge : F / (3 * B_dp) ≤ B_tok) (hd_ge : 8 * F / (c_layer * B_tp) ≤ d)
    (hmem : M_wt < M_gpu) (hkvb : 0 < M_kv_base)
    (hq : 0 < H_q) (hkv : 0 < H_kv) (hb₀ : 0 < b₀)
    (heff : 0 < kvEffBits b_q b_s G) (hα0 : 0 < α) (hα1 : α < 1)
    (hR1 : 1 < (H_q / H_kv) * kvCompRatio b₀ b_q b_s G)
    (hSb1 : 1 < maxConcSeq M_gpu M_wt M_kv_base 1) :
    let η_TP := tpCompTime c_layer b_tok d F / max (tpCompTime c_layer b_tok d F) (tpCommTime b_tok d TP B_tp)
    let η_DP := dpCompTime M B_tok F / max (dpCompTime M B_tok F) (ringTime M N_dp B_dp)
    let R := (H_q / H_kv) * kvCompRatio b₀ b_q b_s G
    let S_base := maxConcSeq M_gpu M_wt M_kv_base 1
    let S_gqa_int4 := maxConcSeq M_gpu M_wt M_kv_base R
    let S_total := (S_gqa_int4 - α) / (1 - α)
    (η_DP * pipeEff p m * η_TP = pipeEff p m ∧ (1 : ℝ) / (p : ℝ) ≤ η_DP * pipeEff p m * η_TP) ∧
    (S_base < S_gqa_int4 ∧ S_gqa_int4 < S_total) ∧
    M_wt + (M_kv_base / R) * (α + S_total * (1 - α)) = M_gpu := by
  intro η_TP η_DP R S_base S_gqa_int4 S_total
  have htr := (megatron_3d_parallel_efficiency hc hb hd hF hBtp hTP hM hBdp hBt hNdp hp hm).2.1
    hB_ge hd_ge
  have hsv := serving_prefix_gqa_unified_law hmem hkvb hq hkv hb₀ heff hα0 hα1
  exact ⟨htr, hsv.2.2 hR1 hSb1, hsv.2.1⟩

end UnifiedTrainServe

/-! ### 4. Concrete Quantitative Witnesses (`lse_duality_ensemble_m22_witness`) -/

section Witnesses

/-- **M22 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `K = 2` `LogSumExp–Entropy` duality (`z = (0, log 2), p = (1/2, 1/2)`):
   `lseVec z = log 3`, `smaxVec z = (1/3, 2/3)`, and `0 < klDiv p (smaxVec z)`;
2. `M = 2, K = 2` ensemble (`q₀ = (3/4, 1/4), q₁ = (1/4, 3/4), w = (1/2, 1/2)`):
   `collProb` drops `5/8 → 1/2`, Gini rises `3/8 → 1/2`;
3. Simultaneous `3D` training (`η_3D = 4/5`) + Serving (`10 < 10240/33 < 40861/33`)! -/
theorem lse_duality_ensemble_m22_witness :
    (let z : Fin 2 → ℝ := ![0, Real.log 2]
     let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     lseVec z = Real.log 3 ∧ smaxVec z 0 = 1 / 3 ∧ smaxVec z 1 = 2 / 3 ∧
     0 < klDiv p (smaxVec z)) ∧
    (let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
     let q : Fin 2 → Fin 2 → ℝ := ![ ![3 / 4, 1 / 4], ![1 / 4, 3 / 4] ]
     let qBar : Fin 2 → ℝ := fun i => ∑ s : Fin 2, w s * q s i
     ∑ s : Fin 2, w s * collProb (q s) = 5 / 8 ∧ collProb qBar = 1 / 2 ∧
     ∑ s : Fin 2, w s * brierLoss (q s) (q s) = 3 / 8 ∧ brierLoss qBar qBar = 1 / 2) ∧
    (pipeEff 4 12 = 4 / 5 ∧
     maxConcSeq 80 70 1 1 < maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) ∧
     maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) <
       (maxConcSeq 80 70 1 ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128) - 3 / 4) / (1 - 3 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z p
    have hsum : ∑ j : Fin 2, Real.exp (z j) = 3 := by
      simp [z, Fin.sum_univ_two, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hlse : lseVec z = Real.log 3 := by unfold lseVec; rw [hsum]
    have hs0 : smaxVec z 0 = 1 / 3 := by unfold smaxVec; rw [hsum]; simp [z]
    have hs1 : smaxVec z 1 = 2 / 3 := by
      unfold smaxVec; rw [hsum]; simp [z, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hd := (lse_entropy_legendre_duality (K := 2) (by norm_num) z).2 p
      (fun i => by fin_cases i <;> norm_num [p])
      (by simp [p, Fin.sum_univ_two]; norm_num)
    have hne : p ≠ smaxVec z := by
      intro h; have := congr_fun h 0; rw [hs0] at this; norm_num [p] at this
    have hne_val : ∑ i : Fin 2, p i * z i + finEnt p ≠ lseVec z :=
      fun heq => hne (hd.2.2.mp heq)
    have hpos : 0 < klDiv p (smaxVec z) := by
      have hge : 0 ≤ klDiv p (smaxVec z) := by linarith [hd.1, hd.2.1]
      exact lt_of_le_of_ne hge (fun h => hne_val (by linarith [hd.1]))
    exact ⟨hlse, hs0, hs1, hpos⟩
  · intro w q qBar
    have hc1 : ∑ s : Fin 2, w s * collProb (q s) = 5 / 8 := by
      unfold collProb; simp [w, q, Fin.sum_univ_two]; norm_num
    have hc2 : collProb qBar = 1 / 2 := by
      unfold collProb; dsimp only [qBar]; simp [w, q, Fin.sum_univ_two]; norm_num
    have hg1 : ∑ s : Fin 2, w s * brierLoss (q s) (q s) = 3 / 8 := by
      unfold brierLoss collProb; simp [w, q, Fin.sum_univ_two]; norm_num
    have hg2 : brierLoss qBar qBar = 1 / 2 := by
      unfold brierLoss collProb; dsimp only [qBar]; simp [w, q, Fin.sum_univ_two]; norm_num
    exact ⟨hc1, hc2, hg1, hg2⟩
  · have hu := unified_train_infer_scaling_law
      (c_layer := 24) (b_tok := 16) (d := 512) (F := 960) (B_tp := 1)
      (M := 7) (B_dp := 1) (B_tok := 400) (TP := 8) (p := 4) (m := 12) (N_dp := 64)
      (M_gpu := 80) (M_wt := 70) (M_kv_base := 1)
      (H_q := 64) (H_kv := 8) (b₀ := 16) (b_q := 4) (b_s := 16) (G := 128) (α := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by unfold kvEffBits; norm_num) (by norm_num) (by norm_num)
      (by unfold kvCompRatio kvEffBits; norm_num) (by unfold maxConcSeq; norm_num)
    exact ⟨by unfold pipeEff; norm_num, hu.2.1.1, hu.2.1.2⟩

end Witnesses

end TheoryLab.NNSubRiemannian
