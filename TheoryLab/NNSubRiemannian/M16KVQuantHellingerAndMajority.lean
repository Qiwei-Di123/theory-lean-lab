import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D15KLDPIInfoNCEAndRobbinsMonro

/-!
# M16 (`M12 × M13 × M14 × M15 × A13 × D15` | Deepens `M-4`, `M-5`):
# `KV-Cache` Group Quantization, Arbitrary-Alphabet `TV–Hellinger–KL` Hierarchy & All-`n` `Self-Consistency` Chernoff Bound

Formalizes three macroscopic inference, divergence, and test-time scaling theorems:

1. **`KV-Cache` Group-Quantization Compression & Max-Context Expansion (`kv_cache_group_quant_law`)**:
   - Effective bits `kvEffBits b_q b_s G = b_q + b_s / G` and compression ratio
     `kvCompRatio b₀ b_q b_s G = b₀ / kvEffBits b_q b_s G`.
   - Proves exact break-even compression iff `b_s < G * (b₀ - b_q)`, exact max-context expansion
     at fixed VRAM `M` (`T_max(q) / T_max(0) = kvCompRatio`), strict monotonicity in group size `G`
     when `b_s > 0`, and asymptotic limit `b₀ / b_q` as `G → ∞`.

2. **Arbitrary-Alphabet `TV–Hellinger–KL` Divergence Hierarchy (`tv_hellinger_kl_hierarchy`)**:
   - Reuses `D15.klDiv` over ANY finite alphabet `ι` and positive probability vectors
     `p, q : ι → ℝ` (`∑ p = ∑ q = 1`).
   - Proves:
     - Exact affinity identity: `hellingerSq p q = 1 - ∑ √(p_i q_i)` and `0 ≤ hellingerSq p q ≤ 1`;
     - Exact two-sided Le Cam sandwich: **`hellingerSq p q ≤ tvDist p q ≤ √(2 * hellingerSq p q)`**;
     - Exact Hellinger–KL inequality: **`2 * hellingerSq p q ≤ klDiv p q`**;
     - Immediate arbitrary-alphabet Pinsker corollary: **`tvDist p q ≤ √(klDiv p q)`**
       (generalizing `M14`'s Bernoulli Pinsker to arbitrary `K`-token vocabularies!).

3. **Test-Time `Self-Consistency` Majority-Vote Amplification & All-`n` Chernoff Bound (`self_consistency_majority_law`)**:
   - Exact `n = 3` Condorcet identity: `3p² - 2p³ - p = p(1 - p)(2p - 1)` (`> 0` on `(1/2, 1)`,
     `< 0` on `(0, 1/2)`, `= 0` at `p = 1/2`).
   - For **ALL `n : ℕ`** and ALL `1/2 ≤ p ≤ 1`, proves the exact binomial majority-error tail bound:
     **`majErrSum n p ≤ (2 * √(p * (1 - p))) ^ n`**, with strict exponential decay base
     `2 * √(p * (1 - p)) < 1` whenever `1/2 < p ≤ 1`!

4. **Concrete Quantitative Witnesses (`kv_hellinger_majority_m16_witness`)**:
   - `INT4` + FP16 group scale (`b₀ = 16, b_q = 4, b_s = 16, G = 128`): `b_eff = 33/8`,
     exact compression **`128 / 33`**, strictly better than `G = 64` (`b_eff = 17/4`);
   - 3-token vocabulary `p = (1/2, 1/4, 1/4), q = (1/4, 1/2, 1/4)`: `tvDist = 1/4`,
     `hellingerSq = 3/4 - √2/2`, `klDiv = (1/4) log 2`, verifying `H² ≤ TV ≤ √(2 H²) ≤ √(KL)`;
   - `Self-Consistency` at `p = 3/4`: `n = 3 → 27/32 > 3/4`, base `√3 / 2 < 1`,
     and `n = 10` error `≤ 243 / 1024 < 1/4`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `KV-Cache` Group-Quantization Compression (`M12 × M13 × M15 × A13`) -/

section KVQuant

/-- Effective bits per quantized element with scale overhead `b_s` amortized over group size `G`. -/
noncomputable def kvEffBits (b_q b_s : ℝ) (G : ℕ) : ℝ :=
  b_q + b_s / (G : ℝ)

/-- Compression ratio of quantized KV cache relative to baseline precision `b₀`. -/
noncomputable def kvCompRatio (b₀ b_q b_s : ℝ) (G : ℕ) : ℝ :=
  b₀ / kvEffBits b_q b_s G

/-- **M16 Theorem 1 (`KV-Cache` Group-Quantization Compression, Context Expansion & `G`-Monotonicity)**:
For baseline bits `b₀ > 0`, quantized bits `b_q ≥ 0`, scale bits `b_s ≥ 0`, and group size `G ≥ 1`:
1. Exact break-even condition (when `0 < kvEffBits`): `1 < kvCompRatio ↔ b_s < G * (b₀ - b_q)`;
2. Exact max-context expansion ratio at fixed VRAM `M > 0` and per-token factor `d_kv > 0`:
   `(M / (d_kv * kvEffBits)) / (M / (d_kv * b₀)) = kvCompRatio`;
3. Strict monotonicity in group size `G` when `0 < b_s` and `1 ≤ G₁ < G₂`;
4. Asymptotic limit as `G → ∞` (for `0 < b_q`): `kvCompRatio b₀ b_q b_s G → b₀ / b_q`! -/
theorem kv_cache_group_quant_law {b₀ b_q b_s : ℝ}
    (hb₀ : 0 < b₀) (hb_q : 0 ≤ b_q) (hb_s : 0 ≤ b_s) :
    (∀ G : ℕ, 1 ≤ G → 0 < kvEffBits b_q b_s G →
      (1 < kvCompRatio b₀ b_q b_s G ↔ b_s < (G : ℝ) * (b₀ - b_q))) ∧
    (∀ (M d_kv : ℝ) (G : ℕ), 0 < M → 0 < d_kv → 1 ≤ G → 0 < kvEffBits b_q b_s G →
      (M / (d_kv * kvEffBits b_q b_s G)) / (M / (d_kv * b₀)) = kvCompRatio b₀ b_q b_s G) ∧
    (0 < b_s → ∀ G₁ G₂ : ℕ, 1 ≤ G₁ → G₁ < G₂ →
      kvEffBits b_q b_s G₂ < kvEffBits b_q b_s G₁ ∧
      kvCompRatio b₀ b_q b_s G₁ < kvCompRatio b₀ b_q b_s G₂) ∧
    (0 < b_q → Tendsto (fun G : ℕ => kvCompRatio b₀ b_q b_s G) atTop (nhds (b₀ / b_q))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G hG heff
    have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr (by omega)
    unfold kvEffBits at heff
    unfold kvCompRatio kvEffBits
    rw [one_lt_div heff]
    constructor <;> intro h
    · have : b_s / (G : ℝ) < b₀ - b_q := by linarith
      rw [mul_comm]; exact (div_lt_iff₀ hGpos).mp this
    · have : b_s / (G : ℝ) < b₀ - b_q := (div_lt_iff₀ hGpos).mpr (by rw [mul_comm]; exact h)
      linarith
  · intro M d_kv G hM hd hG heff
    unfold kvCompRatio
    field_simp [hM.ne', hd.ne', hb₀.ne', heff.ne']
  · intro hbs G₁ G₂ hG₁ hlt
    have hG₁_pos : (0 : ℝ) < (G₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG₂_pos : (0 : ℝ) < (G₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : (G₁ : ℝ) < (G₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hdiv_lt : b_s / (G₂ : ℝ) < b_s / (G₁ : ℝ) :=
      div_lt_div_of_pos_left hbs hG₁_pos hcast
    have heff_lt : kvEffBits b_q b_s G₂ < kvEffBits b_q b_s G₁ := by
      unfold kvEffBits; linarith
    have heff₂_pos : 0 < kvEffBits b_q b_s G₂ := by
      unfold kvEffBits; linarith [div_pos hbs hG₂_pos]
    have hratio_lt : kvCompRatio b₀ b_q b_s G₁ < kvCompRatio b₀ b_q b_s G₂ := by
      unfold kvCompRatio
      exact div_lt_div_of_pos_left hb₀ heff₂_pos heff_lt
    exact ⟨heff_lt, hratio_lt⟩
  · intro hbq_pos
    have hdiv0 : Tendsto (fun G : ℕ => b_s / (G : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have heff_lim : Tendsto (fun G : ℕ => kvEffBits b_q b_s G) atTop (nhds (b_q + 0)) :=
      tendsto_const_nhds.add hdiv0
    have heff_bq : Tendsto (fun G : ℕ => kvEffBits b_q b_s G) atTop (nhds b_q) := by
      simpa using heff_lim
    exact tendsto_const_nhds.div heff_bq hbq_pos.ne'

end KVQuant

/-! ### 2. Arbitrary-Alphabet `TV–Hellinger–KL` Hierarchy (`M14 × D15`) -/

section TVHellingerKL

/-- Discrete total variation distance `(1/2) ∑_i |p_i - q_i|`. -/
noncomputable def tvDist {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i : ι, |p i - q i|

/-- Discrete squared Hellinger distance `(1/2) ∑_i (√p_i - √q_i)²`. -/
noncomputable def hellingerSq {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2) * ∑ i : ι, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2

/-- **M16 Theorem 2 (Arbitrary-Alphabet `TV–Hellinger–KL` Hierarchy & General Pinsker Inequality)**:
Reusing `D15.klDiv`, for ANY finite alphabet `ι` and strictly positive probability distributions
`p, q : ι → ℝ` (`∑ p = 1`, `∑ q = 1`):
1. Exact affinity identity: `hellingerSq p q = 1 - ∑_i √(p_i * q_i)` and `0 ≤ H² ≤ 1`;
2. Exact two-sided Le Cam sandwich: **`hellingerSq p q ≤ tvDist p q ≤ √(2 * hellingerSq p q)`**;
3. Exact Hellinger–KL bound: **`2 * hellingerSq p q ≤ klDiv p q`**;
4. Arbitrary-alphabet Pinsker corollary: **`tvDist p q ≤ √(klDiv p q)`**! -/
theorem tv_hellinger_kl_hierarchy {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hsp : ∑ i : ι, p i = 1) (hsq : ∑ i : ι, q i = 1) :
    (hellingerSq p q = 1 - ∑ i : ι, Real.sqrt (p i * q i) ∧
      0 ≤ hellingerSq p q ∧ hellingerSq p q ≤ 1) ∧
    (hellingerSq p q ≤ tvDist p q ∧ tvDist p q ≤ Real.sqrt (2 * hellingerSq p q)) ∧
    (2 * hellingerSq p q ≤ klDiv p q) ∧
    (tvDist p q ≤ Real.sqrt (klDiv p q)) := by
  have haff : hellingerSq p q = 1 - ∑ i : ι, Real.sqrt (p i * q i) := by
    unfold hellingerSq
    have hterm : ∀ i : ι,
        (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 = p i + q i - 2 * Real.sqrt (p i * q i) := by
      intro i
      rw [sub_sq, Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le, Real.sqrt_mul (hp i).le]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsp, hsq]
    ring
  have hH_nn : 0 ≤ hellingerSq p q := by
    unfold hellingerSq
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hH_le1 : hellingerSq p q ≤ 1 := by
    rw [haff]
    linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : ι => Real.sqrt (p i * q i))
      (fun i _ => Real.sqrt_nonneg _)]
  have htv_nn : 0 ≤ tvDist p q := by
    unfold tvDist
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hH_le_tv : hellingerSq p q ≤ tvDist p q := by
    unfold hellingerSq tvDist
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have hsp_nn : 0 ≤ Real.sqrt (p i) := Real.sqrt_nonneg _
    have hsq_nn : 0 ≤ Real.sqrt (q i) := Real.sqrt_nonneg _
    have hdiff_eq : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
      nlinarith [Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le]
    rw [hdiff_eq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (p i) + Real.sqrt (q i))]
    have hle : |Real.sqrt (p i) - Real.sqrt (q i)| ≤ Real.sqrt (p i) + Real.sqrt (q i) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2
        = |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2 := (sq_abs _).symm
      _ = |Real.sqrt (p i) - Real.sqrt (q i)| * |Real.sqrt (p i) - Real.sqrt (q i)| := sq _
      _ ≤ |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have htv_le_sqrtH : tvDist p q ≤ Real.sqrt (2 * hellingerSq p q) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : ι => |Real.sqrt (p i) - Real.sqrt (q i)|)
      (fun i : ι => Real.sqrt (p i) + Real.sqrt (q i))
    have hlhs : ∑ i : ι, |Real.sqrt (p i) - Real.sqrt (q i)| * (Real.sqrt (p i) + Real.sqrt (q i)) =
        ∑ i : ι, |p i - q i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdiff_eq : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
        nlinarith [Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le]
      rw [hdiff_eq, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have hrhs1 : ∑ i : ι, |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2 = 2 * hellingerSq p q := by
      unfold hellingerSq
      have : ∑ i : ι, |Real.sqrt (p i) - Real.sqrt (q i)| ^ 2 =
          ∑ i : ι, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 :=
        Finset.sum_congr rfl fun i _ => sq_abs _
      rw [this]; ring
    have hrhs2 : ∑ i : ι, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 ≤ 4 := by
      have hle : ∀ i : ι, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 ≤ 2 * (p i + q i) := fun i => by
        nlinarith [sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i)),
          Real.sq_sqrt (hp i).le, Real.sq_sqrt (hq i).le]
      calc ∑ i : ι, (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2
          ≤ ∑ i : ι, 2 * (p i + q i) := Finset.sum_le_sum fun i _ => hle i
        _ = 2 * (∑ i : ι, p i + ∑ i : ι, q i) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ = 4 := by rw [hsp, hsq]; norm_num
    rw [hlhs, hrhs1] at hcs
    have htv_sq : (tvDist p q) ^ 2 ≤ 2 * hellingerSq p q := by
      unfold tvDist
      nlinarith [hcs, hrhs2, hH_nn]
    calc tvDist p q = Real.sqrt ((tvDist p q) ^ 2) := (Real.sqrt_sq htv_nn).symm
      _ ≤ Real.sqrt (2 * hellingerSq p q) := Real.sqrt_le_sqrt htv_sq
  have h2H_le_kl : 2 * hellingerSq p q ≤ klDiv p q := by
    have hterm : ∀ i : ι,
        2 * (p i - Real.sqrt (p i * q i)) ≤ p i * Real.log (p i / q i) := by
      intro i
      have hx_pos : 0 < Real.sqrt (q i / p i) := Real.sqrt_pos.mpr (div_pos (hq i) (hp i))
      have hgibbs := Real.log_le_sub_one_of_pos hx_pos
      have hlog_eq : Real.log (Real.sqrt (q i / p i)) = -(1 / 2) * Real.log (p i / q i) := by
        rw [Real.log_sqrt (div_pos (hq i) (hp i)).le, Real.log_div (hq i).ne' (hp i).ne',
          Real.log_div (hp i).ne' (hq i).ne']
        ring
      have hmul_eq : p i * Real.sqrt (q i / p i) = Real.sqrt (p i * q i) := by
        rw [show p i * Real.sqrt (q i / p i) = Real.sqrt (p i ^ 2) * Real.sqrt (q i / p i) by
          rw [Real.sqrt_sq (hp i).le]]
        rw [← Real.sqrt_mul (sq_nonneg (p i))]
        congr 1; field_simp [(hp i).ne']
      rw [hlog_eq] at hgibbs
      have hmul := mul_le_mul_of_nonneg_left hgibbs (hp i).le
      linarith [hmul, hmul_eq]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hterm i
    have hlhs : ∑ i : ι, 2 * (p i - Real.sqrt (p i * q i)) = 2 * hellingerSq p q := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsp, haff]
    rw [hlhs] at hsum
    exact hsum
  have hpinsker : tvDist p q ≤ Real.sqrt (klDiv p q) :=
    le_trans htv_le_sqrtH (Real.sqrt_le_sqrt h2H_le_kl)
  exact ⟨⟨haff, hH_nn, hH_le1⟩, ⟨hH_le_tv, htv_le_sqrtH⟩, h2H_le_kl, hpinsker⟩

end TVHellingerKL

/-! ### 3. `Self-Consistency` Majority-Vote Amplification & All-`n` Chernoff Bound (`M13 × M15`) -/

section SelfConsistency

/-- Binomial probability that a majority vote of `n` i.i.d. Bernoulli(`p`) voters fails (or ties):
`∑_{j ≤ n, 2j ≤ n} C(n, j) p^j (1 - p)^{n - j}`. -/
def majErrSum (n : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    if 2 * j ≤ n then (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0

/-- **M16 Theorem 3 (`Self-Consistency` Condorcet `n = 3` Law & All-`n` Exponential Chernoff Bound)**:
1. Exact `n = 3` Condorcet amplification: `3p² - 2p³ - p = p(1 - p)(2p - 1)`
   (strictly `> 0` for `1/2 < p < 1`, `< 0` for `0 < p < 1/2`, `= 0` at `p = 1/2`);
2. Universal all-`n` exponential error decay: for ALL `n : ℕ` and ALL `1/2 ≤ p ≤ 1`,
   **`majErrSum n p ≤ (2 * √(p * (1 - p))) ^ n`**;
3. Strict contraction base: for ALL `1/2 < p ≤ 1`,
   `0 ≤ 2 * √(p * (1 - p)) ∧ 2 * √(p * (1 - p)) < 1`! -/
theorem self_consistency_majority_law :
    (∀ p : ℝ,
      3 * p ^ 2 - 2 * p ^ 3 - p = p * (1 - p) * (2 * p - 1) ∧
      (1 / 2 < p → p < 1 → p < 3 * p ^ 2 - 2 * p ^ 3) ∧
      (0 < p → p < 1 / 2 → 3 * p ^ 2 - 2 * p ^ 3 < p)) ∧
    (∀ (n : ℕ) {p : ℝ}, 1 / 2 ≤ p → p ≤ 1 →
      majErrSum n p ≤ (2 * Real.sqrt (p * (1 - p))) ^ n) ∧
    (∀ {p : ℝ}, 1 / 2 < p → p ≤ 1 →
      0 ≤ 2 * Real.sqrt (p * (1 - p)) ∧ 2 * Real.sqrt (p * (1 - p)) < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    refine ⟨by ring, ?_, ?_⟩
    · intro hlo hhi
      have hpos : 0 < p * (1 - p) * (2 * p - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    · intro hlo hhi
      have hneg : p * (1 - p) * (2 * p - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hlo (by linarith)) (by linarith)
      linarith
  · intro n p hp_lo hp_hi
    set r : ℝ := Real.sqrt (p * (1 - p))
    have hq_nn : 0 ≤ 1 - p := by linarith
    have hp_nn : 0 ≤ p := by linarith
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp_nn hq_nn)
    have hq_le_r : 1 - p ≤ r := by
      have hsq : (1 - p) ^ 2 ≤ p * (1 - p) := by nlinarith
      calc 1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq hq_nn).symm
        _ ≤ r := Real.sqrt_le_sqrt hsq
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (if 2 * j ≤ n then (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j) else 0) ≤
          (Nat.choose n j : ℝ) * r ^ n := by
      intro j _
      split_ifs with hmaj
      · have hsplit : n - j = j + (n - 2 * j) := by omega
        have hpow_le : p ^ j * (1 - p) ^ (n - j) ≤ r ^ n := by
          calc p ^ j * (1 - p) ^ (n - j)
              = p ^ j * ((1 - p) ^ j * (1 - p) ^ (n - 2 * j)) := by rw [hsplit, pow_add]
            _ = (p * (1 - p)) ^ j * (1 - p) ^ (n - 2 * j) := by rw [mul_pow]; ring
            _ = r ^ (2 * j) * (1 - p) ^ (n - 2 * j) := by rw [← hr_sq, ← pow_mul]
            _ ≤ r ^ (2 * j) * r ^ (n - 2 * j) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_le_r _) (pow_nonneg hr_nn _)
            _ = r ^ n := by rw [← pow_add]; congr 1; omega
        calc (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)
            = (Nat.choose n j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by ring
          _ ≤ (Nat.choose n j : ℝ) * r ^ n :=
              mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_nn n)
    have hchoose : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) = (2 : ℝ) ^ n := by
      exact_mod_cast Nat.sum_range_choose n
    calc majErrSum n p
        ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * r ^ n := Finset.sum_le_sum hterm
      _ = (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ)) * r ^ n := (Finset.sum_mul _ _ _).symm
      _ = (2 : ℝ) ^ n * r ^ n := by rw [hchoose]
      _ = (2 * r) ^ n := (mul_pow 2 r n).symm
  · intro p hp_lo hp_hi
    have hnn : 0 ≤ 2 * Real.sqrt (p * (1 - p)) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hprod_lt : 4 * (p * (1 - p)) < 1 := by nlinarith
    have hsq : (2 * Real.sqrt (p * (1 - p))) ^ 2 = 4 * (p * (1 - p)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))]; ring
    exact ⟨hnn, by nlinarith⟩

end SelfConsistency

/-! ### 4. Concrete Quantitative Witnesses (`kv_hellinger_majority_m16_witness`) -/

section Witnesses

/-- **M16 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `INT4` + FP16 group scale (`b₀ = 16, b_q = 4, b_s = 16, G = 128`): `kvEffBits = 33/8`,
   `kvCompRatio = 128/33`, strictly beating `G = 64` (`kvEffBits = 17/4`);
2. 3-token vocabulary `p = (1/2, 1/4, 1/4), q = (1/4, 1/2, 1/4)`: `tvDist = 1/4`,
   `hellingerSq = 3/4 - √2/2`, `klDiv = (1/4) log 2`, verifying `H² ≤ TV ≤ √(2 H²) ≤ √(KL)`;
3. `Self-Consistency` at `p = 3/4`: `n = 3 → 27/32 > 3/4`, base `√3 / 2 < 1`, and
   `majErrSum 10 (3/4) ≤ 243/1024 < 1/4`. -/
theorem kv_hellinger_majority_m16_witness :
    (kvEffBits 4 16 128 = 33 / 8 ∧
     kvCompRatio 16 4 16 128 = 128 / 33 ∧
     kvCompRatio 16 4 16 64 < kvCompRatio 16 4 16 128) ∧
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]
     tvDist p q = 1 / 4 ∧
     hellingerSq p q = 3 / 4 - Real.sqrt 2 / 2 ∧
     klDiv p q = (1 / 4) * Real.log 2 ∧
     hellingerSq p q ≤ tvDist p q ∧
     tvDist p q ≤ Real.sqrt (2 * hellingerSq p q) ∧
     Real.sqrt (2 * hellingerSq p q) ≤ Real.sqrt (klDiv p q)) ∧
    ((3 * (3 / 4 : ℝ) ^ 2 - 2 * (3 / 4) ^ 3 = 27 / 32) ∧
     (3 / 4 : ℝ) < 27 / 32 ∧
     (2 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) = Real.sqrt 3 / 2) ∧
     majErrSum 10 (3 / 4) ≤ 243 / 1024 ∧
     (243 / 1024 : ℝ) < 1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · have hkv := kv_cache_group_quant_law (b₀ := 16) (b_q := 4) (b_s := 16)
      (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by unfold kvEffBits; norm_num, by unfold kvCompRatio kvEffBits; norm_num,
      (hkv.2.2.1 (by norm_num) 64 128 (by norm_num) (by norm_num)).2⟩
  · intro p q
    have htv : tvDist p q = 1 / 4 := by
      unfold tvDist; simp [p, q, Fin.sum_univ_three]; norm_num
    have hhier := tv_hellinger_kl_hierarchy p q
      (fun i => by fin_cases i <;> simp [p])
      (fun i => by fin_cases i <;> simp [q])
      (by simp [p, Fin.sum_univ_three]; norm_num)
      (by simp [q, Fin.sum_univ_three]; norm_num)
    have hH : hellingerSq p q = 3 / 4 - Real.sqrt 2 / 2 := by
      rw [hhier.1.1, Fin.sum_univ_three]
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hs1 : Real.sqrt ((1 / 2 : ℝ) * (1 / 4)) = Real.sqrt 2 / 4 := by
        rw [show (1 / 2 : ℝ) * (1 / 4) = 2 / 16 by norm_num, Real.sqrt_div (by norm_num)]
        norm_num
      have hs2 : Real.sqrt ((1 / 4 : ℝ) * (1 / 2)) = Real.sqrt 2 / 4 := by
        rw [mul_comm]; exact hs1
      have hs3 : Real.sqrt ((1 / 4 : ℝ) * (1 / 4)) = 1 / 4 := by norm_num
      rw [hs1, hs2, hs3]; ring
    have hkl : klDiv p q = (1 / 4) * Real.log 2 := by
      unfold klDiv; rw [Fin.sum_univ_three]
      simp only [p, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      ring
    exact ⟨htv, hH, hkl, hhier.2.1.1, hhier.2.1.2, Real.sqrt_le_sqrt hhier.2.2.1⟩
  · have hsc := self_consistency_majority_law
    have hbase : 2 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) = Real.sqrt 3 / 2 := by
      rw [show (3 / 4 : ℝ) * (1 - 3 / 4) = 3 / 16 by norm_num, Real.sqrt_div (by norm_num)]
      norm_num; ring
    have hpow : (2 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4))) ^ 10 = 243 / 1024 := by
      rw [hbase, div_pow, show (Real.sqrt 3) ^ 10 = ((Real.sqrt 3) ^ 2) ^ 5 by ring,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have herr := hsc.2.1 10 (p := 3 / 4) (by norm_num) (by norm_num)
    rw [hpow] at herr
    exact ⟨by norm_num, by norm_num, hbase, herr, by norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
