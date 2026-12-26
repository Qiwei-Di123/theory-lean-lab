import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# M15 (`M04 × M12 × M13 × A04 × A09` | Deepens `M-4`, `M-5`):
# Speculative Decoding Speedup Law, Roofline Critical Batch `B*` & Perplexity Bounds

Formalizes three foundational macroscopic LLM serving and evaluation laws:

1. **Exact `Speculative Decoding` Expected Acceptance & Speedup (`speculative_decoding_speedup_law`)**:
   - Defines `expectedAccepted α γ = ∑_{k=0}^γ α^k` and `specSpeedup α γ c = expectedAccepted α γ / (γ * c + 1)`.
   - For ALL `0 ≤ α < 1`, `γ : ℕ`, and `c > 0`:
     - Exact geometric closed form: `expectedAccepted α γ = (1 - α^(γ+1)) / (1 - α)`;
     - Exact bounds: `1 ≤ expectedAccepted α γ`, `expectedAccepted α γ ≤ γ + 1`,
       `expectedAccepted α γ ≤ 1 / (1 - α)` (strict `< 1 / (1 - α)` for `0 < α`);
     - Exact speedup threshold: `1 < specSpeedup α γ c ↔ γ * c + 1 < expectedAccepted α γ`;
     - Exact `γ = 1` break-even rule: **`1 < specSpeedup α 1 c ↔ c < α`**!

2. **Exact `Roofline` Compute-vs-Memory Crossover Batch Size (`roofline_crossover_batch`)**:
   - Given peak compute `F > 0`, memory bandwidth `W > 0`, op-to-byte slope `cOps > 0`,
     throughput `rooflineTput F W cOps B = min F (W * (cOps * B))`, and critical batch size
     `B* = F / (W * cOps)`:
     - Memory-bound regime (`0 < B ≤ B*`): `rooflineTput = W * cOps * B` (strictly linear in `B`),
       and utilization `rooflineTput / F = B / B*`;
     - Compute-bound regime (`B* ≤ B`): `rooflineTput = F` (exact saturation, utilization `= 1`);
     - Exact crossover equality: `rooflineTput F W cOps B* = F = W * (cOps * B*)`!

3. **Exact `Perplexity` Laws & Token-Error Bounds (`perplexity_and_error_bounds`)**:
   - Defines `perplexity ce = exp ce`.
   - Proves:
     - Strict monotonicity `ce₁ < ce₂ ↔ perplexity ce₁ < perplexity ce₂`, `0 ≤ ce → 1 + ce ≤ perplexity ce`;
     - Exact geometric-mean law: `perplexity ((ce₁ + ce₂) / 2) = √(perplexity ce₁ * perplexity ce₂)`;
     - Exact uniform vocabulary ceiling: `∀ K ≥ 1, perplexity (log K) = K`;
     - Exact token-probability reciprocal & miss-error bound (`0 < p ≤ 1`):
       `perplexity (-log p) = 1 / p` AND **`1 - p ≤ -log p`**!

4. **Concrete Quantitative Witnesses (`spec_roofline_ppl_m15_witness`)**:
   - Speculative decoding `α = 4/5, γ = 4, c = 1/10`: `expectedAccepted = 2101/625`,
     speedup `= 2101/875 > 12/5` (`2.4×`!) and `γ = 1, α = 1/2, c = 1/4 → 6/5 > 1`;
   - Roofline `F = 990, W = 3, cOps = 2` (H100-scale TFLOP/s vs TB/s): `B* = 165`,
     at `B = 1` utilization `= 1/165` (`< 1%`!);
   - Perplexity: uniform `K = 32000 → ppl = 32000`, `p = 1/2 → ppl = 2 ∧ 1/2 ≤ log 2`!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `Speculative Decoding` Expected Acceptance & Speedup (`M13 × M04`) -/

section SpeculativeDecoding

/-- Expected number of tokens emitted per speculative verification step (draft length `γ`,
    per-token acceptance probability `α`), including the bonus/correction token. -/
def expectedAccepted (α : ℝ) (γ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (γ + 1), α ^ k

/-- Wall-clock speedup of speculative decoding with draft-to-target step cost ratio `c`. -/
noncomputable def specSpeedup (α : ℝ) (γ : ℕ) (c : ℝ) : ℝ :=
  expectedAccepted α γ / ((γ : ℝ) * c + 1)

/-- **M15 Theorem 1 (Exact `Speculative Decoding` Acceptance & Speedup Law)**:
For ALL `0 ≤ α < 1`, `γ : ℕ`, and `c > 0`:
1. Exact geometric closed form: `expectedAccepted α γ = (1 - α^(γ+1)) / (1 - α)`;
2. Exact bounds: `1 ≤ expectedAccepted α γ`, `expectedAccepted α γ ≤ γ + 1`,
   and strict `γ`-independent ceiling `expectedAccepted α γ < 1 / (1 - α)`;
3. Speedup iff: `1 < specSpeedup α γ c ↔ (γ : ℝ) * c + 1 < expectedAccepted α γ`;
4. Exact `γ = 1` break-even rule: **`1 < specSpeedup α 1 c ↔ c < α`**! -/
theorem speculative_decoding_speedup_law {α c : ℝ} (γ : ℕ)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 < c) :
    expectedAccepted α γ = (1 - α ^ (γ + 1)) / (1 - α) ∧
    (1 ≤ expectedAccepted α γ ∧ expectedAccepted α γ ≤ (γ : ℝ) + 1 ∧
      expectedAccepted α γ ≤ 1 / (1 - α) ∧ (0 < α → expectedAccepted α γ < 1 / (1 - α))) ∧
    (1 < specSpeedup α γ c ↔ (γ : ℝ) * c + 1 < expectedAccepted α γ) ∧
    (1 < specSpeedup α 1 c ↔ c < α) := by
  have h1mα : 0 < 1 - α := by linarith
  have hgeom : expectedAccepted α γ = (1 - α ^ (γ + 1)) / (1 - α) := by
    unfold expectedAccepted
    have h := geom_sum_eq (ne_of_lt hα1) (γ + 1)
    rw [h]
    field_simp [h1mα.ne', (sub_ne_zero.mpr (ne_of_lt hα1))]
    ring
  have hge1 : 1 ≤ expectedAccepted α γ := by
    unfold expectedAccepted
    have h0 : (0 : ℕ) ∈ Finset.range (γ + 1) := by simp
    have hs := Finset.single_le_sum (f := fun k => α ^ k)
      (fun k _ => pow_nonneg hα0 k) h0
    simpa using hs
  have hle : expectedAccepted α γ ≤ (γ : ℝ) + 1 := by
    unfold expectedAccepted
    calc ∑ k ∈ Finset.range (γ + 1), α ^ k
        ≤ ∑ _k ∈ Finset.range (γ + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ hα0 hα1.le
      _ = (γ : ℝ) + 1 := by simp
  have hle_ceil : expectedAccepted α γ ≤ 1 / (1 - α) := by
    rw [hgeom]
    have hnn : 0 ≤ α ^ (γ + 1) := pow_nonneg hα0 _
    exact div_le_div_of_nonneg_right (by linarith) h1mα.le
  have hlt_ceil : 0 < α → expectedAccepted α γ < 1 / (1 - α) := by
    intro hαp
    rw [hgeom]
    exact div_lt_div_of_pos_right (by linarith [pow_pos hαp (γ + 1)]) h1mα
  have hden_pos : 0 < (γ : ℝ) * c + 1 := by positivity
  refine ⟨hgeom, ⟨hge1, hle, hle_ceil, hlt_ceil⟩, ?_, ?_⟩
  · unfold specSpeedup
    exact one_lt_div hden_pos
  · unfold specSpeedup expectedAccepted
    have hsum1 : ∑ k ∈ Finset.range 2, α ^ k = 1 + α := by
      simp [Finset.sum_range_succ]
    rw [hsum1, Nat.cast_one, one_mul, one_lt_div (by linarith : 0 < c + 1)]
    constructor <;> intro h <;> linarith

end SpeculativeDecoding

/-! ### 2. Exact `Roofline` Compute-vs-Memory Crossover Batch Size (`M12 × A12`) -/

section Roofline

/-- Serving throughput under the roofline model `min F (W * (cOps * B))`. -/
def rooflineTput (F W cOps B : ℝ) : ℝ :=
  min F (W * (cOps * B))

/-- **M15 Theorem 2 (Exact `Roofline` Compute-vs-Memory Crossover Batch Size)**:
For ALL peak compute `F > 0`, memory bandwidth `W > 0`, op-to-byte slope `cOps > 0`,
and critical batch size `B* = F / (W * cOps)`:
1. `0 < B*` and exact ridge equality `rooflineTput F W cOps B* = F ∧ F = W * (cOps * B*)`;
2. Memory-bound regime (`0 < B ≤ B*`): `rooflineTput = W * cOps * B` and
   utilization `rooflineTput / F = B / B*`;
3. Strict under-utilization for `B < B*`: `rooflineTput / F < 1`;
4. Compute-bound regime (`B* ≤ B`): `rooflineTput = F` and utilization `= 1`. -/
theorem roofline_crossover_batch {F W cOps : ℝ}
    (hF : 0 < F) (hW : 0 < W) (hc : 0 < cOps) :
    let Bstar := F / (W * cOps)
    (0 < Bstar ∧ rooflineTput F W cOps Bstar = F ∧ F = W * (cOps * Bstar)) ∧
    (∀ B : ℝ, 0 < B → B ≤ Bstar →
      rooflineTput F W cOps B = W * (cOps * B) ∧ rooflineTput F W cOps B / F = B / Bstar) ∧
    (∀ B : ℝ, B < Bstar → rooflineTput F W cOps B / F < 1) ∧
    (∀ B : ℝ, Bstar ≤ B →
      rooflineTput F W cOps B = F ∧ rooflineTput F W cOps B / F = 1) := by
  intro Bstar
  have hWc : 0 < W * cOps := mul_pos hW hc
  have hBstar_pos : 0 < Bstar := div_pos hF hWc
  have hridge : F = W * (cOps * Bstar) := by
    dsimp only [Bstar]; field_simp [hW.ne', hc.ne']
  have htput_star : rooflineTput F W cOps Bstar = F := by
    unfold rooflineTput; rw [← hridge, min_self]
  refine ⟨⟨hBstar_pos, htput_star, hridge⟩, ?_, ?_, ?_⟩
  · intro B _ hle
    have hmem : W * (cOps * B) ≤ F := by
      rw [hridge]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hc.le) hW.le
    have ht : rooflineTput F W cOps B = W * (cOps * B) := min_eq_right hmem
    refine ⟨ht, ?_⟩
    rw [ht]; dsimp only [Bstar]; field_simp [hF.ne', hW.ne', hc.ne']
  · intro B hlt
    have hmem : W * (cOps * B) < F := by
      rw [hridge]
      exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hlt hc) hW
    have ht : rooflineTput F W cOps B = W * (cOps * B) := min_eq_right hmem.le
    rw [ht, div_lt_one hF]; exact hmem
  · intro B hge
    have hcmp : F ≤ W * (cOps * B) := by
      rw [hridge]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hge hc.le) hW.le
    have ht : rooflineTput F W cOps B = F := min_eq_left hcmp
    exact ⟨ht, by rw [ht, div_self hF.ne']⟩

end Roofline

/-! ### 3. Exact `Perplexity` Laws & Token-Error Bounds (`A04 × M04 × M14`) -/

section Perplexity

/-- Language-model perplexity `exp(ce)`. -/
noncomputable def perplexity (ce : ℝ) : ℝ :=
  Real.exp ce

/-- **M15 Theorem 3 (Exact `Perplexity` Laws & Token-Error Bounds)**:
1. Strict monotonicity: `∀ ce₁ ce₂, ce₁ < ce₂ ↔ perplexity ce₁ < perplexity ce₂`;
2. Lower bound: `∀ ce, 1 + ce ≤ perplexity ce` (hence `0 ≤ ce → 1 ≤ perplexity ce`);
3. Exact geometric-mean law: `perplexity ((ce₁ + ce₂) / 2) = √(perplexity ce₁ * perplexity ce₂)`;
4. Exact uniform vocabulary perplexity: `∀ K : ℕ, 1 ≤ K → perplexity (log K) = K`;
5. Exact token-probability reciprocal & miss-error bound (`0 < p ≤ 1`):
   `perplexity (-log p) = 1 / p ∧ 1 - p ≤ -log p`. -/
theorem perplexity_and_error_bounds :
    (∀ ce₁ ce₂ : ℝ, ce₁ < ce₂ ↔ perplexity ce₁ < perplexity ce₂) ∧
    (∀ ce : ℝ, 1 + ce ≤ perplexity ce) ∧
    (∀ ce₁ ce₂ : ℝ, perplexity ((ce₁ + ce₂) / 2) =
      Real.sqrt (perplexity ce₁ * perplexity ce₂)) ∧
    (∀ K : ℕ, 1 ≤ K → perplexity (Real.log (K : ℝ)) = (K : ℝ)) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → perplexity (-Real.log p) = 1 / p ∧ 1 - p ≤ -Real.log p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ce₁ ce₂; exact Real.exp_lt_exp.symm
  · intro ce; unfold perplexity; linarith [Real.add_one_le_exp ce]
  · intro ce₁ ce₂
    unfold perplexity
    rw [← Real.exp_add, ← Real.sqrt_sq (Real.exp_pos ((ce₁ + ce₂) / 2)).le]
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1; ring
  · intro K hK
    unfold perplexity
    exact Real.exp_log (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hK)
  · intro p hp _hp1
    refine ⟨?_, ?_⟩
    · unfold perplexity
      rw [Real.exp_neg, Real.exp_log hp, one_div]
    · have h := Real.log_le_sub_one_of_pos hp
      linarith

end Perplexity

/-! ### 4. Concrete Quantitative Witnesses (`spec_roofline_ppl_m15_witness`) -/

section Witnesses

/-- **M15 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Speculative decoding `α = 4/5, γ = 4, c = 1/10`: `expectedAccepted = 2101/625`,
   speedup `= 2101/875 > 12/5` (`> 2.4×`), and `γ = 1, α = 1/2, c = 1/4 → 6/5 > 1`;
2. Roofline `F = 990, W = 3, cOps = 2`: `B* = 165`, utilization at `B = 1` is `1/165`;
3. Perplexity: uniform `K = 32000 → ppl = 32000`; `p = 1/2 → ppl = 2 ∧ 1/2 ≤ log 2`. -/
theorem spec_roofline_ppl_m15_witness :
    (expectedAccepted (4 / 5) 4 = 2101 / 625 ∧
      specSpeedup (4 / 5) 4 (1 / 10) = 2101 / 875 ∧
      12 / 5 < specSpeedup (4 / 5) 4 (1 / 10) ∧
      specSpeedup (1 / 2) 1 (1 / 4) = 6 / 5 ∧
      1 < specSpeedup (1 / 2) 1 (1 / 4)) ∧
    ((990 : ℝ) / (3 * 2) = 165 ∧
      rooflineTput 990 3 2 165 = 990 ∧
      rooflineTput 990 3 2 1 / 990 = 1 / 165) ∧
    (perplexity (Real.log (32000 : ℝ)) = 32000 ∧
      perplexity (-Real.log (1 / 2 : ℝ)) = 2 ∧
      (1 / 2 : ℝ) ≤ -Real.log (1 / 2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (speculative_decoding_speedup_law (α := 4 / 5) (c := 1 / 10) 4
      (by norm_num) (by norm_num) (by norm_num)).1
    have hacc : expectedAccepted (4 / 5) 4 = 2101 / 625 := by rw [h1]; norm_num
    have hspd : specSpeedup (4 / 5) 4 (1 / 10) = 2101 / 875 := by
      unfold specSpeedup; rw [hacc]; norm_num
    have h1' := (speculative_decoding_speedup_law (α := 1 / 2) (c := 1 / 4) 1
      (by norm_num) (by norm_num) (by norm_num)).1
    have hspd1 : specSpeedup (1 / 2) 1 (1 / 4) = 6 / 5 := by
      unfold specSpeedup; rw [h1']; norm_num
    exact ⟨hacc, hspd, by rw [hspd]; norm_num, hspd1, by rw [hspd1]; norm_num⟩
  · have hrf := roofline_crossover_batch (F := 990) (W := 3) (cOps := 2)
      (by norm_num) (by norm_num) (by norm_num)
    have hB : (990 : ℝ) / (3 * 2) = 165 := by norm_num
    have h165 : rooflineTput 990 3 2 165 = 990 := by simpa [hB] using hrf.1.2.1
    have h1 := (hrf.2.1 1 (by norm_num) (by norm_num)).2
    rw [hB] at h1
    exact ⟨hB, h165, h1⟩
  · have hp := perplexity_and_error_bounds
    have hK := hp.2.2.2.1 32000 (by norm_num)
    have hh := hp.2.2.2.2 (1 / 2) (by norm_num) (by norm_num)
    refine ⟨by simpa using hK, ?_, ?_⟩
    · norm_num at hh; exact hh.1
    · norm_num at hh; exact hh.2

end Witnesses

end TheoryLab.NNSubRiemannian
