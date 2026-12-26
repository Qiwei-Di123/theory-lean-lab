import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A09GQARankAndPreDyTComp

/-!
# A14 (`A01 × A03 × A06 × A09 × A13` | Deepens `A-1`, `A-3`, `A-4`, `A-5`):
# Sliding-Window Attention (`SWA`) KV Cap, `LayerNorm` Affine Invariance & `ReLU`/`LeakyReLU` Geometry

Formalizes three foundational Transformer normalization, sparsity, and activation primitives:

1. **Sliding-Window Attention (`SWA`, Mistral/Gemma — `swa_kv_cap_and_receptive_field`)**:
   - Reusing `A09.kvCacheElems`, defines `swaKvElems T W nKV d_h = kvCacheElems (min T W) nKV d_h`.
   - Proves exact `O(1)` memory ceiling `swaKvElems T W nKV d_h ≤ kvCacheElems W nKV d_h` for ALL `T`,
     exact reduction ratio `(kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = T / W`
     for all `T ≥ W > 0` (strictly `> 1` whenever `T > W`), and exact linear `L`-layer receptive
     field `L * W` (`W`-per-layer causal shift composition)!

2. **`LayerNorm` Affine Shift & Positive-Scale Invariance (`layernorm_affine_invariance`)**:
   - For arbitrary `d ≥ 1`, `x : Fin d → ℝ`, defines `lnMean x = (∑ x_i) / d`,
     `lnCenter x i = x i - lnMean x`, `lnVar x = (∑ (lnCenter x i)²) / d`, and
     `layerNorm x i = lnCenter x i / √(lnVar x)`.
   - Proves exact zero mean `∑ (layerNorm x)_i = 0`, exact unit RMS `(∑ (layerNorm x)_i²) / d = 1`
     whenever `lnVar x > 0`, exact **shift invariance** `layerNorm (x + c) = layerNorm x` for ALL `c : ℝ`,
     and exact **positive-scale invariance** `layerNorm (a • x) = layerNorm x` for ALL `a > 0`!

3. **`ReLU` & `LeakyReLU` Exact Geometry (`relu_and_leaky_relu_laws`)**:
   - Defines `relu x = max x 0` and `leakyRelu α x = if 0 ≤ x then x else α * x`.
   - Proves `relu` is globally `1`-Lipschitz (`|relu x - relu y| ≤ |x - y|`), exact `1`-homogeneous
     (`relu (c * x) = c * relu x` for `c ≥ 0`), exact antisymmetric decomposition
     `relu x - relu (-x) = x` and `relu x + relu (-x) = |x|`, and `leakyRelu α` (`α > 0`) is
     strictly monotone and globally bijective with exact inverse `leakyRelu α⁻¹`!

4. **Concrete Quantitative Witnesses (`swa_layernorm_relu_a14_witness`)**:
   - Mistral-style `W = 4096, T = 32768`: exact **`8×`** KV-cache reduction (`O(1)` cap);
   - `LayerNorm` on `(1, 3, 5)`: exact `(-√(3/2), 0, √(3/2))`, identically invariant under `2x + 10`!
   - `LeakyReLU (1/4)` exact round-trip inverse `leakyRelu 4 (leakyRelu (1/4) (-8)) = -8`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Sliding-Window Attention (`SWA`) KV Cap (`A09 × A13`) -/

section SWA

/-- Sliding-window attention KV-cache element count `kvCacheElems (min T W) nKV d_h`. -/
def swaKvElems (T W nKV d_h : ℕ) : ℕ :=
  kvCacheElems (min T W) nKV d_h

/-- **A14 Theorem 1 (Sliding-Window Attention Exact KV Cap, Savings Ratio & Receptive Field)**:
Reusing `A09.kvCacheElems`:
1. Exact context-independent `O(1)` memory ceiling: `∀ T, swaKvElems T W nKV d_h ≤ kvCacheElems W nKV d_h`;
2. Exact equality for `T ≥ W`: `swaKvElems T W nKV d_h = kvCacheElems W nKV d_h`;
3. Exact compression ratio for `0 < W ≤ T`, `0 < nKV`, `0 < d_h`:
   `(kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = (T : ℝ) / (W : ℝ)`
   (strictly `> 1` whenever `W < T`);
4. Exact `L`-layer inductive receptive field: `rf 0 = 0`, `rf (L + 1) = rf L + W` implies `rf L = L * W`! -/
theorem swa_kv_cap_and_receptive_field (T W nKV d_h : ℕ) :
    (swaKvElems T W nKV d_h ≤ kvCacheElems W nKV d_h) ∧
    (W ≤ T → swaKvElems T W nKV d_h = kvCacheElems W nKV d_h) ∧
    (0 < W → W ≤ T → 0 < nKV → 0 < d_h →
      (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = (T : ℝ) / (W : ℝ) ∧
      (W < T → 1 < (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ))) ∧
    (∀ (rf : ℕ → ℕ), rf 0 = 0 → (∀ L, rf (L + 1) = rf L + W) → ∀ L, rf L = L * W) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold swaKvElems kvCacheElems
    have hmin : min T W ≤ W := min_le_right T W
    gcongr
  · intro hWT; unfold swaKvElems; rw [min_eq_right hWT]
  · intro hW hWT hnKV hd
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW
    have hrat : (kvCacheElems T nKV d_h : ℝ) / (swaKvElems T W nKV d_h : ℝ) = (T : ℝ) / (W : ℝ) := by
      unfold swaKvElems kvCacheElems
      rw [min_eq_right hWT]
      have hn0 : (nKV : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hd0 : (d_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hWpos.ne', hn0, hd0]
    refine ⟨hrat, fun hlt => ?_⟩
    rw [hrat, one_lt_div hWpos]
    exact_mod_cast hlt
  · intro rf h0 hstep L
    induction L with
    | zero => simpa using h0
    | succ k ih => rw [hstep k, ih]; ring

end SWA

/-! ### 2. `LayerNorm` Affine Shift & Positive-Scale Invariance (`A03 × A06`) -/

section LayerNorm

/-- Coordinate mean `(∑ x_i) / d`. -/
noncomputable def lnMean {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, x i) / (d : ℝ)

/-- Mean-centered vector `x_i - lnMean x`. -/
noncomputable def lnCenter {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  x i - lnMean x

/-- Variance `(∑ (x_i - lnMean x)²) / d`. -/
noncomputable def lnVar {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, (lnCenter x i) ^ 2) / (d : ℝ)

/-- Exact (`ε = 0`) `LayerNorm`: `(x_i - μ) / √(var)`. -/
noncomputable def layerNorm {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  lnCenter x i / Real.sqrt (lnVar x)

/-- **A14 Theorem 2 (`LayerNorm` Zero Mean, Unit RMS & Exact Affine Invariance)**:
For any `d ≥ 1` and `x : Fin d → ℝ`:
1. Exact zero mean `∑ i, layerNorm x i = 0` (for all `x`);
2. Exact unit RMS `(∑ i, (layerNorm x i)²) / d = 1` whenever `0 < lnVar x`;
3. Exact **shift invariance**: `∀ c : ℝ, layerNorm (fun i => x i + c) = layerNorm x`;
4. Exact **positive-scale invariance**: `∀ a : ℝ, 0 < a → layerNorm (fun i => a * x i) = layerNorm x`! -/
theorem layernorm_affine_invariance {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) :
    (∑ i : Fin d, layerNorm x i = 0) ∧
    (0 < lnVar x → (∑ i : Fin d, (layerNorm x i) ^ 2) / (d : ℝ) = 1) ∧
    (∀ c : ℝ, layerNorm (fun i => x i + c) = layerNorm x) ∧
    (∀ a : ℝ, 0 < a → layerNorm (fun i => a * x i) = layerNorm x) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold layerNorm
    rw [← Finset.sum_div]
    have hsum0 : ∑ i : Fin d, lnCenter x i = 0 := by
      unfold lnCenter
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      unfold lnMean; field_simp [hdpos.ne']; ring
    rw [hsum0, zero_div]
  · intro hvp
    unfold layerNorm
    simp only [div_pow, ← Finset.sum_div]
    rw [show (∑ i : Fin d, lnCenter x i ^ 2) / Real.sqrt (lnVar x) ^ 2 / (d : ℝ) =
        lnVar x / Real.sqrt (lnVar x) ^ 2 by unfold lnVar; ring]
    rw [Real.sq_sqrt hvp.le, div_self hvp.ne']
  · intro c
    have hmean_c : lnMean (fun i => x i + c) = lnMean x + c := by
      unfold lnMean
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hdpos.ne']
    have hcenter_c : ∀ i, lnCenter (fun j => x j + c) i = lnCenter x i := fun i => by
      unfold lnCenter; rw [hmean_c]; ring
    have hvar_c : lnVar (fun i => x i + c) = lnVar x := by
      unfold lnVar; simp only [hcenter_c]
    ext i; unfold layerNorm; rw [hcenter_c i, hvar_c]
  · intro a ha
    have hmean_a : lnMean (fun i => a * x i) = a * lnMean x := by
      unfold lnMean; rw [← Finset.mul_sum]; ring
    have hcenter_a : ∀ i, lnCenter (fun j => a * x j) i = a * lnCenter x i := fun i => by
      unfold lnCenter; rw [hmean_a]; ring
    have hvar_a : lnVar (fun i => a * x i) = a ^ 2 * lnVar x := by
      unfold lnVar
      rw [show ∑ i : Fin d, (lnCenter (fun j => a * x j) i) ^ 2 =
          a ^ 2 * ∑ i : Fin d, (lnCenter x i) ^ 2 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hcenter_a i]; ring]
      ring
    ext i; unfold layerNorm
    rw [hcenter_a i, hvar_a, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    by_cases hv : Real.sqrt (lnVar x) = 0
    · simp [hv]
    · field_simp [ha.ne', hv]

end LayerNorm

/-! ### 3. `ReLU` & `LeakyReLU` Exact Geometry (`A02 × A11`) -/

section ReLU

/-- Rectified linear unit `ReLU(x) = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

/-- Leaky ReLU `x` for `x ≥ 0`, `α * x` for `x < 0`. -/
noncomputable def leakyRelu (α x : ℝ) : ℝ := if 0 ≤ x then x else α * x

/-- **A14 Theorem 3 (`ReLU` 1-Lipschitz, Homogeneity & `LeakyReLU` Exact Bijection)**:
1. `relu` is globally `1`-Lipschitz: `|relu x - relu y| ≤ |x - y|`;
2. Positive `1`-homogeneity: `∀ c ≥ 0, relu (c * x) = c * relu x`;
3. Exact decompositions: `relu x - relu (-x) = x` and `relu x + relu (-x) = |x|`;
4. `LeakyReLU α` (`α > 0`) is strictly monotone and exact inverse pair with `leakyRelu α⁻¹`! -/
theorem relu_and_leaky_relu_laws :
    (∀ x y : ℝ, |relu x - relu y| ≤ |x - y|) ∧
    (∀ c x : ℝ, 0 ≤ c → relu (c * x) = c * relu x) ∧
    (∀ x : ℝ, relu x - relu (-x) = x ∧ relu x + relu (-x) = |x|) ∧
    (∀ α : ℝ, 0 < α →
      StrictMono (leakyRelu α) ∧
      (∀ x : ℝ, leakyRelu α⁻¹ (leakyRelu α x) = x) ∧
      (∀ x : ℝ, leakyRelu α (leakyRelu α⁻¹ x) = x)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    unfold relu
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · rw [max_eq_left hx, max_eq_left hy]
    · rw [max_eq_left hx, max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right (by linarith), max_eq_left hy]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; simp
  · intro c x hc
    unfold relu
    rw [mul_max_of_nonneg x 0 hc, mul_zero]
  · intro x
    unfold relu
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, max_eq_right (by linarith), abs_of_nonneg hx]; constructor <;> ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_neg (by linarith)]
      constructor <;> ring
  · intro α hα
    have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
    refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      unfold leakyRelu
      split_ifs with hx hy hy
      · exact hxy
      · linarith
      · nlinarith
      · nlinarith
    · intro x
      unfold leakyRelu
      by_cases hx : 0 ≤ x
      · simp [hx]
      · have hneg : ¬ 0 ≤ α * x := by nlinarith
        simp only [hx, if_false, hneg]
        field_simp [hα.ne']
    · intro x
      unfold leakyRelu
      by_cases hx : 0 ≤ x
      · simp [hx]
      · have hneg : ¬ 0 ≤ α⁻¹ * x := by nlinarith
        simp only [hx, if_false, hneg]
        field_simp [hα.ne']

end ReLU

/-! ### 4. Concrete Quantitative Witnesses (`swa_layernorm_relu_a14_witness`) -/

section Witnesses

/-- **A14 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Mistral-style `SWA` (`W = 4096, T = 32768`): exact **`8×`** KV-cache reduction;
2. `LayerNorm` on `(1, 3, 5)`: exact `(-√(3/2), 0, √(3/2))`, unchanged under `2 * x + 10`!
3. `LeakyReLU (1/4)` exact round-trip inverse at `x = -8`: `-8 ↦ -2 ↦ -8`. -/
theorem swa_layernorm_relu_a14_witness :
    (∀ nKV d_h : ℕ, 0 < nKV → 0 < d_h →
      (kvCacheElems 32768 nKV d_h : ℝ) / (swaKvElems 32768 4096 nKV d_h : ℝ) = 8) ∧
    (let x : Fin 3 → ℝ := ![1, 3, 5];
      layerNorm x ⟨0, by norm_num⟩ = -Real.sqrt (3 / 2) ∧
      layerNorm x ⟨1, by norm_num⟩ = 0 ∧
      layerNorm x ⟨2, by norm_num⟩ = Real.sqrt (3 / 2) ∧
      layerNorm (fun i => 2 * x i + 10) = layerNorm x) ∧
    (leakyRelu (1 / 4) (-8) = -2 ∧ leakyRelu 4 (leakyRelu (1 / 4) (-8)) = -8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro nKV d_h hn hd
    have h := ((swa_kv_cap_and_receptive_field 32768 4096 nKV d_h).2.2.1
      (by norm_num) (by norm_num) hn hd).1
    rw [h]; norm_num
  · intro x
    have hm : lnMean x = 3 := by
      simp [lnMean, x, Fin.sum_univ_three]; norm_num
    have hv : lnVar x = 8 / 3 := by
      simp [lnVar, lnCenter, hm, x, Fin.sum_univ_three]; norm_num
    have hln := layernorm_affine_invariance (d := 3) (by norm_num)
    have hshift : layerNorm (fun i => 2 * x i + 10) = layerNorm x := by
      calc layerNorm (fun i => 2 * x i + 10)
          = layerNorm (fun i => 2 * x i) := (hln (fun i => 2 * x i)).2.2.1 10
        _ = layerNorm x := (hln x).2.2.2 2 (by norm_num)
    have hs : 2 / Real.sqrt (8 / 3) = Real.sqrt (3 / 2) := by
      have hpos : 0 < Real.sqrt (8 / 3) := Real.sqrt_pos.mpr (by norm_num)
      rw [div_eq_iff hpos.ne', ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    refine ⟨?_, ?_, ?_, hshift⟩
    · unfold layerNorm lnCenter; rw [hm, hv]; change (1 - 3) / Real.sqrt (8 / 3) = -Real.sqrt (3 / 2)
      rw [show (1 : ℝ) - 3 = -2 by norm_num, neg_div, hs]
    · unfold layerNorm lnCenter; rw [hm, hv]; change (3 - 3) / Real.sqrt (8 / 3) = 0; norm_num
    · unfold layerNorm lnCenter; rw [hm, hv]; change (5 - 3) / Real.sqrt (8 / 3) = Real.sqrt (3 / 2)
      rw [show (5 : ℝ) - 3 = 2 by norm_num, hs]
  · refine ⟨by simp [leakyRelu]; norm_num, ?_⟩
    have h := (relu_and_leaky_relu_laws.2.2.2 (1 / 4) (by norm_num)).2.1 (-8)
    norm_num at h ⊢; exact h

end Witnesses

end TheoryLab.NNSubRiemannian
