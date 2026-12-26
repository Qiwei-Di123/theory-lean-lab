import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A09GQARankAndPreDyTComp

/-!
# A13 (`A03 × A05 × A09 × A12` | Deepens `A-2`, `A-3`, `A-5`):
# DeepSeek `MLA` Absorption & KV Compression, `NTK`-Aware `RoPE` Scaling & Inverted Dropout Variance

Formalizes three frontier Transformer architecture primitives used in DeepSeek-V2/V3,
long-context Llama/Qwen models, and regularized residual backbones:

1. **Multi-Head Latent Attention (`MLA`, DeepSeek-V2/V3 — `mla_absorption_and_kv_compression`)**:
   - Compresses key/value histories into a single latent vector `c_t ∈ ℝ^{d_c}` with up-projections
     `W_{UK}, W_{UV} ∈ ℝ^{d_h × d_c}` and query projection `W_Q ∈ ℝ^{d_h × d_m}`.
   - **Zero-decompression matrix absorption identity**:
     `(W_Q q)ᵀ (W_{UK} c) = ((W_{UK}ᵀ * W_Q) q)ᵀ c` identically for ALL `q, c, W_Q, W_{UK}` —
     so during decode, the model never materializes full keys `K_t = W_{UK} c_t`!
   - **Exact output-absorption linearity**:
     `∑_t w_t (W_{UV} c_t) = W_{UV} (∑_t w_t c_t)` (value up-projection pulls outside attention!).
   - **Exact KV-cache compression vs. `MHA` & `GQA` (reusing `A09.kvCacheElems`)**:
     storing `c_t ∈ ℝ^{d_c}` per token uses `T * d_c` elements vs. `kvCacheElems T nKV d_h = 2 T nKV d_h`,
     giving exact context-independent compression ratio **`(2 * nKV * d_h) / d_c`**, strictly `> 1`
     whenever `d_c < 2 * nKV * d_h`!

2. **`NTK`-Aware `RoPE` Context Extension (`ntk_aware_rope_scaling`)**:
   - Base frequency `ω_k(b) = b^{-2k/d}` for dimension `d ≥ 4`, `0 ≤ k < d / 2`, base `b > 1`,
     and context extension factor `s > 1`.
   - Defines `ntkScaledBase b d s = b * s ^ ((d : ℝ) / ((d : ℝ) - 2))`.
   - Proves exact frequency-band dichotomy:
     - **Highest frequency (`k = 0`)**: **`ω_0(b') = ω_0(b) = 1`** (100% local resolution preserved!);
     - **Lowest frequency (`2k = d - 2`)**: **`ω_{d/2 - 1}(b') = ω_{d/2 - 1}(b) / s`** (EXACT `1/s`
       wavelength stretch so total phase `ω * (s * L_0) = ω_orig * L_0` never wraps beyond `L_0`!);
     - **Strict intermediate monotonicity**: for every `0 < 2k < d - 2`,
       **`ω_k(b) / s < ω_k(b') < ω_k(b)`** strictly!

3. **Inverted Dropout Unbiasedness, Exact Variance & Residual Depth Survival
   (`inverted_dropout_and_stochastic_depth`)**:
   - For Bernoulli keep probability `0 < p < 1`, inverted dropout maps `x ↦ x / p` (prob `p`) or
     `0` (prob `1 - p`).
   - Proves exact unbiasedness `p * (x / p) + (1 - p) * 0 = x`, exact second moment `x² / p`,
     exact variance **`((1 - p) / p) * x²`**, strict variance blow-up as `p` drops
     (`p₁ < p₂ ∧ x ≠ 0 → Var(p₂) < Var(p₁)`), and `L`-layer Stochastic Depth survival probability
     `p^L ∈ (0, 1)` strictly decreasing in depth `L`!

4. **Concrete Quantitative Witnesses (`mla_rope_dropout_a13_witness`)**:
   - DeepSeek-V2 style `MLA` (`H = 128, d_h = 128, d_c = 512`) vs. `MHA`: exact **`64×`** KV-cache
     compression (`32768 / 512 = 64`), and vs. `GQA` (`G = 8`): exact **`4×`** additional savings!
   - `NTK`-aware `RoPE` (`b = 10000, d = 6, s = 8`): `b' = 10000 * 8^{3/2}`, `ω_0 = 1`,
     exact `ω_2(b') = ω_2(b) / 8`!
   - Inverted dropout (`p = 1/2, x = 2`): mean `2`, variance `4` (`= ((1/2)/(1/2))*4`);
     at `p = 9/10`, variance drops `9×` to `4/9`!
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. DeepSeek `MLA` Low-Rank Absorption & KV-Cache Compression (`A09 × A12`) -/

section MLA

/-- Latent KV-cache element count per layer storing `c_t ∈ ℝ^{d_c}` for `T` tokens. -/
def mlaKvElems (T d_c : ℕ) : ℕ := T * d_c

/-- **A13 Theorem 1 (DeepSeek `MLA` Zero-Decompression Absorption & KV Compression)**:
1. Exact Q-K matrix absorption: `dotProduct (W_Q.mulVec q) (W_UK.mulVec c) = dotProduct ((W_UKᵀ * W_Q).mulVec q) c`;
2. Exact V output absorption: `∑_t w_t • W_UV.mulVec (c_t) = W_UV.mulVec (∑_t w_t • c_t)`;
3. Exact KV-cache compression ratio reusing `A09.kvCacheElems`:
   for `0 < T, 0 < d_c, 0 < nKV, 0 < d_h`,
   `(kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) = (2 * nKV * d_h : ℝ) / d_c`,
   strictly `> 1` iff `d_c < 2 * nKV * d_h`! -/
theorem mla_absorption_and_kv_compression {T d_m d_h d_c nKV : ℕ}
    (W_Q : Matrix (Fin d_h) (Fin d_m) ℝ)
    (W_UK : Matrix (Fin d_h) (Fin d_c) ℝ)
    (W_UV : Matrix (Fin d_h) (Fin d_c) ℝ)
    (q : Fin d_m → ℝ) (c : Fin d_c → ℝ)
    (w : Fin T → ℝ) (cs : Fin T → Fin d_c → ℝ) :
    (dotProduct (W_Q.mulVec q) (W_UK.mulVec c) = dotProduct ((W_UKᵀ * W_Q).mulVec q) c) ∧
    (∑ t : Fin T, w t • W_UV.mulVec (cs t) = W_UV.mulVec (∑ t : Fin T, w t • cs t)) ∧
    (0 < T → 0 < d_c →
      (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) =
        (2 * (nKV : ℝ) * (d_h : ℝ)) / (d_c : ℝ) ∧
      (1 < (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) ↔ d_c < 2 * nKV * d_h)) := by
  refine ⟨?_, ?_, ?_⟩
  · calc dotProduct (W_Q.mulVec q) (W_UK.mulVec c)
        = dotProduct (W_UKᵀ.mulVec (W_Q.mulVec q)) c := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
          calc ∑ i : Fin d_h, (∑ k : Fin d_m, W_Q i k * q k) * (∑ j : Fin d_c, W_UK i j * c j)
              = ∑ i : Fin d_h, ∑ j : Fin d_c, (∑ k : Fin d_m, W_Q i k * q k) * (W_UK i j * c j) :=
                Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
            _ = ∑ j : Fin d_c, ∑ i : Fin d_h, (W_UK i j * (∑ k : Fin d_m, W_Q i k * q k)) * c j := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ j : Fin d_c, (∑ i : Fin d_h, W_UK i j * ∑ k : Fin d_m, W_Q i k * q k) * c j :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
      _ = dotProduct ((W_UKᵀ * W_Q).mulVec q) c := by rw [Matrix.mulVec_mulVec]
  · ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    calc ∑ t : Fin T, w t * ∑ j : Fin d_c, W_UV i j * cs t j
        = ∑ t : Fin T, ∑ j : Fin d_c, W_UV i j * (w t * cs t j) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin d_c, ∑ t : Fin T, W_UV i j * (w t * cs t j) := Finset.sum_comm
      _ = ∑ j : Fin d_c, W_UV i j * ∑ t : Fin T, w t * cs t j :=
          Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
  · intro hT hdc
    have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdc_pos : (0 : ℝ) < (d_c : ℝ) := Nat.cast_pos.mpr hdc
    have hratio : (kvCacheElems T nKV d_h : ℝ) / (mlaKvElems T d_c : ℝ) =
        (2 * (nKV : ℝ) * (d_h : ℝ)) / (d_c : ℝ) := by
      unfold kvCacheElems mlaKvElems
      push_cast; field_simp [hT0, hdc_pos.ne']
    refine ⟨hratio, ?_⟩
    rw [hratio, one_lt_div hdc_pos]
    constructor
    · intro h; exact_mod_cast (show (d_c : ℝ) < (2 * nKV * d_h : ℕ) by push_cast; linarith)
    · intro h; have : (d_c : ℝ) < ((2 * nKV * d_h : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith

end MLA

/-! ### 2. `NTK`-Aware `RoPE` Context Extension (`A05 × A12`) -/

section NTKRoPE

/-- `RoPE` inverse frequency `ω_k(b) = b^{-2k/d}`. -/
noncomputable def ropeFreq (b : ℝ) (d k : ℕ) : ℝ :=
  b ^ (-(2 * (k : ℝ) / (d : ℝ)))

/-- `NTK`-aware rescaled `RoPE` base `b' = b * s^{d / (d - 2)}`. -/
noncomputable def ntkScaledBase (b : ℝ) (d : ℕ) (s : ℝ) : ℝ :=
  b * s ^ ((d : ℝ) / ((d : ℝ) - 2))

/-- **A13 Theorem 2 (`NTK`-Aware `RoPE` Band-Preserving Scaling Dichotomy)**:
For any dimension `d ≥ 4`, base `b > 1`, and context stretch `s > 1`, letting
`b' = ntkScaledBase b d s`:
1. Exact base ratio: `ropeFreq b' d k = ropeFreq b d k * s ^ (-(2k / (d - 2)))`;
2. **Highest frequency (`k = 0`)**: **`ropeFreq b' d 0 = ropeFreq b d 0 = 1`** (exact local lock!);
3. **Lowest frequency (`2 * k = d - 2`)**: **`ropeFreq b' d k = ropeFreq b d k / s`**
   (exact `1 / s` stretch so phase `ω_k(b') * (s * L_0) = ω_k(b) * L_0` never wraps!);
4. **Strict intermediate interpolation**: for every `0 < 2 * k < d - 2`,
   **`ropeFreq b d k / s < ropeFreq b' d k < ropeFreq b d k`** strictly! -/
theorem ntk_aware_rope_scaling {d : ℕ} (hd : 4 ≤ d) {b s : ℝ} (hb : 1 < b) (hs : 1 < s) :
    let b' := ntkScaledBase b d s
    (∀ k : ℕ, ropeFreq b' d k = ropeFreq b d k * s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2)))) ∧
    (ropeFreq b' d 0 = 1 ∧ ropeFreq b d 0 = 1) ∧
    (∀ k : ℕ, 2 * k = d - 2 → ropeFreq b' d k = ropeFreq b d k / s) ∧
    (∀ k : ℕ, 0 < k → 2 * k < d - 2 →
      ropeFreq b d k / s < ropeFreq b' d k ∧ ropeFreq b' d k < ropeFreq b d k) := by
  intro b'
  have hb_pos : 0 < b := by linarith
  have hs_pos : 0 < s := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlaw : ∀ k : ℕ, ropeFreq b' d k = ropeFreq b d k * s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2))) := by
    intro k
    unfold ropeFreq b' ntkScaledBase
    rw [Real.mul_rpow hb_pos.le (Real.rpow_pos_of_pos hs_pos _).le,
      ← Real.rpow_mul hs_pos.le]
    congr 2
    field_simp [hd_pos.ne', hd2_pos.ne']
  refine ⟨hlaw, ⟨by simp [ropeFreq], by simp [ropeFreq]⟩, ?_, ?_⟩
  · intro k hk
    rw [hlaw k]
    have hcast : 2 * (k : ℝ) = (d : ℝ) - 2 := by
      have : ((2 * k : ℕ) : ℝ) = ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hk
      rw [Nat.cast_sub (by omega : 2 ≤ d)] at this
      push_cast at this; linarith
    rw [hcast, div_self hd2_pos.ne', Real.rpow_neg_one, div_eq_mul_inv]
  · intro k hk0 hklt
    rw [hlaw k]
    have hω_pos : 0 < ropeFreq b d k := Real.rpow_pos_of_pos hb_pos _
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hk_r : 2 * (k : ℝ) < (d : ℝ) - 2 := by
      have : ((2 * k : ℕ) : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast hklt
      rw [Nat.cast_sub (by omega : 2 ≤ d)] at this
      push_cast at this; linarith
    have hexp_neg : -(2 * (k : ℝ) / ((d : ℝ) - 2)) < 0 :=
      neg_lt_zero.mpr (div_pos (by linarith) hd2_pos)
    have hexp_gt : (-1 : ℝ) < -(2 * (k : ℝ) / ((d : ℝ) - 2)) := by
      have : 2 * (k : ℝ) / ((d : ℝ) - 2) < 1 := (div_lt_one hd2_pos).mpr hk_r
      linarith
    have hlt1 : s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hs hexp_neg
    have hgt_inv : s⁻¹ < s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2))) := by
      rw [← Real.rpow_neg_one s]
      exact Real.rpow_lt_rpow_of_exponent_lt hs hexp_gt
    constructor
    · rw [div_eq_mul_inv]
      exact mul_lt_mul_of_pos_left hgt_inv hω_pos
    · calc ropeFreq b d k * s ^ (-(2 * (k : ℝ) / ((d : ℝ) - 2)))
          < ropeFreq b d k * 1 := mul_lt_mul_of_pos_left hlt1 hω_pos
        _ = ropeFreq b d k := mul_one _

end NTKRoPE

/-! ### 3. Inverted Dropout Variance & Stochastic Depth Survival (`A03 × D05`) -/

section InvertedDropout

/-- Exact expectation of inverted dropout (`x / p` with prob `p`, `0` with prob `1 - p`). -/
noncomputable def dropoutMean (p x : ℝ) : ℝ := p * (x / p) + (1 - p) * 0

/-- Exact variance of inverted dropout `p (x / p - x)² + (1 - p) (0 - x)²`. -/
noncomputable def dropoutVar (p x : ℝ) : ℝ := p * (x / p - x) ^ 2 + (1 - p) * (0 - x) ^ 2

/-- **A13 Theorem 3 (Inverted Dropout Unbiasedness, Exact Variance & Stochastic Depth Survival)**:
For any keep probability `0 < p < 1` and activation `x : ℝ`:
1. Exact unbiasedness: `dropoutMean p x = x`;
2. Exact variance formula: `dropoutVar p x = ((1 - p) / p) * x²` (strictly `> 0` for `x ≠ 0`);
3. Strict variance blow-up under heavier dropout: `0 < p₁ < p₂ < 1 ∧ x ≠ 0 → dropoutVar p₂ x < dropoutVar p₁ x`;
4. `L`-layer Stochastic Depth survival probability `p^L ∈ (0, 1)` strictly decreases with depth `L`! -/
theorem inverted_dropout_and_stochastic_depth {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    dropoutMean p x = x ∧
    dropoutVar p x = ((1 - p) / p) * x ^ 2 ∧
    (x ≠ 0 → 0 < dropoutVar p x) ∧
    (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → p₂ < 1 → x ≠ 0 →
      dropoutVar p₂ x < dropoutVar p₁ x) ∧
    (∀ L : ℕ, 0 < p ^ L ∧ p ^ (L + 1) < p ^ L) := by
  have hvar : ∀ q : ℝ, 0 < q → dropoutVar q x = ((1 - q) / q) * x ^ 2 := fun q hq => by
    unfold dropoutVar; field_simp [hq.ne']; ring
  refine ⟨by unfold dropoutMean; field_simp [hp0.ne']; ring, hvar p hp0, ?_, ?_, ?_⟩
  · intro hx; rw [hvar p hp0]
    exact mul_pos (div_pos (by linarith) hp0) (sq_pos_of_ne_zero hx)
  · intro p₁ p₂ h1 h12 h2 hx
    rw [hvar p₂ (lt_trans h1 h12), hvar p₁ h1]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hf : (1 - p₂) / p₂ < (1 - p₁) / p₁ := by
      rw [div_lt_div_iff₀ (lt_trans h1 h12) h1]; nlinarith
    exact mul_lt_mul_of_pos_right hf hx2
  · intro L
    exact ⟨pow_pos hp0 L, by rw [pow_succ]; nlinarith [pow_pos hp0 L]⟩

end InvertedDropout

/-! ### 4. Concrete Quantitative Witnesses (`mla_rope_dropout_a13_witness`) -/

section Witnesses

/-- **A13 Theorem 4 (Concrete Quantitative Witnesses)**:
1. DeepSeek-V2 style `MLA` (`H = 128, G = 8, d_h = 128, d_c = 512`):
   **`64×`** KV-cache compression vs. `MHA` and **`4×`** additional compression vs. `GQA`;
2. `NTK`-aware `RoPE` (`d = 6, b = 10000, s = 8`): `ω_0 = 1` unchanged and lowest frequency `k = 2`
   stretched by exact factor **`1/8`**;
3. Inverted dropout (`x = 2`): variance **`4`** at `p = 1/2` vs. **`4/9`** at `p = 9/10` (`9×` drop!). -/
theorem mla_rope_dropout_a13_witness :
    (∀ T : ℕ, 0 < T →
      (kvCacheElems T 128 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 64 ∧
      (kvCacheElems T 8 128 : ℝ) / (mlaKvElems T 512 : ℝ) = 4) ∧
    (ropeFreq (ntkScaledBase 10000 6 8) 6 0 = 1 ∧
      ropeFreq (ntkScaledBase 10000 6 8) 6 2 = ropeFreq 10000 6 2 / 8) ∧
    (dropoutMean (1 / 2) 2 = 2 ∧ dropoutVar (1 / 2) 2 = 4 ∧ dropoutVar (9 / 10) 2 = 4 / 9) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    have hmha := ((mla_absorption_and_kv_compression (T := T) (d_m := 1) (d_h := 128)
      (d_c := 512) (nKV := 128) 0 0 0 0 0 0 0).2.2 hT (by norm_num)).1
    have hgqa := ((mla_absorption_and_kv_compression (T := T) (d_m := 1) (d_h := 128)
      (d_c := 512) (nKV := 8) 0 0 0 0 0 0 0).2.2 hT (by norm_num)).1
    rw [hmha, hgqa]; norm_num
  · have hr := ntk_aware_rope_scaling (d := 6) (b := 10000) (s := 8)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨hr.2.1.1, hr.2.2.1 2 (by norm_num)⟩
  · have hd1 := inverted_dropout_and_stochastic_depth (p := 1 / 2) (x := 2)
      (by norm_num) (by norm_num)
    have hd2 := inverted_dropout_and_stochastic_depth (p := 9 / 10) (x := 2)
      (by norm_num) (by norm_num)
    refine ⟨hd1.1, ?_, ?_⟩
    · rw [hd1.2.1]; norm_num
    · rw [hd2.2.1]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
