import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# A17 (`A01 × A03 × A05 × A11 × A13 × A15 × A16` | Deepens `A-1`, `A-2`, `A-3`, `A-5` — **100th Lean File!**):
# Normed-Space `Residual` Lipschitz Envelope, Hilbert `Cosine/QK-Norm` Attention Bounds & `Depthwise-Separable` Conv1D Ratio

Formalizes three general, high-dimensional architecture stability & efficiency theorems:

1. **Arbitrary Normed-Space `L`-Layer Residual Chain Exponential Envelope
   (`residual_chain_lipschitz_envelope`)**:
   - Over ANY real normed space `E`, for `h_{k+1} = h_k + α_k • F_k(h_k)` with `α_k, M_k ≥ 0`
     and `‖F_k x - F_k y‖ ≤ M_k ‖x - y‖`:
     - Exact product bound: `‖h_L x - h_L y‖ ≤ (∏_{k < L} (1 + α_k M_k)) * ‖x - y‖`;
     - Exponential envelope: `≤ exp(∑_{k < L} α_k M_k) * ‖x - y‖`;
     - Uniform `1/L` branch scaling (`α_k = c / L`, `M_k ≤ M`, `L ≥ 1`): depth-independent bound
       **`‖h_L x - h_L y‖ ≤ exp(c * M) * ‖x - y‖`** for ALL depths `L ≥ 1`!

2. **Hilbert-Space `Cosine` / `QK-Norm` Attention Scale Invariance & Two-Sided Softmax Sandwich
   (`cosine_qknorm_attention_bounds`)**:
   - Over ANY real inner-product space `E`, defines `cosLogit γ q k = γ * ⟪q/‖q‖, k/‖k‖⟫_ℝ`.
   - Proves bilateral positive-scale invariance, exact Cauchy–Schwarz hard cap
     **`|cosLogit γ q k| ≤ γ`**, AND exact two-sided softmax attention weight sandwich
     for ANY `K ≥ 1` nonzero keys:
     **`1 / (1 + (K - 1) * exp(2 * γ)) ≤ p_i ≤ exp(2 * γ) / (exp(2 * γ) + K - 1)`**
     (generalizing `A11` Gemma-2 soft-capping to arbitrary Hilbert-space `QK-Norm` attention!).

3. **`Depthwise-Separable` / `Conv1D` (`Mamba` Short-Conv) Exact FLOP Ratio
   (`depthwise_separable_conv_ratio`)**:
   - Exact ratio `(C_in * k + C_in * C_out) / (C_in * C_out * k) = 1 / C_out + 1 / k`;
   - Exact strict-savings criterion: `dsRatio < 1 ↔ C_out + k < C_out * k` (hence strictly `< 1`
     for all `C_out ≥ 2, k ≥ 3` and all `C_out ≥ 3, k ≥ 2`)!

4. **Concrete Quantitative Witnesses (`res_cosattn_dws_a17_witness`)**:
   - Residual `L = 10, c = 1, M = 2`: `∏ (1 + 2/10) ≤ exp 2 < 59049 = (1 + 2)^10`;
   - `Cosine` attention on `ℝ²` (`γ = 1, K = 4, q = (3, 4), k₀ = (6, 8)`): logit `= 1`,
     bilateral scale invariance `(5, 7)`, softmax cap `≤ e² / (e² + 3)`;
   - `Conv1D` (`C_in = 16, C_out = 64, k = 4`): exact ratio **`17 / 64 < 1`**.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Normed-Space `L`-Layer Residual Chain Exponential Envelope (`A03 × A16`) -/

section ResidualEnvelope

/-- `L`-layer residual network `h_{k+1} = h_k + α_k • F_k(h_k)` in any real normed space `E`. -/
def resChain {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : ℕ → ℝ) (F : ℕ → E → E) : ℕ → E → E
  | 0, x => x
  | k + 1, x => resChain α F k x + α k • F k (resChain α F k x)

/-- **A17 Theorem 1 (Normed-Space `L`-Layer Residual Chain Lipschitz & `1/L` Exponential Envelope)**:
Over ANY real normed space `E`, if `α k ≥ 0`, `M k ≥ 0`, and `‖F k x - F k y‖ ≤ M k * ‖x - y‖`:
1. Exact product bound: `‖resChain α F L x - resChain α F L y‖ ≤ (∏_{k < L} (1 + α k * M k)) * ‖x - y‖`;
2. Exponential envelope: `‖resChain α F L x - resChain α F L y‖ ≤ exp(∑_{k < L} α k * M k) * ‖x - y‖`;
3. Depth-independent `1/L` branch scaling (`α k = c / L`, `M k ≤ M`, `c ≥ 0, M ≥ 0, L ≥ 1`):
   `‖resChain (fun _ => c / L) F L x - resChain (fun _ => c / L) F L y‖ ≤ exp(c * M) * ‖x - y‖`! -/
theorem residual_chain_lipschitz_envelope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α M : ℕ → ℝ) (F : ℕ → E → E)
    (hα : ∀ k, 0 ≤ α k) (hM : ∀ k, 0 ≤ M k)
    (hLip : ∀ k x y, ‖F k x - F k y‖ ≤ M k * ‖x - y‖) (x y : E) :
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      (∏ k ∈ Finset.range L, (1 + α k * M k)) * ‖x - y‖) ∧
    (∀ L : ℕ, ‖resChain α F L x - resChain α F L y‖ ≤
      Real.exp (∑ k ∈ Finset.range L, α k * M k) * ‖x - y‖) ∧
    (∀ (L : ℕ) (c Mmax : ℝ), 1 ≤ L → 0 ≤ c → 0 ≤ Mmax → (∀ k, M k ≤ Mmax) →
      ‖resChain (fun _ => c / (L : ℝ)) F L x - resChain (fun _ => c / (L : ℝ)) F L y‖ ≤
        Real.exp (c * Mmax) * ‖x - y‖) := by
  have hprod : ∀ (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → ∀ L : ℕ,
      ‖resChain a F L x - resChain a F L y‖ ≤ (∏ k ∈ Finset.range L, (1 + a k * M k)) * ‖x - y‖ := by
    intro a ha L
    induction L with
    | zero => simp [resChain]
    | succ k ih =>
      have hrew : resChain a F (k + 1) x - resChain a F (k + 1) y =
          (resChain a F k x - resChain a F k y) +
            a k • (F k (resChain a F k x) - F k (resChain a F k y)) := by
        simp only [resChain, smul_sub]; abel
      have hstep : ‖resChain a F (k + 1) x - resChain a F (k + 1) y‖ ≤
          (1 + a k * M k) * ‖resChain a F k x - resChain a F k y‖ := by
        rw [hrew]
        calc ‖(resChain a F k x - resChain a F k y) +
                a k • (F k (resChain a F k x) - F k (resChain a F k y))‖
            ≤ ‖resChain a F k x - resChain a F k y‖ +
                ‖a k • (F k (resChain a F k x) - F k (resChain a F k y))‖ := norm_add_le _ _
          _ = ‖resChain a F k x - resChain a F k y‖ +
                a k * ‖F k (resChain a F k x) - F k (resChain a F k y)‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha k)]
          _ ≤ ‖resChain a F k x - resChain a F k y‖ +
                a k * (M k * ‖resChain a F k x - resChain a F k y‖) :=
                add_le_add_right (mul_le_mul_of_nonneg_left (hLip k _ _) (ha k)) _
          _ = (1 + a k * M k) * ‖resChain a F k x - resChain a F k y‖ := by ring
      calc ‖resChain a F (k + 1) x - resChain a F (k + 1) y‖
          ≤ (1 + a k * M k) * ‖resChain a F k x - resChain a F k y‖ := hstep
        _ ≤ (1 + a k * M k) * ((∏ j ∈ Finset.range k, (1 + a j * M j)) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left ih (by linarith [mul_nonneg (ha k) (hM k)])
        _ = (∏ j ∈ Finset.range (k + 1), (1 + a j * M j)) * ‖x - y‖ := by
            rw [Finset.prod_range_succ]; ring
  have hprod_le_exp : ∀ (a : ℕ → ℝ), (∀ k, 0 ≤ a k) → ∀ L : ℕ,
      ∏ k ∈ Finset.range L, (1 + a k * M k) ≤ Real.exp (∑ k ∈ Finset.range L, a k * M k) := by
    intro a ha L
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun k _ => by linarith [mul_nonneg (ha k) (hM k)]) fun k _ => ?_
    linarith [Real.add_one_le_exp (a k * M k)]
  refine ⟨hprod α hα, ?_, ?_⟩
  · intro L
    exact le_trans (hprod α hα L)
      (mul_le_mul_of_nonneg_right (hprod_le_exp α hα L) (norm_nonneg _))
  · intro L c Mmax hL hc hMmax hMle
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconst_nn : ∀ _k : ℕ, 0 ≤ c / (L : ℝ) := fun _ => div_nonneg hc hL_pos.le
    have hsum_le : ∑ k ∈ Finset.range L, (c / (L : ℝ)) * M k ≤ c * Mmax := by
      calc ∑ k ∈ Finset.range L, (c / (L : ℝ)) * M k
          ≤ ∑ _k ∈ Finset.range L, (c / (L : ℝ)) * Mmax :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hMle k) (div_nonneg hc hL_pos.le)
        _ = (L : ℝ) * ((c / (L : ℝ)) * Mmax) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = c * Mmax := by field_simp [hL_pos.ne']
    calc ‖resChain (fun _ => c / (L : ℝ)) F L x - resChain (fun _ => c / (L : ℝ)) F L y‖
        ≤ (∏ k ∈ Finset.range L, (1 + (c / (L : ℝ)) * M k)) * ‖x - y‖ := hprod _ hconst_nn L
      _ ≤ Real.exp (∑ k ∈ Finset.range L, (c / (L : ℝ)) * M k) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (hprod_le_exp _ hconst_nn L) (norm_nonneg _)
      _ ≤ Real.exp (c * Mmax) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) (norm_nonneg _)

end ResidualEnvelope

/-! ### 2. Hilbert-Space `Cosine` / `QK-Norm` Attention Bounds (`A01 × A05 × A11 × A13`) -/

section CosineAttention

/-- Normalized cosine / `QK-Norm` attention logit `γ * ⟪q/‖q‖, k/‖k‖⟫_ℝ`. -/
noncomputable def cosLogit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (q k : E) : ℝ :=
  γ * inner ℝ ((‖q‖⁻¹) • q) ((‖k‖⁻¹) • k)

/-- Softmax weight induced by `cosLogit` over `K` keys. -/
noncomputable def cosAttnWeight {K : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (q : E) (keys : Fin K → E) (i : Fin K) : ℝ :=
  Real.exp (cosLogit γ q (keys i)) / ∑ j : Fin K, Real.exp (cosLogit γ q (keys j))

/-- **A17 Theorem 2 (Hilbert-Space `Cosine`/`QK-Norm` Attention Scale Invariance & Softmax Sandwich)**:
Over ANY real inner-product space `E` and inverse temperature `γ > 0`:
1. Bilateral positive-scale invariance: `cosLogit γ (a • q) (b • k) = cosLogit γ q k` (`a, b > 0`);
2. Exact Cauchy–Schwarz hard cap: `q ≠ 0 → k ≠ 0 → |cosLogit γ q k| ≤ γ`;
3. Two-sided softmax attention weight sandwich for ANY `K ≥ 1` nonzero keys `keys : Fin K → E`:
   `1 / (1 + (K - 1) * exp(2 * γ)) ≤ cosAttnWeight γ q keys i ≤ exp(2 * γ) / (exp(2 * γ) + K - 1)`! -/
theorem cosine_qknorm_attention_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) :
    (∀ (q k : E) (a b : ℝ), 0 < a → 0 < b →
      cosLogit γ (a • q) (b • k) = cosLogit γ q k) ∧
    (∀ (q k : E), q ≠ 0 → k ≠ 0 → |cosLogit γ q k| ≤ γ) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (q : E) (keys : Fin K → E) (i : Fin K),
      q ≠ 0 → (∀ j, keys j ≠ 0) →
      1 / (1 + ((K : ℝ) - 1) * Real.exp (2 * γ)) ≤ cosAttnWeight γ q keys i ∧
      cosAttnWeight γ q keys i ≤ Real.exp (2 * γ) / (Real.exp (2 * γ) + ((K : ℝ) - 1))) := by
  have hcap : ∀ (q k : E), q ≠ 0 → k ≠ 0 → |cosLogit γ q k| ≤ γ := by
    intro q k hq hk
    have hq_norm : ‖(‖q‖⁻¹) • q‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hq)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hq).ne']
    have hk_norm : ‖(‖k‖⁻¹) • k‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hk)),
        inv_mul_cancel₀ (norm_pos_iff.mpr hk).ne']
    unfold cosLogit
    rw [abs_mul, abs_of_pos hγ]
    have hcs := abs_real_inner_le_norm ((‖q‖⁻¹) • q) ((‖k‖⁻¹) • k)
    rw [hq_norm, hk_norm, mul_one] at hcs
    nlinarith
  refine ⟨?_, hcap, ?_⟩
  · intro q k a b ha hb
    unfold cosLogit
    have hnq : ‖a • q‖⁻¹ • (a • q) = ‖q‖⁻¹ • q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, mul_inv]
      congr 1; field_simp [ha.ne']
    have hnk : ‖b • k‖⁻¹ • (b • k) = ‖k‖⁻¹ • k := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, smul_smul, mul_inv]
      congr 1; field_simp [hb.ne']
    rw [hnq, hnk]
  · intro K hK q keys i hq hkeys
    have hnum_pos : 0 < Real.exp (cosLogit γ q (keys i)) := Real.exp_pos _
    have hden_pos : 0 < ∑ j : Fin K, Real.exp (cosLogit γ q (keys j)) :=
      lt_of_lt_of_le hnum_pos
        (Finset.single_le_sum (f := fun j => Real.exp (cosLogit γ q (keys j)))
          (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ i))
    have hinv_eq : (cosAttnWeight γ q keys i)⁻¹ =
        1 + ∑ j ∈ Finset.univ.erase i,
          Real.exp (cosLogit γ q (keys j) - cosLogit γ q (keys i)) := by
      unfold cosAttnWeight
      rw [inv_div, Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        div_self hnum_pos.ne']
      congr 1
      refine Finset.sum_congr rfl fun j _ => (Real.exp_sub _ _).symm
    have hcard : ((Finset.univ.erase i).card : ℝ) = (K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hK, Nat.cast_one]
    have hzi := abs_le.mp (hcap q (keys i) hq (hkeys i))
    have hsum_hi : ∑ j ∈ Finset.univ.erase i,
        Real.exp (cosLogit γ q (keys j) - cosLogit γ q (keys i)) ≤
        ((K : ℝ) - 1) * Real.exp (2 * γ) := by
      calc ∑ j ∈ Finset.univ.erase i,
            Real.exp (cosLogit γ q (keys j) - cosLogit γ q (keys i))
          ≤ ∑ _j ∈ Finset.univ.erase i, Real.exp (2 * γ) := by
              refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
              linarith [(abs_le.mp (hcap q (keys j) hq (hkeys j))).2, hzi.1]
        _ = ((Finset.univ.erase i).card : ℝ) * Real.exp (2 * γ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) - 1) * Real.exp (2 * γ) := by rw [hcard]
    have hsum_lo : ((K : ℝ) - 1) * Real.exp (-(2 * γ)) ≤
        ∑ j ∈ Finset.univ.erase i,
          Real.exp (cosLogit γ q (keys j) - cosLogit γ q (keys i)) := by
      calc ((K : ℝ) - 1) * Real.exp (-(2 * γ))
          = ((Finset.univ.erase i).card : ℝ) * Real.exp (-(2 * γ)) := by rw [hcard]
        _ = ∑ _j ∈ Finset.univ.erase i, Real.exp (-(2 * γ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase i,
              Real.exp (cosLogit γ q (keys j) - cosLogit γ q (keys i)) := by
              refine Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr ?_
              linarith [(abs_le.mp (hcap q (keys j) hq (hkeys j))).1, hzi.2]
    have hp_pos : 0 < cosAttnWeight γ q keys i := div_pos hnum_pos hden_pos
    have hKm1 : 0 ≤ (K : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    have hlo_den_pos : 0 < 1 + ((K : ℝ) - 1) * Real.exp (2 * γ) := by
      linarith [mul_nonneg hKm1 (Real.exp_pos (2 * γ)).le]
    have hhi_den_pos : 0 < 1 + ((K : ℝ) - 1) * Real.exp (-(2 * γ)) := by
      linarith [mul_nonneg hKm1 (Real.exp_pos (-(2 * γ))).le]
    refine ⟨?_, ?_⟩
    · have hinv_le : (cosAttnWeight γ q keys i)⁻¹ ≤ 1 + ((K : ℝ) - 1) * Real.exp (2 * γ) := by
        linarith
      have h := one_div_le_one_div_of_le (inv_pos.mpr hp_pos) hinv_le
      simpa using h
    · have hinv_ge : 1 + ((K : ℝ) - 1) * Real.exp (-(2 * γ)) ≤ (cosAttnWeight γ q keys i)⁻¹ := by
        linarith
      have h := one_div_le_one_div_of_le hhi_den_pos hinv_ge
      have hrew : 1 / (1 + ((K : ℝ) - 1) * Real.exp (-(2 * γ))) =
          Real.exp (2 * γ) / (Real.exp (2 * γ) + ((K : ℝ) - 1)) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos (2 * γ)).ne']
      have hlhs : 1 / (cosAttnWeight γ q keys i)⁻¹ = cosAttnWeight γ q keys i := by
        rw [one_div, inv_inv]
      linarith

end CosineAttention

/-! ### 3. `Depthwise-Separable` / `Conv1D` Exact FLOP Ratio (`A07 × A12 × A15`) -/

section DepthwiseSeparable

/-- FLOP/parameter ratio of depthwise-separable Conv1D vs. dense Conv1D. -/
noncomputable def dsRatio (cIn cOut k : ℝ) : ℝ :=
  (cIn * k + cIn * cOut) / (cIn * cOut * k)

/-- **A17 Theorem 3 (`Depthwise-Separable` / `Conv1D` Exact FLOP Ratio & Savings Criterion)**:
For ANY `cIn, cOut, k > 0`:
1. Exact formula: `dsRatio cIn cOut k = 1 / cOut + 1 / k` (independent of `cIn`!);
2. Exact strict-savings criterion: `dsRatio cIn cOut k < 1 ↔ cOut + k < cOut * k`;
3. Guaranteed savings whenever `2 ≤ cOut ∧ 3 ≤ k` (or `3 ≤ cOut ∧ 2 ≤ k`). -/
theorem depthwise_separable_conv_ratio {cIn cOut k : ℝ}
    (hIn : 0 < cIn) (hOut : 0 < cOut) (hk : 0 < k) :
    dsRatio cIn cOut k = 1 / cOut + 1 / k ∧
    (dsRatio cIn cOut k < 1 ↔ cOut + k < cOut * k) ∧
    ((2 ≤ cOut ∧ 3 ≤ k) ∨ (3 ≤ cOut ∧ 2 ≤ k) → dsRatio cIn cOut k < 1) := by
  have heq : dsRatio cIn cOut k = 1 / cOut + 1 / k := by
    unfold dsRatio; field_simp [hIn.ne', hOut.ne', hk.ne']
  have hiff : dsRatio cIn cOut k < 1 ↔ cOut + k < cOut * k := by
    rw [heq, div_add_div _ _ hOut.ne' hk.ne', div_lt_one (mul_pos hOut hk)]
    constructor <;> intro h <;> linarith
  refine ⟨heq, hiff, ?_⟩
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [hiff] <;> nlinarith

end DepthwiseSeparable

/-! ### 4. Concrete Quantitative Witnesses (`res_cosattn_dws_a17_witness`) -/

section Witnesses

/-- **A17 Theorem 4 (Concrete Quantitative Witnesses — 100th Lean File!)**:
1. Residual chain `L = 10, c = 1, M = 2`: `1/L`-scaled bound `exp 2 < 59049 = (1 + 2)^10`;
2. `Cosine` attention on `ℝ²` (`γ = 1, K = 4, q = (3, 4), k₀ = (6, 8)`): exact `cosLogit = 1`,
   bilateral invariance at `(a = 5, b = 7)`, and softmax cap `≤ e² / (e² + 3)`;
3. `Mamba`-style short `Conv1D` (`cIn = 16, cOut = 64, k = 4`): exact ratio `17 / 64 < 1`. -/
theorem res_cosattn_dws_a17_witness :
    (∏ _k ∈ Finset.range 10, (1 + (1 / 10 : ℝ) * 2) ≤ Real.exp 2 ∧
     Real.exp 2 < (1 + (2 : ℝ)) ^ 10) ∧
    (let q : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let k₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![6, 8]
     cosLogit 1 q k₀ = 1 ∧
     cosLogit 1 ((5 : ℝ) • q) ((7 : ℝ) • k₀) = 1 ∧
     ∀ keys : Fin 4 → EuclideanSpace ℝ (Fin 2), (∀ j, keys j ≠ 0) →
       cosAttnWeight 1 q keys 0 ≤ Real.exp 2 / (Real.exp 2 + 3)) ∧
    (dsRatio 16 64 4 = 17 / 64 ∧ dsRatio 16 64 4 < 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have hprod : ∏ _k ∈ Finset.range 10, (1 + (1 / 10 : ℝ) * 2) ≤ Real.exp 2 := by
      have h1 : ∏ _k ∈ Finset.range 10, (1 + (1 / 10 : ℝ) * 2) ≤
          ∏ _k ∈ Finset.range 10, Real.exp ((1 / 10 : ℝ) * 2) :=
        Finset.prod_le_prod (fun _ _ => by norm_num) (fun _ _ => by linarith [Real.add_one_le_exp ((1 / 10 : ℝ) * 2)])
      rw [← Real.exp_sum] at h1
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h1
    have hlt : Real.exp 2 < (1 + (2 : ℝ)) ^ 10 := by
      have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he2]; nlinarith [Real.exp_pos 1]
    exact ⟨hprod, hlt⟩
  · intro q k₀
    have hq_norm : ‖q‖ = 5 := by
      have hsq : ‖q‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [q, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg q]
    have hk_norm : ‖k₀‖ = 10 := by
      have hsq : ‖k₀‖ ^ 2 = 100 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [k₀, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg k₀]
    have hq_ne : q ≠ 0 := by intro h; rw [h, norm_zero] at hq_norm; norm_num at hq_norm
    have hcos : cosLogit 1 q k₀ = 1 := by
      unfold cosLogit
      rw [one_mul, hq_norm, hk_norm, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [q, k₀]; norm_num
    have hC := cosine_qknorm_attention_bounds (E := EuclideanSpace ℝ (Fin 2)) (γ := 1) (by norm_num)
    refine ⟨hcos, by rw [hC.1 q k₀ 5 7 (by norm_num) (by norm_num), hcos], ?_⟩
    intro keys hkeys
    have hb := (hC.2.2 (K := 4) (by norm_num) q keys 0 hq_ne hkeys).2
    norm_num at hb ⊢; exact hb
  · have hds := depthwise_separable_conv_ratio (cIn := 16) (cOut := 64) (k := 4)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by rw [hds.1]; norm_num, by rw [hds.1]; norm_num⟩

end Witnesses

end TheoryLab.NNSubRiemannian
