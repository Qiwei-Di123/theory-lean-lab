import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A04CrossEntropyGeometry
import TheoryLab.NNSubRiemannian.A07GatedCausalMoE
import TheoryLab.NNSubRiemannian.A09GQARankAndPreDyTComp

/-!
# A12 (`A01 × A04 × A05 × A07 × A09 × M12` | Deepens `A-2`, `A-5`, `M-4`):
# `ALiBi` Exponential Decay, Weight-Tied Embedding/LM-Head Gradient Coupling & `KV`-Cache Arithmetic Intensity

Synthesizes three core modern LLM architecture laws wired directly into `A04`, `A07`, and `A09`:

1. **`ALiBi` (Press et al. 2022) Linear-Distance-Bias Decay & Head-Slope Hierarchy
   (`alibi_causal_decay_and_slope_hierarchy`)**:
   - Defines `alibiLogits S m i j = S i j - m * (i - j)` and geometric slopes
     `alibiSlope H h = 2 ^ (-(8 * h / H))`.
   - Reusing `A07.causalWeight`, proves that for `m > 0`, `j ≤ i`, and bounded scores
     `∀ k ≤ i, |S i k| ≤ B`:
     - exact two-sided relative-weight sandwich
       `exp(-2B - m(i-j)) ≤ p_{i,j} / p_{i,i} ≤ exp(2B - m(i-j))` (exact equality at `B = 0`);
     - absolute causal weight cap `p_{i,j} ≤ exp(2B - m(i-j))`;
     - geometric tail bound over all tokens at distance `≥ W`:
       `∑_{j ≤ i, i - j ≥ W} p_{i,j} ≤ exp(2B - mW) / (1 - exp(-m))`;
     - strict monotonicity in slope `m₁ < m₂ → p(m₂)_{i,j}/p(m₂)_{i,i} < p(m₁)_{i,j}/p(m₁)_{i,i}`
       for every `j < i`;
     - exact geometric head-slope hierarchy `alibiSlope H (h+1) / alibiSlope H h = 2^{-8/H} < 1`,
       `alibiSlope H 0 = 1`, `alibiSlope H H = 1/256`.

2. **Weight-Tied Embedding / LM-Head Gradient Coupling & `2×` Parameter Reduction
   (`diagonal_chain_rule_hasGradientAt`, `weight_tied_transformer_grad_and_savings`)**:
   - General diagonal chain rule on any complete real inner product space `E`: for any
     (possibly non-separable) objective `L : E × E → ℝ` whose Fréchet derivative at `(W, W)` is
     `(h₁, h₂) ↦ ⟪g_in, h₁⟫ + ⟪g_out, h₂⟫`, the tied objective `W ↦ L (W, W)` has exact gradient
     `g_in + g_out`.
   - Concrete non-separable Transformer specialization reusing `A04.crossEntropy_deriv_and_hessian`:
     `L_untied(W_in, W_out) = CE(y, W_out (body (row W_in x_t)))` for arbitrary `V, d : ℕ`,
     arbitrary `DifferentiableAt`/Fréchet-differentiable `body : ℝ^d → ℝ^d`, and arbitrary target `y`.
     Proves exact tied gradient `(g_in + g_out)_{v,j} = (if v = x_t then a_j else 0) + δ_v h_j`,
     showing row-`x_t` coupled superposition vs. pure LM-head updates on `v ≠ x_t`, and exact `2×`
     parameter reduction `2 V d / (V d) = 2` (`V, d > 0`).

3. **Decode `KV`-Cache Bandwidth vs. Prefill Arithmetic Intensity (`kv_cache_arithmetic_intensity`)**:
   - Reuses `A09.kvCacheElems` inside the KV-cache-only roofline model (explicitly neglecting
     projection weights, activations, and softmax HBM traffic).
   - Counts `attnFlops B H Q T d_h = 4 B H Q T d_h` (`QKᵀ` + `PV`, 2 FLOPs/MAC) and exact causal
     prefill sum `∑_{q=0}^{T-1} 4 B H (q+1) d_h = 2 B H T (T+1) d_h`.
   - Proves for all `B, H, G, T, d_h, b > 0`:
     - self-inclusive decode (`Q = 1`, attending over `T+1` tokens, read `T` + write `1` KV):
       `AI = (2 / b) * (H / G)` (independent of `B, T, d_h`);
     - past-only decode (`Q = 1`, `T` past-token MACs, read `T` + write `1` KV):
       `AI = (T / (T + 1)) * (2 / b) * (H / G)`;
     - full prefill (`Q = T`): `AI = T * ((2 / b) * (H / G))`;
     - causal prefill: `AI = ((T + 1) / 2) * ((2 / b) * (H / G))` (strictly `> decode` for `T ≥ 2`);
     - **exact `H / G` GQA uplift over MHA (`G = H`)** across all four regimes!

4. **Concrete Quantitative Witnesses (`alibi_weight_tie_kv_a12_witness`)**:
   - `ALiBi`: `T = 5, S = 0, m = 1/2, i = 4, j = 0 → p_{4,0} / p_{4,4} = exp(-2)`, and `H = 8`
     slopes `m_1 = 2^{-1} = 1/2`, `m_8 = 1/256`, consecutive ratio `1/2`.
   - Weight-tied `V = 2, d = 2, W = I₂, x_t = 0, body = id, y = e_1`: exact row-`0` coupled gradient
     `(g_tied)_{0,0} = 2e/(e+1)`, `(g_tied)_{0,1} = -e/(e+1)`, pure LM-head `(g_tied)_{1,0} = -e/(e+1)`,
     and parameter savings `8` vs `4` (`2×`).
   - Llama-3 `H = 32, G = 8, b = 2` (BF16): self-inclusive decode AI `4` vs. MHA `1` (`4×`),
     causal prefill at `T = 1023` AI `2048` (`512×` decode).
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `ALiBi` Linear Distance Bias & Geometric Head-Slope Hierarchy (`A01 × A05 × A07`) -/

section ALiBi

/-- Causal logits with `ALiBi` linear distance penalty `S_{i,j} - m (i - j)`. -/
def alibiLogits {T : ℕ} (S : Matrix (Fin T) (Fin T) ℝ) (m : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i j => S i j - m * ((i.val : ℝ) - (j.val : ℝ))

/-- Press et al. (2022) geometric `ALiBi` head slope `m_h = 2^{-8 h / H}`. -/
noncomputable def alibiSlope (H h : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(8 * (h : ℝ) / (H : ℝ)))

/-- **A12 Theorem 1 (`ALiBi` Exponential Decay, Geometric Tail & Slope Hierarchy)**:
Reusing `A07.causalWeight`:
1. Exact two-sided relative-weight sandwich for `j ≤ i` and `∀ k ≤ i, |S i k| ≤ B`:
   `exp(-2B - m(i-j)) ≤ p_{i,j} / p_{i,i} ≤ exp(2B - m(i-j))` (with exact equality at `S = 0`);
2. Individual causal weight cap `p_{i,j} ≤ exp(2B - m(i-j))`;
3. Geometric tail bound for `m > 0` and any distance window `W : ℕ`:
   `∑_{j ≤ i, W ≤ i - j} p_{i,j} ≤ exp(2B - mW) / (1 - exp(-m))`;
4. Strict decay monotonicity in slope: for `j < i` and `m₁ < m₂`,
   `p(m₂)_{i,j} / p(m₂)_{i,i} < p(m₁)_{i,j} / p(m₁)_{i,i}`;
5. Exact geometric head-slope hierarchy for `H > 0`: positivity, exact ratio `2^{-8/H}`,
   strict decrease `m_{h+1} < m_h`, `m_0 = 1`, and `m_H = 1/256`. -/
theorem alibi_causal_decay_and_slope_hierarchy {T : ℕ}
    (S : Matrix (Fin T) (Fin T) ℝ) {m B : ℝ} (hm : 0 < m)
    (i : Fin T) (hB : ∀ k : Fin T, k ≤ i → |S i k| ≤ B) :
    (∀ j : Fin T, j ≤ i →
      0 < causalWeight (alibiLogits S m) i i ∧
      Real.exp (-2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ≤
        causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ∧
      causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ∧
      causalWeight (alibiLogits S m) i j ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ j : Fin T, j ≤ i →
      causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i j /
        causalWeight (alibiLogits (0 : Matrix (Fin T) (Fin T) ℝ) m) i i =
          Real.exp (-m * ((i.val : ℝ) - (j.val : ℝ)))) ∧
    (∀ W : ℕ,
      ∑ j ∈ Finset.univ.filter (fun j : Fin T => j ≤ i ∧ W ≤ i.val - j.val),
        causalWeight (alibiLogits S m) i j ≤
          Real.exp (2 * B - m * (W : ℝ)) / (1 - Real.exp (-m))) ∧
    (∀ (j : Fin T) (m₁ m₂ : ℝ), j < i → m₁ < m₂ →
      causalWeight (alibiLogits S m₂) i j / causalWeight (alibiLogits S m₂) i i <
        causalWeight (alibiLogits S m₁) i j / causalWeight (alibiLogits S m₁) i i) ∧
    (∀ (H : ℕ), 0 < H →
      alibiSlope H 0 = 1 ∧
      alibiSlope H H = 1 / 256 ∧
      ∀ h : ℕ,
        0 < alibiSlope H h ∧
        alibiSlope H (h + 1) / alibiSlope H h = (2 : ℝ) ^ (-(8 / (H : ℝ))) ∧
        alibiSlope H (h + 1) < alibiSlope H h) := by
  have hratio_eq : ∀ (S' : Matrix (Fin T) (Fin T) ℝ) (m' : ℝ) (j : Fin T), j ≤ i →
      0 < causalWeight (alibiLogits S' m') i i ∧
      causalWeight (alibiLogits S' m') i j / causalWeight (alibiLogits S' m') i i =
        Real.exp ((S' i j - S' i i) - m' * ((i.val : ℝ) - (j.val : ℝ))) := by
    intro S' m' j hji
    have hden_pos : 0 < ∑ k ∈ Finset.Iic i, Real.exp (alibiLogits S' m' i k) :=
      lt_of_lt_of_le (Real.exp_pos _)
        (Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) (Finset.mem_Iic.mpr le_rfl))
    have hpii : causalWeight (alibiLogits S' m') i i =
        Real.exp (alibiLogits S' m' i i) /
          ∑ k ∈ Finset.Iic i, Real.exp (alibiLogits S' m' i k) := by
      simp [causalWeight]
    have hpij : causalWeight (alibiLogits S' m') i j =
        Real.exp (alibiLogits S' m' i j) /
          ∑ k ∈ Finset.Iic i, Real.exp (alibiLogits S' m' i k) := by
      simp [causalWeight, hji]
    refine ⟨?_, ?_⟩
    · rw [hpii]; exact div_pos (Real.exp_pos _) hden_pos
    · rw [hpij, hpii, div_div_div_cancel_right₀ hden_pos.ne', ← Real.exp_sub]
      congr 1
      simp only [alibiLogits]
      ring
  have hpii_le_one : causalWeight (alibiLogits S m) i i ≤ 1 := by
    have hprops := causalSoftmaxAttn_props (alibiLogits S m) (alibiLogits S m)
      (0 : Matrix (Fin T) (Fin 1) ℝ) (0 : Matrix (Fin T) (Fin 1) ℝ)
    calc causalWeight (alibiLogits S m) i i
        ≤ ∑ j : Fin T, causalWeight (alibiLogits S m) i j :=
          Finset.single_le_sum (fun j _ => hprops.1 i j) (Finset.mem_univ i)
      _ = 1 := hprops.2.1 i
  have hpointwise : ∀ j : Fin T, j ≤ i →
      0 < causalWeight (alibiLogits S m) i i ∧
      Real.exp (-2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ≤
        causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ∧
      causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ∧
      causalWeight (alibiLogits S m) i j ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) := by
    intro j hji
    obtain ⟨hpos, heq⟩ := hratio_eq S m j hji
    have hjB := abs_le.mp (hB j hji)
    have hiB := abs_le.mp (hB i le_rfl)
    have hlo : Real.exp (-2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) ≤
        causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i := by
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    have hhi : causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) := by
      rw [heq]; exact Real.exp_le_exp.mpr (by linarith)
    have hcap : causalWeight (alibiLogits S m) i j ≤
        Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) := by
      have h1 : causalWeight (alibiLogits S m) i j =
          (causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i) *
            causalWeight (alibiLogits S m) i i := (div_mul_cancel₀ _ hpos.ne').symm
      rw [h1]
      calc (causalWeight (alibiLogits S m) i j / causalWeight (alibiLogits S m) i i) *
              causalWeight (alibiLogits S m) i i
          ≤ Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) * 1 :=
            mul_le_mul hhi hpii_le_one hpos.le (Real.exp_pos _).le
        _ = Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) := mul_one _
    exact ⟨hpos, hlo, hhi, hcap⟩
  refine ⟨hpointwise, ?_, ?_, ?_, ?_⟩
  · intro j hji
    have heq := (hratio_eq 0 m j hji).2
    simpa using heq
  · intro W
    set r : ℝ := Real.exp (-m)
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1r_pos : 0 < 1 - r := by linarith
    set tail := Finset.univ.filter (fun j : Fin T => j ≤ i ∧ W ≤ i.val - j.val)
    have hstep1 : ∑ j ∈ tail, causalWeight (alibiLogits S m) i j ≤
        ∑ j ∈ tail, Real.exp (2 * B - m * (W : ℝ)) * r ^ ((i.val - j.val) - W) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have hji : j ≤ i := hj'.1
      have hWj : W ≤ i.val - j.val := hj'.2
      have hcap := (hpointwise j hji).2.2.2
      have hcast_eq : (i.val : ℝ) - (j.val : ℝ) = (W : ℝ) + (((i.val - j.val) - W : ℕ) : ℝ) := by
        have hle_val : j.val ≤ i.val := hji
        rw [Nat.cast_sub hWj, Nat.cast_sub hle_val]
        ring
      have hpow : Real.exp (2 * B - m * ((i.val : ℝ) - (j.val : ℝ))) =
          Real.exp (2 * B - m * (W : ℝ)) * r ^ ((i.val - j.val) - W) := by
        rw [hcast_eq, show r ^ ((i.val - j.val) - W) =
            Real.exp ((((i.val - j.val) - W : ℕ) : ℝ) * (-m)) by
          rw [← Real.exp_nat_mul]]
        rw [← Real.exp_add]
        congr 1; ring
      exact hpow ▸ hcap
    let emb : Fin T → ℕ := fun j => (i.val - j.val) - W
    have hinj : Set.InjOn emb tail := by
      intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
      have hle1 : j₁.val ≤ i.val := h1.1
      have hle2 : j₂.val ≤ i.val := h2.1
      ext
      dsimp only [emb] at heq
      omega
    have himg_sub : tail.image emb ⊆ Finset.range (i.val + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      dsimp only [emb]
      omega
    have hstep2 : ∑ j ∈ tail, r ^ emb j ≤ ∑ k ∈ Finset.range (i.val + 1), r ^ k := by
      rw [← Finset.sum_image (f := fun k => r ^ k) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => pow_nonneg hr_pos.le _)
    have hgeom : ∑ k ∈ Finset.range (i.val + 1), r ^ k ≤ 1 / (1 - r) := by
      rw [geom_sum_eq hr_lt.ne]
      have hneg : r ^ (i.val + 1) - 1 = -(1 - r ^ (i.val + 1)) := by ring
      have hden_neg : r - 1 = -(1 - r) := by ring
      rw [hneg, hden_neg, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le (i.val + 1)]) h1r_pos.le
    calc ∑ j ∈ tail, causalWeight (alibiLogits S m) i j
        ≤ ∑ j ∈ tail, Real.exp (2 * B - m * (W : ℝ)) * r ^ emb j := hstep1
      _ = Real.exp (2 * B - m * (W : ℝ)) * ∑ j ∈ tail, r ^ emb j := by
          rw [← Finset.mul_sum]
      _ ≤ Real.exp (2 * B - m * (W : ℝ)) * ∑ k ∈ Finset.range (i.val + 1), r ^ k :=
          mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
      _ ≤ Real.exp (2 * B - m * (W : ℝ)) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = Real.exp (2 * B - m * (W : ℝ)) / (1 - r) := by ring
  · intro j m₁ m₂ hji hm12
    have h1 := (hratio_eq S m₁ j hji.le).2
    have h2 := (hratio_eq S m₂ j hji.le).2
    rw [h1, h2]
    have hΔ : (0 : ℝ) < (i.val : ℝ) - (j.val : ℝ) := by
      have : (j.val : ℝ) < (i.val : ℝ) := by exact_mod_cast hji
      linarith
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · intro H hH
    have hHpos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hHne : (H : ℝ) ≠ 0 := hHpos.ne'
    refine ⟨?_, ?_, ?_⟩
    · simp [alibiSlope]
    · unfold alibiSlope
      rw [show -(8 * (H : ℝ) / (H : ℝ)) = (-8 : ℝ) by field_simp [hHne]]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · intro h
      have hp : 0 < alibiSlope H h := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
      have hrat : alibiSlope H (h + 1) / alibiSlope H h = (2 : ℝ) ^ (-(8 / (H : ℝ))) := by
        unfold alibiSlope
        rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1
        push_cast
        field_simp [hHne]
        ring
      have hrat_lt : (2 : ℝ) ^ (-(8 / (H : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
          (neg_lt_zero.mpr (div_pos (by norm_num) hHpos))
      refine ⟨hp, hrat, ?_⟩
      exact (div_lt_one hp).mp (hrat ▸ hrat_lt)

end ALiBi

/-! ### 2. Weight-Tied Embedding / LM-Head Gradient Coupling & `2×` Parameter Reduction (`A04 × M01`) -/

section WeightTying

/-- Untied input-embedding + LM-head parameter count `2 V d`. -/
def untiedEmbedParams (V d : ℕ) : ℕ := 2 * V * d

/-- Weight-tied input-embedding / LM-head parameter count `V d`. -/
def tiedEmbedParams (V d : ℕ) : ℕ := V * d

/-- **A12 Theorem 2a (General Non-Separable Diagonal Chain Rule)**:
On any complete real inner product space `E`, if a (possibly non-separable) objective
`L : E × E → ℝ` has Fréchet derivative `(h₁, h₂) ↦ ⟪g_in, h₁⟫ + ⟪g_out, h₂⟫` at `(W, W)`,
then the weight-tied objective `W ↦ L (W, W)` has exact gradient `g_in + g_out`. -/
theorem diagonal_chain_rule_hasGradientAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E × E → ℝ) (W g_in g_out : E)
    (hL : HasFDerivAt L
      ((innerSL ℝ g_in).comp (ContinuousLinearMap.fst ℝ E E) +
        (innerSL ℝ g_out).comp (ContinuousLinearMap.snd ℝ E E)) (W, W)) :
    HasGradientAt (fun W' : E => L (W', W')) (g_in + g_out) W ∧
    gradient (fun W' : E => L (W', W')) W = g_in + g_out := by
  have hdiag : HasFDerivAt (fun W' : E => (W', W'))
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)) W :=
    (hasFDerivAt_id W).prodMk (hasFDerivAt_id W)
  have hcomp := HasFDerivAt.comp (g := L) (f := fun W' : E => (W', W')) W hL hdiag
  have hdual : HasFDerivAt (fun W' : E => L (W', W'))
      (InnerProductSpace.toDual ℝ E (g_in + g_out)) W := by
    refine hcomp.congr_fderiv ?_
    ext h
    simp [InnerProductSpace.toDual_apply_apply]
  have hgrad := hasGradientAt_iff_hasFDerivAt.mpr hdual
  exact ⟨hgrad, hgrad.gradient⟩

/-- Embedding lookup row map `W ↦ row_{x_t}(W) ∈ ℝ^d` as a continuous linear map. -/
noncomputable def embedRowCLM {V d : ℕ} (x_t : Fin V) :
    EuclideanSpace ℝ (Fin V × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => WithLp.toLp 2 (fun j => W (x_t, j))
      map_add' := fun _ _ => by ext j; simp
      map_smul' := fun _ _ => by ext j; simp }

/-- LM-head matrix-vector product `lmHead W h = W h ∈ ℝ^V` as a continuous bilinear map. -/
noncomputable def lmHeadBilin {V d : ℕ} :
    EuclideanSpace ℝ (Fin V × Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W =>
        LinearMap.toContinuousLinearMap
          { toFun := fun h => WithLp.toLp 2 (fun v => ∑ j : Fin d, W (v, j) * h j)
            map_add' := fun h₁ h₂ => by
              ext v; simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c h => by
              ext v; simp [Finset.mul_sum]; congr 1; ext j; ring }
      map_add' := fun W₁ W₂ => by
        ext h v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c W => by
        ext h v; simp [Finset.mul_sum]; congr 1; ext j; ring }

/-- **A12 Theorem 2b (Weight-Tied Embedding / LM-Head Coupled Gradient & `2×` Savings)**:
Reusing `A04.crossEntropy_deriv_and_hessian`, for the **non-separable** Transformer objective
`L_untied(W_in, W_out) = CE(y, W_out (body (row_{x_t} W_in)))` with arbitrary `V, d : ℕ`,
arbitrary `body` satisfying `HasFDerivAt body B (embedRowCLM x_t W)`, and arbitrary `y, W`:
1. Exact tied gradient `g_tied = g_in + g_out`, where `g_out = δ ⊗ h` and `g_in = e_{x_t} ⊗ a`
   (`δ = softmax(W h) - y`, `b = Wᵀ δ`, `a = B† b`);
2. Row-`x_t` coupled superposition: `g_tied (x_t, j) = a j + δ x_t * h j`, whereas every
   non-input row `v ≠ x_t` receives pure LM-head gradient `g_tied (v, j) = δ v * h j`;
3. Exact `2×` parameter reduction: `untiedEmbedParams V d = 2 * tiedEmbedParams V d`,
   and for `0 < V, 0 < d`, `(untiedEmbedParams V d : ℝ) / (tiedEmbedParams V d : ℝ) = 2`
   with `tiedEmbedParams V d < untiedEmbedParams V d`. -/
theorem weight_tied_transformer_grad_and_savings {V d : ℕ} (hV : 0 < V)
    (y : EuclideanSpace ℝ (Fin V))
    (W : EuclideanSpace ℝ (Fin V × Fin d))
    (x_t : Fin V)
    (body : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hbody : HasFDerivAt body B (embedRowCLM x_t W)) :
    let h := body (embedRowCLM x_t W)
    let δ := softmaxEucl (lmHeadBilin W h) - y
    let b : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => ∑ v : Fin V, W (v, j) * δ v)
    let a : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun j => inner ℝ b (B (stdE j)))
    let g_in : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => if p.1 = x_t then a p.2 else 0)
    let g_out : EuclideanSpace ℝ (Fin V × Fin d) :=
      WithLp.toLp 2 (fun p => δ p.1 * h p.2)
    let L_untied : EuclideanSpace ℝ (Fin V × Fin d) × EuclideanSpace ℝ (Fin V × Fin d) → ℝ :=
      fun pair => crossEntropy y (lmHeadBilin pair.2 (body (embedRowCLM x_t pair.1)))
    HasGradientAt (fun W' => L_untied (W', W')) (g_in + g_out) W ∧
    gradient (fun W' => L_untied (W', W')) W = g_in + g_out ∧
    (∀ j : Fin d, (g_in + g_out) (x_t, j) = a j + δ x_t * h j) ∧
    (∀ v : Fin V, v ≠ x_t → ∀ j : Fin d, (g_in + g_out) (v, j) = δ v * h j) ∧
    untiedEmbedParams V d = 2 * tiedEmbedParams V d ∧
    (0 < d → (untiedEmbedParams V d : ℝ) / (tiedEmbedParams V d : ℝ) = 2 ∧
      tiedEmbedParams V d < untiedEmbedParams V d) := by
  intro h δ b a g_in g_out L_untied
  have hrow_fd : HasFDerivAt (fun pair : EuclideanSpace ℝ (Fin V × Fin d) ×
      EuclideanSpace ℝ (Fin V × Fin d) => embedRowCLM x_t pair.1)
      ((embedRowCLM x_t).comp (ContinuousLinearMap.fst ℝ _ _)) (W, W) :=
    (embedRowCLM x_t).hasFDerivAt.comp (W, W)
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin V × Fin d))
        (EuclideanSpace ℝ (Fin V × Fin d))).hasFDerivAt
  have hbody_fd := hbody.comp (W, W) hrow_fd
  have hWout_fd : HasFDerivAt (fun pair : EuclideanSpace ℝ (Fin V × Fin d) ×
      EuclideanSpace ℝ (Fin V × Fin d) => pair.2)
      (ContinuousLinearMap.snd ℝ _ _) (W, W) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin V × Fin d))
      (EuclideanSpace ℝ (Fin V × Fin d))).hasFDerivAt
  have hlogits_fd := (lmHeadBilin (V := V) (d := d)).isBoundedBilinearMap.hasFDerivAt (W, h)
  have hpair_fd : HasFDerivAt (fun pair : EuclideanSpace ℝ (Fin V × Fin d) ×
      EuclideanSpace ℝ (Fin V × Fin d) => (pair.2, body (embedRowCLM x_t pair.1)))
      ((ContinuousLinearMap.snd ℝ _ _).prod
        (B.comp ((embedRowCLM x_t).comp (ContinuousLinearMap.fst ℝ _ _)))) (W, W) :=
    hWout_fd.prodMk hbody_fd
  have hlin_logits_fd := hlogits_fd.comp (W, W) hpair_fd
  have hce_grad : HasFDerivAt (crossEntropy y) (InnerProductSpace.toDual ℝ _ δ) (lmHeadBilin W h) :=
    hasGradientAt_iff_hasFDerivAt.mp (crossEntropy_deriv_and_hessian hV y (lmHeadBilin W h)).2.1
  have hL_raw := hce_grad.comp (W, W) hlin_logits_fd
  have hL_clean : HasFDerivAt L_untied
      ((innerSL ℝ g_in).comp (ContinuousLinearMap.fst ℝ _ _) +
        (innerSL ℝ g_out).comp (ContinuousLinearMap.snd ℝ _ _)) (W, W) := by
    refine hL_raw.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨dW_in, dW_out⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.prod_apply, IsBoundedBilinearMap.deriv_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    change inner ℝ δ (lmHeadBilin W (B (embedRowCLM x_t dW_in)) + lmHeadBilin dW_out h) =
      inner ℝ g_in dW_in + inner ℝ g_out dW_out
    rw [inner_add_right]
    congr 1
    · -- Input embedding term: `⟪δ, W (B (row_{x_t} dW_in))⟫ = ⟪g_in, dW_in⟫`
      have hdecomp : embedRowCLM x_t dW_in = ∑ j : Fin d, dW_in (x_t, j) • stdE j := by
        exact (sum_smul_stdE (embedRowCLM x_t dW_in)).symm
      have hlhs1 : inner ℝ δ (lmHeadBilin W (B (embedRowCLM x_t dW_in))) =
          inner ℝ b (B (embedRowCLM x_t dW_in)) := by
        rw [PiLp.inner_apply, PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        change ∑ v : Fin V, (∑ j : Fin d, W (v, j) * B (embedRowCLM x_t dW_in) j) * δ v =
          ∑ j : Fin d, B (embedRowCLM x_t dW_in) j * (∑ v : Fin V, W (v, j) * δ v)
        calc ∑ v : Fin V, (∑ j : Fin d, W (v, j) * B (embedRowCLM x_t dW_in) j) * δ v
            = ∑ v : Fin V, ∑ j : Fin d, B (embedRowCLM x_t dW_in) j * (W (v, j) * δ v) := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin d, ∑ v : Fin V, B (embedRowCLM x_t dW_in) j * (W (v, j) * δ v) :=
              Finset.sum_comm
          _ = ∑ j : Fin d, B (embedRowCLM x_t dW_in) j * (∑ v : Fin V, W (v, j) * δ v) := by
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      rw [hlhs1, hdecomp, map_sum, inner_sum]
      simp only [map_smul, inner_smul_right]
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x_t]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g_in, a, if_true]
      · intro v _ hv
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [g_in, hv]
      · intro hx; exact absurd (Finset.mem_univ x_t) hx
    · -- Output LM-head term: `⟪δ, dW_out h⟫ = ⟪g_out, dW_out⟫`
      rw [PiLp.inner_apply, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      change (∑ j : Fin d, dW_out (v, j) * h j) * δ v =
        ∑ j : Fin d, dW_out (v, j) * (δ v * h j)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨hgrad, hgrad_eq⟩ := diagonal_chain_rule_hasGradientAt L_untied W g_in g_out hL_clean
  refine ⟨hgrad, hgrad_eq, ?_, ?_, ?_, ?_⟩
  · intro j; simp [g_in, g_out]
  · intro v hv j; simp [g_in, g_out, hv]
  · unfold untiedEmbedParams tiedEmbedParams; ring
  · intro hd
    have hV0 : (V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, ?_⟩
    · unfold untiedEmbedParams tiedEmbedParams
      push_cast; field_simp [hV0, hd0]
    · unfold untiedEmbedParams tiedEmbedParams
      have hpos : 0 < V * d := Nat.mul_pos hV hd
      rw [mul_assoc]; omega

end WeightTying

/-! ### 3. Decode `KV`-Cache Bandwidth vs. Prefill Arithmetic Intensity (`A09 × M12`) -/

section KVCacheAI

/-- Attention matmul FLOPs (`QKᵀ` + `PV`, 2 FLOPs per MAC) for batch `B`, `H` query heads,
query length `Q`, key/value length `T`, and head dimension `d_h`. -/
def attnFlops (B H Q T d_h : ℕ) : ℕ := 4 * B * H * Q * T * d_h

/-- Causal prefill attention FLOPs summed over query positions `q = 0, ..., T - 1`. -/
def causalPrefillAttnFlops (B H T d_h : ℕ) : ℕ := 2 * B * H * T * (T + 1) * d_h

/-- KV-cache bytes for `T` cached tokens across `nKV` heads at `b` bytes/element
(reusing `A09.kvCacheElems`). -/
def kvCacheBytes (B T nKV d_h b : ℕ) : ℕ := B * kvCacheElems T nKV d_h * b

/-- Decode KV traffic bytes: read `T` cached tokens + write `1` new token (`T + 1` total). -/
def kvDecodeBytes (B T nKV d_h b : ℕ) : ℕ := B * kvCacheElems (T + 1) nKV d_h * b

/-- **A12 Theorem 3 (Decode `KV`-Cache Bandwidth vs. Prefill Arithmetic Intensity — `A09 × M12`)**:
In the KV-cache-only roofline model (explicitly neglecting projection weights, activations, and
softmax HBM traffic), for all positive `B, H, G, T, d_h, b`:
1. Exact causal prefill FLOP sum: `∑_{q < T} 4 B H (q + 1) d_h = 2 B H T (T + 1) d_h`;
2. **Self-inclusive decode** (`Q = 1`, attending over `T + 1` tokens, read `T` + write `1` KV):
   `AI = (2 / b) * (H / G)` FLOPs/byte (independent of `B, T, d_h`);
3. **Past-only decode** (`Q = 1`, `T` past-token MACs, read `T` + write `1` KV):
   `AI = (T / (T + 1)) * (2 / b) * (H / G) < (2 / b) * (H / G)`;
4. **Full prefill (`Q = T`)**: `AI = T * ((2 / b) * (H / G))`;
5. **Causal prefill**: `AI = ((T + 1) / 2) * ((2 / b) * (H / G))` (strictly `> decode` for `T ≥ 2`);
6. **Exact `H / G` `GQA` uplift over `MHA` (`G = H`)** in ALL four regimes! -/
theorem kv_cache_arithmetic_intensity {B H G T d_h b : ℕ}
    (hB : 0 < B) (hH : 0 < H) (hG : 0 < G) (hT : 0 < T) (hd : 0 < d_h) (hb : 0 < b) :
    let aiBase : ℝ := (2 / (b : ℝ)) * ((H : ℝ) / (G : ℝ))
    let aiMHA : ℝ := 2 / (b : ℝ)
    (∑ q : Fin T, 4 * B * H * (q.val + 1) * d_h = causalPrefillAttnFlops B H T d_h) ∧
    ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) = aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) =
      ((T : ℝ) / ((T : ℝ) + 1)) * aiBase) ∧
    ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) < aiBase) ∧
    ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) = (T : ℝ) * aiBase) ∧
    ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) =
      (((T : ℝ) + 1) / 2) * aiBase) ∧
    (2 ≤ T → aiBase < (causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) ∧
    (((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ)) /
      ((attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ)) /
      ((causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ)) = (H : ℝ) / (G : ℝ)) ∧
    (aiBase / aiMHA = (H : ℝ) / (G : ℝ)) := by
  intro aiBase aiMHA
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG0 : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d_h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hT1_0 : ((T : ℝ) + 1) ≠ 0 := by positivity
  have hdec_self : (attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) = aiBase := by
    unfold attnFlops kvDecodeBytes kvCacheElems
    dsimp only [aiBase]; push_cast; field_simp [hB0, hG0, hd0, hb0, hT1_0]; ring
  have hdec_self_mha :
      (attnFlops B H 1 (T + 1) d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ) = aiMHA := by
    unfold attnFlops kvDecodeBytes kvCacheElems
    dsimp only [aiMHA]; push_cast; field_simp [hB0, hH0, hd0, hb0, hT1_0]; ring
  have hdec_past : (attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T G d_h b : ℝ) =
      ((T : ℝ) / ((T : ℝ) + 1)) * aiBase := by
    unfold attnFlops kvDecodeBytes kvCacheElems
    dsimp only [aiBase]; push_cast; field_simp [hB0, hG0, hd0, hb0, hT1_0]; ring
  have hdec_past_mha : (attnFlops B H 1 T d_h : ℝ) / (kvDecodeBytes B T H d_h b : ℝ) =
      ((T : ℝ) / ((T : ℝ) + 1)) * aiMHA := by
    unfold attnFlops kvDecodeBytes kvCacheElems
    dsimp only [aiMHA]; push_cast; field_simp [hB0, hH0, hd0, hb0, hT1_0]; ring
  have hfull : (attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) = (T : ℝ) * aiBase := by
    unfold attnFlops kvCacheBytes kvCacheElems
    dsimp only [aiBase]; push_cast; field_simp [hB0, hG0, hT0, hd0, hb0]; ring
  have hfull_mha :
      (attnFlops B H T T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ) = (T : ℝ) * aiMHA := by
    unfold attnFlops kvCacheBytes kvCacheElems
    dsimp only [aiMHA]; push_cast; field_simp [hB0, hH0, hT0, hd0, hb0]; ring
  have hcausal : (causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T G d_h b : ℝ) =
      (((T : ℝ) + 1) / 2) * aiBase := by
    unfold causalPrefillAttnFlops kvCacheBytes kvCacheElems
    dsimp only [aiBase]; push_cast; field_simp [hB0, hG0, hT0, hd0, hb0]
  have hcausal_mha : (causalPrefillAttnFlops B H T d_h : ℝ) / (kvCacheBytes B T H d_h b : ℝ) =
      (((T : ℝ) + 1) / 2) * aiMHA := by
    unfold causalPrefillAttnFlops kvCacheBytes kvCacheElems
    dsimp only [aiMHA]; push_cast; field_simp [hB0, hH0, hT0, hd0, hb0]
  have haiBase_pos : 0 < aiBase := by dsimp only [aiBase]; positivity
  have haiMHA_pos : 0 < aiMHA := by dsimp only [aiMHA]; positivity
  have hratio_base : aiBase / aiMHA = (H : ℝ) / (G : ℝ) := by
    dsimp only [aiBase, aiMHA]; field_simp [hb0, hG0]
  have hsum_causal : ∑ q : Fin T, 4 * B * H * (q.val + 1) * d_h = causalPrefillAttnFlops B H T d_h := by
    unfold causalPrefillAttnFlops
    have hsum_id : ∑ q : Fin T, (q.val + 1) = T * (T + 1) / 2 := by
      have h1 := Finset.sum_range_id (T + 1)
      have h2 : ∑ q : Fin T, (q.val + 1) = ∑ k ∈ Finset.range (T + 1), k := by
        rw [Fin.sum_univ_eq_sum_range (fun k => k + 1), Finset.sum_range_succ']
        simp
      rw [h2, h1, Nat.add_sub_cancel, mul_comm]
    calc ∑ q : Fin T, 4 * B * H * (q.val + 1) * d_h
        = (4 * B * H * d_h) * ∑ q : Fin T, (q.val + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = (4 * B * H * d_h) * (T * (T + 1) / 2) := by rw [hsum_id]
      _ = 2 * B * H * T * (T + 1) * d_h := by
          have hdvd : 2 ∣ T * (T + 1) := (Nat.even_mul_succ_self T).two_dvd
          rcases hdvd with ⟨k, hk⟩
          rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
          calc 4 * B * H * d_h * k
              = 2 * B * H * (2 * k) * d_h := by ring
            _ = 2 * B * H * (T * (T + 1)) * d_h := by rw [← hk]
            _ = 2 * B * H * T * (T + 1) * d_h := by ring
  refine ⟨hsum_causal, hdec_self, hdec_past, ?_, hfull, hcausal, ?_, ?_, ?_, ?_, ?_, hratio_base⟩
  · rw [hdec_past]
    have hfrac : (T : ℝ) / ((T : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  · intro hT2
    rw [hcausal]
    have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
    nlinarith
  · rw [hdec_self, hdec_self_mha, hratio_base]
  · rw [hdec_past, hdec_past_mha]
    have hfac_ne : (T : ℝ) / ((T : ℝ) + 1) ≠ 0 := div_ne_zero hT0 hT1_0
    rw [mul_div_mul_left _ _ hfac_ne, hratio_base]
  · rw [hfull, hfull_mha, mul_div_mul_left _ _ hT0, hratio_base]
  · rw [hcausal, hcausal_mha]
    have hfac_ne : ((T : ℝ) + 1) / 2 ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hfac_ne, hratio_base]

end KVCacheAI

/-! ### 4. Concrete Quantitative Witnesses (`alibi_weight_tie_kv_a12_witness`) -/

section Witnesses

/-- **A12 Theorem 4 (Concrete Quantitative Witnesses)**:
1. `ALiBi` (`T = 5, S = 0, m = 1/2, i = 4, j = 0`): exact `p_{4,0} / p_{4,4} = exp(-2)`,
   and `H = 8` geometric slopes `m_1 = 1/2`, `m_8 = 1/256`, consecutive ratio `1/2`;
2. Weight-tied `V = 2, d = 2, W = I₂, x_t = 0, body = id, y = e_1`: exact coupled row-`0` gradient
   `(g_tied)_{0,0} = 2e/(e+1)` vs. pure LM-head `(g_tied)_{1,0} = -e/(e+1)`, plus `2×` savings `8 / 4 = 2`;
3. Llama-3 `H = 32, G = 8, b = 2` (BF16): self-inclusive decode AI `4` vs. MHA `1` (`4×` uplift),
   causal prefill at `T = 1023` AI `2048` (`512×` decode). -/
theorem alibi_weight_tie_kv_a12_witness :
    (causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨0, by norm_num⟩ /
      causalWeight (alibiLogits (0 : Matrix (Fin 5) (Fin 5) ℝ) (1 / 2)) ⟨4, by norm_num⟩ ⟨4, by norm_num⟩ =
        Real.exp (-2)) ∧
    (alibiSlope 8 1 = 1 / 2 ∧ alibiSlope 8 8 = 1 / 256 ∧
      alibiSlope 8 2 / alibiSlope 8 1 = 1 / 2) ∧
    (let W : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
        WithLp.toLp 2 (fun p => if p.1 = p.2 then (1 : ℝ) else 0)
      let y : EuclideanSpace ℝ (Fin 2) := stdE ⟨1, by norm_num⟩
      let L_untied : EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2) → ℝ :=
        fun pair => crossEntropy y (lmHeadBilin pair.2 (embedRowCLM ⟨0, by norm_num⟩ pair.1))
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨0, by norm_num⟩) =
        2 * Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨0, by norm_num⟩, ⟨1, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      gradient (fun W' => L_untied (W', W')) W (⟨1, by norm_num⟩, ⟨0, by norm_num⟩) =
        -Real.exp 1 / (Real.exp 1 + 1) ∧
      untiedEmbedParams 2 2 = 8 ∧ tiedEmbedParams 2 2 = 4 ∧
      (untiedEmbedParams 2 2 : ℝ) / (tiedEmbedParams 2 2 : ℝ) = 2) ∧
    ((attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 8 128 2 : ℝ) = 4 ∧
      (attnFlops 1 32 1 1024 128 : ℝ) / (kvDecodeBytes 1 1023 32 128 2 : ℝ) = 1 ∧
      (causalPrefillAttnFlops 1 32 1023 128 : ℝ) / (kvCacheBytes 1 1023 8 128 2 : ℝ) = 2048) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (alibi_causal_decay_and_slope_hierarchy (0 : Matrix (Fin 5) (Fin 5) ℝ)
      (m := 1 / 2) (B := 0) (by norm_num) ⟨4, by norm_num⟩ (fun _ _ => by simp)).2.1
      ⟨0, by norm_num⟩ (by simp [Fin.le_def])
    rw [h]; norm_num
  · have hH := (alibi_causal_decay_and_slope_hierarchy (0 : Matrix (Fin 5) (Fin 5) ℝ)
      (m := 1 / 2) (B := 0) (by norm_num) ⟨4, by norm_num⟩ (fun _ _ => by simp)).2.2.2.2 8 (by norm_num)
    refine ⟨?_, hH.2.1, ?_⟩
    · unfold alibiSlope; norm_num
    · rw [(hH.2.2 1).2.1]; norm_num
  · intro W y L_untied
    have hwt := weight_tied_transformer_grad_and_savings (V := 2) (d := 2) (by norm_num)
      y W ⟨0, by norm_num⟩ id (ContinuousLinearMap.id ℝ _) (hasFDerivAt_id _)
    have hlogits : lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W) =
        WithLp.toLp 2 (fun v : Fin 2 => if v = ⟨0, by norm_num⟩ then (1 : ℝ) else 0) := by
      ext v
      fin_cases v <;> simp [lmHeadBilin, embedRowCLM, W, Fin.sum_univ_two]
    have hden : ∑ k : Fin 2, Real.exp ((lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) k) =
        Real.exp 1 + 1 := by
      rw [hlogits, Fin.sum_univ_two]; simp
    have hδ0 : (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y)
        ⟨0, by norm_num⟩ = Real.exp 1 / (Real.exp 1 + 1) := by
      change softmaxVec (fun k => (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) k) ⟨0, by norm_num⟩ -
        y ⟨0, by norm_num⟩ = _
      unfold softmaxVec
      rw [hden, hlogits]
      simp [y, stdE]
    have hδ1 : (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y)
        ⟨1, by norm_num⟩ = -Real.exp 1 / (Real.exp 1 + 1) := by
      change softmaxVec (fun k => (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) k) ⟨1, by norm_num⟩ -
        y ⟨1, by norm_num⟩ = _
      unfold softmaxVec
      rw [hden, hlogits]
      simp [y, stdE]
      have hpos : 0 < Real.exp 1 + 1 := by positivity
      field_simp [hpos.ne']; ring
    have hgrad_eq := hwt.2.1
    change gradient (fun W' => L_untied (W', W')) W = _ at hgrad_eq
    have ha0 : inner ℝ (WithLp.toLp 2 fun j : Fin 2 =>
        ∑ v : Fin 2, W (v, j) * (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y) v)
        (stdE ⟨0, by norm_num⟩) = Real.exp 1 / (Real.exp 1 + 1) := by
      rw [real_inner_comm, inner_stdE_left]
      simp only [W, Fin.sum_univ_two]
      simpa using hδ0
    have ha1 : inner ℝ (WithLp.toLp 2 fun j : Fin 2 =>
        ∑ v : Fin 2, W (v, j) * (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y) v)
        (stdE ⟨1, by norm_num⟩) = -Real.exp 1 / (Real.exp 1 + 1) := by
      rw [real_inner_comm, inner_stdE_left]
      simp only [W, Fin.sum_univ_two]
      simpa using hδ1
    have hrow00 := hwt.2.2.1 ⟨0, by norm_num⟩
    have hrow01 := hwt.2.2.1 ⟨1, by norm_num⟩
    have hrow10 := hwt.2.2.2.1 ⟨1, by norm_num⟩ (by decide) ⟨0, by norm_num⟩
    simp only [id_eq, ContinuousLinearMap.id_apply] at hgrad_eq hrow00 hrow01 hrow10
    refine ⟨?_, ?_, ?_, by decide, by decide, (hwt.2.2.2.2.2 (by norm_num)).1⟩
    · rw [hgrad_eq, hrow00]
      change inner ℝ _ (stdE ⟨0, by norm_num⟩) +
        (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y) ⟨0, by norm_num⟩ *
          (embedRowCLM ⟨0, by norm_num⟩ W) ⟨0, by norm_num⟩ = _
      rw [ha0, hδ0]
      have he0 : (embedRowCLM ⟨0, by norm_num⟩ W) ⟨0, by norm_num⟩ = 1 := by simp [embedRowCLM, W]
      rw [he0]; ring
    · rw [hgrad_eq, hrow01]
      change inner ℝ _ (stdE ⟨1, by norm_num⟩) +
        (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y) ⟨0, by norm_num⟩ *
          (embedRowCLM ⟨0, by norm_num⟩ W) ⟨1, by norm_num⟩ = _
      rw [ha1, hδ0]
      have he1 : (embedRowCLM ⟨0, by norm_num⟩ W) ⟨1, by norm_num⟩ = 0 := by simp [embedRowCLM, W]
      rw [he1]; ring
    · rw [hgrad_eq, hrow10]
      change (softmaxEucl (lmHeadBilin W (embedRowCLM ⟨0, by norm_num⟩ W)) - y) ⟨1, by norm_num⟩ *
          (embedRowCLM ⟨0, by norm_num⟩ W) ⟨0, by norm_num⟩ = _
      rw [hδ1]
      have he0 : (embedRowCLM ⟨0, by norm_num⟩ W) ⟨0, by norm_num⟩ = 1 := by simp [embedRowCLM, W]
      rw [he0]; ring
  · have hkv := kv_cache_arithmetic_intensity (B := 1) (H := 32) (G := 8) (T := 1023)
      (d_h := 128) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hkv_mha := kv_cache_arithmetic_intensity (B := 1) (H := 32) (G := 32) (T := 1023)
      (d_h := 128) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · rw [show (1024 : ℕ) = 1023 + 1 by norm_num, hkv.2.1]; norm_num
    · rw [show (1024 : ℕ) = 1023 + 1 by norm_num, hkv_mha.2.1]; norm_num
    · rw [hkv.2.2.2.2.2.1]; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
