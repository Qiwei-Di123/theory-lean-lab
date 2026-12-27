import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A24AttnConvexHullRMSAndCausal
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M22LSEDualityAndEnsemble

/-!
# A25 (`A01 × A03 × A05 × A16 × A23 × A24 × O25 × D24 × M25` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5` — opens Round 17):
# `Multi-Head` Concatenated Attention `√H` Convex-Hull & `TV` Sensitivity, `Pre-Norm` Causal Residual Block Growth & Isolation, and `RoPE`-Invariant `Causal` Attention

Opens Round 17 (`A25 → O26 → D25 → M26`) by composing `A24`'s single-head convex-hull, `RMSNorm-ε`,
and causal-isolation primitives into full Transformer multi-head, multi-layer, and rotary blocks:

1. **`Multi-Head` Attention Output Projection & Concatenated `√H` Convex-Hull (`mha_convex_hull_value_and_tv_sensitivity`, `mha_concat_sqrt_hull`)**:
   - Defines `mhaOut z V W_O = ∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h))`.
   - For ANY `H ≥ 1, T ≥ 1, d_v, d_o : ℕ`, head bounds `0 ≤ L h`, `‖W_O h u‖ ≤ L h * ‖u‖`,
     `‖V h j‖ ≤ B`, and `‖V h j - V' h j‖ ≤ B'`:
     - Convex-hull norm cap: **`‖mhaOut z V W_O‖ ≤ (∑ h, L h) * B`**;
     - Value sensitivity: **`‖mhaOut z V W_O - mhaOut z V' W_O‖ ≤ (∑ h, L h) * B'`**;
     - Logit `TV` sensitivity: **`‖mhaOut z V W_O - mhaOut w V W_O‖ ≤ 2 * B * ∑ h, L h * tvDist (smaxVec (z h)) (smaxVec (w h))`**;
     - Per-head shift invariance: **`mhaOut (fun h j => z h j + c h) V W_O = mhaOut z V W_O`**.
   - Defines `concatHeads z V` in `EuclideanSpace ℝ (Fin H × Fin d_v)` and proves the sharp `√H`
     concatenated convex-hull bound **`‖W_O_cat (concatHeads z V)‖ ≤ L_tot * √H * B`**.

2. **`Pre-Norm` Causal Residual Stack Growth & Zero Future Leakage (`prenorm_causal_stack_growth_and_isolation`, `prenorm_causal_stack_invL_uniform_bound`)**:
   - Couples `A24.rmsNormEpsVec` (tokenwise) with `A24.causalAttnOut` in an `L`-layer residual stack
     `h_{ℓ+1}(i) = h_ℓ(i) + α • causalAttnOut (z_ℓ (RMSNorm_ε h_ℓ) i) (V_ℓ (RMSNorm_ε h_ℓ)) i`.
   - For ANY `ε > 0`, `α : ℝ`, causal maps `z_ℓ, V_ℓ`, and unit-ball value bounds `‖V_ℓ u j‖ ≤ B ℓ`
     whenever `∀ k, ‖u k‖ < 1` (automatically triggered by `A24.rmsnorm_eps_contraction_and_leakage`!):
     - Per-layer growth: **`‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ`**;
     - `L`-layer cumulative bound: **`‖h L i‖ ≤ ‖h 0 i‖ + |α| * ∑ ℓ ∈ range L, B ℓ`**;
     - `α = 1 / L` uniform depth-independent bound: **`‖h L i‖ ≤ ‖h 0 i‖ + B_max`**;
     - Exact `L`-layer causal future-token isolation: **`(∀ j ≤ i, h₀' j = h₀ j) → ∀ j ≤ i, h' L j = h L j`**.

3. **Exact `RoPE`-Preserved `Causal-Softmax` Attention (`rope_causal_attn_invariance`, `rope_relative_pos_causal_invariance`)**:
   - Shared orthogonal isometry `R : E →ₗᵢ[ℝ] E` leaves `⟪q i, k j⟫_ℝ`, `causalSmax`, and
     `causalAttnOut` 100% invariant (with full `A24` future-token isolation).
   - Additive 1-parameter rotary group `R_pos : ℤ → (E ≃ₗᵢ[ℝ] E)` (`R_pos a (R_pos b x) = R_pos (a + b) x`)
     yields exact relative-position inner products `⟪R_pos p q, R_pos r k⟫_ℝ = ⟪R_pos (p - r) q, k⟫_ℝ`
     and exact translation invariance of `causalSmax` and `causalAttnOut`.

4. **Concrete Quantitative Witnesses (`mha_prenorm_rope_a25_witness`)**:
   - `H = 2, T = 2, d_v = d_o = 2, B = 5, L_h = 1/2`: `‖mhaOut‖ ≤ 5` and `‖concatHeads‖ ≤ 5 * √2`;
   - `L = 4, α = 1/4, ε = 1/4, T = 3, d = 2, B_ℓ = 4` concrete `RMSNorm-ε → Causal-Attn` stack:
     `‖h 4 i‖ ≤ ‖h 0 i‖ + 4` and mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical;
   - `2D` `90°` rotation `rot90Equiv (x₀, x₁) = (-x₁, x₀)` preserving `causalSmax` and `causalAttnOut`
     identically on a non-trivial `T = 2` example.
-/

open scoped BigOperators RealInnerProductSpace
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. `Multi-Head` Concatenated Attention Convex-Hull & `TV` Sensitivity -/

section MultiHeadAttn

/-- Multi-head softmax attention output `∑_h W_O^{(h)} (smaxAttnOut z_h V_h)`. -/
noncomputable def mhaOut {H T d_v d_o : ℕ}
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))) :
    EuclideanSpace ℝ (Fin d_o) :=
  ∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h))

/-- Concatenated multi-head attention vector in `EuclideanSpace ℝ (Fin H × Fin d_v)`. -/
noncomputable def concatHeads {H T d_v : ℕ}
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v)) :
    EuclideanSpace ℝ (Fin H × Fin d_v) :=
  (WithLp.equiv 2 (Fin H × Fin d_v → ℝ)).symm (fun p => smaxAttnOut (z p.1) (V p.1) p.2)

/-- **A25 Theorem 1a (`Multi-Head` Convex-Hull, Value Mixing, `TV` Sensitivity & Shift Invariance)**:
Composes `A24.attn_convex_hull_value_and_tv_sensitivity` across `H` heads with per-head output
projection operator bounds `‖W_O h u‖ ≤ L h * ‖u‖` (`0 ≤ L h`). -/
theorem mha_convex_hull_value_and_tv_sensitivity {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z w : Fin H → Fin T → ℝ)
    (V V' : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O : Fin H → (EuclideanSpace ℝ (Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o)))
    (L : Fin H → ℝ) (B B' : ℝ)
    (hL_nn : ∀ h, 0 ≤ L h)
    (hWO : ∀ h u, ‖W_O h u‖ ≤ L h * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B)
    (hVV' : ∀ h j, ‖V h j - V' h j‖ ≤ B') :
    ‖mhaOut z V W_O‖ ≤ (∑ h : Fin H, L h) * B ∧
    ‖mhaOut z V W_O - mhaOut z V' W_O‖ ≤ (∑ h : Fin H, L h) * B' ∧
    ‖mhaOut z V W_O - mhaOut w V W_O‖ ≤
      2 * B * ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) ∧
    (∀ c : Fin H → ℝ, mhaOut (fun h j => z h j + c h) V W_O = mhaOut z V W_O) := by
  have _ : Nonempty (Fin H) := ⟨⟨0, by omega⟩⟩
  have hhead := fun h : Fin H =>
    attn_convex_hull_value_and_tv_sensitivity hT (z h) (w h) (V h) (V' h) B B' (hV h) (hVV' h)
  have hhull : ‖mhaOut z V W_O‖ ≤ (∑ h : Fin H, L h) * B := by
    unfold mhaOut
    calc ‖∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h))‖
        ≤ ∑ h : Fin H, ‖W_O h (smaxAttnOut (z h) (V h))‖ := norm_sum_le _ _
      _ ≤ ∑ h : Fin H, L h * ‖smaxAttnOut (z h) (V h)‖ :=
          Finset.sum_le_sum fun h _ => hWO h _
      _ ≤ ∑ h : Fin H, L h * B :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hhead h).1 (hL_nn h)
      _ = (∑ h : Fin H, L h) * B := (Finset.sum_mul _ _ _).symm
  have hval : ‖mhaOut z V W_O - mhaOut z V' W_O‖ ≤ (∑ h : Fin H, L h) * B' := by
    have hsub : mhaOut z V W_O - mhaOut z V' W_O =
        ∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (z h) (V' h)) := by
      unfold mhaOut; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => (map_sub (W_O h) _ _).symm
    rw [hsub]
    calc ‖∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (z h) (V' h))‖
        ≤ ∑ h : Fin H, ‖W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (z h) (V' h))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h : Fin H, L h * ‖smaxAttnOut (z h) (V h) - smaxAttnOut (z h) (V' h)‖ :=
          Finset.sum_le_sum fun h _ => hWO h _
      _ ≤ ∑ h : Fin H, L h * B' :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hhead h).2.1 (hL_nn h)
      _ = (∑ h : Fin H, L h) * B' := (Finset.sum_mul _ _ _).symm
  have htv : ‖mhaOut z V W_O - mhaOut w V W_O‖ ≤
      2 * B * ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) := by
    have hsub : mhaOut z V W_O - mhaOut w V W_O =
        ∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (w h) (V h)) := by
      unfold mhaOut; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun h _ => (map_sub (W_O h) _ _).symm
    rw [hsub]
    calc ‖∑ h : Fin H, W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (w h) (V h))‖
        ≤ ∑ h : Fin H, ‖W_O h (smaxAttnOut (z h) (V h) - smaxAttnOut (w h) (V h))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ h : Fin H, L h * ‖smaxAttnOut (z h) (V h) - smaxAttnOut (w h) (V h)‖ :=
          Finset.sum_le_sum fun h _ => hWO h _
      _ ≤ ∑ h : Fin H, L h * (2 * B * tvDist (smaxVec (z h)) (smaxVec (w h))) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hhead h).2.2.1 (hL_nn h)
      _ = 2 * B * ∑ h : Fin H, L h * tvDist (smaxVec (z h)) (smaxVec (w h)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun h _ => by ring
  have hshift : ∀ c : Fin H → ℝ, mhaOut (fun h j => z h j + c h) V W_O = mhaOut z V W_O := by
    intro c; unfold mhaOut
    exact Finset.sum_congr rfl fun h _ => by rw [(hhead h).2.2.2 (c h)]
  exact ⟨hhull, hval, htv, hshift⟩

/-- **A25 Theorem 1b (Concatenated Multi-Head `√H` Convex-Hull Bound)**:
If every head value satisfies `‖V h j‖ ≤ B`, the concatenated head vector has Euclidean norm
`≤ √H * B`, so any joint output projection `W_O_cat` with operator bound `L_tot` yields
`‖W_O_cat (concatHeads z V)‖ ≤ L_tot * √H * B`. -/
theorem mha_concat_sqrt_hull {H T d_v d_o : ℕ}
    (hH : 1 ≤ H) (hT : 1 ≤ T)
    (z : Fin H → Fin T → ℝ)
    (V : Fin H → Fin T → EuclideanSpace ℝ (Fin d_v))
    (W_O_cat : EuclideanSpace ℝ (Fin H × Fin d_v) →ₗ[ℝ] EuclideanSpace ℝ (Fin d_o))
    {L_tot B : ℝ} (hL : 0 ≤ L_tot)
    (hWO : ∀ u, ‖W_O_cat u‖ ≤ L_tot * ‖u‖)
    (hV : ∀ h j, ‖V h j‖ ≤ B) :
    ‖concatHeads z V‖ ≤ Real.sqrt (H : ℝ) * B ∧
    ‖W_O_cat (concatHeads z V)‖ ≤ L_tot * Real.sqrt (H : ℝ) * B := by
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (V ⟨0, by omega⟩ ⟨0, by omega⟩))
    (hV ⟨0, by omega⟩ ⟨0, by omega⟩)
  have hnorm_sq : ‖concatHeads z V‖ ^ 2 ≤ (H : ℝ) * B ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hhead_sq : ∀ h : Fin H,
        ∑ j : Fin d_v, ‖concatHeads z V (h, j)‖ ^ 2 ≤ B ^ 2 := by
      intro h
      have hheq : ∑ j : Fin d_v, ‖concatHeads z V (h, j)‖ ^ 2 =
          ‖smaxAttnOut (z h) (V h)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; rfl
      rw [hheq]
      have hcap := (attn_convex_hull_value_and_tv_sensitivity hT (z h) (z h) (V h) (V h) B 0
        (hV h) (fun j => by simp)).1
      exact pow_le_pow_left₀ (norm_nonneg _) hcap 2
    calc ∑ h : Fin H, ∑ j : Fin d_v, ‖concatHeads z V (h, j)‖ ^ 2
        ≤ ∑ _h : Fin H, B ^ 2 := Finset.sum_le_sum fun h _ => hhead_sq h
      _ = (H : ℝ) * B ^ 2 := by simp
  have hcat : ‖concatHeads z V‖ ≤ Real.sqrt (H : ℝ) * B := by
    have hrhs_sq : (Real.sqrt (H : ℝ) * B) ^ 2 = (H : ℝ) * B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
    have hrhs_nn : 0 ≤ Real.sqrt (H : ℝ) * B := by positivity
    nlinarith [norm_nonneg (concatHeads z V)]
  refine ⟨hcat, ?_⟩
  calc ‖W_O_cat (concatHeads z V)‖
      ≤ L_tot * ‖concatHeads z V‖ := hWO _
    _ ≤ L_tot * (Real.sqrt (H : ℝ) * B) := mul_le_mul_of_nonneg_left hcat hL
    _ = L_tot * Real.sqrt (H : ℝ) * B := by ring

end MultiHeadAttn

/-! ### 2. `Pre-Norm` Causal `RMSNorm-ε → Attention` Residual Stack -/

section PreNormCausalStack

/-- Tokenwise smooth `RMSNorm-ε` applied to a token sequence. -/
noncomputable def rmsNormEpsSeq {T d : ℕ} (ε : ℝ)
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  fun i => rmsNormEpsVec ε (x i)

/-- Single `Pre-Norm` causal attention residual layer `x_i ↦ x_i + α • causalAttnOut (z (RMSNorm_ε x) i) (V (RMSNorm_ε x)) i`. -/
noncomputable def prenormCausalStep {T d : ℕ} (ε α : ℝ)
    (z : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (x : Fin T → EuclideanSpace ℝ (Fin d)) : Fin T → EuclideanSpace ℝ (Fin d) :=
  fun i => x i + α • causalAttnOut (z (rmsNormEpsSeq ε x) i) (V (rmsNormEpsSeq ε x)) i

/-- `L`-layer stack of `Pre-Norm` causal attention residual layers. -/
noncomputable def prenormCausalStack {T d : ℕ} (ε α : ℝ)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → Fin T → EuclideanSpace ℝ (Fin d)
  | 0 => h₀
  | ℓ + 1 => prenormCausalStep ε α (z ℓ) (V ℓ) (prenormCausalStack ε α z V h₀ ℓ)

/-- **A25 Theorem 2a (`Pre-Norm` Causal Residual Stack Growth & Zero Future-Token Leakage)**:
Couples `A24.rmsnorm_eps_contraction_and_leakage` (`‖rmsNormEpsVec ε x‖ < 1`) with
`A24.causal_softmax_isolation_and_shift` across arbitrary depth `L : ℕ`. -/
theorem prenorm_causal_stack_growth_and_isolation {T d : ℕ} {ε α : ℝ} (hε : 0 < ε)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ h₀' : Fin T → EuclideanSpace ℝ (Fin d)) :
    let h := prenormCausalStack ε α z V h₀
    let h' := prenormCausalStack ε α z V h₀'
    (∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ) ∧
    (∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * ∑ ℓ ∈ Finset.range L, B ℓ) ∧
    (∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) → ∀ j : Fin T, j ≤ i → h' L j = h L j) := by
  intro h h'
  have hnorm_lt : ∀ x : Fin T → EuclideanSpace ℝ (Fin d), ∀ k : Fin T,
      ‖rmsNormEpsSeq ε x k‖ < 1 :=
    fun x k => (rmsnorm_eps_contraction_and_leakage (E := EuclideanSpace ℝ (Fin d)) hε).1 (x k)
  have hstep_le : ∀ ℓ i, ‖h (ℓ + 1) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ := by
    intro ℓ i
    change ‖h ℓ i + α • causalAttnOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) i)
      (V ℓ (rmsNormEpsSeq ε (h ℓ))) i‖ ≤ ‖h ℓ i‖ + |α| * B ℓ
    have hc := (causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε (h ℓ)) i)
      (V ℓ (rmsNormEpsSeq ε (h ℓ))) i).2.2.2.2 (B ℓ)
      (fun j _ => hV_bound ℓ _ j (hnorm_lt (h ℓ)))
    calc ‖h ℓ i + α • causalAttnOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) i)
            (V ℓ (rmsNormEpsSeq ε (h ℓ))) i‖
        ≤ ‖h ℓ i‖ + ‖α • causalAttnOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) i)
            (V ℓ (rmsNormEpsSeq ε (h ℓ))) i‖ := norm_add_le _ _
      _ = ‖h ℓ i‖ + |α| * ‖causalAttnOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) i)
            (V ℓ (rmsNormEpsSeq ε (h ℓ))) i‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖h ℓ i‖ + |α| * B ℓ := by
          linarith [mul_le_mul_of_nonneg_left hc (abs_nonneg α)]
  have hcum : ∀ L i, ‖h L i‖ ≤ ‖h₀ i‖ + |α| * ∑ ℓ ∈ Finset.range L, B ℓ := by
    intro L
    induction L with
    | zero => intro i; simp [h, prenormCausalStack]
    | succ ℓ ih =>
      intro i
      rw [Finset.sum_range_succ, mul_add]
      linarith [hstep_le ℓ i, ih i]
  have hiso : ∀ L i, (∀ j : Fin T, j ≤ i → h₀' j = h₀ j) →
      ∀ j : Fin T, j ≤ i → h' L j = h L j := by
    intro L
    induction L with
    | zero => intro i hp j hj; exact hp j hj
    | succ ℓ ih =>
      intro i hp j hj
      have hprev : ∀ k : Fin T, k ≤ j → h' ℓ k = h ℓ k :=
        fun k hk => ih i hp k (le_trans hk hj)
      have hnorm_eq : ∀ k : Fin T, k ≤ j →
          rmsNormEpsSeq ε (h' ℓ) k = rmsNormEpsSeq ε (h ℓ) k :=
        fun k hk => by unfold rmsNormEpsSeq; rw [hprev k hk]
      have hz_eq : ∀ k : Fin T, k ≤ j →
          z ℓ (rmsNormEpsSeq ε (h' ℓ)) j k = z ℓ (rmsNormEpsSeq ε (h ℓ)) j k :=
        hz_causal ℓ _ _ j hnorm_eq
      have hV_eq : ∀ k : Fin T, k ≤ j →
          V ℓ (rmsNormEpsSeq ε (h' ℓ)) k = V ℓ (rmsNormEpsSeq ε (h ℓ)) k :=
        hV_causal ℓ _ _ j hnorm_eq
      have hc := (causal_softmax_isolation_and_shift (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
        (V ℓ (rmsNormEpsSeq ε (h ℓ))) j).2.2.2.1
        (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j) (V ℓ (rmsNormEpsSeq ε (h' ℓ))) hz_eq hV_eq
      change h' ℓ j + α • causalAttnOut (z ℓ (rmsNormEpsSeq ε (h' ℓ)) j)
          (V ℓ (rmsNormEpsSeq ε (h' ℓ))) j =
        h ℓ j + α • causalAttnOut (z ℓ (rmsNormEpsSeq ε (h ℓ)) j)
          (V ℓ (rmsNormEpsSeq ε (h ℓ))) j
      rw [hprev j le_rfl, hc.2]
  exact ⟨hstep_le, hcum, hiso⟩

/-- **A25 Theorem 2b (`α = 1 / L` Uniform Depth-Independent `Pre-Norm` Stack Bound)**:
With residual branch scaling `α = 1 / L` (`1 ≤ L`) and uniform per-layer value bound `B ℓ ≤ B_max`,
the `L`-layer stack obeys `‖h L i‖ ≤ ‖h₀ i‖ + B_max` independently of depth `L`. -/
theorem prenorm_causal_stack_invL_uniform_bound {T d L : ℕ} {ε B_max : ℝ}
    (hε : 0 < ε) (hL : 1 ≤ L)
    (z : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → Fin T → ℝ)
    (V : ℕ → (Fin T → EuclideanSpace ℝ (Fin d)) → Fin T → EuclideanSpace ℝ (Fin d))
    (B : ℕ → ℝ) (hB : ∀ ℓ, ℓ < L → B ℓ ≤ B_max)
    (hV_bound : ∀ ℓ u j, (∀ k : Fin T, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ B ℓ)
    (hz_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → z ℓ u' i j = z ℓ u i j)
    (hV_causal : ∀ ℓ u u' i, (∀ j : Fin T, j ≤ i → u' j = u j) →
      ∀ j : Fin T, j ≤ i → V ℓ u' j = V ℓ u j)
    (h₀ : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    ‖prenormCausalStack ε (1 / (L : ℝ)) z V h₀ L i‖ ≤ ‖h₀ i‖ + B_max := by
  have hcum := (prenorm_causal_stack_growth_and_isolation (α := 1 / (L : ℝ)) hε z V B
    hV_bound hz_causal hV_causal h₀ h₀).2.1 L i
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ ℓ ∈ Finset.range L, B ℓ ≤ (L : ℝ) * B_max := by
    calc ∑ ℓ ∈ Finset.range L, B ℓ
        ≤ ∑ _ℓ ∈ Finset.range L, B_max :=
          Finset.sum_le_sum fun ℓ hℓ => hB ℓ (Finset.mem_range.mp hℓ)
      _ = (L : ℝ) * B_max := by simp
  have hscale : |1 / (L : ℝ)| * ∑ ℓ ∈ Finset.range L, B ℓ ≤ B_max := by
    rw [abs_of_pos (div_pos one_pos hLpos)]
    calc (1 / (L : ℝ)) * ∑ ℓ ∈ Finset.range L, B ℓ
        ≤ (1 / (L : ℝ)) * ((L : ℝ) * B_max) :=
          mul_le_mul_of_nonneg_left hsum (div_pos one_pos hLpos).le
      _ = B_max := by field_simp [hLpos.ne']
  linarith

end PreNormCausalStack

/-! ### 3. Exact `RoPE`-Preserved `Causal-Softmax` Attention -/

section RoPECausal

/-- **A25 Theorem 3a (Shared-Isometry `RoPE`-Preserved `Causal-Softmax` Attention)**:
Over ANY real inner-product space `E`, any linear isometry `R : E →ₗᵢ[ℝ] E` leaves query-key inner
products, `causalSmax`, and `causalAttnOut` identically unchanged, preserving full `A24` causal isolation. -/
theorem rope_causal_attn_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E →ₗᵢ[ℝ] E) (s : ℝ)
    (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    let z : Fin T → ℝ := fun j => s * inner ℝ (q i) (k j)
    let zR : Fin T → ℝ := fun j => s * inner ℝ (R (q i)) (R (k j))
    (∀ j : Fin T, inner ℝ (R (q i)) (R (k j)) = inner ℝ (q i) (k j)) ∧
    causalSmax zR i = causalSmax z i ∧
    causalAttnOut zR V i = causalAttnOut z V i ∧
    (∀ (k' : Fin T → E) (V' : Fin T → EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin T, j ≤ i → k' j = k j) → (∀ j : Fin T, j ≤ i → V' j = V j) →
      causalSmax (fun j => s * inner ℝ (R (q i)) (R (k' j))) i = causalSmax z i ∧
      causalAttnOut (fun j => s * inner ℝ (R (q i)) (R (k' j))) V' i = causalAttnOut z V i) := by
  intro z zR
  have hinner : ∀ j : Fin T, inner ℝ (R (q i)) (R (k j)) = inner ℝ (q i) (k j) :=
    fun j => R.inner_map_map (q i) (k j)
  have hz_eq : zR = z := by funext j; dsimp only [zR, z]; rw [hinner j]
  refine ⟨hinner, by rw [hz_eq], by rw [hz_eq], fun k' V' hk' hV' => ?_⟩
  have h := (causal_softmax_isolation_and_shift z V i).2.2.2.1
    (fun j => s * inner ℝ (R (q i)) (R (k' j))) V'
    (fun j hj => by dsimp only [z]; rw [hk' j hj, hinner j]) hV'
  exact h

/-- **A25 Theorem 3b (Relative-Position `RoPE` Group Law & Causal Shift Invariance)**:
For ANY additive rotary isometry group `R_pos : ℤ → (E ≃ₗᵢ[ℝ] E)` satisfying
`R_pos a (R_pos b x) = R_pos (a + b) x`, proves `⟪R_pos p q, R_pos r k⟫_ℝ = ⟪R_pos (p - r) q, k⟫_ℝ`
and exact position-shift invariance of `causalSmax` and `causalAttnOut`. -/
theorem rope_relative_pos_causal_invariance {T d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R_pos : ℤ → (E ≃ₗᵢ[ℝ] E))
    (hadd : ∀ a b : ℤ, ∀ x : E, R_pos a (R_pos b x) = R_pos (a + b) x)
    (hzero : ∀ x : E, R_pos 0 x = x)
    (s : ℝ) (q k : Fin T → E) (V : Fin T → EuclideanSpace ℝ (Fin d))
    (pos : Fin T → ℤ) (i : Fin T) :
    (∀ p r : ℤ, ∀ u v : E, inner ℝ (R_pos p u) (R_pos r v) = inner ℝ (R_pos (p - r) u) v) ∧
    (∀ Δ : ℤ,
      causalSmax (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) i =
        causalSmax (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) i ∧
      causalAttnOut (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) V i =
        causalAttnOut (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) V i) := by
  have hrel : ∀ p r : ℤ, ∀ u v : E, inner ℝ (R_pos p u) (R_pos r v) = inner ℝ (R_pos (p - r) u) v := by
    intro p r u v
    calc inner ℝ (R_pos p u) (R_pos r v)
        = inner ℝ (R_pos (-r) (R_pos p u)) (R_pos (-r) (R_pos r v)) :=
          ((R_pos (-r)).inner_map_map _ _).symm
      _ = inner ℝ (R_pos (-r + p) u) (R_pos (-r + r) v) := by rw [hadd, hadd]
      _ = inner ℝ (R_pos (p - r) u) v := by
          rw [show -r + p = p - r by ring, show -r + r = 0 by ring, hzero]
  refine ⟨hrel, fun Δ => ?_⟩
  have hz_eq : (fun j => s * inner ℝ (R_pos (pos i + Δ) (q i)) (R_pos (pos j + Δ) (k j))) =
      (fun j => s * inner ℝ (R_pos (pos i) (q i)) (R_pos (pos j) (k j))) := by
    funext j
    rw [hrel (pos i + Δ) (pos j + Δ), hrel (pos i) (pos j),
      show pos i + Δ - (pos j + Δ) = pos i - pos j by ring]
  exact ⟨by rw [hz_eq], by rw [hz_eq]⟩

end RoPECausal

/-! ### 4. Concrete Quantitative Witnesses (`mha_prenorm_rope_a25_witness`) -/

section Witnesses

/-- Concrete `2D` `90°` counterclockwise rotation `(x₀, x₁) ↦ (-x₁, x₀)` as a linear isometry equiv. -/
private noncomputable def rot90Equiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  { toFun := fun x => e ![-(x 1), x 0]
    invFun := fun x => e ![x 1, -(x 0)]
    map_add' := fun x y => by
      ext j
      fin_cases j
      · simp [e]; ring
      · simp [e]
    map_smul' := fun c x => by ext j; fin_cases j <;> simp [e]
    left_inv := fun x => by ext j; fin_cases j <;> simp [e]
    right_inv := fun x => by ext j; fin_cases j <;> simp [e]
    norm_map' := fun x => by
      change ‖e ![-(x 1), x 0]‖ = ‖x‖
      have hsq : ‖e ![-(x 1), x 0]‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp [e]; ring
      nlinarith [norm_nonneg (e ![-(x 1), x 0]), norm_nonneg x] }

/-- **A25 Theorem 4 (Concrete Quantitative Witnesses — Round 17 Opening)**:
1. `H = 2, T = 2, d_v = d_o = 2, B = 5, L_h = 1/2`: `‖mhaOut‖ ≤ 5` and `‖concatHeads‖ ≤ 5 * √2`;
2. `L = 4, α = 1/4, ε = 1/4, T = 3, d = 2, B_ℓ = 4` concrete `Pre-Norm` causal stack:
   `‖h 4 i‖ ≤ ‖h 0 i‖ + 4` and mutating token `2` to `(999, 999)` leaves tokens `0, 1` identical;
3. `2D` `90°` rotation `rot90Equiv` leaves `causalSmax` and `causalAttnOut` identically unchanged! -/
theorem mha_prenorm_rope_a25_witness :
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
     let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
       ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
     let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
       fun _ => (1 / 2 : ℝ) • LinearMap.id
     ‖mhaOut z V W_O‖ ≤ 5 ∧ ‖concatHeads z V‖ ≤ Real.sqrt 2 * 5) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let z : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → Fin 3 → ℝ :=
       fun _ u i j => inner ℝ (u i) (u j)
     let V : ℕ → (Fin 3 → EuclideanSpace ℝ (Fin 2)) → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
       fun _ u j => (4 : ℝ) • u j
     let h₀ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![1, 1]]
     let h₀' : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1], e ![999, 999]]
     let h := prenormCausalStack (1 / 4) (1 / 4) z V h₀
     let h' := prenormCausalStack (1 / 4) (1 / 4) z V h₀'
     (∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4) ∧ h' 4 0 = h 4 0 ∧ h' 4 1 = h 4 1) ∧
    (let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
     let q : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 2], e ![3, -1]]
     let k : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![2, -1], e ![1, 4]]
     let V : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e ![1, 0], e ![0, 1]]
     causalSmax (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) 1 =
       causalSmax (fun j => inner ℝ (q 1) (k j)) 1 ∧
     causalAttnOut (fun j => inner ℝ (rot90Equiv (q 1)) (rot90Equiv (k j))) V 1 =
       causalAttnOut (fun j => inner ℝ (q 1) (k j)) V 1) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let e := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let z : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
    let V : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![![e ![3, 4], e ![0, 5]], ![e ![-4, 3], e ![5, 0]]]
    let W_O : Fin 2 → (EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
      fun _ => (1 / 2 : ℝ) • LinearMap.id
    let W_O_cat : EuclideanSpace ℝ (Fin 2 × Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun u => e ![u (0, 0), u (0, 1)]
        map_add' := fun u v => by ext j; fin_cases j <;> simp [e]
        map_smul' := fun c u => by ext j; fin_cases j <;> simp [e] }
    have hV : ∀ h j : Fin 2, ‖V h j‖ ≤ 5 := fun h j => by
      have hsq : ‖V h j‖ ^ 2 = 25 := by
        fin_cases h <;> fin_cases j <;>
          (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [V, e]; norm_num)
      nlinarith [norm_nonneg (V h j)]
    have hWO : ∀ (h : Fin 2) u, ‖W_O h u‖ ≤ (1 / 2 : ℝ) * ‖u‖ := fun h u => by
      simp [W_O, norm_smul]
    have hWO_cat : ∀ u, ‖W_O_cat u‖ ≤ (1 : ℝ) * ‖u‖ := fun u => by
      have hsq : ‖W_O_cat u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_two, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [W_O_cat, LinearMap.coe_mk, AddHom.coe_mk, e]
        change ‖u (0, 0)‖ ^ 2 + ‖u (0, 1)‖ ^ 2 ≤ _
        linarith [sq_nonneg ‖u (1, 0)‖, sq_nonneg ‖u (1, 1)‖]
      nlinarith [norm_nonneg (W_O_cat u), norm_nonneg u]
    have hmha := (mha_convex_hull_value_and_tv_sensitivity (H := 2) (T := 2) (d_v := 2) (d_o := 2)
      (by norm_num) (by norm_num) z z V V W_O (fun _ => 1 / 2) 5 0
      (fun _ => by norm_num) hWO hV (fun _ _ => by simp)).1
    have hcat := (mha_concat_sqrt_hull (H := 2) (T := 2) (d_v := 2) (d_o := 2)
      (by norm_num) (by norm_num) z V W_O_cat (by norm_num : (0 : ℝ) ≤ 1)
      hWO_cat hV).1
    refine ⟨?_, ?_⟩
    · rw [Fin.sum_univ_two] at hmha; norm_num at hmha; exact hmha
    · simpa using hcat
  · intro e z V h₀ h₀' h h'
    have hV_bound : ∀ ℓ u j, (∀ k : Fin 3, ‖u k‖ < 1) → ‖V ℓ u j‖ ≤ (4 : ℝ) := by
      intro _ u j hu; simp [V, norm_smul]; linarith [hu j]
    have hz_causal : ∀ ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → z ℓ u' i j = z ℓ u i j := by
      intro _ u u' i hu j hj; simp only [z]; rw [hu i le_rfl, hu j hj]
    have hV_causal : ∀ ℓ u u' i, (∀ j : Fin 3, j ≤ i → u' j = u j) →
        ∀ j : Fin 3, j ≤ i → V ℓ u' j = V ℓ u j := by
      intro _ u u' i hu j hj; simp only [V]; rw [hu j hj]
    have hunif : ∀ i : Fin 3, ‖h 4 i‖ ≤ ‖h₀ i‖ + 4 := by
      intro i
      have hbd := prenorm_causal_stack_invL_uniform_bound (T := 3) (d := 2) (L := 4)
        (ε := 1 / 4) (B_max := 4) (by norm_num) (by norm_num) z V (fun _ => 4)
        (fun _ _ => le_rfl) hV_bound hz_causal hV_causal h₀ i
      rw [show (1 / ((4 : ℕ) : ℝ)) = (1 / 4 : ℝ) by norm_num] at hbd
      exact hbd
    have hiso := (prenorm_causal_stack_growth_and_isolation (T := 3) (d := 2)
      (ε := 1 / 4) (α := 1 / 4) (by norm_num) z V (fun _ => 4)
      hV_bound hz_causal hV_causal h₀ h₀').2.2 4 1
      (fun j hj => by fin_cases j <;> simp_all [h₀, h₀'])
    exact ⟨hunif, hiso 0 (by decide), hiso 1 (by decide)⟩
  · intro e q k V
    have h := rope_causal_attn_invariance rot90Equiv.toLinearIsometry 1 q k V 1
    exact ⟨by simpa only [one_mul] using h.2.1, by simpa only [one_mul] using h.2.2.1⟩

end Witnesses

end TheoryLab.NNSubRiemannian
