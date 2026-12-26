import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A16AttnDobrushinGLUAndAdaLN
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority

/-!
# A18 (`A03 × A09 × A13 × A14 × A15 × A16 × M16` | Deepens `A-1`, `A-2`, `A-3`, `A-4`, `A-5`):
# Hilbert Unit-Sphere `1`-Lipschitz Normalization, `Softplus` Uniform `ReLU` Sandwich & `GQA × INT4` KV Compression

Formalizes three clean, high-dimensional architecture & compression theorems:

1. **Hilbert-Space Unit-Sphere Normalization `1`-Lipschitz Outside Unit Ball
   (`hilbert_unit_sphere_lip`)**:
   - Over ANY real inner-product space `E`, defines `unitProj x = ‖x‖⁻¹ • x`.
   - For ANY `1 ≤ ‖x‖` and `1 ≤ ‖y‖`, proves the exact algebraic identity:
     **`‖x - y‖² - ‖unitProj x - unitProj y‖² = (‖x‖ - ‖y‖)² + 2 * (‖x‖ * ‖y‖ - 1) * (1 - ⟪unitProj x, unitProj y⟫_ℝ) ≥ 0`**,
     yielding global `1`-Lipschitzness **`‖unitProj x - unitProj y‖ ≤ ‖x - y‖`** on `{‖x‖ ≥ 1}`!

2. **`Softplus` Uniform `log 2` `ReLU` Sandwich, Symmetry & `Sigmoid` Derivative
   (`softplus_relu_sandwich_and_deriv`)**:
   - Reuses `A16.sgluSig` for `softplus x = Real.log (1 + Real.exp x)`.
   - Proves:
     - Exact uniform `ReLU` sandwich across all `x : ℝ`: **`max x 0 < softplus x ≤ max x 0 + log 2`**;
     - Exact odd-part symmetry: **`softplus x - softplus (-x) = x`**;
     - Exact derivative **`HasDerivAt softplus (sgluSig x) x`**, strict monotonicity, and global
       `1`-Lipschitzness `|softplus x - softplus y| ≤ |x - y|`!

3. **`GQA × INT4` Multiplicative `KV-Cache` Compression (`gqa_int4_kv_compression`)**:
   - Reuses `M16.kvCompRatio` and `M16.kvEffBits`.
   - Proves strict `MQA < GQA < MHA` trichotomy (`1 / H_q < H_kv / H_q < 1` for `1 < H_kv < H_q`)
     AND exact combined memory-reduction factor
     `(H_q / H_kv) * kvCompRatio b₀ b_q b_s G = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G)`!

4. **Concrete Quantitative Witnesses (`sphere_softplus_gqa_a18_witness`)**:
   - Unit-sphere projection on `ℝ²` (`x = (3, 4), y = (0, 2)`): `‖u - v‖² = 2/5 < 13 = ‖x - y‖²`;
   - `Softplus`: `softplus 0 = log 2`, `softplus 2 - softplus (-2) = 2`;
   - Llama-3-70B-style `GQA (64, 8) × INT4/FP16@G=128`: **`1024 / 33 > 31×`** total KV reduction!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Hilbert-Space Unit-Sphere `1`-Lipschitz Normalization (`A03 × A06 × A15 × A17`) -/

section UnitSphere

/-- Radial unit-sphere projection `x / ‖x‖` in any real normed space `E`. -/
noncomputable def unitProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  ‖x‖⁻¹ • x

/-- **A18 Theorem 1 (Hilbert-Space Unit-Sphere Normalization `1`-Lipschitz Outside Unit Ball)**:
Over ANY real inner-product space `E`, for ANY `x, y : E` with `1 ≤ ‖x‖` and `1 ≤ ‖y‖`:
1. `‖unitProj x‖ = 1` and `‖unitProj y‖ = 1`;
2. Exact squared-distance surplus identity:
   `‖x - y‖² - ‖unitProj x - unitProj y‖² = (‖x‖ - ‖y‖)² + 2 * (‖x‖ * ‖y‖ - 1) * (1 - ⟪unitProj x, unitProj y⟫_ℝ)`;
3. Global `1`-Lipschitz contraction: **`‖unitProj x - unitProj y‖ ≤ ‖x - y‖`**. -/
theorem hilbert_unit_sphere_lip {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖unitProj x‖ = 1 ∧
    ‖unitProj y‖ = 1 ∧
    ‖x - y‖ ^ 2 - ‖unitProj x - unitProj y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - 1) * (1 - inner ℝ (unitProj x) (unitProj y)) ∧
    ‖unitProj x - unitProj y‖ ≤ ‖x - y‖ := by
  have hx_pos : 0 < ‖x‖ := by linarith
  have hy_pos : 0 < ‖y‖ := by linarith
  have hu : ‖unitProj x‖ = 1 := by
    unfold unitProj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
  have hv : ‖unitProj y‖ = 1 := by
    unfold unitProj
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  have hxu : x = ‖x‖ • unitProj x := by
    unfold unitProj; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
  have hyv : y = ‖y‖ • unitProj y := by
    unfold unitProj; rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]
  have hid : ‖x - y‖ ^ 2 - ‖unitProj x - unitProj y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖ - 1) * (1 - inner ℝ (unitProj x) (unitProj y)) := by
    have hxy : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ * inner ℝ (unitProj x) (unitProj y) + ‖y‖ ^ 2 := by
      conv_lhs => rw [hxu, hyv]
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hx_pos, abs_of_pos hy_pos, hu, hv, mul_one, mul_one,
        inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    have huv : ‖unitProj x - unitProj y‖ ^ 2 = 2 - 2 * inner ℝ (unitProj x) (unitProj y) := by
      rw [norm_sub_sq_real, hu, hv]; ring
    rw [hxy, huv]; ring
  have hcs : inner ℝ (unitProj x) (unitProj y) ≤ 1 := by
    have := real_inner_le_norm (unitProj x) (unitProj y)
    rwa [hu, hv, mul_one] at this
  have hnn : 0 ≤ ‖x - y‖ ^ 2 - ‖unitProj x - unitProj y‖ ^ 2 := by
    rw [hid]
    have h1 : 0 ≤ ‖x‖ * ‖y‖ - 1 := by nlinarith
    have h2 : 0 ≤ 1 - inner ℝ (unitProj x) (unitProj y) := by linarith
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg h1 h2]
  exact ⟨hu, hv, hid, by nlinarith [norm_nonneg (unitProj x - unitProj y), norm_nonneg (x - y)]⟩

end UnitSphere

/-! ### 2. `Softplus` Uniform `log 2` `ReLU` Sandwich & `Sigmoid` Derivative (`A02 × A14 × A16`) -/

section Softplus

/-- Smooth ReLU surrogate `softplus x = log (1 + exp x)`. -/
noncomputable def softplus (x : ℝ) : ℝ :=
  Real.log (1 + Real.exp x)

/-- **A18 Theorem 2 (`Softplus` Uniform `log 2` `ReLU` Sandwich, Symmetry & `1`-Lipschitz Law)**:
Reusing `A16.sgluSig`:
1. Exact global `ReLU` sandwich: `max x 0 < softplus x ∧ softplus x ≤ max x 0 + Real.log 2`;
2. Exact symmetry identity: `softplus x - softplus (-x) = x`;
3. Exact derivative: `HasDerivAt softplus (sgluSig x) x`;
4. Strict monotonicity (`x < y → softplus x < softplus y`) and global `1`-Lipschitzness
   (`|softplus x - softplus y| ≤ |x - y|`). -/
theorem softplus_relu_sandwich_and_deriv :
    (∀ x : ℝ, max x 0 < softplus x ∧ softplus x ≤ max x 0 + Real.log 2) ∧
    (∀ x : ℝ, softplus x - softplus (-x) = x) ∧
    (∀ x : ℝ, HasDerivAt softplus (sgluSig x) x) ∧
    StrictMono softplus ∧
    (∀ x y : ℝ, |softplus x - softplus y| ≤ |x - y|) := by
  have hderiv : ∀ x : ℝ, HasDerivAt softplus (sgluSig x) x := by
    intro x
    have hpos : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have h1 : HasDerivAt (fun t : ℝ => 1 + Real.exp t) (Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_add 1
    have hlog := h1.log hpos.ne'
    have hval : Real.exp x / (1 + Real.exp x) = sgluSig x := by
      unfold sgluSig
      rw [Real.exp_neg]
      have hexp : 0 < Real.exp x := Real.exp_pos x
      field_simp [hpos.ne', hexp.ne']
      ring
    rwa [hval] at hlog
  have hsig : ∀ x : ℝ, 0 < sgluSig x ∧ sgluSig x < 1 := (sigmoid_glu_highway_and_bilinear).1
  have hmono : StrictMono softplus :=
    strictMono_of_deriv_pos fun x => by rw [(hderiv x).deriv]; exact (hsig x).1
  have hlip : ∀ x y : ℝ, |softplus x - softplus y| ≤ |x - y| := by
    have hmv : ∀ a b : ℝ, a ≤ b → softplus b - softplus a ≤ b - a := by
      intro a b hab
      have hdiff : Differentiable ℝ softplus := fun x => (hderiv x).differentiableAt
      by_cases heq : a = b
      · subst heq; simp
      · have hlt : a < b := lt_of_le_of_ne hab heq
        obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope softplus hlt hdiff.continuous.continuousOn
          hdiff.differentiableOn
        rw [(hderiv c).deriv] at hc
        have hlt1 : sgluSig c < 1 := (hsig c).2
        have hbma : 0 < b - a := by linarith
        have := (div_le_iff₀ hbma).mp (hc ▸ hlt1.le)
        linarith
    intro x y
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by linarith [hmono.monotone h]), abs_of_nonpos (by linarith)]
      linarith [hmv x y h]
    · rw [abs_of_nonneg (by linarith [hmono.monotone h]), abs_of_nonneg (by linarith)]
      linarith [hmv y x h]
  refine ⟨?_, ?_, hderiv, hmono, hlip⟩
  · intro x
    have hpos : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hlo : max x 0 < softplus x := by
      unfold softplus
      refine max_lt ?_ ?_
      · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
          _ < Real.log (1 + Real.exp x) := Real.log_lt_log (Real.exp_pos x) (by linarith)
      · calc (0 : ℝ) = Real.log 1 := Real.log_one.symm
          _ < Real.log (1 + Real.exp x) := Real.log_lt_log one_pos (by linarith [Real.exp_pos x])
    have hhi : softplus x ≤ max x 0 + Real.log 2 := by
      unfold softplus
      by_cases hx : x ≤ 0
      · rw [max_eq_right hx, zero_add]
        exact Real.log_le_log hpos (by linarith [Real.exp_le_one_iff.mpr hx])
      · push_neg at hx
        rw [max_eq_left hx.le]
        have h1 : 1 + Real.exp x ≤ 2 * Real.exp x := by linarith [Real.one_le_exp hx.le]
        calc Real.log (1 + Real.exp x)
            ≤ Real.log (2 * Real.exp x) := Real.log_le_log hpos h1
          _ = Real.log 2 + Real.log (Real.exp x) := Real.log_mul (by norm_num) (Real.exp_pos x).ne'
          _ = x + Real.log 2 := by rw [Real.log_exp]; ring
    exact ⟨hlo, hhi⟩
  · intro x
    unfold softplus
    have hp1 : 0 < 1 + Real.exp x := by linarith [Real.exp_pos x]
    have hp2 : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    rw [← Real.log_div hp1.ne' hp2.ne']
    have hrat : (1 + Real.exp x) / (1 + Real.exp (-x)) = Real.exp x := by
      rw [Real.exp_neg]
      field_simp [hp2.ne', (Real.exp_pos x).ne']
      ring
    rw [hrat, Real.log_exp]

end Softplus

/-! ### 3. `GQA × INT4` Multiplicative `KV-Cache` Compression (`A09 × A12 × A13 × M16`) -/

section GQAKV

/-- **A18 Theorem 3 (`GQA` Trichotomy & Multiplicative `GQA × INT4` KV-Cache Compression)**:
Reusing `M16.kvEffBits` and `M16.kvCompRatio`:
1. Exact `MQA < GQA < MHA` KV-size trichotomy: `1 < H_kv < H_q → 1 / H_q < H_kv / H_q ∧ H_kv / H_q < 1`;
2. Exact multiplicative combined compression ratio (for `H_q, H_kv, b₀ > 0`, `kvEffBits > 0`):
   `(H_q / H_kv) * kvCompRatio b₀ b_q b_s G = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G)`! -/
theorem gqa_int4_kv_compression :
    (∀ H_kv H_q : ℝ, 1 < H_kv → H_kv < H_q → 1 / H_q < H_kv / H_q ∧ H_kv / H_q < 1) ∧
    (∀ (H_q H_kv b₀ b_q b_s : ℝ) (G : ℕ),
      0 < H_q → 0 < H_kv → 0 < b₀ → 0 < kvEffBits b_q b_s G →
      (H_q / H_kv) * kvCompRatio b₀ b_q b_s G = (H_q * b₀) / (H_kv * kvEffBits b_q b_s G)) := by
  refine ⟨?_, ?_⟩
  · intro H_kv H_q h1 h2
    have hq_pos : 0 < H_q := by linarith
    exact ⟨div_lt_div_of_pos_right h1 hq_pos, (div_lt_one hq_pos).mpr h2⟩
  · intro H_q H_kv b₀ b_q b_s G hq hkv hb₀ heff
    unfold kvCompRatio
    field_simp [hkv.ne', heff.ne']

end GQAKV

/-! ### 4. Concrete Quantitative Witnesses (`sphere_softplus_gqa_a18_witness`) -/

section Witnesses

/-- **A18 Theorem 4 (Concrete Quantitative Witnesses)**:
1. Unit-sphere `1`-Lipschitz on `ℝ²` (`x = (3, 4), y = (0, 2)`): `‖u - v‖² = 2/5 < 13 = ‖x - y‖²`;
2. `Softplus`: `softplus 0 = log 2`, `softplus 2 - softplus (-2) = 2`;
3. Llama-3-70B-style `GQA (64, 8) × INT4/FP16@G=128`: total KV compression **`1024 / 33 > 31×`**. -/
theorem sphere_softplus_gqa_a18_witness :
    (let x : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 4]
     let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 2]
     ‖unitProj x - unitProj y‖ ^ 2 = 2 / 5 ∧
     ‖x - y‖ ^ 2 = 13 ∧
     ‖unitProj x - unitProj y‖ ≤ ‖x - y‖) ∧
    (softplus 0 = Real.log 2 ∧ softplus 2 - softplus (-2) = 2) ∧
    ((64 / 8 : ℝ) * kvCompRatio 16 4 16 128 = 1024 / 33 ∧
     (31 : ℝ) < (64 / 8 : ℝ) * kvCompRatio 16 4 16 128) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hx_norm : ‖x‖ = 5 := by
      have hsq : ‖x‖ ^ 2 = 25 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [x, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg x]
    have hy_norm : ‖y‖ = 2 := by
      have hsq : ‖y‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [y, Fin.sum_univ_two]; norm_num
      nlinarith [norm_nonneg y]
    have huv : ‖unitProj x - unitProj y‖ ^ 2 = 2 / 5 := by
      unfold unitProj
      rw [hx_norm, hy_norm, EuclideanSpace.norm_sq_eq]
      simp [x, y, Fin.sum_univ_two]; norm_num
    have hxy : ‖x - y‖ ^ 2 = 13 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [x, y, Fin.sum_univ_two]; norm_num
    have hL := (hilbert_unit_sphere_lip (E := EuclideanSpace ℝ (Fin 2)) (x := x) (y := y)
      (by rw [hx_norm]; norm_num) (by rw [hy_norm]; norm_num)).2.2.2
    exact ⟨huv, hxy, hL⟩
  · exact ⟨by unfold softplus; norm_num, softplus_relu_sandwich_and_deriv.2.1 2⟩
  · have hg := gqa_int4_kv_compression.2 64 8 16 4 16 128
      (by norm_num) (by norm_num) (by norm_num) (by unfold kvEffBits; norm_num)
    rw [hg]; unfold kvEffBits; norm_num

end Witnesses

end TheoryLab.NNSubRiemannian
