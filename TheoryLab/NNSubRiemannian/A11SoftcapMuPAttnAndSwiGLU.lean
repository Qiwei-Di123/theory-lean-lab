import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A01SoftmaxGeometry

/-!
# A11 (`A01 × A04 × A07 × M11` | Deepens `A-1`, `A-4`, `A-5`):
# Gemma-2 Logit Soft-Capping Geometry, `μP` `1/d_h` vs. `1/√d_h` Attention Scaling & `SiLU`/`SwiGLU` Smooth Bounds

Synthesizes modern Transformer architecture primitives from Gemma 2, `μP` (Yang et al. 2022),
and Llama-style `SwiGLU` blocks:

1. **Gemma-2 Attention Logit Soft-Capping (`softcap_bounds_deriv_and_lip`, `softcap_softmax_max_weight_cap`)**:
   - Defines `logitSoftcap c z = c * Real.tanh (z / c)` (`c > 0`).
   - Proves exact strict boundedness `|logitSoftcap c z| < c` for all `z ∈ ℝ`.
   - Proves exact `HasDerivAt` formula `1 - tanh²(z / c) = (cosh (z / c))⁻²`, strict positivity
     `0 < softcap' c z ≤ 1` with equality **iff** `z = 0`, and global `1`-Lipschitz contraction
     `|logitSoftcap c x - logitSoftcap c y| ≤ |x - y|`.
   - Reusing `A01.softmaxVec`, proves the exact uniform attention max-weight cap for ALL `T ≥ 2` logits:
     `softmaxVec (logitSoftcap c ∘ z) i ≤ exp(2c) / (exp(2c) + (T - 1)) < 1`,
     preventing one-hot attention collapse regardless of logit magnitude!

2. **`μP` `1/d_h` vs. Standard `1/√d_h` Attention Scaling (`mup_attn_vs_std_scaling`)**:
   - Under aligned learned query-key coordinates (`q_k * K_k = α`), proves `μP` `1/d_h` scaling yields
     `α = Θ(1)` identically for all `d_h ≥ 1`, while standard `1/√d_h` yields `α * √d_h → +∞` (for `α > 0`).
   - Contrasts with zero-mean unit-variance init (`∑ q_k K_k = 0`, `∑ (q_k K_k)² = d_h`):
     standard `1/√d_h` gives variance `1`, whereas `1/d_h` shrinks variance as `1/d_h → 0`.

3. **`SiLU` / `SwiGLU` Exact Calculus & Global Lower Floor (`hasDerivAt_silu_and_floor`, `swiglu_gate_partial_bounds`)**:
   - Defines `sigmoid x = (1 + exp (-x))⁻¹`, `silu x = x * sigmoid x`, `swiglu u v = silu u * v`.
   - Proves `0 < sigmoid x < 1`, exact `HasDerivAt` for `sigmoid` and `silu`, global strict lower floor
     `∀ x : ℝ, -1 < silu x`, contraction `|silu x| ≤ |x|`, origin values `silu 0 = 0`, `silu' 0 = 1/2`,
     and exact `SwiGLU` partial derivatives and box bound `|u| ≤ U ∧ |v| ≤ V → |swiglu u v| ≤ U * V`.

4. **Concrete Quantitative Witnesses (`softcap_mup_swiglu_a11_witness`)**:
   - `c = 1, T = 3`: `|logitSoftcap 1 100| < 1`, max softmax weight `≤ e² / (e² + 2) < 1`;
   - `d_h = 64, α = 1`: `μP` `1/64` sum `= 1` vs. standard `1/√64` sum `= 8`, init variance `1` vs. `1/64`;
   - `silu 0 = 0`, `silu' 0 = 1/2`, `-1 < silu (-2)`.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Gemma-2 Attention Logit Soft-Capping Geometry (`A01`) -/

section Softcap

/-- Gemma-2 attention logit soft-capping map `c * tanh(z / c)`. -/
noncomputable def logitSoftcap (c z : ℝ) : ℝ := c * Real.tanh (z / c)

/-- Exact derivative of `logitSoftcap c` at `z`: `(cosh (z / c))⁻²`. -/
noncomputable def logitSoftcapDeriv (c z : ℝ) : ℝ := (Real.cosh (z / c))⁻¹ ^ 2

/-- Strict bound `|tanh y| < 1` for every real `y`. -/
private lemma abs_tanh_lt_one (y : ℝ) : |Real.tanh y| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
    div_lt_one (Real.cosh_pos y)]
  have hsq : Real.sinh y ^ 2 < Real.cosh y ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq y]
  have habs := sq_lt_sq.mp hsq
  simpa [abs_of_pos (Real.cosh_pos y)] using habs

/-- **A11 Theorem 1a (Soft-Cap Range, Exact Derivative, Sharpness at 0 & 1-Lipschitz Contraction)**:
For any cap `c > 0`:
1. `|logitSoftcap c z| < c` for all `z : ℝ`;
2. `HasDerivAt (logitSoftcap c) (logitSoftcapDeriv c z) z` with
   `logitSoftcapDeriv c z = 1 - (Real.tanh (z / c)) ^ 2`;
3. `0 < logitSoftcapDeriv c z ∧ logitSoftcapDeriv c z ≤ 1`, with equality iff `z = 0`;
4. Global `1`-Lipschitz property `|logitSoftcap c x - logitSoftcap c y| ≤ |x - y|`. -/
theorem softcap_bounds_deriv_and_lip {c : ℝ} (hc : 0 < c) :
    (∀ z : ℝ, |logitSoftcap c z| < c) ∧
    (∀ z : ℝ, HasDerivAt (logitSoftcap c) (logitSoftcapDeriv c z) z ∧
      logitSoftcapDeriv c z = 1 - (Real.tanh (z / c)) ^ 2 ∧
      0 < logitSoftcapDeriv c z ∧ logitSoftcapDeriv c z ≤ 1 ∧
      (logitSoftcapDeriv c z = 1 ↔ z = 0)) ∧
    (∀ x y : ℝ, |logitSoftcap c x - logitSoftcap c y| ≤ |x - y|) := by
  have hderiv : ∀ z : ℝ, HasDerivAt (logitSoftcap c) (logitSoftcapDeriv c z) z := fun z => by
    have hdiv : HasDerivAt (fun t => t / c) c⁻¹ z := by
      simpa using (hasDerivAt_id z).div_const c
    have htanh : HasDerivAt Real.tanh ((Real.cosh (z / c))⁻¹ ^ 2) (z / c) := by
      rw [show (Real.tanh : ℝ → ℝ) = fun t => Real.sinh t / Real.cosh t by
        funext t; exact Real.tanh_eq_sinh_div_cosh t]
      have hq := (Real.hasDerivAt_sinh (z / c)).div (Real.hasDerivAt_cosh (z / c))
        (Real.cosh_pos _).ne'
      convert hq using 1
      have hcs := Real.cosh_sq_sub_sinh_sq (z / c)
      field_simp [(Real.cosh_pos _).ne']
      linarith
    have hcomp := (htanh.comp z hdiv).const_mul c
    convert hcomp using 1
    unfold logitSoftcapDeriv
    field_simp [hc.ne']
  have hident : ∀ z : ℝ, logitSoftcapDeriv c z = 1 - (Real.tanh (z / c)) ^ 2 := fun z => by
    unfold logitSoftcapDeriv
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq (z / c)
    field_simp [(Real.cosh_pos _).ne']
    linarith
  have hrange : ∀ z : ℝ, 0 < logitSoftcapDeriv c z ∧ logitSoftcapDeriv c z ≤ 1 := fun z => by
    refine ⟨sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos _)), ?_⟩
    rw [hident z]; linarith [sq_nonneg (Real.tanh (z / c))]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    unfold logitSoftcap
    rw [abs_mul, abs_of_pos hc]
    calc c * |Real.tanh (z / c)| < c * 1 := mul_lt_mul_of_pos_left (abs_tanh_lt_one _) hc
      _ = c := mul_one c
  · intro z
    refine ⟨hderiv z, hident z, (hrange z).1, (hrange z).2, ?_⟩
    rw [hident z]
    constructor
    · intro h
      have hth : Real.tanh (z / c) = 0 := by nlinarith
      rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at hth
      have hsh : Real.sinh (z / c) = 0 := hth.resolve_right (Real.cosh_pos _).ne'
      have hzc : z / c = 0 := Real.sinh_eq_zero.mp hsh
      exact (div_eq_zero_iff.mp hzc).resolve_right hc.ne'
    · intro hz; rw [hz, zero_div, Real.tanh_zero]; norm_num
  · intro x y
    have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := logitSoftcap c) (f' := logitSoftcapDeriv c) (s := Set.univ) (C := 1)
      (fun z _ => (hderiv z).hasDerivWithinAt)
      (fun z _ => by
        rw [Real.norm_eq_abs, abs_of_pos (hrange z).1]
        exact (hrange z).2)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using hlip

/-- **A11 Theorem 1b (Uniform Softmax Max-Weight Cap — Zero One-Hot Collapse)**:
For any `T ≥ 2`, cap `c > 0`, arbitrary logit vector `z : Fin T → ℝ`, and any index `i : Fin T`,
soft-capped softmax satisfies:
`softmaxVec (fun k => logitSoftcap c (z k)) i ≤ exp(2c) / (exp(2c) + (T - 1)) < 1`! -/
theorem softcap_softmax_max_weight_cap {T : ℕ} (hT : 2 ≤ T) {c : ℝ} (hc : 0 < c)
    (z : Fin T → ℝ) (i : Fin T) :
    softmaxVec (fun k => logitSoftcap c (z k)) i ≤
      Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) ∧
    Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) < 1 := by
  have hbd := (softcap_bounds_deriv_and_lip hc).1
  have hE_pos : 0 < Real.exp (2 * c) := Real.exp_pos _
  have hTm1_pos : (0 : ℝ) < (T : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hlt1 : Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) < 1 :=
    (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨?_, hlt1⟩
  have hnum_le : Real.exp (logitSoftcap c (z i)) ≤ Real.exp c :=
    Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp (hbd (z i))).2)
  have hother_ge : ∀ k : Fin T, k ≠ i → Real.exp (-c) ≤ Real.exp (logitSoftcap c (z k)) :=
    fun k _ => Real.exp_le_exp.mpr (le_of_lt (abs_lt.mp (hbd (z k))).1)
  have hsum_ge : Real.exp (logitSoftcap c (z i)) + ((T : ℝ) - 1) * Real.exp (-c) ≤
      ∑ k : Fin T, Real.exp (logitSoftcap c (z k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have herase : ((T : ℝ) - 1) * Real.exp (-c) ≤
        ∑ k ∈ Finset.univ.erase i, Real.exp (logitSoftcap c (z k)) := by
      have hcard : ((Finset.univ.erase i).card : ℝ) = (T : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      calc ((T : ℝ) - 1) * Real.exp (-c)
          = ∑ _k ∈ Finset.univ.erase i, Real.exp (-c) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ k ∈ Finset.univ.erase i, Real.exp (logitSoftcap c (z k)) :=
              Finset.sum_le_sum fun k hk => hother_ge k (Finset.ne_of_mem_erase hk)
    linarith
  have hden_pos : 0 < ∑ k : Fin T, Real.exp (logitSoftcap c (z k)) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
  have hpos_i : 0 < Real.exp (logitSoftcap c (z i)) := Real.exp_pos _
  have hstep1 : Real.exp (logitSoftcap c (z i)) / ∑ k : Fin T, Real.exp (logitSoftcap c (z k)) ≤
      Real.exp (logitSoftcap c (z i)) /
        (Real.exp (logitSoftcap c (z i)) + ((T : ℝ) - 1) * Real.exp (-c)) :=
    div_le_div_of_nonneg_left hpos_i.le
      (by positivity) hsum_ge
  have hstep2 : Real.exp (logitSoftcap c (z i)) /
        (Real.exp (logitSoftcap c (z i)) + ((T : ℝ) - 1) * Real.exp (-c)) ≤
      Real.exp c / (Real.exp c + ((T : ℝ) - 1) * Real.exp (-c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hTm1_pos.le (Real.exp_pos (-c)).le]
  have hEq : Real.exp c / (Real.exp c + ((T : ℝ) - 1) * Real.exp (-c)) =
      Real.exp (2 * c) / (Real.exp (2 * c) + ((T : ℝ) - 1)) := by
    have hmul : Real.exp c * Real.exp c = Real.exp (2 * c) := by
      rw [← Real.exp_add]; congr 1; ring
    have hinv : Real.exp (-c) * Real.exp c = 1 := by
      rw [← Real.exp_add]; simp
    have hpos_c : 0 < Real.exp c := Real.exp_pos c
    rw [← mul_div_mul_right _ _ hpos_c.ne']
    rw [add_mul, hmul, mul_assoc, hinv, mul_one]
  exact le_trans hstep1 (le_trans hstep2 hEq.le)

end Softcap

/-! ### 2. `μP` `1/d_h` vs. Standard `1/√d_h` Attention Scaling (`A04 × M11`) -/

section MuPAttnScaling

/-- **A11 Theorem 2 (`μP` `1/d_h` vs. Standard `1/√d_h` Attention Scaling Dichotomy)**:
1. **Aligned Feature-Learning Regime** (`∀ k, q_k K_k = α`):
   - `μP` `1/d_h` scaling equals **`α`** identically for every `d_h ≥ 1`;
   - Standard `1/√d_h` scaling equals **`α * √d_h`**, diverging to **`+∞`** as `d_h → ∞` for any `α > 0`!
2. **Zero-Mean Unit-Variance Init Regime** (`∑ q_k K_k = 0`, `∑ (q_k K_k)² = d_h`):
   - Standard `1/√d_h` preserves unit second moment **`1`**, while `1/d_h` shrinks it as **`1/d_h → 0`**! -/
theorem mup_attn_vs_std_scaling :
    (∀ (d : ℕ), 1 ≤ d → ∀ (α : ℝ) (q K : Fin d → ℝ),
      (∀ k : Fin d, q k * K k = α) →
      (d : ℝ)⁻¹ * ∑ k : Fin d, q k * K k = α ∧
      (Real.sqrt (d : ℝ))⁻¹ * ∑ k : Fin d, q k * K k = α * Real.sqrt (d : ℝ)) ∧
    (∀ α : ℝ, 0 < α → Tendsto (fun d : ℕ => α * Real.sqrt (d : ℝ)) atTop atTop) ∧
    (∀ (d : ℕ), 1 ≤ d → ∀ (q K : Fin d → ℝ),
      (∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)) →
      ((Real.sqrt (d : ℝ))⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = 1 ∧
      ((d : ℝ)⁻¹) ^ 2 * ∑ k : Fin d, (q k * K k) ^ 2 = (d : ℝ)⁻¹) ∧
    Tendsto (fun d : ℕ => ((d : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hsqrt_top : Tendsto (fun d : ℕ => Real.sqrt (d : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M => by
      refine ⟨Nat.ceil (max 0 M ^ 2), fun d hd => ?_⟩
      have hsq : max 0 M ^ 2 ≤ (d : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hd)
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (le_max_left 0 M)] at hrt
      exact le_trans (le_max_right 0 M) hrt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd α q K hqK
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum : ∑ k : Fin d, q k * K k = (d : ℝ) * α := by
      simp [hqK]
    rw [hsum]
    refine ⟨by field_simp [hd_pos.ne'], ?_⟩
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    have hs_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    field_simp [hs_ne]; rw [hsq]
  · intro α hα
    exact hsqrt_top.const_mul_atTop hα
  · intro d hd q K hvar
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hvar]
    refine ⟨?_, by field_simp [hd_pos.ne']⟩
    rw [inv_pow, Real.sq_sqrt hd_pos.le]
    exact inv_mul_cancel₀ hd_pos.ne'
  · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

end MuPAttnScaling

/-! ### 3. `SiLU` / `SwiGLU` Exact Calculus & Global Lower Floor (`A02 × A07`) -/

section SiLUSwiGLU

/-- `SwiGLU` gated scalar primitive `silu(u) * v` (reusing `E03.silu` & `E03.sigmoid`). -/
noncomputable def swiglu (u v : ℝ) : ℝ := silu u * v

/-- **A11 Theorem 3a (`SiLU` Exact Calculus, Contraction & Global Lower Floor `-1 < silu x`)**:
1. `0 < sigmoid x < 1` and `HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x`;
2. `HasDerivAt silu (sigmoid x * (1 + x * (1 - sigmoid x))) x`;
3. Global strict lower floor `∀ x : ℝ, -1 < silu x` (1-line exponential inequality!);
4. Contraction `|silu x| ≤ |x|`, plus exact origin values `silu 0 = 0`, `silu' 0 = 1/2`. -/
theorem hasDerivAt_silu_and_floor :
    (∀ x : ℝ, 0 < sigmoid x ∧ sigmoid x < 1) ∧
    (∀ x : ℝ, HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x) ∧
    (∀ x : ℝ, HasDerivAt silu (sigmoid x * (1 + x * (1 - sigmoid x))) x) ∧
    (∀ x : ℝ, -1 < silu x ∧ |silu x| ≤ |x|) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2) := by
  have hsig_range : ∀ x : ℝ, 0 < sigmoid x ∧ sigmoid x < 1 := fun x => by
    unfold sigmoid
    have he : 0 < Real.exp (-x) := Real.exp_pos (-x)
    exact ⟨inv_pos.mpr (by linarith), (inv_lt_one_iff₀).mpr (Or.inr (by linarith))⟩
  have hsig_deriv : ∀ x : ℝ, HasDerivAt sigmoid (sigmoid x * (1 - sigmoid x)) x := fun x => by
    have hden : HasDerivAt (fun t => 1 + Real.exp (-t)) (-Real.exp (-x)) x := by
      have h1 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))
      simpa using h1.const_add 1
    have hpos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
    have hinv := hden.inv hpos.ne'
    convert hinv using 1
    unfold sigmoid
    field_simp [hpos.ne']
    ring
  have hsilu_deriv : ∀ x : ℝ, HasDerivAt silu (sigmoid x * (1 + x * (1 - sigmoid x))) x := fun x => by
    have hm := (hasDerivAt_id x).mul (hsig_deriv x)
    convert hm using 1
    dsimp [id]; ring
  refine ⟨hsig_range, hsig_deriv, hsilu_deriv, ?_, ?_⟩
  · intro x
    have hsr := hsig_range x
    refine ⟨?_, ?_⟩
    · unfold silu sigmoid
      have hpos : 0 < 1 + Real.exp (-x) := by linarith [Real.exp_pos (-x)]
      have hle : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
      rw [show x * (1 + Real.exp (-x))⁻¹ = x / (1 + Real.exp (-x)) by ring,
        lt_div_iff₀ hpos]
      linarith
    · unfold silu
      rw [abs_mul, abs_of_pos hsr.1]
      exact mul_le_of_le_one_right (abs_nonneg x) hsr.2.le
  · unfold silu sigmoid; norm_num

/-- **A11 Theorem 3b (`SwiGLU` Exact Partial Derivatives & Box Bound)**:
For `swiglu u v = silu u * v`, proves exact partial derivatives in both gate (`u`) and linear
value (`v`) branches, plus the box bound `|u| ≤ U ∧ |v| ≤ V → |swiglu u v| ≤ U * V`. -/
theorem swiglu_gate_partial_bounds (u v : ℝ) :
    HasDerivAt (fun t => swiglu t v) ((sigmoid u * (1 + u * (1 - sigmoid u))) * v) u ∧
    HasDerivAt (fun s => swiglu u s) (silu u) v ∧
    (∀ U V : ℝ, |u| ≤ U → |v| ≤ V → |swiglu u v| ≤ U * V) := by
  have hd := hasDerivAt_silu_and_floor
  refine ⟨(hd.2.2.1 u).mul_const v, by simpa [swiglu] using (hasDerivAt_id v).const_mul (silu u), ?_⟩
  intro U V hu hv
  unfold swiglu
  rw [abs_mul]
  exact mul_le_mul (le_trans (hd.2.2.2.1 u).2 hu) hv (abs_nonneg v) (le_trans (abs_nonneg u) hu)

end SiLUSwiGLU

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **A11 Concrete Witnesses**:
1. **Gemma-2 Softcap (`c = 1, T = 3`)**: `|logitSoftcap 1 100| < 1` and max softmax weight
   `≤ e² / (e² + 2) < 1`;
2. **`μP` vs. Standard Attention (`d_h = 64, α = 1`)**: aligned `1/d_h` gives `1` vs. `1/√d_h` gives `8`,
   while unit-var init variance gives `1` vs. `1/64`;
3. **`SiLU` / `SwiGLU`**: `silu 0 = 0`, `silu' 0 = 1/2`, and `-1 < silu (-2)`! -/
theorem softcap_mup_swiglu_a11_witness :
    (|logitSoftcap 1 100| < 1 ∧
      ∀ z : Fin 3 → ℝ, ∀ i : Fin 3,
        softmaxVec (fun k => logitSoftcap 1 (z k)) i ≤ Real.exp 2 / (Real.exp 2 + 2) ∧
        Real.exp 2 / (Real.exp 2 + 2) < 1) ∧
    ((let q : Fin 64 → ℝ := fun _ => 1
      let K : Fin 64 → ℝ := fun _ => 1
      (64 : ℝ)⁻¹ * ∑ k : Fin 64, q k * K k = 1 ∧
      (Real.sqrt (64 : ℝ))⁻¹ * ∑ k : Fin 64, q k * K k = 8) ∧
     ((Real.sqrt (64 : ℝ))⁻¹) ^ 2 * (64 : ℝ) = 1 ∧
     ((64 : ℝ)⁻¹) ^ 2 * (64 : ℝ) = 1 / 64) ∧
    (silu 0 = 0 ∧ sigmoid 0 * (1 + 0 * (1 - sigmoid 0)) = 1 / 2 ∧ -1 < silu (-2)) := by
  refine ⟨⟨(softcap_bounds_deriv_and_lip (by norm_num : (0 : ℝ) < 1)).1 100, fun z i => ?_⟩, ?_, ?_⟩
  · have h := softcap_softmax_max_weight_cap (T := 3) (by norm_num) (by norm_num : (0 : ℝ) < 1) z i
    norm_num at h
    exact h
  · have hsqrt64 : Real.sqrt (64 : ℝ) = 8 := by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hm := mup_attn_vs_std_scaling.1 64 (by norm_num) 1 (fun _ => 1) (fun _ => 1) (fun _ => by norm_num)
    refine ⟨?_, ?_, by norm_num⟩
    · dsimp only
      simpa [hsqrt64] using hm
    · rw [hsqrt64]; norm_num
  · have hs := hasDerivAt_silu_and_floor
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2, (hs.2.2.2.1 (-2)).1⟩

end TheoryLab.NNSubRiemannian
