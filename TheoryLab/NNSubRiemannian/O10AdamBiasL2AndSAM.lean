import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O08AdamWRmsNormEquilibrium

/-!
# O10 (`O01 × O05 × O08 × O06` | Deepens `O-2`, `O-3`, `O-5`):
# Exact `Adam` Bias-Correction Factor, Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence & `SAM` Dual-Norm Flatness Regularization

Formalizes three foundational real-world deep learning optimizer theorems:

1. **Exact `Adam` Bias-Correction Schedule (`adamBiasFactor`, `adam_bias_correction_unbiased`,
   `adam_bias_factor_dichotomy`)**:
   - Reuses `O08.emaIter_zero_eq_sum`, `O08.adamwRawCoord`, and `O08.adamwBiasCoord`.
   - Proves exact closed form `emaIter β 0 (fun _ => g) t = (1 - β^t) * g`, zero initialization bias
     `m̂_t = g`, `v̂_t = g²`, and exact constant-signal step `adamwBiasCoord β₁ β₂ 0 (fun _ => g) t = g / |g|`
     for every `t ≥ 1` and `g ≠ 0`.
   - Proves exact factor identity `adamwBiasCoord = adamBiasFactor * adamwRawCoord` with
     `adamBiasFactor β₁ β₂ t = √(1 - β₂^t) / (1 - β₁^t)`.
   - **Catches & corrects the informal draft's threshold**: `adamBiasFactor β₁ β₂ t ≤ 1 ↔ 1 - β₂^t ≤ (1 - β₁^t)²`
     (NOT `β₁ < √β₂`!). Includes the explicit counterexample `(β₁ = 19/20, β₂ = 99/100)` where
     `β₁ < √β₂` yet `adamBiasFactor = 2 > 1` at `t = 1`!
   - Proves `lim_{t → ∞} adamBiasFactor β₁ β₂ t = 1` for all `0 ≤ β₁, β₂ < 1`.

2. **Loshchilov–Hutter (2019) Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence
   (`adamw_vs_coupledL2_exact_and_impossibility`)**:
   - Proves exact coordinate matching condition `coupledL2 = decoupledAdamW ↔ lam2 = s * lamW`.
   - Proves global **impossibility**: whenever two nonzero coordinates have distinct positive adaptive
     scales `s_i ≠ s_j` (and `η > 0, lamW > 0`), NO single scalar `lam2 : ℝ` can make coupled `L₂`
     match decoupled `AdamW` on both coordinates!
   - Proves strict anisotropic shrinkage ordering `0 < s_i < s_j → η lam2 / s_j < η lam2 / s_i`
     and steady-state quadratic curvature inverse scaling `s_i = h_i |w_i|`.

3. **Sharpness-Aware Minimization (`SAM`, Foret et al. 2021) Dual-Norm Perturbation & Curvature Bias
   (`sam_l2_dual_perturbation`, `sam_linf_dual_perturbation`, `sam_quadratic_curvature_regularization`)**:
   - Proves exact `ℓ₂` dual-norm worst-case linear perturbation `δ*(g) = (ρ / ‖g‖₂) • g` attaining
     `ρ ‖g‖₂` (Cauchy–Schwarz sharpness).
   - Proves exact `ℓ_∞` (`SignSAM`) worst-case perturbation `δ*_i = ρ · sign(g_i)` attaining `ρ ‖g‖₁`.
   - On diagonal quadratics `L(w) = (1/2) ∑ h_i w_i²` (`h_i ≥ 0`), derives the exact closed-form
     `L_SAM(w) = L(w) + ρ ‖g‖₂ + (ρ²/2) (∑ h_i³ w_i²) / ‖g‖₂²`, proving strictly stronger excess
     penalty & gradient amplification on sharper eigenmodes (`h_i > h_j`)!

4. **Concrete Quantitative Witnesses (`adam_l2_sam_o10_witness`)**:
   - `t = 1` bias-correction damping `(9/10, 999/1000)`, overshoot `(9/10, 1/2)`, and exact
     `β₁ < √β₂` counterexample `(19/20, 99/100) → factor = 2`;
   - `d = 2` (`s = (1, 10)`) `AdamW ≠ Adam+L2` impossibility witness & `10×` decay distortion;
   - `d = 2` (`H = diag(10, 1), w = (1, 1), ρ = 1`) exact `SAM` values & sharpness-ratio amplification.
-/

open scoped BigOperators
open Real Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact `Adam` Bias-Correction Ratio & Threshold Correction -/

section AdamBiasCorrection

/-- Exact `Adam` bias-correction multiplier relating bias-corrected and raw `ε = 0` steps:
`adamwBiasCoord β₁ β₂ 0 g t = adamBiasFactor β₁ β₂ t * adamwRawCoord β₁ β₂ 0 g t`. -/
noncomputable def adamBiasFactor (β₁ β₂ : ℝ) (t : ℕ) : ℝ :=
  Real.sqrt (1 - β₂ ^ t) / (1 - β₁ ^ t)

/-- Closed-form EMA of a constant sequence `g_k ≡ g`: `emaIter β 0 (fun _ => g) t = (1 - β^t) * g`. -/
lemma emaIter_zero_const (β g : ℝ) (hβ : β ≠ 1) (t : ℕ) :
    emaIter β 0 (fun _ => g) t = (1 - β ^ t) * g := by
  rw [emaIter_zero_eq_sum]
  have hsum : ∑ k ∈ Finset.range t, β ^ (t - 1 - k) = ∑ j ∈ Finset.range t, β ^ j := by
    refine Finset.sum_bij (fun k _ => t - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; dsimp only at heq; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨t - 1 - j, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
    · intro k _; rfl
  have hfact : ∑ k ∈ Finset.range t, β ^ (t - 1 - k) * g = (∑ j ∈ Finset.range t, β ^ j) * g := by
    rw [← Finset.sum_mul, hsum]
  rw [hfact, geom_sum_eq hβ]
  have hne : β - 1 ≠ 0 := sub_ne_zero.mpr hβ
  have hneg : (1 - β) * ((β ^ t - 1) / (β - 1)) = 1 - β ^ t := by
    field_simp [hne]; ring
  calc (1 - β) * ((β ^ t - 1) / (β - 1) * g)
      = ((1 - β) * ((β ^ t - 1) / (β - 1))) * g := by ring
    _ = (1 - β ^ t) * g := by rw [hneg]

/-- **O10 Theorem 1a (Exact Zero Initialization Bias & `adamBiasFactor` Identity)**:
For any `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, and `t ≥ 1`:
1. On a constant signal `g_k ≡ g ≠ 0`, `m̂_t = g`, `v̂_t = g²`, and `adamwBiasCoord β₁ β₂ 0 g t = g / |g|`;
2. For ANY gradient history `g : ℕ → ℝ`, `adamwBiasCoord β₁ β₂ 0 g t = adamBiasFactor β₁ β₂ t * adamwRawCoord β₁ β₂ 0 g t`. -/
theorem adam_bias_correction_unbiased {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) :
    (∀ g : ℝ, g ≠ 0 →
      emaIter β₁ 0 (fun _ => g) t / (1 - β₁ ^ t) = g ∧
      emaIter β₂ 0 (fun _ => g ^ 2) t / (1 - β₂ ^ t) = g ^ 2 ∧
      adamwBiasCoord β₁ β₂ 0 (fun _ => g) t = g / |g|) ∧
    (∀ g : ℕ → ℝ,
      adamwBiasCoord β₁ β₂ 0 g t = adamBiasFactor β₁ β₂ t * adamwRawCoord β₁ β₂ 0 g t) := by
  have hp1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 (by omega)
  have hp2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0 hβ₂1 (by omega)
  have hd1 : 0 < 1 - β₁ ^ t := by linarith
  have hd2 : 0 < 1 - β₂ ^ t := by linarith
  refine ⟨fun g hg => ?_, fun g => ?_⟩
  · have hm : emaIter β₁ 0 (fun _ => g) t / (1 - β₁ ^ t) = g := by
      rw [emaIter_zero_const β₁ g (ne_of_lt hβ₁1) t]; field_simp [hd1.ne']
    have hv : emaIter β₂ 0 (fun _ => g ^ 2) t / (1 - β₂ ^ t) = g ^ 2 := by
      rw [emaIter_zero_const β₂ (g ^ 2) (ne_of_lt hβ₂1) t]; field_simp [hd2.ne']
    refine ⟨hm, hv, ?_⟩
    unfold adamwBiasCoord
    rw [hm, hv, add_zero, Real.sqrt_sq_eq_abs]
  · unfold adamwBiasCoord adamwRawCoord adamBiasFactor
    rw [add_zero, add_zero, Real.sqrt_div' _ hd2.le]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

/-- **O10 Theorem 1b (Exact `adamBiasFactor` Sub-Unity/Overshoot Criterion & `t → ∞` Limit)**:
For `0 ≤ β₁ < 1`, `0 ≤ β₂ < 1`, and `t ≥ 1`:
1. `adamBiasFactor β₁ β₂ t ≤ 1 ↔ 1 - β₂ ^ t ≤ (1 - β₁ ^ t) ^ 2` (exact damping boundary);
2. `1 < adamBiasFactor β₁ β₂ t ↔ (1 - β₁ ^ t) ^ 2 < 1 - β₂ ^ t` (exact overshoot boundary);
3. At `t = 1`, `adamBiasFactor β₁ β₂ 1 = √(1 - β₂) / (1 - β₁)`;
4. As `t → ∞`, `adamBiasFactor β₁ β₂ t → 1`! -/
theorem adam_bias_factor_dichotomy {β₁ β₂ : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    (∀ t : ℕ, 1 ≤ t →
      (adamBiasFactor β₁ β₂ t ≤ 1 ↔ 1 - β₂ ^ t ≤ (1 - β₁ ^ t) ^ 2) ∧
      (1 < adamBiasFactor β₁ β₂ t ↔ (1 - β₁ ^ t) ^ 2 < 1 - β₂ ^ t)) ∧
    adamBiasFactor β₁ β₂ 1 = Real.sqrt (1 - β₂) / (1 - β₁) ∧
    Tendsto (adamBiasFactor β₁ β₂) atTop (nhds 1) := by
  refine ⟨fun t ht => ?_, by simp [adamBiasFactor], ?_⟩
  · have hp1 : β₁ ^ t < 1 := pow_lt_one₀ hβ₁0 hβ₁1 (by omega)
    have hp2 : β₂ ^ t < 1 := pow_lt_one₀ hβ₂0 hβ₂1 (by omega)
    have hd1 : 0 < 1 - β₁ ^ t := by linarith
    have hd2 : 0 ≤ 1 - β₂ ^ t := by linarith
    unfold adamBiasFactor
    constructor
    · rw [div_le_one hd1]
      exact ⟨fun h => by have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2; rwa [Real.sq_sqrt hd2] at this,
             fun h => by have := Real.sqrt_le_sqrt h; rwa [Real.sqrt_sq hd1.le] at this⟩
    · rw [one_lt_div hd1]
      constructor
      · intro h
        have hlt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 - β₂ ^ t)]) h
        rwa [Real.sq_sqrt hd2] at hlt
      · intro h
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) h
        rwa [Real.sqrt_sq hd1.le] at hlt
  · have ht1 : Tendsto (fun t : ℕ => 1 - β₁ ^ t) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₁0 hβ₁1)
    have ht2 : Tendsto (fun t : ℕ => 1 - β₂ ^ t) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hβ₂0 hβ₂1)
    simp only [sub_zero] at ht1 ht2
    have hsqrt : Tendsto (fun t : ℕ => Real.sqrt (1 - β₂ ^ t)) atTop (nhds (Real.sqrt 1)) :=
      (Real.continuous_sqrt.tendsto 1).comp ht2
    rw [Real.sqrt_one] at hsqrt
    have hdiv := hsqrt.div ht1 one_ne_zero
    simpa [adamBiasFactor] using hdiv

end AdamBiasCorrection

/-! ### 2. Loshchilov–Hutter (2019) Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence -/

section CoupledL2VsAdamW

/-- Single coordinate update of `Adam` with coupled `L₂` regularization `(lam2 / 2) w²`. -/
noncomputable def coupledL2Update (η lam2 w g s : ℝ) : ℝ :=
  w - η * ((g + lam2 * w) / s)

/-- Single coordinate update of decoupled `AdamW` with weight decay `lamW`. -/
noncomputable def decoupledAdamWUpdate (η lamW w g s : ℝ) : ℝ :=
  (1 - η * lamW) * w - η * (g / s)

/-- **O10 Theorem 2 (Exact Coupled-`L₂` vs. Decoupled-`AdamW` Non-Equivalence)**:
1. For any coordinate with `η ≠ 0`, `w ≠ 0`, `s ≠ 0`, coupled `L₂` matches decoupled `AdamW`
   **if and only if** `lam2 = s * lamW`;
2. **Global Impossibility**: whenever two nonzero coordinates have distinct positive adaptive scales
   `s i ≠ s j` and `η > 0, lamW > 0`, NO single scalar `lam2 : ℝ` can match `AdamW` on both!
3. **Anisotropic Shrinkage Distortion**: for `η > 0, lam2 > 0, 0 < s i < s j`, the effective
   shrinkage rate `η * lam2 / s j` on the high-gradient/high-curvature coordinate is **strictly smaller**
   than `η * lam2 / s i` on the small-gradient coordinate!
4. **Diagonal Quadratic Curvature Law**: at steady-state `s_i = h_i |w_i|` (`h_i > 0, w_i ≠ 0`),
   coupled `L₂` shrinks at effective rate `η * lam2 / (h_i |w_i|)` inversely proportional to curvature `h_i`! -/
theorem adamw_vs_coupledL2_exact_and_impossibility {d : ℕ}
    (η lamW : ℝ) (w g s : Fin d → ℝ) :
    (∀ (lam2 : ℝ) (i : Fin d), η ≠ 0 → w i ≠ 0 → s i ≠ 0 →
      (coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ↔
        lam2 = s i * lamW)) ∧
    (∀ (i j : Fin d), 0 < η → 0 < lamW → w i ≠ 0 → w j ≠ 0 → 0 < s i → 0 < s j → s i ≠ s j →
      ¬ ∃ lam2 : ℝ,
        coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ∧
        coupledL2Update η lam2 (w j) (g j) (s j) = decoupledAdamWUpdate η lamW (w j) (g j) (s j)) ∧
    (∀ (lam2 : ℝ) (i j : Fin d), 0 < η → 0 < lam2 → 0 < s i → s i < s j →
      η * lam2 / s j < η * lam2 / s i) ∧
    (∀ (h : Fin d → ℝ) (lam2 : ℝ) (i : Fin d), 0 < h i → w i ≠ 0 →
      coupledL2Update η lam2 (w i) (h i * w i) (h i * |w i|) =
        (1 - η * lam2 / (h i * |w i|)) * w i - η * (w i / |w i|)) := by
  have hiff : ∀ (lam2 : ℝ) (i : Fin d), η ≠ 0 → w i ≠ 0 → s i ≠ 0 →
      (coupledL2Update η lam2 (w i) (g i) (s i) = decoupledAdamWUpdate η lamW (w i) (g i) (s i) ↔
        lam2 = s i * lamW) := by
    intro lam2 i hη hwi hsi
    unfold coupledL2Update decoupledAdamWUpdate
    constructor
    · intro heq
      have hsub : η * (lam2 * w i / s i) = η * lamW * w i := by
        have hsp : (g i + lam2 * w i) / s i = g i / s i + lam2 * w i / s i := add_div _ _ _
        rw [hsp] at heq; linarith
      have hmul : η * w i * (lam2 / s i - lamW) = 0 := by
        calc η * w i * (lam2 / s i - lamW)
            = η * (lam2 * w i / s i) - η * lamW * w i := by ring
          _ = 0 := by linarith
      have hzero : lam2 / s i - lamW = 0 :=
        (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hη hwi)
      have hdiv : lam2 / s i = lamW := sub_eq_zero.mp hzero
      field_simp [hsi] at hdiv
      linarith
    · intro hlam
      subst hlam
      have hsp : (g i + s i * lamW * w i) / s i = g i / s i + lamW * w i := by
        field_simp [hsi]
      rw [hsp]; ring
  refine ⟨hiff, ?_, ?_, ?_⟩
  · intro i j hη hlamW hwi hwj hsi hsj hne ⟨lam2, hi, hj⟩
    have h1 : lam2 = s i * lamW := (hiff lam2 i hη.ne' hwi hsi.ne').mp hi
    have h2 : lam2 = s j * lamW := (hiff lam2 j hη.ne' hwj hsj.ne').mp hj
    have heq : s i * lamW = s j * lamW := h1.symm.trans h2
    exact hne (mul_right_cancel₀ hlamW.ne' heq)
  · intro lam2 i j hη hlam2 hsi hsij
    exact div_lt_div_of_pos_left (mul_pos hη hlam2) hsi hsij
  · intro h lam2 i hhi hwi
    unfold coupledL2Update
    have hs_ne : h i * |w i| ≠ 0 := mul_ne_zero hhi.ne' (abs_ne_zero.mpr hwi)
    field_simp [hs_ne, hhi.ne']
    ring

end CoupledL2VsAdamW

/-! ### 3. Sharpness-Aware Minimization (`SAM`, Foret et al. 2021) -/

section SAMGeometry

/-- Euclidean squared norm `∑_i v_i²` on `Fin d → ℝ`. -/
def vecL2Sq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- Euclidean `ℓ₂` norm `√(∑_i v_i²)` on `Fin d → ℝ`. -/
noncomputable def vecL2 {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (vecL2Sq v)

/-- `ℓ₁` norm `∑_i |v_i|` on `Fin d → ℝ`. -/
def vecL1 {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, |v i|

/-- Standard inner product `∑_i u_i v_i` on `Fin d → ℝ`. -/
def vecDot {d : ℕ} (u v : Fin d → ℝ) : ℝ := ∑ i : Fin d, u i * v i

/-- **O10 Theorem 3a (`SAM` Exact `ℓ₂` Dual-Norm Perturbation)**:
For ANY `ρ ≥ 0` and `g : Fin d → ℝ`:
1. Every perturbation `δ` with `vecL2Sq δ ≤ ρ²` satisfies `vecDot g δ ≤ ρ * vecL2 g`;
2. Whenever `0 < vecL2 g`, `δ* := (ρ / vecL2 g) • g` lies on the exact sphere `vecL2Sq δ* = ρ²`
   and attains `vecDot g δ* = ρ * vecL2 g`! -/
theorem sam_l2_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, vecL2Sq δ ≤ ρ ^ 2 → vecDot g δ ≤ ρ * vecL2 g) ∧
    (0 < vecL2 g →
      let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
      vecL2Sq δstar = ρ ^ 2 ∧ vecDot g δstar = ρ * vecL2 g) := by
  have hgnn : 0 ≤ vecL2Sq g := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · intro δ hδ
    have hcs : (vecDot g δ) ^ 2 ≤ vecL2Sq g * vecL2Sq δ :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g δ
    have hbd : (vecDot g δ) ^ 2 ≤ (ρ * vecL2 g) ^ 2 := by
      calc (vecDot g δ) ^ 2
          ≤ vecL2Sq g * vecL2Sq δ := hcs
        _ ≤ vecL2Sq g * ρ ^ 2 := mul_le_mul_of_nonneg_left hδ hgnn
        _ = (ρ * vecL2 g) ^ 2 := by rw [mul_pow, vecL2, Real.sq_sqrt hgnn]; ring
    have hrhs_nn : 0 ≤ ρ * vecL2 g := mul_nonneg hρ (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (vecDot g δ - ρ * vecL2 g)]
  · intro hgpos
    dsimp only
    have hsq_eq : vecL2 g ^ 2 = vecL2Sq g := Real.sq_sqrt hgnn
    constructor
    · unfold vecL2Sq
      calc ∑ i : Fin d, (ρ / vecL2 g * g i) ^ 2
          = (ρ / vecL2 g) ^ 2 * vecL2Sq g := by
              rw [vecL2Sq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ρ ^ 2 := by
              rw [div_pow, hsq_eq]
              have hne : vecL2Sq g ≠ 0 := by rw [← hsq_eq]; exact pow_ne_zero 2 hgpos.ne'
              field_simp [hne]
    · unfold vecDot
      calc ∑ i : Fin d, g i * (ρ / vecL2 g * g i)
          = (ρ / vecL2 g) * vecL2Sq g := by
              rw [vecL2Sq, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = ρ * vecL2 g := by
              rw [← hsq_eq]; field_simp [hgpos.ne']

/-- **O10 Theorem 3b (`SignSAM` Exact `ℓ_∞ ↔ ℓ₁` Dual-Norm Perturbation)**:
For ANY `ρ ≥ 0` and `g : Fin d → ℝ`, every `δ` with `∀ i, |δ i| ≤ ρ` satisfies
`vecDot g δ ≤ ρ * vecL1 g`, attained exactly by `δ*_i = if 0 ≤ g i then ρ else -ρ`! -/
theorem sam_linf_dual_perturbation {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (g : Fin d → ℝ) :
    (∀ δ : Fin d → ℝ, (∀ i, |δ i| ≤ ρ) → vecDot g δ ≤ ρ * vecL1 g) ∧
    (let δstar : Fin d → ℝ := fun i => if 0 ≤ g i then ρ else -ρ
     (∀ i, |δstar i| ≤ ρ) ∧ vecDot g δstar = ρ * vecL1 g) := by
  constructor
  · intro δ hδ
    unfold vecDot vecL1
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc g i * δ i
        ≤ |g i * δ i| := le_abs_self _
      _ = |g i| * |δ i| := abs_mul _ _
      _ ≤ |g i| * ρ := mul_le_mul_of_nonneg_left (hδ i) (abs_nonneg _)
      _ = ρ * |g i| := mul_comm _ _
  · dsimp only
    constructor
    · intro i
      split_ifs <;> simp [abs_of_nonneg hρ]
    · unfold vecDot vecL1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : 0 ≤ g i
      · simp [hi, abs_of_nonneg hi]; ring
      · have hneg : g i < 0 := lt_of_not_ge hi
        simp [hi, abs_of_neg hneg]; ring

/-- Diagonal quadratic objective `L_H(w) = (1/2) ∑_i h_i w_i²`. -/
noncomputable def diagQuadLoss {d : ℕ} (h w : Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, h i * (w i) ^ 2

/-- **O10 Theorem 3c (`SAM` Exact Diagonal Quadratic Expansion & Sharp-Mode Amplification)**:
For `h_i ≥ 0`, gradient `g_i = h_i w_i` with `0 < ‖g‖₂`, and `ρ ≥ 0`:
1. Exact closed-form perturbed objective:
   `L_H(w + δ*(g)) = L_H(w) + ρ ‖g‖₂ + (ρ² / 2) * (∑_i h_i³ w_i²) / ‖g‖₂²`;
2. **Strict Sharp-Mode Gradient Amplification**: for any two modes `i, j` with `0 < h j < h i` and
   `ρ > 0`, `SAM`'s perturbed gradient multiplier `1 + ρ h_i / ‖g‖₂` strictly exceeds
   `1 + ρ h_j / ‖g‖₂`, so the effective gradient ratio is strictly amplified toward suppressing
   the sharper direction `i`! -/
theorem sam_quadratic_curvature_regularization {d : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h w : Fin d → ℝ) :
    let g : Fin d → ℝ := fun i => h i * w i
    let δstar : Fin d → ℝ := fun i => (ρ / vecL2 g) * g i
    (0 < vecL2 g →
      diagQuadLoss h (fun i => w i + δstar i) =
        diagQuadLoss h w + ρ * vecL2 g +
          (ρ ^ 2 / 2) * (∑ i : Fin d, (h i) ^ 3 * (w i) ^ 2) / (vecL2 g) ^ 2) ∧
    (0 < ρ → 0 < vecL2 g → ∀ i j : Fin d, 0 < h j → h j < h i →
      h i / h j < (h i * (1 + ρ * h i / vecL2 g)) / (h j * (1 + ρ * h j / vecL2 g))) := by
  intro g δstar
  constructor
  · intro hgpos
    have hgnn : 0 ≤ vecL2Sq g := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq_eq : (vecL2 g) ^ 2 = vecL2Sq g := Real.sq_sqrt hgnn
    have hexp : ∀ i : Fin d, h i * (w i + δstar i) ^ 2 =
        h i * (w i) ^ 2 + 2 * (g i * δstar i) + h i * (δstar i) ^ 2 := fun i => by
      dsimp only [g]; ring
    unfold diagQuadLoss
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin : ∑ i : Fin d, g i * δstar i = ρ * vecL2 g :=
      ((sam_l2_dual_perturbation hρ g).2 hgpos).2
    have hquad : ∑ i : Fin d, h i * (δstar i) ^ 2 =
        ρ ^ 2 * (∑ i : Fin d, (h i) ^ 3 * (w i) ^ 2) / (vecL2 g) ^ 2 := by
      have hterm : ∀ i : Fin d, h i * (δstar i) ^ 2 =
          (ρ ^ 2 / (vecL2 g) ^ 2) * ((h i) ^ 3 * (w i) ^ 2) := fun i => by
        dsimp only [δstar, g]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      ring
    rw [hlin, hquad]
    ring
  · intro hρpos hgpos i j hhj hhij
    have hden_j : 0 < 1 + ρ * h j / vecL2 g := by positivity
    have hnum_gt : 1 + ρ * h j / vecL2 g < 1 + ρ * h i / vecL2 g := by
      have h1 : ρ * h j < ρ * h i := mul_lt_mul_of_pos_left hhij hρpos
      linarith [div_lt_div_of_pos_right h1 hgpos]
    have hratio : 1 < (1 + ρ * h i / vecL2 g) / (1 + ρ * h j / vecL2 g) :=
      (one_lt_div hden_j).mpr hnum_gt
    have hhi_pos : 0 < h i := lt_trans hhj hhij
    have hpos : 0 < h i / h j := div_pos hhi_pos hhj
    calc h i / h j
        = (h i / h j) * 1 := (mul_one _).symm
      _ < (h i / h j) * ((1 + ρ * h i / vecL2 g) / (1 + ρ * h j / vecL2 g)) :=
            mul_lt_mul_of_pos_left hratio hpos
      _ = (h i * (1 + ρ * h i / vecL2 g)) / (h j * (1 + ρ * h j / vecL2 g)) := by
            field_simp [hhj.ne', hden_j.ne']

end SAMGeometry

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **O10 Concrete Witnesses**:
1. **`Adam` bias-correction at `t = 1`**:
   - Standard `(9/10, 999/1000)` gives safe damping `adamBiasFactor < 1`;
   - `(9/10, 1/2)` gives overshoot `adamBiasFactor > 1`;
   - **Refutes naive `β₁ < √β₂` criterion**: `(19/20, 99/100)` satisfies `β₁ < √β₂`, yet
     `adamBiasFactor (19/20) (99/100) 1 = 2 > 1`!
2. **`d = 2` (`s = (1, 10)`) `AdamW ≠ Adam+L2` impossibility** & `10×` decay distortion;
3. **`d = 2` (`H = diag(10, 1), w = (1, 1), ρ = 1`) `SAM` exact values** (`L = 11/2`, `‖g‖₂ = √101`,
   `L_SAM = 11/2 + √101 + 1001/202`, `SignSAM` attainment `= 11`, and strict sharpness amplification!). -/
theorem adam_l2_sam_o10_witness :
    (adamBiasFactor (9 / 10) (999 / 1000) 1 < 1 ∧
     1 < adamBiasFactor (9 / 10) (1 / 2) 1 ∧
     ((19 / 20 : ℝ) < Real.sqrt (99 / 100) ∧ adamBiasFactor (19 / 20) (99 / 100) 1 = 2)) ∧
    (let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun _ => 1
     let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 10
     (¬ ∃ lam2 : ℝ,
       coupledL2Update (1 / 10) lam2 (w 0) (g 0) (s 0) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 0) (g 0) (s 0) ∧
       coupledL2Update (1 / 10) lam2 (w 1) (g 1) (s 1) =
         decoupledAdamWUpdate (1 / 10) (1 / 10) (w 1) (g 1) (s 1)) ∧
     ((1 / 10 : ℝ) * (1 / 10) / s 0 = 10 * ((1 / 10 : ℝ) * (1 / 10) / s 1))) ∧
    (let h : Fin 2 → ℝ := fun i => match i with | 0 => 10 | 1 => 1
     let w : Fin 2 → ℝ := fun _ => 1
     let g : Fin 2 → ℝ := fun i => h i * w i
     let δstar : Fin 2 → ℝ := fun i => (1 / vecL2 g) * g i
     diagQuadLoss h w = 11 / 2 ∧
     vecL2 g = Real.sqrt 101 ∧
     diagQuadLoss h (fun i => w i + δstar i) = 11 / 2 + Real.sqrt 101 + 1001 / 202 ∧
     vecL1 g = 11 ∧
     10 < (10 * (1 + 10 / vecL2 g)) / (1 * (1 + 1 / vecL2 g))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [adamBiasFactor, pow_one, pow_one, div_lt_one (by norm_num)]
      have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 999 / 1000)
        (by norm_num : (1 : ℝ) - 999 / 1000 < (1 / 10) ^ 2)
      rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)] at h
      linarith
    · have h := ((adam_bias_factor_dichotomy (β₁ := 9 / 10) (β₂ := 1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 1 le_rfl).2
      exact h.mpr (by norm_num)
    · have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ (19 / 20) ^ 2)
        (by norm_num : (19 / 20 : ℝ) ^ 2 < 99 / 100)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 20)] at h
    · rw [adamBiasFactor, pow_one, pow_one]
      have hrt : Real.sqrt (1 - 99 / 100 : ℝ) = 1 / 10 := by
        rw [show (1 - 99 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hrt]; norm_num
  · dsimp only
    let w : Fin 2 → ℝ := fun _ => 1
    let g : Fin 2 → ℝ := fun _ => 1
    let s : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 10
    refine ⟨(adamw_vs_coupledL2_exact_and_impossibility (1 / 10) (1 / 10) w g s).2.1 0 1
      (by norm_num) (by norm_num) (by norm_num [w]) (by norm_num [w])
      (by norm_num [s]) (by norm_num [s]) (by norm_num [s]), by norm_num [s]⟩
  · dsimp only
    let h : Fin 2 → ℝ := fun i => match i with | 0 => 10 | 1 => 1
    let w : Fin 2 → ℝ := fun _ => 1
    let g : Fin 2 → ℝ := fun i => h i * w i
    let δstar : Fin 2 → ℝ := fun i => (1 / vecL2 g) * g i
    have hL : diagQuadLoss h w = 11 / 2 := by
      unfold diagQuadLoss; rw [Fin.sum_univ_two]; norm_num [h, w]
    have hgsq : vecL2Sq g = 101 := by
      unfold vecL2Sq; rw [Fin.sum_univ_two]; norm_num [g, h, w]
    have hg : vecL2 g = Real.sqrt 101 := by unfold vecL2; rw [hgsq]
    have hgpos : 0 < vecL2 g := by rw [hg]; exact Real.sqrt_pos.mpr (by norm_num)
    have hcub : ∑ i : Fin 2, (h i) ^ 3 * (w i) ^ 2 = 1001 := by
      rw [Fin.sum_univ_two]; norm_num [h, w]
    have hsam := (sam_quadratic_curvature_regularization (ρ := 1) (by norm_num) h w)
    have hL_sam : diagQuadLoss h (fun i => w i + δstar i) = 11 / 2 + Real.sqrt 101 + 1001 / 202 := by
      have h1 := hsam.1 hgpos
      dsimp only at h1
      rw [h1, hL, hcub, hg, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 101)]
      norm_num
    have hl1 : vecL1 g = 11 := by
      unfold vecL1; rw [Fin.sum_univ_two]; norm_num [g, h, w]
    have hamp := hsam.2 (by norm_num) hgpos 0 1 (by norm_num [h]) (by norm_num [h])
    refine ⟨hL, hg, hL_sam, hl1, ?_⟩
    simpa [h, w, g, mul_one, one_mul] using hamp

end TheoryLab.NNSubRiemannian
