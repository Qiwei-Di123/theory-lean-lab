import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M39SampleBatchPosteriorPolar
import TheoryLab.NNSubRiemannian.M37WidePolarGeneralTarget

/-!
# M39-R (`M-1` | `M39 × M37-R × O46` | Motivated by `P01`):
# Unconditional General `(m, n)` Same-Batch Covariance Posterior Polar `FULL_TARGET`

Upgrades `M39SampleBatchPosteriorPolar`'s conditional localization and wide-matrix strict
downward correction theorems to **unconditional `FULL_TARGET`** under genuine Mathlib
`stdGaussMeasure` for **arbitrary** `1 ≤ n ≤ m` (tall/square) and **arbitrary** `1 ≤ m < n`
(wide), arbitrary `N ≥ 1`, arbitrary `X : Matrix (Fin n) (Fin N) ℝ` with SPD sample covariance
`S = (1/N) X Xᵀ = Q diag(s) Qᵀ` (non-scalar `s_j > 0`), and arbitrary `σ_w, σ_ε > 0`:

1. **Exact Pairwise Shrinkage Extrema & Strict Cauchy–Comonotone Lemma**
   (`pMinEig`, `pMaxEig`, `cauchy_comonotone_pos_of_offdiag`):
   - `0 < pMinEig s δ ≤ pMaxEig s δ < 1`;
   - For all `a ≥ b + pMaxEig s δ`, `tauEig s_j δ b a` is comonotone with `log s_j`
     (strictly increasing for `a > b + pMaxEig s δ`); for all `a ≤ b + pMinEig s δ`,
     it is antitone (strictly decreasing for `a < b + pMinEig s δ`);
   - Reuses `M39.cauchy_comonotone_nonneg` + diagonal-block commutation to prove **strict**
     positivity whenever `σ` separates a nonzero off-diagonal entry of the spectral cut `proj p₀`.
2. **Surjective `sameBatchG` Pullback of Polynomial Nullity**:
   - Because `S ≻ 0` and `σ_w > 0`, `z ↦ sameBatchG X σ_w σ_ε z` is surjective onto `ℝ^{m × n}`,
     so every nonzero `MvPolynomial (Fin (m * n)) ℝ` is nonzero `stdGaussMeasure`-a.e.
   - Immediately yields full row/column rank, wide eigenspace mixing `(Qᵀ Π_a Q)_{ij} ≠ 0`,
     and tall Gram off-diagonal mixing `(Qᵀ (Gᵀ G) Q)_{ij} ≠ 0` `stdGaussMeasure`-a.e.!
3. **Exact Pointwise & Dominated-Convergence Derivatives (`O46.hasFDerivAt_spdSqrt_comp`)**:
   - Unified algebraic formula for **both** wide (`1 ≤ m < n`, padding `σ_i = 0` for `i ≥ m`)
     and tall/square (`1 ≤ n ≤ m`, `σ_i > 0` for all `i`):
     `d/da ⟨B₀, P_a⟩_F = -½ ∑_{i,j ∈ Fin n} ((σ_i - σ_j)² / (σ_i + σ_j)) T̃_{ij} L̃_{ji}`!
   - Integrable envelope `|f'(z, a)| ≤ C · frobNorm (G z)` (zero `(det G)⁻¹` singularity!).
   - Exact wide `b > 0` curvature-cost derivative `g_N'(a) > 0` via
     `M39.wide_same_batch_curvature_cost_hasDerivAt`.
4. **Unconditional `FULL_TARGET` Theorems**:
   - `m39_tall_square_gaussian_full_target` (`1 ≤ n ≤ m`, all `b : ℝ`: `a* ∈ [b + p_-, b + p_+]`);
   - `m39_wide_gaussian_full_target` (`1 ≤ m < n`, `b > 0`: `a* < b + p_+` strictly for BOTH
     fixed `h > 0` and LR-optimized expected risk; `b = 0`: `a* ∈ [p_-, p_+]`).
-/

namespace TheoryLab.NNSubRiemannian.M39SameBatchGeneral

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe
open TheoryLab.NNSubRiemannian.M37WidePolarRisk
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.M37WidePolarGeneral
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.Support.AnalyticNullity

/-! ### 1. Shrinkage Exponent Extrema & Strict Cauchy–Comonotone Positivity -/

/-- Pairwise log-shrinkage slope `log((s₂ + δ) / (s₁ + δ)) / log(s₂ / s₁)` for `0 < s₁ < s₂`. -/
noncomputable def pairShrinkSlope (s₁ s₂ δ : ℝ) : ℝ :=
  Real.log ((s₂ + δ) / (s₁ + δ)) / Real.log (s₂ / s₁)

lemma pairShrinkSlope_pos_and_lt_one {s₁ s₂ δ : ℝ} (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    0 < pairShrinkSlope s₁ s₂ δ ∧ pairShrinkSlope s₁ s₂ δ < 1 := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ h12
  have hden : 0 < Real.log (s₂ / s₁) := Real.log_pos ((one_lt_div hs₁).mpr h12)
  have hrat_gt1 : 1 < (s₂ + δ) / (s₁ + δ) := (one_lt_div (by linarith)).mpr (by linarith)
  have hrat_lt : (s₂ + δ) / (s₁ + δ) < s₂ / s₁ := by
    rw [div_lt_div_iff₀ (by linarith) hs₁]; nlinarith
  have hnum_pos : 0 < Real.log ((s₂ + δ) / (s₁ + δ)) := Real.log_pos hrat_gt1
  have hnum_lt : Real.log ((s₂ + δ) / (s₁ + δ)) < Real.log (s₂ / s₁) :=
    Real.log_lt_log (by positivity) hrat_lt
  exact ⟨div_pos hnum_pos hden, (div_lt_one hden).mpr hnum_lt⟩

lemma tauEig_lt_iff_gt_pairShrinkSlope {s₁ s₂ δ b a : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    tauEig s₁ δ b a < tauEig s₂ δ b a ↔ b + pairShrinkSlope s₁ s₂ δ < a := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ h12
  have hden : 0 < Real.log (s₂ / s₁) := Real.log_pos ((one_lt_div hs₁).mpr h12)
  unfold tauEig pairShrinkSlope
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have heq : (s₁ ^ (a - b) * (s₂ + δ) < s₂ ^ (a - b) * (s₁ + δ)) ↔
      (s₂ + δ) / (s₁ + δ) < (s₂ / s₁) ^ (a - b) := by
    rw [Real.div_rpow hs₂.le hs₁.le, div_lt_div_iff₀ (by linarith) (Real.rpow_pos_of_pos hs₁ _)]
    constructor <;> intro h <;> linarith
  rw [heq, Real.rpow_def_of_pos (div_pos hs₂ hs₁)]
  have hrat_pos : 0 < (s₂ + δ) / (s₁ + δ) := div_pos (by linarith) (by linarith)
  have hlog_iff : (s₂ + δ) / (s₁ + δ) < Real.exp (Real.log (s₂ / s₁) * (a - b)) ↔
      Real.log ((s₂ + δ) / (s₁ + δ)) < Real.log (s₂ / s₁) * (a - b) := by
    constructor <;> intro h
    · have := Real.log_lt_log hrat_pos h; rwa [Real.log_exp] at this
    · have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log hrat_pos] at this
  rw [hlog_iff]
  constructor
  · intro h; have := (div_lt_iff₀ hden).mpr (by linarith : Real.log ((s₂ + δ) / (s₁ + δ)) < (a - b) * Real.log (s₂ / s₁)); linarith
  · intro h; have := (div_lt_iff₀ hden).mp (by linarith : Real.log ((s₂ + δ) / (s₁ + δ)) / Real.log (s₂ / s₁) < a - b); linarith

lemma tauEig_gt_iff_lt_pairShrinkSlope {s₁ s₂ δ b a : ℝ}
    (hs₁ : 0 < s₁) (h12 : s₁ < s₂) (hδ : 0 < δ) :
    tauEig s₂ δ b a < tauEig s₁ δ b a ↔ a < b + pairShrinkSlope s₁ s₂ δ := by
  have hs₂ : 0 < s₂ := lt_trans hs₁ h12
  have hden : 0 < Real.log (s₂ / s₁) := Real.log_pos ((one_lt_div hs₁).mpr h12)
  unfold tauEig pairShrinkSlope
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have heq : (s₂ ^ (a - b) * (s₁ + δ) < s₁ ^ (a - b) * (s₂ + δ)) ↔
      (s₂ / s₁) ^ (a - b) < (s₂ + δ) / (s₁ + δ) := by
    rw [Real.div_rpow hs₂.le hs₁.le, div_lt_div_iff₀ (Real.rpow_pos_of_pos hs₁ _) (by linarith)]
    constructor <;> intro h <;> linarith
  rw [heq, Real.rpow_def_of_pos (div_pos hs₂ hs₁)]
  have hrat_pos : 0 < (s₂ + δ) / (s₁ + δ) := div_pos (by linarith) (by linarith)
  have hlog_iff : Real.exp (Real.log (s₂ / s₁) * (a - b)) < (s₂ + δ) / (s₁ + δ) ↔
      Real.log (s₂ / s₁) * (a - b) < Real.log ((s₂ + δ) / (s₁ + δ)) := by
    constructor <;> intro h
    · have := Real.log_lt_log (Real.exp_pos _) h; rwa [Real.log_exp] at this
    · have := Real.exp_lt_exp.mpr h; rwa [Real.exp_log hrat_pos] at this
  rw [hlog_iff]
  constructor
  · intro h; have := (lt_div_iff₀ hden).mpr (by linarith : (a - b) * Real.log (s₂ / s₁) < Real.log ((s₂ + δ) / (s₁ + δ))); linarith
  · intro h; have := (lt_div_iff₀ hden).mp (by linarith : a - b < Real.log ((s₂ + δ) / (s₁ + δ)) / Real.log (s₂ / s₁)); linarith

/-- Minimum pairwise shrinkage exponent `p_- ∈ (0, 1)` over distinct eigenvalue pairs. -/
noncomputable def pMinEig {n : ℕ} (s : Fin n → ℝ) (δ : ℝ)
    (hns : ∃ i j : Fin n, s i < s j) : ℝ :=
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => s p.1 < s p.2)
  have hPne : P.Nonempty := by
    rcases hns with ⟨i, j, hij⟩; exact ⟨(i, j), by simp [P, hij]⟩
  P.inf' hPne (fun p => pairShrinkSlope (s p.1) (s p.2) δ)

/-- Maximum pairwise shrinkage exponent `p_+ ∈ (0, 1)` over distinct eigenvalue pairs. -/
noncomputable def pMaxEig {n : ℕ} (s : Fin n → ℝ) (δ : ℝ)
    (hns : ∃ i j : Fin n, s i < s j) : ℝ :=
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => s p.1 < s p.2)
  have hPne : P.Nonempty := by
    rcases hns with ⟨i, j, hij⟩; exact ⟨(i, j), by simp [P, hij]⟩
  P.sup' hPne (fun p => pairShrinkSlope (s p.1) (s p.2) δ)

private lemma pMinEig_le {n : ℕ} {s : Fin n → ℝ} {δ : ℝ}
    (hns : ∃ i j : Fin n, s i < s j) {i j : Fin n} (hij : s i < s j) :
    pMinEig s δ hns ≤ pairShrinkSlope (s i) (s j) δ := by
  unfold pMinEig; dsimp only
  exact Finset.inf'_le (f := fun p : Fin n × Fin n => pairShrinkSlope (s p.1) (s p.2) δ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

private lemma le_pMaxEig {n : ℕ} {s : Fin n → ℝ} {δ : ℝ}
    (hns : ∃ i j : Fin n, s i < s j) {i j : Fin n} (hij : s i < s j) :
    pairShrinkSlope (s i) (s j) δ ≤ pMaxEig s δ hns := by
  unfold pMaxEig; dsimp only
  exact Finset.le_sup' (f := fun p : Fin n × Fin n => pairShrinkSlope (s p.1) (s p.2) δ)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

lemma pMin_pMax_bounds {n : ℕ} {s : Fin n → ℝ} {δ : ℝ}
    (hs : ∀ i, 0 < s i) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j) :
    0 < pMinEig s δ hns ∧ pMinEig s δ hns ≤ pMaxEig s δ hns ∧ pMaxEig s δ hns < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pMinEig; dsimp only; rw [Finset.lt_inf'_iff]
    intro p hp; exact (pairShrinkSlope_pos_and_lt_one (hs p.1) (Finset.mem_filter.mp hp).2 hδ).1
  · have hns' := hns
    rcases hns' with ⟨i, j, hij⟩
    exact (pMinEig_le hns hij).trans (le_pMaxEig hns hij)
  · unfold pMaxEig; dsimp only; rw [Finset.sup'_lt_iff]
    intro p hp; exact (pairShrinkSlope_pos_and_lt_one (hs p.1) (Finset.mem_filter.mp hp).2 hδ).2

lemma tauEig_mono_of_ge_pMax {n : ℕ} {s : Fin n → ℝ} {δ b a : ℝ}
    (hs : ∀ i, 0 < s i) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (ha : b + pMaxEig s δ hns ≤ a) {i j : Fin n} (hij : s i ≤ s j) :
    tauEig (s i) δ b a ≤ tauEig (s j) δ b a := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · simp [heq]
  · have hle := le_pMaxEig (δ := δ) hns hlt
    by_contra hgt; push_neg at hgt
    have := (tauEig_gt_iff_lt_pairShrinkSlope (hs i) hlt hδ).mp hgt
    linarith

lemma tauEig_strict_of_gt_pMax {n : ℕ} {s : Fin n → ℝ} {δ b a : ℝ}
    (hs : ∀ i, 0 < s i) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (ha : b + pMaxEig s δ hns < a) {i j : Fin n} (hlt : s i < s j) :
    tauEig (s i) δ b a < tauEig (s j) δ b a := by
  have hle := le_pMaxEig (δ := δ) hns hlt
  exact (tauEig_lt_iff_gt_pairShrinkSlope (hs i) hlt hδ).mpr (by linarith)

lemma tauEig_anti_of_le_pMin {n : ℕ} {s : Fin n → ℝ} {δ b a : ℝ}
    (hs : ∀ i, 0 < s i) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (ha : a ≤ b + pMinEig s δ hns) {i j : Fin n} (hij : s i ≤ s j) :
    tauEig (s j) δ b a ≤ tauEig (s i) δ b a := by
  rcases eq_or_lt_of_le hij with heq | hlt
  · simp [heq]
  · have hle := pMinEig_le (δ := δ) hns hlt
    by_contra hgt; push_neg at hgt
    have := (tauEig_lt_iff_gt_pairShrinkSlope (hs i) hlt hδ).mp hgt
    linarith

lemma tauEig_strict_anti_of_lt_pMin {n : ℕ} {s : Fin n → ℝ} {δ b a : ℝ}
    (hs : ∀ i, 0 < s i) (hδ : 0 < δ) (hns : ∃ i j : Fin n, s i < s j)
    (ha : a < b + pMinEig s δ hns) {i j : Fin n} (hlt : s i < s j) :
    tauEig (s j) δ b a < tauEig (s i) δ b a := by
  have hle := pMinEig_le (δ := δ) hns hlt
  exact (tauEig_gt_iff_lt_pairShrinkSlope (hs i) hlt hδ).mpr (by linarith)

/-- **Strict** Cauchy–comonotone positivity: reusing `M39.cauchy_comonotone_nonneg`'s
Abel-summation decomposition, if `p₀.val + 1 < n` has strict gaps `τ_{p₀} < τ_{p₀+1}` and
`l_{p₀} < l_{p₀+1}`, and there exist `i₀, j₀` with `σ i₀ ≠ σ j₀` and `(proj p₀)_{i₀ j₀} ≠ 0`,
then the Cauchy quadratic sum is **strictly positive**! -/
theorem cauchy_comonotone_pos_of_cut {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l)
    (p₀ : Fin n) (hp₀ : p₀.val + 1 < n)
    (hτ_st : τ p₀ < τ ⟨p₀.val + 1, hp₀⟩) (hl_st : l p₀ < l ⟨p₀.val + 1, hp₀⟩)
    (i₀ j₀ : Fin n) (hσ_ne : σ i₀ ≠ σ j₀)
    (hcut_ne : (Wᵀ * Matrix.diagonal (fun k => if p₀ < k then (1 : ℝ) else 0) * W) i₀ j₀ ≠ 0) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 < ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
  intro Tt Lt
  -- Peel off the strictly positive `(p₀, p₀)` term by replacing `τ` and `l` with step + monotone remainder
  let step : Fin n → ℝ := fun k => if p₀ < k then (1 : ℝ) else 0
  let ετ : ℝ := τ ⟨p₀.val + 1, hp₀⟩ - τ p₀
  let εl : ℝ := l ⟨p₀.val + 1, hp₀⟩ - l p₀
  have hετ : 0 < ετ := sub_pos.mpr hτ_st
  have hεl : 0 < εl := sub_pos.mpr hl_st
  let τ' : Fin n → ℝ := fun k => τ k - ετ * step k
  let l' : Fin n → ℝ := fun k => l k - εl * step k
  have hτ'_mono : Monotone τ' := fun a b hab => by
    dsimp only [τ', step]
    by_cases ha : p₀ < a
    · have hb : p₀ < b := lt_of_lt_of_le ha hab
      simp only [ha, hb, ↓reduceIte, mul_one]; linarith [hτ hab]
    · by_cases hb : p₀ < b
      · simp only [ha, hb, ↓reduceIte, mul_zero, mul_one, sub_zero]
        have ha_le : a ≤ p₀ := le_of_not_gt ha
        have hb_ge : ⟨p₀.val + 1, hp₀⟩ ≤ b := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hb))
        have h1 : τ a ≤ τ p₀ := hτ ha_le
        have h2 : τ ⟨p₀.val + 1, hp₀⟩ ≤ τ b := hτ hb_ge
        dsimp only [ετ]; linarith
      · simp only [ha, hb, ↓reduceIte, mul_zero, sub_zero]; linarith [hτ hab]
  have hl'_mono : Monotone l' := fun a b hab => by
    dsimp only [l', step]
    by_cases ha : p₀ < a
    · have hb : p₀ < b := lt_of_lt_of_le ha hab
      simp only [ha, hb, ↓reduceIte, mul_one]; linarith [hl hab]
    · by_cases hb : p₀ < b
      · simp only [ha, hb, ↓reduceIte, mul_zero, mul_one, sub_zero]
        have ha_le : a ≤ p₀ := le_of_not_gt ha
        have hb_ge : ⟨p₀.val + 1, hp₀⟩ ≤ b := Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hb))
        have h1 : l a ≤ l p₀ := hl ha_le
        have h2 : l ⟨p₀.val + 1, hp₀⟩ ≤ l b := hl hb_ge
        dsimp only [εl]; linarith
      · simp only [ha, hb, ↓reduceIte, mul_zero, sub_zero]; linarith [hl hab]
  have hstep_mono : Monotone step := fun a b hab => by
    dsimp only [step]; split_ifs with ha hb
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le ha hab) hb
    · norm_num
    · exact le_rfl
  let P0 := Wᵀ * Matrix.diagonal step * W
  let Tt' := Wᵀ * Matrix.diagonal τ' * W
  let Lt' := Wᵀ * Matrix.diagonal l' * W
  have hT_eq : Tt = Tt' + ετ • P0 := by
    dsimp only [Tt, Tt', P0]
    rw [show Matrix.diagonal τ = Matrix.diagonal τ' + ετ • Matrix.diagonal step by
      ext i j; by_cases h : i = j <;> simp [h, τ']]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hL_eq : Lt = Lt' + εl • P0 := by
    dsimp only [Lt, Lt', P0]
    rw [show Matrix.diagonal l = Matrix.diagonal l' + εl • Matrix.diagonal step by
      ext i j; by_cases h : i = j <;> simp [h, l']]
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 := cauchy_comonotone_nonneg σ τ' l' W hW1 hW2 hσ hτ'_mono hl'_mono
  have h2 := cauchy_comonotone_nonneg σ τ' (fun k => εl * step k) W hW1 hW2 hσ hτ'_mono
    (fun a b hab => mul_le_mul_of_nonneg_left (hstep_mono hab) hεl.le)
  have h3 := cauchy_comonotone_nonneg σ (fun k => ετ * step k) l' W hW1 hW2 hσ
    (fun a b hab => mul_le_mul_of_nonneg_left (hstep_mono hab) hετ.le) hl'_mono
  have hP0_sym : P0 j₀ i₀ = P0 i₀ j₀ := by
    have hT : P0ᵀ = P0 := by
      dsimp only [P0]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i₀ j₀) hT
    simpa [Matrix.transpose_apply] using this
  have hP0_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * P0 i j * P0 j i := by
    have hnn : ∀ i j : Fin n, 0 ≤ ((σ i - σ j) ^ 2 / (σ i + σ j)) * P0 i j * P0 j i := fun i j => by
      have hs : P0 j i = P0 i j := by
        have hT : P0ᵀ = P0 := by
          dsimp only [P0]; simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        simpa [Matrix.transpose_apply] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hT
      rw [hs, mul_assoc]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (by linarith [hσ i, hσ j])) (mul_self_nonneg _)
    have hpos_ij : 0 < ((σ i₀ - σ j₀) ^ 2 / (σ i₀ + σ j₀)) * P0 i₀ j₀ * P0 j₀ i₀ := by
      have hsum_pos : 0 < σ i₀ + σ j₀ := by
        rcases lt_or_gt_of_ne hσ_ne with h | h <;> linarith [hσ i₀, hσ j₀]
      rw [hP0_sym, mul_assoc]
      exact mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hσ_ne)) hsum_pos)
        (mul_self_pos.mpr hcut_ne)
    exact Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => hnn i j)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hnn i₀ j) ⟨j₀, Finset.mem_univ _, hpos_ij⟩⟩
  have hsmul_eq : ∀ (c : ℝ) (f : Fin n → ℝ),
      Wᵀ * Matrix.diagonal (fun k => c * f k) * W = c • (Wᵀ * Matrix.diagonal f * W) := fun c f => by
    rw [show Matrix.diagonal (fun k => c * f k) = c • Matrix.diagonal f by
      ext i j; by_cases h : i = j <;> simp [h]]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i =
      (∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt' i j * Lt' j i) +
      (∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt' i j * (εl • P0) j i) +
      (∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * (ετ • P0) i j * Lt' j i) +
      (ετ * εl) * (∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * P0 i j * P0 j i) := by
    rw [hT_eq, hL_eq]
    have hpt : ∀ i j : Fin n,
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * (Tt' + ετ • P0) i j * (Lt' + εl • P0) j i =
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt' i j * Lt' j i +
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt' i j * (εl • P0) j i +
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * (ετ • P0) i j * Lt' j i +
        (ετ * εl) * (((σ i - σ j) ^ 2 / (σ i + σ j)) * P0 i j * P0 j i) := fun i j => by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  rw [hsmul_eq εl step] at h2
  rw [hsmul_eq ετ step] at h3
  have h4 := mul_pos (mul_pos hετ hεl) hP0_pos
  linarith

/-! ### 2. Surjective `sameBatchG` Pullback of Polynomial Nullity -/

lemma sampleCov_isSPD_of_pos_eig {n N : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    {X : Matrix (Fin n) (Fin N) ℝ} (hS : sampleCov X = orthDiag Q s) :
    IsSPD (sampleCov X) := by
  rw [hS]
  refine ⟨orthDiag_transpose Q s, fun v hv => ?_⟩
  let w := Qᵀ.mulVec v
  have hw_ne : w ≠ 0 := fun hw0 => hv <| by
    calc v = (Q * Qᵀ).mulVec v := by rw [hQ1, Matrix.one_mulVec]
      _ = Q.mulVec w := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero]
  have hq : dotProduct v ((orthDiag Q s).mulVec v) = ∑ j : Fin n, s j * w j ^ 2 := by
    change dotProduct v ((Q * Matrix.diagonal s * Qᵀ).mulVec v) = _
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hadj : dotProduct v (Q.mulVec ((Matrix.diagonal s).mulVec w)) =
        dotProduct w ((Matrix.diagonal s).mulVec w) := by
      set u := (Matrix.diagonal s).mulVec w
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, w]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hadj]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hq]
  obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by by_contra h; push_neg at h; exact hw_ne (funext h)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hs j).le (sq_nonneg _))
    ⟨j₀, Finset.mem_univ _, mul_pos (hs j₀) (sq_pos_of_ne_zero hj₀)⟩

lemma det_ne_zero_of_isSPD {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : IsSPD S) :
    S.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hp := hS.2 v hv_ne
  rw [hv0, dotProduct_zero] at hp; linarith

lemma orthDiag_inv {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hd : ∀ j, d j ≠ 0) :
    (orthDiag Q d)⁻¹ = orthDiag Q (fun j => (d j)⁻¹) := by
  have hmul : orthDiag Q d * orthDiag Q (fun j => (d j)⁻¹) = 1 := by
    rw [orthDiag_mul hQ2]
    have h1 : (fun j => d j * (d j)⁻¹) = fun _ => (1 : ℝ) := funext fun j => mul_inv_cancel₀ (hd j)
    rw [h1]; simp [orthDiag, hQ1]
  have hdet : (orthDiag Q d).det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h
    exact zero_ne_one h
  exact (Matrix.inv_eq_right_inv hmul)

lemma sameBatchG_eq_split {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (z : Fin (m * n + m * N) → ℝ) :
    sameBatchG X σ_w σ_ε z =
      gaussE σ_w z * sampleCov X - (1 / (N : ℝ)) • (gaussXi σ_ε z * Xᵀ) := by
  unfold sameBatchG sampleCov
  rw [Matrix.sub_mul, smul_sub, Matrix.mul_assoc, Matrix.mul_smul]

/-- Surjectivity of `z ↦ sameBatchG X σ_w σ_ε z` whenever `sampleCov X` is SPD and `σ_w > 0`. -/
lemma sameBatchG_surjective {m n N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X)) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ z : Fin (m * n + m * N) → ℝ, sameBatchG X σ_w σ_ε z = M := by
  let S := sampleCov X
  have hdet : S.det ≠ 0 := det_ne_zero_of_isSPD hS
  let z : Fin (m * n + m * N) → ℝ :=
    Fin.addCases
      (fun t => σ_w⁻¹ * (M * S⁻¹) (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
      (fun _ => 0)
  refine ⟨z, ?_⟩
  have hE : gaussE σ_w z = M * S⁻¹ := by
    ext i j
    simp only [gaussE, Matrix.of_apply, eIdx, z, Fin.addCases_left,
      Equiv.symm_apply_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hσw.ne', one_mul]
  have hXi : gaussXi σ_ε z = 0 := by
    ext i k
    simp only [gaussXi, Matrix.of_apply, xiIdx, z, Fin.addCases_right, mul_zero,
      Matrix.zero_apply]
  rw [sameBatchG_eq_split, hE, hXi, Matrix.zero_mul, smul_zero, sub_zero,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.mul_one]

/-- Pullback of polynomial nullity: every nonzero `MvPolynomial (Fin (m * n)) ℝ` evaluated on
`sameBatchG X σ_w σ_ε z` is nonzero `stdGaussMeasure`-a.e. -/
theorem sameBatchG_ae_mvPoly_ne_zero {m n N : ℕ} {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X))
    (p : MvPolynomial (Fin (m * n)) ℝ) (hp : p ≠ 0) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      MvPolynomial.eval (fun t => sameBatchG X σ_w σ_ε z
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p ≠ 0 := by
  let S := sampleCov X
  let Gpoly : Fin m → Fin n → MvPolynomial (Fin (m * n + m * N)) ℝ := fun i j =>
    (∑ l : Fin n, MvPolynomial.C (σ_w * S l j) * MvPolynomial.X (eIdx (N := N) i l)) -
    (∑ k : Fin N, MvPolynomial.C ((1 / (N : ℝ)) * σ_ε * X j k) * MvPolynomial.X (xiIdx (n := n) i k))
  let q : MvPolynomial (Fin (m * n + m * N)) ℝ :=
    MvPolynomial.eval₂ MvPolynomial.C
      (fun t => Gpoly (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p
  have heval_G : ∀ z (i : Fin m) (j : Fin n),
      MvPolynomial.eval z (Gpoly i j) = sameBatchG X σ_w σ_ε z i j := fun z i j => by
    rw [sameBatchG_eq_split]
    simp only [Gpoly, map_sub, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      gaussE, gaussXi, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by dsimp only [S]; ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have heval_q : ∀ z, MvPolynomial.eval z q =
      MvPolynomial.eval (fun t => sameBatchG X σ_w σ_ε z
        (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p := fun z => by
    dsimp only [q]
    have hcomp := MvPolynomial.eval₂_comp_left (MvPolynomial.eval z) MvPolynomial.C
      (fun t => Gpoly (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p
    have hC : (MvPolynomial.eval z).comp MvPolynomial.C = RingHom.id ℝ := by
      ext r; simp
    have hfun : (fun t => MvPolynomial.eval z (Gpoly (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)) =
        fun t => sameBatchG X σ_w σ_ε z (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2 :=
      funext fun t => heval_G z _ _
    change MvPolynomial.eval z (MvPolynomial.eval₂ MvPolynomial.C _ p) = _
    rw [hcomp, hC]
    exact congrArg (fun g => MvPolynomial.eval₂ (RingHom.id ℝ) g p) hfun
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hp
    apply MvPolynomial.funext
    intro v
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => v (finProdFinEquiv (i, j))
    obtain ⟨z, hz⟩ := sameBatchG_surjective (σ_ε := σ_ε) hσw hS M
    have h0 : MvPolynomial.eval z q = 0 := by rw [hq0, map_zero]
    rw [heval_q, hz] at h0
    have hv_eq : (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) = v := by
      funext t
      change v (finProdFinEquiv ((finProdFinEquiv.symm t).1, (finProdFinEquiv.symm t).2)) = v t
      rw [Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hv_eq] at h0
    exact h0.trans (map_zero _).symm
  have hnull := stdGaussMeasure_mvPoly_zero_null q hq_ne
  rw [ae_iff]
  have hset : {z | ¬ MvPolynomial.eval (fun t => sameBatchG X σ_w σ_ε z
      (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) p ≠ 0} =
      {z | MvPolynomial.eval z q = 0} := by
    ext z; simp [heval_q]
  rwa [hset]

private noncomputable def matPoly (m n : ℕ) : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (m * n)) ℝ) :=
  Matrix.of fun i j => MvPolynomial.X (finProdFinEquiv (i, j))

private lemma map_eval_matPoly {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (matPoly m n).map (MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)) = M := by
  ext i j
  simp only [matPoly, Matrix.map_apply, Matrix.of_apply, MvPolynomial.eval_X, Equiv.symm_apply_apply]

private lemma ringHom_mapMatrix_eq_map {α R S : Type*} [Fintype α] [DecidableEq α]
    [Semiring R] [Semiring S] (φ : R →+* S) (A : Matrix α α R) : φ.mapMatrix A = A.map φ := rfl

private lemma matrix_transpose_map {m n : ℕ} {R S : Type*} (φ : R → S) (A : Matrix (Fin m) (Fin n) R) :
    Aᵀ.map φ = (A.map φ)ᵀ := rfl

private lemma matrix_map_mul {m p n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R) :
    (A * B).map φ = A.map φ * B.map φ := by
  ext r c; simp [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]

/-- `sameBatchG` has full row rank `stdGaussMeasure`-a.e. for all `1 ≤ m ≤ n`. -/
lemma sameBatchG_ae_wide_full_rank {m n N : ℕ} (hmn : m ≤ n)
    {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X)) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      (sameBatchG X σ_w σ_ε z * (sameBatchG X σ_w σ_ε z)ᵀ).det ≠ 0 := by
  let P := (matPoly m n * (matPoly m n)ᵀ).det
  have heval : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) P =
      (M * Mᵀ).det := fun M => by
    dsimp only [P]
    rw [RingHom.map_det, ringHom_mapMatrix_eq_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ => by
      have hi := congrFun (congrFun (map_eval_matPoly M) i) l
      have hj := congrFun (congrFun (map_eval_matPoly M) j) l
      simp only [Matrix.map_apply] at hi hj
      rw [hi, hj]
  have hP_ne : P ≠ 0 := by
    intro h0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
    have hMM : M * Mᵀ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∑ k : Fin n, (if i.val = k.val then (1 : ℝ) else 0) *
          (if j.val = k.val then 1 else 0) =
          if i.val = j.val then 1 else 0 := by
        have hk : (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
        rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
        · simp [eq_comm]
        · intro k _ hne
          have hne_val : i.val ≠ k.val := fun heq => hne (Fin.ext heq.symm)
          simp [hne_val]
        · intro h; exact absurd hk h
      rw [hterm]
      by_cases h : i = j
      · subst h; simp
      · have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq)
        simp [h, hne]
    have hv := heval M
    rw [h0, map_zero, hMM, Matrix.det_one] at hv
    exact zero_ne_one hv
  exact (sameBatchG_ae_mvPoly_ne_zero (σ_ε := σ_ε) hσw hS P hP_ne).mono fun z hz => by
    rwa [heval] at hz

/-- `sameBatchG` has full column rank `stdGaussMeasure`-a.e. for all `1 ≤ n ≤ m`. -/
lemma sameBatchG_ae_tall_full_rank {m n N : ℕ} (hnm : n ≤ m)
    {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X)) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z).det ≠ 0 := by
  let P := ((matPoly m n)ᵀ * matPoly m n).det
  have heval : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) P =
      (Mᵀ * M).det := fun M => by
    dsimp only [P]
    rw [RingHom.map_det, ringHom_mapMatrix_eq_map]
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun l _ => by
      have hi := congrFun (congrFun (map_eval_matPoly M) l) i
      have hj := congrFun (congrFun (map_eval_matPoly M) l) j
      simp only [Matrix.map_apply] at hi hj
      rw [hi, hj]
  have hP_ne : P ≠ 0 := by
    intro h0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
    have hMM : Mᵀ * M = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
      have hterm : ∑ k : Fin m, (if k.val = i.val then (1 : ℝ) else 0) *
          (if k.val = j.val then 1 else 0) =
          if i.val = j.val then 1 else 0 := by
        rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩]
        · simp
        · intro k _ hne
          have hne_val : k.val ≠ i.val := fun heq => hne (Fin.ext heq)
          simp [hne_val]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm]
      by_cases h : i = j
      · subst h; simp
      · have hne : i.val ≠ j.val := fun heq => h (Fin.ext heq)
        simp [h, hne]
    have hv := heval M
    rw [h0, map_zero, hMM, Matrix.det_one] at hv
    exact zero_ne_one hv
  exact (sameBatchG_ae_mvPoly_ne_zero (σ_ε := σ_ε) hσw hS P hP_ne).mono fun z hz => by
    rwa [heval] at hz

/-- Tall/square Gram off-diagonal mixing: `(Qᵀ (Gᵀ G) Q)_{i₀ j₀} ≠ 0` a.e. for `i₀ ≠ j₀`. -/
lemma sameBatchG_ae_tall_gram_mix {m n N : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X))
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ2 : Qᵀ * Q = 1)
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      (Qᵀ * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * Q) i₀ j₀ ≠ 0 := by
  let Qp : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (m * n)) ℝ) := Q.map MvPolynomial.C
  let P := (Qpᵀ * ((matPoly m n)ᵀ * matPoly m n) * Qp) i₀ j₀
  have heval : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) P =
      (Qᵀ * (Mᵀ * M) * Q) i₀ j₀ := fun M => by
    let φ := MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    have hQmap : Qp.map φ = Q := by ext r c; simp [Qp, φ, Matrix.map_apply]
    have hmat : (Qpᵀ * ((matPoly m n)ᵀ * matPoly m n) * Qp).map φ = Qᵀ * (Mᵀ * M) * Q := by
      simp only [matrix_map_mul φ, matrix_transpose_map φ, hQmap]
      rw [show (matPoly m n).map φ = M from map_eval_matPoly M]
    exact congrFun (congrFun hmat i₀) j₀
  have hP_ne : P ≠ 0 := by
    intro h0
    let M : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r c => if r.val = 0 then Q c i₀ + Q c j₀ else 0
    have hMQ : M * Q = Matrix.of fun r c => if r.val = 0 then (if c = i₀ then 1 else 0) + (if c = j₀ then 1 else 0) else 0 := by
      ext r c
      simp only [Matrix.mul_apply, M, Matrix.of_apply]
      by_cases hr : r.val = 0
      · simp only [hr, ↓reduceIte, add_mul, Finset.sum_add_distrib]
        have h1 : ∑ x : Fin n, Q x i₀ * Q x c = (Qᵀ * Q) i₀ c := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        have h2 : ∑ x : Fin n, Q x j₀ * Q x c = (Qᵀ * Q) j₀ c := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [h1, h2, hQ2, Matrix.one_apply, Matrix.one_apply]
        simp [eq_comm]
      · simp [hr]
    have hent : (Qᵀ * (Mᵀ * M) * Q) i₀ j₀ = 1 := by
      have hrw : Qᵀ * (Mᵀ * M) * Q = (M * Q)ᵀ * (M * Q) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hrw, hMQ, Matrix.mul_apply]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [Matrix.transpose_apply, hne, hne.symm]
      · intro r _ hne_r
        have hrv : r.val ≠ 0 := fun h => hne_r (Fin.ext h)
        simp [Matrix.transpose_apply, hrv]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv := heval M
    rw [h0, map_zero, hent] at hv
    exact zero_ne_one hv
  exact (sameBatchG_ae_mvPoly_ne_zero (σ_ε := σ_ε) hσw hS P hP_ne).mono fun z hz => by
    rwa [heval] at hz

/-- Wide eigenspace mixing: `(Qᵀ Π_a Q)_{i₀ j₀} ≠ 0` a.e. for all `1 ≤ m < n` and `i₀ ≠ j₀`. -/
lemma sameBatchG_ae_wide_proj_mix {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {X : Matrix (Fin n) (Fin N) ℝ} {σ_w σ_ε : ℝ}
    (hσw : 0 < σ_w) (hS : IsSPD (sampleCov X))
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j) (a : ℝ)
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * N)),
      (Qᵀ * wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q) i₀ j₀ ≠ 0 := by
  let Sinv := scaleMat Q s (1 / 2 - (a + 1 / 2))
  let Ap : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (m * n)) ℝ) :=
    matPoly m n * Sinv.map MvPolynomial.C
  let Qp : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (m * n)) ℝ) := Q.map MvPolynomial.C
  let P := (Qpᵀ * (Apᵀ * (Ap * Apᵀ).adjugate * Ap) * Qp) i₀ j₀
  have heval : ∀ M : Matrix (Fin m) (Fin n) ℝ,
      MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) P =
      (Qᵀ * ((M * Sinv)ᵀ * ((M * Sinv) * (M * Sinv)ᵀ).adjugate * (M * Sinv)) * Q) i₀ j₀ := fun M => by
    let φ := MvPolynomial.eval (fun t => M (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    have hAmap : Ap.map φ = M * Sinv := by
      dsimp only [Ap]; rw [matrix_map_mul φ, map_eval_matPoly]
      congr 1; ext r c; simp [φ, Matrix.map_apply]
    have hQmap : Qp.map φ = Q := by ext r c; simp [Qp, φ, Matrix.map_apply]
    have hadj : ((Ap * Apᵀ).adjugate).map φ = ((M * Sinv) * (M * Sinv)ᵀ).adjugate := by
      have h := RingHom.map_adjugate φ (Ap * Apᵀ)
      rw [ringHom_mapMatrix_eq_map, ringHom_mapMatrix_eq_map, matrix_map_mul φ, matrix_transpose_map φ, hAmap] at h
      exact h
    have hmat : (Qpᵀ * (Apᵀ * (Ap * Apᵀ).adjugate * Ap) * Qp).map φ =
        Qᵀ * ((M * Sinv)ᵀ * ((M * Sinv) * (M * Sinv)ᵀ).adjugate * (M * Sinv)) * Q := by
      simp only [matrix_map_mul φ, matrix_transpose_map φ, hAmap, hQmap, hadj]
    exact congrFun (congrFun hmat i₀) j₀
  have hP_ne : P ≠ 0 := by
    intro h0
    let rem : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ i₀ ∧ k ≠ j₀)
    have hrem_card : rem.card = n - 2 := by
      have heq : rem = Finset.univ \ {i₀, j₀} := by
        ext k; simp [rem]
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({i₀, j₀} : Finset (Fin n)))
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hne] at h1
      rw [heq]; omega
    let eRem : {x // x ∈ rem} ≃ Fin rem.card := rem.equivFin
    let pick : Fin m → Fin n := fun r =>
      if hr : r.val = 0 then i₀
      else (eRem.symm ⟨r.val - 1, by omega⟩).val
    have hpick_ne_0 : ∀ r : Fin m, r.val ≠ 0 → pick r ≠ i₀ ∧ pick r ≠ j₀ := fun r hr => by
      have hmem := (eRem.symm ⟨r.val - 1, by omega⟩).property
      simp only [rem, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simpa [pick, hr] using hmem
    have hpick_inj : ∀ r₁ r₂ : Fin m, r₁.val ≠ 0 → r₂.val ≠ 0 → pick r₁ = pick r₂ → r₁ = r₂ :=
      fun r₁ r₂ h1 h2 heq => by
        simp only [pick, h1, h2, ↓reduceDIte] at heq
        have hsub : (eRem.symm ⟨r₁.val - 1, by omega⟩ : {x // x ∈ rem}) =
            eRem.symm ⟨r₂.val - 1, by omega⟩ := Subtype.ext heq
        have hval : r₁.val - 1 = r₂.val - 1 := congrArg Fin.val (eRem.symm.injective hsub)
        exact Fin.ext (by omega)
    let Aq : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r c =>
      if r.val = 0 then (if c = i₀ then 1 else 0) + (if c = j₀ then 1 else 0)
      else if c = pick r then 1 else 0
    let A : Matrix (Fin m) (Fin n) ℝ := Aq * Qᵀ
    let M : Matrix (Fin m) (Fin n) ℝ := A * scaleMat Q s a
    have hMS : M * Sinv = A := by
      dsimp only [M, Sinv, scaleMat]
      rw [Matrix.mul_assoc, orthDiag_mul hQ2]
      have h1 : (fun j => s j ^ a * s j ^ (1 / 2 - (a + 1 / 2))) = fun _ => (1 : ℝ) := funext fun j => by
        rw [← Real.rpow_add (hs j), show a + (1 / 2 - (a + 1 / 2)) = 0 by ring, Real.rpow_zero]
      rw [h1]; simp [orthDiag, hQ1]
    have hAQ : A * Q = Aq := by dsimp only [A]; rw [Matrix.mul_assoc, hQ2, Matrix.mul_one]
    have hAAt : A * Aᵀ = Matrix.diagonal (fun r : Fin m => if r.val = 0 then (2 : ℝ) else 1) := by
      have hrw : A * Aᵀ = Aq * Aqᵀ := by
        dsimp only [A]; rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
          ← Matrix.mul_assoc Qᵀ Q, hQ2, Matrix.one_mul]
      rw [hrw]; ext r₁ r₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Aq, Matrix.of_apply, Matrix.diagonal_apply]
      by_cases h1 : r₁.val = 0 <;> by_cases h2 : r₂.val = 0
      · have heq : r₁ = r₂ := Fin.ext (h1.trans h2.symm)
        subst heq; simp only [h1, ↓reduceIte]
        have : ∑ c : Fin n, ((if c = i₀ then (1 : ℝ) else 0) + (if c = j₀ then 1 else 0)) *
            ((if c = i₀ then 1 else 0) + (if c = j₀ then 1 else 0)) = 2 := by
          have hpair : ∀ c : Fin n, ((if c = i₀ then (1 : ℝ) else 0) + (if c = j₀ then 1 else 0)) ^ 2 =
              (if c = i₀ then 1 else 0) + (if c = j₀ then 1 else 0) := fun c => by
            by_cases hi : c = i₀
            · subst hi; simp [hne]
            · by_cases hj : c = j₀
              · subst hj; simp [hne.symm]
              · simp [hi, hj]
          simp_rw [← sq, hpair]
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
          norm_num
        exact this
      · have hne_r : r₁ ≠ r₂ := fun h => h2 (h ▸ h1)
        simp only [h1, h2, hne_r, ↓reduceIte]
        have hp2 := hpick_ne_0 r₂ h2
        rw [Finset.sum_eq_single (pick r₂)]
        · simp [hp2.1, hp2.2]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne_r : r₁ ≠ r₂ := fun h => h1 (h ▸ h2)
        simp only [h1, h2, hne_r, ↓reduceIte]
        have hp1 := hpick_ne_0 r₁ h1
        rw [Finset.sum_eq_single (pick r₁)]
        · simp [hp1.1, hp1.2]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [h1, h2, ↓reduceIte]
        rw [Finset.sum_eq_single (pick r₁)]
        · simp only [↓reduceIte, one_mul]
          by_cases heq : r₁ = r₂
          · subst heq; simp
          · have hpne : pick r₁ ≠ pick r₂ := fun hp => heq (hpick_inj r₁ r₂ h1 h2 hp)
            simp [heq, hpne]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hadj_diag : (A * Aᵀ).adjugate =
        Matrix.diagonal (fun r : Fin m => if r.val = 0 then (1 : ℝ) else 2) := by
      have hmul : (A * Aᵀ) * Matrix.diagonal (fun r : Fin m => if r.val = 0 then (1 : ℝ) else 2) =
          (2 : ℝ) • 1 := by
        rw [hAAt, Matrix.diagonal_mul_diagonal]
        ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases h : i = j
        · subst h; split_ifs <;> norm_num
        · simp [h]
      have hdet : (A * Aᵀ).det = 2 := by
        rw [hAAt, Matrix.det_diagonal]
        rw [Finset.prod_eq_single ⟨0, hm⟩]
        · simp
        · intro r _ hne_r; simp [show r.val ≠ 0 from fun h => hne_r (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hma := Matrix.mul_adjugate (A * Aᵀ)
      rw [hdet] at hma
      have hunit : IsUnit (A * Aᵀ).det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
      calc (A * Aᵀ).adjugate
          = (A * Aᵀ)⁻¹ * ((A * Aᵀ) * (A * Aᵀ).adjugate) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
        _ = (A * Aᵀ)⁻¹ * ((A * Aᵀ) * Matrix.diagonal (fun r : Fin m => if r.val = 0 then (1 : ℝ) else 2)) := by
              rw [hma, hmul]
        _ = Matrix.diagonal (fun r : Fin m => if r.val = 0 then (1 : ℝ) else 2) := by
              rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    have hent : (Qᵀ * (Aᵀ * (A * Aᵀ).adjugate * A) * Q) i₀ j₀ = 1 := by
      have hrw : Qᵀ * (Aᵀ * (A * Aᵀ).adjugate * A) * Q = (A * Q)ᵀ * (A * Aᵀ).adjugate * (A * Q) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hrw, hAQ, hadj_diag]
      simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Aq, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨0, hm⟩]
      · simp [Matrix.diagonal_apply, hne, hne.symm]
      · intro r _ hne_r
        have hrv : r.val ≠ 0 := fun h => hne_r (Fin.ext h)
        have hp := hpick_ne_0 r hrv
        simp [hrv, hp.1.symm, hp.2.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv := heval M
    rw [h0, map_zero, hMS, hent] at hv
    exact zero_ne_one hv
  have hfull := sameBatchG_ae_wide_full_rank hmn.le (σ_ε := σ_ε) hσw hS
  filter_upwards [sameBatchG_ae_mvPoly_ne_zero (σ_ε := σ_ε) hσw hS P hP_ne, hfull] with z hz hdet
  rw [heval] at hz
  have hdetA : ((sameBatchG X σ_w σ_ε z * Sinv) * (sameBatchG X σ_w σ_ε z * Sinv)ᵀ).det ≠ 0 :=
    (gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (a + 1 / 2)).mpr hdet
  set A := sameBatchG X σ_w σ_ε z * Sinv
  have hinv_eq : (A * Aᵀ)⁻¹ = (A * Aᵀ).det⁻¹ • (A * Aᵀ).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hproj_eq : wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) =
      (A * Aᵀ).det⁻¹ • (Aᵀ * (A * Aᵀ).adjugate * A) := by
    change Aᵀ * (A * Aᵀ)⁻¹ * A = _
    rw [hinv_eq, Matrix.mul_smul, Matrix.smul_mul]
  rw [hproj_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hdetA) hz

/-! ### 3. Orthonormal Extension, `spdSqrt`/`matInv` Matrix Derivatives & Unified Formula -/

private lemma hasFDerivAt_of_hasMatDerivAt {m n : ℕ} {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {f' : Matrix (Fin m) (Fin n) ℝ} {a₀ : ℝ} (hf : HasMatDerivAt f f' a₀) :
    let L : ℝ →L[ℝ] Mat m n := LinearMap.toContinuousLinearMap
      { toFun := fun t => t • O46WidePolarMatrixAe.ofMat f'
        map_add' := fun a b => by funext i j; exact add_mul a b (f' i j)
        map_smul' := fun r a => by funext i j; exact mul_assoc r a (f' i j) }
    HasFDerivAt (fun a => O46WidePolarMatrixAe.ofMat (f a)) L a₀ := by
  intro L
  have hpi : HasFDerivAt (fun a : ℝ => fun i : Fin m => fun j : Fin n => f a i j)
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).comp L) a₀ :=
    hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => by
      have h1 := (hf i j).hasFDerivAt
      exact h1.congr_fderiv (ContinuousLinearMap.ext fun t => by
        simp [L, ContinuousLinearMap.smulRight_apply, smul_eq_mul, O46WidePolarMatrixAe.ofMat])
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun t => funext fun i => funext fun j => rfl)

private lemma hasMatDerivAt_of_hasFDerivAt {m n : ℕ} {f : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ →L[ℝ] Mat m n} {a₀ : ℝ} (hf : HasFDerivAt (fun a => O46WidePolarMatrixAe.ofMat (f a)) L a₀) :
    HasMatDerivAt f (O46WidePolarMatrixAe.toMat (L 1)) a₀ := fun i j => by
  have hcomp := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin n → ℝ) i)).hasFDerivAt.comp a₀ hf).hasDerivAt
  simpa [O46WidePolarMatrixAe.toMat, O46WidePolarMatrixAe.ofMat] using hcomp

private lemma hasMatDerivAt_orthDiag_neg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j) (a₀ : ℝ) :
    HasMatDerivAt (fun a => orthDiag Q (fun j => s j ^ (-a)))
      (-(orthDiag Q (fun j => s j ^ (-a₀)) * orthDiag Q (fun j => Real.log (s j)))) a₀ := by
  have hd_entry : ∀ j : Fin n,
      HasDerivAt (fun a : ℝ => s j ^ (-a)) (-(s j ^ (-a₀) * Real.log (s j))) a₀ := fun j => by
    have h1 : HasDerivAt (fun a : ℝ => Real.exp ((-a) * Real.log (s j)))
        (-(s j ^ (-a₀) * Real.log (s j))) a₀ :=
      ((Real.hasDerivAt_exp _).comp a₀ (((hasDerivAt_id a₀).neg).mul_const (Real.log (s j)))).congr_deriv
        (by
          change Real.exp ((-a₀) * Real.log (s j)) * (-1 * Real.log (s j)) = _
          rw [mul_comm (-a₀), ← Real.rpow_def_of_pos (hs j)]; ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun a : ℝ => by
      dsimp only; rw [Real.rpow_def_of_pos (hs j), mul_comm])
  rw [orthDiag_mul hQ2]
  intro i j
  have heq : (fun a : ℝ => orthDiag Q (fun k => s k ^ (-a)) i j) =
      fun a : ℝ => ∑ k : Fin n, Q i k * s k ^ (-a) * Q j k := by
    funext a; simp [orthDiag, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply]
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    ((hd_entry k).const_mul (Q i k)).mul_const (Q j k)
  convert hsum using 1
  simp [orthDiag, Matrix.neg_apply, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
    ← Finset.sum_neg_distrib]

private lemma spectral_decomp_isSPD {m : ℕ} {H : Matrix (Fin m) (Fin m) ℝ} (hH : IsSPD H) :
    ∃ (U : Matrix (Fin m) (Fin m) ℝ) (σ : Fin m → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < σ i) ∧
      H = Uᵀ * Matrix.diagonal σ * U := by
  have hHh : H.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hH.1
  let V : Matrix (Fin m) (Fin m) ℝ := hHh.eigenvectorUnitary
  have hV1 : Vᵀ * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hHh.eigenvectorUnitary.prop).1
  have hV2 : V * Vᵀ = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (hHh.eigenvectorUnitary.prop).2
  have hspec : H = V * Matrix.diagonal hHh.eigenvalues * Vᵀ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hHh.spectral_theorem
  have hpos : ∀ i, 0 < hHh.eigenvalues i := fun i => by
    let q : Fin m → ℝ := fun r => V r i
    have hq_norm : dotProduct q q = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using
        congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hV1
    have hq_ne : q ≠ 0 := fun h0 => by simp [h0] at hq_norm
    have hval : dotProduct q (H.mulVec q) = hHh.eigenvalues i := by
      have h1 : Vᵀ.mulVec q = Pi.single i 1 := by
        ext j
        simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
          Matrix.one_apply, Pi.single_apply, q] using
          congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hV1
      have hmul : H.mulVec q = hHh.eigenvalues i • q := by
        calc H.mulVec q = (V * Matrix.diagonal hHh.eigenvalues * Vᵀ).mulVec q :=
              congrArg (fun M => M.mulVec q) hspec
          _ = V.mulVec ((Matrix.diagonal hHh.eigenvalues).mulVec (Vᵀ.mulVec q)) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          _ = V.mulVec ((Matrix.diagonal hHh.eigenvalues).mulVec (Pi.single i (1 : ℝ) : Fin m → ℝ)) := by
              rw [h1]
          _ = hHh.eigenvalues i • q := by
              have hd : (Matrix.diagonal hHh.eigenvalues).mulVec (Pi.single i (1 : ℝ) : Fin m → ℝ) =
                  hHh.eigenvalues i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
                ext k; simp [Matrix.mulVec_diagonal, Pi.single_apply]; split_ifs with h <;> simp [h]
              rw [hd, Matrix.mulVec_smul]; ext j
              simp [Matrix.mulVec, Pi.single_apply, q]
      rw [hmul, dotProduct_smul, smul_eq_mul, hq_norm, mul_one]
    rw [← hval]; exact hH.2 q hq_ne
  exact ⟨Vᵀ, hHh.eigenvalues, hV1, hV2, hpos, by simpa [Matrix.transpose_transpose] using hspec⟩

/-- Extend any `m` orthonormal rows `Q₀ ∈ ℝ^{m × n}` (`Q₀ * Q₀ᵀ = 1`, `m ≤ n`) to an orthogonal
matrix `W ∈ O(n)` with `Q₀ = E_m * W`. -/
private lemma extend_orthonormal_rows {m n : ℕ} (hmn : m ≤ n)
    (Q₀ : Matrix (Fin m) (Fin n) ℝ) (hQ₀ : Q₀ * Q₀ᵀ = 1) :
    let Em : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
    ∃ W : Matrix (Fin n) (Fin n) ℝ,
      W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧ Q₀ = Em * W := by
  intro Em
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i => WithLp.toLp 2 (fun j => Q₀ i j)
  have hv_orth : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i₁ i₂
    have h := congrFun (congrFun hQ₀ i₁) i₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range v)
  have hK_dim : Module.finrank ℝ K = m := by
    rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin]
  have hKp_dim : Module.finrank ℝ Kᗮ = n - m := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K
    have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    omega
  let bp : OrthonormalBasis (Fin (n - m)) ℝ Kᗮ :=
    (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hKp_dim)
  let rowVec : Fin n → EuclideanSpace ℝ (Fin n) := fun r =>
    if hr : r.val < m then v ⟨r.val, hr⟩ else (bp ⟨r.val - m, by omega⟩ : EuclideanSpace ℝ (Fin n))
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c => rowVec r c
  have hW_orth : W * Wᵀ = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply, Matrix.one_apply]
    have hip : ∑ c : Fin n, rowVec r₁ c * rowVec r₂ c = inner ℝ (rowVec r₁) (rowVec r₂) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ c : Fin n, rowVec r₁ c * rowVec r₂ c = ∑ c : Fin n, rowVec r₂ c * rowVec r₁ c
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    rw [hip]
    by_cases h1 : r₁.val < m <;> by_cases h2 : r₂.val < m
    · have hr1 : rowVec r₁ = v ⟨r₁.val, h1⟩ := dif_pos h1
      have hr2 : rowVec r₂ = v ⟨r₂.val, h2⟩ := dif_pos h2
      rw [hr1, hr2, orthonormal_iff_ite.mp hv_orth]
      by_cases heq : r₁ = r₂
      · subst heq; simp
      · have hne : (⟨r₁.val, h1⟩ : Fin m) ≠ ⟨r₂.val, h2⟩ := fun h => heq (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
        simp [heq, hne]
    · have hr1 : rowVec r₁ = v ⟨r₁.val, h1⟩ := dif_pos h1
      have hr2 : rowVec r₂ = (bp ⟨r₂.val - m, by omega⟩ : EuclideanSpace ℝ (Fin n)) := dif_neg h2
      have hne : r₁ ≠ r₂ := fun h => h2 (h ▸ h1)
      rw [hr1, hr2, if_neg hne]
      exact (bp ⟨r₂.val - m, by omega⟩).property (v ⟨r₁.val, h1⟩) (Submodule.subset_span ⟨⟨r₁.val, h1⟩, rfl⟩)
    · have hr1 : rowVec r₁ = (bp ⟨r₁.val - m, by omega⟩ : EuclideanSpace ℝ (Fin n)) := dif_neg h1
      have hr2 : rowVec r₂ = v ⟨r₂.val, h2⟩ := dif_pos h2
      have hne : r₁ ≠ r₂ := fun h => h1 (h ▸ h2)
      rw [hr1, hr2, if_neg hne, real_inner_comm]
      exact (bp ⟨r₁.val - m, by omega⟩).property (v ⟨r₂.val, h2⟩) (Submodule.subset_span ⟨⟨r₂.val, h2⟩, rfl⟩)
    · have hr1 : rowVec r₁ = (bp ⟨r₁.val - m, by omega⟩ : EuclideanSpace ℝ (Fin n)) := dif_neg h1
      have hr2 : rowVec r₂ = (bp ⟨r₂.val - m, by omega⟩ : EuclideanSpace ℝ (Fin n)) := dif_neg h2
      rw [hr1, hr2]
      have hbp_ip := orthonormal_iff_ite.mp bp.orthonormal ⟨r₁.val - m, by omega⟩ ⟨r₂.val - m, by omega⟩
      change inner ℝ (bp ⟨r₁.val - m, by omega⟩) (bp ⟨r₂.val - m, by omega⟩) = _
      rw [hbp_ip]
      by_cases heq : r₁ = r₂
      · subst heq; simp
      · have hne : (⟨r₁.val - m, by omega⟩ : Fin (n - m)) ≠ ⟨r₂.val - m, by omega⟩ :=
          fun h => heq (Fin.ext (by have hval : r₁.val - m = r₂.val - m := congrArg (Fin.val : Fin (n - m) → ℕ) h; omega))
        simp [heq, hne]
  have hW2 : Wᵀ * W = 1 := Matrix.mul_eq_one_comm.mp hW_orth
  have hEmW : Q₀ = Em * W := by
    ext i j
    simp only [Matrix.mul_apply, Em, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
    · simp only [↓reduceIte, one_mul, W, Matrix.of_apply]
      have : rowVec ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ = v i := dif_pos i.isLt
      rw [this]
    · intro k _ hne
      have hne_val : i.val ≠ k.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne_val]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨W, hW_orth, hW2, hEmW⟩

/-- Sorting helper: given `Q, s` with `hns : ∃ i j, s i < s j`, find `Q' ∈ O(n)` and
`s' : Fin n → ℝ` such that `Monotone s'`, `∃ p₀ hp₀, s' p₀ < s' ⟨p₀.val + 1, hp₀⟩`, and
`orthDiag Q (g ∘ s) = orthDiag Q' (g ∘ s')` for every `g : ℝ → ℝ`. -/
private lemma exists_sorted_orthDiag {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hns : ∃ i j : Fin n, s i < s j) :
    ∃ (perm : Equiv.Perm (Fin n)) (Q' : Matrix (Fin n) (Fin n) ℝ) (s' : Fin n → ℝ)
      (p₀ : Fin n) (hp₀ : p₀.val + 1 < n),
      Q' * Q'ᵀ = 1 ∧ Q'ᵀ * Q' = 1 ∧
      s' = s ∘ perm ∧ Monotone s' ∧ s' p₀ < s' ⟨p₀.val + 1, hp₀⟩ ∧
      (∀ f : Fin n → ℝ, orthDiag Q f = orthDiag Q' (f ∘ perm)) := by
  let perm : Equiv.Perm (Fin n) := Tuple.sort s
  let s' : Fin n → ℝ := s ∘ perm
  have hs'_mono : Monotone s' := Tuple.monotone_sort s
  have hn_pos : 0 < n := by rcases hns with ⟨i, _, _⟩; exact Fin.pos i
  let Pmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = perm j then 1 else 0
  have hP1 : Pmat * Pmatᵀ = 1 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Pmat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (perm.symm i)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk
      have : i ≠ perm k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP2 : Pmatᵀ * Pmat = 1 := Matrix.mul_eq_one_comm.mp hP1
  let Q' : Matrix (Fin n) (Fin n) ℝ := Q * Pmat
  have hQ'1 : Q' * Q'ᵀ = 1 := by
    dsimp only [Q']; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pmat, hP1, Matrix.one_mul, hQ1]
  have hQ'2 : Q'ᵀ * Q' = 1 := Matrix.mul_eq_one_comm.mp hQ'1
  have horth : ∀ f : Fin n → ℝ, orthDiag Q f = orthDiag Q' (f ∘ perm) := fun f => by
    have hdiag : Pmat * Matrix.diagonal (f ∘ perm) * Pmatᵀ = Matrix.diagonal f := by
      ext i j; simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply, Pmat, Matrix.of_apply,
        Matrix.diagonal_apply, Function.comp_apply]
      rw [Finset.sum_eq_single (perm.symm i)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      · intro k _ hk
        have : i ≠ perm k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [orthDiag, Q']
    calc Q * Matrix.diagonal f * Qᵀ
        = Q * (Pmat * Matrix.diagonal (f ∘ perm) * Pmatᵀ) * Qᵀ := by rw [hdiag]
      _ = Q * Pmat * Matrix.diagonal (f ∘ perm) * (Q * Pmat)ᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  have hgap : ∃ (p₀ : Fin n) (hp₀ : p₀.val + 1 < n), s' p₀ < s' ⟨p₀.val + 1, hp₀⟩ := by
    by_contra hno; push_neg at hno
    have hconst : ∀ k : ℕ, (hk : k < n) → s' ⟨k, hk⟩ = s' ⟨0, hn_pos⟩ := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < n := by omega
        have hle := hs'_mono (Fin.le_def.mpr (Nat.le_succ k) : (⟨k, hk'⟩ : Fin n) ≤ ⟨k + 1, hk⟩)
        have hge := hno ⟨k, hk'⟩ hk
        exact (le_antisymm hge hle).trans (ih hk')
    rcases hns with ⟨i, j, hij⟩
    have hi := hconst (perm.symm i).val (perm.symm i).isLt
    have hj := hconst (perm.symm j).val (perm.symm j).isLt
    have hi' : s' (perm.symm i) = s i := by simp [s']
    have hj' : s' (perm.symm j) = s j := by simp [s']
    linarith
  rcases hgap with ⟨p₀, hp₀, hlt⟩
  exact ⟨perm, Q', s', p₀, hp₀, hQ'1, hQ'2, rfl, hs'_mono, hlt, horth⟩

/-- Small Frobenius norm helpers for integrable DCT bounds. -/
private lemma frobNorm_sq_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
  unfold frobNorm frobInner
  have htr : Matrix.trace (Aᵀ * A) = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
    exact Finset.sum_comm
  rw [htr, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private lemma frobInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  unfold frobInner; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma entry_abs_le_frobNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    |A i j| ≤ frobNorm A := by
  have hsq : A i j ^ 2 ≤ frobNorm A ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    calc A i j ^ 2 ≤ ∑ j' : Fin n, A i j' ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin m, ∑ j' : Fin n, A i' j' ^ 2 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hnn : 0 ≤ frobNorm A := Real.sqrt_nonneg _
  rw [← sq_abs (A i j)] at hsq
  exact le_of_sq_le_sq hsq hnn

private lemma frobNorm_mul_le {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (B : Matrix (Fin p) (Fin n) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNorm (A * B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    rw [frobNorm_sq_eq_sum, mul_pow, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
    calc ∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin p, A i k * B k j) ^ 2
        ≤ ∑ i : Fin m, ∑ j : Fin n, (∑ k : Fin p, A i k ^ 2) * (∑ k : Fin p, B k j ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
      _ = (∑ i : Fin m, ∑ k : Fin p, A i k ^ 2) * (∑ j : Fin n, ∑ k : Fin p, B k j ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin m, ∑ k : Fin p, A i k ^ 2) * (∑ k : Fin p, ∑ j : Fin n, B k j ^ 2) := by
          congr 1; exact Finset.sum_comm
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma frobNorm_conj_orth {n : ℕ} (W M : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1) :
    frobNorm (W * M * Wᵀ) = frobNorm M := by
  unfold frobNorm frobInner
  congr 1
  calc Matrix.trace ((W * M * Wᵀ)ᵀ * (W * M * Wᵀ))
      = Matrix.trace (W * (Mᵀ * (Wᵀ * W) * M * Wᵀ)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace (W * (Mᵀ * M * Wᵀ)) := by rw [hW2, Matrix.mul_one]
    _ = Matrix.trace ((Mᵀ * M * Wᵀ) * W) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Mᵀ * M) := by rw [Matrix.mul_assoc, hW2, Matrix.mul_one]

private lemma frobNorm_orthDiag_eq {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    frobNorm (orthDiag Q d) = Real.sqrt (∑ k : Fin n, d k ^ 2) := by
  rw [show orthDiag Q d = Q * Matrix.diagonal d * Qᵀ from rfl, frobNorm_conj_orth Q _ hQ1 hQ2]
  unfold frobNorm frobInner
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, sq]

private lemma frobNorm_le_sum_abs {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm A ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, |A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsq : frobNorm A ^ 2 ≤ (∑ i : Fin m, ∑ j : Fin n, |A i j|) ^ 2 := by
    rw [frobNorm_sq_eq_sum]
    have hstep : ∀ (ι : Type) (s : Finset ι) (f : ι → ℝ), (∀ x ∈ s, 0 ≤ f x) →
        ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
      intro ι s f hf; induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hfs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx => hf x (Finset.mem_cons_of_mem hx)
        have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
        have ih' := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
        nlinarith
    calc ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2
        = ∑ i : Fin m, ∑ j : Fin n, |A i j| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ i : Fin m, (∑ j : Fin n, |A i j|) ^ 2 :=
          Finset.sum_le_sum fun i _ => hstep _ _ _ fun j _ => abs_nonneg _
      _ ≤ (∑ i : Fin m, ∑ j : Fin n, |A i j|) ^ 2 :=
          hstep (Fin m) Finset.univ (fun i => ∑ j : Fin n, |A i j|)
            (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
  exact le_of_sq_le_sq hsq hnn

private lemma integrable_frobNorm_sameBatchG {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (σ_w σ_ε : ℝ) :
    Integrable (fun z => frobNorm (sameBatchG (m := m) X σ_w σ_ε z))
      (stdGaussMeasure (m * n + m * N)) := by
  let μ := stdGaussMeasure (m * n + m * N)
  have hmeas : Measurable (fun z => frobNorm (sameBatchG (m := m) X σ_w σ_ε z)) := by
    refine Real.continuous_sqrt.measurable.comp ?_
    have heq : (fun z => frobInner (sameBatchG (m := m) X σ_w σ_ε z) (sameBatchG (m := m) X σ_w σ_ε z)) =
        fun z => ∑ i : Fin m, ∑ j : Fin n, (sameBatchG (m := m) X σ_w σ_ε z i j) ^ 2 := by
      funext z; rw [frobInner_eq_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    simp_rw [sameBatchG_eq_dot]
    exact (Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)).pow_const 2
  have hdom : Integrable (fun z => ∑ i : Fin m, ∑ j : Fin n, ∑ t : Fin (m * n + m * N),
      |gVec X σ_w σ_ε i j t| * |z t|) μ :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).abs.const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ frobNorm _ from Real.sqrt_nonneg _)]
  refine (frobNorm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
  rw [sameBatchG_eq_dot]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => by rw [abs_mul])

private lemma cauchy_kernel_le_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y) ^ 2 / (x + y) ≤ x + y := by
  by_cases h : x + y = 0
  · simp [h]
  · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm h)
    rw [div_le_iff₀ hpos]; nlinarith

private lemma cauchy_anticomonotone_neg_of_cut {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Antitone τ) (hl : Monotone l)
    (p₀ : Fin n) (hp₀ : p₀.val + 1 < n)
    (hτ_st : τ ⟨p₀.val + 1, hp₀⟩ < τ p₀) (hl_st : l p₀ < l ⟨p₀.val + 1, hp₀⟩)
    (i₀ j₀ : Fin n) (hσ_ne : σ i₀ ≠ σ j₀)
    (hcut_ne : (Wᵀ * Matrix.diagonal (fun k => if p₀ < k then (1 : ℝ) else 0) * W) i₀ j₀ ≠ 0) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i < 0 := by
  intro Tt Lt
  have hpos := cauchy_comonotone_pos_of_cut σ (fun k => -τ k) l W hW1 hW2 hσ
    (fun a b hab => neg_le_neg (hτ hab)) hl p₀ hp₀ (neg_lt_neg hτ_st) hl_st i₀ j₀ hσ_ne hcut_ne
  have hneg_T : Wᵀ * Matrix.diagonal (fun k => -τ k) * W = -Tt := by
    dsimp only [Tt]
    rw [show Matrix.diagonal (fun k => -τ k) = -Matrix.diagonal τ by
      ext i j; simp only [Matrix.neg_apply, Matrix.diagonal_apply]; by_cases h : i = j <;> simp [h],
      Matrix.mul_neg, Matrix.neg_mul]
  rw [hneg_T] at hpos
  have heq : ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * (-Tt) i j * Lt j i =
      -(∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.neg_apply]; ring
  linarith

/-- `pMinEig` and `pMaxEig` are invariant under any permutation of the eigenvalue vector `s`. -/
private lemma pMinEig_eq_of_eq {n : ℕ} {s₁ s₂ : Fin n → ℝ} (h : s₁ = s₂) (δ : ℝ)
    (h1 : ∃ i j : Fin n, s₁ i < s₁ j) (h2 : ∃ i j : Fin n, s₂ i < s₂ j) :
    pMinEig s₁ δ h1 = pMinEig s₂ δ h2 := by subst h; rfl

private lemma pMaxEig_eq_of_eq {n : ℕ} {s₁ s₂ : Fin n → ℝ} (h : s₁ = s₂) (δ : ℝ)
    (h1 : ∃ i j : Fin n, s₁ i < s₁ j) (h2 : ∃ i j : Fin n, s₂ i < s₂ j) :
    pMaxEig s₁ δ h1 = pMaxEig s₂ δ h2 := by subst h; rfl

private lemma pMinEig_comp_perm {n : ℕ} (s : Fin n → ℝ) (δ : ℝ) (perm : Equiv.Perm (Fin n))
    (hns : ∃ i j : Fin n, s i < s j)
    (hns' : ∃ i j : Fin n, s (perm i) < s (perm j)) :
    pMinEig (s ∘ perm) δ hns' = pMinEig s δ hns := by
  apply le_antisymm
  · unfold pMinEig; dsimp only; rw [Finset.le_inf'_iff]; intro p hp
    have hlt : s p.1 < s p.2 := (Finset.mem_filter.mp hp).2
    have hle := pMinEig_le (s := s ∘ perm) (δ := δ) hns' (i := perm.symm p.1) (j := perm.symm p.2)
      (by simpa using hlt)
    simpa [pMinEig] using hle
  · unfold pMinEig; dsimp only; rw [Finset.le_inf'_iff]; intro p hp
    have hlt : s (perm p.1) < s (perm p.2) := (Finset.mem_filter.mp hp).2
    have hle := pMinEig_le (s := s) (δ := δ) hns hlt
    simpa [pMinEig] using hle

private lemma pMaxEig_comp_perm {n : ℕ} (s : Fin n → ℝ) (δ : ℝ) (perm : Equiv.Perm (Fin n))
    (hns : ∃ i j : Fin n, s i < s j)
    (hns' : ∃ i j : Fin n, s (perm i) < s (perm j)) :
    pMaxEig (s ∘ perm) δ hns' = pMaxEig s δ hns := by
  apply le_antisymm
  · unfold pMaxEig; dsimp only; rw [Finset.sup'_le_iff]; intro p hp
    have hlt : s (perm p.1) < s (perm p.2) := (Finset.mem_filter.mp hp).2
    have hle := le_pMaxEig (s := s) (δ := δ) hns hlt
    simpa [pMaxEig] using hle
  · unfold pMaxEig; dsimp only; rw [Finset.sup'_le_iff]; intro p hp
    have hlt : s p.1 < s p.2 := (Finset.mem_filter.mp hp).2
    have hle := le_pMaxEig (s := s ∘ perm) (δ := δ) hns' (i := perm.symm p.1) (j := perm.symm p.2)
      (by simpa using hlt)
    simpa [pMaxEig] using hle

/-- Real spectral-cut mixing: if `D = W * M * Wᵀ` is diagonal `diag(d)` and `M (p₀+1, p₀) ≠ 0`,
then `∃ i j, d i ≠ d j ∧ (W * diag(1_{> p₀}) * Wᵀ) i j ≠ 0`. -/
private lemma diag_cut_ne_zero_of_conj_ne_zero {n : ℕ} (d : Fin n → ℝ)
    (M W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hMW : W * M * Wᵀ = Matrix.diagonal d)
    (p₀ : Fin n) (hp₀ : p₀.val + 1 < n)
    (hM_ne : M ⟨p₀.val + 1, hp₀⟩ p₀ ≠ 0) :
    ∃ i j : Fin n, d i ≠ d j ∧
      (W * Matrix.diagonal (fun k : Fin n => if p₀ < k then (1 : ℝ) else 0) * Wᵀ) i j ≠ 0 := by
  by_contra hno; push_neg at hno
  let step : Fin n → ℝ := fun k => if p₀ < k then (1 : ℝ) else 0
  let P0 := W * Matrix.diagonal step * Wᵀ
  have hcomm_P0 : P0 * Matrix.diagonal d = Matrix.diagonal d * P0 := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : d i = d j
    · rw [h]; ring
    · have hp0 : P0 i j = 0 := hno i j h
      rw [hp0]; simp
  have hcomm_M : Matrix.diagonal step * M = M * Matrix.diagonal step := by
    have hM_eq : M = Wᵀ * Matrix.diagonal d * W := by
      calc M = (Wᵀ * W) * M * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
        _ = Wᵀ * (W * M * Wᵀ) * W := by simp only [Matrix.mul_assoc]
        _ = Wᵀ * Matrix.diagonal d * W := by rw [hMW]
    have hP0_eq : Matrix.diagonal step = Wᵀ * P0 * W := by
      calc Matrix.diagonal step = (Wᵀ * W) * Matrix.diagonal step * (Wᵀ * W) := by
              rw [hW2, Matrix.one_mul, Matrix.mul_one]
        _ = Wᵀ * P0 * W := by simp only [P0, Matrix.mul_assoc]
    rw [hP0_eq, hM_eq]
    calc Wᵀ * P0 * W * (Wᵀ * Matrix.diagonal d * W)
        = Wᵀ * P0 * (W * Wᵀ) * Matrix.diagonal d * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * (P0 * Matrix.diagonal d) * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * (Matrix.diagonal d * P0) * W := by rw [hcomm_P0]
      _ = Wᵀ * Matrix.diagonal d * (W * Wᵀ) * P0 * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * Matrix.diagonal d * W * (Wᵀ * P0 * W) := by simp only [Matrix.mul_assoc]
  have hent := congrFun (congrFun hcomm_M ⟨p₀.val + 1, hp₀⟩) p₀
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, step,
    show p₀ < (⟨p₀.val + 1, hp₀⟩ : Fin n) from Fin.lt_def.mpr (Nat.lt_succ_self _),
    lt_irrefl, ↓reduceIte, one_mul, mul_zero] at hent
  exact hM_ne hent

/-- Tall/square Gram full-rank invariance under `scaleMat Q s (1/2 - a)`. -/
private lemma tall_gram_det_ne_zero_iff_scale {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j) (a : ℝ)
    (hdet : (Gᵀ * G).det ≠ 0) :
    ((G * scaleMat Q s a)ᵀ * (G * scaleMat Q s a)).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set A := G * scaleMat Q s a
  have hq : dotProduct (A.mulVec v) (A.mulVec v) = 0 := by
    have : dotProduct v ((Aᵀ * A).mulVec v) = dotProduct (A.mulVec v) (A.mulVec v) := by
      rw [← Matrix.mulVec_mulVec]; simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [← this, hv0, dotProduct_zero]
  have hAv : A.mulVec v = 0 := funext fun i =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (A.mulVec v k)).mp hq i (Finset.mem_univ _))
  have hw_ne : (scaleMat Q s a).mulVec v ≠ 0 := fun hw0 =>
    hv_ne ((scaleMat_mulVec_eq_zero_iff hQ1 hQ2 hs a v).mp hw0)
  have hGw : (Gᵀ * G).mulVec ((scaleMat Q s a).mulVec v) = 0 := by
    calc (Gᵀ * G).mulVec ((scaleMat Q s a).mulVec v)
        = Gᵀ.mulVec (G.mulVec ((scaleMat Q s a).mulVec v)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = Gᵀ.mulVec (A.mulVec v) := congrArg Gᵀ.mulVec (Matrix.mulVec_mulVec v G (scaleMat Q s a))
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hw_ne, hGw⟩)

/-- **Unified Tall/Square Pointwise Derivative (`1 ≤ n ≤ m`)**:
`d/da ⟨G K R_b, P_a⟩_F = -½ ∑_{i,j} ((σ_i - σ_j)² / (σ_i + σ_j)) T̃_{ij} L̃_{ji}`! -/
private lemma tall_pointwise_deriv {m n : ℕ} (hn : 1 ≤ n) (Q : Matrix (Fin n) (Fin n) ℝ)
    (s : Fin n → ℝ) (δ b a₀ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j) (hδ : 0 < δ)
    (hdet : (Gᵀ * G).det ≠ 0) :
    let fp : ℝ → ℝ := fun a =>
      frobInner (G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
        (tallPolarOp Q s (a + 1 / 2) (fun r c => G r c))
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ),
      W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧ (∀ i, 0 < σ i) ∧
      W * (scaleMat Q s (-a₀) * (Gᵀ * G) * scaleMat Q s (-a₀)) * Wᵀ = Matrix.diagonal (fun i => σ i ^ 2) ∧
      frobNorm (G * scaleMat Q s (-a₀)) ^ 2 = ∑ i : Fin n, σ i ^ 2 ∧
      (∀ i, σ i ≤ frobNorm (G * scaleMat Q s (-a₀))) ∧
      (∑ i : Fin n, σ i) * (Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => tauEig (s j) δ b a₀)) ≤ fp a₀ ∧
      HasDerivAt fp
        (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          ((σ i - σ j) ^ 2 / (σ i + σ j)) *
            (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
            (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i) a₀ := by
  intro fp
  let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun a => G * orthDiag Q (fun j => s j ^ (-a))
  let L : Matrix (Fin n) (Fin n) ℝ := orthDiag Q (fun j => Real.log (s j))
  let T : Matrix (Fin n) (Fin n) ℝ := orthDiag Q (fun j => tauEig (s j) δ b a₀)
  let B₀ : Matrix (Fin m) (Fin n) ℝ := G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b))
  have hB₀ : B₀ = A a₀ * T := by
    dsimp only [B₀, A, T]; rw [Matrix.mul_assoc, orthDiag_mul hQ2]
    congr 2; funext j; unfold tauEig
    rw [show s j ^ (-a₀) * (s j ^ (a₀ - b) / (s j + δ)) =
      (s j + δ)⁻¹ * (s j ^ (-a₀) * s j ^ (a₀ - b)) by ring, ← Real.rpow_add (hs j)]
    congr 2; ring
  have hdetA : ∀ a : ℝ, ((A a)ᵀ * A a).det ≠ 0 := fun a =>
    tall_gram_det_ne_zero_iff_scale G hQ1 hQ2 hs (-a) hdet
  have hspd : IsSPD ((A a₀)ᵀ * A a₀) := by
    refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) (hdetA a₀)
    rw [← Matrix.mulVec_mulVec]
    have : dotProduct v ((A a₀)ᵀ.mulVec ((A a₀).mulVec v)) = dotProduct ((A a₀).mulVec v) ((A a₀).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let H : ℝ → Matrix (Fin n) (Fin n) ℝ := fun a => spdSqrt ((A a)ᵀ * A a)
  have hH₀_spec := spdSqrt_spec hspd
  obtain ⟨W, σ, hW1, hW2, hσ, hH₀_eq⟩ := spectral_decomp_isSPD hH₀_spec.1
  have hG₀_eq : (A a₀)ᵀ * A a₀ = Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W := by
    rw [← hH₀_spec.2, hH₀_eq]
    calc Wᵀ * Matrix.diagonal σ * W * (Wᵀ * Matrix.diagonal σ * W)
        = Wᵀ * Matrix.diagonal σ * (W * Wᵀ) * Matrix.diagonal σ * W := by simp only [Matrix.mul_assoc]
      _ = Wᵀ * (Matrix.diagonal σ * Matrix.diagonal σ) * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W := by
          rw [Matrix.diagonal_mul_diagonal, show (fun i => σ i * σ i) = fun i => σ i ^ 2 from funext fun i => (sq (σ i)).symm]
  have hWGW : W * (scaleMat Q s (-a₀) * (Gᵀ * G) * scaleMat Q s (-a₀)) * Wᵀ =
      Matrix.diagonal (fun i => σ i ^ 2) := by
    have heq : scaleMat Q s (-a₀) * (Gᵀ * G) * scaleMat Q s (-a₀) = (A a₀)ᵀ * A a₀ := by
      dsimp only [A, scaleMat]
      simp only [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
    rw [heq, hG₀_eq]
    calc W * (Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W) * Wᵀ
        = (W * Wᵀ) * Matrix.diagonal (fun i => σ i ^ 2) * (W * Wᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i => σ i ^ 2) := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
  have hfrob_A : frobNorm (A a₀) ^ 2 = ∑ i : Fin n, σ i ^ 2 := by
    unfold frobNorm frobInner
    rw [Real.sq_sqrt (by
      rw [hG₀_eq]
      have htr : Matrix.trace (Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W) = ∑ i : Fin n, σ i ^ 2 := by
        rw [show Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W = Wᵀ * (Matrix.diagonal (fun i => σ i ^ 2) * W) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]
        simp [Matrix.trace, Matrix.diag]
      rw [htr]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hG₀_eq, show Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * W = Wᵀ * (Matrix.diagonal (fun i => σ i ^ 2) * W) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]
    simp [Matrix.trace, Matrix.diag]
  have hσ_le : ∀ i, σ i ≤ frobNorm (A a₀) := fun i => by
    have hsq : σ i ^ 2 ≤ frobNorm (A a₀) ^ 2 := by
      rw [hfrob_A]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  -- Derivative of `A`, `Aᵀ A`, `H = spdSqrt (Aᵀ A)`, `H⁻¹`, and `P = A H⁻¹`
  have hA_d : HasMatDerivAt A (-(A a₀ * L)) a₀ := fun i j => by
    have heq : (fun a => A a i j) = fun a => ∑ l : Fin n, G i l * orthDiag Q (fun k => s k ^ (-a)) l j := by
      funext a; simp [A, Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hasMatDerivAt_orthDiag_neg Q s hQ2 hs a₀ l j).const_mul (G i l)
    convert hsum using 1
    simp [A, L, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
  let G_d : Matrix (Fin n) (Fin n) ℝ := -(L * ((A a₀)ᵀ * A a₀) + ((A a₀)ᵀ * A a₀) * L)
  have hGram_d : HasMatDerivAt (fun a => (A a)ᵀ * A a) G_d a₀ := fun i j => by
    have heq : (fun a => ((A a)ᵀ * A a) i j) = fun a => ∑ r : Fin m, A a r i * A a r j := by
      funext a; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => (hA_d r i).mul (hA_d r j)
    convert hsum using 1
    have hL_sym : Lᵀ = L := orthDiag_transpose Q _
    have ht1 : ∑ r : Fin m, (-(∑ l : Fin n, A a₀ r l * L l i)) * A a₀ r j =
        -∑ l : Fin n, L i l * ∑ r : Fin m, A a₀ r l * A a₀ r j := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      have hsL : L l i = L i l := by simpa [Matrix.transpose_apply] using congrFun (congrFun hL_sym i) l
      rw [hsL]; ring
    have ht2 : ∑ r : Fin m, A a₀ r i * (-(∑ l : Fin n, A a₀ r l * L l j)) =
        -∑ l : Fin n, (∑ r : Fin m, A a₀ r i * A a₀ r l) * L l j := by
      simp_rw [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
    calc G_d i j
        = -(∑ l : Fin n, L i l * ∑ r : Fin m, A a₀ r l * A a₀ r j) +
          -(∑ l : Fin n, (∑ r : Fin m, A a₀ r i * A a₀ r l) * L l j) := by
            simp only [G_d, Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]; ring
      _ = (∑ r : Fin m, (-(∑ l : Fin n, A a₀ r l * L l i)) * A a₀ r j) +
          (∑ r : Fin m, A a₀ r i * (-(∑ l : Fin n, A a₀ r l * L l j))) := by rw [← ht1, ← ht2]
      _ = ∑ r : Fin m, ((-(A a₀ * L)) r i * A a₀ r j + A a₀ r i * (-(A a₀ * L)) r j) := by
            rw [← Finset.sum_add_distrib]; simp only [Matrix.neg_apply, Matrix.mul_apply]
  let Lt := W * L * Wᵀ
  let Tt := W * T * Wᵀ
  let Htilde' : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => -((σ i ^ 2 + σ j ^ 2) / (σ i + σ j)) * Lt i j
  let H_ans : Matrix (Fin n) (Fin n) ℝ := Wᵀ * Htilde' * W
  have hsylv : H a₀ * H_ans + H_ans * H a₀ = G_d := by
    have hL_eq : L = Wᵀ * Lt * W := by
      calc L = (Wᵀ * W) * L * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
        _ = Wᵀ * Lt * W := by simp only [Lt, Matrix.mul_assoc]
    have hmid : Matrix.diagonal σ * Htilde' + Htilde' * Matrix.diagonal σ =
        -(Lt * Matrix.diagonal (fun i => σ i ^ 2) + Matrix.diagonal (fun i => σ i ^ 2) * Lt) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Htilde', Matrix.of_apply]
      field_simp [(by linarith [hσ i, hσ j] : σ i + σ j ≠ 0)]; ring
    calc H a₀ * H_ans + H_ans * H a₀
        = (Wᵀ * Matrix.diagonal σ * W) * (Wᵀ * Htilde' * W) +
          (Wᵀ * Htilde' * W) * (Wᵀ * Matrix.diagonal σ * W) := by dsimp only [H, H_ans]; rw [hH₀_eq]
      _ = Wᵀ * (Matrix.diagonal σ * Htilde' + Htilde' * Matrix.diagonal σ) * W := by
          rw [Matrix.mul_add, Matrix.add_mul]; congr 1
          · calc (Wᵀ * Matrix.diagonal σ * W) * (Wᵀ * Htilde' * W)
                = Wᵀ * Matrix.diagonal σ * (W * Wᵀ) * Htilde' * W := by simp only [Matrix.mul_assoc]
              _ = Wᵀ * (Matrix.diagonal σ * Htilde') * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          · calc (Wᵀ * Htilde' * W) * (Wᵀ * Matrix.diagonal σ * W)
                = Wᵀ * Htilde' * (W * Wᵀ) * Matrix.diagonal σ * W := by simp only [Matrix.mul_assoc]
              _ = Wᵀ * (Htilde' * Matrix.diagonal σ) * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * (-(Lt * Matrix.diagonal (fun i => σ i ^ 2) + Matrix.diagonal (fun i => σ i ^ 2) * Lt)) * W := by
          rw [hmid]
      _ = -(Wᵀ * Lt * (W * Wᵀ) * Matrix.diagonal (fun i => σ i ^ 2) * W +
            Wᵀ * Matrix.diagonal (fun i => σ i ^ 2) * (W * Wᵀ) * Lt * W) := by
          rw [hW1]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.mul_assoc]
      _ = G_d := by dsimp only [G_d]; rw [hG₀_eq, hL_eq]; simp only [Matrix.mul_assoc]
  have hH_fd := hasFDerivAt_spdSqrt_comp (hasFDerivAt_of_hasMatDerivAt hGram_d)
    (fun a => by simp [Matrix.transpose_mul]) hspd
  have hH_d : HasMatDerivAt H H_ans a₀ := by
    have h1 := hasMatDerivAt_of_hasFDerivAt hH_fd
    have h2 : O46WidePolarMatrixAe.toMat (sylvesterInvCLM (H a₀) (O46WidePolarMatrixAe.ofMat G_d)) = H_ans :=
      sylvesterInvCLM_eq_of_eq hH₀_spec.1 hsylv
    intro i j
    refine (h1 i j).congr_deriv ?_
    change O46WidePolarMatrixAe.toMat (sylvesterInvCLM (H a₀) ((1 : ℝ) • O46WidePolarMatrixAe.ofMat G_d)) i j = H_ans i j
    rw [one_smul, h2]
  have hdetH : (H a₀).det ≠ 0 := det_ne_zero_of_isSPD hH₀_spec.1
  have hHinv_fd := hasFDerivAt_matInv_comp (hasFDerivAt_of_hasMatDerivAt hH_d) hdetH
  have hHinv_d : HasMatDerivAt (fun a => (H a)⁻¹) (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) a₀ := by
    have h1 := hasMatDerivAt_of_hasFDerivAt hHinv_fd
    intro i j
    refine (h1 i j).congr_deriv ?_
    simp [matInvDerivCLM, O46WidePolarMatrixAe.toMat_ofMat]
  have hP_eq : ∀ a : ℝ, tallPolarOp Q s (a + 1 / 2) (fun r c => G r c) = A a * (H a)⁻¹ := fun a => by
    have hS_eq : scaleMat Q s (1 / 2 - (a + 1 / 2)) = orthDiag Q (fun j => s j ^ (-a)) := by
      dsimp only [scaleMat]; congr 1; funext j; congr 1; ring
    have hG_spd : IsSPD ((A a)ᵀ * A a) := by
      refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) (hdetA a)
      rw [← Matrix.mulVec_mulVec]
      have : dotProduct v ((A a)ᵀ.mulVec ((A a).mulVec v)) = dotProduct ((A a).mulVec v) ((A a).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [this]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h1 : polarMat (O46WidePolarMatrixAe.ofMat (A a)ᵀ) =
        O46WidePolarMatrixAe.ofMat ((H a)⁻¹ * (A a)ᵀ) := by
      unfold polarMat
      simp only [O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_transpose]
      rw [if_pos (hdetA a)]
    dsimp only [tallPolarOp]
    rw [show O46WidePolarMatrixAe.toMat (fun r c => G r c) = G from rfl, hS_eq, h1,
      O46WidePolarMatrixAe.toMat_ofMat, Matrix.transpose_mul, Matrix.transpose_transpose,
      (isSPD_inv (spdSqrt_spec hG_spd).1).1]
  have hP_d : HasMatDerivAt (fun a => A a * (H a)⁻¹)
      (-(A a₀ * L) * (H a₀)⁻¹ + A a₀ * (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹)) a₀ := fun i j => by
    have heq : (fun a => (A a * (H a)⁻¹) i j) = fun a => ∑ k : Fin n, A a i k * (H a)⁻¹ k j := by
      funext a; simp [Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hA_d i k).mul (hHinv_d k j)
    convert hsum using 1
    simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  -- Lower bound `fp a₀ ≥ (∑ σ_i) * min_j τ_j`
  have hfp_lb : (∑ i : Fin n, σ i) * (Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => tauEig (s j) δ b a₀)) ≤ fp a₀ := by
    have hf_val : fp a₀ = Matrix.trace (Tt * Matrix.diagonal σ) := by
      dsimp only [fp]; rw [hP_eq a₀, show G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)) = B₀ from rfl, hB₀]; unfold frobInner
      calc Matrix.trace ((A a₀ * T)ᵀ * (A a₀ * (H a₀)⁻¹))
          = Matrix.trace (T * (((A a₀)ᵀ * A a₀) * (H a₀)⁻¹)) := by
              rw [Matrix.transpose_mul, show Tᵀ = T from orthDiag_transpose Q _]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (T * H a₀) := by
              rw [show (A a₀)ᵀ * A a₀ = H a₀ * H a₀ from hH₀_spec.2.symm,
                Matrix.mul_assoc (H a₀), Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetH), Matrix.mul_one]
        _ = Matrix.trace (Wᵀ * (Tt * Matrix.diagonal σ) * W) := by
              dsimp only [H]
              rw [hH₀_eq, show T = Wᵀ * Tt * W by
                calc T = (Wᵀ * W) * T * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
                  _ = Wᵀ * Tt * W := by simp only [Tt, Matrix.mul_assoc]]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc W Wᵀ, hW1, Matrix.one_mul]
        _ = Matrix.trace (Tt * Matrix.diagonal σ) := by
              rw [show Wᵀ * (Tt * Matrix.diagonal σ) * W = Wᵀ * ((Tt * Matrix.diagonal σ) * W) by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]
    rw [hf_val]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hdiag_lb : Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => tauEig (s j) δ b a₀) ≤ Tt i i := by
      set WQ := W * Q
      have hT_eq : Tt = WQ * Matrix.diagonal (fun j => tauEig (s j) δ b a₀) * WQᵀ := by
        dsimp only [Tt, T, orthDiag, WQ]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hWQ1 : WQ * WQᵀ = 1 := by
        dsimp only [WQ]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ1, Matrix.one_mul, hW1]
      rw [hT_eq, Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      have hsum1 : ∑ k : Fin n, WQ i k * WQ i k = 1 := by
        have h := congrFun (congrFun hWQ1 i) i
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        simpa only [Matrix.transpose_apply] using h
      calc _ = ∑ k : Fin n, WQ i k * WQ i k * Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => tauEig (s j) δ b a₀) := by
              rw [← Finset.sum_mul, hsum1, one_mul]
        _ ≤ ∑ k : Fin n, WQ i k * tauEig (s k) δ b a₀ * WQ i k :=
              Finset.sum_le_sum fun k _ => by
                have := Finset.inf'_le (f := fun j => tauEig (s j) δ b a₀) (Finset.mem_univ k)
                nlinarith [mul_self_nonneg (WQ i k)]
    rw [mul_comm (σ i)]; exact mul_le_mul_of_nonneg_right hdiag_lb (hσ i).le
  -- Compute exact `frobInner B₀ P'(a₀)`
  have hfp_deriv : HasDerivAt fp
      (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i) a₀ := by
    have hraw : HasDerivAt fp (frobInner B₀ (-(A a₀ * L) * (H a₀)⁻¹ + A a₀ * (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹))) a₀ := by
      have heq : fp = fun a => ∑ i : Fin m, ∑ j : Fin n, B₀ i j * (A a * (H a)⁻¹) i j := by
        funext a; dsimp only [fp]; rw [hP_eq a, frobInner_eq_sum]
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hP_d i j).const_mul (B₀ i j)
      exact hsum.congr_deriv (frobInner_eq_sum _ _).symm
    refine hraw.congr_deriv ?_
    have hHinv_eq : (H a₀)⁻¹ = Wᵀ * Matrix.diagonal (fun i => (σ i)⁻¹) * W := by
      have hmul : H a₀ * (Wᵀ * Matrix.diagonal (fun i => (σ i)⁻¹) * W) = 1 := by
        dsimp only [H]; rw [hH₀_eq]
        calc Wᵀ * Matrix.diagonal σ * W * (Wᵀ * Matrix.diagonal (fun i => (σ i)⁻¹) * W)
            = Wᵀ * (Matrix.diagonal σ * (W * Wᵀ) * Matrix.diagonal (fun i => (σ i)⁻¹)) * W := by
                simp only [Matrix.mul_assoc]
          _ = Wᵀ * 1 * W := by
                rw [hW1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with h <;> [exact mul_inv_cancel₀ (hσ i).ne'; rfl]
          _ = 1 := by rw [Matrix.mul_one, hW2]
      exact Matrix.inv_eq_right_inv hmul
    have htr_eq : frobInner B₀ (-(A a₀ * L) * (H a₀)⁻¹ + A a₀ * (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹)) =
        -Matrix.trace (Tt * (Matrix.diagonal (fun i => σ i ^ 2) * Lt * Matrix.diagonal (fun i => (σ i)⁻¹) +
          Matrix.diagonal σ * Htilde' * Matrix.diagonal (fun i => (σ i)⁻¹))) := by
      rw [hB₀]; unfold frobInner
      have hP1 : (A a₀ * T)ᵀ * (-(A a₀ * L) * (H a₀)⁻¹ + A a₀ * (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹)) =
          -(T * ((A a₀)ᵀ * A a₀ * L * (H a₀)⁻¹ + (A a₀)ᵀ * A a₀ * (H a₀)⁻¹ * H_ans * (H a₀)⁻¹)) := by
        rw [Matrix.transpose_mul, orthDiag_transpose]
        simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
      rw [hP1, Matrix.trace_neg]; congr 1
      have hAA_Hinv : (A a₀)ᵀ * A a₀ * (H a₀)⁻¹ = H a₀ := by
        rw [← hH₀_spec.2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetH), Matrix.mul_one]
      rw [hAA_Hinv, hG₀_eq, hHinv_eq, show H a₀ = Wᵀ * Matrix.diagonal σ * W from hH₀_eq,
        show T = Wᵀ * Tt * W by calc T = (Wᵀ * W) * T * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
          _ = Wᵀ * Tt * W := by simp only [Tt, Matrix.mul_assoc],
        show L = Wᵀ * Lt * W by calc L = (Wᵀ * W) * L * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
          _ = Wᵀ * Lt * W := by simp only [Lt, Matrix.mul_assoc]]
      dsimp only [H_ans]
      have hconj_mul : ∀ (X Y : Matrix (Fin n) (Fin n) ℝ),
          (Wᵀ * X * W) * (Wᵀ * Y * W) = Wᵀ * (X * Y) * W := fun X Y => by
        calc (Wᵀ * X * W) * (Wᵀ * Y * W)
            = Wᵀ * X * (W * Wᵀ) * Y * W := by simp only [Matrix.mul_assoc]
          _ = Wᵀ * (X * Y) * W := by rw [hW1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      set D2 := Matrix.diagonal (fun i => σ i ^ 2)
      set D1 := Matrix.diagonal σ
      set Di := Matrix.diagonal (fun i => (σ i)⁻¹)
      have hred : Wᵀ * Tt * W * (Wᵀ * D2 * W * (Wᵀ * Lt * W) * (Wᵀ * Di * W) +
            Wᵀ * D1 * W * (Wᵀ * Htilde' * W) * (Wᵀ * Di * W)) =
          Wᵀ * (Tt * (D2 * Lt * Di + D1 * Htilde' * Di)) * W := by
        rw [hconj_mul D2 Lt, hconj_mul (D2 * Lt) Di, hconj_mul D1 Htilde', hconj_mul (D1 * Htilde') Di,
          show Wᵀ * (D2 * Lt * Di) * W + Wᵀ * (D1 * Htilde' * Di) * W =
            Wᵀ * (D2 * Lt * Di + D1 * Htilde' * Di) * W by
              rw [Matrix.mul_add, Matrix.add_mul],
          hconj_mul Tt (D2 * Lt * Di + D1 * Htilde' * Di)]
      rw [hred, show Wᵀ * (Tt * (D2 * Lt * Di + D1 * Htilde' * Di)) * W =
          Wᵀ * (Tt * (D2 * Lt * Di + D1 * Htilde' * Di) * W) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]
    rw [htr_eq]
    have hM_ent : ∀ i j : Fin n,
        (Matrix.diagonal (fun k => σ k ^ 2) * Lt * Matrix.diagonal (fun k => (σ k)⁻¹) +
          Matrix.diagonal σ * Htilde' * Matrix.diagonal (fun k => (σ k)⁻¹)) i j =
        (σ i * (σ i - σ j) / (σ i + σ j)) * Lt i j := fun i j => by
      simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Htilde', Matrix.of_apply]
      field_simp [(hσ i).ne', (hσ j).ne', (by linarith [hσ i, hσ j] : σ i + σ j ≠ 0)]; ring
    have hTt_sym : ∀ i j, Tt j i = Tt i j := fun i j => by
      have hT : Ttᵀ = Tt := by dsimp only [Tt, T]; simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    have hLt_sym : ∀ i j, Lt j i = Lt i j := fun i j => by
      have hT : Ltᵀ = Lt := by dsimp only [Lt, L]; simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    have htr_sum : Matrix.trace (Tt * (Matrix.diagonal (fun i => σ i ^ 2) * Lt * Matrix.diagonal (fun i => (σ i)⁻¹) +
        Matrix.diagonal σ * Htilde' * Matrix.diagonal (fun i => (σ i)⁻¹))) =
        ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hM_ent]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [htr_sum]
    have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j =
          ∑ i : Fin n, ∑ j : Fin n, (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i :=
        Finset.sum_comm
      have h2eq : 2 * ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j =
          ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
        calc 2 * _ = (∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j) +
              (∑ i : Fin n, ∑ j : Fin n, (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i) := by
                rw [two_mul]; congr 1
          _ = ∑ i : Fin n, ∑ j : Fin n, ((σ i * (σ i - σ j) / (σ i + σ j)) * Tt j i * Lt i j +
                (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i) := by
                simp_rw [← Finset.sum_add_distrib]
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [hTt_sym i j, hLt_sym i j, add_comm (σ j) (σ i)]; ring
      linarith
    rw [hsym_sum]; ring
  exact ⟨W, σ, hW1, hW2, hσ, hWGW, hfrob_A, hσ_le, hfp_lb, hfp_deriv⟩

set_option maxHeartbeats 800000 in
/-- **Unified Wide Pointwise Derivative (`1 ≤ m < n`)**:
Identical Cauchy formula with `σ_i = σ_top(i)` for `i < m` and `σ_i = 0` for `i ≥ m`! -/
private lemma wide_pointwise_deriv {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (δ b a₀ : ℝ) (G : Matrix (Fin m) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j) (hδ : 0 < δ)
    (hdet : (G * Gᵀ).det ≠ 0) :
    let fp : ℝ → ℝ := fun a =>
      frobInner (G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
        (widePolarOp Q s (a + 1 / 2) (fun r c => G r c))
    ∃ (W : Matrix (Fin n) (Fin n) ℝ) (σ : Fin n → ℝ),
      W * Wᵀ = 1 ∧ Wᵀ * W = 1 ∧ (∀ i, 0 ≤ σ i) ∧
      (∀ i j : Fin n, i.val < m → m ≤ j.val → σ i ≠ σ j) ∧
      W * wideProjOp Q s (a₀ + 1 / 2) (fun r c => G r c) * Wᵀ =
        Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) ∧
      frobNorm (G * scaleMat Q s (-a₀)) ^ 2 = ∑ i : Fin n, σ i ^ 2 ∧
      (∀ i, σ i ≤ frobNorm (G * scaleMat Q s (-a₀))) ∧
      (0 < fp a₀) ∧
      HasDerivAt fp
        (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          ((σ i - σ j) ^ 2 / (σ i + σ j)) *
            (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
            (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i) a₀ := by
  intro fp
  let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun a => G * orthDiag Q (fun j => s j ^ (-a))
  let L : Matrix (Fin n) (Fin n) ℝ := orthDiag Q (fun j => Real.log (s j))
  let T : Matrix (Fin n) (Fin n) ℝ := orthDiag Q (fun j => tauEig (s j) δ b a₀)
  let B₀ : Matrix (Fin m) (Fin n) ℝ := G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b))
  have hS_eq : ∀ a : ℝ, scaleMat Q s (1 / 2 - (a + 1 / 2)) = orthDiag Q (fun j => s j ^ (-a)) := fun a => by
    dsimp only [scaleMat]; congr 1; funext j; congr 1; ring
  have hB₀ : B₀ = A a₀ * T := by
    dsimp only [B₀, A, T]; rw [Matrix.mul_assoc, orthDiag_mul hQ2]
    congr 2; funext j; unfold tauEig
    rw [show s j ^ (-a₀) * (s j ^ (a₀ - b) / (s j + δ)) =
      (s j + δ)⁻¹ * (s j ^ (-a₀) * s j ^ (a₀ - b)) by ring, ← Real.rpow_add (hs j)]
    congr 2; ring
  have hdetA : ∀ a : ℝ, (A a * (A a)ᵀ).det ≠ 0 := fun a => by
    dsimp only [A]; rw [← hS_eq a]; exact (gram_det_ne_zero_iff_scale G hQ1 hQ2 hs (a + 1 / 2)).mpr hdet
  have hspd : IsSPD (A a₀ * (A a₀)ᵀ) := isSPD_gram (hdetA a₀)
  let H : ℝ → Matrix (Fin m) (Fin m) ℝ := fun a => spdSqrt (A a * (A a)ᵀ)
  have hH₀_spec := spdSqrt_spec hspd
  obtain ⟨U, σtop, hU1, hU2, hσtop, hH₀_eq⟩ := spectral_decomp_isSPD hH₀_spec.1
  have hdetH : (H a₀).det ≠ 0 := det_ne_zero_of_isSPD hH₀_spec.1
  let P : ℝ → Matrix (Fin m) (Fin n) ℝ := fun a => (H a)⁻¹ * A a
  have hP_eq : ∀ a : ℝ, widePolarOp Q s (a + 1 / 2) (fun r c => G r c) = P a := fun a => by
    have h1 : polarMat (O46WidePolarMatrixAe.ofMat (A a)) =
        O46WidePolarMatrixAe.ofMat ((H a)⁻¹ * A a) := by
      unfold polarMat
      simp only [O46WidePolarMatrixAe.toMat_ofMat]
      rw [if_pos (hdetA a)]
    dsimp only [widePolarOp, P]
    rw [show O46WidePolarMatrixAe.toMat (fun r c => G r c) = G from rfl, hS_eq a, h1,
      O46WidePolarMatrixAe.toMat_ofMat]
  have hP_orth : P a₀ * (P a₀)ᵀ = 1 := by
    have := polarMat_mul_transpose (U := O46WidePolarMatrixAe.ofMat (A a₀)) (by simpa [fullRankSet] using hdetA a₀)
    have h1 : O46WidePolarMatrixAe.toMat (polarMat (O46WidePolarMatrixAe.ofMat (A a₀))) = P a₀ := by
      unfold polarMat; simp only [O46WidePolarMatrixAe.toMat_ofMat]
      rw [if_pos (hdetA a₀), O46WidePolarMatrixAe.toMat_ofMat]
    rwa [h1] at this
  have hUP_orth : (U * P a₀) * (U * P a₀)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (P a₀), hP_orth, Matrix.one_mul, hU1]
  let Em : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
  obtain ⟨W, hW1, hW2, hEmW⟩ := extend_orthonormal_rows hmn.le (U * P a₀) hUP_orth
  have hP₀_fac : P a₀ = Uᵀ * Em * W := by
    calc P a₀ = (Uᵀ * U) * P a₀ := by rw [hU2, Matrix.one_mul]
      _ = Uᵀ * (U * P a₀) := Matrix.mul_assoc _ _ _
      _ = Uᵀ * Em * W := by rw [hEmW, Matrix.mul_assoc]
  have hA₀_fac : A a₀ = Uᵀ * Matrix.diagonal σtop * Em * W := by
    calc A a₀ = H a₀ * P a₀ := by
            dsimp only [P]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetH), Matrix.one_mul]
      _ = (Uᵀ * Matrix.diagonal σtop * U) * (Uᵀ * Em * W) := by dsimp only [H]; rw [hH₀_eq, hP₀_fac]
      _ = Uᵀ * Matrix.diagonal σtop * (U * Uᵀ) * Em * W := by simp only [Matrix.mul_assoc]
      _ = Uᵀ * Matrix.diagonal σtop * Em * W := by rw [hU1, Matrix.mul_one]
  let σ : Fin n → ℝ := fun k => if hk : k.val < m then σtop ⟨k.val, hk⟩ else 0
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i => by
    dsimp only [σ]; split_ifs with hi; exact (hσtop _).le; exact le_rfl
  have hσ_sep : ∀ i j : Fin n, i.val < m → m ≤ j.val → σ i ≠ σ j := fun i j hi hj => by
    have hj' : ¬ j.val < m := by omega
    simp only [σ, hi, hj', ↓reduceDIte]; exact (hσtop _).ne'
  have hEm_proj : Emᵀ * Em = Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Em, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hi : i.val < m
    · rw [Finset.sum_eq_single ⟨i.val, hi⟩]
      · simp only [↓reduceIte, one_mul]
        by_cases hij : i = j
        · subst hij; simp [hi]
        · have : i.val ≠ j.val := fun h => hij (Fin.ext h)
          simp [hij, this]
      · intro r _ hr; have : r.val ≠ i.val := fun h => hr (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceIte]
      have hz : ∀ r : Fin m, r.val ≠ i.val := fun r h => hi (h ▸ r.isLt)
      simp [hz]
  have hW_proj : W * wideProjOp Q s (a₀ + 1 / 2) (fun r c => G r c) * Wᵀ =
      Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := by
    have hp : wideProjOp Q s (a₀ + 1 / 2) (fun r c => G r c) = (P a₀)ᵀ * P a₀ := by
      rw [← hP_eq a₀]; exact (widePolarOp_transpose_mul_self Q s (a₀ + 1 / 2) _ (by dsimp only; rw [hS_eq a₀]; exact hdetA a₀)).symm
    rw [hp, hP₀_fac]
    calc W * ((Uᵀ * Em * W)ᵀ * (Uᵀ * Em * W)) * Wᵀ
        = (W * Wᵀ) * (Emᵀ * (U * Uᵀ) * Em) * (W * Wᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Emᵀ * Em := by rw [hW1, hU1, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]
      _ = _ := hEm_proj
  have hfrob_A : frobNorm (A a₀) ^ 2 = ∑ i : Fin n, σ i ^ 2 := by
    unfold frobNorm frobInner
    have htr : Matrix.trace ((A a₀)ᵀ * A a₀) = ∑ i : Fin n, σ i ^ 2 := by
      rw [hA₀_fac]
      have hrw : (Uᵀ * Matrix.diagonal σtop * Em * W)ᵀ * (Uᵀ * Matrix.diagonal σtop * Em * W) =
          Wᵀ * (Emᵀ * Matrix.diagonal (fun r => σtop r ^ 2) * Em) * W := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal σtop),
          Matrix.diagonal_mul_diagonal,
          show (fun r => σtop r * σtop r) = fun r => σtop r ^ 2 from funext fun r => (sq (σtop r)).symm]
      set Mσ2 := Emᵀ * Matrix.diagonal (fun r => σtop r ^ 2) * Em
      rw [hrw, show Wᵀ * Mσ2 * W = Wᵀ * (Mσ2 * W) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, Matrix.mul_assoc, hW1, Matrix.mul_one]
      simp only [Mσ2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
        Em, Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k.val < m
      · rw [Finset.sum_eq_single ⟨k.val, hk⟩]
        · simp [Matrix.diagonal_apply, σ, hk]
        · intro r _ hr; simp [show r.val ≠ k.val from fun h => hr (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have : ∀ r : Fin m, r.val ≠ k.val := fun r h => hk (h ▸ r.isLt)
        simp [σ, hk, this]
    rw [htr, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hσ_le : ∀ i, σ i ≤ frobNorm (A a₀) := fun i => by
    have hsq : σ i ^ 2 ≤ frobNorm (A a₀) ^ 2 := by
      rw [hfrob_A]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  let Lt := W * L * Wᵀ
  let Tt := W * T * Wᵀ
  have hfp_pos : 0 < fp a₀ := by
    have hval : fp a₀ = ∑ i : Fin m, σtop i * Tt ⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩ ⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩ := by
      dsimp only [fp]; rw [hP_eq a₀, show G * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)) = B₀ from rfl, hB₀]; unfold frobInner
      rw [hA₀_fac, hP₀_fac]
      have hrw : (Uᵀ * Matrix.diagonal σtop * Em * W * T)ᵀ * (Uᵀ * Em * W) =
          T * (Wᵀ * (Emᵀ * Matrix.diagonal σtop * Em) * W) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          show Tᵀ = T from orthDiag_transpose Q _, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul]
      have hEMσ_eq : Emᵀ * Matrix.diagonal σtop * Em = Matrix.diagonal σ := by
        ext j k
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Em, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases hj : j.val < m
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp only [↓reduceIte, one_mul]
            by_cases hjk : j = k
            · subst hjk; simp [σ, hj]
            · simp [hjk, show j.val ≠ k.val from fun h => hjk (Fin.ext h)]
          · intro r _ hr; simp [show r.val ≠ j.val from fun h => hr (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hjk : j = k
          · subst hjk; simp only [σ, hj, ↓reduceDIte, ↓reduceIte]
            exact Finset.sum_eq_zero fun r _ => by simp [show r.val ≠ j.val from fun h => hj (h ▸ r.isLt)]
          · simp only [hjk, ↓reduceIte]
            exact Finset.sum_eq_zero fun r _ => by simp [show r.val ≠ j.val from fun h => hj (h ▸ r.isLt)]
      rw [hrw, show T * (Wᵀ * (Emᵀ * Matrix.diagonal σtop * Em) * W) = (T * Wᵀ) * ((Emᵀ * Matrix.diagonal σtop * Em) * W) by
          simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show (Emᵀ * Matrix.diagonal σtop * Em) * W * T * Wᵀ = (Emᵀ * Matrix.diagonal σtop * Em) * Tt by
          simp only [Tt, Matrix.mul_assoc],
        hEMσ_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < m)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < m), σ k * Tt k k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk' : ¬ k.val < m := (Finset.mem_filter.mp hk).2
          simp [σ, hk']
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun (k : Fin n) hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq => Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq))
        (fun i _ => ⟨⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
        (fun k hk => by
          have hk' : k.val < m := (Finset.mem_filter.mp hk).2
          simp [σ, hk'])
    rw [hval]
    have hT_pos : ∀ k : Fin n, 0 < Tt k k := fun k => by
      set WQ := W * Q
      have hT_eq : Tt = WQ * Matrix.diagonal (fun j => tauEig (s j) δ b a₀) * WQᵀ := by
        dsimp only [Tt, T, orthDiag, WQ]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hWQ1 : WQ * WQᵀ = 1 := by
        dsimp only [WQ]; rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ1, Matrix.one_mul, hW1]
      have hsum1 : ∑ r : Fin n, WQ k r ^ 2 = 1 := by
        have h := congrFun (congrFun hWQ1 k) k
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        simpa only [Matrix.transpose_apply, sq] using h
      have htau_pos : ∀ r : Fin n, 0 < tauEig (s r) δ b a₀ := fun r =>
        div_pos (Real.rpow_pos_of_pos (hs r) _) (by linarith [hs r])
      have hex : ∃ r : Fin n, WQ k r ≠ 0 := by
        by_contra h; push_neg at h; simp [h] at hsum1
      rcases hex with ⟨r₀, hr₀⟩
      rw [hT_eq, Matrix.mul_apply]; simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      have : ∑ r : Fin n, WQ k r * tauEig (s r) δ b a₀ * WQ k r =
          ∑ r : Fin n, tauEig (s r) δ b a₀ * WQ k r ^ 2 := Finset.sum_congr rfl fun r _ => by ring
      rw [this]
      exact Finset.sum_pos' (fun r _ => mul_nonneg (htau_pos r).le (sq_nonneg _))
        ⟨r₀, Finset.mem_univ _, mul_pos (htau_pos r₀) (sq_pos_of_ne_zero hr₀)⟩
    exact Finset.sum_pos (fun i _ => mul_pos (hσtop i) (hT_pos _)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  -- Derivative of `A`, `A Aᵀ`, `H`, `H⁻¹`, `P`
  have hA_d : HasMatDerivAt A (-(A a₀ * L)) a₀ := fun i j => by
    have heq : (fun a => A a i j) = fun a => ∑ l : Fin n, G i l * orthDiag Q (fun k => s k ^ (-a)) l j := by
      funext a; simp [A, Matrix.mul_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (hasMatDerivAt_orthDiag_neg Q s hQ2 hs a₀ l j).const_mul (G i l)
    convert hsum using 1
    simp [A, L, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
  let G_d : Matrix (Fin m) (Fin m) ℝ := -(2 : ℝ) • (A a₀ * L * (A a₀)ᵀ)
  have hGram_d : HasMatDerivAt (fun a => A a * (A a)ᵀ) G_d a₀ := fun i j => by
    have heq : (fun a => (A a * (A a)ᵀ) i j) = fun a => ∑ l : Fin n, A a i l * A a j l := by
      funext a; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hA_d i l).mul (hA_d j l)
    convert hsum using 1
    have hL_sym : Lᵀ = L := orthDiag_transpose Q _
    have hsym_AL : (A a₀ * L * (A a₀)ᵀ) j i = (A a₀ * L * (A a₀)ᵀ) i j := by
      have hT : (A a₀ * L * (A a₀)ᵀ)ᵀ = A a₀ * L * (A a₀)ᵀ := by
        simp [Matrix.transpose_mul, hL_sym, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    have h1 : ∑ l : Fin n, (-(A a₀ * L)) i l * A a₀ j l = -(A a₀ * L * (A a₀)ᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib]
    have h2 : ∑ l : Fin n, A a₀ i l * (-(A a₀ * L)) j l = -(A a₀ * L * (A a₀)ᵀ) j i := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib, mul_comm]
    rw [Finset.sum_add_distrib, h1, h2, hsym_AL]; simp [G_d]; ring
  let Htilde' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j =>
    -(2 * σtop i * σtop j / (σtop i + σtop j)) *
      Lt ⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩ ⟨j.val, lt_of_lt_of_le j.isLt hmn.le⟩
  let H_ans : Matrix (Fin m) (Fin m) ℝ := Uᵀ * Htilde' * U
  have hsylv : H a₀ * H_ans + H_ans * H a₀ = G_d := by
    have hL_eq : L = Wᵀ * Lt * W := by
      calc L = (Wᵀ * W) * L * (Wᵀ * W) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
        _ = Wᵀ * Lt * W := by simp only [Lt, Matrix.mul_assoc]
    have hEmLt : Em * Lt * Emᵀ = Matrix.of fun i j : Fin m =>
        Lt ⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩ ⟨j.val, lt_of_lt_of_le j.isLt hmn.le⟩ := by
      ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Em, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨j.val, lt_of_lt_of_le j.isLt hmn.le⟩]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn.le⟩]
        · simp
        · intro k _ hk; simp [show i.val ≠ k.val from fun h => hk (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k _ hk; simp [show j.val ≠ k.val from fun h => hk (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmid : Matrix.diagonal σtop * Htilde' + Htilde' * Matrix.diagonal σtop =
        -(2 : ℝ) • (Matrix.diagonal σtop * (Em * Lt * Emᵀ) * Matrix.diagonal σtop) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
        Matrix.mul_diagonal, Htilde', hEmLt, Matrix.of_apply]
      field_simp [(by linarith [hσtop i, hσtop j] : σtop i + σtop j ≠ 0)]; ring
    calc H a₀ * H_ans + H_ans * H a₀
        = Uᵀ * (Matrix.diagonal σtop * Htilde' + Htilde' * Matrix.diagonal σtop) * U := by
            dsimp only [H, H_ans]; rw [hH₀_eq, Matrix.mul_add, Matrix.add_mul]; congr 1
            · calc (Uᵀ * Matrix.diagonal σtop * U) * (Uᵀ * Htilde' * U)
                  = Uᵀ * Matrix.diagonal σtop * (U * Uᵀ) * Htilde' * U := by simp only [Matrix.mul_assoc]
                _ = Uᵀ * (Matrix.diagonal σtop * Htilde') * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            · calc (Uᵀ * Htilde' * U) * (Uᵀ * Matrix.diagonal σtop * U)
                  = Uᵀ * Htilde' * (U * Uᵀ) * Matrix.diagonal σtop * U := by simp only [Matrix.mul_assoc]
                _ = Uᵀ * (Htilde' * Matrix.diagonal σtop) * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = -(2 : ℝ) • (Uᵀ * Matrix.diagonal σtop * Em * Lt * Emᵀ * Matrix.diagonal σtop * U) := by
            rw [hmid]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = G_d := by
            dsimp only [G_d]; congr 1
            rw [hA₀_fac, hL_eq]
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc W Wᵀ, hW1, Matrix.one_mul]
            rw [← Matrix.mul_assoc W Wᵀ, hW1, Matrix.one_mul]
  have hH_fd := hasFDerivAt_spdSqrt_comp (hasFDerivAt_of_hasMatDerivAt hGram_d)
    (fun a => by simp [Matrix.transpose_mul]) hspd
  have hH_d : HasMatDerivAt H H_ans a₀ := by
    have h1 := hasMatDerivAt_of_hasFDerivAt hH_fd
    have h2 : O46WidePolarMatrixAe.toMat (sylvesterInvCLM (H a₀) (O46WidePolarMatrixAe.ofMat G_d)) = H_ans :=
      sylvesterInvCLM_eq_of_eq hH₀_spec.1 hsylv
    intro i j
    refine (h1 i j).congr_deriv ?_
    change O46WidePolarMatrixAe.toMat (sylvesterInvCLM (H a₀) ((1 : ℝ) • O46WidePolarMatrixAe.ofMat G_d)) i j = H_ans i j
    rw [one_smul, h2]
  have hHinv_fd := hasFDerivAt_matInv_comp (hasFDerivAt_of_hasMatDerivAt hH_d) hdetH
  have hHinv_d : HasMatDerivAt (fun a => (H a)⁻¹) (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) a₀ := by
    have h1 := hasMatDerivAt_of_hasFDerivAt hHinv_fd
    intro i j
    refine (h1 i j).congr_deriv ?_
    simp [matInvDerivCLM, O46WidePolarMatrixAe.toMat_ofMat]
  have hP_d : HasMatDerivAt P ((-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) * A a₀ + (H a₀)⁻¹ * (-(A a₀ * L))) a₀ :=
    fun i j => by
      have heq : (fun a => P a i j) = fun a => ∑ k : Fin m, (H a)⁻¹ i k * A a k j := by
        funext a; simp [P, Matrix.mul_apply]
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hHinv_d i k).mul (hA_d k j)
      convert hsum using 1
      simp [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  have hfp_deriv : HasDerivAt fp
      (-(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i) a₀ := by
    have hraw : HasDerivAt fp
        (frobInner B₀ ((-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) * A a₀ + (H a₀)⁻¹ * (-(A a₀ * L)))) a₀ := by
      have heq : fp = fun a => ∑ i : Fin m, ∑ j : Fin n, B₀ i j * P a i j := by
        funext a; dsimp only [fp]; rw [hP_eq a, frobInner_eq_sum]
      rw [heq]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hP_d i j).const_mul (B₀ i j)
      exact hsum.congr_deriv (frobInner_eq_sum _ _).symm
    refine hraw.congr_deriv ?_
    have hHinv_eq : (H a₀)⁻¹ = Uᵀ * Matrix.diagonal (fun i => (σtop i)⁻¹) * U := by
      have hmul : H a₀ * (Uᵀ * Matrix.diagonal (fun i => (σtop i)⁻¹) * U) = 1 := by
        dsimp only [H]; rw [hH₀_eq]
        calc Uᵀ * Matrix.diagonal σtop * U * (Uᵀ * Matrix.diagonal (fun i => (σtop i)⁻¹) * U)
            = Uᵀ * (Matrix.diagonal σtop * (U * Uᵀ) * Matrix.diagonal (fun i => (σtop i)⁻¹)) * U := by
                simp only [Matrix.mul_assoc]
          _ = Uᵀ * 1 * U := by
                rw [hU1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
                congr 2; ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with h <;> [exact mul_inv_cancel₀ (hσtop i).ne'; rfl]
          _ = 1 := by rw [Matrix.mul_one, hU2]
      exact Matrix.inv_eq_right_inv hmul
    have htr_eq : frobInner B₀ ((-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) * A a₀ + (H a₀)⁻¹ * (-(A a₀ * L))) =
        -(Matrix.trace (Tt * (Emᵀ * Htilde' * Em)) + Matrix.trace (Tt * (Emᵀ * Matrix.diagonal σtop * Em * Lt))) := by
      rw [hB₀]; unfold frobInner
      have hrew_der : (-(H a₀)⁻¹ * H_ans * (H a₀)⁻¹) * A a₀ + (H a₀)⁻¹ * (-(A a₀ * L)) =
          -((H a₀)⁻¹ * H_ans * P a₀ + P a₀ * L) := by
        dsimp only [P]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel
      rw [hrew_der, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add, Matrix.trace_add]
      congr 1; congr 1
      · rw [Matrix.transpose_mul, orthDiag_transpose, hA₀_fac, hP₀_fac, hHinv_eq]
        dsimp only [H_ans]
        have hdm : Matrix.diagonal σtop * Matrix.diagonal (fun i => (σtop i)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; simp only [Matrix.diagonal_apply, Matrix.one_apply]
          split_ifs with h <;> [exact mul_inv_cancel₀ (hσtop i).ne'; rfl]
        have hrw : T * (Uᵀ * Matrix.diagonal σtop * Em * W)ᵀ *
            (Uᵀ * Matrix.diagonal (fun i => (σtop i)⁻¹) * U * (Uᵀ * Htilde' * U) * (Uᵀ * Em * W)) =
            T * Wᵀ * (Emᵀ * Htilde' * Em) * W := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul,
              ← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul,
              ← Matrix.mul_assoc (Matrix.diagonal σtop), hdm, Matrix.one_mul]
        set EMH := Emᵀ * Htilde' * Em
        rw [hrw, show T * Wᵀ * EMH * W = (T * Wᵀ) * (EMH * W) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          show EMH * W * T * Wᵀ = EMH * Tt by simp only [Tt, Matrix.mul_assoc],
          Matrix.trace_mul_comm]
      · rw [Matrix.transpose_mul, orthDiag_transpose, hA₀_fac, hP₀_fac]
        set EMσ := Emᵀ * Matrix.diagonal σtop * Em
        have hrw : T * (Uᵀ * Matrix.diagonal σtop * Em * W)ᵀ * (Uᵀ * Em * W * L) =
            T * Wᵀ * EMσ * (W * L) := by
          dsimp only [EMσ]
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc U Uᵀ, hU1, Matrix.one_mul]
        have hcyc : EMσ * (W * L) * T * Wᵀ = EMσ * Lt * Tt := by
          have h1 : W * L * T * Wᵀ = Lt * Tt := by
            calc W * L * T * Wᵀ
                = W * L * (Wᵀ * W) * T * Wᵀ := by rw [hW2, Matrix.mul_one]
              _ = Lt * Tt := by simp only [Lt, Tt, Matrix.mul_assoc]
          calc EMσ * (W * L) * T * Wᵀ
              = EMσ * (W * L * T * Wᵀ) := by simp only [Matrix.mul_assoc]
            _ = EMσ * (Lt * Tt) := by rw [h1]
            _ = EMσ * Lt * Tt := by simp only [Matrix.mul_assoc]
        rw [hrw, show T * Wᵀ * EMσ * (W * L) = (T * Wᵀ) * (EMσ * (W * L)) by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm, ← Matrix.mul_assoc, hcyc, Matrix.trace_mul_comm]
    rw [htr_eq]
    have hcoeff : ∀ i j : Fin n,
        (Emᵀ * Htilde' * Em) j i + (Emᵀ * Matrix.diagonal σtop * Em * Lt) j i =
        (σ j * (σ j - σ i) / (σ i + σ j)) * Lt j i := by
      have h1 : ∀ i j : Fin n, (Emᵀ * Htilde' * Em) j i =
          if hj : j.val < m then if hi : i.val < m then
            -(2 * σtop ⟨j.val, hj⟩ * σtop ⟨i.val, hi⟩ / (σtop ⟨j.val, hj⟩ + σtop ⟨i.val, hi⟩)) * Lt j i
          else 0 else 0 := fun i j => by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Em, Matrix.of_apply]
        by_cases hj : j.val < m <;> by_cases hi : i.val < m
        · simp only [hj, hi, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨i.val, hi⟩]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single ⟨j.val, hj⟩]
            · simp [Htilde']
            · intro r _ hr; simp [show r.val ≠ j.val from fun h => hr (Fin.ext h)]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro r _ hr; simp [show r.val ≠ i.val from fun h => hr (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hj, hi, ↓reduceDIte]; simp [show ∀ r : Fin m, r.val ≠ i.val from fun r h => hi (h ▸ r.isLt)]
        · simp only [hj, hi, ↓reduceDIte]; simp [show ∀ r : Fin m, r.val ≠ j.val from fun r h => hj (h ▸ r.isLt)]
        · simp only [hj, hi, ↓reduceDIte]; simp [show ∀ r : Fin m, r.val ≠ i.val from fun r h => hi (h ▸ r.isLt)]
      have hEMσ_eq2 : Emᵀ * Matrix.diagonal σtop * Em = Matrix.diagonal σ := by
        ext j k
        rw [Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.diagonal_mul, Matrix.transpose_apply, Em, Matrix.of_apply, Matrix.diagonal_apply]
        by_cases hj : j.val < m
        · rw [Finset.sum_eq_single ⟨j.val, hj⟩]
          · simp only [↓reduceIte, one_mul]
            by_cases hjk : j = k
            · subst hjk; simp [σ, hj]
            · simp [hjk, show j.val ≠ k.val from fun h => hjk (Fin.ext h)]
          · intro r _ hr; simp [show r.val ≠ j.val from fun h => hr (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · by_cases hjk : j = k
          · subst hjk; simp only [σ, hj, ↓reduceDIte, ↓reduceIte]
            exact Finset.sum_eq_zero fun r _ => by simp [show r.val ≠ j.val from fun h => hj (h ▸ r.isLt)]
          · simp only [hjk, ↓reduceIte]
            exact Finset.sum_eq_zero fun r _ => by simp [show r.val ≠ j.val from fun h => hj (h ▸ r.isLt)]
      have h2 : ∀ i j : Fin n, (Emᵀ * Matrix.diagonal σtop * Em * Lt) j i =
          (if hj : j.val < m then σtop ⟨j.val, hj⟩ else 0) * Lt j i := fun i j => by
        rw [hEMσ_eq2, Matrix.diagonal_mul]
      intro i j
      rw [h1 i j, h2 i j]
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [σ, hi, hj, ↓reduceDIte]
        set a := σtop ⟨i.val, hi⟩
        set b' := σtop ⟨j.val, hj⟩
        have hpos_a : 0 < a := hσtop ⟨i.val, hi⟩
        have hpos_b : 0 < b' := hσtop ⟨j.val, hj⟩
        have hab : a + b' ≠ 0 := by linarith
        have hba : b' + a ≠ 0 := by linarith
        field_simp [hab, hba]; ring
      · simp only [σ, hi, hj, ↓reduceDIte]; ring
      · simp only [σ, hi, hj, ↓reduceDIte]
        set b' := σtop ⟨j.val, hj⟩
        have hb' : b' ≠ 0 := (hσtop ⟨j.val, hj⟩).ne'
        field_simp [hb']; ring
      · simp only [σ, hi, hj, ↓reduceDIte]; ring
    have hTt_sym : ∀ i j, Tt j i = Tt i j := fun i j => by
      have hT : Ttᵀ = Tt := by dsimp only [Tt, T]; simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    have hLt_sym : ∀ i j, Lt j i = Lt i j := fun i j => by
      have hT : Ltᵀ = Lt := by dsimp only [Lt, L]; simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
    have htr_sum : Matrix.trace (Tt * (Emᵀ * Htilde' * Em)) + Matrix.trace (Tt * (Emᵀ * Matrix.diagonal σtop * Em * Lt)) =
        ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i := by
      rw [← Matrix.trace_add, ← Matrix.mul_add]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change Tt j i * ((Emᵀ * Htilde' * Em) i j + (Emᵀ * Matrix.diagonal σtop * Em * Lt) i j) = _
      rw [hcoeff j i, hTt_sym i j, hLt_sym i j, add_comm (σ j) (σ i)]; ring
    have hsym_sum : ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i =
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
      have hswap : ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i =
          ∑ i : Fin n, ∑ j : Fin n, (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hTt_sym i j, hLt_sym i j]
      have h2eq : 2 * ∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i =
          ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
        calc 2 * _ = (∑ i : Fin n, ∑ j : Fin n, (σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i) +
              (∑ i : Fin n, ∑ j : Fin n, (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i) := by
                rw [two_mul]; congr 1
          _ = ∑ i : Fin n, ∑ j : Fin n, ((σ i * (σ i - σ j) / (σ i + σ j)) * Tt i j * Lt j i +
                (σ j * (σ j - σ i) / (σ j + σ i)) * Tt i j * Lt j i) := by
                simp_rw [← Finset.sum_add_distrib]
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [add_comm (σ j) (σ i)]; ring
      linarith
    rw [htr_sum, hsym_sum]; ring
  exact ⟨W, σ, hW1, hW2, hσ_nn, hσ_sep, hW_proj, hfrob_A, hσ_le, hfp_pos, hfp_deriv⟩

/-! ### 4. Unconditional `FULL_TARGET` Theorems Under `stdGaussMeasure` -/

/-- Exact same-batch expected alignment `f_N(a)` for tall/square matrices (`1 ≤ n ≤ m`). -/
noncomputable def sameBatchFTall {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (σ_w σ_ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (δ b a : ℝ) : ℝ :=
  ∫ z, frobInner (sameBatchG (m := m) X σ_w σ_ε z * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
    (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG (m := m) X σ_w σ_ε z r c))
    ∂(stdGaussMeasure (m * n + m * N))

/-- Exact same-batch expected alignment `f_N(a)` for wide matrices (`1 ≤ m < n`). -/
noncomputable def sameBatchFWide {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (σ_w σ_ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (δ b a : ℝ) : ℝ :=
  ∫ z, frobInner (sameBatchG (m := m) X σ_w σ_ε z * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
    (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG (m := m) X σ_w σ_ε z r c))
    ∂(stdGaussMeasure (m * n + m * N))

/-- Exact same-batch expected curvature cost `g_N(a)` for wide matrices (`1 ≤ m < n`). -/
noncomputable def sameBatchGWide {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ)
    (σ_w σ_ε : ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) (b a : ℝ) : ℝ :=
  ∫ z, Matrix.trace (orthDiag Q (fun j => s j ^ (-2 * b)) *
    wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG (m := m) X σ_w σ_ε z r c))
    ∂(stdGaussMeasure (m * n + m * N))

set_option maxHeartbeats 800000 in
/-- **M39-R Theorem 1 (`m39_tall_square_gaussian_full_target`)**:
Unconditional `FULL_TARGET` for **every** `1 ≤ n ≤ m`, `N ≥ 1`, `σ_w, σ_ε > 0`, `b : ℝ`,
and `X : Matrix (Fin n) (Fin N) ℝ` with SPD non-scalar sample covariance `S = Q diag(s) Qᵀ`:
1. Exact tower-law risk identity under `stdGaussMeasure (m * n + m * N)` with constant `g₀ = ∑ s_j^{-2b}`;
2. `f_N(a) > 0` for all `a : ℝ`, `StrictMonoOn f_N (Iic (b + p_-))`, `StrictAntiOn f_N (Ici (b + p_+))`;
3. **Every** global minimizer `a*` (for any `h > 0`, or LR-optimized `R*`) lies in `[b + p_-, b + p_+]`! -/
theorem m39_tall_square_gaussian_full_target {m n N : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFTall (m := m) X σ_w σ_ε Q s δ b
    let g₀ := ∑ j : Fin n, s j ^ (-2 * b)
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g₀ ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀) →
      aStar ∈ Set.Icc (b + pMin) (b + pMax)) := by
  intro μ δ pMin pMax Rmat f g₀
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hS_spd : IsSPD (sampleCov X) := sampleCov_isSPD_of_pos_eig Q s hQ1 hQ2 hs hS
  have hbounds := pMin_pMax_bounds hs hδ hns
  have hfull := sameBatchG_ae_tall_full_rank hnm (σ_ε := σ_ε) hσw hS_spd
  obtain ⟨perm, Q', s', p₀, hp₀, hQ'1, hQ'2, hs'_eq, hs'_mono, hgap, horth⟩ :=
    exists_sorted_orthDiag Q s hQ1 hQ2 hns
  have hS' : sampleCov X = orthDiag Q' s' := by rw [hs'_eq]; exact hS.trans (horth s)
  have hs' : ∀ j, 0 < s' j := fun j => by rw [hs'_eq]; exact hs (perm j)
  have hK_eq : (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      orthDiag Q (fun j => (s j + δ)⁻¹) := by
    have hsum : orthDiag Q s + δ • (1 : Matrix (Fin n) (Fin n) ℝ) = orthDiag Q (fun j => s j + δ) := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = orthDiag Q (fun _ => 1) := by simp [orthDiag, hQ1]
      rw [h1]; ext i j; simp [orthDiag, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hS, hsum]; exact orthDiag_inv hQ1 hQ2 fun j => by linarith [hs j]
  have hrisk : ∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g₀ := fun h a => by
    have ht := same_batch_expected_risk_tower (m := m) (n := n) hN X hσw hσε
      (tallPolarOp Q s (a + 1 / 2)) (tallPolarOp_measurable Q s (a + 1 / 2))
      (tallPolarOp_specLe Q s (a + 1 / 2)) Rmat h
    have hf_eq : ∫ z, frobInner (sameBatchG X σ_w σ_ε z * (sampleCov X + δ • 1)⁻¹)
        (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat) ∂μ = f a := by
      dsimp only [f, sameBatchFTall]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [hK_eq]; unfold frobInner
      set Gz := sameBatchG X σ_w σ_ε z
      set Pz := tallPolarOp Q s (a + 1 / 2) (fun r c => Gz r c)
      set Kmat := orthDiag Q (fun j => (s j + δ)⁻¹)
      calc Matrix.trace ((Gz * Kmat)ᵀ * (Pz * Rmat))
          = Matrix.trace (((Gz * Kmat)ᵀ * Pz) * Rmat) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Rmat * ((Gz * Kmat)ᵀ * Pz)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Gz * Kmat * Rmat)ᵀ * Pz) := by
              rw [Matrix.transpose_mul (Gz * Kmat) Rmat, show Rmatᵀ = Rmat from orthDiag_transpose Q _]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Gz * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))ᵀ * Pz) := by
              congr 3; rw [Matrix.mul_assoc, orthDiag_mul hQ2]
    have hg_eq : ∫ z, frobNorm (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat) ^ 2 ∂μ = g₀ := by
      have hpt : ∀ᵐ z ∂μ, frobNorm (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat) ^ 2 = g₀ := by
        filter_upwards [hfull] with z hz
        have hdetA := tall_gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (1 / 2 - (a + 1 / 2)) hz
        have hPTP : (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))ᵀ *
            tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) = 1 :=
          (tallPolarOp_isRectPolar Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) hdetA).1
        unfold frobNorm frobInner
        have htr : Matrix.trace ((tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)ᵀ *
            (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) = g₀ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))ᵀ,
            hPTP, Matrix.one_mul, show Rmatᵀ * Rmat = orthDiag Q (fun j => s j ^ (-2 * b)) by
              dsimp only [Rmat]; rw [orthDiag_transpose, orthDiag_mul hQ2]
              congr 1; funext j; rw [← Real.rpow_add (hs j)]; congr 1; ring]
          dsimp only [orthDiag, g₀]
          set D := Matrix.diagonal (fun j : Fin n => s j ^ (-2 * b))
          rw [show Q * D * Qᵀ = Q * (D * Qᵀ) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm, Matrix.mul_assoc, hQ2, Matrix.mul_one]
          simp [D, Matrix.trace, Matrix.diag]
        rw [htr, Real.sq_sqrt (Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (hs j) _).le)]
      rw [integral_congr_ae hpt, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    rw [ht, hf_eq, hg_eq]
  -- Pointwise integrand & derivative for DCT
  let fp : (Fin (m * n + m * N) → ℝ) → ℝ → ℝ := fun z a =>
    frobInner (sameBatchG X σ_w σ_ε z * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
      (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))
  have hGm : Measurable (fun z (r : Fin m) (c : Fin n) => sameBatchG X σ_w σ_ε z r c) := by
    refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c => ?_
    rw [show (fun z => sameBatchG X σ_w σ_ε z r c) = fun z => dotVec (gVec X σ_w σ_ε r c) z from
      funext fun z => sameBatchG_eq_dot X σ_w σ_ε z r c]
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hfp_m : ∀ a : ℝ, Measurable (fun z => fp z a) := fun a => by
    have heq : (fun z => fp z a) = fun z => ∑ i : Fin m, ∑ j : Fin n,
        (sameBatchG X σ_w σ_ε z * orthDiag Q (fun k => (s k + δ)⁻¹ * s k ^ (-b))) i j *
        tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) i j := by
      funext z; exact frobInner_eq_sum _ _
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ ((tallPolarOp_measurable Q s (a + 1 / 2) i j).comp hGm)
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun l _ => ?_
    exact (((measurable_pi_apply l).comp (measurable_pi_apply i)).comp hGm).mul measurable_const
  let Bmat := orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b))
  have hfp_int : ∀ a : ℝ, Integrable (fun z => fp z a) μ := fun a => by
    refine ((integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul (frobNorm Bmat * Real.sqrt (n : ℝ))).mono'
      (hfp_m a).aestronglyMeasurable (hfull.mono fun z hz => ?_)
    have hPnorm : frobNorm (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) ≤ Real.sqrt (n : ℝ) := by
      have hdetA := tall_gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (1 / 2 - (a + 1 / 2)) hz
      have hPTP : (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))ᵀ *
          tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) = 1 :=
        (tallPolarOp_isRectPolar Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) hdetA).1
      unfold frobNorm frobInner; rw [hPTP]; simp [Matrix.trace, Matrix.diag]
    have hcs : |fp z a| ≤ frobNorm (sameBatchG X σ_w σ_ε z * Bmat) *
        frobNorm (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) := by
      dsimp only [fp]; rw [frobInner_eq_sum]
      have hsq : (∑ i : Fin m, ∑ j : Fin n, (sameBatchG X σ_w σ_ε z * Bmat) i j *
          tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) i j) ^ 2 ≤
          frobNorm (sameBatchG X σ_w σ_ε z * Bmat) ^ 2 *
          frobNorm (tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) ^ 2 := by
        rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin m × Fin n => (sameBatchG X σ_w σ_ε z * Bmat) p.1 p.2)
          (fun p : Fin m × Fin n => tallPolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) p.1 p.2)
      rw [← mul_pow, ← sq_abs] at hsq
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs]
    calc |fp z a| ≤ (frobNorm (sameBatchG X σ_w σ_ε z) * frobNorm Bmat) * Real.sqrt (n : ℝ) :=
          hcs.trans (mul_le_mul (frobNorm_mul_le _ _) hPnorm (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = frobNorm Bmat * Real.sqrt (n : ℝ) * frobNorm (sameBatchG X σ_w σ_ε z) := by ring
  -- Positivity `f a > 0` for all `a : ℝ`
  have hf_pos : ∀ a : ℝ, 0 < f a := fun a => by
    let τmin := Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j => tauEig (s j) δ b a)
    have hτmin_pos : 0 < τmin := (Finset.lt_inf'_iff _).mpr fun j _ =>
      div_pos (Real.rpow_pos_of_pos (hs j) _) (by linarith [hs j])
    have hnn_ae : ∀ᵐ z ∂μ, 0 ≤ fp z a := hfull.mono fun z hz => by
      obtain ⟨_, σ, _, _, hσ, _, _, _, hlb, _⟩ := tall_pointwise_deriv hn Q s δ b a _ hQ1 hQ2 hs hδ hz
      exact le_trans (mul_nonneg (Finset.sum_nonneg fun i _ => (hσ i).le) hτmin_pos.le) hlb
    have hpos_ae : ∀ᵐ z ∂μ, 0 < fp z a := hfull.mono fun z hz => by
      obtain ⟨_, σ, _, _, hσ, _, _, _, hlb, _⟩ := tall_pointwise_deriv hn Q s δ b a _ hQ1 hQ2 hs hδ hz
      exact lt_of_lt_of_le (mul_pos (Finset.sum_pos (fun i _ => hσ i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩) hτmin_pos) hlb
    have hpos_iff := integral_pos_iff_support_of_nonneg_ae hnn_ae (hfp_int a)
    apply hpos_iff.mpr
    have hsup : μ (Function.support (fun z => fp z a)) = 1 := by
      have : ∀ᵐ z ∂μ, z ∈ Function.support (fun z => fp z a) := hpos_ae.mono fun z hz => hz.ne'
      rw [← measure_univ (μ := μ)]
      exact measure_congr (ae_eq_univ.mpr this)
    rw [hsup]; norm_num
  have hseq_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne')
  -- DCT derivative `HasDerivAt f (∫ z, deriv (fp z) a₀) a₀` + exact sign on `(b + pMax, ∞)` & `(-∞, b + pMin)`
  have hmix_ae := sameBatchG_ae_tall_gram_mix (by omega : 1 ≤ m) (σ_ε := σ_ε) hσw hS_spd Q' hQ'2
    (i₀ := ⟨p₀.val + 1, hp₀⟩) (j₀ := p₀) (by intro h; have hv := congrArg Fin.val h; simp at hv)
  have hf_hasDeriv : ∀ a₀ : ℝ, HasDerivAt f (∫ z, deriv (fp z) a₀ ∂μ) a₀ := fun a₀ => by
    let dfp : (Fin (m * n + m * N) → ℝ) → ℝ → ℝ := fun z a => deriv (fp z) a
    let cA := Real.sqrt (∑ k : Fin n, max (s k ^ (-(a₀ - 1))) (s k ^ (-(a₀ + 1))) ^ 2)
    let cT := Real.sqrt (∑ k : Fin n, (max (s k ^ (a₀ - 1 - b)) (s k ^ (a₀ + 1 - b)) / δ) ^ 2)
    let cL := Real.sqrt (∑ k : Fin n, Real.log (s k) ^ 2)
    let C := (n : ℝ) ^ 2 * cA * cT * cL
    have hcA_nn : 0 ≤ cA := Real.sqrt_nonneg _
    have hcT_nn : 0 ≤ cT := Real.sqrt_nonneg _
    have hcL_nn : 0 ≤ cL := Real.sqrt_nonneg _
    have hdom_bd : ∀ᵐ z ∂μ, ∀ a ∈ Metric.ball a₀ 1, ‖dfp z a‖ ≤ C * frobNorm (sameBatchG X σ_w σ_ε z) := by
      filter_upwards [hfull] with z hz a ha
      have ha_I : a₀ - 1 ≤ a ∧ a ≤ a₀ + 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha; constructor <;> linarith
      obtain ⟨W, σ, hW1, hW2, hσ, _, hfrob_A, hσ_le, _, hder⟩ :=
        tall_pointwise_deriv hn Q s δ b a _ hQ1 hQ2 hs hδ hz
      rw [show dfp z a = _ from hder.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hscale_bd : frobNorm (scaleMat Q s (-a)) ≤ cA := by
        rw [show scaleMat Q s (-a) = orthDiag Q (fun k => s k ^ (-a)) from rfl, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Real.rpow_pos_of_pos (hs k) _).le ?_ 2)
        by_cases h1 : 1 ≤ s k
        · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge (hs k) (le_of_not_ge h1) (by linarith)).trans (le_max_right _ _)
      have hT_bd : frobNorm (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) ≤ cT := by
        rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀
          (div_pos (Real.rpow_pos_of_pos (hs k) _) (by linarith [hs k])).le ?_ 2)
        refine div_le_div₀ (le_trans (Real.rpow_pos_of_pos (hs k) _).le (le_max_left _ _)) ?_ hδ (by linarith [hs k])
        by_cases h1 : 1 ≤ s k
        · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge (hs k) (le_of_not_ge h1) (by linarith)).trans (le_max_left _ _)
      have hL_bd : frobNorm (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) ≤ cL := by
        rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
      have hG_nn : 0 ≤ frobNorm (sameBatchG X σ_w σ_ε z) := Real.sqrt_nonneg _
      have hsum_bd : |∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) *
            (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) i j *
            (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| ≤
          (n : ℝ) ^ 2 * (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL := by
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((σ i - σ j) ^ 2 / (σ i + σ j)) *
                (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) i j *
                (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hσ i, hσ j]))]
                have hk : (σ i - σ j) ^ 2 / (σ i + σ j) ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) := by
                  calc _ ≤ σ i + σ j := cauchy_kernel_le_sum (hσ i).le (hσ j).le
                    _ ≤ 2 * frobNorm (sameBatchG X σ_w σ_ε z * scaleMat Q s (-a)) := by linarith [hσ_le i, hσ_le j]
                    _ ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) :=
                        mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans
                          (mul_le_mul_of_nonneg_left hscale_bd hG_nn)) (by norm_num)
                have ht : |(W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) i j| ≤ cT :=
                  (entry_abs_le_frobNorm _ i j).trans hT_bd
                have hl : |(W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| ≤ cL :=
                  (entry_abs_le_frobNorm _ j i).trans hL_bd
                exact mul_le_mul (mul_le_mul hk ht (abs_nonneg _) (by positivity)) hl (abs_nonneg _) (by positivity)
          _ = (n : ℝ) ^ 2 * (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL := by
              simp [sq]; ring
      have hmul := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)
      exact hmul.trans (by dsimp only [C]; ring_nf; exact le_rfl)
    have hdfp_am : AEStronglyMeasurable (fun z => dfp z a₀) μ := by
      have hseq : ∀ᵐ z ∂μ, Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (fp z (a₀ + 1 / ((k : ℝ) + 1)) - fp z a₀))
          atTop (nhds (dfp z a₀)) := hfull.mono fun z hz => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hder⟩ := tall_pointwise_deriv hn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
        have hs0 := (hasDerivAt_iff_tendsto_slope_zero.mp hder).comp hseq_t
        rw [show dfp z a₀ = _ from hder.deriv]
        exact hs0.congr fun k => by simp [fp, smul_eq_mul, one_div, add_assoc]
      exact aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => ((hfp_m _).sub (hfp_m _)).const_mul _ |>.aestronglyMeasurable) hseq
    have hdom_int : Integrable (fun z => C * frobNorm (sameBatchG X σ_w σ_ε z)) μ :=
      (integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul C
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
      (Eventually.of_forall fun a => (hfp_m a).aestronglyMeasurable) (hfp_int a₀) hdfp_am hdom_bd hdom_int
      (hfull.mono fun z hz a _ => by
        obtain ⟨_, _, _, _, _, _, _, _, _, hder⟩ := tall_pointwise_deriv hn Q s δ b a _ hQ1 hQ2 hs hδ hz
        exact hder.congr_deriv hder.deriv.symm)).2
  have hdfp_int : ∀ a₀ : ℝ, Integrable (fun z => deriv (fp z) a₀) μ := fun a₀ => by
    let cA := Real.sqrt (∑ k : Fin n, (s k ^ (-a₀)) ^ 2)
    let cT := Real.sqrt (∑ k : Fin n, tauEig (s k) δ b a₀ ^ 2)
    let cL := Real.sqrt (∑ k : Fin n, Real.log (s k) ^ 2)
    have hcA_nn : 0 ≤ cA := Real.sqrt_nonneg _
    have hcT_nn : 0 ≤ cT := Real.sqrt_nonneg _
    have hcL_nn : 0 ≤ cL := Real.sqrt_nonneg _
    have hmeas : AEStronglyMeasurable (fun z => deriv (fp z) a₀) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k : ℕ => ((hfp_m (a₀ + 1 / ((k : ℝ) + 1))).sub (hfp_m a₀)).const_mul ((k : ℝ) + 1) |>.aestronglyMeasurable)
        (hfull.mono fun z hz => by
          obtain ⟨_, _, _, _, _, _, _, _, _, hder⟩ := tall_pointwise_deriv hn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
          rw [hder.deriv]
          exact ((hasDerivAt_iff_tendsto_slope_zero.mp hder).comp hseq_t).congr
            fun k => by simp [fp, smul_eq_mul, one_div, add_assoc])
    refine ((integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul ((n : ℝ) ^ 2 * cA * cT * cL)).mono'
      hmeas (hfull.mono fun z hz => ?_)
    obtain ⟨W, σ, hW1, hW2, hσ, _, _, hσ_le, _, hder⟩ := tall_pointwise_deriv hn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
    rw [hder.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hscale_bd : frobNorm (scaleMat Q s (-a₀)) = cA := by
      rw [show scaleMat Q s (-a₀) = orthDiag Q (fun k => s k ^ (-a₀)) from rfl, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hT_bd : frobNorm (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) = cT := by
      rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hL_bd : frobNorm (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) = cL := by
      rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hG_nn : 0 ≤ frobNorm (sameBatchG X σ_w σ_ε z) := Real.sqrt_nonneg _
    have hsum_bd : |∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) *
          (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
          (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| ≤
        (n : ℝ) ^ 2 * (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((σ i - σ j) ^ 2 / (σ i + σ j)) *
              (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
              (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hσ i, hσ j]))]
              have hk : (σ i - σ j) ^ 2 / (σ i + σ j) ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) := by
                calc _ ≤ σ i + σ j := cauchy_kernel_le_sum (hσ i).le (hσ j).le
                  _ ≤ 2 * frobNorm (sameBatchG X σ_w σ_ε z * scaleMat Q s (-a₀)) := by linarith [hσ_le i, hσ_le j]
                  _ ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) :=
                      mul_le_mul_of_nonneg_left (by rw [← hscale_bd]; exact frobNorm_mul_le _ _) (by norm_num)
              exact mul_le_mul (mul_le_mul hk ((entry_abs_le_frobNorm _ i j).trans hT_bd.le) (abs_nonneg _) (by positivity))
                ((entry_abs_le_frobNorm _ j i).trans hL_bd.le) (abs_nonneg _) (by positivity)
        _ = _ := by simp [sq]; ring
    exact (mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by ring_nf; exact le_rfl)
  have hfp_eq_sorted : ∀ z, fp z = fun a =>
      frobInner (sameBatchG X σ_w σ_ε z * orthDiag Q' (fun j => (s' j + δ)⁻¹ * s' j ^ (-b)))
        (tallPolarOp Q' s' (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) := fun z => by
    funext a; dsimp only [fp]
    have h1 : orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)) =
        orthDiag Q' (fun j => (s' j + δ)⁻¹ * s' j ^ (-b)) := by
      rw [horth, hs'_eq]; rfl
    have h2 : scaleMat Q s (1 / 2 - (a + 1 / 2)) = scaleMat Q' s' (1 / 2 - (a + 1 / 2)) := by
      dsimp only [scaleMat]; rw [horth, hs'_eq]; rfl
    rw [h1]; dsimp only [tallPolarOp]; rw [h2]
  have hns' : ∃ i j : Fin n, s' i < s' j := ⟨p₀, ⟨p₀.val + 1, hp₀⟩, hgap⟩
  -- Strict derivative signs outside `[b + pMin, b + pMax]`
  have hderiv_neg : ∀ a₀, b + pMax < a₀ → deriv f a₀ < 0 := fun a₀ ha₀ => by
    rw [(hf_hasDeriv a₀).deriv]
    have hpos_ae : ∀ᵐ z ∂μ, 0 < -deriv (fp z) a₀ := by
      filter_upwards [hfull, hmix_ae] with z hz hmz
      obtain ⟨W, σ, hW1, hW2, hσ, hWGW, _, _, _, hder⟩ :=
        tall_pointwise_deriv hn Q' s' δ b a₀ _ hQ'1 hQ'2 hs' hδ hz
      rw [hfp_eq_sorted z, hder.deriv]
      have hWQ1 : (W * Q') * (W * Q')ᵀ = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ'1, Matrix.one_mul, hW1]
      have hWQ2 : (W * Q')ᵀ * (W * Q') = 1 := Matrix.mul_eq_one_comm.mp hWQ1
      let Mid := scaleMat Q' s' (-a₀) * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * scaleMat Q' s' (-a₀)
      have hconj : (W * Q') * (Q'ᵀ * Mid * Q') * (W * Q')ᵀ = Matrix.diagonal (fun i => σ i ^ 2) := by
        calc (W * Q') * (Q'ᵀ * Mid * Q') * (W * Q')ᵀ
            = W * ((Q' * Q'ᵀ) * Mid * (Q' * Q'ᵀ)) * Wᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = W * Mid * Wᵀ := by rw [hQ'1, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun i => σ i ^ 2) := hWGW
      have hQMid : Q'ᵀ * Mid * Q' =
          Matrix.diagonal (fun j => s' j ^ (-a₀)) *
            (Q'ᵀ * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * Q') *
            Matrix.diagonal (fun j => s' j ^ (-a₀)) := by
        have hQS : Q'ᵀ * scaleMat Q' s' (-a₀) = Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by
          dsimp only [scaleMat, orthDiag]
          calc Q'ᵀ * (Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ)
              = (Q'ᵀ * Q') * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by rw [hQ'2, Matrix.one_mul]
        have hSQ : scaleMat Q' s' (-a₀) * Q' = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) := by
          dsimp only [scaleMat, orthDiag]
          calc Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ * Q'
              = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * (Q'ᵀ * Q') := by simp only [Matrix.mul_assoc]
            _ = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) := by rw [hQ'2, Matrix.mul_one]
        calc Q'ᵀ * Mid * Q'
            = (Q'ᵀ * scaleMat Q' s' (-a₀)) * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) *
                (scaleMat Q' s' (-a₀) * Q') := by dsimp only [Mid]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => s' j ^ (-a₀)) *
                (Q'ᵀ * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * Q') *
                Matrix.diagonal (fun j => s' j ^ (-a₀)) := by rw [hQS, hSQ]; simp only [Matrix.mul_assoc]
      obtain ⟨i₀, j₀, hσsq_ne, hcut_ne⟩ := diag_cut_ne_zero_of_conj_ne_zero (fun i => σ i ^ 2)
        (Q'ᵀ * Mid * Q') (W * Q') hWQ1 hWQ2 hconj p₀ hp₀ (by
          rw [hQMid]; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
          exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (hs' _) _).ne' hmz) (Real.rpow_pos_of_pos (hs' _) _).ne')
      have hσ_ne : σ i₀ ≠ σ j₀ := fun h => hσsq_ne (by rw [h])
      have hT_rw : W * orthDiag Q' (fun k => tauEig (s' k) δ b a₀) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => tauEig (s' k) δ b a₀) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hL_rw : W * orthDiag Q' (fun k => Real.log (s' k)) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => Real.log (s' k)) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hT_rw, hL_rw]
      have hpMax_eq : pMaxEig s' δ hns' = pMax := (pMaxEig_eq_of_eq hs'_eq δ hns' (by simpa [hs'_eq] using hns')).trans (pMaxEig_comp_perm s δ perm hns _)
      have hpos_sum := cauchy_comonotone_pos_of_cut σ (fun k => tauEig (s' k) δ b a₀) (fun k => Real.log (s' k))
        (W * Q')ᵀ hWQ2 hWQ1 (fun i => (hσ i).le)
        (fun x y hxy => tauEig_mono_of_ge_pMax hs' hδ hns' (by linarith) (hs'_mono hxy))
        (fun x y hxy => Real.log_le_log (hs' x) (hs'_mono hxy))
        p₀ hp₀
        (tauEig_strict_of_gt_pMax hs' hδ hns' (by linarith) hgap)
        (Real.log_lt_log (hs' p₀) hgap) i₀ j₀ hσ_ne (by simpa [Matrix.transpose_transpose] using hcut_ne)
      linarith
    have hpos_int : 0 < ∫ z, -deriv (fp z) a₀ ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) (hdfp_int a₀).neg).mpr
        (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
    rw [integral_neg] at hpos_int; linarith
  have hderiv_pos : ∀ a₀, a₀ < b + pMin → 0 < deriv f a₀ := fun a₀ ha₀ => by
    rw [(hf_hasDeriv a₀).deriv]
    have hpos_ae : ∀ᵐ z ∂μ, 0 < deriv (fp z) a₀ := by
      filter_upwards [hfull, hmix_ae] with z hz hmz
      obtain ⟨W, σ, hW1, hW2, hσ, hWGW, _, _, _, hder⟩ :=
        tall_pointwise_deriv hn Q' s' δ b a₀ _ hQ'1 hQ'2 hs' hδ hz
      rw [hfp_eq_sorted z, hder.deriv]
      have hWQ1 : (W * Q') * (W * Q')ᵀ = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ'1, Matrix.one_mul, hW1]
      have hWQ2 : (W * Q')ᵀ * (W * Q') = 1 := Matrix.mul_eq_one_comm.mp hWQ1
      let Mid := scaleMat Q' s' (-a₀) * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * scaleMat Q' s' (-a₀)
      have hconj : (W * Q') * (Q'ᵀ * Mid * Q') * (W * Q')ᵀ = Matrix.diagonal (fun i => σ i ^ 2) := by
        calc (W * Q') * (Q'ᵀ * Mid * Q') * (W * Q')ᵀ
            = W * ((Q' * Q'ᵀ) * Mid * (Q' * Q'ᵀ)) * Wᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = W * Mid * Wᵀ := by rw [hQ'1, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun i => σ i ^ 2) := hWGW
      have hQMid : Q'ᵀ * Mid * Q' =
          Matrix.diagonal (fun j => s' j ^ (-a₀)) *
            (Q'ᵀ * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * Q') *
            Matrix.diagonal (fun j => s' j ^ (-a₀)) := by
        have hQS : Q'ᵀ * scaleMat Q' s' (-a₀) = Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by
          dsimp only [scaleMat, orthDiag]
          calc Q'ᵀ * (Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ)
              = (Q'ᵀ * Q') * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ := by rw [hQ'2, Matrix.one_mul]
        have hSQ : scaleMat Q' s' (-a₀) * Q' = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) := by
          dsimp only [scaleMat, orthDiag]
          calc Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * Q'ᵀ * Q'
              = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) * (Q'ᵀ * Q') := by simp only [Matrix.mul_assoc]
            _ = Q' * Matrix.diagonal (fun j => s' j ^ (-a₀)) := by rw [hQ'2, Matrix.mul_one]
        calc Q'ᵀ * Mid * Q'
            = (Q'ᵀ * scaleMat Q' s' (-a₀)) * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) *
                (scaleMat Q' s' (-a₀) * Q') := by dsimp only [Mid]; simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => s' j ^ (-a₀)) *
                (Q'ᵀ * ((sameBatchG X σ_w σ_ε z)ᵀ * sameBatchG X σ_w σ_ε z) * Q') *
                Matrix.diagonal (fun j => s' j ^ (-a₀)) := by rw [hQS, hSQ]; simp only [Matrix.mul_assoc]
      obtain ⟨i₀, j₀, hσsq_ne, hcut_ne⟩ := diag_cut_ne_zero_of_conj_ne_zero (fun i => σ i ^ 2)
        (Q'ᵀ * Mid * Q') (W * Q') hWQ1 hWQ2 hconj p₀ hp₀ (by
          rw [hQMid]; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
          exact mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos (hs' _) _).ne' hmz) (Real.rpow_pos_of_pos (hs' _) _).ne')
      have hσ_ne : σ i₀ ≠ σ j₀ := fun h => hσsq_ne (by rw [h])
      have hT_rw : W * orthDiag Q' (fun k => tauEig (s' k) δ b a₀) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => tauEig (s' k) δ b a₀) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hL_rw : W * orthDiag Q' (fun k => Real.log (s' k)) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => Real.log (s' k)) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hT_rw, hL_rw]
      have hpMin_eq : pMinEig s' δ hns' = pMin := (pMinEig_eq_of_eq hs'_eq δ hns' (by simpa [hs'_eq] using hns')).trans (pMinEig_comp_perm s δ perm hns _)
      have hneg_sum := cauchy_anticomonotone_neg_of_cut σ (fun k => tauEig (s' k) δ b a₀) (fun k => Real.log (s' k))
        (W * Q')ᵀ hWQ2 hWQ1 (fun i => (hσ i).le)
        (fun x y hxy => tauEig_anti_of_le_pMin hs' hδ hns' (by linarith) (hs'_mono hxy))
        (fun x y hxy => Real.log_le_log (hs' x) (hs'_mono hxy))
        p₀ hp₀
        (tauEig_strict_anti_of_lt_pMin hs' hδ hns' (by linarith) hgap)
        (Real.log_lt_log (hs' p₀) hgap) i₀ j₀ hσ_ne (by simpa [Matrix.transpose_transpose] using hcut_ne)
      linarith
    exact (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) (hdfp_int a₀)).mpr
      (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
  have hcont : Continuous f := Differentiable.continuous fun a => (hf_hasDeriv a).differentiableAt
  have hinc : StrictMonoOn f (Set.Iic (b + pMin)) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hcont.continuousOn fun x hx =>
      hderiv_pos x (by simpa [interior_Iic] using hx)
  have hdec : StrictAntiOn f (Set.Ici (b + pMax)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) hcont.continuousOn fun x hx =>
      hderiv_neg x (by simpa [interior_Ici] using hx)
  exact ⟨hrisk, hbounds, hf_pos, hinc, hdec, fun h hh aStar hopt =>
    exponent_localization_of_const_g hh hinc hdec hopt⟩

set_option maxHeartbeats 1200000 in
/-- **M39-R Theorem 2 (`m39_wide_gaussian_full_target`)**:
Unconditional `FULL_TARGET` for **every** wide matrix `1 ≤ m < n`, `N ≥ 1`, `σ_w, σ_ε > 0`,
and `X : Matrix (Fin n) (Fin N) ℝ` with SPD non-scalar sample covariance `S = Q diag(s) Qᵀ`:
1. Exact tower-law risk identity under `stdGaussMeasure (m * n + m * N)` with `f_N(a)` and `g_N(a)`;
2. `f_N(a) > 0`, `g_N(a) > 0`, `StrictMonoOn f_N (Iic (b + p_-))`, `StrictAntiOn f_N (Ici (b + p_+))`;
3. For `b = 0`: `g_N(a) = m` (constant), so every global minimizer satisfies `a* ∈ [p_-, p_+]`;
4. For `b > 0`: `g_N'(a) > 0` for ALL `a : ℝ` (`StrictMono g_N`), so every global minimizer
   satisfies **`a* < b + p_+` strictly** for BOTH fixed `h > 0` and LR-optimized expected risk! -/
theorem m39_wide_gaussian_full_target {m n N : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ j, 0 < s j)
    (hns : ∃ i j : Fin n, s i < s j)
    (hS : sampleCov X = orthDiag Q s) (b : ℝ) (hb : 0 ≤ b) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let pMin := pMinEig s δ hns
    let pMax := pMaxEig s δ hns
    let Rmat := orthDiag Q (fun j => s j ^ (-b))
    let f := sameBatchFWide (m := m) X σ_w σ_ε Q s δ b
    let g := sameBatchGWide (m := m) X σ_w σ_ε Q s b
    (∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) ∧
    (0 < pMin ∧ pMin ≤ pMax ∧ pMax < 1) ∧
    (∀ a : ℝ, 0 < f a) ∧
    (∀ a : ℝ, 0 < g a) ∧
    StrictMonoOn f (Set.Iic (b + pMin)) ∧
    StrictAntiOn f (Set.Ici (b + pMax)) ∧
    (b = 0 → ∀ h > 0, ∀ aStar : ℝ,
      (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
        (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
      aStar ∈ Set.Icc pMin pMax) ∧
    (0 < b →
      StrictMono g ∧
      (∀ h > 0, ∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f aStar + (h ^ 2 / 2) * g aStar ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a) →
        aStar < b + pMax) ∧
      (∀ aStar : ℝ,
        (∀ a : ℝ, (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
          (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - (1 / 2 : ℝ) * (f a ^ 2 / g a)) →
        aStar < b + pMax)) := by
  intro μ δ pMin pMax Rmat f g
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hn_pos : 0 < n := by omega
  have hS_spd : IsSPD (sampleCov X) := sampleCov_isSPD_of_pos_eig Q s hQ1 hQ2 hs hS
  have hbounds := pMin_pMax_bounds hs hδ hns
  have hfull := sameBatchG_ae_wide_full_rank hmn.le (σ_ε := σ_ε) hσw hS_spd
  obtain ⟨perm, Q', s', p₀, hp₀, hQ'1, hQ'2, hs'_eq, hs'_mono, hgap, horth⟩ :=
    exists_sorted_orthDiag Q s hQ1 hQ2 hns
  have hs' : ∀ j, 0 < s' j := fun j => by rw [hs'_eq]; exact hs (perm j)
  have hS_eq : ∀ a : ℝ, scaleMat Q s (1 / 2 - (a + 1 / 2)) = orthDiag Q (fun j => s j ^ (-a)) := fun a => by
    dsimp only [scaleMat]; congr 1; funext j; congr 1; ring
  have hK_eq : (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      orthDiag Q (fun j => (s j + δ)⁻¹) := by
    have hsum : orthDiag Q s + δ • (1 : Matrix (Fin n) (Fin n) ℝ) = orthDiag Q (fun j => s j + δ) := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) = orthDiag Q (fun _ => 1) := by simp [orthDiag, hQ1]
      rw [h1]; ext i j; simp [orthDiag, Matrix.mul_apply, Matrix.diagonal, Matrix.transpose_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hS, hsum]; exact orthDiag_inv hQ1 hQ2 fun j => by linarith [hs j]
  have hGm : Measurable (fun z (r : Fin m) (c : Fin n) => sameBatchG X σ_w σ_ε z r c) := by
    refine measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun c => ?_
    rw [show (fun z => sameBatchG X σ_w σ_ε z r c) = fun z => dotVec (gVec X σ_w σ_ε r c) z from
      funext fun z => sameBatchG_eq_dot X σ_w σ_ε z r c]
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hrisk : ∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z -
        h • (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) - h * f a + (h ^ 2 / 2) * g a := fun h a => by
    have ht := same_batch_expected_risk_tower (m := m) (n := n) hN X hσw hσε
      (widePolarOp Q s (a + 1 / 2)) (widePolarOp_measurable Q s (a + 1 / 2))
      (widePolarOp_specLe Q s (a + 1 / 2)) Rmat h
    have hf_eq : ∫ z, frobInner (sameBatchG X σ_w σ_ε z * (sampleCov X + δ • 1)⁻¹)
        (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat) ∂μ = f a := by
      dsimp only [f, sameBatchFWide]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      rw [hK_eq]; unfold frobInner
      set Gz := sameBatchG X σ_w σ_ε z
      set Pz := widePolarOp Q s (a + 1 / 2) (fun r c => Gz r c)
      set Kmat := orthDiag Q (fun j => (s j + δ)⁻¹)
      calc Matrix.trace ((Gz * Kmat)ᵀ * (Pz * Rmat))
          = Matrix.trace (((Gz * Kmat)ᵀ * Pz) * Rmat) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Rmat * ((Gz * Kmat)ᵀ * Pz)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Gz * Kmat * Rmat)ᵀ * Pz) := by
              rw [Matrix.transpose_mul (Gz * Kmat) Rmat, show Rmatᵀ = Rmat from orthDiag_transpose Q _]; simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((Gz * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))ᵀ * Pz) := by
              congr 3; rw [Matrix.mul_assoc, orthDiag_mul hQ2]
    have hg_eq : ∫ z, frobNorm (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Rmat) ^ 2 ∂μ = g a := by
      dsimp only [g, sameBatchGWide]
      refine integral_congr_ae (hfull.mono fun z hz => ?_)
      have hdetA := (gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (a + 1 / 2)).mpr hz
      have htr := frobNorm_widePolarOp_R_sq_eq_trace Q s (b + 1 / 2) (a + 1 / 2) (sameBatchG X σ_w σ_ε z) hQ2 hs hdetA
      simpa only [show 1 / 2 - (b + 1 / 2) = -b by ring, show 1 - 2 * (b + 1 / 2) = -2 * b by ring] using htr
    rw [ht, hf_eq, hg_eq]
  -- Integrability & derivative of `f_N(a)`
  let fp : (Fin (m * n + m * N) → ℝ) → ℝ → ℝ := fun z a =>
    frobInner (sameBatchG X σ_w σ_ε z * orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)))
      (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))
  have hfp_m : ∀ a : ℝ, Measurable (fun z => fp z a) := fun a => by
    have heq : (fun z => fp z a) = fun z => ∑ i : Fin m, ∑ j : Fin n,
        (sameBatchG X σ_w σ_ε z * orthDiag Q (fun k => (s k + δ)⁻¹ * s k ^ (-b))) i j *
        widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) i j := by
      funext z; exact frobInner_eq_sum _ _
    rw [heq]
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    refine Measurable.mul ?_ ((widePolarOp_measurable Q s (a + 1 / 2) i j).comp hGm)
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ =>
      (((measurable_pi_apply l).comp (measurable_pi_apply i)).comp hGm).mul measurable_const
  let Bmat := orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b))
  have hfp_int : ∀ a : ℝ, Integrable (fun z => fp z a) μ := fun a => by
    refine ((integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul (frobNorm Bmat * Real.sqrt (m : ℝ))).mono'
      (hfp_m a).aestronglyMeasurable (hfull.mono fun z hz => ?_)
    have hdetA := (gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (a + 1 / 2)).mpr hz
    have hPnorm : frobNorm (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) ≤ Real.sqrt (m : ℝ) := by
      have hpr := wideProjOp_props Q s (a + 1 / 2) (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hdetA
      unfold frobNorm frobInner
      rw [widePolarOp_transpose_mul_self Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) hdetA, hpr.2.2.1]
    have hcs : |fp z a| ≤ frobNorm (sameBatchG X σ_w σ_ε z * Bmat) *
        frobNorm (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) := by
      dsimp only [fp]; rw [frobInner_eq_sum]
      have hsq : (∑ i : Fin m, ∑ j : Fin n, (sameBatchG X σ_w σ_ε z * Bmat) i j *
          widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) i j) ^ 2 ≤
          frobNorm (sameBatchG X σ_w σ_ε z * Bmat) ^ 2 *
          frobNorm (widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) ^ 2 := by
        rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun p : Fin m × Fin n => (sameBatchG X σ_w σ_ε z * Bmat) p.1 p.2)
          (fun p : Fin m × Fin n => widePolarOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) p.1 p.2)
      rw [← mul_pow, ← sq_abs] at hsq
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [Real.norm_eq_abs]
    calc |fp z a| ≤ (frobNorm (sameBatchG X σ_w σ_ε z) * frobNorm Bmat) * Real.sqrt (m : ℝ) :=
          hcs.trans (mul_le_mul (frobNorm_mul_le _ _) hPnorm (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      _ = frobNorm Bmat * Real.sqrt (m : ℝ) * frobNorm (sameBatchG X σ_w σ_ε z) := by ring
  have hf_pos : ∀ a : ℝ, 0 < f a := fun a => by
    have hpos_ae : ∀ᵐ z ∂μ, 0 < fp z a := hfull.mono fun z hz =>
      (wide_pointwise_deriv hm hmn Q s δ b a _ hQ1 hQ2 hs hδ hz).choose_spec.choose_spec.2.2.2.2.2.2.2.1
    exact (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) (hfp_int a)).mpr
      (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
  have hseq_t : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhdsWithin 0 ({(0 : ℝ)}ᶜ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k => (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne')
  have hf_hasDeriv : ∀ a₀ : ℝ, HasDerivAt f (∫ z, deriv (fp z) a₀ ∂μ) a₀ := fun a₀ => by
    let cA := Real.sqrt (∑ k : Fin n, max (s k ^ (-(a₀ - 1))) (s k ^ (-(a₀ + 1))) ^ 2)
    let cT := Real.sqrt (∑ k : Fin n, (max (s k ^ (a₀ - 1 - b)) (s k ^ (a₀ + 1 - b)) / δ) ^ 2)
    let cL := Real.sqrt (∑ k : Fin n, Real.log (s k) ^ 2)
    let C := (n : ℝ) ^ 2 * cA * cT * cL
    have hcA_nn : 0 ≤ cA := Real.sqrt_nonneg _
    have hcT_nn : 0 ≤ cT := Real.sqrt_nonneg _
    have hcL_nn : 0 ≤ cL := Real.sqrt_nonneg _
    have hdom_bd : ∀ᵐ z ∂μ, ∀ a ∈ Metric.ball a₀ 1, ‖deriv (fp z) a‖ ≤ C * frobNorm (sameBatchG X σ_w σ_ε z) := by
      filter_upwards [hfull] with z hz a ha
      have ha_I : a₀ - 1 ≤ a ∧ a ≤ a₀ + 1 := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha; constructor <;> linarith
      obtain ⟨W, σ, hW1, hW2, hσ, _, _, _, hσ_le, _, hder⟩ :=
        wide_pointwise_deriv hm hmn Q s δ b a _ hQ1 hQ2 hs hδ hz
      rw [hder.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hscale_bd : frobNorm (scaleMat Q s (-a)) ≤ cA := by
        rw [show scaleMat Q s (-a) = orthDiag Q (fun k => s k ^ (-a)) from rfl, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (Real.rpow_pos_of_pos (hs k) _).le ?_ 2)
        by_cases h1 : 1 ≤ s k
        · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_max_left _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge (hs k) (le_of_not_ge h1) (by linarith)).trans (le_max_right _ _)
      have hT_bd : frobNorm (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) ≤ cT := by
        rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ => pow_le_pow_left₀
          (div_pos (Real.rpow_pos_of_pos (hs k) _) (by linarith [hs k])).le ?_ 2)
        refine div_le_div₀ (le_trans (Real.rpow_pos_of_pos (hs k) _).le (le_max_left _ _)) ?_ hδ (by linarith [hs k])
        by_cases h1 : 1 ≤ s k
        · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge (hs k) (le_of_not_ge h1) (by linarith)).trans (le_max_left _ _)
      have hL_bd : frobNorm (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) = cL := by
        rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
      have hG_nn : 0 ≤ frobNorm (sameBatchG X σ_w σ_ε z) := Real.sqrt_nonneg _
      have hsum_bd : |∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) *
            (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) i j *
            (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| ≤
          (n : ℝ) ^ 2 * (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL := by
        calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((σ i - σ j) ^ 2 / (σ i + σ j)) *
                (W * orthDiag Q (fun k => tauEig (s k) δ b a) * Wᵀ) i j *
                (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hσ i, hσ j]))]
                have hk : (σ i - σ j) ^ 2 / (σ i + σ j) ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) := by
                  calc _ ≤ σ i + σ j := cauchy_kernel_le_sum (hσ i) (hσ j)
                    _ ≤ 2 * frobNorm (sameBatchG X σ_w σ_ε z * scaleMat Q s (-a)) := by linarith [hσ_le i, hσ_le j]
                    _ ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) :=
                        mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans
                          (mul_le_mul_of_nonneg_left hscale_bd hG_nn)) (by norm_num)
                exact mul_le_mul (mul_le_mul hk ((entry_abs_le_frobNorm _ i j).trans hT_bd) (abs_nonneg _) (by positivity))
                  ((entry_abs_le_frobNorm _ j i).trans hL_bd.le) (abs_nonneg _) (by positivity)
          _ = _ := by simp [sq]; ring
      exact (mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by dsimp only [C]; ring_nf; exact le_rfl)
    have hdfp_am : AEStronglyMeasurable (fun z => deriv (fp z) a₀) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k : ℕ => ((hfp_m (a₀ + 1 / ((k : ℝ) + 1))).sub (hfp_m a₀)).const_mul ((k : ℝ) + 1) |>.aestronglyMeasurable)
        (hfull.mono fun z hz => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hder⟩ := wide_pointwise_deriv hm hmn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
          rw [hder.deriv]
          exact ((hasDerivAt_iff_tendsto_slope_zero.mp hder).comp hseq_t).congr
            fun k => by simp [fp, smul_eq_mul, one_div, add_assoc])
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
      (Eventually.of_forall fun a => (hfp_m a).aestronglyMeasurable) (hfp_int a₀) hdfp_am hdom_bd
      ((integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul C)
      (hfull.mono fun z hz a _ => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, hder⟩ := wide_pointwise_deriv hm hmn Q s δ b a _ hQ1 hQ2 hs hδ hz
        exact hder.congr_deriv hder.deriv.symm)).2
  have hdfp_int : ∀ a₀ : ℝ, Integrable (fun z => deriv (fp z) a₀) μ := fun a₀ => by
    let cA := Real.sqrt (∑ k : Fin n, (s k ^ (-a₀)) ^ 2)
    let cT := Real.sqrt (∑ k : Fin n, tauEig (s k) δ b a₀ ^ 2)
    let cL := Real.sqrt (∑ k : Fin n, Real.log (s k) ^ 2)
    have hcA_nn : 0 ≤ cA := Real.sqrt_nonneg _
    have hcT_nn : 0 ≤ cT := Real.sqrt_nonneg _
    have hcL_nn : 0 ≤ cL := Real.sqrt_nonneg _
    have hmeas : AEStronglyMeasurable (fun z => deriv (fp z) a₀) μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k : ℕ => ((hfp_m (a₀ + 1 / ((k : ℝ) + 1))).sub (hfp_m a₀)).const_mul ((k : ℝ) + 1) |>.aestronglyMeasurable)
        (hfull.mono fun z hz => by
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hder⟩ := wide_pointwise_deriv hm hmn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
          rw [hder.deriv]
          exact ((hasDerivAt_iff_tendsto_slope_zero.mp hder).comp hseq_t).congr
            fun k => by simp [fp, smul_eq_mul, one_div, add_assoc])
    refine ((integrable_frobNorm_sameBatchG (m := m) X σ_w σ_ε).const_mul ((n : ℝ) ^ 2 * cA * cT * cL)).mono'
      hmeas (hfull.mono fun z hz => ?_)
    obtain ⟨W, σ, hW1, hW2, hσ, _, _, _, hσ_le, _, hder⟩ := wide_pointwise_deriv hm hmn Q s δ b a₀ _ hQ1 hQ2 hs hδ hz
    rw [hder.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hscale_bd : frobNorm (scaleMat Q s (-a₀)) = cA := by
      rw [show scaleMat Q s (-a₀) = orthDiag Q (fun k => s k ^ (-a₀)) from rfl, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hT_bd : frobNorm (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) = cT := by
      rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hL_bd : frobNorm (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) = cL := by
      rw [frobNorm_conj_orth W _ hW1 hW2, frobNorm_orthDiag_eq Q _ hQ1 hQ2]
    have hG_nn : 0 ≤ frobNorm (sameBatchG X σ_w σ_ε z) := Real.sqrt_nonneg _
    have hsum_bd : |∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) *
          (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
          (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| ≤
        (n : ℝ) ^ 2 * (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((σ i - σ j) ^ 2 / (σ i + σ j)) *
              (W * orthDiag Q (fun k => tauEig (s k) δ b a₀) * Wᵀ) i j *
              (W * orthDiag Q (fun k => Real.log (s k)) * Wᵀ) j i| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA)) * cT * cL :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hσ i, hσ j]))]
              have hk : (σ i - σ j) ^ 2 / (σ i + σ j) ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) := by
                calc _ ≤ σ i + σ j := cauchy_kernel_le_sum (hσ i) (hσ j)
                  _ ≤ 2 * frobNorm (sameBatchG X σ_w σ_ε z * scaleMat Q s (-a₀)) := by linarith [hσ_le i, hσ_le j]
                  _ ≤ 2 * (frobNorm (sameBatchG X σ_w σ_ε z) * cA) :=
                      mul_le_mul_of_nonneg_left (by rw [← hscale_bd]; exact frobNorm_mul_le _ _) (by norm_num)
              exact mul_le_mul (mul_le_mul hk ((entry_abs_le_frobNorm _ i j).trans hT_bd.le) (abs_nonneg _) (by positivity))
                ((entry_abs_le_frobNorm _ j i).trans hL_bd.le) (abs_nonneg _) (by positivity)
        _ = _ := by simp [sq]; ring
    exact (mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by ring_nf; exact le_rfl)
  -- Wide `f_N'` signs using `sameBatchG_ae_wide_proj_mix`!
  have hfp_eq_sorted : ∀ z, fp z = fun a =>
      frobInner (sameBatchG X σ_w σ_ε z * orthDiag Q' (fun j => (s' j + δ)⁻¹ * s' j ^ (-b)))
        (widePolarOp Q' s' (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) := fun z => by
    funext a; dsimp only [fp]
    have h1 : orthDiag Q (fun j => (s j + δ)⁻¹ * s j ^ (-b)) =
        orthDiag Q' (fun j => (s' j + δ)⁻¹ * s' j ^ (-b)) := by
      rw [horth, hs'_eq]; rfl
    have h2 : scaleMat Q s (1 / 2 - (a + 1 / 2)) = scaleMat Q' s' (1 / 2 - (a + 1 / 2)) := by
      dsimp only [scaleMat]; rw [horth, hs'_eq]; rfl
    rw [h1]; dsimp only [widePolarOp]; rw [h2]
  have hns' : ∃ i j : Fin n, s' i < s' j := ⟨p₀, ⟨p₀.val + 1, hp₀⟩, hgap⟩
  have hpMax_eq : pMaxEig s' δ hns' = pMax := (pMaxEig_eq_of_eq hs'_eq δ hns' (by simpa [hs'_eq] using hns')).trans (pMaxEig_comp_perm s δ perm hns _)
  have hpMin_eq : pMinEig s' δ hns' = pMin := (pMinEig_eq_of_eq hs'_eq δ hns' (by simpa [hs'_eq] using hns')).trans (pMinEig_comp_perm s δ perm hns _)
  have hne_cut : (⟨p₀.val + 1, hp₀⟩ : Fin n) ≠ p₀ := by intro h; have hv := congrArg Fin.val h; simp at hv
  have hderiv_neg : ∀ a₀, b + pMax < a₀ → deriv f a₀ < 0 := fun a₀ ha₀ => by
    rw [(hf_hasDeriv a₀).deriv]
    have hmix_a := sameBatchG_ae_wide_proj_mix hm hmn (σ_ε := σ_ε) hσw hS_spd Q' s' hQ'1 hQ'2 hs' a₀ hne_cut
    have hpos_ae : ∀ᵐ z ∂μ, 0 < -deriv (fp z) a₀ := by
      filter_upwards [hfull, hmix_a] with z hz hmz
      obtain ⟨W, σ, hW1, hW2, hσ, hσ_sep, hWproj, _, _, _, hder⟩ :=
        wide_pointwise_deriv hm hmn Q' s' δ b a₀ _ hQ'1 hQ'2 hs' hδ hz
      rw [hfp_eq_sorted z, hder.deriv]
      have hWQ1 : (W * Q') * (W * Q')ᵀ = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ'1, Matrix.one_mul, hW1]
      have hWQ2 : (W * Q')ᵀ * (W * Q') = 1 := Matrix.mul_eq_one_comm.mp hWQ1
      have hconj : (W * Q') * (Q'ᵀ * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q') * (W * Q')ᵀ =
          Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := by
        calc (W * Q') * (Q'ᵀ * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q') * (W * Q')ᵀ
            = W * ((Q' * Q'ᵀ) * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * (Q' * Q'ᵀ)) * Wᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = W * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Wᵀ := by
                rw [hQ'1, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := hWproj
      obtain ⟨i₀, j₀, hd_ne, hcut_ne⟩ := diag_cut_ne_zero_of_conj_ne_zero
        (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) _ (W * Q') hWQ1 hWQ2 hconj p₀ hp₀ hmz
      have hσ_ne : σ i₀ ≠ σ j₀ := by
        by_cases hi : i₀.val < m <;> by_cases hj : j₀.val < m
        · exfalso; exact hd_ne (by simp [hi, hj])
        · exact hσ_sep i₀ j₀ hi (by omega)
        · exact (hσ_sep j₀ i₀ hj (by omega)).symm
        · exfalso; exact hd_ne (by simp [hi, hj])
      have hT_rw : W * orthDiag Q' (fun k => tauEig (s' k) δ b a₀) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => tauEig (s' k) δ b a₀) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hL_rw : W * orthDiag Q' (fun k => Real.log (s' k)) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => Real.log (s' k)) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hT_rw, hL_rw]
      have hpos_sum := cauchy_comonotone_pos_of_cut σ (fun k => tauEig (s' k) δ b a₀) (fun k => Real.log (s' k))
        (W * Q')ᵀ hWQ2 hWQ1 hσ
        (fun x y hxy => tauEig_mono_of_ge_pMax hs' hδ hns' (by linarith) (hs'_mono hxy))
        (fun x y hxy => Real.log_le_log (hs' x) (hs'_mono hxy))
        p₀ hp₀ (tauEig_strict_of_gt_pMax hs' hδ hns' (by linarith) hgap)
        (Real.log_lt_log (hs' p₀) hgap) i₀ j₀ hσ_ne (by simpa [Matrix.transpose_transpose] using hcut_ne)
      linarith
    have hpos_int : 0 < ∫ z, -deriv (fp z) a₀ ∂μ :=
      (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) (hdfp_int a₀).neg).mpr
        (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
    rw [integral_neg] at hpos_int; linarith
  have hderiv_pos : ∀ a₀, a₀ < b + pMin → 0 < deriv f a₀ := fun a₀ ha₀ => by
    rw [(hf_hasDeriv a₀).deriv]
    have hmix_a := sameBatchG_ae_wide_proj_mix hm hmn (σ_ε := σ_ε) hσw hS_spd Q' s' hQ'1 hQ'2 hs' a₀ hne_cut
    have hpos_ae : ∀ᵐ z ∂μ, 0 < deriv (fp z) a₀ := by
      filter_upwards [hfull, hmix_a] with z hz hmz
      obtain ⟨W, σ, hW1, hW2, hσ, hσ_sep, hWproj, _, _, _, hder⟩ :=
        wide_pointwise_deriv hm hmn Q' s' δ b a₀ _ hQ'1 hQ'2 hs' hδ hz
      rw [hfp_eq_sorted z, hder.deriv]
      have hWQ1 : (W * Q') * (W * Q')ᵀ = 1 := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q', hQ'1, Matrix.one_mul, hW1]
      have hWQ2 : (W * Q')ᵀ * (W * Q') = 1 := Matrix.mul_eq_one_comm.mp hWQ1
      have hconj : (W * Q') * (Q'ᵀ * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q') * (W * Q')ᵀ =
          Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := by
        calc (W * Q') * (Q'ᵀ * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q') * (W * Q')ᵀ
            = W * ((Q' * Q'ᵀ) * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * (Q' * Q'ᵀ)) * Wᵀ := by
                rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = W * wideProjOp Q' s' (a₀ + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Wᵀ := by
                rw [hQ'1, Matrix.one_mul, Matrix.mul_one]
          _ = Matrix.diagonal (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) := hWproj
      obtain ⟨i₀, j₀, hd_ne, hcut_ne⟩ := diag_cut_ne_zero_of_conj_ne_zero
        (fun k : Fin n => if k.val < m then (1 : ℝ) else 0) _ (W * Q') hWQ1 hWQ2 hconj p₀ hp₀ hmz
      have hσ_ne : σ i₀ ≠ σ j₀ := by
        by_cases hi : i₀.val < m <;> by_cases hj : j₀.val < m
        · exfalso; exact hd_ne (by simp [hi, hj])
        · exact hσ_sep i₀ j₀ hi (by omega)
        · exact (hσ_sep j₀ i₀ hj (by omega)).symm
        · exfalso; exact hd_ne (by simp [hi, hj])
      have hT_rw : W * orthDiag Q' (fun k => tauEig (s' k) δ b a₀) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => tauEig (s' k) δ b a₀) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hL_rw : W * orthDiag Q' (fun k => Real.log (s' k)) * Wᵀ =
          ((W * Q')ᵀ)ᵀ * Matrix.diagonal (fun k => Real.log (s' k)) * (W * Q')ᵀ := by
        dsimp only [orthDiag]; rw [Matrix.transpose_transpose, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      rw [hT_rw, hL_rw]
      have hneg_sum := cauchy_anticomonotone_neg_of_cut σ (fun k => tauEig (s' k) δ b a₀) (fun k => Real.log (s' k))
        (W * Q')ᵀ hWQ2 hWQ1 hσ
        (fun x y hxy => tauEig_anti_of_le_pMin hs' hδ hns' (by linarith) (hs'_mono hxy))
        (fun x y hxy => Real.log_le_log (hs' x) (hs'_mono hxy))
        p₀ hp₀ (tauEig_strict_anti_of_lt_pMin hs' hδ hns' (by linarith) hgap)
        (Real.log_lt_log (hs' p₀) hgap) i₀ j₀ hσ_ne (by simpa [Matrix.transpose_transpose] using hcut_ne)
      linarith
    exact (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) (hdfp_int a₀)).mpr
      (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
  have hf_cont : Continuous f := Differentiable.continuous fun a => (hf_hasDeriv a).differentiableAt
  have hinc : StrictMonoOn f (Set.Iic (b + pMin)) :=
    strictMonoOn_of_deriv_pos (convex_Iic _) hf_cont.continuousOn fun x hx =>
      hderiv_pos x (by simpa [interior_Iic] using hx)
  have hdec : StrictAntiOn f (Set.Ici (b + pMax)) :=
    strictAntiOn_of_deriv_neg (convex_Ici _) hf_cont.continuousOn fun x hx =>
      hderiv_neg x (by simpa [interior_Ici] using hx)
  -- Wide `g_N(a) > 0` for all `a : ℝ` (and `g_N(a) = m` for `b = 0`)
  let sMin : ℝ := Finset.inf' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ s
  let sMax : ℝ := Finset.sup' Finset.univ ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ s
  have hsMin_pos : 0 < sMin := (Finset.lt_inf'_iff _).mpr fun j _ => hs j
  have hsMin_le : ∀ j, sMin ≤ s j := fun j => Finset.inf'_le s (Finset.mem_univ j)
  have hsMax_ge : ∀ j, s j ≤ sMax := fun j => Finset.le_sup' s (Finset.mem_univ j)
  have hsMax_pos : 0 < sMax := lt_of_lt_of_le hsMin_pos (le_trans (hsMin_le ⟨0, hn_pos⟩) (hsMax_ge ⟨0, hn_pos⟩))
  let mVec : Fin n → ℝ := fun j => s j ^ (-2 * b)
  let lVec : Fin n → ℝ := fun j => Real.log (s j)
  let gp : (Fin (m * n + m * N) → ℝ) → ℝ → ℝ := fun z a =>
    Matrix.trace (orthDiag Q mVec * wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c))
  have hgp_m : ∀ a, Measurable (fun z => gp z a) := fun a => by
    simp only [gp, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
      measurable_const.mul ((wideProjOp_measurable Q s (a + 1 / 2) l i).comp hGm)
  have hgp_bds : ∀ z, (sameBatchG X σ_w σ_ε z * (sameBatchG X σ_w σ_ε z)ᵀ).det ≠ 0 → ∀ a : ℝ,
      sMax ^ (-2 * b) * (m : ℝ) ≤ gp z a ∧ gp z a ≤ sMin ^ (-2 * b) * (m : ℝ) := by
    intro z hz a
    have hdetA := (gram_det_ne_zero_iff_scale (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hs (a + 1 / 2)).mpr hz
    have hpr := wideProjOp_props Q s (a + 1 / 2) (sameBatchG X σ_w σ_ε z) hQ1 hQ2 hdetA
    set Pz := wideProjOp Q s (a + 1 / 2) (sameBatchG X σ_w σ_ε z)
    set B := Qᵀ * Pz * Q
    have hPz_sym : Pzᵀ = Pz := hpr.1
    have hPz_idem : Pz * Pz = Pz := hpr.2.1
    have hB_sym : Bᵀ = B := by
      show (Qᵀ * Pz * Q)ᵀ = Qᵀ * Pz * Q
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hPz_sym, Matrix.mul_assoc]
    have hB_idem : B * B = B := by
      calc (Qᵀ * Pz * Q) * (Qᵀ * Pz * Q)
          = Qᵀ * Pz * (Q * Qᵀ) * Pz * Q := by simp only [Matrix.mul_assoc]
        _ = Qᵀ * (Pz * Pz) * Q := by rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qᵀ * Pz * Q := by rw [hPz_idem]
    have hB_diag_nn : ∀ i : Fin n, 0 ≤ B i i := fun i => by
      have h := congrFun (congrFun hB_idem i) i; rw [Matrix.mul_apply] at h; rw [← h]
      exact Finset.sum_nonneg fun j _ => by
        have hs' : B j i = B i j := congrFun (congrFun hB_sym i) j
        rw [hs']; exact mul_self_nonneg _
    have hgp_eq : gp z a = ∑ i : Fin n, mVec i * B i i := by
      show Matrix.trace (Q * Matrix.diagonal mVec * Qᵀ * Pz) = ∑ i : Fin n, mVec i * B i i
      calc Matrix.trace (Q * Matrix.diagonal mVec * Qᵀ * Pz)
          = Matrix.trace (Matrix.diagonal mVec * B) := by
              rw [show Q * Matrix.diagonal mVec * Qᵀ * Pz = Q * (Matrix.diagonal mVec * Qᵀ * Pz) by
                simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
              show Matrix.trace (Matrix.diagonal mVec * Qᵀ * Pz * Q) = Matrix.trace (Matrix.diagonal mVec * (Qᵀ * Pz * Q))
              simp only [Matrix.mul_assoc]
        _ = ∑ i : Fin n, mVec i * B i i := by simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [hgp_eq, show (m : ℝ) = ∑ i : Fin n, B i i from hpr.2.2.2.symm, Finset.mul_sum, Finset.mul_sum]
    refine ⟨Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (hs i) (hsMax_ge i) (by linarith)) (hB_diag_nn i),
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hsMin_pos (hsMin_le i) (by linarith)) (hB_diag_nn i)⟩
  have hgp_int : ∀ a, Integrable (fun z => gp z a) μ := fun a =>
    (integrable_const (sMin ^ (-2 * b) * (m : ℝ))).mono' (hgp_m a).aestronglyMeasurable
      (hfull.mono fun z hz => by
        have h := hgp_bds z hz a
        rw [Real.norm_eq_abs, abs_of_nonneg (le_trans
          (mul_nonneg (Real.rpow_pos_of_pos hsMax_pos _).le (Nat.cast_nonneg m)) h.1)]
        exact h.2)
  have hg_pos : ∀ a : ℝ, 0 < g a := fun a => by
    have hlb : sMax ^ (-2 * b) * (m : ℝ) ≤ g a := by
      calc sMax ^ (-2 * b) * (m : ℝ) = ∫ _z, sMax ^ (-2 * b) * (m : ℝ) ∂μ := by simp
        _ ≤ ∫ z, gp z a ∂μ := integral_mono_ae (integrable_const _) (hgp_int a) (hfull.mono fun z hz => (hgp_bds z hz a).1)
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hsMax_pos _) (Nat.cast_pos.mpr hm)) hlb
  refine ⟨hrisk, hbounds, hf_pos, hg_pos, hinc, hdec, ?_, ?_⟩
  · -- Case `b = 0`: `g(a) = m` constant ⇒ `a* ∈ [p_-, p_+]`
    intro hb0 h hh aStar hopt
    have hgm : ∀ a : ℝ, g a = (m : ℝ) := fun a => by
      dsimp only [g, sameBatchGWide]
      have hpt : ∀ᵐ z ∂μ, gp z a = (m : ℝ) := hfull.mono fun z hz => by
        have h := hgp_bds z hz a
        have h1 : (m : ℝ) ≤ gp z a := by simpa [hb0] using h.1
        have h2 : gp z a ≤ (m : ℝ) := by simpa [hb0] using h.2
        exact le_antisymm h2 h1
      have : ∀ᵐ z ∂μ, Matrix.trace (orthDiag Q (fun j => s j ^ (-2 * b)) *
          wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c)) = (m : ℝ) := hpt
      rw [integral_congr_ae this, integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    have hloc := exponent_localization_of_const_g hh hinc hdec
      (fun a => by have h1 := hopt a; rw [hgm aStar, hgm a] at h1; exact h1)
    simpa [hb0] using hloc
  · -- Case `b > 0`: `g'(a) > 0` for all `a : ℝ` ⇒ strict downward correction `a* < b + p_+`!
    intro hb_pos
    let dgp : (Fin (m * n + m * N) → ℝ) → ℝ → ℝ := fun z a =>
      -∑ i : Fin n, ∑ j : Fin n, (mVec i - mVec j) * (lVec i - lVec j) *
        (Qᵀ * wideProjOp Q s (a + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) * Q) i j ^ 2
    have hdgp_m : ∀ a, Measurable (fun z => dgp z a) := fun a => by
      simp only [dgp, Matrix.mul_apply, Matrix.transpose_apply]
      exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((Finset.measurable_sum _ fun r _ =>
          (Finset.measurable_sum _ fun l _ =>
            measurable_const.mul ((wideProjOp_measurable Q s (a + 1 / 2) l r).comp hGm)).mul measurable_const).pow_const 2)).neg
    let oscM := sMin ^ (-2 * b) - sMax ^ (-2 * b)
    let oscL := Real.log sMax - Real.log sMin
    have hm_osc : ∀ i j : Fin n, |mVec i - mVec j| ≤ oscM := fun i j => by
      have hi_lo := Real.rpow_le_rpow_of_nonpos (hs i) (hsMax_ge i) (by linarith : -2 * b ≤ 0)
      have hi_hi := Real.rpow_le_rpow_of_nonpos hsMin_pos (hsMin_le i) (by linarith : -2 * b ≤ 0)
      have hj_lo := Real.rpow_le_rpow_of_nonpos (hs j) (hsMax_ge j) (by linarith : -2 * b ≤ 0)
      have hj_hi := Real.rpow_le_rpow_of_nonpos hsMin_pos (hsMin_le j) (by linarith : -2 * b ≤ 0)
      rw [abs_le]; constructor <;> dsimp only [mVec, oscM] <;> linarith
    have hl_osc : ∀ i j : Fin n, |lVec i - lVec j| ≤ oscL := fun i j => by
      have hi_lo := Real.log_le_log hsMin_pos (hsMin_le i)
      have hi_hi := Real.log_le_log (hs i) (hsMax_ge i)
      have hj_lo := Real.log_le_log hsMin_pos (hsMin_le j)
      have hj_hi := Real.log_le_log (hs j) (hsMax_ge j)
      rw [abs_le]; constructor <;> dsimp only [lVec, oscL] <;> linarith
    have hgpt_all : ∀ z, (sameBatchG X σ_w σ_ε z * (sameBatchG X σ_w σ_ε z)ᵀ).det ≠ 0 → ∀ a : ℝ,
        HasDerivAt (gp z) (dgp z a) a ∧ 0 ≤ dgp z a ∧ |dgp z a| ≤ (m : ℝ) * oscM * oscL := by
      intro z hz a
      let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun x => sameBatchG X σ_w σ_ε z * orthDiag Q (fun j => s j ^ (-x))
      let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => (A x)ᵀ * (A x * (A x)ᵀ)⁻¹ * A x
      have hdetA : ∀ x : ℝ, (A x * (A x)ᵀ).det ≠ 0 := fun x => by
        dsimp only [A]; rw [← hS_eq x]; exact (gram_det_ne_zero_iff_scale _ hQ1 hQ2 hs (x + 1 / 2)).mpr hz
      have hA_d : HasMatDerivAt A (-(A a * orthDiag Q lVec)) a := fun i j => by
        have heq : (fun x => A x i j) = fun x => ∑ l : Fin n, sameBatchG X σ_w σ_ε z i l * orthDiag Q (fun k => s k ^ (-x)) l j := by
          funext x; simp [A, Matrix.mul_apply]
        rw [heq]
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
          (hasMatDerivAt_orthDiag_neg Q s hQ2 hs a l j).const_mul (sameBatchG X σ_w σ_ε z i l)
        convert hsum using 1
        simp [A, lVec, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
      let G_d : Matrix (Fin m) (Fin m) ℝ := -(2 : ℝ) • (A a * orthDiag Q lVec * (A a)ᵀ)
      have hGram_d : HasMatDerivAt (fun x => A x * (A x)ᵀ) G_d a := fun i j => by
        have heq : (fun x => (A x * (A x)ᵀ) i j) = fun x => ∑ l : Fin n, A x i l * A x j l := by
          funext x; simp [Matrix.mul_apply, Matrix.transpose_apply]
        rw [heq]
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hA_d i l).mul (hA_d j l)
        convert hsum using 1
        have hsym : (A a * orthDiag Q lVec * (A a)ᵀ) j i = (A a * orthDiag Q lVec * (A a)ᵀ) i j := by
          have hT : (A a * orthDiag Q lVec * (A a)ᵀ)ᵀ = A a * orthDiag Q lVec * (A a)ᵀ := by
            simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
          simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
        have h1 : ∑ l : Fin n, (-(A a * orthDiag Q lVec)) i l * A a j l = -(A a * orthDiag Q lVec * (A a)ᵀ) i j := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib]
        have h2 : ∑ l : Fin n, A a i l * (-(A a * orthDiag Q lVec)) j l = -(A a * orthDiag Q lVec * (A a)ᵀ) j i := by
          simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib, mul_comm]
        rw [Finset.sum_add_distrib, h1, h2, hsym]; simp [G_d]; ring
      have hGinv_fd := hasFDerivAt_matInv_comp (hasFDerivAt_of_hasMatDerivAt hGram_d) (hdetA a)
      have hGinv_d := hasMatDerivAt_of_hasFDerivAt hGinv_fd
      have hinv_l : ∀ x, (A x * (A x)ᵀ)⁻¹ * (A x * (A x)ᵀ) = 1 := fun x =>
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdetA x))
      have hinv_r : (A a * (A a)ᵀ) * (A a * (A a)ᵀ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdetA a))
      have hProj_d := rowspace_projector_hasDerivAt A (fun x => (A x * (A x)ᵀ)⁻¹) _
        (orthDiag Q lVec) (orthDiag_transpose Q lVec) hA_d hGinv_d hinv_l hinv_r
      have hpr := wideProjOp_props Q s (a + 1 / 2) (sameBatchG X σ_w σ_ε z) hQ1 hQ2
        (by dsimp only; rw [hS_eq a]; exact hdetA a)
      have hProj_eq : ∀ x, Proj x = wideProjOp Q s (x + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) := fun x => by
        dsimp only [Proj, wideProjOp, A]; rw [hS_eq x]; rfl
      have hP_sym : (Proj a)ᵀ = Proj a := by simpa only [hProj_eq] using hpr.1
      have hP_idem : Proj a * Proj a = Proj a := by simpa only [hProj_eq] using hpr.2.1
      have htr_Q : Matrix.trace (Qᵀ * Proj a * Q) = (m : ℝ) := by simpa only [hProj_eq] using hpr.2.2.2
      have hcost := wide_same_batch_curvature_cost_hasDerivAt Q s Proj (b := b) (a₀ := a)
        hQ1 hQ2 hs hb_pos hP_sym hP_idem hProj_d
      have hB_sym : (Qᵀ * Proj a * Q)ᵀ = Qᵀ * Proj a * Q := by
        simp [Matrix.transpose_mul, hP_sym, Matrix.mul_assoc]
      have hB_idem : (Qᵀ * Proj a * Q) * (Qᵀ * Proj a * Q) = Qᵀ * Proj a * Q := by
        calc Qᵀ * Proj a * Q * (Qᵀ * Proj a * Q)
            = Qᵀ * Proj a * (Q * Qᵀ) * Proj a * Q := by simp only [Matrix.mul_assoc]
          _ = Qᵀ * (Proj a * Proj a) * Q := by rw [hQ1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Qᵀ * Proj a * Q := by rw [hP_idem]
      have hbd := wide_projector_curvature_cost_deriv_uniform_bound (Qᵀ * Proj a * Q) mVec lVec
        hB_sym hB_idem hm_osc hl_osc
      rw [htr_Q] at hbd
      exact ⟨by simpa only [gp, dgp, mVec, lVec, hProj_eq] using hcost.1,
        by simpa only [dgp, mVec, lVec, hProj_eq] using hcost.2.1,
        by simpa only [dgp, mVec, lVec, hProj_eq, abs_neg] using hbd⟩
    have hg_deriv : ∀ a : ℝ, HasDerivAt g (∫ z, dgp z a ∂μ) a := fun a =>
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
        (Eventually.of_forall fun x => (hgp_m x).aestronglyMeasurable) (hgp_int a)
        (hdgp_m a).aestronglyMeasurable
        (hfull.mono fun z hz x _ => by rw [Real.norm_eq_abs]; exact (hgpt_all z hz x).2.2)
        (integrable_const ((m : ℝ) * oscM * oscL))
        (hfull.mono fun z hz x _ => (hgpt_all z hz x).1)).2
    have hg_deriv_pos : ∀ a : ℝ, 0 < ∫ z, dgp z a ∂μ := fun a => by
      rcases hns with ⟨i₀, j₀, hlt⟩
      have hmix := sameBatchG_ae_wide_proj_mix hm hmn (σ_ε := σ_ε) hσw hS_spd Q s hQ1 hQ2 hs a
        (i₀ := i₀) (j₀ := j₀) (fun heq => by subst heq; linarith)
      have hdi : Integrable (fun z => dgp z a) μ :=
        (integrable_const ((m : ℝ) * oscM * oscL)).mono' (hdgp_m a).aestronglyMeasurable
          (hfull.mono fun z hz => by rw [Real.norm_eq_abs]; exact (hgpt_all z hz a).2.2)
      have hpos_ae : ∀ᵐ z ∂μ, 0 < dgp z a := by
        filter_upwards [hfull, hmix] with z hz hmz
        let A : ℝ → Matrix (Fin m) (Fin n) ℝ := fun x => sameBatchG X σ_w σ_ε z * orthDiag Q (fun j => s j ^ (-x))
        let Proj : ℝ → Matrix (Fin n) (Fin n) ℝ := fun x => (A x)ᵀ * (A x * (A x)ᵀ)⁻¹ * A x
        have hdetA : ∀ x : ℝ, (A x * (A x)ᵀ).det ≠ 0 := fun x => by
          dsimp only [A]; rw [← hS_eq x]; exact (gram_det_ne_zero_iff_scale _ hQ1 hQ2 hs (x + 1 / 2)).mpr hz
        have hA_d : HasMatDerivAt A (-(A a * orthDiag Q lVec)) a := fun i j => by
          have heq : (fun x => A x i j) = fun x => ∑ l : Fin n, sameBatchG X σ_w σ_ε z i l * orthDiag Q (fun k => s k ^ (-x)) l j := by
            funext x; simp [A, Matrix.mul_apply]
          rw [heq]
          have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
            (hasMatDerivAt_orthDiag_neg Q s hQ2 hs a l j).const_mul (sameBatchG X σ_w σ_ε z i l)
          convert hsum using 1
          simp [A, lVec, Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_assoc, ← Finset.sum_neg_distrib, Finset.mul_sum]
        let G_d : Matrix (Fin m) (Fin m) ℝ := -(2 : ℝ) • (A a * orthDiag Q lVec * (A a)ᵀ)
        have hGram_d : HasMatDerivAt (fun x => A x * (A x)ᵀ) G_d a := fun i j => by
          have heq : (fun x => (A x * (A x)ᵀ) i j) = fun x => ∑ l : Fin n, A x i l * A x j l := by
            funext x; simp [Matrix.mul_apply, Matrix.transpose_apply]
          rw [heq]
          have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hA_d i l).mul (hA_d j l)
          convert hsum using 1
          have hsym : (A a * orthDiag Q lVec * (A a)ᵀ) j i = (A a * orthDiag Q lVec * (A a)ᵀ) i j := by
            have hT : (A a * orthDiag Q lVec * (A a)ᵀ)ᵀ = A a * orthDiag Q lVec * (A a)ᵀ := by
              simp [Matrix.transpose_mul, orthDiag_transpose, Matrix.mul_assoc]
            simpa [Matrix.transpose_apply] using congrFun (congrFun hT i) j
          have h1 : ∑ l : Fin n, (-(A a * orthDiag Q lVec)) i l * A a j l = -(A a * orthDiag Q lVec * (A a)ᵀ) i j := by
            simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib]
          have h2 : ∑ l : Fin n, A a i l * (-(A a * orthDiag Q lVec)) j l = -(A a * orthDiag Q lVec * (A a)ᵀ) j i := by
            simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Finset.sum_neg_distrib, mul_comm]
          rw [Finset.sum_add_distrib, h1, h2, hsym]; simp [G_d]; ring
        have hGinv_d := hasMatDerivAt_of_hasFDerivAt
          (hasFDerivAt_matInv_comp (hasFDerivAt_of_hasMatDerivAt hGram_d) (hdetA a))
        have hProj_d := rowspace_projector_hasDerivAt A (fun x => (A x * (A x)ᵀ)⁻¹) _
          (orthDiag Q lVec) (orthDiag_transpose Q lVec) hA_d hGinv_d
          (fun x => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdetA x)))
          (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdetA a)))
        have hpr := wideProjOp_props Q s (a + 1 / 2) (sameBatchG X σ_w σ_ε z) hQ1 hQ2
          (by dsimp only; rw [hS_eq a]; exact hdetA a)
        have hProj_eq : ∀ x, Proj x = wideProjOp Q s (x + 1 / 2) (fun r c => sameBatchG X σ_w σ_ε z r c) := fun x => by
          dsimp only [Proj, wideProjOp, A]; rw [hS_eq x]; rfl
        have hcost := wide_same_batch_curvature_cost_hasDerivAt Q s Proj (b := b) (a₀ := a)
          hQ1 hQ2 hs hb_pos (by simpa only [hProj_eq] using hpr.1) (by simpa only [hProj_eq] using hpr.2.1) hProj_d
        simpa only [dgp, mVec, lVec, hProj_eq] using hcost.2.2 ⟨i₀, j₀, hlt.ne, by simpa only [hProj_eq] using hmz⟩
      exact (integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le) hdi).mpr
        (by rw [measure_congr (show Function.support _ =ᵐ[μ] Set.univ from ae_eq_univ.mpr (hpos_ae.mono fun _ h => h.ne')), measure_univ]; exact one_pos)
    have hg_mono : StrictMono g :=
      strictMono_of_deriv_pos fun a => by rw [(hg_deriv a).deriv]; exact hg_deriv_pos a
    have hdf_ref : ∫ z, deriv (fp z) (b + pMax) ∂μ ≤ 0 := by
      have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp (hf_hasDeriv (b + pMax))).mono_left
        (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) (fun t (ht : 0 < t) => ht.ne'))
      have hnp : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          t⁻¹ • (f (b + pMax + t) - f (b + pMax)) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [smul_eq_mul]
        have hf_le : f (b + pMax + t) ≤ f (b + pMax) :=
          hdec.antitoneOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by linarith)) (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (by linarith)
      exact le_of_tendsto hslope hnp
    refine ⟨hg_mono, ?_, ?_⟩
    · intro h hh aStar hopt
      exact wide_strict_downward_correction_fixed_h hh (hf_hasDeriv (b + pMax)) (hg_deriv (b + pMax))
        hdf_ref (hg_deriv_pos (b + pMax)) hdec.antitoneOn (hg_mono.monotone.monotoneOn _) hopt
    · intro aStar hopt
      exact wide_strict_downward_correction_lr_opt hf_pos hg_pos (hf_hasDeriv (b + pMax)) (hg_deriv (b + pMax))
        hdf_ref (hg_deriv_pos (b + pMax)) hdec.antitoneOn (hg_mono.monotone.monotoneOn _) hopt

end TheoryLab.NNSubRiemannian.M39SameBatchGeneral
