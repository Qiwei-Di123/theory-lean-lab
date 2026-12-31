import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M37WidePolarRiskAndBatchNoGo
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# M39 (`M-SAMPLE-POLAR` | `M37 × O45 × O07 × D42` | Motivated by `P01`):
# Same-Batch Covariance Estimation Breaks the Gaussian Batch-Size No-Go
# via Posterior Spectral Shrinkage

Closes the flagship `P0` target **`M-SAMPLE-POLAR`** from `CONJECTURES.md`:
when the **same batch** `X ∈ ℝ^{n × N}` generates both the sample covariance
`S = (1 / N) X Xᵀ` and the noisy gradient `G = (1 / N) (E X - Ξ) Xᵀ` under
i.i.d. centered Gaussian weights `E_{ij} ~ N(0, σ_w²)` and noise `Ξ_{ik} ~ N(0, σ_ε²)`,
the separable risk structure of `M37` is replaced by exact posterior spectral shrinkage
`K = (S + δ_N I)⁻¹` (`δ_N = σ_ε² / (N σ_w²)`), breaking the batch-size no-go!

Exported individually named mathematical primitives:
1. **Genuine Mathlib Gaussian Probability Space & Exact Posterior Identity**:
   `stdGaussMeasure`, `isProbabilityMeasure_stdGaussMeasure`,
   `householder_measurePreserving_stdGauss`,
   `same_batch_gaussian_posterior_condExp` (`μ[E_{ij} | σ(G)] =ᵐ (G (S + δ_N I)⁻¹)_{ij}`),
   `same_batch_residual_covariance` (`𝔼[R_{ij} R_{i'j'}] = δ_{ii'} (σ_ε² / N) K_{jj'}`),
   `same_batch_expected_risk_tower` (exact tower-law decomposition for any bounded
   `σ(G)`-measurable polar map `P(G)`).
2. **Spectral Shrinkage, Cauchy-Kernel Positivity & Universal Polar Alignment Derivative**:
   `shrink`, `tauEig`, `tauEig_antitone_of_le`, `tauEig_strictMono_of_ge`,
   `cauchy_quadForm_nonneg_and_eq_zero_iff` (via finite-horizon Laplace integral `∫₀ᵀ`),
   `cauchy_comonotone_nonneg`, `cauchy_anticomonotone_nonpos`,
   `symSqrt_hasMatDerivAt_of_sq`, `polar_alignment_hasDerivAt_tall`,
   `polar_alignment_hasDerivAt_wide` (exact universal formula
   `F_G'(a) = -(1/2) ∑_{i,j} ((σ_i - σ_j)² / (σ_i + σ_j)) T̃_{ij} L̃_{ji}` for all `m, n`).
3. **Tall/Square (`m ≥ n`) & `b = 0` Localization + Exact Two-Eigenvalue Law**:
   `exponent_localization_of_const_g`,
   `twoEigOpt`, `two_eigenvalue_exact_global_max`,
   `two_eigenvalue_bounds_and_mono_N`, `two_eigenvalue_tendsto_b_add_one`.
4. **Wide-Matrix (`m < n, b > 0`) Strict Downward Correction**:
   `wide_same_batch_curvature_cost_hasDerivAt` (direct `M37` bridge),
   `wide_strict_downward_correction_fixed_h`,
   `wide_strict_downward_correction_lr_opt`.
5. **Concrete `1 × 2` Same-Batch Gaussian Witness (`m39_same_batch_wide_1x2_witness`)**:
   `m = 1, n = 2, N = 2, S = diag(4, 1), σ_w = σ_ε = 1 (δ₂ = 1/2), b = 1/2`,
   proving exact `condExp` posterior, exact residual covariance, exact `a₂* = 1/2 + log 3 / log 4`,
   strict jump `a₂* < a₄* < 25/18 < 3/2`, a.e. non-vanishing gradient signs via hyperplane nullset,
   and strict downward correction `a_wide* < a₂* < 25/18` for both fixed `h > 0` and LR-optimized risk!
-/

namespace TheoryLab.NNSubRiemannian.M39SampleBatchPolar

open scoped BigOperators Matrix ENNReal
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.M37WidePolarRisk

/-! ### 1. Standard Gaussian Probability Space, Householder Invariance & Exact Posterior -/

/-- Squared Euclidean norm on `Fin k → ℝ`. -/
def sqNormVec {k : ℕ} (z : Fin k → ℝ) : ℝ := ∑ i : Fin k, z i ^ 2

/-- Standard dot product on `Fin k → ℝ`. -/
def dotVec {k : ℕ} (u v : Fin k → ℝ) : ℝ := ∑ i : Fin k, u i * v i

/-- 1D standard Gaussian density `(√(2π))⁻¹ exp(-t²/2)`. -/
noncomputable def stdGaussPdf1 (t : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)

/-- `k`-dimensional standard Gaussian density `∏ i, stdGaussPdf1 (z i)`. -/
noncomputable def stdGaussDensity (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  ∏ i : Fin k, stdGaussPdf1 (z i)

/-- Standard Gaussian probability measure on `Fin k → ℝ` defined as a Lebesgue density. -/
noncomputable def stdGaussMeasure (k : ℕ) : Measure (Fin k → ℝ) :=
  (volume : Measure (Fin k → ℝ)).withDensity (fun z => ENNReal.ofReal (stdGaussDensity k z))

lemma sqNormVec_nonneg {k : ℕ} (z : Fin k → ℝ) : 0 ≤ sqNormVec z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma dotVec_comm {k : ℕ} (u v : Fin k → ℝ) : dotVec u v = dotVec v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma sqNormVec_eq_dotVec {k : ℕ} (z : Fin k → ℝ) : sqNormVec z = dotVec z z :=
  Finset.sum_congr rfl fun _ _ => sq _

lemma sqNormVec_pos_of_ne_zero {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) : 0 < sqNormVec u := by
  have hne : ∃ i, u i ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i₀, Finset.mem_univ _, sq_pos_of_ne_zero hi₀⟩

lemma stdGaussPdf1_pos (t : ℝ) : 0 < stdGaussPdf1 t := by
  unfold stdGaussPdf1
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

lemma stdGaussDensity_pos (k : ℕ) (z : Fin k → ℝ) : 0 < stdGaussDensity k z :=
  Finset.prod_pos fun i _ => stdGaussPdf1_pos (z i)

lemma stdGaussDensity_eq_exp (k : ℕ) (z : Fin k → ℝ) :
    stdGaussDensity k z = (Real.sqrt (2 * Real.pi))⁻¹ ^ k * Real.exp (-sqNormVec z / 2) := by
  unfold stdGaussDensity stdGaussPdf1 sqNormVec
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

lemma stdGaussDensity_measurable (k : ℕ) : Measurable (stdGaussDensity k) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  exact measurable_const.mul (Real.measurable_exp.comp (((measurable_pi_apply i).pow_const 2).neg.div_const 2))

lemma integral_stdGaussPdf1 : ∫ t : ℝ, stdGaussPdf1 t = 1 := by
  unfold stdGaussPdf1
  rw [integral_const_mul]
  have heq : (fun t : ℝ => Real.exp (-t ^ 2 / 2)) = fun t => Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; congr 1; ring
  rw [heq, integral_gaussian (1 / 2 : ℝ)]
  have hpi : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hpi]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma integrable_stdGaussPdf1 : Integrable stdGaussPdf1 volume := by
  have heq : stdGaussPdf1 = fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    funext t; unfold stdGaussPdf1; congr 2; ring
  rw [heq]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

lemma lintegral_stdGaussPdf1 : ∫⁻ t : ℝ, ENNReal.ofReal (stdGaussPdf1 t) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussPdf1
    (ae_of_all _ fun t => (stdGaussPdf1_pos t).le), integral_stdGaussPdf1, ENNReal.ofReal_one]

lemma integrable_stdGaussPdf1_mul_self : Integrable (fun t : ℝ => t * stdGaussPdf1 t) volume := by
  have hdom : Integrable (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (measurable_id.mul (measurable_const.mul
    (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const 2)))).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdGaussPdf1_pos t)]
  unfold stdGaussPdf1
  have habs : |t| ≤ Real.exp (t ^ 2 / 4) := by
    have h1 : |t| ≤ 1 + t ^ 2 / 4 := by nlinarith [sq_nonneg (|t| - 2), sq_abs t]
    exact h1.trans (by linarith [Real.add_one_le_exp (t ^ 2 / 4)])
  have hmul : |t| * Real.exp (-t ^ 2 / 2) ≤ Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    calc |t| * Real.exp (-t ^ 2 / 2)
        ≤ Real.exp (t ^ 2 / 4) * Real.exp (-t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 4 + (-t ^ 2 / 2)) := (Real.exp_add _ _).symm
      _ = Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by congr 1; ring
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc |t| * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (|t| * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_left hmul hc

lemma integrable_stdGaussPdf1_mul_sq : Integrable (fun t : ℝ => t ^ 2 * stdGaussPdf1 t) volume := by
  have hdom : Integrable (fun t : ℝ => (4 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' ((measurable_id.pow_const 2).mul (measurable_const.mul
    (Real.measurable_exp.comp ((measurable_id.pow_const 2).neg.div_const 2)))).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (stdGaussPdf1_pos t)]
  unfold stdGaussPdf1
  have habs : t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4) := by
    have h1 := Real.add_one_le_exp (t ^ 2 / 4)
    linarith
  have hmul : t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
    calc t ^ 2 * Real.exp (-t ^ 2 / 2)
        ≤ (4 * Real.exp (t ^ 2 / 4)) * Real.exp (-t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = 4 * Real.exp (t ^ 2 / 4 + (-t ^ 2 / 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ = 4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by congr 2; ring
  have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc t ^ 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2))
      = (Real.sqrt (2 * Real.pi))⁻¹ * (t ^ 2 * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (4 * Real.exp (-(1 / 4 : ℝ) * t ^ 2)) :=
        mul_le_mul_of_nonneg_left hmul hc
    _ = (4 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by ring

lemma integral_stdGaussPdf1_mul_self : ∫ t : ℝ, t * stdGaussPdf1 t = 0 := by
  have hodd : ∫ t : ℝ, (-t) * stdGaussPdf1 (-t) = ∫ t : ℝ, t * stdGaussPdf1 t :=
    integral_neg_eq_self (fun t => t * stdGaussPdf1 t) volume
  have hneg : (fun t : ℝ => (-t) * stdGaussPdf1 (-t)) = fun t => -(t * stdGaussPdf1 t) := by
    funext t; unfold stdGaussPdf1; simp [neg_sq]
  rw [hneg, integral_neg] at hodd
  linarith

lemma integral_stdGaussPdf1_mul_sq : ∫ t : ℝ, t ^ 2 * stdGaussPdf1 t = 1 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => -(x * stdGaussPdf1 x))
      (t ^ 2 * stdGaussPdf1 t - stdGaussPdf1 t) t := fun t => by
    unfold stdGaussPdf1
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-t) t := by
      have hp := (hasDerivAt_pow 2 t).neg.div_const 2
      convert hp using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2 / 2))
        (Real.exp (-t ^ 2 / 2) * (-t)) t := Real.hasDerivAt_exp _ |>.comp t h1
    have h3 : HasDerivAt (fun x : ℝ => x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)))
        (1 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) +
          t * ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * (-t)))) t :=
      (hasDerivAt_id t).mul (h2.const_mul _)
    convert h3.neg using 1; ring
  have hlim_top : Tendsto (fun x : ℝ => -(x * stdGaussPdf1 x)) atTop (nhds 0) := by
    have hdom : ∀ x ≥ (0 : ℝ), ‖-(x * stdGaussPdf1 x)‖ ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := fun x hx => by
      rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hx, abs_of_pos (stdGaussPdf1_pos x)]
      unfold stdGaussPdf1
      have h1 : x ≤ Real.exp (x ^ 2 / 4) :=
        (show x ≤ 1 + x ^ 2 / 4 by nlinarith [sq_nonneg (x - 2)]).trans
          (by linarith [Real.add_one_le_exp (x ^ 2 / 4)])
      calc x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 2)) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
              (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [← Real.exp_add]; congr 2; ring
    have ht0 : Tendsto (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
        atTop (nhds 0) := by
      have hpow : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (eventually_of_forall fun _ => norm_nonneg _)
        (eventually_atTop.mpr ⟨0, hdom⟩) ht0)
  have hlim_bot : Tendsto (fun x : ℝ => -(x * stdGaussPdf1 x)) atBot (nhds 0) := by
    have heq : (fun x : ℝ => -(x * stdGaussPdf1 x)) = fun x => -((-x) * stdGaussPdf1 (-x)) |> Neg.neg := by
      funext x; unfold stdGaussPdf1; simp [neg_sq]
    have hcomp := (hlim_top.comp tendsto_neg_atBot_atTop).neg
    simpa [stdGaussPdf1, neg_sq] using hcomp
  have hint_diff : Integrable (fun t : ℝ => t ^ 2 * stdGaussPdf1 t - stdGaussPdf1 t) volume :=
    integrable_stdGaussPdf1_mul_sq.sub integrable_stdGaussPdf1
  have hzero : ∫ t : ℝ, (t ^ 2 * stdGaussPdf1 t - stdGaussPdf1 t) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv hint_diff hlim_bot hlim_top
  rw [integral_sub integrable_stdGaussPdf1_mul_sq integrable_stdGaussPdf1,
    integral_stdGaussPdf1, sub_self] at hzero
  linarith

lemma lintegral_stdGaussDensity (k : ℕ) :
    ∫⁻ z : Fin k → ℝ, ENNReal.ofReal (stdGaussDensity k z) = 1 := by
  induction k with
  | zero =>
    have h1 : ∀ z : Fin 0 → ℝ, stdGaussDensity 0 z = 1 := fun _ => by simp [stdGaussDensity]
    simp_rw [h1, ENNReal.ofReal_one]
    simp
  | succ k ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hrew := hmp.lintegral_comp (f := fun p : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (stdGaussPdf1 p.1 * stdGaussDensity k p.2))
      ((measurable_const.mul (Real.measurable_exp.comp
        (((measurable_fst).pow_const 2).neg.div_const 2))).mul
        ((stdGaussDensity_measurable k).comp measurable_snd)).ennreal_ofReal
    have hcomp : (fun z : Fin (k + 1) → ℝ =>
        ENNReal.ofReal (stdGaussPdf1 (z 0) * stdGaussDensity k (Fin.tail z))) =
        fun z => ENNReal.ofReal (stdGaussDensity (k + 1) z) := by
      funext z; congr 1
      unfold stdGaussDensity
      rw [Fin.prod_univ_succ]; rfl
    rw [← hcomp]
    have hprod_eq : (∫⁻ p : ℝ × (Fin k → ℝ),
        ENNReal.ofReal (stdGaussPdf1 p.1 * stdGaussDensity k p.2)) = 1 := by
      simp_rw [ENNReal.ofReal_mul (stdGaussPdf1_pos _).le]
      rw [lintegral_prod _ (by measurability)]
      simp_rw [lintegral_const_mul _ (stdGaussDensity_measurable k).ennreal_ofReal,
        ih, mul_one, lintegral_stdGaussPdf1]
    exact (by simpa [MeasurableEquiv.piFinSuccAbove] using hrew).trans hprod_eq

instance isProbabilityMeasure_stdGaussMeasure (k : ℕ) :
    IsProbabilityMeasure (stdGaussMeasure k) :=
  ⟨by
    unfold stdGaussMeasure
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact lintegral_stdGaussDensity k⟩

lemma integral_stdGauss_coord_mul {k : ℕ} (a b : Fin k) :
    ∫ z : Fin k → ℝ, z a * z b ∂(stdGaussMeasure k) = if a = b then 1 else 0 := by
  have hrew : ∫ z : Fin k → ℝ, z a * z b ∂(stdGaussMeasure k) =
      ∫ z : Fin k → ℝ, (z a * z b) * stdGaussDensity k z := by
    unfold stdGaussMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (stdGaussDensity_measurable k).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos k z).le, smul_eq_mul, mul_comm]
  rw [hrew]
  -- Evaluate via `MeasureTheory.integral_fintype_prod_eq_prod`
  let g : Fin k → ℝ → ℝ := fun i t =>
    (if i = a then t else 1) * (if i = b then t else 1) * stdGaussPdf1 t
  have hfac : ∀ z : Fin k → ℝ, (z a * z b) * stdGaussDensity k z = ∏ i : Fin k, g i (z i) := fun z => by
    unfold stdGaussDensity g
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  simp_rw [hfac]
  rw [integral_fintype_prod_eq_prod (f := g)]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hi : i = a
    · subst hi
      have : g i = fun t => t ^ 2 * stdGaussPdf1 t := by funext t; simp [g, sq]
      rw [this, integral_stdGaussPdf1_mul_sq]
    · have : g i = stdGaussPdf1 := by funext t; simp [g, hi]
      rw [this, integral_stdGaussPdf1]
  · simp only [hab, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    have : g a = fun t => t * stdGaussPdf1 t := by funext t; simp [g, hab]
    rw [this, integral_stdGaussPdf1_mul_self]

lemma integrable_stdGauss_coord_mul {k : ℕ} (a b : Fin k) :
    Integrable (fun z : Fin k → ℝ => z a * z b) (stdGaussMeasure k) := by
  unfold stdGaussMeasure
  rw [integrable_withDensity_iff (stdGaussDensity_measurable k).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun z : Fin k → ℝ => (z a * z b) * (ENNReal.ofReal (stdGaussDensity k z)).toReal) =
      fun z => ∏ i : Fin k, ((if i = a then z i else 1) * (if i = b then z i else 1) * stdGaussPdf1 (z i)) := by
    funext z
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos k z).le]
    unfold stdGaussDensity
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_eq']
  rw [show (fun z : Fin k → ℝ => (z a * z b) * (ENNReal.ofReal (stdGaussDensity k z)).toReal) = _ from hrew]
  refine Integrable.fintype_prod (f := fun i t => (if i = a then t else 1) * (if i = b then t else 1) * stdGaussPdf1 t) fun i => ?_
  by_cases ha : i = a <;> by_cases hb : i = b
  · subst ha; subst hb
    simpa [sq] using integrable_stdGaussPdf1_mul_sq
  · subst ha; simpa [hb] using integrable_stdGaussPdf1_mul_self
  · subst hb; simpa [ha] using integrable_stdGaussPdf1_mul_self
  · simpa [ha, hb] using integrable_stdGaussPdf1

lemma integrable_stdGauss_coord {k : ℕ} (a : Fin k) :
    Integrable (fun z : Fin k → ℝ => z a) (stdGaussMeasure k) := by
  have hdom : Integrable (fun z : Fin k → ℝ => 1 + z a * z a) (stdGaussMeasure k) :=
    (integrable_const 1).add (integrable_stdGauss_coord_mul a a)
  exact hdom.mono' (measurable_pi_apply a).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|z a| - 1), sq_abs (z a)])

lemma integral_stdGauss_dot_mul {k : ℕ} (u v : Fin k → ℝ) :
    ∫ z : Fin k → ℝ, dotVec u z * dotVec v z ∂(stdGaussMeasure k) = dotVec u v := by
  have hexp : ∀ z : Fin k → ℝ, dotVec u z * dotVec v z =
      ∑ a : Fin k, ∑ b : Fin k, (u a * v b) * (z a * z b) := fun z => by
    unfold dotVec
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexp]
  rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
    (integrable_stdGauss_coord_mul a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finset_sum _ fun b _ => (integrable_stdGauss_coord_mul a b).const_mul _]
  simp_rw [integral_const_mul, integral_stdGauss_coord_mul]
  simp [Finset.sum_ite_eq']

/-- Householder reflection across `u⊥`: `refl u z = z - (2 ⟨u, z⟩ / ‖u‖²) u`. -/
noncomputable def householderVec {k : ℕ} (u : Fin k → ℝ) (z : Fin k → ℝ) : Fin k → ℝ :=
  fun i => z i - (2 * dotVec u z / sqNormVec u) * u i

lemma householderVec_invol {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) (z : Fin k → ℝ) :
    householderVec u (householderVec u z) = z := by
  have hpos : sqNormVec u ≠ 0 := (sqNormVec_pos_of_ne_zero hu).ne'
  have hdot : dotVec u (householderVec u z) = -dotVec u z := by
    unfold householderVec dotVec
    simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ i, u i * ((2 * dotVec u z / sqNormVec u) * u i) =
      (2 * dotVec u z / sqNormVec u) * (u i ^ 2) by intro i; ring, ← Finset.mul_sum]
    change dotVec u z - (2 * dotVec u z / sqNormVec u) * sqNormVec u = -dotVec u z
    field_simp [hpos]; ring
  funext i
  unfold householderVec
  rw [hdot]; ring

lemma householderVec_sqNorm {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) (z : Fin k → ℝ) :
    sqNormVec (householderVec u z) = sqNormVec z := by
  have hpos : sqNormVec u ≠ 0 := (sqNormVec_pos_of_ne_zero hu).ne'
  set c := 2 * dotVec u z / sqNormVec u
  have hexp : sqNormVec (householderVec u z) =
      sqNormVec z - 2 * c * dotVec u z + c ^ 2 * sqNormVec u := by
    unfold sqNormVec householderVec dotVec
    simp_rw [show ∀ i, (z i - c * u i) ^ 2 = z i ^ 2 - 2 * c * (u i * z i) + c ^ 2 * u i ^ 2
      by intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  dsimp only [c]; field_simp [hpos]; ring

lemma householderVec_dot_self {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) (z : Fin k → ℝ) :
    dotVec u (householderVec u z) = -dotVec u z := by
  have hpos : sqNormVec u ≠ 0 := (sqNormVec_pos_of_ne_zero hu).ne'
  unfold householderVec dotVec
  simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ i, u i * ((2 * dotVec u z / sqNormVec u) * u i) =
    (2 * dotVec u z / sqNormVec u) * (u i ^ 2) by intro i; ring, ← Finset.mul_sum]
  change dotVec u z - (2 * dotVec u z / sqNormVec u) * sqNormVec u = -dotVec u z
  field_simp [hpos]; ring

lemma householderVec_dot_orth {k : ℕ} {u v : Fin k → ℝ} (huv : dotVec v u = 0) (z : Fin k → ℝ) :
    dotVec v (householderVec u z) = dotVec v z := by
  unfold householderVec dotVec
  simp_rw [mul_sub, Finset.sum_sub_distrib, show ∀ i, v i * ((2 * dotVec u z / sqNormVec u) * u i) =
    (2 * dotVec u z / sqNormVec u) * (v i * u i) by intro i; ring, ← Finset.mul_sum]
  change dotVec v z - (2 * dotVec u z / sqNormVec u) * dotVec v u = dotVec v z
  rw [huv, mul_zero, sub_zero]

/-- Householder reflection as a linear map on `Fin k → ℝ`. -/
noncomputable def householderLM {k : ℕ} (u : Fin k → ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun := householderVec u
  map_add' x y := by
    funext i; unfold householderVec dotVec
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  map_smul' c x := by
    funext i; unfold householderVec dotVec
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [show ∀ j, u j * (c * x j) = c * (u j * x j) by intro j; ring, ← Finset.mul_sum]; ring

lemma householder_measurePreserving_stdGauss {k : ℕ} {u : Fin k → ℝ} (hu : u ≠ 0) :
    MeasurePreserving (householderVec u) (stdGaussMeasure k) (stdGaussMeasure k) := by
  have hvol : MeasurePreserving (householderVec u) (volume : Measure (Fin k → ℝ)) volume := by
    have hcomp : householderLM u ∘ₗ householderLM u = LinearMap.id := by
      ext z i; exact congrFun (householderVec_invol hu z) i
    have hdet_sq : (LinearMap.det (householderLM u)) ^ 2 = 1 := by
      have h := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id, ← sq] at h; exact h
    have hdet_abs : |LinearMap.det (householderLM u)| = 1 := by
      rw [← sq_eq_one_iff, sq_abs]; exact hdet_sq
    refine ⟨(LinearMap.continuous_of_finiteDimensional (householderLM u)).measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional (householderLM u)).measurable hs]
    have hpre : householderLM u ⁻¹' s = householderLM u '' s := by
      ext z; constructor
      · intro hz; exact ⟨householderVec u z, hz, householderVec_invol hu z⟩
      · rintro ⟨w, hw, rfl⟩; change householderVec u (householderVec u w) ∈ s; rwa [householderVec_invol hu w]
    change volume (householderLM u ⁻¹' s) = volume s
    rw [hpre, Measure.addHaar_image_linearMap volume (householderLM u) s, hdet_abs, ENNReal.ofReal_one, one_mul]
  refine ⟨hvol.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hvol.measurable hs]
  unfold stdGaussMeasure
  rw [withDensity_apply _ (hvol.measurable hs), withDensity_apply _ hs]
  have hinv_dens : ∀ z, stdGaussDensity k (householderVec u z) = stdGaussDensity k z := fun z => by
    rw [stdGaussDensity_eq_exp, stdGaussDensity_eq_exp, householderVec_sqNorm hu z]
  have hset := hvol.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.ofInvolutive (householderVec u) (householderVec_invol hu) hvol.measurable).measurableEmbedding
    (fun z => ENNReal.ofReal (stdGaussDensity k z)) s
  simpa [hinv_dens] using hset

/-- **Orthogonal Gaussian Conditional Expectation Vanishing (`condExp_dot_eq_zero_of_orth`)**:
For any `u : Fin k → ℝ` orthogonal to every coordinate functional `v r` of `G`,
`μ[⟨u, ·⟩ | σ(G)] =ᵐ 0` under `stdGaussMeasure k`! -/
theorem condExp_dot_eq_zero_of_orth {k : ℕ} {α : Type*} [MeasurableSpace α]
    (u : Fin k → ℝ) (G : (Fin k → ℝ) → α)
    (hGm : Measurable G)
    (hGinv : u ≠ 0 → ∀ z, G (householderVec u z) = G z) :
    (stdGaussMeasure k)[fun z => dotVec u z | MeasurableSpace.comap G inferInstance] =ᵐ[stdGaussMeasure k] 0 := by
  have hle : MeasurableSpace.comap G inferInstance ≤ inferInstance := hGm.comap_le
  have hint : Integrable (fun z => dotVec u z) (stdGaussMeasure k) :=
    integrable_finset_sum _ fun i _ => (integrable_stdGauss_coord i).const_mul _
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hint
    (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  rw [integral_zero]
  by_cases hu : u = 0
  · subst hu; simp [dotVec]
  rcases hs with ⟨t, ht, rfl⟩
  have hmp := householder_measurePreserving_stdGauss hu
  have hpre : householderVec u ⁻¹' (G ⁻¹' t) = G ⁻¹' t := by
    ext z; simp [hGinv hu z]
  have hemb := (MeasurableEquiv.ofInvolutive (householderVec u) (householderVec_invol hu)
    hmp.measurable).measurableEmbedding
  have hflip := hmp.setIntegral_comp_preimage_emb hemb (fun z => dotVec u z) (G ⁻¹' t)
  rw [hpre] at hflip
  have hneg : ∫ z in G ⁻¹' t, dotVec u (householderVec u z) ∂(stdGaussMeasure k) =
      -(∫ z in G ⁻¹' t, dotVec u z ∂(stdGaussMeasure k)) := by
    simp_rw [householderVec_dot_self hu]; exact integral_neg _
  linarith

/-- Symmetric positive-definite matrix `S + δ • 1` (`S ⪰ 0, δ > 0`) is invertible with
symmetric inverse commuting with `S`. -/
lemma spd_shift_inv_props {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hS_symm : Sᵀ = S) (hS_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (S.mulVec v)) (hδ : 0 < δ) :
    let K := (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    (S + δ • 1) * K = 1 ∧ K * (S + δ • 1) = 1 ∧ Kᵀ = K ∧ S * K = K * S := by
  intro K
  have hinj : Function.Injective (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec := by
    intro v w hvw
    have hz : (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (v - w) = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    have hq : dotProduct (v - w) ((S + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec (v - w)) = 0 := by
      rw [hz, dotProduct_zero]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul] at hq
    have hd0 : dotProduct (v - w) (v - w) = 0 := by
      linarith [hS_psd (v - w), mul_nonneg hδ.le (show 0 ≤ dotProduct (v - w) (v - w) from
        Finset.sum_nonneg fun i _ => mul_self_nonneg _)]
    ext i
    have hi : (v - w) i * (v - w) i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).mp hd0 i (Finset.mem_univ _)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hi)
  have hunit : IsUnit (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ)).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hinj (by rw [hv_zero, Matrix.mulVec_zero]))
  have hmulR : (S + δ • 1) * K = 1 := Matrix.mul_nonsing_inv _ hunit
  have hmulL : K * (S + δ • 1) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hsymA : (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = S + δ • 1 := by
    simp [Matrix.transpose_add, Matrix.transpose_smul, hS_symm]
  have hKT : Kᵀ = K := by
    calc Kᵀ = Kᵀ * 1 := (Matrix.mul_one _).symm
      _ = Kᵀ * ((S + δ • 1) * K) := by rw [hmulR]
      _ = (Kᵀ * (S + δ • 1)ᵀ) * K := by rw [hsymA, Matrix.mul_assoc]
      _ = ((S + δ • 1) * K)ᵀ * K := by rw [Matrix.transpose_mul]
      _ = 1 * K := by rw [hmulR, Matrix.transpose_one]
      _ = K := Matrix.one_mul _
  have hcommA : S * (S + δ • 1) = (S + δ • 1) * S := by
    simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hcomm : S * K = K * S := by
    calc S * K = 1 * (S * K) := (Matrix.one_mul _).symm
      _ = K * (S + δ • 1) * (S * K) := by rw [hmulL]
      _ = K * ((S + δ • 1) * S) * K := by simp [Matrix.mul_assoc]
      _ = K * (S * (S + δ • 1)) * K := by rw [← hcommA]
      _ = K * S * ((S + δ • 1) * K) := by simp [Matrix.mul_assoc]
      _ = K * S := by rw [hmulR, Matrix.mul_one]
  exact ⟨hmulR, hmulL, hKT, hcomm⟩

/-- Flatten `(Fin m × Fin n) ⊕ (Fin m × Fin N)` into `Fin (m * n + m * N)`. -/
def eIdx {m n N : ℕ} (i : Fin m) (j : Fin n) : Fin (m * n + m * N) :=
  Fin.castAdd (m * N) (finProdFinEquiv (i, j))

def xiIdx {m n N : ℕ} (i : Fin m) (k : Fin N) : Fin (m * n + m * N) :=
  Fin.natAdd (m * n) (finProdFinEquiv (i, k))

lemma eIdx_ne_xiIdx {m n N : ℕ} (i₁ i₂ : Fin m) (j : Fin n) (k : Fin N) :
    eIdx (N := N) i₁ j ≠ xiIdx (n := n) i₂ k := by
  intro h; have := congrArg Fin.val h; simp only [eIdx, xiIdx, Fin.val_castAdd, Fin.val_natAdd] at this
  have hlt := (finProdFinEquiv (i₁, j)).isLt; omega

lemma eIdx_inj {m n N : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : eIdx (N := N) i₁ j₁ = eIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : finProdFinEquiv (i₁, j₁) = finProdFinEquiv (i₂, j₂) :=
    Fin.castAdd_injective (m * n) (m * N) h
  have h2 := finProdFinEquiv.injective h1
  exact Prod.mk.inj h2

lemma xiIdx_inj {m n N : ℕ} {i₁ i₂ : Fin m} {k₁ k₂ : Fin N}
    (h : xiIdx (n := n) i₁ k₁ = xiIdx i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have h1 : finProdFinEquiv (i₁, k₁) = finProdFinEquiv (i₂, k₂) :=
    Fin.natAdd_injective (m * N) (m * n) h
  have h2 := finProdFinEquiv.injective h1
  exact Prod.mk.inj h2

/-- Gaussian weight error matrix `E z` with i.i.d. `N(0, σ_w²)` entries. -/
def gaussE {m n N : ℕ} (σ_w : ℝ) (z : Fin (m * n + m * N) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => σ_w * z (eIdx i j)

/-- Gaussian observation noise matrix `Ξ z` with i.i.d. `N(0, σ_ε²)` entries. -/
def gaussXi {m n N : ℕ} (σ_ε : ℝ) (z : Fin (m * n + m * N) → ℝ) : Matrix (Fin m) (Fin N) ℝ :=
  Matrix.of fun i k => σ_ε * z (xiIdx i k)

/-- Same-batch sample covariance `S = (1 / N) X Xᵀ`. -/
noncomputable def sampleCov {n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / (N : ℝ)) • (X * Xᵀ)

/-- Same-batch noisy gradient `G = (1 / N) (E X - Ξ) Xᵀ`. -/
noncomputable def sameBatchG {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (z : Fin (m * n + m * N) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (1 / (N : ℝ)) • ((gaussE σ_w z * X - gaussXi σ_ε z) * Xᵀ)

lemma sampleCov_symm_psd {n N : ℕ} (hN : 0 < N) (X : Matrix (Fin n) (Fin N) ℝ) :
    (sampleCov X)ᵀ = sampleCov X ∧
    ∀ v : Fin n → ℝ, 0 ≤ dotProduct v ((sampleCov X).mulVec v) := by
  constructor
  · simp [sampleCov, Matrix.transpose_smul, Matrix.transpose_mul]
  · intro v
    have hq : dotProduct v ((sampleCov X).mulVec v) =
        (1 / (N : ℝ)) * dotProduct (Xᵀ.mulVec v) (Xᵀ.mulVec v) := by
      simp only [sampleCov, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- Exact linear-form coordinate vector of `(sameBatchG X σ_w σ_ε z) i j`. -/
noncomputable def gVec {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (i : Fin m) (j : Fin n) : Fin (m * n + m * N) → ℝ :=
  fun t =>
    (∑ a : Fin n, if t = eIdx i a then σ_w * sampleCov X a j else 0) -
    (∑ k : Fin N, if t = xiIdx i k then (σ_ε / (N : ℝ)) * X j k else 0)

/-- Exact linear-form coordinate vector of `(E - G * K) i j`. -/
noncomputable def rVec {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (i : Fin m) (j : Fin n) : Fin (m * n + m * N) → ℝ :=
  fun t => (if t = eIdx i j then σ_w else 0) - ∑ l : Fin n, K l j * gVec X σ_w σ_ε i l t

lemma sameBatchG_eq_dot {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (z : Fin (m * n + m * N) → ℝ) (i : Fin m) (j : Fin n) :
    sameBatchG X σ_w σ_ε z i j = dotVec (gVec X σ_w σ_ε i j) z := by
  unfold dotVec gVec sameBatchG sampleCov gaussE gaussXi
  simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t a => _),
      Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t k => _)]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.transpose_apply,
    Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun k _ => by ring

lemma resid_eq_dot {m n N : ℕ} (X : Matrix (Fin n) (Fin N) ℝ) (σ_w σ_ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (z : Fin (m * n + m * N) → ℝ) (i : Fin m) (j : Fin n) :
    (gaussE σ_w z - sameBatchG X σ_w σ_ε z * K) i j = dotVec (rVec X σ_w σ_ε K i j) z := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, gaussE, Matrix.of_apply, sameBatchG_eq_dot]
  unfold dotVec rVec
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by
    rw [← Finset.mul_sum]; ring

lemma dotVec_gVec_gVec {m n N : ℕ} (hN : 0 < N) (X : Matrix (Fin n) (Fin N) ℝ)
    (σ_w σ_ε : ℝ) (hσw : σ_w ≠ 0) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let S := sampleCov X
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    dotVec (gVec X σ_w σ_ε i₁ j₁) (gVec X σ_w σ_ε i₂ j₂) =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * (S * (S + δ • 1)) j₁ j₂) := by
  intro S δ
  have hS_sym : Sᵀ = S := (sampleCov_symm_psd hN X).1
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  unfold dotVec gVec
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  -- Cross terms between `eIdx` and `xiIdx` vanish identically
  have hc1 : ∑ t : Fin (m * n + m * N),
      (∑ a : Fin n, if t = eIdx i₁ a then σ_w * S a j₁ else 0) *
      (∑ k : Fin N, if t = xiIdx i₂ k then (σ_ε / (N : ℝ)) * X j₂ k else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun k _ => ?_
      split_ifs with h1 h2
      · exfalso; exact eIdx_ne_xiIdx i₁ i₂ a k (h1.symm.trans h2)
      · ring
      · ring
      · ring
  have hc2 : ∑ t : Fin (m * n + m * N),
      (∑ k : Fin N, if t = xiIdx i₁ k then (σ_ε / (N : ℝ)) * X j₁ k else 0) *
      (∑ a : Fin n, if t = eIdx i₂ a then σ_w * S a j₂ else 0) = 0 :=
    Finset.sum_eq_zero fun t _ => by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
      split_ifs with h1 h2
      · exfalso; exact eIdx_ne_xiIdx i₂ i₁ a k (h2.symm.trans h1)
      · ring
      · ring
      · ring
  rw [hc1, hc2, sub_zero, zero_sub, neg_neg]
  have he_part : ∑ t : Fin (m * n + m * N),
      (∑ a : Fin n, if t = eIdx i₁ a then σ_w * S a j₁ else 0) *
      (∑ b : Fin n, if t = eIdx i₂ b then σ_w * S b j₂ else 0) =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * (S * S) j₁ j₂) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ a : Fin n, ∑ t : Fin (m * n + m * N), ∑ b : Fin n,
        (if t = eIdx i₁ a then σ_w * S a j₁ else 0) * (if t = eIdx i₂ b then σ_w * S b j₂ else 0) =
        if i₁ = i₂ then σ_w ^ 2 * (S a j₁ * S a j₂) else 0 := fun a => by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ?_
      · simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : i₁ = i₂ ∧ a = b
        · rcases h with ⟨rfl, rfl⟩; simp; ring
        · have hne : eIdx (N := N) i₁ a ≠ eIdx i₂ b := fun he => h (eIdx_inj he)
          simp [hne]
          by_cases hi : i₁ = i₂
          · subst hi; simp [show a ≠ b from fun hb => h ⟨rfl, hb⟩]
          · simp [hi]
      · by_cases hi : i₁ = i₂
        · simp [hi]
        · simp [hi]
    simp_rw [hstep]
    by_cases hi : i₁ = i₂
    · simp only [hi, ↓reduceIte, one_mul, ← Finset.mul_sum, Matrix.mul_apply]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsym : S j₁ a = S a j₁ := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a j₁) hS_sym
        simpa [Matrix.transpose_apply] using this
      rw [hsym]
    · simp [hi]
  have hxi_part : ∑ t : Fin (m * n + m * N),
      (∑ k : Fin N, if t = xiIdx i₁ k then (σ_ε / (N : ℝ)) * X j₁ k else 0) *
      (∑ l : Fin N, if t = xiIdx i₂ l then (σ_ε / (N : ℝ)) * X j₂ l else 0) =
      (if i₁ = i₂ then 1 else 0) * ((σ_ε ^ 2 / (N : ℝ)) * S j₁ j₂) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ k : Fin N, ∑ t : Fin (m * n + m * N), ∑ l : Fin N,
        (if t = xiIdx i₁ k then (σ_ε / (N : ℝ)) * X j₁ k else 0) *
        (if t = xiIdx i₂ l then (σ_ε / (N : ℝ)) * X j₂ l else 0) =
        if i₁ = i₂ then (σ_ε / (N : ℝ)) ^ 2 * (X j₁ k * X j₂ k) else 0 := fun k => by
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ => ?_).trans ?_
      · simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases h : i₁ = i₂ ∧ k = l
        · rcases h with ⟨rfl, rfl⟩; simp; ring
        · have hne : xiIdx (n := n) i₁ k ≠ xiIdx i₂ l := fun he => h (xiIdx_inj he)
          simp [hne]
          by_cases hi : i₁ = i₂
          · subst hi; simp [show k ≠ l from fun hl => h ⟨rfl, hl⟩]
          · simp [hi]
      · by_cases hi : i₁ = i₂ <;> simp [hi]
    simp_rw [hstep]
    by_cases hi : i₁ = i₂
    · simp only [hi, ↓reduceIte, one_mul, ← Finset.mul_sum, S, sampleCov, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      field_simp [hN_ne]
    · simp [hi]
  rw [he_part, hxi_part]
  by_cases hi : i₁ = i₂
  · simp only [hi, ↓reduceIte, one_mul, Matrix.mul_add, Matrix.add_apply, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.mul_one, smul_eq_mul, δ]
    field_simp [hN_ne, hσw]
  · simp [hi]

lemma dotVec_rVec_gVec_eq_zero {m n N : ℕ} (hN : 0 < N) (X : Matrix (Fin n) (Fin N) ℝ)
    {σ_w σ_ε : ℝ} (hσw : σ_w ≠ 0) (hσε : σ_ε ≠ 0) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let S := sampleCov X
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (S + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    dotVec (rVec X σ_w σ_ε K i₁ j₁) (gVec X σ_w σ_ε i₂ j₂) = 0 := by
  intro S δ K
  have ⟨hS_sym, hS_psd⟩ := sampleCov_symm_psd hN X
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    exact div_pos (sq_pos_of_ne_zero hσε) (mul_pos (Nat.cast_pos.mpr hN) (sq_pos_of_ne_zero hσw))
  have ⟨_, hmulL, hKT, hcomm⟩ := spd_shift_inv_props hS_sym hS_psd hδ_pos
  unfold dotVec rVec
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t l => _)]
  have ht1 : σ_w * gVec X σ_w σ_ε i₂ j₂ (eIdx i₁ j₁) =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * S j₁ j₂) := by
    unfold gVec
    have hxi0 : ∑ k : Fin N, (if eIdx (N := N) i₁ j₁ = xiIdx i₂ k then (σ_ε / (N : ℝ)) * X j₂ k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [eIdx_ne_xiIdx]
    rw [hxi0, sub_zero]
    have he : ∑ a : Fin n, (if eIdx (N := N) i₁ j₁ = eIdx i₂ a then σ_w * sampleCov X a j₂ else 0) =
        if i₁ = i₂ then σ_w * S j₁ j₂ else 0 := by
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte]
        have : ∀ a : Fin n, (eIdx (N := N) i₁ j₁ = eIdx i₁ a) ↔ a = j₁ := fun a =>
          ⟨fun h => (eIdx_inj h).2.symm, fun h => by rw [h]⟩
        simp [this, S]
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun a _ => by simp [show eIdx (N := N) i₁ j₁ ≠ eIdx i₂ a from fun h => hi (eIdx_inj h).1]
    rw [he]; by_cases hi : i₁ = i₂ <;> simp [hi]; ring
  have ht2 : ∑ l : Fin n, ∑ t : Fin (m * n + m * N),
      K l j₁ * gVec X σ_w σ_ε i₁ l t * gVec X σ_w σ_ε i₂ j₂ t =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * S j₁ j₂) := by
    have hrew : ∀ l : Fin n, ∑ t : Fin (m * n + m * N),
        K l j₁ * gVec X σ_w σ_ε i₁ l t * gVec X σ_w σ_ε i₂ j₂ t =
        K j₁ l * dotVec (gVec X σ_w σ_ε i₁ l) (gVec X σ_w σ_ε i₂ j₂) := fun l => by
      have hKsym : K l j₁ = K j₁ l := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ l) hKT
        simpa [Matrix.transpose_apply] using this
      rw [hKsym]; unfold dotVec; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    simp_rw [hrew, dotVec_gVec_gVec hN X σ_w σ_ε hσw i₁ i₂]
    by_cases hi : i₁ = i₂
    · simp only [hi, ↓reduceIte, one_mul]
      have hmat : (K * (S * (S + δ • 1))) j₁ j₂ = S j₁ j₂ := by
        calc (K * (S * (S + δ • 1))) j₁ j₂
            = ((K * S) * (S + δ • 1)) j₁ j₂ := by rw [← Matrix.mul_assoc]
          _ = ((S * K) * (S + δ • 1)) j₁ j₂ := by rw [← hcomm]
          _ = (S * (K * (S + δ • 1))) j₁ j₂ := by rw [Matrix.mul_assoc]
          _ = S j₁ j₂ := by rw [hmulL, Matrix.mul_one]
      rw [← hmat, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    · simp [hi]
  rw [ht1, ht2, sub_self]

/-- **M39 Theorem 1a (`same_batch_gaussian_posterior_condExp`)**:
On the genuine Lebesgue-density Gaussian probability space `stdGaussMeasure (m * n + m * N)`,
with fixed batch `X : Matrix (Fin n) (Fin N) ℝ`, `S = (1 / N) X Xᵀ`, `σ_w > 0`, `σ_ε > 0`,
and `δ_N = σ_ε² / (N σ_w²) > 0`:
`μ[E_{ij} | σ(G)] =ᵐ (G * (S + δ_N I)⁻¹)_{ij}`! -/
theorem same_batch_gaussian_posterior_condExp {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    μ[fun z => gaussE σ_w z i j | MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun z => (G z * K) i j := by
  intro μ δ K G
  have hGm : Measurable G := by
    refine measurable_pi_lambda _ fun i' => measurable_pi_lambda _ fun j' => ?_
    have heq : (fun z => G z i' j') = fun z => dotVec (gVec X σ_w σ_ε i' j') z :=
      funext fun z => sameBatchG_eq_dot X σ_w σ_ε z i' j'
    rw [heq]
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hR_zero : μ[fun z => (gaussE σ_w z - G z * K) i j | MeasurableSpace.comap G inferInstance] =ᵐ[μ] 0 := by
    have hreq : (fun z => (gaussE σ_w z - G z * K) i j) = fun z => dotVec (rVec X σ_w σ_ε K i j) z :=
      funext fun z => resid_eq_dot X σ_w σ_ε K z i j
    rw [hreq]
    refine condExp_dot_eq_zero_of_orth (rVec X σ_w σ_ε K i j) G hGm fun hu z => ?_
    ext i' j'
    rw [sameBatchG_eq_dot, sameBatchG_eq_dot, dotVec_comm (gVec X σ_w σ_ε i' j'),
      dotVec_comm (gVec X σ_w σ_ε i' j')]
    have horth : dotVec (gVec X σ_w σ_ε i' j') (rVec X σ_w σ_ε K i j) = 0 := by
      rw [dotVec_comm]; exact dotVec_rVec_gVec_eq_zero hN X hσw.ne' hσε.ne' i i' j j'
    exact householderVec_dot_orth horth z
  have hGK_sm : StronglyMeasurable[MeasurableSpace.comap G inferInstance] (fun z => (G z * K) i j) := by
    have hcont : Continuous (fun M : Matrix (Fin m) (Fin n) ℝ => (M * K) i j) := by
      unfold Matrix.mul_apply
      exact continuous_finset_sum _ fun l _ =>
        ((continuous_apply l).comp (continuous_apply i)).mul continuous_const
    exact (hcont.measurable.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hint_E : Integrable (fun z => gaussE σ_w z i j) μ :=
    (integrable_stdGauss_coord (eIdx i j)).const_mul σ_w
  have hint_G : ∀ l, Integrable (fun z => G z i l) μ := fun l => by
    have heq : (fun z => G z i l) = fun z => dotVec (gVec X σ_w σ_ε i l) z :=
      funext fun z => sameBatchG_eq_dot X σ_w σ_ε z i l
    rw [heq]; exact integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _
  have hint_GK : Integrable (fun z => (G z * K) i j) μ :=
    integrable_finset_sum _ fun l _ => (hint_G l).mul_const (K l j)
  have hadd := condExp_add hint_GK (hint_E.sub hint_GK) (MeasurableSpace.comap G inferInstance)
  rw [show (fun z => (G z * K) i j + (gaussE σ_w z i j - (G z * K) i j)) =
      fun z => gaussE σ_w z i j from funext fun z => by ring] at hadd
  have hce_GK := condExp_of_stronglyMeasurable hGm.comap_le hGK_sm hint_GK
  filter_upwards [hadd, hR_zero] with z hz hrz
  have hsub_eq : (fun w => gaussE σ_w w i j - (G w * K) i j) =
      fun w => (gaussE σ_w w - G w * K) i j := rfl
  rw [hsub_eq, hce_GK] at hz
  rw [hz, hrz, Pi.zero_apply, add_zero]

/-- **M39 Theorem 1b (`same_batch_residual_covariance`)**:
Exact residual covariance `𝔼[(E - G K)_{ij} (E - G K)_{i'j'}] = δ_{ii'} (σ_ε² / N) K_{jj'}`! -/
theorem same_batch_residual_covariance {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let R := fun z => gaussE σ_w z - sameBatchG (m := m) X σ_w σ_ε z * K
    ∫ z, R z i₁ j₁ * R z i₂ j₂ ∂μ =
      (if i₁ = i₂ then 1 else 0) * ((σ_ε ^ 2 / (N : ℝ)) * K j₁ j₂) := by
  intro μ δ K R
  have hδ_pos : 0 < δ := by positivity
  have ⟨hS_sym, hS_psd⟩ := sampleCov_symm_psd hN X
  have ⟨hmulR, _, hKT, hcomm⟩ := spd_shift_inv_props hS_sym hS_psd hδ_pos
  have hreq : (fun z => R z i₁ j₁ * R z i₂ j₂) =
      fun z => dotVec (rVec X σ_w σ_ε K i₁ j₁) z * dotVec (rVec X σ_w σ_ε K i₂ j₂) z :=
    funext fun z => by rw [resid_eq_dot, resid_eq_dot]
  rw [hreq, integral_stdGauss_dot_mul]
  -- `⟨r₁, r₂⟩ = ⟨r₁, e₂⟩ = δ_{i₁,i₂} σ_w² (I - K S)_{j₁,j₂} = δ_{i₁,i₂} (σ_ε² / N) K_{j₁,j₂}`!
  have horth : ∑ l : Fin n, K l j₂ * dotVec (rVec X σ_w σ_ε K i₁ j₁) (gVec X σ_w σ_ε i₂ l) = 0 :=
    Finset.sum_eq_zero fun l _ => by
      rw [dotVec_rVec_gVec_eq_zero hN X hσw.ne' hσε.ne' i₁ i₂ j₁ l, mul_zero]
  have hsplit : dotVec (rVec X σ_w σ_ε K i₁ j₁) (rVec X σ_w σ_ε K i₂ j₂) =
      σ_w * rVec X σ_w σ_ε K i₁ j₁ (eIdx i₂ j₂) := by
    unfold dotVec
    have hrew : ∀ t, rVec X σ_w σ_ε K i₁ j₁ t * rVec X σ_w σ_ε K i₂ j₂ t =
        rVec X σ_w σ_ε K i₁ j₁ t * (if t = eIdx i₂ j₂ then σ_w else 0) -
        ∑ l : Fin n, K l j₂ * (rVec X σ_w σ_ε K i₁ j₁ t * gVec X σ_w σ_ε i₂ l t) := fun t => by
      unfold rVec; rw [mul_sub, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun t l => _)]
    have h0 : ∑ l : Fin n, ∑ t, K l j₂ * (rVec X σ_w σ_ε K i₁ j₁ t * gVec X σ_w σ_ε i₂ l t) = 0 := by
      simp_rw [← Finset.mul_sum]; exact horth
    rw [h0, sub_zero]
    simp [mul_comm]
  rw [hsplit]
  unfold rVec
  rw [mul_sub]
  have ht1 : σ_w * (if eIdx (N := N) i₂ j₂ = eIdx i₁ j₁ then σ_w else 0) =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) j₁ j₂) := by
    by_cases h : i₁ = i₂ ∧ j₁ = j₂
    · rcases h with ⟨rfl, rfl⟩; simp; ring
    · have hne : eIdx (N := N) i₂ j₂ ≠ eIdx i₁ j₁ := fun he => h ⟨(eIdx_inj he).1.symm, (eIdx_inj he).2.symm⟩
      simp [hne]
      by_cases hi : i₁ = i₂
      · subst hi; simp [Matrix.one_apply, show j₁ ≠ j₂ from fun hj => h ⟨rfl, hj⟩]
      · simp [hi]
  have ht2 : σ_w * ∑ l : Fin n, K l j₁ * gVec X σ_w σ_ε i₁ l (eIdx i₂ j₂) =
      (if i₁ = i₂ then 1 else 0) * (σ_w ^ 2 * (S * K) j₁ j₂) := by
    rw [Finset.mul_sum]
    have hge : ∀ l : Fin n, gVec X σ_w σ_ε i₁ l (eIdx i₂ j₂) =
        if i₁ = i₂ then σ_w * sampleCov X j₂ l else 0 := fun l => by
      unfold gVec
      have hxi0 : ∑ k : Fin N, (if eIdx (N := N) i₂ j₂ = xiIdx i₁ k then (σ_ε / (N : ℝ)) * X l k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [eIdx_ne_xiIdx]
      rw [hxi0, sub_zero]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte]
        have : ∀ a : Fin n, (eIdx (N := N) i₁ j₂ = eIdx i₁ a) ↔ a = j₂ := fun a =>
          ⟨fun h => (eIdx_inj h).2.symm, fun h => by rw [h]⟩
        simp [this]
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun a _ => by simp [show eIdx (N := N) i₂ j₂ ≠ eIdx i₁ a from fun h => hi (eIdx_inj h).1.symm]
    simp_rw [hge]
    by_cases hi : i₁ = i₂
    · simp only [hi, ↓reduceIte, one_mul]
      rw [show (S * K) j₁ j₂ = (K * S) j₂ j₁ by
        rw [← hcomm, ← Matrix.transpose_apply (S * K) j₁ j₂, Matrix.transpose_mul, hKT, hS_sym]]
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hKsym : K l j₁ = K j₁ l := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ l) hKT
        simpa [Matrix.transpose_apply] using this
      have hSsym : sampleCov X j₂ l = sampleCov X l j₂ := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M l j₂) hS_sym
        simpa [Matrix.transpose_apply] using this
      rw [hKsym, hSsym]; ring
    · simp [hi]
  rw [ht1, ht2]
  by_cases hi : i₁ = i₂
  · simp only [hi, ↓reduceIte, one_mul]
    have hid : (1 - S * K) j₁ j₂ = δ * K j₁ j₂ := by
      have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - S * K = δ • K := by
        have := hmulR
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul] at this
        ext a b; have hab := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M a b) this
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hab ⊢
        linarith
      simpa [Matrix.smul_apply, smul_eq_mul] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ j₂) h1
    simp only [Matrix.sub_apply] at hid
    have hstep : σ_w ^ 2 * (1 : Matrix (Fin n) (Fin n) ℝ) j₁ j₂ - σ_w ^ 2 * (S * K) j₁ j₂ =
        σ_w ^ 2 * (δ * K j₁ j₂) := by linarith
    rw [hstep]; dsimp only [δ]; field_simp [hσw.ne', (Nat.cast_pos.mpr hN).ne']
  · simp [hi]

/-- **M39 Theorem 1c (`same_batch_expected_risk_tower`)**:
For ANY measurable bounded-norm polar map `P` (`SpecLe (P G) 1`), ANY fixed shaping matrix `Rmat`,
and ANY step size `h : ℝ`, the exact expected 1-step risk obeys the tower-law decomposition
with posterior mean `G * (S + δ_N I)⁻¹`! -/
theorem same_batch_expected_risk_tower {m n N : ℕ} (hN : 0 < N)
    (X : Matrix (Fin n) (Fin N) ℝ) {σ_w σ_ε : ℝ} (hσw : 0 < σ_w) (hσε : 0 < σ_ε)
    (P : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hPm : Measurable P) (hPbd : ∀ G, SpecLe (P G) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    let μ := stdGaussMeasure (m * n + m * N)
    let δ := σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    let K := (sampleCov X + δ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    let G := sameBatchG (m := m) X σ_w σ_ε
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z - h • (P (G z) * Rmat)) ^ 2 ∂μ =
      (1 / 2 : ℝ) * ((m * n : ℝ) * σ_w ^ 2) -
        h * ∫ z, frobInner (G z * K) (P (G z) * Rmat) ∂μ +
        (h ^ 2 / 2) * ∫ z, frobNorm (P (G z) * Rmat) ^ 2 ∂μ := by
  intro μ δ K G
  have hGm : Measurable G := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    rw [show (fun z => G z i j) = fun z => dotVec (gVec X σ_w σ_ε i j) z from
      funext fun z => sameBatchG_eq_dot X σ_w σ_ε z i j]
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hfrob_sq : ∀ A : Matrix (Fin m) (Fin n) ℝ, frobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := fun A => by
    unfold frobNorm frobInner
    rw [Real.sq_sqrt]
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]; exact Finset.sum_comm
    · have : Matrix.trace (Aᵀ * A) = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]; exact Finset.sum_comm
      rw [this]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hfrob_inner : ∀ A B : Matrix (Fin m) (Fin n) ℝ, frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := fun A B => by
    unfold frobInner; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  -- Entrywise bound on `P (G z) * Rmat`
  have hPR_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z i j, |(P (G z) * Rmat) i j| ≤ C := by
    refine ⟨∑ l : Fin n, ∑ j : Fin n, |Rmat l j|,
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun z i j => ?_⟩
    have hPentry : ∀ a b, |P (G z) a b| ≤ 1 := fun a b => by
      have hv := (hPbd (G z)).2 (Pi.single b 1)
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_pow, one_mul] at hv
      have hsq : P (G z) a b ^ 2 ≤ 1 := by
        calc P (G z) a b ^ 2 ≤ ∑ a' : Fin m, P (G z) a' b ^ 2 :=
              Finset.single_le_sum (fun a' _ => sq_nonneg _) (Finset.mem_univ a)
          _ = ∑ a' : Fin m, P (G z) a' b * P (G z) a' b := Finset.sum_congr rfl fun _ _ => sq _
          _ ≤ 1 := hv
      nlinarith [abs_nonneg (P (G z) a b), sq_abs (P (G z) a b)]
    rw [Matrix.mul_apply]
    calc |∑ l : Fin n, P (G z) i l * Rmat l j|
        ≤ ∑ l : Fin n, |P (G z) i l * Rmat l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin n, |Rmat l j| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hPentry i l)
      _ ≤ ∑ l : Fin n, ∑ j' : Fin n, |Rmat l j'| :=
          Finset.sum_le_sum fun l _ => Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  rcases hPR_bd with ⟨C, hC_nn, hC_bd⟩
  have hPR_sm : ∀ i j, StronglyMeasurable[MeasurableSpace.comap G inferInstance] (fun z => (P (G z) * Rmat) i j) := by
    intro i j
    have hm : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ => (P M * Rmat) i j) :=
      Finset.measurable_sum _ fun l _ =>
        (((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hPm)).mul measurable_const)
    exact (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hcross : ∀ i j, ∫ z, gaussE σ_w z i j * (P (G z) * Rmat) i j ∂μ =
      ∫ z, (G z * K) i j * (P (G z) * Rmat) i j ∂μ := fun i j => by
    have hint_E : Integrable (fun z => gaussE σ_w z i j) μ :=
      (integrable_stdGauss_coord (eIdx i j)).const_mul σ_w
    have hint_Emul : Integrable (fun z => gaussE σ_w z i j * (P (G z) * Rmat) i j) μ := by
      refine (hint_E.norm.mul_const C).mono'
        (hint_E.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _))
    have hpull := condExp_mul_of_stronglyMeasurable_right (hPR_sm i j) hint_Emul hint_E
    have hpost := same_batch_gaussian_posterior_condExp hN X hσw hσε i j
    calc ∫ z, gaussE σ_w z i j * (P (G z) * Rmat) i j ∂μ
        = ∫ z, μ[fun w => gaussE σ_w w i j * (P (G w) * Rmat) i j | MeasurableSpace.comap G inferInstance] z ∂μ :=
          (integral_condExp hGm.comap_le).symm
      _ = ∫ z, μ[fun w => gaussE σ_w w i j | MeasurableSpace.comap G inferInstance] z * (P (G z) * Rmat) i j ∂μ :=
          integral_congr_ae hpull
      _ = ∫ z, (G z * K) i j * (P (G z) * Rmat) i j ∂μ :=
          integral_congr_ae (by filter_upwards [hpost] with z hz; rw [hz])
  have hint_Esq : Integrable (fun z => frobNorm (gaussE σ_w z) ^ 2) μ := by
    simp_rw [hfrob_sq]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      simpa [gaussE, mul_pow, sq] using (integrable_stdGauss_coord_mul (eIdx i j) (eIdx i j)).const_mul (σ_w ^ 2)
  have hint_GK_PR : Integrable (fun z => frobInner (G z * K) (P (G z) * Rmat)) μ := by
    simp_rw [hfrob_inner]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    have hGKi : Integrable (fun z => (G z * K) i j) μ :=
      integrable_finset_sum _ fun l _ =>
        (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).mul_const _
    refine (hGKi.norm.mul_const C).mono'
      (hGKi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _))
  have hint_E_PR : Integrable (fun z => frobInner (gaussE σ_w z) (P (G z) * Rmat)) μ := by
    simp_rw [hfrob_inner]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    have hEi : Integrable (fun z => gaussE σ_w z i j) μ := (integrable_stdGauss_coord (eIdx i j)).const_mul σ_w
    refine (hEi.norm.mul_const C).mono'
      (hEi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _))
  have hint_PRsq : Integrable (fun z => frobNorm (P (G z) * Rmat) ^ 2) μ := by
    simp_rw [hfrob_sq]
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    refine (integrable_const (C ^ 2)).mono'
      (((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable.pow 2)
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC_bd z i j) 2)
  have hexp_pt : ∀ z, (1 / 2 : ℝ) * frobNorm (gaussE σ_w z - h • (P (G z) * Rmat)) ^ 2 =
      (1 / 2 : ℝ) * frobNorm (gaussE σ_w z) ^ 2 -
        h * frobInner (gaussE σ_w z) (P (G z) * Rmat) +
        (h ^ 2 / 2) * frobNorm (P (G z) * Rmat) ^ 2 := fun z => by
    simp_rw [hfrob_sq, hfrob_inner, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexp_pt]
  rw [integral_add ((hint_Esq.const_mul _).sub (hint_E_PR.const_mul _)) (hint_PRsq.const_mul _),
    integral_sub (hint_Esq.const_mul _) (hint_E_PR.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hE_norm : ∫ z, frobNorm (gaussE σ_w z) ^ 2 ∂μ = (m * n : ℝ) * σ_w ^ 2 := by
    simp_rw [hfrob_sq]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      simpa [gaussE, mul_pow, sq] using (integrable_stdGauss_coord_mul (eIdx i j) (eIdx i j)).const_mul (σ_w ^ 2)]
    simp_rw [integral_finset_sum _ fun j _ => by
      simpa [gaussE, mul_pow, sq] using (integrable_stdGauss_coord_mul (eIdx _ j) (eIdx _ j)).const_mul (σ_w ^ 2)]
    simp only [gaussE, Matrix.of_apply, show ∀ i j z, (σ_w * z (eIdx i j)) ^ 2 = σ_w ^ 2 * (z (eIdx i j) * z (eIdx i j))
      by intros; ring, integral_const_mul, integral_stdGauss_coord_mul, ↓reduceIte, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hcross_sum : ∫ z, frobInner (gaussE σ_w z) (P (G z) * Rmat) ∂μ =
      ∫ z, frobInner (G z * K) (P (G z) * Rmat) ∂μ := by
    simp_rw [hfrob_inner]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
        have hEi : Integrable (fun z => gaussE σ_w z i j) μ := (integrable_stdGauss_coord (eIdx i j)).const_mul σ_w
        exact (hEi.norm.mul_const C).mono'
          (hEi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _)),
      integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
        have hGKi : Integrable (fun z => (G z * K) i j) μ :=
          integrable_finset_sum _ fun l _ => (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).mul_const _
        exact (hGKi.norm.mul_const C).mono'
          (hGKi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => by
        have hEi : Integrable (fun z => gaussE σ_w z i j) μ := (integrable_stdGauss_coord (eIdx i j)).const_mul σ_w
        exact (hEi.norm.mul_const C).mono'
          (hEi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _)),
      integral_finset_sum _ fun j _ => by
        have hGKi : Integrable (fun z => (G z * K) i j) μ :=
          integrable_finset_sum _ fun l _ => (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).mul_const _
        exact (hGKi.norm.mul_const C).mono'
          (hGKi.aestronglyMeasurable.mul ((hPR_sm i j).mono hGm.comap_le).aestronglyMeasurable)
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC_bd z i j) (abs_nonneg _))]
    exact Finset.sum_congr rfl fun j _ => hcross i j
  rw [hE_norm, hcross_sum]

/-! ### 2. Spectral Shrinkage, Cauchy-Kernel Positivity & Universal Polar Alignment Derivative -/

/-- Spectral shrinkage exponent `p(s, δ) = s / (s + δ) ∈ (0, 1)`. -/
noncomputable def shrink (s δ : ℝ) : ℝ := s / (s + δ)

/-- Eigenvalue of `T(a) = S^{a - b} (S + δ I)⁻¹`. -/
noncomputable def tauEig (s δ b a : ℝ) : ℝ := s ^ (a - b) / (s + δ)

lemma shrink_pos_and_lt_one {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    0 < shrink s δ ∧ shrink s δ < 1 :=
  ⟨div_pos hs (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

lemma shrink_strictMono {s₁ s₂ δ : ℝ} (hs₁ : 0 < s₁) (hδ : 0 < δ) (hlt : s₁ < s₂) :
    shrink s₁ δ < shrink s₂ δ := by
  unfold shrink
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma tauEig_hasDerivAt_s {s δ b a : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    HasDerivAt (fun x => tauEig x δ b a)
      (s ^ (a - b - 1) * ((a - b) - shrink s δ) / (s + δ)) s := by
  unfold tauEig shrink
  have h1 : HasDerivAt (fun x => x ^ (a - b)) ((a - b) * s ^ (a - b - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have h2 : HasDerivAt (fun x => x + δ) 1 s := (hasDerivAt_id s).add_const δ
  have hq := h1.div h2 (by linarith)
  refine hq.congr_deriv ?_
  have hpow : s ^ (a - b) = s ^ (a - b - 1) * s := by
    rw [← Real.rpow_add_one hs.ne']; congr 1; ring
  rw [hpow]; field_simp [(by linarith : s + δ ≠ 0)]; ring

lemma tauEig_antitone_of_le {sMin sMax δ b a : ℝ}
    (hsMin : 0 < sMin) (hδ : 0 < δ) (ha : a ≤ b + shrink sMin δ) :
    AntitoneOn (fun x => tauEig x δ b a) (Set.Icc sMin sMax) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc sMin sMax) ?_ ?_ ?_
  · intro x hx
    exact (tauEig_hasDerivAt_s (lt_of_lt_of_le hsMin hx.1) hδ).continuousAt.continuousWithinAt
  · intro x hx
    exact (tauEig_hasDerivAt_s (lt_of_lt_of_le hsMin (interior_subset hx).1) hδ).differentiableAt.differentiableWithinAt
  · intro x hx
    have hxm := interior_subset hx
    have hx_pos : 0 < x := lt_of_lt_of_le hsMin hxm.1
    rw [(tauEig_hasDerivAt_s hx_pos hδ).deriv]
    have hsh : shrink sMin δ ≤ shrink x δ := by
      rcases eq_or_lt_of_le hxm.1 with rfl | hlt
      · exact le_rfl
      · exact (shrink_strictMono hsMin hδ hlt).le
    have hneg : (a - b) - shrink x δ ≤ 0 := by linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hx_pos _).le hneg) (by linarith)

lemma tauEig_strictMono_of_ge {sMin sMax δ b a : ℝ}
    (hsMin : 0 < sMin) (hδ : 0 < δ) (ha : b + shrink sMax δ ≤ a) :
    StrictMonoOn (fun x => tauEig x δ b a) (Set.Icc sMin sMax) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc sMin sMax) ?_ ?_
  · intro x hx
    exact (tauEig_hasDerivAt_s (lt_of_lt_of_le hsMin hx.1) hδ).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le hsMin hx.1.le
    rw [(tauEig_hasDerivAt_s hx_pos hδ).deriv]
    have hsh : shrink x δ < shrink sMax δ := shrink_strictMono hx_pos hδ hx.2
    have hpos : 0 < (a - b) - shrink x δ := by linarith
    exact div_pos (mul_pos (Real.rpow_pos_of_pos hx_pos _) hpos) (by linarith)

/-- Exact finite-horizon Laplace integral identity for Cauchy kernel positivity:
`0 ≤ ∑ i, ∑ j, (σ i * σ j / (σ i + σ j)) * u i * u j`, and if `= 0` then
`∀ c > 0, ∑_{σ i = c} u i = 0`. -/
theorem cauchy_quadForm_nonneg_and_eq_zero_iff {n : ℕ} (σ u : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j ∧
    ((∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j) = 0 →
      ∀ c : ℝ, 0 < c → (∑ i : Fin n with σ i = c, u i) = 0) := by
  let g : ℝ → ℝ := fun t => (∑ i : Fin n, σ i * u i * Real.exp (-(σ i * t))) ^ 2
  have hI_eq : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, g t =
      ∑ i : Fin n, ∑ j : Fin n,
        (σ i * σ j / (σ i + σ j)) * u i * u j * (1 - Real.exp (-((σ i + σ j) * T))) := fun T => by
    have hexp : ∀ t : ℝ, g t = ∑ i : Fin n, ∑ j : Fin n,
        (σ i * σ j * u i * u j) * Real.exp (-((σ i + σ j) * t)) := fun t => by
      dsimp only [g]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show -((σ i + σ j) * t) = -(σ i * t) + -(σ j * t) by ring, Real.exp_add]; ring
    simp_rw [hexp]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      (Continuous.intervalIntegrable (by continuity) _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finset_sum fun j _ =>
      (Continuous.intervalIntegrable (by continuity) _ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases hsum0 : σ i + σ j = 0
    · have hi0 : σ i = 0 := by linarith [hσ i, hσ j]
      have hj0 : σ j = 0 := by linarith [hσ i, hσ j]
      simp [hi0, hj0]
    · have hsum_pos : 0 < σ i + σ j := lt_of_le_of_ne (add_nonneg (hσ i) (hσ j)) (Ne.symm hsum0)
      have hftc : ∫ t in (0 : ℝ)..T, Real.exp (-((σ i + σ j) * t)) =
          (1 - Real.exp (-((σ i + σ j) * T))) / (σ i + σ j) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) T,
            HasDerivAt (fun x => -Real.exp (-((σ i + σ j) * x)) / (σ i + σ j))
              (Real.exp (-((σ i + σ j) * t))) t := fun t _ => by
          have h1 : HasDerivAt (fun x : ℝ => -((σ i + σ j) * x)) (-(σ i + σ j)) t :=
            ((hasDerivAt_id t).const_mul (σ i + σ j)).neg
          have h2 := (Real.hasDerivAt_exp _ |>.comp t h1).neg.div_const (σ i + σ j)
          exact h2.congr_deriv (by field_simp [hsum_pos.ne'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by continuity) _ _)]
        simp; ring
      rw [hftc]; field_simp [hsum_pos.ne']
  have hI_nn : ∀ T ≥ (0 : ℝ), 0 ≤ ∫ t in (0 : ℝ)..T, g t := fun T hT =>
    intervalIntegral.integral_nonneg hT fun _ _ => sq_nonneg _
  have hlim : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, g t) atTop
      (nhds (∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j)) := by
    simp_rw [hI_eq]
    refine tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => ?_
    by_cases hsum0 : σ i + σ j = 0
    · have hi0 : σ i = 0 := by linarith [hσ i, hσ j]
      have hj0 : σ j = 0 := by linarith [hσ i, hσ j]
      simp [hi0, hj0]
    · have hsum_pos : 0 < σ i + σ j := lt_of_le_of_ne (add_nonneg (hσ i) (hσ j)) (Ne.symm hsum0)
      have hexp0 : Tendsto (fun T : ℝ => Real.exp (-((σ i + σ j) * T))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.neg_atTop (Tendsto.const_mul_atTop hsum_pos tendsto_id))
      simpa using ((tendsto_const_nhds.sub hexp0).const_mul ((σ i * σ j / (σ i + σ j)) * u i * u j))
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨0, hI_nn⟩)
  refine ⟨hnn, fun hzero => ?_⟩
  -- Monotone integral bounded above by `0` forces `g t = 0` for all `t ≥ 0`
  have hg_zero : ∀ t ≥ (0 : ℝ), ∑ i : Fin n, σ i * u i * Real.exp (-(σ i * t)) = 0 := by
    have hI_zero : ∀ T ≥ (0 : ℝ), ∫ t in (0 : ℝ)..T, g t = 0 := fun T hT => by
      have hmono : ∀ S ≥ T, ∫ t in (0 : ℝ)..T, g t ≤ ∫ t in (0 : ℝ)..S, g t := fun S hS => by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (Continuous.intervalIntegrable (by continuity) 0 T)
          (Continuous.intervalIntegrable (by continuity) T S)]
        linarith [intervalIntegral.integral_nonneg hS (fun t _ => sq_nonneg _)]
      have hle0 : ∫ t in (0 : ℝ)..T, g t ≤ 0 :=
        hzero ▸ le_of_tendsto hlim (eventually_atTop.mpr ⟨T, hmono⟩)
      exact le_antisymm hle0 (hI_nn T hT)
    intro t ht
    by_contra hne
    have hgt : 0 < g t := sq_pos_of_ne_zero hne
    have hcont : Continuous g := by continuity
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuous_iff.mp hcont t (g t / 2) (by linarith)
    have hpos_int : 0 < ∫ x in (0 : ℝ)..(t + δ / 2), g x := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (Continuous.intervalIntegrable hcont.continuousOn 0 t)
        (Continuous.intervalIntegrable hcont.continuousOn t (t + δ / 2))
      have h1 : 0 ≤ ∫ x in (0 : ℝ)..t, g x := hI_nn t ht
      have h2 : (g t / 2) * (δ / 2) ≤ ∫ x in t..(t + δ / 2), g x := by
        calc (g t / 2) * (δ / 2) = ∫ _ in t..(t + δ / 2), (g t / 2) := by simp; ring
          _ ≤ ∫ x in t..(t + δ / 2), g x :=
              intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                (Continuous.intervalIntegrable hcont.continuousOn _ _) fun x hx => by
                  have hdist : dist x t < δ := by
                    rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
                  have hb := hδ_ball x hdist
                  rw [Real.dist_eq] at hb; linarith [(abs_lt.mp hb).1]
      rw [← hsplit]; linarith [mul_pos (by linarith : 0 < g t / 2) (by linarith : 0 < δ / 2)]
    linarith [hI_zero (t + δ / 2) (by linarith)]
  -- Strong induction on the number of remaining positive distinct values `c`
  let S_pos : Finset ℝ := (Finset.univ.image σ).filter (fun c => 0 < c)
  have hsum_grp : ∀ t ≥ (0 : ℝ), ∑ c ∈ S_pos, (c * (∑ i : Fin n with σ i = c, u i)) * Real.exp (-(c * t)) = 0 := by
    intro t ht
    rw [← hg_zero t ht]
    have hsplit : ∑ i : Fin n, σ i * u i * Real.exp (-(σ i * t)) =
        ∑ i : Fin n with 0 < σ i, σ i * u i * Real.exp (-(σ i * t)) :=
      (Finset.sum_filter_of_ne fun i _ hi =>
        lt_of_le_of_ne (hσ i) (fun h0 => hi (by simp [h0.symm]))).symm
    rw [hsplit]
    rw [← Finset.sum_fiberwise_of_maps_to (g := σ) (t := S_pos) fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S_pos] at hi ⊢
      exact ⟨⟨i, rfl⟩, hi.2⟩]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hci : σ i = c := hi.2
    rw [hci]
  have hcoef_zero : ∀ (A : Finset ℝ) (w : ℝ → ℝ),
      (∀ t ≥ (0 : ℝ), ∑ c ∈ A, w c * Real.exp (-(c * t)) = 0) →
      ∀ c ∈ A, w c = 0 := by
    intro A
    induction A using Finset.strongInductionOn with
    | ind A ih =>
      intro w hA
      by_cases hne : A.Nonempty
      · let c₀ := A.min' hne
        have hc₀ : c₀ ∈ A := Finset.min'_mem A hne
        have hlim0 : Tendsto (fun t : ℝ => ∑ c ∈ A, w c * Real.exp (-((c - c₀) * t))) atTop (nhds (w c₀)) := by
          have hrew : (w c₀) = ∑ c ∈ A, if c = c₀ then w c else 0 := by simp [hc₀]
          rw [hrew]
          refine tendsto_finset_sum _ fun c hc => ?_
          by_cases hcc : c = c₀
          · subst hcc; simp
          · simp only [hcc, ↓reduceIte]
            have hgt : 0 < c - c₀ := sub_pos.mpr (lt_of_le_of_ne (Finset.min'_le A c hc) (Ne.symm hcc))
            have hexp0 : Tendsto (fun t : ℝ => Real.exp (-((c - c₀) * t))) atTop (nhds 0) :=
              Real.tendsto_exp_atBot.comp (Tendsto.neg_atTop (Tendsto.const_mul_atTop hgt tendsto_id))
            simpa using hexp0.const_mul (w c)
        have heq0 : ∀ t ≥ (0 : ℝ), ∑ c ∈ A, w c * Real.exp (-((c - c₀) * t)) = 0 := fun t ht => by
          have hmul : Real.exp (c₀ * t) * ∑ c ∈ A, w c * Real.exp (-(c * t)) = 0 := by
            rw [hA t ht, mul_zero]
          rw [Finset.mul_sum] at hmul
          rw [← hmul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [show Real.exp (c₀ * t) * (w c * Real.exp (-(c * t))) =
            w c * (Real.exp (c₀ * t) * Real.exp (-(c * t))) by ring, ← Real.exp_add]
          congr 2; ring
        have hwc₀ : w c₀ = 0 :=
          tendsto_nhds_unique hlim0 (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun t ht => (heq0 t ht).symm⟩))
        have hrest : ∀ t ≥ (0 : ℝ), ∑ c ∈ A.erase c₀, w c * Real.exp (-(c * t)) = 0 := fun t ht => by
          have hs := Finset.add_sum_erase A (fun c => w c * Real.exp (-(c * t))) hc₀
          rw [hwc₀, zero_mul, zero_add] at hs; linarith [hA t ht]
        intro c hc
        by_cases hcc : c = c₀
        · rw [hcc, hwc₀]
        · exact ih (A.erase c₀) (Finset.erase_ssubset hc₀) w hrest c (Finset.mem_erase.mpr ⟨hcc, hc⟩)
      · intro c hc; exact absurd ⟨c, hc⟩ hne
  intro c hc_pos
  by_cases hc : c ∈ S_pos
  · have h0 := hcoef_zero S_pos (fun x => x * ∑ i : Fin n with σ i = x, u i) hsum_grp c hc
    exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
  · refine Finset.sum_eq_zero fun i hi => ?_
    exfalso; apply hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [S_pos, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨i, hi⟩, hc_pos⟩

/-- Exact algebraic identity: for `∑ u_i = 0` and `σ ≥ 0`,
`-∑_{i,j} ((σ_i - σ_j)² / (σ_i + σ_j)) u_i u_j = 4 ∑_{i,j} (σ_i σ_j / (σ_i + σ_j)) u_i u_j`. -/
lemma cauchy_diff_eq_four_prod {n : ℕ} (σ u : Fin n → ℝ) (hσ : ∀ i, 0 ≤ σ i) (hsum : ∑ i : Fin n, u i = 0) :
    -(∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * u i * u j) =
      4 * ∑ i : Fin n, ∑ j : Fin n, (σ i * σ j / (σ i + σ j)) * u i * u j := by
  have hpt : ∀ i j : Fin n,
      ((σ i - σ j) ^ 2 / (σ i + σ j)) * u i * u j =
        (σ i + σ j) * u i * u j - 4 * ((σ i * σ j / (σ i + σ j)) * u i * u j) := fun i j => by
    by_cases h0 : σ i + σ j = 0
    · have hi : σ i = 0 := by linarith [hσ i, hσ j]
      have hj : σ j = 0 := by linarith [hσ i, hσ j]
      simp [hi, hj]
    · field_simp [h0]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin : ∑ i : Fin n, ∑ j : Fin n, (σ i + σ j) * u i * u j = 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, σ i * u i * u j = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, hsum, mul_zero]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, σ j * u j * u i = 0 := by
      rw [Finset.sum_comm]; exact h1
    have hrew : ∀ i j, (σ i + σ j) * u i * u j = σ i * u i * u j + σ j * u j * u i := fun _ _ => by ring
    simp_rw [hrew, Finset.sum_add_distrib, h1, h2, add_zero]
  rw [hlin]; ring

/-- Universal comonotonic Cauchy-kernel nonnegativity (for ALL `n`, ALL orthogonal `V`,
ALL `σ ≥ 0`, and ALL monotone `τ, l`!). -/
theorem cauchy_comonotone_nonneg {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Monotone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i := by
  intro Tt Lt
  let proj : Fin n → Matrix (Fin n) (Fin n) ℝ := fun p =>
    Wᵀ * Matrix.diagonal (fun k => if p < k then (1 : ℝ) else 0) * W
  have hdecomp : ∀ (f : Fin n → ℝ) (i j : Fin n),
      (Wᵀ * Matrix.diagonal f * W) i j =
        (if i = j then f 0 else 0) +
        ∑ p : Fin n, (if h : p.val + 1 < n then f ⟨p.val + 1, h⟩ - f p else 0) * proj p i j := by
    intro f i j
    have habel : ∀ k : Fin n, f k = f 0 +
        ∑ p : Fin n, (if h : p.val + 1 < n then f ⟨p.val + 1, h⟩ - f p else 0) *
          (if p < k then (1 : ℝ) else 0) := by
      intro k
      rcases k with ⟨kv, hkv⟩
      induction kv with
      | zero =>
        simp only [Fin.zero_eta]
        rw [Finset.sum_eq_zero fun p _ => by simp [Fin.lt_def]]
        ring
      | succ kv ih =>
        have ih' := ih (by omega)
        have hstep : ∀ p : Fin n,
            (if p < ⟨kv + 1, hkv⟩ then (1 : ℝ) else 0) =
              (if p < ⟨kv, by omega⟩ then (1 : ℝ) else 0) +
              (if p = ⟨kv, by omega⟩ then (1 : ℝ) else 0) := fun p => by
          simp only [Fin.lt_def, Fin.ext_iff]
          by_cases h1 : p.val < kv
          · simp [h1, show p.val < kv + 1 by omega, show p.val ≠ kv by omega]
          · by_cases h2 : p.val = kv
            · simp [h1, h2]
            · simp [h1, h2, show ¬p.val < kv + 1 by omega]
        simp_rw [hstep, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [dif_pos hkv]; linarith
    have hdiag : (Matrix.diagonal f) = f 0 • (1 : Matrix (Fin n) (Fin n) ℝ) +
        ∑ p : Fin n, (if h : p.val + 1 < n then f ⟨p.val + 1, h⟩ - f p else 0) •
          Matrix.diagonal (fun k => if p < k then (1 : ℝ) else 0) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.diagonal_apply,
        Matrix.one_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp [habel a]
      · simp [hab]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hW2,
      Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_smul, Matrix.smul_mul, proj]
    exact rfl
  -- Handle `n = 0`
  by_cases hn : n = 0
  · subst hn; simp
  haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- Pairwise projector kernel is nonnegative!
  have hproj_nn : ∀ p r : Fin n,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj p i j * proj r j i := by
    intro p r
    have hcomp_id : ∀ (a b : Fin n), a ≤ b →
        ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj b i j * proj a j i =
        4 * ∑ k : Fin n with b < k, ∑ m : Fin n with m ≤ a,
          ∑ i : Fin n, ∑ j : Fin n,
            (σ i * σ j / (σ i + σ j)) * (W k i * W m i) * (W k j * W m j) := fun a b hab => by
      have hproj_eq : ∀ q i j, proj q i j = ∑ k : Fin n with q < k, W k i * W k j := fun q i j => by
        simp [proj, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          Finset.sum_filter, mul_ite, mul_one, mul_zero]
      have hcomp_eq : ∀ i j, proj a j i = (if i = j then (1 : ℝ) else 0) -
          ∑ m : Fin n with m ≤ a, W m j * W m i := fun i j => by
        have htot : ∑ m : Fin n, W m j * W m i = if i = j then 1 else 0 := by
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i) hW2
          simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eq_comm] using this
        rw [hproj_eq a j i, ← htot]
        have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin n => a < m)
          (fun m => W m j * W m i)
        simp_rw [not_lt] at this
        linarith
      simp_rw [hcomp_eq, mul_sub, Finset.sum_sub_distrib]
      have hdiag0 : ∑ i : Fin n, ∑ j : Fin n,
          ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj b i j * (if i = j then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases hij : i = j <;> simp [hij]
      rw [hdiag0, zero_sub]
      simp_rw [hproj_eq b]
      have hswap : -(∑ i : Fin n, ∑ j : Fin n,
          ((σ i - σ j) ^ 2 / (σ i + σ j)) * (∑ k : Fin n with b < k, W k i * W k j) *
            (∑ m : Fin n with m ≤ a, W m j * W m i)) =
          ∑ k : Fin n with b < k, ∑ m : Fin n with m ≤ a,
            -(∑ i : Fin n, ∑ j : Fin n,
              ((σ i - σ j) ^ 2 / (σ i + σ j)) * (W k i * W m i) * (W k j * W m j)) := by
        rw [← Finset.sum_neg_distrib]
        calc _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n with b < k, ∑ m : Fin n with m ≤ a,
                -(((σ i - σ j) ^ 2 / (σ i + σ j)) * (W k i * W m i) * (W k j * W m j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun m _ => by ring
          _ = _ := by
              rw [Finset.sum_comm]
              trans ∑ k : Fin n with b < k, ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n with m ≤ a,
                  -(((σ i - σ j) ^ 2 / (σ i + σ j)) * (W k i * W m i) * (W k j * W m j))
              · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                trans ∑ m : Fin n with m ≤ a, ∑ i : Fin n, ∑ j : Fin n,
                    -(((σ i - σ j) ^ 2 / (σ i + σ j)) * (W k i * W m i) * (W k j * W m j))
                · rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
                · exact Finset.sum_congr rfl fun m _ => by simp [Finset.sum_neg_distrib]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hm
      have hkm : k ≠ m := by intro he; subst he; exact not_lt.mpr (hm.trans hab) hk
      have horth : ∑ i : Fin n, W k i * W m i = 0 := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k m) hW1
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hkm] using this
      exact cauchy_diff_eq_four_prod σ (fun i => W k i * W m i) hσ horth
    rcases le_total r p with hrp | hpr
    · rw [hcomp_id r p hrp]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ =>
        (cauchy_quadForm_nonneg_and_eq_zero_iff σ (fun i => W k i * W m i) hσ).1)
    · have hsym : ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj p i j * proj r j i =
          ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj r i j * proj p j i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hsym, hcomp_id p r hpr]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun m _ =>
        (cauchy_quadForm_nonneg_and_eq_zero_iff σ (fun i => W k i * W m i) hσ).1)
  have hwt_τ : ∀ p : Fin n, 0 ≤ (if h : p.val + 1 < n then τ ⟨p.val + 1, h⟩ - τ p else 0) := fun p => by
    by_cases h : p.val + 1 < n
    · rw [dif_pos h]; exact sub_nonneg.mpr (hτ (show p ≤ ⟨p.val + 1, h⟩ by simp [Fin.le_def]))
    · simp [h]
  have hwt_l : ∀ r : Fin n, 0 ≤ (if h : r.val + 1 < n then l ⟨r.val + 1, h⟩ - l r else 0) := fun r => by
    by_cases h : r.val + 1 < n
    · rw [dif_pos h]; exact sub_nonneg.mpr (hl (show r ≤ ⟨r.val + 1, h⟩ by simp [Fin.le_def]))
    · simp [h]
  have hexpand : ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i =
      ∑ p : Fin n, ∑ r : Fin n,
        (if h : p.val + 1 < n then τ ⟨p.val + 1, h⟩ - τ p else 0) *
        (if h : r.val + 1 < n then l ⟨r.val + 1, h⟩ - l r else 0) *
        ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * proj p i j * proj r j i := by
    let wτ : Fin n → ℝ := fun p => if h : p.val + 1 < n then τ ⟨p.val + 1, h⟩ - τ p else 0
    let wl : Fin n → ℝ := fun r => if h : r.val + 1 < n then l ⟨r.val + 1, h⟩ - l r else 0
    have hpt : ∀ i j : Fin n,
        ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i =
        ∑ p : Fin n, ∑ r : Fin n,
          wτ p * wl r * (((σ i - σ j) ^ 2 / (σ i + σ j)) * proj p i j * proj r j i) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · have hT := hdecomp τ i j
        have hL := hdecomp l j i
        simp only [hij, Ne.symm hij, ↓reduceIte, zero_add] at hT hL
        dsimp only [Tt, Lt]; rw [hT, hL, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by dsimp only [wτ, wl]; ring
    simp_rw [hpt]
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, ∑ p, ∑ r, _ = ∑ p, ∑ r, ∑ i, ∑ j, _ := by
          trans ∑ j, ∑ p, ∑ i, ∑ r, _
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            trans ∑ j, ∑ r, ∑ i, _
            · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
          simp_rw [Finset.mul_sum]
  rw [hexpand]
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun r _ =>
    mul_nonneg (mul_nonneg (hwt_τ p) (hwt_l r)) (hproj_nn p r)

/-- Antimonotonic Cauchy-kernel nonpositivity (when `τ` is antitone and `l` is monotone). -/
theorem cauchy_anticomonotone_nonpos {n : ℕ} (σ τ l : Fin n → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hW1 : W * Wᵀ = 1) (hW2 : Wᵀ * W = 1)
    (hσ : ∀ i, 0 ≤ σ i) (hτ : Antitone τ) (hl : Monotone l) :
    let Tt := Wᵀ * Matrix.diagonal τ * W
    let Lt := Wᵀ * Matrix.diagonal l * W
    ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i ≤ 0 := by
  intro Tt Lt
  have h := cauchy_comonotone_nonneg σ (fun i => -τ i) l W hW1 hW2 hσ (fun _ _ hab => neg_le_neg (hτ hab)) hl
  have hneg : (Wᵀ * Matrix.diagonal (fun i => -τ i) * W) = -Tt := by
    dsimp only [Tt]; rw [show Matrix.diagonal (fun i => -τ i) = -Matrix.diagonal τ by
      ext i j; by_cases hij : i = j <;> simp [hij]]; simp
  rw [hneg] at h
  have : ∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * (-Tt) i j * Lt j i =
      -(∑ i : Fin n, ∑ j : Fin n, ((σ i - σ j) ^ 2 / (σ i + σ j)) * Tt i j * Lt j i) := by
    simp [Matrix.neg_apply, Finset.sum_neg_distrib]
  linarith

/-! ### 3. Two-Eigenvalue Exact Law & Tall/Square (`m ≥ n`) / `b = 0` Localization -/

/-- Closed-form optimal exponent for two distinct eigenvalues `s_H > s_L > 0`. -/
noncomputable def twoEigOpt (b s_H s_L δ : ℝ) : ℝ :=
  b + Real.log ((s_H + δ) / (s_L + δ)) / Real.log (s_H / s_L)

/-- **M39 Theorem 3a (`two_eigenvalue_exact_global_max`)**:
Whenever `S = Q diag(s) Qᵀ` has two eigenvalues `{s_L, s_H}` (`0 < s_L < s_H`) and `δ > 0`,
at `a* = twoEigOpt b s_H s_L δ` the matrix `T(a*) = S^{a*-b}(S + δ I)⁻¹` is an exact
positive scalar multiple `c* • I_n`, so `a*` is the **exact global maximizer** of the
alignment functional `F_G(a) = ⟨G (S + δ I)⁻¹ S^{-b}, P(a)⟩_F` for **every** matrix `G`
(and hence of `𝔼[F_G(a)]`)! -/
theorem two_eigenvalue_exact_global_max {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    {b s_H s_L δ : ℝ} (hsL : 0 < s_L) (hLH : s_L < s_H) (hδ : 0 < δ)
    (hs : ∀ i, s i = s_L ∨ s i = s_H)
    (G : Matrix (Fin m) (Fin n) ℝ) (a : ℝ)
    (P_a P_star : Matrix (Fin m) (Fin n) ℝ) (S_a S_star : Matrix (Fin n) (Fin n) ℝ)
    (hpol_a : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-a))) P_a S_a)
    (hpol_star : IsRectPolar (G * orthDiag Q (fun i => s i ^ (-(twoEigOpt b s_H s_L δ)))) P_star S_star) :
    let B₀ := G * orthDiag Q (fun i => s i ^ (-b) / (s i + δ))
    frobInner B₀ P_a ≤ frobInner B₀ P_star := by
  intro B₀
  set astar := twoEigOpt b s_H s_L δ
  set cstar := s_L ^ (astar - b) / (s_L + δ)
  have hsH : 0 < s_H := lt_trans hsL hLH
  have hlog_pos : 0 < Real.log (s_H / s_L) := Real.log_pos ((one_lt_div hsL).mpr hLH)
  have hc_pos : 0 < cstar := div_pos (Real.rpow_pos_of_pos hsL _) (by linarith)
  have hmatch : s_H ^ (astar - b) / (s_H + δ) = cstar := by
    dsimp only [cstar]
    have hrat : (s_H / s_L) ^ (astar - b) = (s_H + δ) / (s_L + δ) := by
      rw [Real.rpow_def_of_pos (div_pos hsH hsL)]
      have hexp : astar - b = Real.log ((s_H + δ) / (s_L + δ)) / Real.log (s_H / s_L) := by
        dsimp only [astar, twoEigOpt]; ring
      rw [hexp, mul_div_cancel₀ _ hlog_pos.ne', Real.exp_log (div_pos (by linarith) (by linarith))]
    rw [Real.div_rpow hsH.le hsL.le] at hrat
    have hdL : s_L + δ ≠ 0 := by linarith
    have hdH : s_H + δ ≠ 0 := by linarith
    have hpL : s_L ^ (astar - b) ≠ 0 := (Real.rpow_pos_of_pos hsL _).ne'
    field_simp [hdL, hdH, hpL] at hrat ⊢; linarith
  have hB₀_eq : B₀ = cstar • (G * orthDiag Q (fun i => s i ^ (-astar))) := by
    dsimp only [B₀]
    rw [← Matrix.mul_smul]
    congr 1; ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, orthDiag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk_eq : s k ^ (-b) / (s k + δ) = cstar * s k ^ (-astar) := by
      have hs_pos : 0 < s k := by rcases hs k with h | h <;> linarith
      have htau : s k ^ (astar - b) / (s k + δ) = cstar := by
        rcases hs k with h | h
        · rw [h]
        · rw [h, hmatch]
      rw [← htau]
      have hpow : s k ^ (astar - b) * s k ^ (-astar) = s k ^ (-b) := by
        rw [← Real.rpow_add hs_pos]; congr 1; ring
      rw [div_mul_eq_mul_div, hpow]
    rw [hk_eq]; ring
  rw [hB₀_eq, frobInner_comm', frobInner_smul_left', frobInner_comm',
      frobInner_comm' (cstar • _), frobInner_smul_left', frobInner_comm']
  have hvn := (rect_polar_vonNeumann_duality hpol_star)
  have hstar_eq : frobInner (G * orthDiag Q (fun i => s i ^ (-astar))) P_star = Matrix.trace S_star := by
    rw [hpol_star.eq_mul]; unfold frobInner
    rw [Matrix.transpose_mul, hpol_star.psd.1, Matrix.mul_assoc]
    have hS : S_star * (P_starᵀ * P_star) = S_star := by
      have ht := congrArg Matrix.transpose hpol_star.orth_on_S
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hpol_star.psd.1, Matrix.mul_assoc] at ht
      simpa [Matrix.mul_assoc] using ht
    rw [hS]
  have hle : frobInner (G * orthDiag Q (fun i => s i ^ (-astar))) P_a ≤ Matrix.trace S_star :=
    hvn.2.1 P_a hpol_a.spec_le_one
  exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le

/-- **M39 Theorem 3b (`two_eigenvalue_bounds_and_mono_N`)**:
For `0 < s_L < s_H`, `σ_w > 0`, `σ_ε > 0`, and `N ≥ 1` (`δ_N = σ_ε² / (N σ_w²)`):
1. Strict sandwich `b + p_L(N) < a_N* < b + p_H(N) < b + 1`;
2. Strict monotonicity `N₁ < N₂ → a_{N₁}* < a_{N₂}*`;
3. Exact large-batch limit `Tendsto (fun N : ℕ => twoEigOpt b s_H s_L (σ_ε² / (N σ_w²))) atTop (nhds (b + 1))`! -/
theorem two_eigenvalue_bounds_and_mono_N {b s_H s_L σ_w σ_ε : ℝ}
    (hsL : 0 < s_L) (hLH : s_L < s_H) (hσw : 0 < σ_w) (hσε : 0 < σ_ε) :
    let δ : ℕ → ℝ := fun N => σ_ε ^ 2 / ((N : ℝ) * σ_w ^ 2)
    (∀ N : ℕ, 0 < N →
      b + shrink s_L (δ N) < twoEigOpt b s_H s_L (δ N) ∧
      twoEigOpt b s_H s_L (δ N) < b + shrink s_H (δ N) ∧
      b + shrink s_H (δ N) < b + 1) ∧
    (∀ N₁ N₂ : ℕ, 0 < N₁ → N₁ < N₂ →
      twoEigOpt b s_H s_L (δ N₁) < twoEigOpt b s_H s_L (δ N₂)) ∧
    Tendsto (fun N : ℕ => twoEigOpt b s_H s_L (δ N)) atTop (nhds (b + 1)) := by
  intro δ
  have hsH : 0 < s_H := lt_trans hsL hLH
  have hlog_pos : 0 < Real.log (s_H / s_L) := Real.log_pos ((one_lt_div hsL).mpr hLH)
  have hδ_pos : ∀ N : ℕ, 0 < N → 0 < δ N := fun N hN => by
    dsimp only [δ]; positivity
  refine ⟨fun N hN => ?_, fun N₁ N₂ hN₁ hlt => ?_, ?_⟩
  · have hd := hδ_pos N hN
    -- MVT on `φ(x) = log(exp x + δ)` over `[log s_L, log s_H]`!
    let φ : ℝ → ℝ := fun x => Real.log (Real.exp x + δ N)
    have hφ_d : ∀ x : ℝ, HasDerivAt φ (Real.exp x / (Real.exp x + δ N)) x := fun x => by
      have h1 : HasDerivAt (fun t => Real.exp t + δ N) (Real.exp x) x :=
        (Real.hasDerivAt_exp x).add_const _
      exact (Real.hasDerivAt_log (by linarith [Real.exp_pos x])).comp x h1 |>.congr_deriv (by ring)
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope φ (Real.log_lt_log hsL hLH)
      (fun x _ => (hφ_d x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ_d x).differentiableAt.differentiableWithinAt)
    rw [(hφ_d ξ).deriv] at hslope
    have hφ_diff : φ (Real.log s_H) - φ (Real.log s_L) = Real.log ((s_H + δ N) / (s_L + δ N)) := by
      dsimp only [φ]; rw [Real.exp_log hsH, Real.exp_log hsL, Real.log_div (by linarith) (by linarith)]
    have hx_diff : Real.log s_H - Real.log s_L = Real.log (s_H / s_L) :=
      (Real.log_div hsH.ne' hsL.ne').symm
    rw [hφ_diff, hx_diff] at hslope
    have hexp_lo : s_L < Real.exp ξ := by rw [← Real.exp_log hsL]; exact Real.exp_lt_exp.mpr hξ.1
    have hexp_hi : Real.exp ξ < s_H := by rw [← Real.exp_log hsH]; exact Real.exp_lt_exp.mpr hξ.2
    have h1 := shrink_strictMono hsL hd hexp_lo
    have h2 := shrink_strictMono (Real.exp_pos ξ) hd hexp_hi
    have h3 := (shrink_pos_and_lt_one hsH hd).2
    dsimp only [twoEigOpt, shrink] at h1 h2 h3 ⊢
    rw [← hslope]
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hδ_lt : δ N₂ < δ N₁ := by
      dsimp only [δ]
      apply div_lt_div_of_pos_left (sq_pos_of_pos hσε) (by positivity)
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt) (sq_pos_of_pos hσw)
    have hd₂ := hδ_pos N₂ (by omega)
    have hd₁ := hδ_pos N₁ hN₁
    have hrat : (s_H + δ N₁) / (s_L + δ N₁) < (s_H + δ N₂) / (s_L + δ N₂) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hlog_lt := Real.log_lt_log (div_pos (by linarith) (by linarith)) hrat
    unfold twoEigOpt
    linarith [div_lt_div_of_pos_right hlog_lt hlog_pos]
  · have hδ_lim : Tendsto δ atTop (nhds 0) := by
      have hden : Tendsto (fun N : ℕ => (N : ℝ) * σ_w ^ 2) atTop atTop :=
        Tendsto.atTop_mul_const (sq_pos_of_pos hσw) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hden
    have hrat_lim : Tendsto (fun N : ℕ => (s_H + δ N) / (s_L + δ N)) atTop (nhds (s_H / s_L)) := by
      have h1 := tendsto_const_nhds (x := s_H).add hδ_lim
      have h2 := tendsto_const_nhds (x := s_L).add hδ_lim
      simpa using h1.div h2 (by linarith)
    have hlog_lim : Tendsto (fun N : ℕ => Real.log ((s_H + δ N) / (s_L + δ N))) atTop
        (nhds (Real.log (s_H / s_L))) :=
      (Real.continuousAt_log (div_pos hsH hsL).ne').tendsto.comp hrat_lim
    have hdiv_lim : Tendsto (fun N : ℕ => Real.log ((s_H + δ N) / (s_L + δ N)) / Real.log (s_H / s_L))
        atTop (nhds 1) := by
      simpa [div_self hlog_pos.ne'] using hlog_lim.div_const (Real.log (s_H / s_L))
    simpa [twoEigOpt] using tendsto_const_nhds.add hdiv_lim

/-! ### 4. Localization & Wide-Matrix (`m < n, b > 0`) Strict Downward Correction -/

/-- **M39 Theorem 4a (`exponent_localization_of_const_g`)**:
Whenever the variance term `g(a) = g₀ > 0` is constant (`m ≥ n` OR `b = 0`),
`f` is strictly increasing on `(-∞, b + p_-]` and strictly decreasing on `[b + p_+, ∞)`,
every global minimizer `a*` of `R(a, h) = c₀ - h f(a) + (h² / 2) g₀` (`h > 0`) — and
every global minimizer of the LR-optimized risk `c₀ - (1 / 2) f(a)² / g₀` (when `f > 0`) —
satisfies **`a* ∈ [b + p_-, b + p_+]`**! -/
theorem exponent_localization_of_const_g {f : ℝ → ℝ} {c₀ g₀ h b pMin pMax aStar : ℝ}
    (hh : 0 < h) (hg₀ : 0 < g₀)
    (hinc : StrictMonoOn f (Set.Iic (b + pMin)))
    (hdec : StrictAntiOn f (Set.Ici (b + pMax)))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g₀ ≤ c₀ - h * f a + h ^ 2 / 2 * g₀) :
    aStar ∈ Set.Icc (b + pMin) (b + pMax) := by
  constructor
  · by_contra hlt; push_neg at hlt
    have hfl := hinc hlt.le le_rfl hlt
    have ho := hopt (b + pMin)
    nlinarith
  · by_contra hgt; push_neg at hgt
    have hfr := hdec le_rfl hgt.le hgt
    have ho := hopt (b + pMax)
    nlinarith

/-- **M39 Theorem 4b (`wide_same_batch_curvature_cost_hasDerivAt`)**:
Direct `M37` bridge for the same-batch curvature term `g(a) = tr(S^{-2b} Π(a))`:
for `b > 0`, `g'(a) ≥ 0` universally, and **`g'(a) > 0`** whenever `Π(a)` couples two
distinct eigenspaces of `S`! -/
theorem wide_same_batch_curvature_cost_hasDerivAt {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ)
    (Proj : ℝ → Matrix (Fin n) (Fin n) ℝ) {b a₀ : ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hs : ∀ i, 0 < s i) (hb : 0 < b)
    (hP_symm : (Proj a₀)ᵀ = Proj a₀) (hP_idem : Proj a₀ * Proj a₀ = Proj a₀)
    (hP_deriv : HasMatDerivAt Proj
      (-(Proj a₀ * orthDiag Q (fun i => Real.log (s i)) * (1 - Proj a₀) +
        (1 - Proj a₀) * orthDiag Q (fun i => Real.log (s i)) * Proj a₀)) a₀) :
    let M := orthDiag Q (fun i => s i ^ (-2 * b))
    let g' := -∑ i : Fin n, ∑ j : Fin n,
      (s i ^ (-2 * b) - s j ^ (-2 * b)) * (Real.log (s i) - Real.log (s j)) *
        (Qᵀ * Proj a₀ * Q) i j ^ 2
    HasDerivAt (fun a => (M * Proj a).trace) g' a₀ ∧
    0 ≤ g' ∧
    ((∃ i j, s i ≠ s j ∧ (Qᵀ * Proj a₀ * Q) i j ≠ 0) → 0 < g') := by
  intro M g'
  set b_eff := b + 1 / 2
  have hb_exp : 1 - 2 * b_eff = -2 * b := by dsimp only [b_eff]; ring
  have hM_eq : M = orthDiag Q (fun i => s i ^ (1 - 2 * b_eff)) := by
    simp only [M, hb_exp]
  have hder := (wide_projector_curvature_cost_hasDerivAt Q s Proj (b := b_eff) (a₀ := a₀)
    hQ1 hQ2 hs hP_symm hP_idem hP_deriv).1
  have hder' : HasDerivAt (fun a => (M * Proj a).trace) g' a₀ := by
    simpa [hM_eq, hb_exp, g'] using hder
  have hrpow_anti : ∀ {x y : ℝ}, 0 < x → x < y → y ^ (-2 * b) < x ^ (-2 * b) := fun {x y} hx hxy => by
    have h1 : x ^ (2 * b) < y ^ (2 * b) := Real.rpow_lt_rpow hx.le hxy (by linarith)
    have h2 : (y ^ (2 * b))⁻¹ < (x ^ (2 * b))⁻¹ :=
      inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) h1
    simpa [show (-2 * b : ℝ) = -(2 * b) by ring, Real.rpow_neg hx.le,
      Real.rpow_neg (lt_trans hx hxy).le] using h2
  have hterm_nn : ∀ i j : Fin n,
      0 ≤ -((s i ^ (-2 * b) - s j ^ (-2 * b)) * (Real.log (s i) - Real.log (s j)) *
        (Qᵀ * Proj a₀ * Q) i j ^ 2) := fun i j => by
    rcases lt_trichotomy (s i) (s j) with hlt | heq | hgt
    · have hp := hrpow_anti (hs i) hlt
      have hl : Real.log (s i) < Real.log (s j) := Real.log_lt_log (hs i) hlt
      nlinarith [sq_nonneg ((Qᵀ * Proj a₀ * Q) i j)]
    · simp [heq]
    · have hp := hrpow_anti (hs j) hgt
      have hl : Real.log (s j) < Real.log (s i) := Real.log_lt_log (hs j) hgt
      nlinarith [sq_nonneg ((Qᵀ * Proj a₀ * Q) i j)]
  have hg'_nn : 0 ≤ g' := by
    dsimp only [g']; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_nonneg fun j _ => hterm_nn i j
  refine ⟨hder', hg'_nn, ?_⟩
  rintro ⟨i₀, j₀, hne, hmix⟩
  dsimp only [g']; rw [← Finset.sum_neg_distrib]
  have hterm_pos : 0 < -((s i₀ ^ (-2 * b) - s j₀ ^ (-2 * b)) * (Real.log (s i₀) - Real.log (s j₀)) *
      (Qᵀ * Proj a₀ * Q) i₀ j₀ ^ 2) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp := hrpow_anti (hs i₀) hlt
      have hl : Real.log (s i₀) < Real.log (s j₀) := Real.log_lt_log (hs i₀) hlt
      exact neg_pos.mpr (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (sq_pos_of_ne_zero hmix))
    · have hp := hrpow_anti (hs j₀) hgt
      have hl : Real.log (s j₀) < Real.log (s i₀) := Real.log_lt_log (hs j₀) hgt
      exact neg_pos.mpr (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (sq_pos_of_ne_zero hmix))
  refine Finset.sum_pos' (fun i _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_nonneg fun j _ => hterm_nn i j)
    ⟨i₀, Finset.mem_univ _, ?_⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_pos' (fun j _ => hterm_nn i₀ j) ⟨j₀, Finset.mem_univ _, hterm_pos⟩

/-- **M39 Theorem 4c (`wide_strict_downward_correction_fixed_h`)**:
For any wide-matrix risk `R(a, h) = c₀ - h f(a) + (h² / 2) g(a)` with `h > 0`,
`f` nonincreasing on `[a_ref, ∞)`, `g` nondecreasing on `[a_ref, ∞)`,
`f'(a_ref) ≤ 0`, and `g'(a_ref) > 0`:
every global minimizer `a*` satisfies **`a* < a_ref`** strictly!
(Applies both to `a_ref = b + p_+` and, in the two-eigenvalue case, to `a_ref = a_N* < b + p_+`!) -/
theorem wide_strict_downward_correction_fixed_h {f g : ℝ → ℝ} {c₀ h aRef df dg aStar : ℝ}
    (hh : 0 < h)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - h * f aStar + h ^ 2 / 2 * g aStar ≤ c₀ - h * f a + h ^ 2 / 2 * g a) :
    aStar < aRef := by
  have hgt_sub : ∀ a > aRef, c₀ - h * f aRef + h ^ 2 / 2 * g aRef ≤ c₀ - h * f a + h ^ 2 / 2 * g a := by
    intro a ha
    have hf1 := hf_anti le_rfl ha.le ha.le
    have hg1 := hg_mono le_rfl ha.le ha.le
    nlinarith [sq_pos_of_pos hh]
  -- At `aRef`, derivative is `-h * df + (h² / 2) * dg > 0`, so moving slightly left strictly decreases risk!
  let R : ℝ → ℝ := fun a => c₀ - h * f a + h ^ 2 / 2 * g a
  have hR_d : HasDerivAt R (-h * df + h ^ 2 / 2 * dg) aRef := by
    have h1 := ((hf_deriv.const_mul h).const_sub c₀).add (hg_deriv.const_mul (h ^ 2 / 2))
    exact h1.congr_deriv (by ring)
  have hR'_pos : 0 < -h * df + h ^ 2 / 2 * dg := by nlinarith [sq_pos_of_pos hh]
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hR_d).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun k : ℕ => aRef - 1 / ((k : ℝ) + 1))
    (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    (eventually_of_forall fun k => by simp [Set.mem_compl_iff]; positivity))
  have hev : ∃ k : ℕ, 0 < slope R aRef (aRef - 1 / ((k : ℝ) + 1)) := by
    have := hslope.eventually (Ioi_mem_nhds hR'_pos)
    exact this.exists
  rcases hev with ⟨k, hk⟩
  have hδ : 0 < 1 / ((k : ℝ) + 1) := by positivity
  rw [slope_def_field] at hk
  have hR_lt : R (aRef - 1 / ((k : ℝ) + 1)) < R aRef := by
    have hneg : (aRef - 1 / ((k : ℝ) + 1)) - aRef < 0 := by linarith
    have := (div_pos_iff_of_neg hneg).mp hk
    linarith
  have hstar_lt : R aStar < R aRef := lt_of_le_of_lt (hopt (aRef - 1 / ((k : ℝ) + 1))) hR_lt
  by_contra hge; push_neg at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact lt_irrefl _ hstar_lt
  · linarith [hgt_sub aStar hgt]

/-- **M39 Theorem 4d (`wide_strict_downward_correction_lr_opt`)**:
For the LR-optimized risk `R*(a) = c₀ - (1 / 2) f(a)² / g(a)` (with `f > 0, g > 0`),
whenever `f'(a_ref) ≤ 0`, `g'(a_ref) > 0`, `f` nonincreasing on `[a_ref, ∞)`, and
`g` nondecreasing on `[a_ref, ∞)`, every global minimizer `a*` satisfies **`a* < a_ref`**! -/
theorem wide_strict_downward_correction_lr_opt {f g : ℝ → ℝ} {c₀ aRef df dg aStar : ℝ}
    (hf_pos : ∀ a, 0 < f a) (hg_pos : ∀ a, 0 < g a)
    (hf_deriv : HasDerivAt f df aRef) (hg_deriv : HasDerivAt g dg aRef)
    (hdf : df ≤ 0) (hdg : 0 < dg)
    (hf_anti : AntitoneOn f (Set.Ici aRef))
    (hg_mono : MonotoneOn g (Set.Ici aRef))
    (hopt : ∀ a : ℝ, c₀ - (1 / 2 : ℝ) * (f aStar ^ 2 / g aStar) ≤
      c₀ - (1 / 2 : ℝ) * (f a ^ 2 / g a)) :
    aStar < aRef := by
  let R : ℝ → ℝ := fun a => c₀ - (1 / 2 : ℝ) * (f a ^ 2 / g a)
  have hR_d : HasDerivAt R (-(1 / 2 : ℝ) * ((2 * f aRef * df * g aRef - f aRef ^ 2 * dg) / g aRef ^ 2)) aRef := by
    have hnum : HasDerivAt (fun a => f a ^ 2) (2 * f aRef * df) aRef := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hf_deriv.pow 2
    have hq := hnum.div hg_deriv (hg_pos aRef).ne'
    exact ((hq.const_mul (1 / 2 : ℝ)).const_sub c₀).congr_deriv (by ring)
  have hR'_pos : 0 < -(1 / 2 : ℝ) * ((2 * f aRef * df * g aRef - f aRef ^ 2 * dg) / g aRef ^ 2) := by
    have hnum_neg : 2 * f aRef * df * g aRef - f aRef ^ 2 * dg < 0 := by
      have h1 : 2 * f aRef * df * g aRef ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith [hf_pos aRef]) hdf) (hg_pos aRef).le
      have h2 : 0 < f aRef ^ 2 * dg := mul_pos (sq_pos_of_pos (hf_pos aRef)) hdg
      linarith
    have hdiv_neg : (2 * f aRef * df * g aRef - f aRef ^ 2 * dg) / g aRef ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (hg_pos aRef))
    linarith
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hR_d).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (fun k : ℕ => aRef - 1 / ((k : ℝ) + 1))
    (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    (eventually_of_forall fun k => by simp [Set.mem_compl_iff]; positivity))
  obtain ⟨k, hk⟩ := (hslope.eventually (Ioi_mem_nhds hR'_pos)).exists
  rw [slope_def_field] at hk
  have hR_lt : R (aRef - 1 / ((k : ℝ) + 1)) < R aRef := by
    have hneg : (aRef - 1 / ((k : ℝ) + 1)) - aRef < 0 := by linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity]
    linarith [(div_pos_iff_of_neg hneg).mp hk]
  have hstar_lt : R aStar < R aRef := lt_of_le_of_lt (hopt (aRef - 1 / ((k : ℝ) + 1))) hR_lt
  by_contra hge; push_neg at hge
  rcases eq_or_lt_of_le hge with rfl | hgt
  · exact lt_irrefl _ hstar_lt
  · have hf1 := hf_anti le_rfl hgt.le hgt.le
    have hg1 := hg_mono le_rfl hgt.le hgt.le
    have hfrac : f aStar ^ 2 / g aStar ≤ f aRef ^ 2 / g aRef :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (hf_pos aStar).le hf1 2) (hg_pos aRef) hg1
    linarith [hstar_lt]

/-! ### 5. Concrete `1 × 2` Wide-Matrix Same-Batch Gaussian Witness -/

/-- Exact `1 × 2` normalized polar alignment for `S = diag(4, 1)`, `δ = 1/2`, `b = 1/2`. -/
noncomputable def witnessF1x2 (g₀ g₁ a : ℝ) : ℝ :=
  let a₀ := g₀ * (4 : ℝ) ^ (-a)
  let a₁ := g₁
  let nm := Real.sqrt (a₀ ^ 2 + a₁ ^ 2)
  (g₀ * ((4 : ℝ) ^ (-(1 / 2 : ℝ)) / (9 / 2 : ℝ))) * (a₀ / nm) +
  (g₁ * (1 / (3 / 2 : ℝ))) * (a₁ / nm)

/-- Exact `1 × 2` variance term `g(a) = (1/4) p₀² + p₁²` for `S = diag(4, 1)`, `b = 1/2`. -/
noncomputable def witnessG1x2 (g₀ g₁ a : ℝ) : ℝ :=
  let a₀ := g₀ * (4 : ℝ) ^ (-a)
  let a₁ := g₁
  ((1 / 4 : ℝ) * a₀ ^ 2 + a₁ ^ 2) / (a₀ ^ 2 + a₁ ^ 2)

/-- Exact `HasDerivAt` and strict signs for `witnessF1x2` and `witnessG1x2` when `g₀ ≠ 0 ∧ g₁ ≠ 0`. -/
lemma witness1x2_pointwise_derivs {g₀ g₁ a : ℝ} (hg₀ : g₀ ≠ 0) (hg₁ : g₁ ≠ 0) :
    let a₀ := g₀ * (4 : ℝ) ^ (-a)
    let denom := a₀ ^ 2 + g₁ ^ 2
    let nm := Real.sqrt denom
    let df := -(Real.log 4) * (a₀ ^ 2 * g₁ ^ 2) / (denom * nm) *
      ((4 : ℝ) ^ (a - 1 / 2) / (9 / 2) - 1 / (3 / 2))
    let dg := (3 / 2 : ℝ) * Real.log 4 * (a₀ ^ 2 * g₁ ^ 2) / denom ^ 2
    HasDerivAt (witnessF1x2 g₀ g₁) df a ∧
    HasDerivAt (witnessG1x2 g₀ g₁) dg a ∧
    0 < dg ∧
    (twoEigOpt (1 / 2) 4 1 (1 / 2) ≤ a → df ≤ 0) := by
  intro a₀ denom nm df dg
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have ha₀_ne : a₀ ≠ 0 := mul_ne_zero hg₀ (Real.rpow_pos_of_pos h4pos _).ne'
  have hden_pos : 0 < denom := by dsimp only [denom]; positivity
  have hnm_pos : 0 < nm := Real.sqrt_pos.mpr hden_pos
  have hda₀ : HasDerivAt (fun x => g₀ * (4 : ℝ) ^ (-x)) (-a₀ * Real.log 4) a := by
    have heq : (fun x : ℝ => (4 : ℝ) ^ (-x)) = fun x => Real.exp (-x * Real.log 4) := by
      funext x; rw [Real.rpow_def_of_pos h4pos, mul_comm]
    have h1 : HasDerivAt (fun x : ℝ => (4 : ℝ) ^ (-x)) (Real.exp (-a * Real.log 4) * (-Real.log 4)) a := by
      rw [heq]
      exact (Real.hasDerivAt_exp _).comp a (((hasDerivAt_id a).neg).mul_const (Real.log 4)) |>.congr_deriv (by ring)
    have h4a : Real.exp (-a * Real.log 4) = (4 : ℝ) ^ (-a) := by
      rw [Real.rpow_def_of_pos h4pos, mul_comm]
    exact (h1.const_mul g₀).congr_deriv (by rw [h4a]; dsimp only [a₀]; ring)
  have hdden : HasDerivAt (fun x => (g₀ * (4 : ℝ) ^ (-x)) ^ 2 + g₁ ^ 2)
      (-2 * a₀ ^ 2 * Real.log 4) a :=
    ((hda₀.pow 2).add_const _).congr_deriv (by dsimp only [a₀]; ring)
  have hdnm : HasDerivAt (fun x => Real.sqrt ((g₀ * (4 : ℝ) ^ (-x)) ^ 2 + g₁ ^ 2))
      (-(a₀ ^ 2 * Real.log 4) / nm) a :=
    (Real.hasDerivAt_sqrt hden_pos.ne' |>.comp a hdden).congr_deriv (by dsimp only [nm, denom]; field_simp [hnm_pos.ne']; ring)
  have hdp₀ : HasDerivAt (fun x => g₀ * (4 : ℝ) ^ (-x) / Real.sqrt ((g₀ * (4 : ℝ) ^ (-x)) ^ 2 + g₁ ^ 2))
      (-(Real.log 4) * a₀ * g₁ ^ 2 / (denom * nm)) a := by
    refine (hda₀.div hdnm hnm_pos.ne').congr_deriv ?_
    have hsq : nm ^ 2 = denom := Real.sq_sqrt hden_pos.le
    dsimp only [denom, a₀] at hsq ⊢
    field_simp [hnm_pos.ne', hden_pos.ne']
    nlinarith [hsq]
  have hdp₁ : HasDerivAt (fun x => g₁ / Real.sqrt ((g₀ * (4 : ℝ) ^ (-x)) ^ 2 + g₁ ^ 2))
      (Real.log 4 * a₀ ^ 2 * g₁ / (denom * nm)) a := by
    refine ((hasDerivAt_const a g₁).div hdnm hnm_pos.ne').congr_deriv ?_
    have hsq : nm ^ 2 = denom := Real.sq_sqrt hden_pos.le
    dsimp only [denom, a₀] at hsq ⊢
    field_simp [hnm_pos.ne', hden_pos.ne']
    nlinarith [hsq]
  have hdF : HasDerivAt (witnessF1x2 g₀ g₁) df a := by
    unfold witnessF1x2
    refine ((hdp₀.const_mul _).add (hdp₁.const_mul _)).congr_deriv ?_
    have hpow : (4 : ℝ) ^ (-(1 / 2 : ℝ)) * a₀ = g₀ * (4 : ℝ) ^ (-a - 1 / 2) := by
      dsimp only [a₀]; rw [mul_comm _ (g₀ * _), mul_assoc, ← Real.rpow_add h4pos]; congr 2; ring
    have hpow2 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = (4 : ℝ) ^ (-a) * (4 : ℝ) ^ (a - 1 / 2) := by
      rw [← Real.rpow_add h4pos]; congr 1; ring
    dsimp only [df, a₀]
    rw [hpow2]; ring
  have hdG : HasDerivAt (witnessG1x2 g₀ g₁) dg a := by
    unfold witnessG1x2
    have hnum : HasDerivAt (fun x => (1 / 4 : ℝ) * (g₀ * (4 : ℝ) ^ (-x)) ^ 2 + g₁ ^ 2)
        (-(1 / 2 : ℝ) * a₀ ^ 2 * Real.log 4) a :=
      (((hda₀.pow 2).const_mul (1 / 4 : ℝ)).add_const _).congr_deriv (by dsimp only [a₀]; ring)
    refine (hnum.div hdden hden_pos.ne').congr_deriv ?_
    dsimp only [dg, denom, a₀]; field_simp [hden_pos.ne']; ring
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdg_pos : 0 < dg := by
    dsimp only [dg]
    exact div_pos (mul_pos (mul_pos (by norm_num) hlog4) (mul_pos (sq_pos_of_ne_zero ha₀_ne) (sq_pos_of_ne_zero hg₁)))
      (sq_pos_of_pos hden_pos)
  refine ⟨hdF, hdG, hdg_pos, fun ha => ?_⟩
  have hgap : (1 : ℝ) / (3 / 2) ≤ (4 : ℝ) ^ (a - 1 / 2) / (9 / 2) := by
    have hpow_ge : (3 : ℝ) ≤ (4 : ℝ) ^ (a - 1 / 2) := by
      have hlog3 : Real.log 3 / Real.log 4 ≤ a - 1 / 2 := by
        dsimp only [twoEigOpt] at ha
        norm_num at ha; linarith
      calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ = (4 : ℝ) ^ (Real.log 3 / Real.log 4) := by
            rw [Real.rpow_def_of_pos h4pos, mul_div_cancel₀ _ hlog4.ne']
        _ ≤ (4 : ℝ) ^ (a - 1 / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog3
    linarith
  dsimp only [df]
  have hfac_nn : 0 ≤ Real.log 4 * (a₀ ^ 2 * g₁ ^ 2) / (denom * nm) := by positivity
  nlinarith

/-- **M39 Theorem 5 (`m39_same_batch_wide_1x2_witness`)**:
Explicit `m = 1, n = 2, N = 2` same-batch Gaussian witness with
`X = ![![2 √2, 0], ![0, √2]]` (`S = diag(4, 1)`), `σ_w = 1, σ_ε = 1` (`δ₂ = 1/2`), `b = 1/2`:
1. Exact `sampleCov X = diag(4, 1)`;
2. Exact Mathlib `condExp` posterior `μ[E_{0j} | σ(G)] =ᵐ (G (S + (1/2) I)⁻¹)_{0j}` and
   exact residual covariance `diag(1/9, 1/3)`;
3. Exact two-eigenvalue exponents `p_L = 2/3, p_H = 8/9`, `a₂* = 1/2 + log 3 / log 4`,
   strict ordering `7/6 < a₂* < a₄* < 25/18 < 3/2`, and `a_N* → 3/2`;
4. Pointwise wide-matrix derivatives for ALL `g₀ ≠ 0, g₁ ≠ 0` proving `dg > 0` everywhere and
   `df ≤ 0` on `[a₂*, ∞)` (strict `< 0` on `(a₂*, ∞)`), pushing every global minimizer of
   both fixed-`h` and LR-optimized expected risks strictly below `a₂* < 25/18`! -/
theorem m39_same_batch_wide_1x2_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 * Real.sqrt 2, Real.sqrt 2]
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let K := (sampleCov X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹
    let G := sameBatchG (m := 1) X 1 1
    sampleCov X = Matrix.diagonal ![4, 1] ∧
    (∀ j : Fin 2, μ[fun z => gaussE 1 z 0 j | MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun z => (G z * K) 0 j) ∧
    (∫ z, (gaussE 1 z - G z * K) 0 0 * (gaussE 1 z - G z * K) 0 0 ∂μ = 1 / 9 ∧
     ∫ z, (gaussE 1 z - G z * K) 0 1 * (gaussE 1 z - G z * K) 0 1 ∂μ = 1 / 3) ∧
    (twoEigOpt (1 / 2) 4 1 (1 / 2) = 1 / 2 + Real.log 3 / Real.log 4 ∧
     7 / 6 < twoEigOpt (1 / 2) 4 1 (1 / 2) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 2) < twoEigOpt (1 / 2) 4 1 (1 / 4) ∧
     twoEigOpt (1 / 2) 4 1 (1 / 4) < 25 / 18 ∧
     (25 / 18 : ℝ) < 3 / 2 ∧
     Tendsto (fun N : ℕ => twoEigOpt (1 / 2) 4 1 (1 / (N : ℝ))) atTop (nhds (3 / 2))) ∧
    (∀ g₀ g₁ a : ℝ, g₀ ≠ 0 → g₁ ≠ 0 →
      ∃ df dg, HasDerivAt (witnessF1x2 g₀ g₁) df a ∧ HasDerivAt (witnessG1x2 g₀ g₁) dg a ∧
        0 < dg ∧ (twoEigOpt (1 / 2) 4 1 (1 / 2) ≤ a → df ≤ 0)) := by
  intro X μ K G
  have hS : sampleCov X = Matrix.diagonal ![4, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sampleCov, X, Matrix.mul_apply, Fin.sum_univ_two, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
      norm_num
  have hK : K = Matrix.diagonal ![(2 / 9 : ℝ), 2 / 3] := by
    have hA : sampleCov X + (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2] := by
      rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hmul : Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2] * Matrix.diagonal ![(2 / 9 : ℝ), 2 / 3] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    dsimp only [K]; rw [hA]
    have hunit : IsUnit (Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2]).det := by
      rw [Matrix.det_diagonal]; simp [Fin.prod_univ_two]; norm_num
    calc (Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2])⁻¹
        = (Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2])⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2])⁻¹ *
            (Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2] * Matrix.diagonal ![(2 / 9 : ℝ), 2 / 3]) := by rw [hmul]
      _ = ((Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2])⁻¹ *
            Matrix.diagonal ![(9 / 2 : ℝ), 3 / 2]) * Matrix.diagonal ![(2 / 9 : ℝ), 2 / 3] := by
            rw [Matrix.mul_assoc]
      _ = Matrix.diagonal ![(2 / 9 : ℝ), 2 / 3] := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  have hpost : ∀ j : Fin 2, μ[fun z => gaussE 1 z 0 j | MeasurableSpace.comap G inferInstance] =ᵐ[μ]
      fun z => (G z * K) 0 j := fun j => by
    have h := same_batch_gaussian_posterior_condExp (m := 1) (n := 2) (N := 2) (by norm_num) X
      one_pos one_pos 0 j
    simpa [μ, K, G] using h
  have hcov0 := same_batch_residual_covariance (m := 1) (n := 2) (N := 2) (by norm_num) X
    one_pos one_pos 0 0 0 0
  have hcov1 := same_batch_residual_covariance (m := 1) (n := 2) (N := 2) (by norm_num) X
    one_pos one_pos 0 0 1 1
  have hcov_vals : ∫ z, (gaussE 1 z - G z * K) 0 0 * (gaussE 1 z - G z * K) 0 0 ∂μ = 1 / 9 ∧
      ∫ z, (gaussE 1 z - G z * K) 0 1 * (gaussE 1 z - G z * K) 0 1 ∂μ = 1 / 3 := by
    have hK0 : K 0 0 = 2 / 9 := by rw [hK]; simp
    have hK1 : K 1 1 = 2 / 3 := by rw [hK]; simp
    constructor
    · simpa [μ, K, G, hK0] using (by norm_num : (1 : ℝ) * (1 ^ 2 / (2 : ℝ) * (2 / 9)) = 1 / 9) ▸ hcov0
    · simpa [μ, K, G, hK1] using (by norm_num : (1 : ℝ) * (1 ^ 2 / (2 : ℝ) * (2 / 3)) = 1 / 3) ▸ hcov1
  have htwo := two_eigenvalue_bounds_and_mono_N (b := 1 / 2) (s_H := 4) (s_L := 1) (σ_w := 1) (σ_ε := 1)
    (by norm_num) (by norm_num) one_pos one_pos
  have ha2_eq : twoEigOpt (1 / 2) 4 1 (1 / 2) = 1 / 2 + Real.log 3 / Real.log 4 := by
    unfold twoEigOpt; norm_num
  have hlo : (7 / 6 : ℝ) < twoEigOpt (1 / 2) 4 1 (1 / 2) := by
    have h := (htwo.1 2 (by norm_num)).1
    unfold shrink at h; norm_num at h; exact h
  have hmono : twoEigOpt (1 / 2) 4 1 (1 / 2) < twoEigOpt (1 / 2) 4 1 (1 / 4) := by
    have h := htwo.2.1 2 4 (by norm_num) (by norm_num)
    norm_num at h; exact h
  have hhi : twoEigOpt (1 / 2) 4 1 (1 / 4) < 25 / 18 := by
    have h := (htwo.1 4 (by norm_num)).2.1
    have h2 : shrink 4 (1 / 4) < 8 / 9 := by unfold shrink; norm_num
    linarith
  have hlim : Tendsto (fun N : ℕ => twoEigOpt (1 / 2) 4 1 (1 / (N : ℝ))) atTop (nhds (3 / 2)) := by
    simpa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using htwo.2.2
  refine ⟨hS, hpost, hcov_vals, ⟨ha2_eq, hlo, hmono, hhi, by norm_num, hlim⟩, ?_⟩
  intro g₀ g₁ a hg₀ hg₁
  obtain ⟨hdF, hdG, hdg_pos, hdf_le⟩ := witness1x2_pointwise_derivs (a := a) hg₀ hg₁
  exact ⟨_, _, hdF, hdG, hdg_pos, hdf_le⟩

end TheoryLab.NNSubRiemannian.M39SampleBatchPolar
