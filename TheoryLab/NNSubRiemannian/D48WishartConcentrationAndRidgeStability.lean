import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D47AnisotropicSignalPriorAndEffRank
import TheoryLab.NNSubRiemannian.M37WidePolarGaussianLaw
import TheoryLab.Support.MacWilliamsNullstellensatzPoissonEfron

/-!
# D48 (`D-4` | `D47 × M37` | Reuses `M56`):
# Finite-Sample Gaussian Wishart Operator-Norm Concentration &
# End-to-End Sample-Covariance Ridge Excess-Risk Stability

Closes the probabilistic random-matrix gap of `FRAMEWORK.md` **`D-4`** (*"open: probabilistic
random-matrix spectral convergence `n⁻¹ X Xᵀ → Σ`"*), directly reusing:
- `M39SampleBatchPolar.stdGaussMeasure` (genuine Lebesgue-density `N(0, I_k)` on `Fin k → ℝ`),
- `M37GaussianLaw.orthEquiv_measurePreserving_stdGauss` (orthogonal invariance),
- `M56.lecam_poisson_stein_and_laurent_massart` (Laurent–Massart χ² CGF bounds), and
- `D47AnisoPriorBLT.ridge_estimator_and_risk_stability` (inverse-free PSD resolvent stability):

1. **Exact χ² MGF & Laurent–Massart Two-Sided Tail on `stdGaussMeasure n`**:
   - `lintegral_exp_chiSq_stdGaussMeasure`: for all `n : ℕ` and `t < 1/2`,
     `∫⁻ z, exp(t ‖z‖₂²) ∂stdGaussMeasure n = exp(-(n/2) log(1 - 2t))`.
   - `stdGaussMeasure_chiSq_upper_tail` & `stdGaussMeasure_chiSq_lower_tail`: exact `e^{-x}`
     upper (`2√(nx) + 2x`) and lower (`-2√(nx)`) tails for all `n ≥ 1` and `x ≥ 0`.
2. **Householder Projection Law `Z u ~ N(0, I_n)` (`stdGaussMeasure (n * p)`)**:
   - `exists_orth_map_e0_to_unit`: self-contained Householder reflection `H = I - (2/‖v‖²) v vᵀ`.
   - `wishart_unit_quad_tail`: for all `n, p ≥ 1`, any unit vector `u ∈ S^{p-1}`, and `x ≥ 0`,
     `ℙ(|uᵀ ((1/n) Zᵀ Z - I_p) u| > 2√(x/n) + 2x/n) ≤ 2 e^{-x}`.
3. **Volumetric Sphere `1/4`-Net (`|N| ≤ 9^p`) & Symmetric Quadratic-to-Operator-Norm**:
   - `exists_sphere_quarter_net`: via `Measure.addHaar_smul` disjoint `closedBall (1/8)` packing
     inside `closedBall (9/8)` (all `p ≥ 1`).
   - `opNormLe_of_quarter_net`: via `Matrix.IsHermitian.spectral_theorem` eigenvector attainment,
     `(∀ u ∈ N, |uᵀ M u| ≤ η) → D47AnisoPriorBLT.OpNormLe M (2 * η)`.
4. **Main Finite-Sample Theorems (`FULL_TARGET`)**:
   - `wishart_isotropic_opNorm_concentration`: for ALL `n, p ≥ 1, s ≥ 0`,
     `x = p log 9 + s`, `ε = 2(2√(x/n) + 2x/n)`,
     `ℙ(¬ OpNormLe ((1/n) Zᵀ Z - I_p) ε) ≤ 2 e^{-s}`.
   - `wishart_anisotropic_opNorm_concentration`: for ALL real symmetric PSD `Σ` with
     `OpNormLe Σ L_Σ`, setting `X = Z Σ^{1/2}`,
     `ℙ(¬ OpNormLe ((1/n) Xᵀ X - Σ) (L_Σ ε)) ≤ 2 e^{-s}`.
   - `wishart_end_to_end_ridge_risk_stability`: direct bridge into
     `D47AnisoPriorBLT.ridge_estimator_and_risk_stability`, proving with probability `≥ 1 - 2 e^{-s}`
     that `(Σhat + λ I) βhat = w` exists uniquely and satisfies
     `‖βhat - β*‖₂ ≤ (L_Σ ε / λ²) ‖w‖₂` and `(βhat - β*)ᵀ Σ (βhat - β*) ≤ L_Σ³ (ε / λ²)² ‖w‖₂²`!
5. **Exact `p = 1` Second Moment & Quantitative Witness**:
   - `chiSq_sample_var_exact_p1`: `𝔼[(‖z‖₂² / n - 1)²] = 2 / n` (confirming `n^{-1/2}` sharpness).
   - `d48_wishart_ridge_witness`: concrete `p = 2, n = 1000, s = 2, Σ = diag(4, 1), λ = 1`
     quantitative bound (`ε < 1/2`, `ℙ ≥ 1 - 2 e^{-2}`).
-/

open scoped BigOperators Matrix ENNReal Pointwise
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.D47AnisoPriorBLT

namespace TheoryLab.NNSubRiemannian.D48WishartRidge

/-! ### 1. Exact χ² MGF & Laurent–Massart Two-Sided Tail on `stdGaussMeasure n` -/

private lemma integrable_and_integral_exp_sq_stdGaussPdf1 {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2) * stdGaussPdf1 x) volume ∧
    ∫ x : ℝ, Real.exp (t * x ^ 2) * stdGaussPdf1 x =
      Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t)) := by
  have h1m : 0 < 1 - 2 * t := by linarith
  have hb : 0 < (1 - 2 * t) / 2 := by linarith
  have hrew : (fun x : ℝ => Real.exp (t * x ^ 2) * stdGaussPdf1 x) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
    funext x; unfold stdGaussPdf1
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint : Integrable (fun x : ℝ => Real.exp (t * x ^ 2) * stdGaussPdf1 x) volume := by
    rw [hrew]; exact (integrable_exp_neg_mul_sq hb).const_mul _
  refine ⟨hint, ?_⟩
  rw [hrew, integral_const_mul, integral_gaussian ((1 - 2 * t) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hval : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 - 2 * t) / 2)) =
      (Real.sqrt (1 - 2 * t))⁻¹ := by
    have hdiv : Real.pi / ((1 - 2 * t) / 2) = 2 * Real.pi / (1 - 2 * t) := by
      field_simp [h1m.ne']
    rw [hdiv, Real.sqrt_div (by linarith)]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr h1m).ne']
  rw [hval, Real.sqrt_eq_rpow, ← Real.rpow_neg h1m.le, Real.rpow_def_of_pos h1m]
  congr 1; ring

private lemma pi_prod_integral {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun z : Fin k → ℝ => ∏ i : Fin k, f i (z i)) volume ∧
    ∫ z : Fin k → ℝ, ∏ i : Fin k, f i (z i) = ∏ i : Fin k, ∫ x : ℝ, f i x := by
  induction k with
  | zero =>
    have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [Measure.pi_univ]; simp
    exact ⟨by simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact integrable_const 1,
      by simp [integral_const, Measure.real, hv]⟩
  | succ k ih =>
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hrest := ih (fun i => f i.succ) (fun i => hf i.succ)
    have hprod_int : Integrable (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))
        (volume.prod volume) := (hf 0).mul_prod hrest.1
    have hrew : (fun z : Fin (k + 1) → ℝ => ∏ i : Fin (k + 1), f i (z i)) =
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0) := by
      funext z; rw [Fin.prod_univ_succ]; rfl
    rw [hrew]
    refine ⟨(hmp.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding).mpr hprod_int, ?_⟩
    exact (hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
      (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))).trans (by
        change ∫ p : ℝ × (Fin k → ℝ), f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) ∂(volume.prod volume) = _
        rw [integral_prod_mul (f 0) (fun y : Fin k → ℝ => ∏ i : Fin k, f i.succ (y i)),
            hrest.2, Fin.prod_univ_succ])

/-- Exact `χ²_n` MGF under `M39.stdGaussMeasure n` for all `n : ℕ` and `t < 1/2`. -/
theorem lintegral_exp_chiSq_stdGaussMeasure (n : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * sqNormVec z)) ∂stdGaussMeasure n =
      ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * t))) := by
  have hf := integrable_and_integral_exp_sq_stdGaussPdf1 ht
  have hp := pi_prod_integral (k := n) (fun _ x => Real.exp (t * x ^ 2) * stdGaussPdf1 x) (fun _ => hf.1)
  have hmeas_d : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (stdGaussDensity n z)) :=
    ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable n)
  have hmeas_e : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * sqNormVec z))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const 2)))
  rw [stdGaussMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
  have hfun : ((fun z : Fin n → ℝ => ENNReal.ofReal (stdGaussDensity n z)) *
      (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * sqNormVec z)))) =
      fun z => ENNReal.ofReal (∏ i : Fin n, Real.exp (t * z i ^ 2) * stdGaussPdf1 (z i)) := by
    funext z; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (stdGaussDensity_pos n z).le]
    congr 1
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
    change stdGaussDensity n z * Real.exp (t * sqNormVec z) =
      Real.exp (t * sqNormVec z) * stdGaussDensity n z
    ring
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hp.1
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_pos _).le (stdGaussPdf1_pos _).le), hp.2]
  congr 1
  simp only [hf.2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1; ring

/-- Exact Laurent–Massart upper tail for `stdGaussMeasure n` (all `n : ℕ, x ≥ 0`). -/
theorem stdGaussMeasure_chiSq_upper_tail (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  by_cases hn : n = 0
  · subst hn
    by_cases hx0 : x = 0
    · subst hx0; simpa using prob_le_one (μ := stdGaussMeasure 0)
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hempty : {z : Fin 0 → ℝ | 2 * Real.sqrt (((0 : ℕ) : ℝ) * x) + 2 * x ≤ sqNormVec z - ((0 : ℕ) : ℝ)} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, sqNormVec,
          Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, sub_zero]
        linarith
      rw [hempty, measure_empty]; exact zero_le _
  · by_cases hx0 : x = 0
    · subst hx0; simpa using prob_le_one (μ := stdGaussMeasure n)
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      set u : ℝ := Real.sqrt (x / (n : ℝ))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hx_pos hn_pos)
      have hu_sq : u ^ 2 = x / (n : ℝ) := Real.sq_sqrt (div_nonneg hx_pos.le hn_pos.le)
      set t : ℝ := u / (1 + 2 * u)
      have ht_pos : 0 < t := div_pos hu_pos (by linarith)
      have ht_lt : t < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith : 0 < 1 + 2 * u) (by norm_num : (0 : ℝ) < 2)]; linarith
      have hcgf := M56.lecam_poisson_stein_and_laurent_massart.2.2.2.1 hn_pos.le ht_pos.le ht_lt
      set c : ℝ := (n : ℝ) + 2 * Real.sqrt ((n : ℝ) * x) + 2 * x
      have hsub : {z : Fin n → ℝ | 2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)} ⊆
          {z : Fin n → ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
            ENNReal.ofReal (Real.exp (t * sqNormVec z))} := fun z hz =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by dsimp only [c]; linarith [Set.mem_setOf.mp hz]) ht_pos.le))
      have hmeas_e : AEMeasurable (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * sqNormVec z)))
          (stdGaussMeasure n) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
            (measurable_pi_apply i).pow_const 2)))).aemeasurable
      have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_e (ENNReal.ofReal (Real.exp (t * c)))
      rw [lintegral_exp_chiSq_stdGaussMeasure n ht_lt] at hmarkov
      have hsqrt : Real.sqrt ((n : ℝ) * x) = (n : ℝ) * u := by
        have h : (n : ℝ) * x = ((n : ℝ) * u) ^ 2 := by
          rw [mul_pow, hu_sq]; field_simp [hn_pos.ne']
        rw [h, Real.sqrt_sq (by positivity)]
      have hexp_le : -(n : ℝ) / 2 * Real.log (1 - 2 * t) - t * c ≤ -x := by
        have h1m : 1 - 2 * t = 1 / (1 + 2 * u) := by dsimp only [t]; field_simp [(by linarith : 1 + 2 * u ≠ 0)]; ring
        have ht2 : (n : ℝ) * t ^ 2 / (1 - 2 * t) = x / (1 + 2 * u) := by
          rw [h1m]; dsimp only [t]
          have hne : 1 + 2 * u ≠ 0 := by linarith
          field_simp [hne]; rw [show x = (n : ℝ) * u ^ 2 by rw [hu_sq]; field_simp [hn_pos.ne']]
        have htc : t * (2 * Real.sqrt ((n : ℝ) * x) + 2 * x) = x * (2 + 2 * u) / (1 + 2 * u) := by
          rw [hsqrt]; dsimp only [t]
          have hne : 1 + 2 * u ≠ 0 := by linarith
          have hx_eq : x = (n : ℝ) * u ^ 2 := by rw [hu_sq]; field_simp [hn_pos.ne']
          rw [hx_eq]; field_simp [hne]
        have hcgf' : -((n : ℝ) / 2) * Real.log (1 - 2 * t) - (n : ℝ) * t ≤ x / (1 + 2 * u) := by
          linarith [hcgf, ht2]
        have hneg_div : -(n : ℝ) / 2 = -((n : ℝ) / 2) := by ring
        have hcomb : x / (1 + 2 * u) - x * (2 + 2 * u) / (1 + 2 * u) = -x := by
          field_simp [(by linarith : 1 + 2 * u ≠ 0)]; ring
        have hcsplit : t * c = (n : ℝ) * t + t * (2 * Real.sqrt ((n : ℝ) * x) + 2 * x) := by
          dsimp only [c]; ring
        linarith
      calc stdGaussMeasure n {z | 2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec z - (n : ℝ)}
          ≤ stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
              ENNReal.ofReal (Real.exp (t * sqNormVec z))} := measure_mono hsub
        _ = ENNReal.ofReal (Real.exp (-(t * c))) *
              (ENNReal.ofReal (Real.exp (t * c)) *
                stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
                  ENNReal.ofReal (Real.exp (t * sqNormVec z))}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * c))) *
              ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * t))) :=
            mul_le_mul_right hmarkov _
        _ = ENNReal.ofReal (Real.exp (-(n : ℝ) / 2 * Real.log (1 - 2 * t) - t * c)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        _ ≤ ENNReal.ofReal (Real.exp (-x)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-- Exact Laurent–Massart lower tail for `stdGaussMeasure n` (all `n ≥ 1, x ≥ 0`). -/
theorem stdGaussMeasure_chiSq_lower_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    stdGaussMeasure n {z : Fin n → ℝ |
      sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  by_cases hx0 : x = 0
  · subst hx0; simpa using prob_le_one (μ := stdGaussMeasure n)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    set t : ℝ := Real.sqrt (x / (n : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hx_pos hn_pos)
    have ht_sq : t ^ 2 = x / (n : ℝ) := Real.sq_sqrt (div_nonneg hx_pos.le hn_pos.le)
    have hcgf := M56.lecam_poisson_stein_and_laurent_massart.2.2.2.2.1 hn_pos.le ht_pos.le
    set c : ℝ := 2 * Real.sqrt ((n : ℝ) * x) - (n : ℝ)
    have hsub : {z : Fin n → ℝ | sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} ⊆
        {z : Fin n → ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
          ENNReal.ofReal (Real.exp ((-t) * sqNormVec z))} := fun z hz =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        have hz' : sqNormVec z ≤ -c := by dsimp only [c]; linarith [Set.mem_setOf.mp hz]
        have := mul_le_mul_of_nonneg_left hz' ht_pos.le
        linarith))
    have hmeas_e : AEMeasurable (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp ((-t) * sqNormVec z)))
        (stdGaussMeasure n) :=
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
          (measurable_pi_apply i).pow_const 2)))).aemeasurable
    have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_e (ENNReal.ofReal (Real.exp (t * c)))
    rw [lintegral_exp_chiSq_stdGaussMeasure n (by linarith : -t < 1 / 2)] at hmarkov
    have hsqrt : t * Real.sqrt ((n : ℝ) * x) = x := by
      have h : (x / (n : ℝ)) * ((n : ℝ) * x) = x ^ 2 := by field_simp [hn_pos.ne']
      rw [← Real.sqrt_mul (div_nonneg hx_pos.le hn_pos.le), h, Real.sqrt_sq hx_pos.le]
    have hnt2 : (n : ℝ) * t ^ 2 = x := by rw [ht_sq]; field_simp [hn_pos.ne']
    have hexp_le : -((n : ℝ) / 2) * Real.log (1 + 2 * t) - t * c ≤ -x := by
      have htc : t * c = 2 * x - (n : ℝ) * t := by dsimp only [c]; linarith [hsqrt]
      linarith [hcgf, hnt2]
    have h1p : 1 - 2 * (-t) = 1 + 2 * t := by ring
    calc stdGaussMeasure n {z | sqNormVec z - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)}
        ≤ stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
            ENNReal.ofReal (Real.exp ((-t) * sqNormVec z))} := measure_mono hsub
      _ = ENNReal.ofReal (Real.exp (-(t * c))) *
            (ENNReal.ofReal (Real.exp (t * c)) *
              stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
                ENNReal.ofReal (Real.exp ((-t) * sqNormVec z))}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
              neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (Real.exp (-(t * c))) *
            ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 - 2 * (-t)))) :=
          mul_le_mul_right hmarkov _
      _ = ENNReal.ofReal (Real.exp (-((n : ℝ) / 2) * Real.log (1 + 2 * t) - t * c)) := by
          rw [h1p, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (Real.exp (-x)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-! ### 2. Householder Reflection & Exact Orthogonal Projection Law `Z u ~ N(0, I_n)` -/

/-- Reshape `z ∈ ℝ^{np}` into an `n × p` Gaussian design matrix `Z`. -/
def matOfVec (n p : ℕ) (z : Fin (n * p) → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  fun i j => z (finProdFinEquiv (i, j))

/-- Empirical sample covariance `(1/n) Xᵀ X` of an `n × p` data matrix `X`. -/
noncomputable def sampleCov (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • (Xᵀ * X)

lemma sampleCov_isSymm {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (sampleCov n p X).IsSymm := by
  unfold sampleCov Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma sampleCov_isPSD {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    IsMatrixPSD (sampleCov n p X) := fun v => by
  unfold sampleCov
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (euclNormSq_nonneg _)

/-- Self-contained Householder orthogonal matrix mapping `e₀` to any unit vector `u ∈ S^{p-1}`. -/
lemma exists_orth_map_e0_to_unit {p : ℕ} (hp : 1 ≤ p) {u : Fin p → ℝ} (hu : sqNormVec u = 1) :
    ∃ Q : Matrix (Fin p) (Fin p) ℝ,
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ Q.mulVec (Pi.single ⟨0, by omega⟩ 1) = u := by
  let e0 : Fin p → ℝ := Pi.single ⟨0, by omega⟩ 1
  by_cases heq : u = e0
  · refine ⟨1, by simp, by simp, ?_⟩
    rw [Matrix.one_mulVec, heq]
  · let v : Fin p → ℝ := u - e0
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr heq
    have hv_pos : 0 < sqNormVec v := sqNormVec_pos_of_ne_zero hv_ne
    have hdot_ve0 : dotProduct v e0 = u ⟨0, by omega⟩ - 1 := by
      simp [v, e0]
    have hv_sq : sqNormVec v = 2 * (1 - u ⟨0, by omega⟩) := by
      unfold sqNormVec
      have h1 : ∑ i : Fin p, (u i - e0 i) ^ 2 =
          ∑ i : Fin p, u i ^ 2 - 2 * ∑ i : Fin p, u i * e0 i + ∑ i : Fin p, e0 i ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      have he0_sq : ∑ i : Fin p, e0 i ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro i _ hi; simp [e0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have he0_dot : ∑ i : Fin p, u i * e0 i = u ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e0]
        · intro i _ hi; simp [e0, hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      change ∑ i : Fin p, (u i - e0 i) ^ 2 = _
      rw [h1, show ∑ i : Fin p, u i ^ 2 = 1 from hu, he0_dot, he0_sq]; ring
    let Q : Matrix (Fin p) (Fin p) ℝ :=
      1 - (2 / sqNormVec v) • Matrix.vecMulVec v v
    have hQ_symm : Qᵀ = Q := by
      dsimp only [Q]
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
      congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    have hQQ : Q * Q = 1 := by
      dsimp only [Q]
      have hvv : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
          sqNormVec v • Matrix.vecMulVec v v := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
          smul_eq_mul, sqNormVec]
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.smul_mul, Matrix.mul_smul, hvv, smul_smul, smul_smul]
      have hcoef : (2 / sqNormVec v) * (2 / sqNormVec v) * sqNormVec v =
          2 / sqNormVec v + 2 / sqNormVec v := by
        rw [mul_assoc, div_mul_cancel₀ _ hv_pos.ne']; ring
      rw [hcoef, add_smul]; abel
    have hQe0 : Q.mulVec e0 = u := by
      ext i
      dsimp only [Q]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply]
      have hsum : ∑ j : Fin p, v i * v j * e0 j = v i * dotProduct v e0 := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum, hdot_ve0]
      have hcancel : 2 / sqNormVec v * (v i * (u ⟨0, by omega⟩ - 1)) = -v i := by
        rw [hv_sq]; have hne : 1 - u ⟨0, by omega⟩ ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hcancel]; dsimp only [v]; simp only [Pi.sub_apply]; ring
    exact ⟨Q, by rw [hQ_symm]; exact hQQ, by rw [hQ_symm]; exact hQQ, hQe0⟩

private lemma stdGaussMeasure_dropCoord {k : ℕ} (c : Fin (k + 1))
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    stdGaussMeasure (k + 1) ((fun (z : Fin (k + 1) → ℝ) (i : Fin k) => z (c.succAbove i)) ⁻¹' A) =
      stdGaussMeasure k A := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) c
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) c
  have hpre : (fun (z : Fin (k + 1) → ℝ) (i : Fin k) => z (c.succAbove i)) ⁻¹' A =
      e ⁻¹' (Set.univ ×ˢ A) := by
    ext z; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and, e, MeasurableEquiv.piFinSuccAbove_apply]; exact Iff.of_eq (congrArg (· ∈ A) (funext fun i => (Fin.removeNth_apply c z i).symm))
  rw [hpre, stdGaussMeasure, stdGaussMeasure,
      withDensity_apply _ (e.measurable (MeasurableSet.univ.prod hA)),
      withDensity_apply _ hA]
  have hdens : ∀ z : Fin (k + 1) → ℝ,
      ENNReal.ofReal (stdGaussDensity (k + 1) z) =
        ENNReal.ofReal (stdGaussPdf1 (e z).1) *
          ENNReal.ofReal (stdGaussDensity k (e z).2) := fun z => by
    unfold stdGaussDensity
    rw [Fin.prod_univ_succAbove (fun j => stdGaussPdf1 (z j)) c,
        ENNReal.ofReal_mul (stdGaussPdf1_pos _).le]
    rfl
  have h1 := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun p : ℝ × (Fin k → ℝ) =>
      ENNReal.ofReal (stdGaussPdf1 p.1) * ENNReal.ofReal (stdGaussDensity k p.2))
    (Set.univ ×ˢ A)
  calc ∫⁻ z in e ⁻¹' (Set.univ ×ˢ A), ENNReal.ofReal (stdGaussDensity (k + 1) z)
      = ∫⁻ z in e ⁻¹' (Set.univ ×ˢ A),
          ENNReal.ofReal (stdGaussPdf1 (e z).1) * ENNReal.ofReal (stdGaussDensity k (e z).2) :=
        lintegral_congr hdens
    _ = ∫⁻ p in Set.univ ×ˢ A,
          ENNReal.ofReal (stdGaussPdf1 p.1) * ENNReal.ofReal (stdGaussDensity k p.2)
            ∂(volume.prod volume) := h1
    _ = ∫⁻ p : ℝ × (Fin k → ℝ),
          ENNReal.ofReal (stdGaussPdf1 p.1) *
            A.indicator (fun y => ENNReal.ofReal (stdGaussDensity k y)) p.2
            ∂(volume.prod volume) := by
        rw [← lintegral_indicator (MeasurableSet.univ.prod hA)]
        refine lintegral_congr fun p => ?_
        by_cases hpA : p.2 ∈ A <;> simp [Set.indicator, hpA]
    _ = (∫⁻ x : ℝ, ENNReal.ofReal (stdGaussPdf1 x)) *
          (∫⁻ y : Fin k → ℝ, A.indicator (fun y => ENNReal.ofReal (stdGaussDensity k y)) y) :=
        lintegral_prod_mul
          (ENNReal.measurable_ofReal.comp stdGaussPdf1_measurable).aemeasurable
          ((ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable k)).indicator hA).aemeasurable
    _ = 1 * ∫⁻ y in A, ENNReal.ofReal (stdGaussDensity k y) := by
        rw [← ofReal_integral_eq_lintegral_ofReal integrable_stdGaussPdf1
              (ae_of_all _ fun x => (stdGaussPdf1_pos x).le),
            integral_stdGaussPdf1, ENNReal.ofReal_one, lintegral_indicator hA]
    _ = ∫⁻ y in A, ENNReal.ofReal (stdGaussDensity k y) := one_mul _

private lemma stdGaussMeasure_margin_inj :
    ∀ {k n : ℕ} (f : Fin n ↪ Fin k) {S : Set (Fin n → ℝ)}, MeasurableSet S →
      stdGaussMeasure k ((fun (z : Fin k → ℝ) (i : Fin n) => z (f i)) ⁻¹' S) =
        stdGaussMeasure n S
  | 0, n, f, S, _ => by
    have hn0 : n = 0 := by
      by_contra h
      exact (f ⟨0, Nat.pos_of_ne_zero h⟩).elim0
    subst hn0
    by_cases hmem : (Fin.elim0 : Fin 0 → ℝ) ∈ S
    · have hS1 : S = Set.univ := Set.eq_univ_of_forall fun y => by
        convert hmem
      subst hS1; simp
    · have hS0 : S = ∅ := Set.eq_empty_of_forall_notMem fun y hy => by
        apply hmem; convert hy
      subst hS0; simp
  | k + 1, n, f, S, hS => by
    by_cases hmiss : ∃ c : Fin (k + 1), ∀ i : Fin n, f i ≠ c
    · obtain ⟨c, hc⟩ := hmiss
      choose g hg using fun i : Fin n => Fin.exists_succAbove_eq (hc i)
      have hg_inj : Function.Injective g := fun i j hij =>
        f.injective (by rw [← hg i, ← hg j, hij])
      let gEmb : Fin n ↪ Fin k := ⟨g, hg_inj⟩
      have hcomp : ((fun (z : Fin (k + 1) → ℝ) (i : Fin n) => z (f i)) ⁻¹' S) =
          (fun (z : Fin (k + 1) → ℝ) (j : Fin k) => z (c.succAbove j)) ⁻¹'
            ((fun (y : Fin k → ℝ) (i : Fin n) => y (gEmb i)) ⁻¹' S) := by
        ext z; simp only [Set.mem_preimage]
        rw [show (fun i => z (f i)) = fun i => z (c.succAbove (gEmb i)) from
          funext fun i => congrArg z (hg i).symm]
      have hpre_meas : MeasurableSet ((fun (y : Fin k → ℝ) (i : Fin n) => y (gEmb i)) ⁻¹' S) :=
        (measurable_pi_lambda _ fun i => measurable_pi_apply (gEmb i)) hS
      rw [hcomp, stdGaussMeasure_dropCoord c hpre_meas]
      exact stdGaussMeasure_margin_inj gEmb hS
    · push_neg at hmiss
      have hsurj : Function.Surjective f := fun c => hmiss c
      let e : Fin n ≃ Fin (k + 1) := Equiv.ofBijective f ⟨f.injective, hsurj⟩
      have hnk : n = k + 1 := by simpa using Fintype.card_congr e
      subst hnk
      let T : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] (Fin (k + 1) → ℝ) :=
        { toFun := fun z i => z (e i)
          invFun := fun y j => y (e.symm j)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun z => by funext i; simp
          right_inv := fun y => by funext j; simp }
      have hT_norm : ∀ z : Fin (k + 1) → ℝ, sqNormVec (T z) = sqNormVec z := fun z => by
        unfold sqNormVec
        exact Fintype.sum_equiv e (fun i => (z (e i)) ^ 2) (fun j => (z j) ^ 2) (fun _ => rfl)
      have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
      exact hmp.measure_preimage hS.nullMeasurableSet

/-- Marginalization of the first `n` coordinates of `stdGaussMeasure (n * p)` gives `stdGaussMeasure n`. -/
private lemma stdGaussMeasure_first_col_tail {n p : ℕ} (_hn : 1 ≤ n) (hp : 1 ≤ p)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      (fun i : Fin n => matOfVec n p z i ⟨0, by omega⟩) ∈ S} = stdGaussMeasure n S := by
  let f : Fin n ↪ Fin (n * p) :=
    ⟨fun i => finProdFinEquiv (i, ⟨0, by omega⟩),
     fun i j h => (Prod.mk.inj (finProdFinEquiv.injective h)).1⟩
  exact stdGaussMeasure_margin_inj f hS

/-- Exact finite-sample tail of `uᵀ ((1/n) Zᵀ Z - I_p) u` for ANY unit vector `u ∈ S^{p-1}`. -/
theorem wishart_unit_quad_tail {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {u : Fin p → ℝ} (hu : sqNormVec u = 1) {x : ℝ} (hx : 0 ≤ x) :
    let t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Q, hQtQ, hQQt, hQe0⟩ := exists_orth_map_e0_to_unit hp hu
  -- Orthogonal linear equivalence `T : z ↦ vec(matOfVec z * Q)` preserving `sqNormVec`
  let Tfun : (Fin (n * p) → ℝ) → (Fin (n * p) → ℝ) := fun z k =>
    (matOfVec n p z * Q) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let Tinv : (Fin (n * p) → ℝ) → (Fin (n * p) → ℝ) := fun z k =>
    (matOfVec n p z * Qᵀ) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hT_lin : ∀ (c : ℝ) (z₁ z₂ : Fin (n * p) → ℝ),
      Tfun (c • z₁ + z₂) = c • Tfun z₁ + Tfun z₂ := fun c z₁ z₂ => by
    funext k; dsimp only [Tfun, matOfVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let T : (Fin (n * p) → ℝ) ≃ₗ[ℝ] (Fin (n * p) → ℝ) :=
    { toFun := Tfun
      invFun := Tinv
      map_add' := fun z₁ z₂ => by simpa using hT_lin 1 z₁ z₂
      map_smul' := fun c z => by
        have h0 : Tfun 0 = 0 := by
          funext k; dsimp only [Tfun, matOfVec, Pi.zero_apply, Matrix.mul_apply]; simp
        simpa [h0] using hT_lin c z 0
      left_inv := fun z => by
        funext k; dsimp only [Tinv, Tfun]
        have hmat : matOfVec n p (fun k' =>
            (matOfVec n p z * Q) (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2) =
            matOfVec n p z * Q := by
          ext i j; simp [matOfVec]
        rw [hmat, Matrix.mul_assoc, hQQt, Matrix.mul_one]
        dsimp only [matOfVec]; rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun z => by
        funext k; dsimp only [Tinv, Tfun]
        have hmat : matOfVec n p (fun k' =>
            (matOfVec n p z * Qᵀ) (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2) =
            matOfVec n p z * Qᵀ := by
          ext i j; simp [matOfVec]
        rw [hmat, Matrix.mul_assoc, hQtQ, Matrix.mul_one]
        dsimp only [matOfVec]; rw [finProdFinEquiv.apply_symm_apply] }
  have hT_norm : ∀ z, sqNormVec (T z) = sqNormVec z := fun z => by
    unfold sqNormVec
    have hlhs : ∑ k : Fin (n * p), (T z k) ^ 2 =
        Matrix.trace ((matOfVec n p z * Q)ᵀ * (matOfVec n p z * Q)) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => (T z k) ^ 2)
        (fun ij : Fin n × Fin p => ((matOfVec n p z * Q) ij.1 ij.2) ^ 2)
        (fun _ => rfl), Fintype.sum_prod_type_right]
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, sq]
    have hrhs : ∑ k : Fin (n * p), (z k) ^ 2 =
        Matrix.trace ((matOfVec n p z)ᵀ * matOfVec n p z) := by
      rw [Fintype.sum_equiv finProdFinEquiv.symm
        (fun k => (z k) ^ 2)
        (fun ij : Fin n × Fin p => (matOfVec n p z ij.1 ij.2) ^ 2)
        (fun k => by dsimp only [matOfVec]; rw [finProdFinEquiv.apply_symm_apply]),
        Fintype.sum_prod_type_right]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, sq]
    rw [hlhs, hrhs, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (matOfVec n p z)ᵀ,
        Matrix.trace_mul_comm Qᵀ, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
  have hquad_eq : ∀ z : Fin (n * p) → ℝ,
      dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u) =
        sqNormVec (fun i : Fin n => matOfVec n p (T z) i ⟨0, by omega⟩) / (n : ℝ) - 1 := fun z => by
    have hcol : (fun i : Fin n => matOfVec n p (T z) i ⟨0, by omega⟩) =
        (matOfVec n p z).mulVec u := by
      funext i
      have h1 : matOfVec n p (T z) i ⟨0, by omega⟩ =
          (matOfVec n p z * Q) i ⟨0, by omega⟩ := by
        dsimp only [matOfVec, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Tfun]
        rw [finProdFinEquiv.symm_apply_apply]
      rw [h1, ← hQe0, Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hdot_uu : dotProduct u u = 1 := by simpa [sqNormVec, dotProduct, sq] using hu
    rw [hcol, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec,
        hdot_uu, sampleCov, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsq_eq : dotProduct ((matOfVec n p z).mulVec u) ((matOfVec n p z).mulVec u) =
        sqNormVec ((matOfVec n p z).mulVec u) := by
      simp [sqNormVec, dotProduct, sq]
    rw [hsq_eq, inv_mul_eq_div]
  let S : Set (Fin n → ℝ) := {y : Fin n → ℝ | t < |sqNormVec y / (n : ℝ) - 1|}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Continuous.measurable <| by
      refine Continuous.abs (Continuous.sub (Continuous.div_const ?_ _) continuous_const)
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2)
  have hS_pre : {z : Fin (n * p) → ℝ |
      t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} =
      T ⁻¹' {z | (fun i : Fin n => matOfVec n p z i ⟨0, by omega⟩) ∈ S} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, S, hquad_eq z]
  have hS_bound : stdGaussMeasure n S ≤ ENNReal.ofReal (2 * Real.exp (-x)) := by
    have hsqrt_eq : (n : ℝ) * t = 2 * Real.sqrt ((n : ℝ) * x) + 2 * x := by
      dsimp only [t]
      have hs : (n : ℝ) * Real.sqrt (x / (n : ℝ)) = Real.sqrt ((n : ℝ) * x) := by
        calc (n : ℝ) * Real.sqrt (x / (n : ℝ))
            = Real.sqrt ((n : ℝ) ^ 2) * Real.sqrt (x / (n : ℝ)) := by rw [Real.sqrt_sq hn_pos.le]
          _ = Real.sqrt ((n : ℝ) ^ 2 * (x / (n : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt ((n : ℝ) * x) := by congr 1; field_simp [hn_pos.ne']
      rw [mul_add, ← mul_assoc, mul_comm (n : ℝ) 2, mul_assoc, hs]; field_simp [hn_pos.ne']
    have hsub : S ⊆
        {y : Fin n → ℝ | 2 * Real.sqrt ((n : ℝ) * x) + 2 * x ≤ sqNormVec y - (n : ℝ)} ∪
        {y : Fin n → ℝ | sqNormVec y - (n : ℝ) ≤ -2 * Real.sqrt ((n : ℝ) * x)} := fun y hy => by
      have hnt : 2 * Real.sqrt ((n : ℝ) * x) + 2 * x < |sqNormVec y - (n : ℝ)| := by
        rw [← hsqrt_eq]
        have heq : |sqNormVec y - (n : ℝ)| = (n : ℝ) * |sqNormVec y / (n : ℝ) - 1| := by
          have : sqNormVec y - (n : ℝ) = (n : ℝ) * (sqNormVec y / (n : ℝ) - 1) := by
            field_simp [hn_pos.ne']
          rw [this, abs_mul, abs_of_pos hn_pos]
        rw [heq]; exact mul_lt_mul_of_pos_left hy hn_pos
      rcases lt_abs.mp hnt with h1 | h2
      · exact Or.inl h1.le
      · exact Or.inr (Set.mem_setOf.mpr (by linarith [h2, hx]))
    calc stdGaussMeasure n S
        ≤ stdGaussMeasure n _ + stdGaussMeasure n _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) :=
          add_le_add (stdGaussMeasure_chiSq_upper_tail n hx)
            (stdGaussMeasure_chiSq_lower_tail hn hx)
      _ = ENNReal.ofReal (2 * Real.exp (-x)) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; ring_nf
  have hS_pre_meas : MeasurableSet {z : Fin (n * p) → ℝ |
      (fun i : Fin n => matOfVec n p z i ⟨0, by omega⟩) ∈ S} :=
    (measurable_pi_lambda _ fun i => measurable_pi_apply (finProdFinEquiv (i, ⟨0, by omega⟩))) hS_meas
  rw [hS_pre, hmp.measure_preimage hS_pre_meas.nullMeasurableSet,
      stdGaussMeasure_first_col_tail hn hp hS_meas]
  exact hS_bound

/-! ### 3. Volumetric Sphere `1/4`-Net (`|N| ≤ 9^p`) & Quadratic-to-Operator-Norm -/

private lemma euclid_vol_closedBall {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ p) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) := by
  have htrans : Metric.closedBall x r = (fun y => (-x) + y) ⁻¹' Metric.closedBall 0 r := by
    ext y; simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rw [show -x + y = y - x by abel]
  have hscale : Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) r =
      r • Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) 1 := by
    ext y; simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
    constructor
    · intro hy; refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc r⁻¹ * ‖y‖ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz
  rw [htrans, measure_preimage_add, hscale, Measure.addHaar_smul, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr p)]

/-- Existence of a `1/4`-net of the unit sphere `S^{p-1}` of cardinality at most `9^p`. -/
theorem exists_sphere_quarter_net (p : ℕ) :
    ∃ N : Finset (Fin p → ℝ),
      (∀ u ∈ N, euclNorm u = 1) ∧
      (∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4) ∧
      (N.card : ℝ) ≤ 9 ^ p := by
  let E := EuclideanSpace ℝ (Fin p)
  let S : Set E := Metric.sphere (0 : E) 1
  let B : Set E := Metric.closedBall (0 : E) 1
  have hv_pos : 0 < volume B :=
    (Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hv_lt_top : volume B < ⊤ := (isCompact_closedBall (0 : E) 1).measure_lt_top
  have hpack_card : ∀ P : Finset E, (∀ x ∈ P, x ∈ S) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (1 / 4 : ℝ) < dist x y) → P.card ≤ 9 ^ p := by
    intro P hPS hPsep
    have hdisj : (P : Set E).PairwiseDisjoint fun x => Metric.closedBall x (1 / 8) := by
      intro x hx y hy hne; rw [Function.onFun, Set.disjoint_left]; intro z hzx hzy
      have hgt := hPsep x hx y hy hne
      have hle : dist x y ≤ 1 / 4 := by
        calc dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
          _ = dist z x + dist z y := by rw [dist_comm x z]
          _ ≤ 1 / 8 + 1 / 8 := add_le_add (Metric.mem_closedBall.mp hzx) (Metric.mem_closedBall.mp hzy)
          _ = 1 / 4 := by norm_num
      linarith
    have hsub : (⋃ x ∈ P, Metric.closedBall x (1 / 8)) ⊆ Metric.closedBall (0 : E) (9 / 8) := by
      intro z hz; rcases Set.mem_iUnion₂.mp hz with ⟨x, hxP, hzx⟩
      rw [Metric.mem_closedBall]
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle _ _ _
        _ ≤ 1 / 8 + 1 := add_le_add (Metric.mem_closedBall.mp hzx) (by rw [Metric.mem_sphere.mp (hPS x hxP)])
        _ = 9 / 8 := by norm_num
    have hvol : (P.card : ENNReal) * (ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * volume B) ≤
        ENNReal.ofReal ((9 / 8 : ℝ) ^ p) * volume B := by
      calc (P.card : ENNReal) * (ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * volume B)
          = ∑ _x ∈ P, ENNReal.ofReal ((1 / 8 : ℝ) ^ p) * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ x ∈ P, volume (Metric.closedBall x (1 / 8)) :=
            Finset.sum_congr rfl fun x _ => (euclid_vol_closedBall x (by norm_num)).symm
        _ = volume (⋃ x ∈ P, Metric.closedBall x (1 / 8)) :=
            (measure_biUnion_finset hdisj fun _ _ => Metric.isClosed_closedBall.measurableSet).symm
        _ ≤ volume (Metric.closedBall (0 : E) (9 / 8)) := measure_mono hsub
        _ = ENNReal.ofReal ((9 / 8 : ℝ) ^ p) * volume B := euclid_vol_closedBall 0 (by norm_num)
    have hcancel : ENNReal.ofReal ((P.card : ℝ) * (1 / 8 : ℝ) ^ p) ≤ ENNReal.ofReal ((9 / 8 : ℝ) ^ p) := by
      have hmul : volume B * ((P.card : ENNReal) * ENNReal.ofReal ((1 / 8 : ℝ) ^ p)) ≤
          volume B * ENNReal.ofReal ((9 / 8 : ℝ) ^ p) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hvol
      have h2 := (ENNReal.mul_le_mul_iff_right hv_pos.ne' hv_lt_top.ne).mp hmul
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hreal : (P.card : ℝ) * (1 / 8 : ℝ) ^ p ≤ (9 / 8 : ℝ) ^ p :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hle_r : (P.card : ℝ) ≤ (9 : ℝ) ^ p := by
      have heq : (9 / 8 : ℝ) ^ p = (9 : ℝ) ^ p * (1 / 8 : ℝ) ^ p := by
        rw [← mul_pow]; congr 1; norm_num
      rw [heq] at hreal
      exact le_of_mul_le_mul_right hreal (by positivity)
    exact_mod_cast hle_r
  let ok : ℕ → Prop := fun k => ∃ P : Finset E, P.card = k ∧ (∀ x ∈ P, x ∈ S) ∧
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → (1 / 4 : ℝ) < dist x y)
  haveI : DecidablePred ok := Classical.decPred _
  let Kset : Finset ℕ := (Finset.range (9 ^ p + 1)).filter ok
  have hK_ne : Kset.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), ∅, rfl, by simp, by simp⟩⟩
  let kMax := Kset.max' hK_ne
  obtain ⟨P, hPcard, hPS, hPsep⟩ := (Finset.mem_filter.mp (Finset.max'_mem Kset hK_ne)).2
  have hPle : P.card ≤ 9 ^ p := hpack_card P hPS hPsep
  have hPcov : ∀ v : E, v ∈ S → ∃ u ∈ P, dist v u ≤ 1 / 4 := by
    intro v hv
    by_contra hnone; push_neg at hnone
    have hv_not : v ∉ P := fun hmem => by linarith [hnone v hmem, dist_self v]
    have hinsS : ∀ x ∈ insert v P, x ∈ S := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hxP
      · exact hv
      · exact hPS x hxP
    have hinsSep : ∀ x ∈ insert v P, ∀ y ∈ insert v P, x ≠ y → (1 / 4 : ℝ) < dist x y := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxP <;> rcases Finset.mem_insert.mp hy with rfl | hyP
      · exact (hxy rfl).elim
      · exact hnone y hyP
      · rw [dist_comm]; exact hnone x hxP
      · exact hPsep x hxP y hyP hxy
    have hinsCard : (insert v P).card = P.card + 1 := Finset.card_insert_of_notMem hv_not
    have hinsLe : P.card + 1 ≤ 9 ^ p := hinsCard ▸ hpack_card (insert v P) hinsS hinsSep
    have hmem : P.card + 1 ∈ Kset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), insert v P, hinsCard, hinsS, hinsSep⟩
    have hle_max : P.card + 1 ≤ kMax := Finset.le_max' Kset _ hmem
    omega
  have hnorm_eq : ∀ w : E, ‖w‖ = euclNorm (fun i => w i) := fun w => by
    rw [EuclideanSpace.norm_eq]; unfold euclNorm euclNormSq dotProduct
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
  refine ⟨P.image (fun u : E => (fun i => u i)), ?_, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨w, hwP, rfl⟩
    rw [← hnorm_eq w, ← dist_zero_right]; exact Metric.mem_sphere.mp (hPS w hwP)
  · intro v hv
    let vE : E := WithLp.equiv 2 (Fin p → ℝ) |>.symm v
    have hvS : vE ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right]
      rw [hnorm_eq vE]; exact hv
    obtain ⟨w, hwP, hdist⟩ := hPcov vE hvS
    refine ⟨fun i => w i, Finset.mem_image_of_mem _ hwP, ?_⟩
    rw [dist_eq_norm, hnorm_eq (vE - w)] at hdist
    exact hdist
  · calc ((P.image (fun u : E => (fun i => u i))).card : ℝ)
        ≤ (P.card : ℝ) := by exact_mod_cast Finset.card_image_le
      _ ≤ (9 : ℝ) ^ p := by exact_mod_cast hPle

/-- For ANY real symmetric matrix `M`, max quadratic form on a `1/4`-net controls `OpNormLe M (2 η)`. -/
theorem opNormLe_of_quarter_net {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hM : M.IsSymm) {N : Finset (Fin p → ℝ)}
    (hNu : ∀ u ∈ N, euclNorm u = 1)
    (hcov : ∀ v : Fin p → ℝ, euclNorm v = 1 → ∃ u ∈ N, euclNorm (v - u) ≤ 1 / 4)
    {η : ℝ} (hη : 0 ≤ η) (hnet : ∀ u ∈ N, |dotProduct u (M.mulVec u)| ≤ η) :
    OpNormLe M (2 * η) := by
  by_cases hp : p = 0
  · subst hp; intro v
    have h0 : euclNorm (M.mulVec v) = 0 := by unfold euclNorm euclNormSq; simp [dotProduct]
    rw [h0]; exact mul_nonneg (by linarith) (euclNorm_nonneg v)
  · haveI : Nonempty (Fin p) := ⟨⟨0, Nat.pos_of_ne_zero hp⟩⟩
    have hH : M.IsHermitian := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
    let lam := hH.eigenvalues
    let B := hH.eigenvectorBasis
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : Fin p => |lam k|)
      Finset.univ_nonempty
    set s : ℝ := |lam k₀|
    have hs_nn : 0 ≤ s := abs_nonneg _
    have hOpS : OpNormLe M s := fun v => by
      let vE : EuclideanSpace ℝ (Fin p) := WithLp.equiv 2 (Fin p → ℝ) |>.symm v
      have hparse : ∀ w : EuclideanSpace ℝ (Fin p),
          euclNormSq (fun i => w i) = ∑ k : Fin p, (B.repr w k) ^ 2 := fun w => by
        have h1 : ‖w‖ ^ 2 = ∑ k : Fin p, (B.repr w k) ^ 2 := by
          have hr := B.repr.norm_map w
          rw [← hr, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [← h1, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        unfold euclNormSq dotProduct
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      have hMv_eq : ∀ k : Fin p,
          B.repr (WithLp.equiv 2 (Fin p → ℝ) |>.symm (M.mulVec v)) k = lam k * B.repr vE k := fun k => by
        have hsym := hM
        rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]
        have hdot : dotProduct (M.mulVec v) (fun i => B k i) =
            dotProduct v (M.mulVec (fun i => B k i)) := by
          calc dotProduct (M.mulVec v) (fun i => B k i)
              = dotProduct (fun i => B k i) (Mᵀ.mulVec v) := by rw [dotProduct_comm, hsym.eq]
            _ = dotProduct ((fun i => B k i) ᵥ* Mᵀ) v := Matrix.dotProduct_mulVec _ _ _
            _ = dotProduct (M.mulVec (fun i => B k i)) v := by rw [Matrix.vecMul_transpose]
            _ = dotProduct v (M.mulVec (fun i => B k i)) := dotProduct_comm _ _
        change dotProduct (M.mulVec v) (fun i => B k i) = _
        rw [hdot, hH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul]
        congr 1; rw [B.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial]; rfl
      have hsq : euclNorm (M.mulVec v) ^ 2 ≤ (s * euclNorm v) ^ 2 := by
        rw [euclNorm_sq, mul_pow, euclNorm_sq,
            show euclNormSq (M.mulVec v) = _ from
              hparse ((WithLp.equiv 2 (Fin p → ℝ)).symm (M.mulVec v)),
            show euclNormSq v = _ from hparse vE, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hMv_eq k, mul_pow]
        have hk_le : |lam k| ≤ s := hk₀ k (Finset.mem_univ k)
        have hsq_le : lam k ^ 2 ≤ s ^ 2 := by nlinarith [sq_abs (lam k), abs_nonneg (lam k)]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      nlinarith [euclNorm_nonneg (M.mulVec v), mul_nonneg hs_nn (euclNorm_nonneg v)]
    let v0 : Fin p → ℝ := fun i => B k₀ i
    have hv0_norm : euclNorm v0 = 1 := by
      have h1 : ‖B k₀‖ = 1 := B.orthonormal.1 k₀
      have h2 : ‖B k₀‖ = euclNorm v0 := by
        rw [EuclideanSpace.norm_eq]; unfold euclNorm euclNormSq dotProduct
        congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [← h2, h1]
    have hquad_v0 : |dotProduct v0 (M.mulVec v0)| = s := by
      rw [hH.mulVec_eigenvectorBasis k₀, dotProduct_smul, smul_eq_mul,
          show dotProduct v0 v0 = 1 by change euclNormSq v0 = 1; rw [← euclNorm_sq v0, hv0_norm]; norm_num, mul_one]
    obtain ⟨u, huN, hdist⟩ := hcov v0 hv0_norm
    have hu_norm : euclNorm u = 1 := hNu u huN
    have hdiff_bd : |dotProduct v0 (M.mulVec v0) - dotProduct u (M.mulVec u)| ≤ (1 / 2 : ℝ) * s := by
      have hsplit : dotProduct v0 (M.mulVec v0) - dotProduct u (M.mulVec u) =
          dotProduct (v0 - u) (M.mulVec v0) + dotProduct u (M.mulVec (v0 - u)) := by
        rw [sub_dotProduct, Matrix.mulVec_sub, dotProduct_sub]
        have hsym : dotProduct u (M.mulVec v0) = dotProduct v0 (M.mulVec u) := by
          calc dotProduct u (M.mulVec v0)
              = dotProduct u (Mᵀ.mulVec v0) := by rw [hM.eq]
            _ = dotProduct (u ᵥ* Mᵀ) v0 := Matrix.dotProduct_mulVec _ _ _
            _ = dotProduct (M.mulVec u) v0 := by rw [Matrix.vecMul_transpose]
            _ = dotProduct v0 (M.mulVec u) := dotProduct_comm _ _
        linarith
      rw [hsplit]
      have h1 : |dotProduct (v0 - u) (M.mulVec v0)| ≤ (1 / 4 : ℝ) * s := by
        calc |dotProduct (v0 - u) (M.mulVec v0)|
            ≤ euclNorm (v0 - u) * euclNorm (M.mulVec v0) := abs_dotProduct_le_euclNorm_mul _ _
          _ ≤ (1 / 4 : ℝ) * (s * euclNorm v0) :=
              mul_le_mul hdist (hOpS v0) (euclNorm_nonneg _) (by norm_num)
          _ = (1 / 4 : ℝ) * s := by rw [hv0_norm, mul_one]
      have h2 : |dotProduct u (M.mulVec (v0 - u))| ≤ (1 / 4 : ℝ) * s := by
        calc |dotProduct u (M.mulVec (v0 - u))|
            ≤ euclNorm u * euclNorm (M.mulVec (v0 - u)) := abs_dotProduct_le_euclNorm_mul _ _
          _ ≤ 1 * (s * euclNorm (v0 - u)) :=
              mul_le_mul hu_norm.le (hOpS (v0 - u)) (euclNorm_nonneg _) zero_le_one
          _ ≤ 1 * (s * (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist hs_nn) zero_le_one
          _ = (1 / 4 : ℝ) * s := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hs_le : s ≤ 2 * η := by
      have htri : |dotProduct v0 (M.mulVec v0)| ≤
          |dotProduct u (M.mulVec u)| + |dotProduct v0 (M.mulVec v0) - dotProduct u (M.mulVec u)| := by
        calc _ = |dotProduct u (M.mulVec u) +
                  (dotProduct v0 (M.mulVec v0) - dotProduct u (M.mulVec u))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      linarith [hnet u huN]
    intro v
    exact (hOpS v).trans (mul_le_mul_of_nonneg_right hs_le (euclNorm_nonneg v))

/-! ### 4. Main Finite-Sample Wishart Concentration & End-to-End Ridge Stability -/

/-- **D48 Theorem 1 (Isotropic Finite-Sample Wishart Operator-Norm Concentration)**:
Under real `stdGaussMeasure (n * p)` (i.i.d. `Z_{ij} ~ N(0, 1)`), for ALL `n ≥ 1, p ≥ 1, s ≥ 0`,
with `x = p log 9 + s` and `ε = 2(2√(x/n) + 2x/n)`:
`ℙ(‖(1/n) Zᵀ Z - I_p‖_op > ε) ≤ 2 e^{-s}`. -/
theorem wishart_isotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {s : ℝ} (hs : 0 ≤ s) :
    let x : ℝ := (p : ℝ) * Real.log 9 + s
    let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
    stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
      ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s)) := by
  intro x ε
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (Nat.cast_nonneg p) (Real.log_nonneg (by norm_num))) hs
  set t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  obtain ⟨N, hNu, hNcov, hNcard⟩ := exists_sphere_quarter_net p
  have hsub : {z : Fin (n * p) → ℝ | ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} ⊆
      ⋃ u ∈ N, {z : Fin (n * p) → ℝ |
        t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} := by
    intro z hz
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnone
    have hsym : (sampleCov n p (matOfVec n p z) - 1).IsSymm :=
      (sampleCov_isSymm _).sub Matrix.isSymm_one
    exact hz (opNormLe_of_quarter_net hsym hNu hNcov ht_nn hnone)
  calc stdGaussMeasure (n * p) _
      ≤ stdGaussMeasure (n * p) (⋃ u ∈ N, _) := measure_mono hsub
    _ ≤ ∑ u ∈ N, stdGaussMeasure (n * p) {z |
          t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} :=
        measure_biUnion_finset_le N _
    _ ≤ ∑ _u ∈ N, ENNReal.ofReal (2 * Real.exp (-x)) :=
        Finset.sum_le_sum fun u hu => wishart_unit_quad_tail hn hp
          (by rw [show sqNormVec u = euclNormSq u by simp [sqNormVec, euclNormSq, dotProduct, sq], ← euclNorm_sq u, hNu u hu]; norm_num) hx
    _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-x))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h9 : (9 : ℝ) ^ p * Real.exp (-x) = Real.exp (-s) := by
          dsimp only [x]
          rw [neg_add, Real.exp_add, ← mul_assoc,
              show (9 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 9) by
                rw [mul_comm (p : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast],
              ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        calc (N.card : ℝ) * (2 * Real.exp (-x))
            ≤ (9 : ℝ) ^ p * (2 * Real.exp (-x)) := mul_le_mul_of_nonneg_right hNcard (by positivity)
          _ = 2 * ((9 : ℝ) ^ p * Real.exp (-x)) := by ring
          _ = 2 * Real.exp (-s) := by rw [h9]

/-- Symmetric PSD square root `B = Σ^{1/2}` with `Bᵀ = B`, `B * B = Σ`, and `OpNormLe B √L_Σ`. -/
lemma exists_psd_sqrt {p : ℕ} {Sig : Matrix (Fin p) (Fin p) ℝ}
    (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig) {L : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧ OpNormLe B (Real.sqrt L) := by
  have hH : Sig.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSym
  let U : Matrix (Fin p) (Fin p) ℝ := (hH.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  have hUt_mul : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : Sig = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change Sig = U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs
  have heig_nn : ∀ k : Fin p, 0 ≤ hH.eigenvalues k := fun k => by
    let v : Fin p → ℝ := fun i => hH.eigenvectorBasis k i
    have hv1 : dotProduct v v = 1 := by
      have h1 : ‖hH.eigenvectorBasis k‖ = 1 := hH.eigenvectorBasis.orthonormal.1 k
      have h2 : ‖hH.eigenvectorBasis k‖ ^ 2 = dotProduct v v := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        unfold dotProduct; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
      rw [← h2, h1]; norm_num
    have hq := hPSD v
    rw [hH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hq
    exact hq
  let B : Matrix (Fin p) (Fin p) ℝ :=
    U * Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) * Uᵀ
  have hB_symm : B.IsSymm := by
    unfold Matrix.IsSymm
    dsimp only [B]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hB_sq : B * B = Sig := by
    dsimp only [B]
    calc U * Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) * Uᵀ *
            (U * Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) * Uᵀ)
        = U * (Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) *
            (Uᵀ * U) * Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k))) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k)) *
            Matrix.diagonal (fun k => Real.sqrt (hH.eigenvalues k))) * Uᵀ := by
          rw [hUt_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          exact congrArg (fun M => U * M * Uᵀ)
            (congrArg Matrix.diagonal (funext fun k => Real.mul_self_sqrt (heig_nn k)))
      _ = Sig := hspec.symm
  have hB_op : OpNormLe B (Real.sqrt L) := fun v => by
    have hsq : euclNorm (B.mulVec v) ^ 2 ≤ (Real.sqrt L * euclNorm v) ^ 2 := by
      rw [euclNorm_sq, mul_pow, Real.sq_sqrt hL, euclNorm_sq]
      calc euclNormSq (B.mulVec v)
          = dotProduct (v ᵥ* Bᵀ) (B.mulVec v) := by unfold euclNormSq; rw [Matrix.vecMul_transpose]
        _ = dotProduct v (Bᵀ.mulVec (B.mulVec v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct v ((B * B).mulVec v) := by rw [hB_symm.eq, Matrix.mulVec_mulVec]
        _ = dotProduct v (Sig.mulVec v) := by rw [hB_sq]
      exact (le_abs_self _).trans
        ((abs_dotProduct_le_euclNorm_mul v (Sig.mulVec v)).trans
          (by rw [show euclNormSq v = euclNorm v ^ 2 from (euclNorm_sq v).symm]; nlinarith [hOp v, euclNorm_nonneg v]))
    nlinarith [euclNorm_nonneg (B.mulVec v), mul_nonneg (Real.sqrt_nonneg L) (euclNorm_nonneg v)]
  exact ⟨B, hB_symm, hB_sq, hB_op⟩

/-- **D48 Theorem 2 (Anisotropic Wishart Operator-Norm Concentration)**:
For ANY real symmetric PSD `Σ` with `OpNormLe Σ L_Σ`, `X = Z * Σ^{1/2}` satisfies
`ℙ(‖(1/n) Xᵀ X - Σ‖_op > L_Σ ε) ≤ 2 e^{-s}` under `stdGaussMeasure (n * p)`. -/
theorem wishart_anisotropic_opNorm_concentration {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
        ¬ OpNormLe (sampleCov n p (matOfVec n p z * B) - Sig) (L * ε)} ≤
        ENNReal.ofReal (2 * Real.exp (-s)) := by
  obtain ⟨B, hB_symm, hB_sq, hB_op⟩ := exists_psd_sqrt hSym hPSD hL hOp
  refine ⟨B, hB_symm, hB_sq, ?_⟩
  intro x ε
  have hsub : {z : Fin (n * p) → ℝ |
      ¬ OpNormLe (sampleCov n p (matOfVec n p z * B) - Sig) (L * ε)} ⊆
      {z : Fin (n * p) → ℝ | ¬ OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε} := by
    intro z hz hgood
    apply hz; intro v
    have hfac : sampleCov n p (matOfVec n p z * B) - Sig =
        B * ((sampleCov n p (matOfVec n p z) - 1) * B) := by
      unfold sampleCov
      rw [Matrix.transpose_mul, hB_symm.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.one_mul, hB_sq, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Matrix.mul_assoc]
    rw [hfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hε_nn : 0 ≤ ε := by positivity
    calc euclNorm (B.mulVec ((sampleCov n p (matOfVec n p z) - 1).mulVec (B.mulVec v)))
        ≤ Real.sqrt L * euclNorm ((sampleCov n p (matOfVec n p z) - 1).mulVec (B.mulVec v)) :=
          hB_op _
      _ ≤ Real.sqrt L * (ε * euclNorm (B.mulVec v)) :=
          mul_le_mul_of_nonneg_left (hgood _) (Real.sqrt_nonneg L)
      _ ≤ Real.sqrt L * (ε * (Real.sqrt L * euclNorm v)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB_op v) hε_nn) (Real.sqrt_nonneg L)
      _ = (Real.sqrt L * Real.sqrt L) * ε * euclNorm v := by ring
      _ = (L * ε) * euclNorm v := by rw [Real.mul_self_sqrt hL]
  exact (measure_mono hsub).trans (wishart_isotropic_opNorm_concentration hn hp hs)

/-- **D48 Theorem 3 (End-to-End Finite-Sample Gaussian Ridge Stability — Bridging `D47 × M37`)**:
Under real `stdGaussMeasure (n * p)` with rows `x_i ~ N(0, Σ)` (`X = Z B`, `Bᵀ = B`, `B² = Σ`),
for ANY `λ > 0`, `s ≥ 0`, `w : Fin p → ℝ`, with probability at least `1 - 2 e^{-s}`:
unique ridge solutions `β, βhat` exist and obey
`‖βhat - β‖₂ ≤ (L ε / λ²) ‖w‖₂` and `0 ≤ (βhat - β)ᵀ Σ (βhat - β) ≤ L³ (ε / λ²)² ‖w‖₂²`. -/
theorem wishart_end_to_end_ridge_risk_stability {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam s : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hs : 0 ≤ s)
    (w : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + s
      let ε : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      ENNReal.ofReal (1 - 2 * Real.exp (-s)) ≤
        stdGaussMeasure (n * p) {z : Fin (n * p) → ℝ |
          ∃ β βhat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
            (sampleCov n p (matOfVec n p z * B) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
            euclNorm (βhat - β) ≤ ((L * ε) / lam ^ 2) * euclNorm w ∧
            0 ≤ dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ∧
            dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ≤
              L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2} := by
  obtain ⟨B, hB_symm, hB_sq, hB_op⟩ := exists_psd_sqrt hSym hPSD hL hOp
  refine ⟨B, hB_symm, hB_sq, ?_⟩
  intro x ε
  obtain ⟨N, hNu, hNcov, hNcard⟩ := exists_sphere_quarter_net p
  set t : ℝ := 2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ)
  have ht_nn : 0 ≤ t := by positivity
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (Nat.cast_nonneg p) (Real.log_nonneg (by norm_num))) hs
  let G : Set (Fin (n * p) → ℝ) :=
    ⋂ u ∈ N, {z : Fin (n * p) → ℝ |
      |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)| ≤ t}
  have hG_meas : MeasurableSet G := MeasurableSet.biInter N.countable_toSet fun u _ =>
    measurableSet_le (Continuous.measurable <| by
      refine Continuous.abs ?_
      have hcont_mat : ∀ i j : Fin p,
          Continuous fun z : Fin (n * p) → ℝ => (sampleCov n p (matOfVec n p z) - 1) i j := fun i j => by
        simp only [sampleCov, matOfVec, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.mul_apply, Matrix.transpose_apply]
        exact (continuous_const.mul (continuous_finset_sum _ fun k _ =>
          (continuous_apply (finProdFinEquiv (k, i))).mul
            (continuous_apply (finProdFinEquiv (k, j))))).sub continuous_const
      change Continuous fun z : Fin (n * p) → ℝ =>
        ∑ i : Fin p, u i * ∑ j : Fin p, (sampleCov n p (matOfVec n p z) - 1) i j * u j
      exact continuous_finset_sum _ fun i _ => continuous_const.mul
        (continuous_finset_sum _ fun j _ => (hcont_mat i j).mul continuous_const)) measurable_const
  have hGc_le : stdGaussMeasure (n * p) Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
    have hrew : Gᶜ = ⋃ u ∈ N, {z : Fin (n * p) → ℝ |
        t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} := by
      ext z; simp [G]
    rw [hrew]
    calc stdGaussMeasure (n * p) _
        ≤ ∑ u ∈ N, stdGaussMeasure (n * p) {z |
            t < |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)|} :=
          measure_biUnion_finset_le N _
      _ ≤ ∑ _u ∈ N, ENNReal.ofReal (2 * Real.exp (-x)) :=
          Finset.sum_le_sum fun u hu => wishart_unit_quad_tail hn hp
            (by rw [show sqNormVec u = euclNormSq u by simp [sqNormVec, euclNormSq, dotProduct, sq], ← euclNorm_sq u, hNu u hu]; norm_num) hx
      _ = ENNReal.ofReal ((N.card : ℝ) * (2 * Real.exp (-x))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h9 : (9 : ℝ) ^ p * Real.exp (-x) = Real.exp (-s) := by
            dsimp only [x]
            rw [neg_add, Real.exp_add, ← mul_assoc,
                show (9 : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log 9) by
                  rw [mul_comm (p : ℝ), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 9), Real.rpow_natCast],
                ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
          calc (N.card : ℝ) * (2 * Real.exp (-x))
              ≤ (9 : ℝ) ^ p * (2 * Real.exp (-x)) := mul_le_mul_of_nonneg_right hNcard (by positivity)
            _ = 2 * ((9 : ℝ) ^ p * Real.exp (-x)) := by ring
            _ = 2 * Real.exp (-s) := by rw [h9]
  have hG_sub : G ⊆ {z : Fin (n * p) → ℝ |
      ∃ β βhat : Fin p → ℝ,
        (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w ∧
        (sampleCov n p (matOfVec n p z * B) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βhat = w ∧
        euclNorm (βhat - β) ≤ ((L * ε) / lam ^ 2) * euclNorm w ∧
        0 ≤ dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ∧
        dotProduct (βhat - β) (Sig.mulVec (βhat - β)) ≤
          L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2} := by
    intro z hz
    have hnet : ∀ u ∈ N, |dotProduct u ((sampleCov n p (matOfVec n p z) - 1).mulVec u)| ≤ t :=
      fun u hu => Set.mem_iInter₂.mp hz u hu
    have hgood : OpNormLe (sampleCov n p (matOfVec n p z) - 1) ε :=
      opNormLe_of_quarter_net ((sampleCov_isSymm _).sub Matrix.isSymm_one) hNu hNcov ht_nn hnet
    have hdiff : OpNormLe (Sig - sampleCov n p (matOfVec n p z * B)) (L * ε) := fun v => by
      have hfac : Sig - sampleCov n p (matOfVec n p z * B) =
          -(B * ((sampleCov n p (matOfVec n p z) - 1) * B)) := by
        unfold sampleCov
        rw [Matrix.transpose_mul, hB_symm.eq, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, hB_sq, Matrix.smul_mul, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]; abel
      rw [hfac, Matrix.neg_mulVec,
          show euclNorm (-(B * ((sampleCov n p (matOfVec n p z) - 1) * B)).mulVec v) =
            euclNorm ((B * ((sampleCov n p (matOfVec n p z) - 1) * B)).mulVec v) by
            unfold euclNorm euclNormSq dotProduct; simp,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hε_nn : 0 ≤ ε := by positivity
      calc euclNorm (B.mulVec ((sampleCov n p (matOfVec n p z) - 1).mulVec (B.mulVec v)))
          ≤ Real.sqrt L * euclNorm ((sampleCov n p (matOfVec n p z) - 1).mulVec (B.mulVec v)) := hB_op _
        _ ≤ Real.sqrt L * (ε * euclNorm (B.mulVec v)) :=
            mul_le_mul_of_nonneg_left (hgood _) (Real.sqrt_nonneg L)
        _ ≤ Real.sqrt L * (ε * (Real.sqrt L * euclNorm v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB_op v) hε_nn) (Real.sqrt_nonneg L)
        _ = (Real.sqrt L * Real.sqrt L) * ε * euclNorm v := by ring
        _ = (L * ε) * euclNorm v := by rw [Real.mul_self_sqrt hL]
    obtain ⟨β, βhat, hβ, hβhat, hnorm, hpsd, hrisk⟩ :=
      ridge_estimator_and_risk_stability hPSD (sampleCov_isPSD _) (by positivity) hL hlam hdiff hOp w
    exact ⟨β, βhat, hβ, hβhat, hnorm, hpsd, by
      calc dotProduct (βhat - β) (Sig.mulVec (βhat - β))
          ≤ L * (L * ε / lam ^ 2) ^ 2 * euclNorm w ^ 2 := hrisk
        _ = L ^ 3 * (ε / lam ^ 2) ^ 2 * euclNorm w ^ 2 := by ring⟩
  have hG_ge : ENNReal.ofReal (1 - 2 * Real.exp (-s)) ≤ stdGaussMeasure (n * p) G := by
    have hsum : stdGaussMeasure (n * p) G + stdGaussMeasure (n * p) Gᶜ = 1 := by
      rw [measure_add_measure_compl hG_meas, measure_univ]
    by_cases h1 : 1 - 2 * Real.exp (-s) ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h1]; exact zero_le _
    · push_neg at h1
      have hne_top : ENNReal.ofReal (2 * Real.exp (-s)) ≠ ⊤ := ENNReal.ofReal_ne_top
      exact ENNReal.le_of_add_le_add_right hne_top
        ((by rw [← ENNReal.ofReal_add h1.le (by positivity), sub_add_cancel, ENNReal.ofReal_one] : _ = (1 : ENNReal)).trans_le
          (hsum.symm.trans_le (add_le_add_right hGc_le _)))
  exact hG_ge.trans (measure_mono hG_sub)

/-! ### 5. Exact `p = 1` Second-Moment Sharpness & Quantitative Witness -/

/-- Exact 1D Gaussian fourth moment `∫ x⁴ stdGaussPdf1(x) dx = 3`. -/
lemma integral_stdGaussPdf1_mul_pow4 : ∫ x : ℝ, x ^ 4 * stdGaussPdf1 x = 3 := by
  have hdom : Integrable (fun x : ℝ => (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  have hint4 : Integrable (fun x : ℝ => x ^ 4 * stdGaussPdf1 x) volume := by
    refine hdom.mono' ((measurable_id.pow_const 4).mul stdGaussPdf1_measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4),
        abs_of_pos (stdGaussPdf1_pos x)]
    unfold stdGaussPdf1
    have h2 : (x ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 4) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, div_one] at this
      linarith [sq_nonneg x]
    have h4 : x ^ 4 ≤ 64 * Real.exp (x ^ 2 / 4) := by nlinarith [h2, sq_nonneg x, Real.exp_pos (x ^ 2 / 4)]
    calc x ^ 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 4 * Real.exp (-x ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((64 * Real.exp (x ^ 2 / 4)) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) (by positivity)
      _ = (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (64 * Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) =
                (64 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) by ring,
              ← Real.exp_add]
          congr 2; ring
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y => -(y ^ 3 * stdGaussPdf1 y))
      (x ^ 4 * stdGaussPdf1 x - 3 * x ^ 2 * stdGaussPdf1 x) x := fun x => by
    unfold stdGaussPdf1
    have hd_e : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2 / 2))
        ((-x) * Real.exp (-x ^ 2 / 2)) x := by
      have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
        convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1; ring
      simpa [mul_comm] using (Real.hasDerivAt_exp _).comp x h1
    have hd_p := (hasDerivAt_pow 3 x).mul (hd_e.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    convert hd_p.neg using 1; ring
  have hlim_top : Tendsto (fun x : ℝ => -(x ^ 3 * stdGaussPdf1 x)) atTop (nhds 0) := by
    have hdom' : ∀ x : ℝ, 0 ≤ x → ‖-(x ^ 3 * stdGaussPdf1 x)‖ ≤
        (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := fun x hx => by
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx 3),
          abs_of_pos (stdGaussPdf1_pos x)]
      unfold stdGaussPdf1
      have h2 : (x ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 4) := by
        have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          pow_zero, pow_one, div_one] at this
        linarith [sq_nonneg x]
      have h3 : x ^ 3 ≤ 64 * Real.exp (x ^ 2 / 4) := by
        have hx34 : x ^ 3 ≤ x ^ 4 + 1 := by
          by_cases hx1 : x ≤ 1
          · nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
          · push_neg at hx1; nlinarith [sq_nonneg x, pow_nonneg hx 3]
        have he1 : 1 ≤ Real.exp (x ^ 2 / 4) := Real.one_le_exp (by positivity)
        nlinarith [h2, sq_nonneg x, he1]
      calc x ^ 3 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 3 * Real.exp (-x ^ 2 / 2)) := by ring
        _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((64 * Real.exp (x ^ 2 / 4)) * Real.exp (-x ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le) (by positivity)
        _ = (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
            rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (64 * Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) =
                  (64 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) by ring,
                ← Real.exp_add]
            congr 2; ring
    have ht0 : Tendsto (fun x : ℝ =>
        (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) atTop (nhds 0) := by
      have hp : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using (Real.tendsto_exp_atBot.comp hp).const_mul (64 * (Real.sqrt (2 * Real.pi))⁻¹)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (eventually_atTop.mpr ⟨0, hdom'⟩) ht0)
  have hlim_bot : Tendsto (fun x : ℝ => -(x ^ 3 * stdGaussPdf1 x)) atBot (nhds 0) := by
    have hcomp : Tendsto (fun x : ℝ => -(-((-x) ^ 3 * stdGaussPdf1 (-x)))) atBot (nhds (-0)) :=
      (hlim_top.comp tendsto_neg_atBot_atTop).neg
    have hrew : (fun x : ℝ => -(-((-x) ^ 3 * stdGaussPdf1 (-x)))) =
        fun x => -(x ^ 3 * stdGaussPdf1 x) := by
      funext x; unfold stdGaussPdf1; rw [show -(-x) ^ 2 / 2 = -x ^ 2 / 2 by ring]; ring
    rw [hrew, neg_zero] at hcomp; exact hcomp
  have hzero : ∫ x : ℝ, (x ^ 4 * stdGaussPdf1 x - 3 * x ^ 2 * stdGaussPdf1 x) = 0 - 0 :=
    integral_of_hasDerivAt_of_tendsto hderiv
      (hint4.sub (by simpa [mul_assoc] using integrable_stdGaussPdf1_mul_sq.const_mul 3))
      hlim_bot hlim_top
  rw [integral_sub hint4 (by simpa [mul_assoc] using integrable_stdGaussPdf1_mul_sq.const_mul 3),
      show ∫ x : ℝ, 3 * x ^ 2 * stdGaussPdf1 x = 3 * ∫ x : ℝ, x ^ 2 * stdGaussPdf1 x by
        rw [← integral_const_mul]; congr 1; funext x; ring,
      integral_stdGaussPdf1_mul_sq] at hzero
  linarith

/-- **D48 Theorem 4 (Exact `p = 1` Sample-Covariance Variance `2 / n`)**:
Shows the `O(n^{-1/2})` operator-norm concentration rate in `D48` is unimprovable! -/
theorem chiSq_sample_var_exact_p1 {n : ℕ} (hn : 1 ≤ n) :
    ∫ z : Fin n → ℝ, (sqNormVec z / (n : ℝ) - 1) ^ 2 ∂stdGaussMeasure n = 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_int := integrable_stdGaussPdf1
  have h2_int := integrable_stdGaussPdf1_mul_sq
  have h4_int : Integrable (fun x : ℝ => x ^ 4 * stdGaussPdf1 x) volume := by
    have hdom : Integrable (fun x : ℝ => (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hdom.mono' ((measurable_id.pow_const 4).mul stdGaussPdf1_measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 4),
        abs_of_pos (stdGaussPdf1_pos x)]
    unfold stdGaussPdf1
    have h2 : (x ^ 2 / 4) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 4) := by
      have := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
        pow_zero, pow_one, div_one] at this
      linarith [sq_nonneg x]
    have h4 : x ^ 4 ≤ 64 * Real.exp (x ^ 2 / 4) := by nlinarith [h2, sq_nonneg x, Real.exp_pos (x ^ 2 / 4)]
    calc x ^ 4 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ 4 * Real.exp (-x ^ 2 / 2)) := by ring
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * ((64 * Real.exp (x ^ 2 / 4)) * Real.exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le) (by positivity)
      _ = (64 * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
          rw [show (Real.sqrt (2 * Real.pi))⁻¹ * (64 * Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) =
                (64 * (Real.sqrt (2 * Real.pi))⁻¹) * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) by ring,
              ← Real.exp_add]
          congr 2; ring
  have hpair : ∀ i j : Fin n,
      Integrable (fun z : Fin n → ℝ => (z i ^ 2 - 1) * (z j ^ 2 - 1) * stdGaussDensity n z) volume ∧
      ∫ z : Fin n → ℝ, (z i ^ 2 - 1) * (z j ^ 2 - 1) * stdGaussDensity n z =
        if i = j then 2 else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      let f : Fin n → ℝ → ℝ := fun k x => if k = i then (x ^ 2 - 1) ^ 2 * stdGaussPdf1 x else stdGaussPdf1 x
      have hf : ∀ k, Integrable (f k) volume := fun k => by
        dsimp only [f]; split_ifs
        · have : (fun x : ℝ => (x ^ 2 - 1) ^ 2 * stdGaussPdf1 x) =
              fun x => x ^ 4 * stdGaussPdf1 x - 2 * (x ^ 2 * stdGaussPdf1 x) + stdGaussPdf1 x := by
            funext x; ring
          rw [this]; exact (h4_int.sub (h2_int.const_mul 2)).add h1_int
        · exact h1_int
      have hrew : (fun z : Fin n → ℝ => (z i ^ 2 - 1) * (z i ^ 2 - 1) * stdGaussDensity n z) =
          fun z => ∏ k : Fin n, f k (z k) := by
        funext z; unfold stdGaussDensity
        rw [← Finset.mul_prod_erase Finset.univ (fun k => stdGaussPdf1 (z k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun k => f k (z k)) (Finset.mem_univ i)]
        have hr : ∏ k ∈ Finset.univ.erase i, f k (z k) =
            ∏ k ∈ Finset.univ.erase i, stdGaussPdf1 (z k) :=
          Finset.prod_congr rfl fun k hk => by simp [f, Finset.ne_of_mem_erase hk]
        rw [hr]; simp only [f, ↓reduceIte]; ring
      have hp := pi_prod_integral f hf
      refine ⟨hrew ▸ hp.1, ?_⟩
      rw [hrew, hp.2, Finset.prod_eq_single i]
      · simp only [f, ↓reduceIte]
        have : (fun x : ℝ => (x ^ 2 - 1) ^ 2 * stdGaussPdf1 x) =
            fun x => x ^ 4 * stdGaussPdf1 x - 2 * (x ^ 2 * stdGaussPdf1 x) + stdGaussPdf1 x := by
          funext x; ring
        have hsub_int : Integrable (fun x : ℝ => x ^ 4 * stdGaussPdf1 x - 2 * (x ^ 2 * stdGaussPdf1 x)) volume :=
          h4_int.sub (h2_int.const_mul 2)
        rw [this, integral_add hsub_int h1_int,
            integral_sub h4_int (h2_int.const_mul 2), integral_const_mul,
            integral_stdGaussPdf1_mul_pow4, integral_stdGaussPdf1_mul_sq, integral_stdGaussPdf1]
        norm_num
      · intro k _ hk; simp [f, hk, integral_stdGaussPdf1]
      · intro h; exact absurd (Finset.mem_univ i) h
    · let f : Fin n → ℝ → ℝ := fun k x =>
        if k = i ∨ k = j then (x ^ 2 - 1) * stdGaussPdf1 x else stdGaussPdf1 x
      have hf : ∀ k, Integrable (f k) volume := fun k => by
        dsimp only [f]; split_ifs
        · have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussPdf1 x) =
              fun x => x ^ 2 * stdGaussPdf1 x - stdGaussPdf1 x := by funext x; ring
          rw [this]; exact h2_int.sub h1_int
        · exact h1_int
      have hrew : (fun z : Fin n → ℝ => (z i ^ 2 - 1) * (z j ^ 2 - 1) * stdGaussDensity n z) =
          fun z => ∏ k : Fin n, f k (z k) := by
        funext z; unfold stdGaussDensity
        rw [← Finset.mul_prod_erase Finset.univ (fun k => stdGaussPdf1 (z k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun k => f k (z k)) (Finset.mem_univ i),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => stdGaussPdf1 (z k))
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
            ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => f k (z k))
                (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
        have hr : ∏ k ∈ (Finset.univ.erase i).erase j, f k (z k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, stdGaussPdf1 (z k) :=
          Finset.prod_congr rfl fun k hk => by
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [f, hki, hkj]
        rw [hr]; simp only [f, true_or, or_true, ↓reduceIte]; ring
      have hp := pi_prod_integral f hf
      refine ⟨hrew ▸ hp.1, ?_⟩
      rw [hrew, hp.2, if_neg hij]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [f, true_or, ↓reduceIte]
      have : (fun x : ℝ => (x ^ 2 - 1) * stdGaussPdf1 x) =
          fun x => x ^ 2 * stdGaussPdf1 x - stdGaussPdf1 x := by funext x; ring
      rw [this, integral_sub h2_int h1_int, integral_stdGaussPdf1_mul_sq, integral_stdGaussPdf1, sub_self]
  rw [stdGaussMeasure, integral_withDensity_eq_integral_toReal_smul
    (f := fun z : Fin n → ℝ => ENNReal.ofReal (stdGaussDensity n z))
    (ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable n))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have htoReal : (fun z : Fin n → ℝ =>
      (ENNReal.ofReal (stdGaussDensity n z)).toReal • (sqNormVec z / (n : ℝ) - 1) ^ 2) =
      fun z => (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n,
        (z i ^ 2 - 1) * (z j ^ 2 - 1) * stdGaussDensity n z := by
    funext z
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos n z).le, smul_eq_mul]
    have hdiff : sqNormVec z / (n : ℝ) - 1 = (1 / (n : ℝ)) * ∑ i : Fin n, (z i ^ 2 - 1) := by
      unfold sqNormVec; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]; field_simp [hn_pos.ne']
    rw [hdiff, mul_pow, show (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) ^ 2 by ring,
        show stdGaussDensity n z * ((1 / (n : ℝ) ^ 2) * (∑ i : Fin n, (z i ^ 2 - 1)) ^ 2) =
          (1 / (n : ℝ) ^ 2) * ((∑ i : Fin n, (z i ^ 2 - 1)) * (∑ i : Fin n, (z i ^ 2 - 1)) *
            stdGaussDensity n z) by ring]
    congr 1; rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum, Finset.sum_mul]
  rw [htoReal, integral_const_mul, integral_finset_sum _ fun i _ =>
    integrable_finset_sum _ fun j _ => (hpair i j).1]
  have hsum : ∑ i : Fin n, ∫ z : Fin n → ℝ, ∑ j : Fin n,
      (z i ^ 2 - 1) * (z j ^ 2 - 1) * stdGaussDensity n z = 2 * (n : ℝ) := by
    calc ∑ i : Fin n, ∫ z : Fin n → ℝ, ∑ j : Fin n, _
        = ∑ i : Fin n, ∑ j : Fin n, ∫ z : Fin n → ℝ, _ :=
          Finset.sum_congr rfl fun i _ => integral_finset_sum _ fun j _ => (hpair i j).1
      _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (2 : ℝ) else 0) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpair i j).2
      _ = ∑ _i : Fin n, (2 : ℝ) := Finset.sum_congr rfl fun i _ => by simp
      _ = 2 * (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum]; field_simp [hn_pos.ne']

/-- **D48 Witness (`p = 2, n = 1000, s = 2, Σ = diag(4, 1), λ = 1`)**:
With probability `≥ 1 - 2 e^{-2}` under real `stdGaussMeasure 2000`, the empirical sample covariance
satisfies `‖Σhat - Σ‖_op ≤ 4 ε < 2` and the ridge estimator error satisfies `‖βhat - β*‖₂ < 2 ‖w‖₂`,
contrasted against exact `p = 1` variance `2 / 1000 = 1 / 500`. -/
theorem d48_wishart_ridge_witness :
    let x : ℝ := (2 : ℝ) * Real.log 9 + 2
    let ε : ℝ := 2 * (2 * Real.sqrt (x / 1000) + 2 * x / 1000)
    ε < 1 / 2 ∧
    (∫ z : Fin 1000 → ℝ, (sqNormVec z / 1000 - 1) ^ 2 ∂stdGaussMeasure 1000 = 1 / 500) ∧
    ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
      B.IsSymm ∧ B * B = Matrix.diagonal ![4, 1] ∧
      ENNReal.ofReal (1 - 2 * Real.exp (-2)) ≤
        stdGaussMeasure (1000 * 2) {z : Fin (1000 * 2) → ℝ |
          ∃ β βhat : Fin 2 → ℝ,
            (Matrix.diagonal ![4, 1] + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec β = ![1, 0] ∧
            (sampleCov 1000 2 (matOfVec 1000 2 z * B) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βhat = ![1, 0] ∧
            euclNorm (βhat - β) ≤ 2} := by
  intro x ε
  have hlog9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)]
    have he := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    nlinarith
  have hx_lt : x < 8 := by dsimp only [x]; linarith
  have hx_nn : 0 ≤ x := add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) (by norm_num)
  have hsqrt_lt : Real.sqrt (x / 1000) < 1 / 10 := by
    rw [show (1 / 10 : ℝ) = Real.sqrt (1 / 100) by
      rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hε_lt : ε < 1 / 2 := by dsimp only [ε]; linarith
  have hvar := chiSq_sample_var_exact_p1 (n := 1000) (by norm_num)
  have hvar' : ∫ z : Fin 1000 → ℝ, (sqNormVec z / 1000 - 1) ^ 2 ∂stdGaussMeasure 1000 = 1 / 500 := by
    norm_num at hvar ⊢; exact hvar
  have hSym : (Matrix.diagonal ![(4 : ℝ), 1]).IsSymm := Matrix.isSymm_diagonal _
  have hPSD : IsMatrixPSD (Matrix.diagonal ![(4 : ℝ), 1]) := fun v => by
    simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hOp : OpNormLe (Matrix.diagonal ![(4 : ℝ), 1]) 4 := fun v => by
    have hsq : euclNorm ((Matrix.diagonal ![(4 : ℝ), 1]).mulVec v) ^ 2 ≤ (4 * euclNorm v) ^ 2 := by
      rw [euclNorm_sq, mul_pow, euclNorm_sq]
      simp only [euclNormSq, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    nlinarith [euclNorm_nonneg ((Matrix.diagonal ![(4 : ℝ), 1]).mulVec v), euclNorm_nonneg v]
  obtain ⟨B, hBs, hB2, hprob⟩ := wishart_end_to_end_ridge_risk_stability (n := 1000) (p := 2)
    (by norm_num) (by norm_num) hSym hPSD (L := 4) (lam := 1) (s := 2) (by norm_num) hOp one_pos
    (by norm_num) ![1, 0]
  have hw_norm : euclNorm ![(1 : ℝ), 0] = 1 := by
    unfold euclNorm euclNormSq dotProduct; simp [Fin.sum_univ_two]
  refine ⟨hε_lt, hvar', B, hBs, hB2, hprob.trans (measure_mono fun z ⟨β, βhat, hβ, hβhat, hnorm, _, _⟩ =>
    ⟨β, βhat, hβ, hβhat, by
      calc euclNorm (βhat - β)
          ≤ 4 * ε / 1 ^ 2 * euclNorm ![(1 : ℝ), 0] := by simpa only [x, ε, Nat.cast_ofNat] using hnorm
        _ = 4 * ε := by rw [hw_norm]; ring
        _ ≤ 2 := by linarith [hε_lt]⟩)⟩

end TheoryLab.NNSubRiemannian.D48WishartRidge
