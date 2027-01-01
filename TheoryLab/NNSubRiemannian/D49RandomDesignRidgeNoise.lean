import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D48WishartConcentrationAndRidgeStability

/-!
# D49 (`D-4` | `D47 × D48`):
# Random-Design Gaussian Label-Noise Cross-Term Concentration,
# End-to-End Noisy Ridge Regression Excess Risk & Exact Minimax `p / n` Variance

Closes the random label-noise gap listed under `FRAMEWORK.md` **`D-4`** (*"open: random label-noise
`n⁻¹ Xᵀ ε → 0`"*), on the genuine product Lebesgue-density law
`(stdGaussMeasure (n * p)).prod (stdGaussMeasure n)`:

1. **Subset `χ²` Laurent–Massart Upper Tail (`stdGaussMeasure_chiSq_subset_upper_tail`)**:
   For ALL `n, p : ℕ`, any coordinate subset `S : Finset (Fin n)` with `S.card ≤ p`, and `s ≥ 0`:
   `ℙ(p + 2√(p s) + 2 s ≤ ∑_{i ∈ S} z_i²) ≤ e^{-s}`.

2. **Exact Fixed-Design Cross-Term Tail (`fixed_design_noise_tail`)**:
   For ALL `n, p ≥ 1`, ANY design matrix `X : Matrix (Fin n) (Fin p) ℝ` with
   `OpNormLe (sampleCov n p X) M` (`M ≥ 0`), and ANY `s ≥ 0`:
   `ℙ_{ε ~ N(0, I_n)}(√(M (p + 2√(p s) + 2 s) / n) < ‖(1/n) Xᵀ ε‖₂) ≤ e^{-s}`,
   proved via the spectral theorem on `A = (1/n) X Xᵀ`, the rank bound `|{k | μ_k > 0}| ≤ p`,
   orthogonal invariance `M37GaussianLaw.orthEquiv_measurePreserving_stdGauss`, and (1) —
   achieving the sharp `√(p / n)` rate with **zero** `1/4`-net overhead!

3. **Exact Algebraic Random-Noise Ridge Decomposition (`ridge_random_noise_decomp`)**:
   For `y = X β* + σ ε`, `(Σ + λ I) β_pop = Σ β*`, and `(Σhat + λ I) β_hat = (1/n) Xᵀ y` (`λ > 0`):
   - `‖β* - β_pop‖₂ ≤ ‖β*‖₂`;
   - `‖β_hat - β_pop‖₂ ≤ λ⁻¹ (L_Δ ‖β* - β_pop‖₂ + σ ‖(1/n) Xᵀ ε‖₂)` whenever `OpNormLe (Σhat - Σ) L_Δ`;
   - Population prediction excess risk `(β_hat - β_pop)ᵀ Σ (β_hat - β_pop) ≤ L_Σ ‖β_hat - β_pop‖₂²`.

4. **End-to-End Random-Design Noisy Ridge Concentration (`random_design_ridge_full_hp`)**:
   Integrating (2) against `D48`'s `wishart_anisotropic_opNorm_concentration` via Tonelli's theorem
   on `(stdGaussMeasure (n * p)).prod (stdGaussMeasure n)`, proves with probability
   **`≥ 1 - 2 e^{-s_X} - e^{-s_ε}`** that unique `β_pop, β_hat` exist and simultaneously obey
   the sharp `O(√(p / n))` cross-term bound, estimation error bound, and population excess-risk
   bound for noisy labels `y = X β* + σ ε`.

5. **Exact Minimax Variance Identity (`isotropic_cross_term_variance_exact`) & Witness**:
   - Proves `𝔼_{Z, ε}[‖(1/n) Zᵀ ε‖₂²] = p / n` identically for ALL `n, p ≥ 1` (confirming that
     the `√(p / n)` rate is unimprovable up to constants);
   - Concrete witness `d49_random_design_ridge_witness` (`p = 2, n = 1000, Σ = diag(4, 1), λ = 1,
     σ = 1, β* = ![1, 0], s_X = s_ε = 2`: `ℙ ≥ 1 - 3 e^{-2}`, `‖n⁻¹ Xᵀ ε‖₂ < 1/4`,
     `‖β_hat - β_pop‖₂ < 9/4`, exact isotropic variance `2 / 1000 = 1 / 500`).
-/

open scoped BigOperators Matrix ENNReal
open MeasureTheory
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.D47AnisoPriorBLT
open TheoryLab.NNSubRiemannian.D48WishartRidge

namespace TheoryLab.NNSubRiemannian.D49RandomRidge

/-! ### 1. Product-Measure Helpers & Subset `χ²` Laurent–Massart Tail -/

private lemma integrable_and_integral_exp_sq_stdGaussPdf1' {t : ℝ} (ht : t < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2) * stdGaussPdf1 x) volume ∧
    ∫ x : ℝ, Real.exp (t * x ^ 2) * stdGaussPdf1 x =
      Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t)) := by
  have h1m : 0 < 1 - 2 * t := by linarith
  have hb : 0 < (1 - 2 * t) / 2 := by linarith
  have hrew : (fun x : ℝ => Real.exp (t * x ^ 2) * stdGaussPdf1 x) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * t) / 2) * x ^ 2) := by
    funext x
    unfold stdGaussPdf1
    have hmul : Real.exp (t * x ^ 2) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (t * x ^ 2) * Real.exp (-(x ^ 2) / 2)) := by ring
    rw [hmul, ← Real.exp_add]; congr 2; ring
  rw [hrew]
  refine ⟨(integrable_exp_neg_mul_sq hb).const_mul _, ?_⟩
  rw [integral_const_mul, integral_gaussian ((1 - 2 * t) / 2)]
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

private lemma pi_prod_integral' {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) :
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

/-- Exact MGF for a coordinate subset `∑_{i ∈ S} z_i²` under `stdGaussMeasure n`. -/
lemma lintegral_exp_chiSq_subset {n : ℕ} (S : Finset (Fin n)) {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2)) ∂stdGaussMeasure n =
      ENNReal.ofReal (Real.exp (-((S.card : ℝ) / 2) * Real.log (1 - 2 * t))) := by
  let f : Fin n → ℝ → ℝ := fun i x =>
    if i ∈ S then Real.exp (t * x ^ 2) * stdGaussPdf1 x else stdGaussPdf1 x
  have hf_int : ∀ i : Fin n, Integrable (f i) volume := fun i => by
    dsimp only [f]; split_ifs
    · exact (integrable_and_integral_exp_sq_stdGaussPdf1' ht).1
    · exact integrable_stdGaussPdf1
  have hp := pi_prod_integral' f hf_int
  have hmeas_d : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (stdGaussDensity n z)) :=
    ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable n)
  have hmeas_e : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum S fun i _ => (measurable_pi_apply i).pow_const 2)))
  rw [stdGaussMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
  have hfun : ((fun z : Fin n → ℝ => ENNReal.ofReal (stdGaussDensity n z)) *
      (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2)))) =
      fun z => ENNReal.ofReal (∏ i : Fin n, f i (z i)) := by
    funext z; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (stdGaussDensity_pos n z).le]
    congr 1
    have hprod_f : ∏ i : Fin n, f i (z i) =
        (∏ i : Fin n, if i ∈ S then Real.exp (t * z i ^ 2) else 1) * stdGaussDensity n z := by
      unfold stdGaussDensity
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> ring
    rw [hprod_f, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Real.exp_sum, ← Finset.mul_sum, mul_comm]
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hp.1
    (ae_of_all _ fun z => Finset.prod_nonneg fun i _ => by
      dsimp only [f]; split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (stdGaussPdf1_pos _).le
      · exact (stdGaussPdf1_pos _).le), hp.2]
  congr 1
  have hval : ∏ i : Fin n, ∫ x : ℝ, f i x =
      ∏ i : Fin n, if i ∈ S then Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t)) else 1 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [f]; split_ifs
    · exact (integrable_and_integral_exp_sq_stdGaussPdf1' ht).2
    · exact integral_stdGaussPdf1
  rw [hval, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_const, ← Real.exp_nat_mul]
  congr 1; ring

/-- **Subset `χ²` Laurent–Massart Upper Tail (`S.card ≤ p`)**:
For ALL `n, p : ℕ`, `S : Finset (Fin n)` with `S.card ≤ p`, and `s ≥ 0`:
`stdGaussMeasure n {z | p + 2√(p s) + 2 s ≤ ∑_{i ∈ S} z_i²} ≤ e^{-s}`. -/
theorem stdGaussMeasure_chiSq_subset_upper_tail {n p : ℕ} (S : Finset (Fin n))
    (hcard : S.card ≤ p) {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {z : Fin n → ℝ |
      (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s ≤ ∑ i ∈ S, z i ^ 2} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  by_cases hs0 : s = 0
  · subst hs0; simpa using prob_le_one (μ := stdGaussMeasure n)
  · by_cases hp0 : p = 0
    · subst hp0
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hSe
      have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hempty : {z : Fin n → ℝ |
          ((0 : ℕ) : ℝ) + 2 * Real.sqrt (((0 : ℕ) : ℝ) * s) + 2 * s ≤
            ∑ i ∈ (∅ : Finset (Fin n)), z i ^ 2} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le,
          Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, Finset.sum_empty]
        linarith
      rw [hempty, measure_empty]; exact zero_le _
    · have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)
      have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      set u : ℝ := Real.sqrt (s / (p : ℝ))
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hs_pos hp_pos)
      have hu_sq : u ^ 2 = s / (p : ℝ) := Real.sq_sqrt (div_nonneg hs_pos.le hp_pos.le)
      set t : ℝ := u / (1 + 2 * u)
      have ht_pos : 0 < t := div_pos hu_pos (by linarith)
      have ht_lt : t < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith : 0 < 1 + 2 * u) (by norm_num : (0 : ℝ) < 2)]; linarith
      have h1m_pos : 0 < 1 - 2 * t := by linarith
      have hlog_neg : Real.log (1 - 2 * t) ≤ 0 :=
        Real.log_nonpos h1m_pos.le (by linarith)
      have hcard_le : (S.card : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hcard
      have hmgf_le : -((S.card : ℝ) / 2) * Real.log (1 - 2 * t) ≤
          -((p : ℝ) / 2) * Real.log (1 - 2 * t) := by
        nlinarith
      have hcgf := M56.lecam_poisson_stein_and_laurent_massart.2.2.2.1 hp_pos.le ht_pos.le ht_lt
      set c : ℝ := (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s
      have hsub : {z : Fin n → ℝ | c ≤ ∑ i ∈ S, z i ^ 2} ⊆
          {z : Fin n → ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
            ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2))} := fun z hz =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (Set.mem_setOf.mp hz) ht_pos.le))
      have hmeas_e : AEMeasurable
          (fun z : Fin n → ℝ => ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2)))
          (stdGaussMeasure n) :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum S fun i _ =>
            (measurable_pi_apply i).pow_const 2)))).aemeasurable
      have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_e (ENNReal.ofReal (Real.exp (t * c)))
      rw [lintegral_exp_chiSq_subset S ht_lt] at hmarkov
      have hsqrt : Real.sqrt ((p : ℝ) * s) = (p : ℝ) * u := by
        have h : (p : ℝ) * s = ((p : ℝ) * u) ^ 2 := by
          rw [mul_pow, hu_sq]; field_simp [hp_pos.ne']
        rw [h, Real.sqrt_sq (by positivity)]
      have hexp_le : -((S.card : ℝ) / 2) * Real.log (1 - 2 * t) - t * c ≤ -s := by
        have h1m : 1 - 2 * t = 1 / (1 + 2 * u) := by
          dsimp only [t]; field_simp [(by linarith : 1 + 2 * u ≠ 0)]; ring
        have hs_eq : s = (p : ℝ) * u ^ 2 := by rw [hu_sq]; field_simp [hp_pos.ne']
        have ht2 : (p : ℝ) * t ^ 2 / (1 - 2 * t) = s / (1 + 2 * u) := by
          rw [h1m]; dsimp only [t]
          field_simp [(by linarith : 1 + 2 * u ≠ 0)]; rw [hs_eq]
        have htc : t * (2 * Real.sqrt ((p : ℝ) * s) + 2 * s) = s * (2 + 2 * u) / (1 + 2 * u) := by
          rw [hsqrt]; dsimp only [t]
          field_simp [(by linarith : 1 + 2 * u ≠ 0)]; rw [hs_eq]; ring
        have hcomb : s / (1 + 2 * u) - s * (2 + 2 * u) / (1 + 2 * u) = -s := by
          field_simp [(by linarith : 1 + 2 * u ≠ 0)]; ring
        have hcsplit : t * c = (p : ℝ) * t + t * (2 * Real.sqrt ((p : ℝ) * s) + 2 * s) := by
          dsimp only [c]; ring
        linarith [hmgf_le, hcgf, ht2]
      calc stdGaussMeasure n {z | c ≤ ∑ i ∈ S, z i ^ 2}
          ≤ stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
              ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2))} := measure_mono hsub
        _ = ENNReal.ofReal (Real.exp (-(t * c))) *
              (ENNReal.ofReal (Real.exp (t * c)) *
                stdGaussMeasure n {z | ENNReal.ofReal (Real.exp (t * c)) ≤
                  ENNReal.ofReal (Real.exp (t * ∑ i ∈ S, z i ^ 2))}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(t * c))) *
              ENNReal.ofReal (Real.exp (-((S.card : ℝ) / 2) * Real.log (1 - 2 * t))) :=
            mul_le_mul_right hmarkov _
        _ = ENNReal.ofReal (Real.exp (-((S.card : ℝ) / 2) * Real.log (1 - 2 * t) - t * c)) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
        _ ≤ ENNReal.ofReal (Real.exp (-s)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-! ### 2. Fixed-Design Gaussian Cross-Term Tail (`O(√(p / n))`, Zero Net Loss!) -/

private lemma dp_mulVec_tr {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (u : Fin n → ℝ) (v : Fin p → ℝ) :
    dotProduct u (X.mulVec v) = dotProduct (Xᵀ.mulVec u) v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1; ext j
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]

/-- **Sharp Fixed-Design Cross-Term Tail (`∀ n, p ≥ 1, OpNormLe (sampleCov n p X) M, s ≥ 0`)**:
`ℙ_{ε ~ N(0, I_n)}(√(M (p + 2√(p s) + 2 s) / n) < ‖(1/n) Xᵀ ε‖₂) ≤ e^{-s}`. -/
theorem fixed_design_noise_tail {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p)
    (X : Matrix (Fin n) (Fin p) ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hOp : OpNormLe (sampleCov n p X) M) (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      Real.sqrt (M * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s) / (n : ℝ)) <
        euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ≤ ENNReal.ofReal (Real.exp (-s)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Matrix (Fin n) (Fin n) ℝ := (n : ℝ)⁻¹ • (X * Xᵀ)
  have hA_symm : A.IsSymm := by
    ext i j
    simp [A, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hH : A.IsHermitian := hA_symm
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : A = Q * Matrix.diagonal μ * Qᵀ := by
    have hs' := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs'
    change A = Q * Matrix.diagonal (RCLike.ofReal ∘ μ) * Qᴴ at hs'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs'
  have hq_norm : ∀ k : Fin n, euclNormSq (Q.mulVec (Pi.single k 1)) = 1 := fun k => by
    unfold euclNormSq
    rw [dp_mulVec_tr, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hq_eig : ∀ k : Fin n, A.mulVec (Q.mulVec (Pi.single k 1)) = μ k • Q.mulVec (Pi.single k 1) :=
    fun k => by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          show Qᵀ.mulVec (Q.mulVec (Pi.single k 1)) = Pi.single k 1 by
            rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
      ring
  have hμ_nn : ∀ k : Fin n, 0 ≤ μ k := fun k => by
    set q := Q.mulVec (Pi.single k 1)
    have hdp : dotProduct q (A.mulVec q) = μ k := by
      rw [hq_eig k, dotProduct_smul, smul_eq_mul, show dotProduct q q = 1 from hq_norm k, mul_one]
    have hpsd : 0 ≤ dotProduct q (A.mulVec q) := by
      dsimp only [A]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, dp_mulVec_tr]
      refine mul_nonneg (inv_nonneg.mpr hn_pos.le) ?_
      simp only [dotProduct]; exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
    linarith
  have hμ_le : ∀ k : Fin n, μ k ≤ M := fun k => by
    by_cases h0 : μ k = 0
    · linarith
    · have hpos : 0 < μ k := lt_of_le_of_ne (hμ_nn k) (Ne.symm h0)
      set q := Q.mulVec (Pi.single k 1)
      set v := Xᵀ.mulVec q
      have hv_norm : euclNormSq v = (n : ℝ) * μ k := by
        have h1 : (n : ℝ) * dotProduct q (A.mulVec q) = dotProduct v v := by
          dsimp only [A, v]
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ hn_pos.ne', one_mul, ← Matrix.mulVec_mulVec, dp_mulVec_tr]
        have h2 : dotProduct q (A.mulVec q) = μ k := by
          rw [hq_eig k, dotProduct_smul, smul_eq_mul, show dotProduct q q = 1 from hq_norm k, mul_one]
        change dotProduct v v = (n : ℝ) * μ k
        rw [← h1, h2]
      have hv_pos : 0 < euclNormSq v := by rw [hv_norm]; positivity
      have hXv : X.mulVec v = ((n : ℝ) * μ k) • q := by
        have hAeq : X.mulVec v = (n : ℝ) • A.mulVec q := by
          dsimp only [A, v]
          rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul, Matrix.mulVec_mulVec]
        rw [hAeq, hq_eig k, smul_smul]
      have hSv : (sampleCov n p X).mulVec v = μ k • v := by
        unfold D48WishartRidge.sampleCov
        rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hXv, Matrix.mulVec_smul, smul_smul,
            inv_mul_cancel_left₀ hn_pos.ne']
      have hnorm_lhs : euclNorm ((sampleCov n p X).mulVec v) = μ k * euclNorm v := by
        rw [hSv, euclNorm]
        have : euclNormSq (μ k • v) = μ k ^ 2 * euclNormSq v := by
          simp only [euclNormSq, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
        rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]; rfl
      have hbound := hOp v
      rw [hnorm_lhs] at hbound
      have heu_pos : 0 < euclNorm v := Real.sqrt_pos.mpr hv_pos
      nlinarith
  let S : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => 0 < μ k)
  have hScard : S.card ≤ p := by
    let f : S → (Fin n → ℝ) := fun k => Q.mulVec (Pi.single k.1 1)
    have hf_li : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hQT := congrArg (fun w => Qᵀ.mulVecLin w k.1) hc
      simp only [map_sum, map_smul, map_zero, Pi.zero_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply] at hQT
      have h1 : ∀ j : S, Qᵀ.mulVec (f j) k.1 = if j = k then 1 else 0 := fun j => by
        dsimp only [f]
        rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk, show k.1 ≠ j.1 from fun h => hjk (Subtype.ext h.symm)]
      have hsum : ∑ j : S, c j * Qᵀ.mulVec (f j) k.1 = c k := by
        simp [h1]
      linarith
    have hmem : ∀ k : S, f k ∈ LinearMap.range X.mulVecLin := fun k => by
      have hk_pos : 0 < μ k.1 := (Finset.mem_filter.mp k.2).2
      refine ⟨((n : ℝ) * μ k.1)⁻¹ • Xᵀ.mulVec (f k), ?_⟩
      change X.mulVec (((n : ℝ) * μ k.1)⁻¹ • Xᵀ.mulVec (f k)) = f k
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hXX : (X * Xᵀ).mulVec (f k) = (n : ℝ) • A.mulVec (f k) := by
        dsimp only [A]; rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      rw [hXX, hq_eig k.1, smul_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ (mul_pos hn_pos hk_pos).ne', one_smul]
    let spanS : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ (Set.range f)
    have hsub : spanS ≤ LinearMap.range X.mulVecLin :=
      Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hmem k)
    have hfin1 : Module.finrank ℝ spanS = S.card := by
      rw [finrank_span_eq_card hf_li, Fintype.card_coe]
    have hfin2 : Module.finrank ℝ spanS ≤ Module.finrank ℝ (LinearMap.range X.mulVecLin) :=
      Submodule.finrank_mono hsub
    have hfin3 : Module.finrank ℝ (LinearMap.range X.mulVecLin) ≤ Module.finrank ℝ (Fin p → ℝ) :=
      LinearMap.finrank_range_le X.mulVecLin
    have hfin4 : Module.finrank ℝ (Fin p → ℝ) = p := Module.finrank_fin_fun ℝ
    omega
  -- Orthogonal transform `T : ε ↦ Qᵀ ε` preserves `stdGaussMeasure n`!
  let T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun ε => Qᵀ.mulVec ε
      invFun := fun y => Q.mulVec y
      map_add' := fun u v => Matrix.mulVec_add _ u v
      map_smul' := fun r v => Matrix.mulVec_smul _ r v
      left_inv := fun ε => by dsimp only; rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
      right_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec] }
  have hT_norm : ∀ ε : Fin n → ℝ, sqNormVec (T ε) = sqNormVec ε := fun ε => by
    have heq : ∀ w : Fin n → ℝ, sqNormVec w = dotProduct w w := fun w => by
      simp [sqNormVec, dotProduct, sq]
    rw [heq, heq]
    change dotProduct (Qᵀ.mulVec ε) (Qᵀ.mulVec ε) = dotProduct ε ε
    rw [dp_mulVec_tr, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
  set c : ℝ := (p : ℝ) + 2 * Real.sqrt ((p : ℝ) * s) + 2 * s
  have hc_nn : 0 ≤ c := by positivity
  have hsub : {ε : Fin n → ℝ | Real.sqrt (M * c / (n : ℝ)) < euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)} ⊆
      T ⁻¹' {y : Fin n → ℝ | c ≤ ∑ k ∈ S, y k ^ 2} := by
    intro ε hε
    have hsq_lt : M * c / (n : ℝ) < euclNormSq ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) := by
      have h1 : Real.sqrt (M * c / (n : ℝ)) ^ 2 < euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) ^ 2 :=
        pow_lt_pow_left₀ (Set.mem_setOf.mp hε) (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity), euclNorm_sq] at h1
    have hquad : euclNormSq ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) =
        (n : ℝ)⁻¹ * ∑ k : Fin n, μ k * (T ε k) ^ 2 := by
      have h1 : euclNormSq ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) = (n : ℝ)⁻¹ * dotProduct ε (A.mulVec ε) := by
        unfold euclNormSq
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← dp_mulVec_tr, Matrix.mulVec_mulVec]
        dsimp only [A]
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [h1]; congr 1
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dp_mulVec_tr, ← Matrix.mulVec_mulVec]
      simp only [dotProduct, Matrix.mulVec_diagonal, T, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hle_sum : ∑ k : Fin n, μ k * (T ε k) ^ 2 ≤ M * ∑ k ∈ S, (T ε k) ^ 2 := by
      calc ∑ k : Fin n, μ k * (T ε k) ^ 2
          = ∑ k ∈ S, μ k * (T ε k) ^ 2 := by
              refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_).symm
              have h0 : μ k = 0 := by
                have hle0 : μ k ≤ 0 := by
                  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk
                linarith [hμ_nn k]
              simp [h0]
        _ ≤ ∑ k ∈ S, M * (T ε k) ^ 2 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hμ_le k) (sq_nonneg _)
        _ = M * ∑ k ∈ S, (T ε k) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hupper : euclNormSq ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) ≤ (M / (n : ℝ)) * ∑ k ∈ S, (T ε k) ^ 2 := by
      rw [hquad]
      calc (n : ℝ)⁻¹ * ∑ k : Fin n, μ k * (T ε k) ^ 2
          ≤ (n : ℝ)⁻¹ * (M * ∑ k ∈ S, (T ε k) ^ 2) := mul_le_mul_of_nonneg_left hle_sum (inv_nonneg.mpr hn_pos.le)
        _ = (M / (n : ℝ)) * ∑ k ∈ S, (T ε k) ^ 2 := by ring
    have hM_pos : 0 < M := by
      by_contra hM0; push_neg at hM0
      have hMeq : M = 0 := le_antisymm hM0 hM
      rw [hMeq, zero_div, zero_mul] at hupper
      rw [hMeq, zero_mul, zero_div] at hsq_lt
      linarith
    have hdiv_pos : 0 < M / (n : ℝ) := div_pos hM_pos hn_pos
    have hlt' : (M / (n : ℝ)) * c < (M / (n : ℝ)) * ∑ k ∈ S, (T ε k) ^ 2 := by
      have : M * c / (n : ℝ) = (M / (n : ℝ)) * c := by ring
      linarith
    exact le_of_lt (lt_of_mul_lt_mul_left hlt' hdiv_pos.le)
  have hmeas_S : MeasurableSet {y : Fin n → ℝ | c ≤ ∑ k ∈ S, y k ^ 2} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum S fun k _ => (measurable_pi_apply k).pow_const 2)
  calc stdGaussMeasure n {ε | Real.sqrt (M * c / (n : ℝ)) < euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)}
      ≤ stdGaussMeasure n (T ⁻¹' {y | c ≤ ∑ k ∈ S, y k ^ 2}) := measure_mono hsub
    _ = stdGaussMeasure n {y | c ≤ ∑ k ∈ S, y k ^ 2} :=
        hmp.measure_preimage hmeas_S.nullMeasurableSet
    _ ≤ ENNReal.ofReal (Real.exp (-s)) :=
        stdGaussMeasure_chiSq_subset_upper_tail S hScard hs

/-! ### 3. Exact Algebraic Random-Noise Ridge Decomposition -/

/-- **Exact Random-Noise Ridge Bias–Variance Decomposition**:
For `y = X β* + σ ε`, `(Σ + λ I) βPop = Σ β*`, and `(Σhat + λ I) βHat = n⁻¹ Xᵀ y` (`λ > 0`):
1. `‖β* - βPop‖₂ ≤ ‖β*‖₂`;
2. `‖βHat - βPop‖₂ ≤ λ⁻¹ (L_Δ ‖β* - βPop‖₂ + σ ‖n⁻¹ Xᵀ ε‖₂)`;
3. `0 ≤ (βHat - βPop)ᵀ Σ (βHat - βPop) ≤ L_Σ (λ⁻¹ (L_Δ ‖β*‖₂ + σ ‖n⁻¹ Xᵀ ε‖₂))²`. -/
theorem ridge_random_noise_decomp {n p : ℕ}
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hPSD : IsMatrixPSD Sig)
    (X : Matrix (Fin n) (Fin p) ℝ)
    {L L_Δ lam σ : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hLΔ : 0 ≤ L_Δ)
    (hDiff : OpNormLe (sampleCov n p X - Sig) L_Δ) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (βStar βPop βHat : Fin p → ℝ) (ε : Fin n → ℝ)
    (hPop : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar)
    (hHat : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
      (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε)) :
    euclNorm (βStar - βPop) ≤ euclNorm βStar ∧
    euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) ∧
    0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
    dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2 := by
  have hbias_eq : (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (βStar - βPop) =
      lam • βStar := by
    rw [Matrix.mulVec_sub, hPop, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i; simp
  have hbias_le : euclNorm (βStar - βPop) ≤ euclNorm βStar := by
    have h1 := ridge_coercive_norm_le hPSD hlam (βStar - βPop)
    rw [hbias_eq] at h1
    have hsm : euclNorm (lam • βStar) = lam * euclNorm βStar := by
      rw [euclNorm]
      have : euclNormSq (lam • βStar) = lam ^ 2 * euclNormSq βStar := by
        simp only [euclNormSq, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]; rfl
    rw [hsm] at h1
    exact le_of_mul_le_mul_left h1 hlam
  have hrhs_eq : (n : ℝ)⁻¹ • Xᵀ.mulVec (X.mulVec βStar + σ • ε) =
      (sampleCov n p X).mulVec βStar + σ • ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) := by
    rw [Matrix.mulVec_add, smul_add, Matrix.mulVec_smul, smul_comm]
    congr 1; unfold D48WishartRidge.sampleCov; rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]
  have hres_eq : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec (βHat - βPop) =
      (sampleCov n p X - Sig).mulVec (βStar - βPop) + σ • ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) := by
    rw [Matrix.mulVec_sub, hHat, hrhs_eq]
    have hsub_pop : (sampleCov n p X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop =
        (sampleCov n p X - Sig).mulVec βPop + Sig.mulVec βStar := by
      rw [Matrix.sub_mulVec, ← hPop, Matrix.add_mulVec, Matrix.add_mulVec]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsub_pop, Matrix.sub_mulVec]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Matrix.sub_mulVec]; ring
  have htri : ∀ u v : Fin p → ℝ, euclNorm (u + v) ≤ euclNorm u + euclNorm v := fun u v => by
    have hcs := abs_dotProduct_le_euclNorm_mul u v
    have hsq : euclNormSq (u + v) ≤ (euclNorm u + euclNorm v) ^ 2 := by
      have : euclNormSq (u + v) = euclNormSq u + 2 * dotProduct u v + euclNormSq v := by
        simp only [euclNormSq, dotProduct_add, add_dotProduct, dotProduct_comm v u]; ring
      rw [this, add_sq, euclNorm_sq, euclNorm_sq]
      linarith [le_abs_self (dotProduct u v)]
    nlinarith [euclNorm_nonneg (u + v), euclNorm_nonneg u, euclNorm_nonneg v, euclNorm_sq (u + v)]
  have hsm_norm : ∀ (c : ℝ) (v : Fin p → ℝ), 0 ≤ c → euclNorm (c • v) = c * euclNorm v :=
    fun c v hc => by
      rw [euclNorm]
      have : euclNormSq (c • v) = c ^ 2 * euclNormSq v := by
        simp only [euclNormSq, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]; rfl
  have hcoerc := ridge_coercive_norm_le (sampleCov_isPSD X) hlam (βHat - βPop)
  rw [hres_eq] at hcoerc
  have herr_le : euclNorm (βHat - βPop) ≤
      lam⁻¹ * (L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) := by
    have h1 := hcoerc.trans (htri _ _)
    have h2 := hDiff (βStar - βPop)
    have h3 := hsm_norm σ ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) hσ
    have hmul : lam * euclNorm (βHat - βPop) ≤
        L_Δ * euclNorm (βStar - βPop) + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε) := by linarith
    have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam.le)
    rwa [inv_mul_cancel_left₀ hlam.ne'] at this
  have hrisk_nn : 0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) := hPSD _
  have hrisk_le : dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε))) ^ 2 := by
    have herr_star : euclNorm (βHat - βPop) ≤
        lam⁻¹ * (L_Δ * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • Xᵀ.mulVec ε)) :=
      herr_le.trans (mul_le_mul_of_nonneg_left (by nlinarith [hLΔ, hbias_le]) (inv_nonneg.mpr hlam.le))
    have hcs := (le_abs_self _).trans (abs_dotProduct_le_euclNorm_mul (βHat - βPop) (Sig.mulVec (βHat - βPop)))
    have h1 : dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
        L * euclNorm (βHat - βPop) ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hOp (βHat - βPop)) (euclNorm_nonneg (βHat - βPop))
      nlinarith
    have hsq := pow_le_pow_left₀ (euclNorm_nonneg _) herr_star 2
    exact h1.trans (mul_le_mul_of_nonneg_left hsq hL)
  exact ⟨hbias_le, herr_le, hrisk_nn, hrisk_le⟩

/-! ### 4. End-to-End Random-Design Noisy Ridge Concentration (`stdGaussMeasure` Product) -/

private lemma existsUnique_ridge_sol {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hPSD : IsMatrixPSD A) {lam : ℝ} (hlam : 0 < lam) (w : Fin p → ℝ) :
    ∃! β : Fin p → ℝ, (A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec β = w := by
  let M : Matrix (Fin p) (Fin p) ℝ := A + lam • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hinj : Function.Injective M.mulVecLin := fun u v huv => by
    have hzero : M.mulVec (u - v) = 0 := by
      change M.mulVecLin (u - v) = 0; rw [map_sub, huv, sub_self]
    have hle := ridge_coercive_norm_le hPSD hlam (u - v)
    change lam * euclNorm (u - v) ≤ euclNorm (M.mulVec (u - v)) at hle
    rw [hzero, show euclNorm (0 : Fin p → ℝ) = 0 by simp [euclNorm, euclNormSq]] at hle
    have hnorm0 : euclNorm (u - v) = 0 := le_antisymm (by nlinarith) (euclNorm_nonneg _)
    have hsq0 : ∑ i : Fin p, (u - v) i * (u - v) i = 0 := by
      change euclNormSq (u - v) = 0; rw [← euclNorm_sq, hnorm0]; ring
    ext i
    have hi : (u - v) i = 0 := by
      have hterm : (u - v) i * (u - v) i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg ((u - v) j)).mp hsq0 i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hterm
    exact sub_eq_zero.mp hi
  have hsurj : Function.Surjective M.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨β, hβ⟩ := hsurj w
  exact ⟨β, hβ, fun β' hβ' => hinj (hβ'.trans hβ.symm)⟩

/-- **D49 Flagship Theorem (`random_design_ridge_full_hp`)**:
Under the genuine product Gaussian law `(stdGaussMeasure (n * p)).prod (stdGaussMeasure n)` with
random design `X(z) = Z Σ^{1/2}` and independent label noise `y = X(z) β* + σ ε`:
with probability **`≥ 1 - 2 e^{-s_X} - e^{-s_ε}`**, unique `β_pop, β_hat` exist and satisfy:
1. `‖Σhat - Σ‖_op ≤ L_Σ ε_X`;
2. `‖n⁻¹ X(z)ᵀ ε‖₂ ≤ δ_ε = √(L_Σ (1 + ε_X) (p + 2√(p s_ε) + 2 s_ε) / n)` (exact `O(√(p / n))`!);
3. `‖β_hat - β_pop‖₂ ≤ λ⁻¹ (L_Σ ε_X ‖β*‖₂ + σ δ_ε)`;
4. `0 ≤ (β_hat - β_pop)ᵀ Σ (β_hat - β_pop) ≤ L_Σ (λ⁻¹ (L_Σ ε_X ‖β*‖₂ + σ δ_ε))²`! -/
theorem random_design_ridge_full_hp {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {Sig : Matrix (Fin p) (Fin p) ℝ} (hSym : Sig.IsSymm) (hPSD : IsMatrixPSD Sig)
    {L lam σ sX sε : ℝ} (hL : 0 ≤ L) (hOp : OpNormLe Sig L) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hsX : 0 ≤ sX) (hsε : 0 ≤ sε) (βStar : Fin p → ℝ) :
    ∃ B : Matrix (Fin p) (Fin p) ℝ,
      B.IsSymm ∧ B * B = Sig ∧
      let x : ℝ := (p : ℝ) * Real.log 9 + sX
      let εX : ℝ := 2 * (2 * Real.sqrt (x / (n : ℝ)) + 2 * x / (n : ℝ))
      let ηX : ℝ := L * εX
      let δEps : ℝ := Real.sqrt (L * (1 + εX) * ((p : ℝ) + 2 * Real.sqrt ((p : ℝ) * sε) + 2 * sε) / (n : ℝ))
      let Xof : (Fin (n * p) → ℝ) → Matrix (Fin n) (Fin p) ℝ := fun z => matOfVec n p z * B
      let μ := (stdGaussMeasure (n * p)).prod (stdGaussMeasure n)
      ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤
        μ {pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) |
          OpNormLe (sampleCov n p (Xof pair.1) - Sig) ηX ∧
          euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps ∧
          (∃! βPop : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar) ∧
          (∃! βHat : Fin p → ℝ,
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2)) ∧
          (∀ βPop βHat : Fin p → ℝ,
            (Sig + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βPop = Sig.mulVec βStar →
            (sampleCov n p (Xof pair.1) + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec βHat =
              (n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec βStar + σ • pair.2) →
            euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) ∧
            0 ≤ dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ∧
            dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
              L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2)} := by
  obtain ⟨B, hB_symm, hB_sq, hconc⟩ := wishart_anisotropic_opNorm_concentration hn hp hSym hPSD hL hOp hsX
  refine ⟨B, hB_symm, hB_sq, ?_⟩
  intro x εX ηX δEps Xof μ
  let GX : Set (Fin (n * p) → ℝ) := {z | OpNormLe (sampleCov n p (Xof z) - Sig) ηX}
  let Good : Set ((Fin (n * p) → ℝ) × (Fin n → ℝ)) :=
    {pair | pair.1 ∈ GX ∧ euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ δEps}
  have hGX_meas : MeasurableSet GX := by
    have hcont : ∀ (z : Fin (n * p) → ℝ) (v : Fin p → ℝ),
        euclNorm ((sampleCov n p (Xof z) - Sig).mulVec v) ≤ ηX * euclNorm v ↔
          euclNormSq ((sampleCov n p (Xof z) - Sig).mulVec v) ≤ (ηX * euclNorm v) ^ 2 := fun z v => by
      have hnn : 0 ≤ ηX * euclNorm v := mul_nonneg (by positivity) (euclNorm_nonneg v)
      rw [← euclNorm_sq]
      exact ⟨fun h => pow_le_pow_left₀ (euclNorm_nonneg _) h 2,
        fun h => le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hnn h⟩
    have hrat : ∀ z : Fin (n * p) → ℝ, OpNormLe (sampleCov n p (Xof z) - Sig) ηX ↔
        ∀ v : Fin p → ℚ, euclNormSq ((sampleCov n p (Xof z) - Sig).mulVec (fun j => (v j : ℝ))) ≤
          (ηX * euclNorm (fun j => (v j : ℝ))) ^ 2 := fun z => by
      constructor
      · intro h v; exact (hcont z _).mp (h _)
      · intro h v
        by_contra hlt; push_neg at hlt
        set A := sampleCov n p (Xof z) - Sig
        have hcontL : Continuous fun w : Fin p → ℝ => euclNorm (A.mulVec w) := by
          unfold euclNorm euclNormSq dotProduct
          refine Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => ?_)
          have hi : Continuous fun w : Fin p → ℝ => (A.mulVec w) i := by
            simp only [Matrix.mulVec, dotProduct]
            exact continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j)
          exact hi.mul hi
        have hcontR : Continuous fun w : Fin p → ℝ => ηX * euclNorm w := by
          unfold euclNorm euclNormSq dotProduct
          exact continuous_const.mul (Real.continuous_sqrt.comp
            (continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)))
        have hopen : IsOpen {w : Fin p → ℝ | ηX * euclNorm w < euclNorm (A.mulVec w)} :=
          isOpen_lt hcontR hcontL
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen v hlt
        have hexq : ∀ j : Fin p, ∃ q : ℚ, |(q : ℝ) - v j| < δ := fun j => by
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show v j - δ < v j + δ by linarith)
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hexq
        have hq_mem : (fun j => (q j : ℝ)) ∈ Metric.ball v δ := by
          rw [Metric.mem_ball, dist_pi_lt_iff hδ_pos]
          intro j; rw [Real.dist_eq]; exact hq j
        have hq_lt : ηX * euclNorm (fun j => (q j : ℝ)) < euclNorm (A.mulVec (fun j => (q j : ℝ))) :=
          hball hq_mem
        have := (hcont z _).mpr (h q)
        exact not_lt_of_ge this hq_lt
    have hrew : GX = ⋂ v : Fin p → ℚ,
        {z | euclNormSq ((sampleCov n p (Xof z) - Sig).mulVec (fun j => (v j : ℝ))) ≤
          (ηX * euclNorm (fun j => (v j : ℝ))) ^ 2} := by
      ext z; simp only [GX, Set.mem_setOf_eq, Set.mem_iInter, hrat z]
    rw [hrew]
    refine MeasurableSet.iInter fun v => measurableSet_le (Continuous.measurable ?_) measurable_const
    have hX_cont : ∀ i k : Fin p, Continuous fun z : Fin (n * p) → ℝ =>
        (sampleCov n p (Xof z) - Sig) i k := fun i k => by
      simp only [D48WishartRidge.sampleCov, Xof, matOfVec, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
      refine (continuous_const.mul (continuous_finset_sum _ fun r _ => ?_)).sub continuous_const
      refine (continuous_finset_sum _ fun j _ => (continuous_apply (finProdFinEquiv (r, j))).mul continuous_const).mul ?_
      exact continuous_finset_sum _ fun j _ => (continuous_apply (finProdFinEquiv (r, j))).mul continuous_const
    change Continuous fun z : Fin (n * p) → ℝ =>
      ∑ i : Fin p, (∑ k : Fin p, (sampleCov n p (Xof z) - Sig) i k * (v k : ℝ)) *
        (∑ k : Fin p, (sampleCov n p (Xof z) - Sig) i k * (v k : ℝ))
    exact continuous_finset_sum _ fun i _ =>
      (continuous_finset_sum _ fun k _ => (hX_cont i k).mul continuous_const).mul
        (continuous_finset_sum _ fun k _ => (hX_cont i k).mul continuous_const)
  have hnoise_cont : Continuous fun pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) =>
      euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) := by
    have hentry : ∀ i : Fin p, Continuous fun pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) =>
        ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) i := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Xof, matOfVec, Matrix.mul_apply]
      refine continuous_const.mul (continuous_finset_sum _ fun r _ => ?_)
      refine (continuous_finset_sum _ fun j _ =>
        ((continuous_apply (finProdFinEquiv (r, j))).comp continuous_fst).mul continuous_const).mul ?_
      exact (continuous_apply r).comp continuous_snd
    unfold euclNorm euclNormSq dotProduct
    exact Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => (hentry i).mul (hentry i))
  have hGood_meas : MeasurableSet Good :=
    (hGX_meas.preimage measurable_fst).inter
      (measurableSet_le hnoise_cont.measurable measurable_const)
  have hBad_le : μ Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-sX) + Real.exp (-sε)) := by
    let BadNoise : Set ((Fin (n * p) → ℝ) × (Fin n → ℝ)) :=
      {pair | pair.1 ∈ GX ∧ δEps < euclNorm ((n : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2)}
    have hBadN_meas : MeasurableSet BadNoise :=
      (hGX_meas.preimage measurable_fst).inter
        (isOpen_lt continuous_const hnoise_cont).measurableSet
    have hcov : Goodᶜ ⊆ (Prod.fst ⁻¹' GXᶜ) ∪ BadNoise := by
      rintro ⟨z, ε⟩ h
      by_cases hz : z ∈ GX
      · right; refine ⟨hz, ?_⟩
        by_contra hle; push_neg at hle; exact h ⟨hz, hle⟩
      · left; exact hz
    have h1 : μ (Prod.fst ⁻¹' GXᶜ) ≤ ENNReal.ofReal (2 * Real.exp (-sX)) := by
      have heq : (Prod.fst ⁻¹' GXᶜ : Set ((Fin (n * p) → ℝ) × (Fin n → ℝ))) =
          GXᶜ ×ˢ (Set.univ : Set (Fin n → ℝ)) := by ext ⟨z, ε⟩; simp
      rw [heq, Measure.prod_prod, measure_univ, mul_one]
      exact hconc
    have h2 : μ BadNoise ≤ ENNReal.ofReal (Real.exp (-sε)) := by
      have hlint : μ BadNoise =
          ∫⁻ z, ∫⁻ ε, BadNoise.indicator (1 : _ → ℝ≥0∞) (z, ε) ∂(stdGaussMeasure n)
            ∂(stdGaussMeasure (n * p)) := by
        rw [← lintegral_indicator_one hBadN_meas]
        exact MeasureTheory.lintegral_prod _ (measurable_const.indicator hBadN_meas).aemeasurable
      rw [hlint]
      have hpt : ∀ z : Fin (n * p) → ℝ,
          ∫⁻ ε, BadNoise.indicator (1 : _ → ℝ≥0∞) (z, ε) ∂(stdGaussMeasure n) ≤
            ENNReal.ofReal (Real.exp (-sε)) := fun z => by
        by_cases hz : z ∈ GX
        · have hset : (fun ε => BadNoise.indicator (1 : _ → ℝ≥0∞) (z, ε)) =
              {ε | δEps < euclNorm ((n : ℝ)⁻¹ • (Xof z)ᵀ.mulVec ε)}.indicator 1 := by
            funext ε; by_cases h : δEps < euclNorm ((n : ℝ)⁻¹ • (Xof z)ᵀ.mulVec ε) <;>
              simp [BadNoise, hz, h]
          have hmeas_sl : MeasurableSet {ε : Fin n → ℝ | δEps < euclNorm ((n : ℝ)⁻¹ • (Xof z)ᵀ.mulVec ε)} :=
            (isOpen_lt continuous_const (Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ =>
              (continuous_const.mul (continuous_finset_sum _ fun r _ => continuous_const.mul (continuous_apply r))).mul
                (continuous_const.mul (continuous_finset_sum _ fun r _ => continuous_const.mul (continuous_apply r)))))).measurableSet
          rw [hset, lintegral_indicator_one hmeas_sl]
          have hOp_hat : OpNormLe (sampleCov n p (Xof z)) (L * (1 + εX)) := fun v => by
            have htri : ∀ u w : Fin p → ℝ, euclNorm (u + w) ≤ euclNorm u + euclNorm w := fun u w => by
              have hcs := abs_dotProduct_le_euclNorm_mul u w
              have hsq : euclNormSq (u + w) ≤ (euclNorm u + euclNorm w) ^ 2 := by
                have : euclNormSq (u + w) = euclNormSq u + 2 * dotProduct u w + euclNormSq w := by
                  simp only [euclNormSq, dotProduct_add, add_dotProduct, dotProduct_comm w u]; ring
                rw [this, add_sq, euclNorm_sq, euclNorm_sq]; linarith [le_abs_self (dotProduct u w)]
              nlinarith [euclNorm_nonneg (u + w), euclNorm_nonneg u, euclNorm_nonneg w, euclNorm_sq (u + w)]
            have heq : (sampleCov n p (Xof z)).mulVec v =
                (sampleCov n p (Xof z) - Sig).mulVec v + Sig.mulVec v := by
              rw [Matrix.sub_mulVec]; ext i; simp
            rw [heq]
            linarith [htri _ _, hz v, hOp v]
          exact fixed_design_noise_tail hn hp (Xof z) (by positivity) hOp_hat hsε
        · have hzero : (fun ε => BadNoise.indicator (1 : _ → ℝ≥0∞) (z, ε)) = 0 := by
            funext ε; simp [BadNoise, hz]
          rw [hzero, lintegral_zero]; exact zero_le _
      calc ∫⁻ z, ∫⁻ ε, BadNoise.indicator (1 : _ → ℝ≥0∞) (z, ε) ∂(stdGaussMeasure n)
              ∂(stdGaussMeasure (n * p))
          ≤ ∫⁻ _z, ENNReal.ofReal (Real.exp (-sε)) ∂(stdGaussMeasure (n * p)) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (Real.exp (-sε)) := by simp [measure_univ]
    calc μ Goodᶜ
        ≤ μ ((Prod.fst ⁻¹' GXᶜ) ∪ BadNoise) := measure_mono hcov
      _ ≤ μ (Prod.fst ⁻¹' GXᶜ) + μ BadNoise := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * Real.exp (-sX)) + ENNReal.ofReal (Real.exp (-sε)) :=
          add_le_add h1 h2
      _ = ENNReal.ofReal (2 * Real.exp (-sX) + Real.exp (-sε)) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  have hGood_lb : ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε)) ≤ μ Good := by
    have huniv : μ Good + μ Goodᶜ = 1 := by
      have h := measure_add_measure_compl hGood_meas (μ := μ)
      simpa [measure_univ] using h
    have hsub : 1 - μ Goodᶜ ≤ μ Good := by
      rw [← huniv, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one))]
    calc ENNReal.ofReal (1 - 2 * Real.exp (-sX) - Real.exp (-sε))
        = ENNReal.ofReal 1 - ENNReal.ofReal (2 * Real.exp (-sX) + Real.exp (-sε)) := by
            rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
      _ = 1 - ENNReal.ofReal (2 * Real.exp (-sX) + Real.exp (-sε)) := by rw [ENNReal.ofReal_one]
      _ ≤ 1 - μ Goodᶜ := tsub_le_tsub_left hBad_le 1
      _ ≤ μ Good := hsub
  refine hGood_lb.trans (measure_mono ?_)
  rintro ⟨z, ε⟩ ⟨hz, hnoise⟩
  refine ⟨hz, hnoise, existsUnique_ridge_sol hPSD hlam _,
    existsUnique_ridge_sol (sampleCov_isPSD _) hlam _, fun βPop βHat hPop hHat => ?_⟩
  have hd := ridge_random_noise_decomp hPSD (Xof z) hL hOp (by positivity) hz hlam hσ
    βStar βPop βHat ε hPop hHat
  have hmon : lam⁻¹ * (ηX * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • (Xof z)ᵀ.mulVec ε)) ≤
      lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) :=
    mul_le_mul_of_nonneg_left (by nlinarith [hσ, hnoise]) (inv_nonneg.mpr hlam.le)
  have hstar_err : euclNorm (βHat - βPop) ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * δEps) :=
    hd.2.1.trans (mul_le_mul_of_nonneg_left
      (by nlinarith [hd.1, hσ, hnoise, show 0 ≤ ηX by positivity]) (inv_nonneg.mpr hlam.le))
  have hrisk_le : dotProduct (βHat - βPop) (Sig.mulVec (βHat - βPop)) ≤
      L * (lam⁻¹ * (ηX * euclNorm βStar + σ * δEps)) ^ 2 := by
    have hnn_lhs : 0 ≤ lam⁻¹ * (ηX * euclNorm βStar + σ * euclNorm ((n : ℝ)⁻¹ • (Xof z)ᵀ.mulVec ε)) :=
      mul_nonneg (inv_nonneg.mpr hlam.le)
        (add_nonneg (mul_nonneg (by positivity) (euclNorm_nonneg _)) (mul_nonneg hσ (euclNorm_nonneg _)))
    exact hd.2.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn_lhs hmon 2) hL)
  exact ⟨hstar_err, hd.2.2.1, hrisk_le⟩

/-! ### 5. Exact Isotropic Minimax Variance `𝔼[‖n⁻¹ Zᵀ ε‖₂²] = p / n` & Witness -/

private lemma integral_coord_mul_stdGauss {k : ℕ} (i j : Fin k) :
    Integrable (fun z : Fin k → ℝ => z i * z j) (stdGaussMeasure k) ∧
    ∫ z : Fin k → ℝ, z i * z j ∂(stdGaussMeasure k) = if i = j then 1 else 0 := by
  let f : Fin k → ℝ → ℝ := fun r x =>
    if r = i then (if r = j then x ^ 2 * stdGaussPdf1 x else x * stdGaussPdf1 x)
    else (if r = j then x * stdGaussPdf1 x else stdGaussPdf1 x)
  have hf_int : ∀ r : Fin k, Integrable (f r) volume := fun r => by
    dsimp only [f]; split_ifs
    · exact integrable_stdGaussPdf1_mul_sq
    · exact integrable_stdGaussPdf1_mul_self
    · exact integrable_stdGaussPdf1_mul_self
    · exact integrable_stdGaussPdf1
  have hp := pi_prod_integral' f hf_int
  have hrew : (fun z : Fin k → ℝ => stdGaussDensity k z * (z i * z j)) =
      fun z => ∏ r : Fin k, f r (z r) := by
    funext z; unfold stdGaussDensity
    by_cases hij : i = j
    · subst hij
      have : (∏ r : Fin k, f r (z r)) =
          (∏ r : Fin k, if r = i then z r ^ 2 else 1) * ∏ r : Fin k, stdGaussPdf1 (z r) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun r _ => by dsimp only [f]; split_ifs <;> ring
      rw [this, Finset.prod_ite_eq' Finset.univ i (fun r => z r ^ 2)]
      simp [sq]; ring
    · have : (∏ r : Fin k, f r (z r)) =
          (∏ r : Fin k, if r = i then z r else 1) *
          (∏ r : Fin k, if r = j then z r else 1) *
          ∏ r : Fin k, stdGaussPdf1 (z r) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [f]
        by_cases hri : r = i
        · subst hri; simp [hij]
        · by_cases hrj : r = j
          · subst hrj; simp [hri]
          · simp [hri, hrj]
      rw [this, Finset.prod_ite_eq' Finset.univ i (fun r => z r),
          Finset.prod_ite_eq' Finset.univ j (fun r => z r)]
      simp; ring
  have hmeas_d : Measurable (fun z : Fin k → ℝ => ENNReal.ofReal (stdGaussDensity k z)) :=
    ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable k)
  have hint : Integrable (fun z : Fin k → ℝ => z i * z j) (stdGaussMeasure k) := by
    rw [stdGaussMeasure, integrable_withDensity_iff hmeas_d
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hfun : (fun z : Fin k → ℝ => z i * z j * (ENNReal.ofReal (stdGaussDensity k z)).toReal) =
        fun z => ∏ r : Fin k, f r (z r) := by
      funext z
      rw [ENNReal.toReal_ofReal (stdGaussDensity_pos k z).le, mul_comm]
      exact congrFun hrew z
    exact hp.1.congr (ae_of_all _ fun z => (congrFun hfun z).symm)
  have hval : ∫ z : Fin k → ℝ, z i * z j ∂(stdGaussMeasure k) = if i = j then 1 else 0 := by
    rw [stdGaussMeasure, integral_withDensity_eq_integral_toReal_smul hmeas_d
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (stdGaussDensity_pos k _).le, smul_eq_mul]
    rw [hrew, hp.2]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have : ∀ r : Fin k, ∫ x : ℝ, f r x = 1 := fun r => by
        by_cases hr : r = i
        · simp [f, hr, integral_stdGaussPdf1_mul_sq]
        · simp [f, hr, integral_stdGaussPdf1]
      simp [this]
    · simp only [hij, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      dsimp only [f]; simp [hij, integral_stdGaussPdf1_mul_self]
  exact ⟨hint, hval⟩

/-- **Exact Minimax Variance Identity (`∀ n, p ≥ 1`)**:
`𝔼_{(Z, ε) ~ N(0, I_{np}) × N(0, I_n)}[‖(1/n) Zᵀ ε‖₂²] = p / n`. -/
theorem isotropic_cross_term_variance_exact {n p : ℕ} (hn : 1 ≤ n) (_hp : 1 ≤ p) :
    ∫ pair : (Fin (n * p) → ℝ) × (Fin n → ℝ),
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) = (p : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hinner_int : ∀ z : Fin (n * p) → ℝ,
      Integrable (fun ε : Fin n → ℝ => euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p z)ᵀ.mulVec ε))
        (stdGaussMeasure n) ∧
      ∫ ε : Fin n → ℝ, euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p z)ᵀ.mulVec ε)
        ∂(stdGaussMeasure n) = (n : ℝ)⁻¹ ^ 2 * sqNormVec z := fun z => by
    have hrew : (fun ε : Fin n → ℝ => euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p z)ᵀ.mulVec ε)) =
        fun ε => (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin n,
          (matOfVec n p z i j * matOfVec n p z k j) * (ε i * ε k) := by
      funext ε
      simp only [euclNormSq, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        Matrix.transpose_apply]
      rw [show ∑ j : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n, matOfVec n p z i j * ε i) *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, matOfVec n p z k j * ε k) =
          (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, (∑ i : Fin n, matOfVec n p z i j * ε i) *
            (∑ k : Fin n, matOfVec n p z k j * ε k) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    have hint_term : ∀ j : Fin p, ∀ i k : Fin n,
        Integrable (fun ε : Fin n → ℝ => (matOfVec n p z i j * matOfVec n p z k j) * (ε i * ε k))
          (stdGaussMeasure n) := fun j i k => (integral_coord_mul_stdGauss i k).1.const_mul _
    have hint_all : Integrable (fun ε : Fin n → ℝ =>
        (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin n,
          (matOfVec n p z i j * matOfVec n p z k j) * (ε i * ε k)) (stdGaussMeasure n) :=
      (integrable_finset_sum _ fun j _ =>
        integrable_finset_sum _ fun i _ =>
          integrable_finset_sum _ fun k _ => hint_term j i k).const_mul _
    refine ⟨hint_all, ?_⟩
    rw [integral_const_mul, integral_finset_sum _ fun j _ =>
          integrable_finset_sum _ fun i _ =>
            integrable_finset_sum _ fun k _ => hint_term j i k]
    congr 1
    calc ∑ j : Fin p, ∫ ε : Fin n → ℝ, ∑ i : Fin n, ∑ k : Fin n,
            (matOfVec n p z i j * matOfVec n p z k j) * (ε i * ε k) ∂(stdGaussMeasure n)
        = ∑ j : Fin p, ∑ i : Fin n, (matOfVec n p z i j) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ => hint_term j i k]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [integral_finset_sum _ fun k _ => hint_term j i k]
            have hsum_k : ∀ k : Fin n,
                ∫ ε : Fin n → ℝ, (matOfVec n p z i j * matOfVec n p z k j) * (ε i * ε k)
                  ∂(stdGaussMeasure n) = if i = k then (matOfVec n p z i j) ^ 2 else 0 := fun k => by
              rw [integral_const_mul, (integral_coord_mul_stdGauss i k).2]
              split_ifs with h
              · subst h; ring
              · ring
            simp [hsum_k]
      _ = sqNormVec z := by
            unfold sqNormVec matOfVec
            rw [← Fintype.sum_prod_type', Fintype.sum_equiv (Equiv.prodComm (Fin p) (Fin n) |>.trans finProdFinEquiv)
              (fun q => z (finProdFinEquiv (q.2, q.1)) ^ 2) (fun r => z r ^ 2) (fun _ => rfl)]
  have hprod_int : Integrable (fun pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) =>
      euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2))
      ((stdGaussMeasure (n * p)).prod (stdGaussMeasure n)) := by
    have hrew : (fun pair : (Fin (n * p) → ℝ) × (Fin n → ℝ) =>
        euclNormSq ((n : ℝ)⁻¹ • (matOfVec n p pair.1)ᵀ.mulVec pair.2)) =
        fun pair => (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, ∑ i : Fin n, ∑ k : Fin n,
          (pair.1 (finProdFinEquiv (i, j)) * pair.1 (finProdFinEquiv (k, j))) *
            (pair.2 i * pair.2 k) := by
      funext ⟨z, ε⟩
      simp only [euclNormSq, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        Matrix.transpose_apply, matOfVec]
      rw [show ∑ j : Fin p, ((n : ℝ)⁻¹ * ∑ i : Fin n, z (finProdFinEquiv (i, j)) * ε i) *
            ((n : ℝ)⁻¹ * ∑ k : Fin n, z (finProdFinEquiv (k, j)) * ε k) =
          (n : ℝ)⁻¹ ^ 2 * ∑ j : Fin p, (∑ i : Fin n, z (finProdFinEquiv (i, j)) * ε i) *
            (∑ k : Fin n, z (finProdFinEquiv (k, j)) * ε k) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew]
    refine (integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun i _ =>
      integrable_finset_sum _ fun k _ => ?_).const_mul _
    exact (integral_coord_mul_stdGauss (finProdFinEquiv (i, j)) (finProdFinEquiv (k, j))).1.mul_prod
      (integral_coord_mul_stdGauss i k).1
  rw [integral_prod _ hprod_int]
  simp_rw [(hinner_int _).2]
  rw [integral_const_mul]
  have hchi : ∫ z : Fin (n * p) → ℝ, sqNormVec z ∂(stdGaussMeasure (n * p)) = ((n * p : ℕ) : ℝ) := by
    unfold sqNormVec
    have hi : ∀ r : Fin (n * p), Integrable (fun z : Fin (n * p) → ℝ => z r ^ 2)
        (stdGaussMeasure (n * p)) := fun r => by
      simpa only [sq] using (integral_coord_mul_stdGauss r r).1
    rw [integral_finset_sum _ fun r _ => hi r]
    have hv : ∀ r : Fin (n * p), ∫ z : Fin (n * p) → ℝ, z r ^ 2 ∂(stdGaussMeasure (n * p)) = 1 :=
      fun r => by simpa only [sq, ↓reduceIte] using (integral_coord_mul_stdGauss r r).2
    simp [hv]
  rw [hchi, Nat.cast_mul]
  field_simp [hn_pos.ne']

/-- **D49 Concrete Witness (`p = 2, n = 1000, Σ = diag(4, 1), λ = 1, σ = 1, β* = ![1, 0], sX = sε = 2`)**:
1. With probability `≥ 1 - 3 e^{-2}` over `(Z, ε) ~ stdGaussMeasure 2000 × stdGaussMeasure 1000`:
   `‖n⁻¹ Xᵀ ε‖₂ ≤ 1/4` and `‖β_hat - β_pop‖₂ ≤ 9/4` (with unique `β_pop, β_hat`);
2. Exact isotropic cross-term variance is **`2 / 1000 = 1 / 500`**! -/
theorem d49_random_design_ridge_witness :
    let Sig : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    (∫ pair : (Fin (1000 * 2) → ℝ) × (Fin 1000 → ℝ),
      euclNormSq ((1000 : ℝ)⁻¹ • (matOfVec 1000 2 pair.1)ᵀ.mulVec pair.2)
      ∂((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) = 1 / 500) ∧
    (∃ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsSymm ∧ B * B = Sig ∧
      let Xof : (Fin (1000 * 2) → ℝ) → Matrix (Fin 1000) (Fin 2) ℝ := fun z => matOfVec 1000 2 z * B
      ENNReal.ofReal (1 - 3 * Real.exp (-2)) ≤
        ((stdGaussMeasure (1000 * 2)).prod (stdGaussMeasure 1000)) {pair |
          euclNorm ((1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec pair.2) ≤ 1 / 4 ∧
          (∃! βPop : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0]) ∧
          (∃! βHat : Fin 2 → ℝ,
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2)) ∧
          (∀ βPop βHat : Fin 2 → ℝ,
            (Sig + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βPop = Sig.mulVec ![1, 0] →
            (sampleCov 1000 2 (Xof pair.1) + (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec βHat =
              (1000 : ℝ)⁻¹ • (Xof pair.1)ᵀ.mulVec ((Xof pair.1).mulVec ![1, 0] + (1 : ℝ) • pair.2) →
            euclNorm (βHat - βPop) ≤ 9 / 4)}) := by
  intro Sig
  constructor
  · have h := isotropic_cross_term_variance_exact (n := 1000) (p := 2) (by norm_num) (by norm_num)
    norm_num at h ⊢; exact h
  · have hSym : Sig.IsSymm := Matrix.isSymm_diagonal _
    have hPSD : IsMatrixPSD Sig := fun v => by
      simp [Sig, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hOp : OpNormLe Sig 4 := fun v => by
      have hsq : euclNormSq (Sig.mulVec v) ≤ 16 * euclNormSq v := by
        simp [Sig, euclNormSq, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h16 : Real.sqrt (16 : ℝ) = 4 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16] at this
    obtain ⟨B, hB_symm, hB_sq, hmain⟩ := random_design_ridge_full_hp (n := 1000) (p := 2)
      (L := 4) (lam := 1) (σ := 1) (sX := 2) (sε := 2)
      (by norm_num) (by norm_num) hSym hPSD (by norm_num) hOp one_pos zero_le_one
      (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2) ![1, 0]
    refine ⟨B, hB_symm, hB_sq, ?_⟩
    set x : ℝ := (2 : ℝ) * Real.log 9 + 2
    set εX : ℝ := 2 * (2 * Real.sqrt (x / 1000) + 2 * x / 1000)
    set δEps : ℝ := Real.sqrt (4 * (1 + εX) * (2 + 2 * Real.sqrt (2 * 2) + 2 * 2) / 1000)
    have hlog9 : Real.log 9 < 5 / 2 := by
      have h9 : (9 : ℝ) < Real.exp (5 / 2) := by
        have h5 : (81 : ℝ) < Real.exp 5 := by
          have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [this]
          have hp : (5 / 2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
          norm_num at hp; linarith
        have hsq : Real.exp (5 / 2) ^ 2 = Real.exp 5 := by rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (5 / 2)]
      rw [← Real.log_exp (5 / 2)]; exact Real.log_lt_log (by norm_num) h9
    have hx_lt : x < 7 := by dsimp only [x]; linarith
    have hεX_lt : εX < 1 / 2 := by
      have hsq : Real.sqrt (x / 1000) < 1 / 10 := by
        have h10 : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
          rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
        rw [← h10]
        exact Real.sqrt_lt_sqrt (by
          dsimp only [x]; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9); positivity)
          (by linarith)
      dsimp only [εX]; linarith
    have hδ_le : δEps ≤ 1 / 4 := by
      have h4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      have harg : 4 * (1 + εX) * (2 + 2 * Real.sqrt (2 * 2) + 2 * 2) / 1000 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [h4]; nlinarith
      have h14 : Real.sqrt ((1 / 4 : ℝ) ^ 2) = 1 / 4 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      rw [← h14]; exact Real.sqrt_le_sqrt harg
    have hβ_norm : euclNorm (![1, 0] : Fin 2 → ℝ) = 1 := by
      simp [euclNorm, euclNormSq, dotProduct, Fin.sum_univ_two]
    have hprob_eq : ENNReal.ofReal (1 - 3 * Real.exp (-2)) =
        ENNReal.ofReal (1 - 2 * Real.exp (-2) - Real.exp (-2)) := by congr 1; ring
    rw [hprob_eq]
    refine hmain.trans (measure_mono ?_)
    rintro ⟨z, ε⟩ ⟨_, hnoise, hpop, hhat, hbd⟩
    refine ⟨hnoise.trans hδ_le, hpop, hhat, fun βPop βHat hp hh => ?_⟩
    have := (hbd βPop βHat hp hh).1
    rw [hβ_norm] at this
    linarith [hεX_lt, hδ_le]

end TheoryLab.NNSubRiemannian.D49RandomRidge
