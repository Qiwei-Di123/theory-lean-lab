import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D49RandomDesignRidgeNoise

/-!
# D51 (`D-4` | `D47 × D48 × D49`):
# Finite-Sample Bartlett–Long–Lugosi–Tsigler (2020) `λ = 0` Benign Overfitting
# on Genuine Product Gaussian Laws

Closes the `λ = 0` overparameterized interpolation gap left under `FRAMEWORK.md` **`D-4`**,
upgrading `D47`'s Silverstein effective-rank bounds to a **100% finite-sample, non-asymptotic,
`λ = 0` minimum-norm interpolator theorem** on genuine Mathlib Lebesgue-density Gaussian laws:

1. **Weighted Laurent–Massart (2000) Lemma 1 (`stdGaussMeasure`)**:
   - `lintegral_exp_weighted_chiSq`: exact MGF `∫⁻ g, exp(t ∑ w_j g_j²) = exp(-½ ∑ log(1 - 2 t w_j))`.
   - `stdGaussMeasure_weighted_chiSq_upper_tail` & `stdGaussMeasure_weighted_chiSq_lower_tail`:
     exact `e^{-x}` tails at `2√(Q x) + 2 L x` and `-2√(Q x)` (`Q = ∑ w_j²`, `0 ≤ w_j ≤ L`).
   - `psd_quadForm_upper_tail`: for ANY symmetric PSD `B : Matrix (Fin n) (Fin n) ℝ`,
     `ℙ_{ε ~ N(0, I_n)}((1 + 2√s + 2s) tr(B) < εᵀ B ε) ≤ e^{-s}` — **dimension-free (`q`-free)!**

2. **BLT (2020) Lemma 9 — Anisotropic Tail Row-Gram Wishart Sandwich (`r_k(Σ_tail)`)**:
   - `weighted_wishart_row_gram_conc`: for `X₂ = Z₂ diag(√s₂)` (`Z₂ ∈ ℝ^{n × q}`, `0 ≤ s₂_j ≤ L₂`),
     `S_k = ∑ s₂_j`, `Q_k = ∑ s₂_j²`, `x = n log 9 + s`,
     `ℙ(¬ OpNormLe (X₂ X₂ᵀ - S_k I_n) (2(2√(Q_k x) + 2 L₂ x))) ≤ 2 e^{-s}`.
   - `weighted_wishart_row_gram_sandwich`: under `S_k ≥ 256 L₂ (n log 9 + s)`,
     `ℙ(∀ v, (S_k/2)‖v‖² ≤ vᵀ (X₂ X₂ᵀ) v ≤ (3 S_k/2)‖v‖²) ≥ 1 - 2 e^{-s}` (auto-invertible!).

3. **Exact `λ = 0` Minimum-Norm Interpolator & 3-Line Non-Commuting Woodbury Energy Bound**:
   - `min_norm_interpolator_exists_unique`: given `A = X Xᵀ ⪰ c I_n` (`c > 0`), `βhat = Xᵀ A⁻¹ y`
     satisfies `X βhat = y` (exact zero train error!) and is the unique `ℓ₂`-minimum-norm solution.
   - `woodbury_energy_bound`: for `G = Z₁ᵀ A₂⁻¹ Z₁ ⪰ c I_k`, `M = Σ₁^{1/2} G Σ₁^{1/2}`,
     `(I_k + M) y = w` ⇒ **`yᵀ Σ₁ y ≤ c⁻² wᵀ Σ₁⁻¹ w`** (zero commutativity!).

4. **End-to-End Finite-Sample BLT Theorem (`blt_finite_sample_benign_overfitting`)**:
   - On `μ = (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))`,
     for arbitrary positive diagonal spikes `s₁ : Fin k → ℝ`, arbitrary tail `s₂ : Fin q → ℝ`,
     arbitrary spike signal `β₁ : Fin k → ℝ` (`β = (β₁, 0)`), and ANY noise scale `σ ≥ 0`:
     with probability **`≥ 1 - 2 e^{-s₁} - 3 e^{-s₂} - 2 e^{-sε}`**, `A = X Xᵀ` is SPD,
     `βhat = Xᵀ A⁻¹ y` interpolates **all `n` noisy labels (`X βhat = y`)**, and obeys the exact
     finite-sample BLT excess-risk bound (bias `O((S_k²/n²) ∑ β₁_j²/s₁_j)` + variance
     `O(σ² (k/n + n/R_k(Σ)))`)!

5. **Concrete Quantitative Witness (`d51_benign_overfitting_witness`)**:
   - `k = 1, n = 2000, q = 2,000,000, s₁ = ![1], s₂ = fun _ => 1/(2×10⁶), β₁ = ![1], σ = 1`:
     exact `S_k = 1, L₂ = Q_k = 5×10⁻⁷, r_k = R_k = 2×10⁶`, `λ = 0` exact interpolation of `2000`
     noisy labels in `2,000,001` dimensions with excess risk `≤ 1` and probability `≥ 1 - 7 e^{-2} > 0`!
-/

open scoped BigOperators Matrix ENNReal
open MeasureTheory
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.D47AnisoPriorBLT
open TheoryLab.NNSubRiemannian.D48WishartRidge
open TheoryLab.NNSubRiemannian.D49RandomRidge

namespace TheoryLab.NNSubRiemannian.D51BenignOverfitting

/-! ### 1. Weighted Laurent–Massart (2000) Lemma 1 & Dimension-Free PSD Quadratic Tail -/

private lemma integrable_and_integral_exp_sq_pdf1 {t : ℝ} (ht : t < 1 / 2) :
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

private lemma pi_prod_int {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) :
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

/-- Exact weighted `χ²` MGF under `stdGaussMeasure q` for arbitrary weights `w : Fin q → ℝ`. -/
theorem lintegral_exp_weighted_chiSq {q : ℕ} (w : Fin q → ℝ) {t : ℝ}
    (ht : ∀ j : Fin q, t * w j < 1 / 2) :
    ∫⁻ z : Fin q → ℝ, ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2)) ∂stdGaussMeasure q =
      ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j))) := by
  have hf : ∀ j : Fin q, Integrable (fun x : ℝ => Real.exp ((t * w j) * x ^ 2) * stdGaussPdf1 x) volume ∧
      ∫ x : ℝ, Real.exp ((t * w j) * x ^ 2) * stdGaussPdf1 x =
        Real.exp (-(1 / 2 : ℝ) * Real.log (1 - 2 * t * w j)) := fun j => by
    have h := integrable_and_integral_exp_sq_pdf1 (ht j)
    refine ⟨h.1, ?_⟩
    rw [h.2]; congr 3; ring
  have hp := pi_prod_int (fun j x => Real.exp ((t * w j) * x ^ 2) * stdGaussPdf1 x) (fun j => (hf j).1)
  have hmeas_d : Measurable (fun z : Fin q → ℝ => ENNReal.ofReal (stdGaussDensity q z)) :=
    ENNReal.measurable_ofReal.comp (stdGaussDensity_measurable q)
  have hmeas_e : Measurable (fun z : Fin q → ℝ =>
      ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).pow_const 2))))
  rw [stdGaussMeasure, lintegral_withDensity_eq_lintegral_mul _ hmeas_d hmeas_e]
  have hfun : ((fun z : Fin q → ℝ => ENNReal.ofReal (stdGaussDensity q z)) *
      (fun z : Fin q → ℝ => ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2)))) =
      fun z => ENNReal.ofReal (∏ j : Fin q, Real.exp ((t * w j) * z j ^ 2) * stdGaussPdf1 (z j)) := by
    funext z; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (stdGaussDensity_pos q z).le]
    congr 1
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have hsum : ∑ j : Fin q, (t * w j) * z j ^ 2 = t * ∑ j : Fin q, w j * z j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    change stdGaussDensity q z * _ = _ * stdGaussDensity q z
    ring
  rw [hfun, ← ofReal_integral_eq_lintegral_ofReal hp.1
    (ae_of_all _ fun z => Finset.prod_nonneg fun j _ =>
      mul_nonneg (Real.exp_pos _).le (stdGaussPdf1_pos _).le), hp.2]
  congr 1
  simp only [(hf _).2, ← Real.exp_sum, ← Finset.mul_sum]

/-- **Weighted Laurent–Massart Upper Tail** (Lemma 1 of Laurent & Massart, 2000) on `stdGaussMeasure q`. -/
theorem stdGaussMeasure_weighted_chiSq_upper_tail {q : ℕ} (w : Fin q → ℝ) {L x : ℝ}
    (hL : 0 ≤ L) (hw0 : ∀ j, 0 ≤ w j) (hwL : ∀ j, w j ≤ L) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro S Q
  by_cases hx0 : x = 0
  · subst hx0; simpa using prob_le_one (μ := stdGaussMeasure q)
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hQ0 : Q = 0
  · have hwz : ∀ j : Fin q, w j = 0 := fun j => by
      have hle := Finset.single_le_sum (f := fun i : Fin q => w i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hSz : S = 0 := Finset.sum_eq_zero fun j _ => hwz j
    have hempty : {z : Fin q → ℝ |
        2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} = ∅ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt, hQ0, zero_mul,
        Real.sqrt_zero, mul_zero, zero_add, hSz, sub_zero, hwz, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hL) hx_pos.le
    rw [hempty, measure_empty]; exact zero_le _
  have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
  have hL_pos : 0 < L := by
    by_contra h; push_neg at h
    have hL0 : L = 0 := le_antisymm h hL
    have hwz : ∀ j : Fin q, w j = 0 := fun j => le_antisymm (hL0 ▸ hwL j) (hw0 j)
    have : Q = 0 := Finset.sum_eq_zero fun j _ => by simp [hwz j]
    linarith
  set u : ℝ := Real.sqrt (x / Q)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hx_pos hQ_pos)
  have hu_sq : u ^ 2 = x / Q := Real.sq_sqrt (div_nonneg hx_pos.le hQ_pos.le)
  set t : ℝ := u / (1 + 2 * L * u)
  have hden_pos : 0 < 1 + 2 * L * u := by positivity
  have ht_pos : 0 < t := div_pos hu_pos hden_pos
  have htL_lt : t * L < 1 / 2 := by
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have htw_lt : ∀ j : Fin q, t * w j < 1 / 2 := fun j =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hwL j) ht_pos.le) htL_lt
  set c : ℝ := S + 2 * Real.sqrt (Q * x) + 2 * L * x
  have hsub : {z : Fin q → ℝ | 2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S} ⊆
      {z : Fin q → ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
        ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2))} := fun z hz =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by dsimp only [c]; linarith [Set.mem_setOf.mp hz]) ht_pos.le))
  have hmeas_e : AEMeasurable (fun z : Fin q → ℝ =>
      ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2))) (stdGaussMeasure q) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).pow_const 2))))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_e (ENNReal.ofReal (Real.exp (t * c)))
  rw [lintegral_exp_weighted_chiSq w htw_lt] at hmarkov
  have hcgf_sum : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j) - t * S ≤
      t ^ 2 * Q / (1 - 2 * t * L) := by
    have hsum_eq : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j) - t * S =
        ∑ j : Fin q, (-(1 / 2 : ℝ) * Real.log (1 - 2 * (t * w j)) - (t * w j)) := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    have hterm : ∀ j : Fin q,
        -(1 / 2 : ℝ) * Real.log (1 - 2 * (t * w j)) - (t * w j) ≤
          (t * w j) ^ 2 / (1 - 2 * t * L) := fun j => by
      have h1 := M56.lecam_poisson_stein_and_laurent_massart.2.2.2.1
        (d := 1) (t := t * w j) zero_le_one (mul_nonneg ht_pos.le (hw0 j)) (htw_lt j)
      have hden_j : 1 - 2 * t * L ≤ 1 - 2 * (t * w j) := by
        have := mul_le_mul_of_nonneg_left (hwL j) ht_pos.le; linarith
      have hpos_L : 0 < 1 - 2 * t * L := by linarith
      calc -(1 / 2 : ℝ) * Real.log (1 - 2 * (t * w j)) - (t * w j)
          ≤ (t * w j) ^ 2 / (1 - 2 * (t * w j)) := by simpa only [one_mul] using h1
        _ ≤ (t * w j) ^ 2 / (1 - 2 * t * L) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hpos_L hden_j
    calc ∑ j : Fin q, (-(1 / 2 : ℝ) * Real.log (1 - 2 * (t * w j)) - (t * w j))
        ≤ ∑ j : Fin q, (t * w j) ^ 2 / (1 - 2 * t * L) := Finset.sum_le_sum fun j _ => hterm j
      _ = t ^ 2 * Q / (1 - 2 * t * L) := by
          dsimp only [Q]; rw [← Finset.sum_div, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun j _ => by ring
  have hsqrt : Real.sqrt (Q * x) = Q * u := by
    have h : Q * x = (Q * u) ^ 2 := by rw [mul_pow, hu_sq]; field_simp [hQ_pos.ne']
    rw [h, Real.sqrt_sq (by positivity)]
  have hx_eq : x = Q * u ^ 2 := by rw [hu_sq]; field_simp [hQ_pos.ne']
  have h1m : 1 - 2 * t * L = 1 / (1 + 2 * L * u) := by
    dsimp only [t]; field_simp [hden_pos.ne']; ring
  have ht2 : t ^ 2 * Q / (1 - 2 * t * L) = x / (1 + 2 * L * u) := by
    rw [h1m]; dsimp only [t]; field_simp [hden_pos.ne']; rw [hx_eq]; ring
  have htc : t * (2 * Real.sqrt (Q * x) + 2 * L * x) = x * (2 + 2 * L * u) / (1 + 2 * L * u) := by
    rw [hsqrt]; dsimp only [t]; rw [hx_eq]; field_simp [hden_pos.ne']
  have hcomb : x / (1 + 2 * L * u) - x * (2 + 2 * L * u) / (1 + 2 * L * u) = -x := by
    field_simp [hden_pos.ne']; ring
  have hexp_le : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j) - t * c ≤ -x := by
    have hc_split : t * c = t * S + t * (2 * Real.sqrt (Q * x) + 2 * L * x) := by dsimp only [c]; ring
    linarith [hcgf_sum, ht2, htc, hcomb, hc_split]
  calc stdGaussMeasure q {z | 2 * Real.sqrt (Q * x) + 2 * L * x < (∑ j : Fin q, w j * z j ^ 2) - S}
      ≤ stdGaussMeasure q {z | ENNReal.ofReal (Real.exp (t * c)) ≤
          ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2))} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-(t * c))) *
          (ENNReal.ofReal (Real.exp (t * c)) *
            stdGaussMeasure q {z | ENNReal.ofReal (Real.exp (t * c)) ≤
              ENNReal.ofReal (Real.exp (t * ∑ j : Fin q, w j * z j ^ 2))}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * c))) *
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j))) :=
        mul_le_mul_right hmarkov _
    _ = ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * t * w j) - t * c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (-x)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-- **Weighted Laurent–Massart Lower Tail** (Lemma 1 of Laurent & Massart, 2000) on `stdGaussMeasure q`. -/
theorem stdGaussMeasure_weighted_chiSq_lower_tail {q : ℕ} (w : Fin q → ℝ) {x : ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure q {z : Fin q → ℝ |
      (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro S Q
  by_cases hx0 : x = 0
  · subst hx0; simpa using prob_le_one (μ := stdGaussMeasure q)
  have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hQ0 : Q = 0
  · have hwz : ∀ j : Fin q, w j = 0 := fun j => by
      have hle := Finset.single_le_sum (f := fun i : Fin q => w i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hSz : S = 0 := Finset.sum_eq_zero fun j _ => hwz j
    have hempty : {z : Fin q → ℝ |
        (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} = ∅ := by
      ext z; simp [hQ0, hSz, hwz]
    rw [hempty, measure_empty]; exact zero_le _
  have hQ_pos : 0 < Q := lt_of_le_of_ne hQ_nn (Ne.symm hQ0)
  set t : ℝ := Real.sqrt (x / Q)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hx_pos hQ_pos)
  have ht_sq : t ^ 2 = x / Q := Real.sq_sqrt (div_nonneg hx_pos.le hQ_pos.le)
  have htw_lt : ∀ j : Fin q, (-t) * w j < 1 / 2 := fun j => by
    have : (-t) * w j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (hw0 j)
    linarith
  set c : ℝ := 2 * Real.sqrt (Q * x) - S
  have hsub : {z : Fin q → ℝ | (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)} ⊆
      {z : Fin q → ℝ | ENNReal.ofReal (Real.exp (t * c)) ≤
        ENNReal.ofReal (Real.exp ((-t) * ∑ j : Fin q, w j * z j ^ 2))} := fun z hz =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      have hz' : ∑ j : Fin q, w j * z j ^ 2 ≤ -c := by dsimp only [c]; linarith [Set.mem_setOf.mp hz]
      have := mul_le_mul_of_nonneg_left hz' ht_pos.le
      linarith))
  have hmeas_e : AEMeasurable (fun z : Fin q → ℝ =>
      ENNReal.ofReal (Real.exp ((-t) * ∑ j : Fin q, w j * z j ^ 2))) (stdGaussMeasure q) :=
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((measurable_pi_apply j).pow_const 2))))).aemeasurable
  have hmarkov := mul_meas_ge_le_lintegral₀ hmeas_e (ENNReal.ofReal (Real.exp (t * c)))
  rw [lintegral_exp_weighted_chiSq w htw_lt] at hmarkov
  have hcgf_sum : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * (-t) * w j) + t * S ≤ t ^ 2 * Q := by
    have hsum_eq : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * (-t) * w j) + t * S =
        ∑ j : Fin q, (-(1 / 2 : ℝ) * Real.log (1 + 2 * (t * w j)) + (t * w j)) := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by congr 3; ring
    rw [hsum_eq]
    calc ∑ j : Fin q, (-(1 / 2 : ℝ) * Real.log (1 + 2 * (t * w j)) + (t * w j))
        ≤ ∑ j : Fin q, (t * w j) ^ 2 := Finset.sum_le_sum fun j _ => by
          simpa only [one_mul] using M56.lecam_poisson_stein_and_laurent_massart.2.2.2.2.1
            (d := 1) (t := t * w j) zero_le_one (mul_nonneg ht_pos.le (hw0 j))
      _ = t ^ 2 * Q := by dsimp only [Q]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have hsqrt : t * Real.sqrt (Q * x) = x := by
    have h : (x / Q) * (Q * x) = x ^ 2 := by field_simp [hQ_pos.ne']
    rw [← Real.sqrt_mul (div_nonneg hx_pos.le hQ_pos.le), h, Real.sqrt_sq hx_pos.le]
  have ht2Q : t ^ 2 * Q = x := by rw [ht_sq]; field_simp [hQ_pos.ne']
  have hexp_le : -(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * (-t) * w j) - t * c ≤ -x := by
    have hc_split : t * c = 2 * x - t * S := by dsimp only [c]; linarith [hsqrt]
    linarith [hcgf_sum, ht2Q, hc_split]
  calc stdGaussMeasure q {z | (∑ j : Fin q, w j * z j ^ 2) - S < -2 * Real.sqrt (Q * x)}
      ≤ stdGaussMeasure q {z | ENNReal.ofReal (Real.exp (t * c)) ≤
          ENNReal.ofReal (Real.exp ((-t) * ∑ j : Fin q, w j * z j ^ 2))} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-(t * c))) *
          (ENNReal.ofReal (Real.exp (t * c)) *
            stdGaussMeasure q {z | ENNReal.ofReal (Real.exp (t * c)) ≤
              ENNReal.ofReal (Real.exp ((-t) * ∑ j : Fin q, w j * z j ^ 2))}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(t * c))) *
          ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * (-t) * w j))) :=
        mul_le_mul_right hmarkov _
    _ = ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin q, Real.log (1 - 2 * (-t) * w j) - t * c)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    _ ≤ ENNReal.ofReal (Real.exp (-x)) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp_le)

/-- **Dimension-Free PSD Quadratic Form Tail**:
For ANY real symmetric PSD matrix `B : Matrix (Fin n) (Fin n) ℝ` and ANY `s ≥ 0`:
`ℙ_{ε ~ N(0, I_n)}((1 + 2√s + 2s) tr(B) < εᵀ B ε) ≤ e^{-s}`! -/
theorem psd_quadForm_upper_tail {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB_symm : B.IsSymm) (hB_psd : ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (B.mulVec v))
    {s : ℝ} (hs : 0 ≤ s) :
    stdGaussMeasure n {ε : Fin n → ℝ |
      (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  have hH : B.IsHermitian := hB_symm
  let Q : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hH.eigenvalues
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : B = Q * Matrix.diagonal μ * Qᵀ := by
    have hs' := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs'
    change B = Q * Matrix.diagonal (RCLike.ofReal ∘ μ) * Qᴴ at hs'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs'
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i => by
    let v : Fin n → ℝ := Q.mulVec (Pi.single i 1)
    have hv := hB_psd v
    have hBv : B.mulVec v = μ i • v := by
      dsimp only [v]
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have : Qᵀ.mulVec (Q.mulVec (Pi.single i 1)) = Pi.single i 1 := by
        rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      have hdiag_e : (Matrix.diagonal μ).mulVec (Pi.single i (1 : ℝ) : Fin n → ℝ) = μ i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
        ext k; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; split_ifs with hk; exact congrArg μ hk; rfl
      rw [this, hdiag_e, Matrix.mulVec_smul]
    rw [hBv, dotProduct_smul, smul_eq_mul] at hv
    have hvv : dotProduct v v = 1 := by
      dsimp only [v]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    rwa [hvv, mul_one] at hv
  have htr : Matrix.trace B = ∑ i : Fin n, μ i := by
    rw [hspec, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ2, Matrix.one_mul, Matrix.trace_diagonal]
  have htr_nn : 0 ≤ Matrix.trace B := htr ▸ Finset.sum_nonneg fun i _ => hμ_nn i
  have hμ_le_tr : ∀ i : Fin n, μ i ≤ Matrix.trace B := fun i =>
    htr ▸ Finset.single_le_sum (fun j _ => hμ_nn j) (Finset.mem_univ i)
  have hQsum_le : ∑ i : Fin n, μ i ^ 2 ≤ (Matrix.trace B) ^ 2 := by
    rw [htr, sq]
    calc ∑ i : Fin n, μ i ^ 2 = ∑ i : Fin n, μ i * μ i := Finset.sum_congr rfl fun i _ => sq _
      _ ≤ ∑ i : Fin n, μ i * (∑ j : Fin n, μ j) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htr ▸ hμ_le_tr i) (hμ_nn i)
      _ = (∑ i : Fin n, μ i) * (∑ j : Fin n, μ j) := by rw [← Finset.sum_mul]
  let T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun ε => Qᵀ.mulVec ε
      invFun := fun g => Q.mulVec g
      map_add' := fun a b => Matrix.mulVec_add _ _ _
      map_smul' := fun c a => Matrix.mulVec_smul _ _ _
      left_inv := fun ε => by dsimp only; rw [Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
      right_inv := fun g => by dsimp only; rw [Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec] }
  have hT_norm : ∀ ε : Fin n → ℝ, sqNormVec (T ε) = sqNormVec ε := fun ε => by
    have h1 : sqNormVec (T ε) = dotProduct (Qᵀ.mulVec ε) (Qᵀ.mulVec ε) := by
      simp [sqNormVec, dotProduct, T, sq]
    have h2 : sqNormVec ε = dotProduct ε ε := by simp [sqNormVec, dotProduct, sq]
    rw [h1, h2, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
  have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
  have hquad : ∀ ε : Fin n → ℝ, dotProduct ε (B.mulVec ε) = ∑ i : Fin n, μ i * (T ε i) ^ 2 := fun ε => by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have htr' : dotProduct ε (Q.mulVec ((Matrix.diagonal μ).mulVec (Qᵀ.mulVec ε))) =
        dotProduct (Qᵀ.mulVec ε) ((Matrix.diagonal μ).mulVec (Qᵀ.mulVec ε)) := by
      rw [Matrix.dotProduct_mulVec]
      congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [htr']
    simp [dotProduct, Matrix.mulVec_diagonal, T]; exact Finset.sum_congr rfl fun i _ => by ring
  let E : Set (Fin n → ℝ) := {g : Fin n → ℝ |
    2 * Real.sqrt ((∑ i : Fin n, μ i ^ 2) * s) + 2 * Matrix.trace B * s <
      (∑ i : Fin n, μ i * g i ^ 2) - ∑ i : Fin n, μ i}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      ((Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).pow_const 2)).sub_const _)
  have hsub : {ε : Fin n → ℝ | (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)} ⊆
      T ⁻¹' E := fun ε hε => by
    simp only [Set.mem_preimage, E, Set.mem_setOf_eq]
    have hsq_le : Real.sqrt ((∑ i : Fin n, μ i ^ 2) * s) ≤ Real.sqrt s * Matrix.trace B := by
      rw [show Real.sqrt s * Matrix.trace B = Real.sqrt ((Matrix.trace B) ^ 2 * s) by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htr_nn]; ring]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hQsum_le hs)
    rw [← hquad ε, ← htr]
    linarith [Set.mem_setOf.mp hε]
  calc stdGaussMeasure n {ε | (1 + 2 * Real.sqrt s + 2 * s) * Matrix.trace B < dotProduct ε (B.mulVec ε)}
      ≤ stdGaussMeasure n (T ⁻¹' E) := measure_mono hsub
    _ = stdGaussMeasure n E := hmp.measure_preimage hE_meas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (Real.exp (-s)) :=
        stdGaussMeasure_weighted_chiSq_upper_tail μ htr_nn hμ_nn hμ_le_tr hs

/-! ### 2. Anisotropic Tail Row-Gram Wishart Sandwich (BLT 2020 Lemma 9) -/

/-- Exact weighted row-0 quadratic tail on `stdGaussMeasure (n * q)` (zero marginalization overhead). -/
private lemma stdGaussMeasure_weighted_row0_tail {n q : ℕ} (hn : 1 ≤ n)
    (w : Fin q → ℝ) {L x : ℝ} (hL : 0 ≤ L) (hw0 : ∀ j, 0 ≤ w j) (hwL : ∀ j, w j ≤ L) (hx : 0 ≤ x) :
    let S := ∑ j : Fin q, w j
    let Q := ∑ j : Fin q, w j ^ 2
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      2 * Real.sqrt (Q * x) + 2 * L * x <
        |(∑ j : Fin q, w j * (matOfVec n q z ⟨0, hn⟩ j) ^ 2) - S|} ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  intro S Q
  let wf : Fin (n * q) → ℝ := fun k => if (finProdFinEquiv.symm k).1 = ⟨0, hn⟩ then w (finProdFinEquiv.symm k).2 else 0
  have hwf0 : ∀ k, 0 ≤ wf k := fun k => by dsimp only [wf]; split_ifs; exact hw0 _; norm_num
  have hwfL : ∀ k, wf k ≤ L := fun k => by dsimp only [wf]; split_ifs; exact hwL _; exact hL
  have hsum_wf : ∑ k : Fin (n * q), wf k = S := by
    rw [show ∑ k : Fin (n * q), wf k = ∑ p : Fin n × Fin q, wf (finProdFinEquiv p) from
      (Equiv.sum_comp finProdFinEquiv wf).symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [wf, Equiv.symm_apply_apply, ↓reduceIte, S]
    · intro i _ hi; simp only [wf, Equiv.symm_apply_apply, hi, ↓reduceIte, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_wf2 : ∑ k : Fin (n * q), wf k ^ 2 = Q := by
    rw [show ∑ k : Fin (n * q), wf k ^ 2 = ∑ p : Fin n × Fin q, wf (finProdFinEquiv p) ^ 2 from
      (Equiv.sum_comp finProdFinEquiv (fun k => wf k ^ 2)).symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [wf, Equiv.symm_apply_apply, ↓reduceIte, Q]
    · intro i _ hi; simp only [wf, Equiv.symm_apply_apply, hi, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_z : ∀ z : Fin (n * q) → ℝ,
      ∑ k : Fin (n * q), wf k * z k ^ 2 = ∑ j : Fin q, w j * (matOfVec n q z ⟨0, hn⟩ j) ^ 2 := fun z => by
    rw [show ∑ k : Fin (n * q), wf k * z k ^ 2 =
        ∑ p : Fin n × Fin q, wf (finProdFinEquiv p) * z (finProdFinEquiv p) ^ 2 from
      (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp only [wf, Equiv.symm_apply_apply, ↓reduceIte, matOfVec]
    · intro i _ hi; simp only [wf, Equiv.symm_apply_apply, hi, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hu := stdGaussMeasure_weighted_chiSq_upper_tail wf hL hwf0 hwfL hx
  have hl := stdGaussMeasure_weighted_chiSq_lower_tail wf hwf0 hx
  dsimp only at hu hl
  rw [hsum_wf, hsum_wf2] at hu hl
  have hsub : {z : Fin (n * q) → ℝ |
        2 * Real.sqrt (Q * x) + 2 * L * x <
          |(∑ j : Fin q, w j * (matOfVec n q z ⟨0, hn⟩ j) ^ 2) - S|} ⊆
      {z : Fin (n * q) → ℝ | 2 * Real.sqrt (Q * x) + 2 * L * x < (∑ k, wf k * z k ^ 2) - S} ∪
      {z : Fin (n * q) → ℝ | (∑ k, wf k * z k ^ 2) - S < -2 * Real.sqrt (Q * x)} := fun z hz => by
    rw [Set.mem_setOf_eq, ← hsum_z z, lt_abs] at hz
    rcases hz with h1 | h2
    · exact Or.inl h1
    · right; change (∑ k, wf k * z k ^ 2) - S < -2 * Real.sqrt (Q * x)
      have hnn : 0 ≤ 2 * L * x := mul_nonneg (mul_nonneg (by norm_num) hL) hx; linarith
  calc _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-x)) + ENNReal.ofReal (Real.exp (-x)) := add_le_add hu hl
    _ = ENNReal.ofReal (2 * Real.exp (-x)) := by
        rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring

private lemma row_rotate_equiv_mp {n q : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQtQ : Qᵀ * Q = 1) (hQQt : Q * Qᵀ = 1) :
    ∃ T : (Fin (n * q) → ℝ) ≃ₗ[ℝ] (Fin (n * q) → ℝ),
      (∀ z k, T z k = (Qᵀ * matOfVec n q z) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) ∧
      MeasurePreserving T (stdGaussMeasure (n * q)) (stdGaussMeasure (n * q)) := by
  let Tfun : (Fin (n * q) → ℝ) → (Fin (n * q) → ℝ) := fun z k =>
    (Qᵀ * matOfVec n q z) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  let Tinv : (Fin (n * q) → ℝ) → (Fin (n * q) → ℝ) := fun z k =>
    (Q * matOfVec n q z) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hT_lin : ∀ (c : ℝ) (z₁ z₂ : Fin (n * q) → ℝ), Tfun (c • z₁ + z₂) = c • Tfun z₁ + Tfun z₂ :=
    fun c z₁ z₂ => by
      funext k; dsimp only [Tfun, matOfVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  let T : (Fin (n * q) → ℝ) ≃ₗ[ℝ] (Fin (n * q) → ℝ) :=
    { toFun := Tfun
      invFun := Tinv
      map_add' := fun z₁ z₂ => by simpa using hT_lin 1 z₁ z₂
      map_smul' := fun c z => by
        have h0 : Tfun 0 = 0 := by funext k; simp [Tfun, matOfVec, Matrix.mul_apply]
        simpa [h0] using hT_lin c z 0
      left_inv := fun z => by
        funext k; dsimp only [Tinv, Tfun]
        have hmat : matOfVec n q (fun k' =>
            (Qᵀ * matOfVec n q z) (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2) =
            Qᵀ * matOfVec n q z := by ext i j; simp [matOfVec]
        rw [hmat, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
        dsimp only [matOfVec]; rw [finProdFinEquiv.apply_symm_apply]
      right_inv := fun z => by
        funext k; dsimp only [Tinv, Tfun]
        have hmat : matOfVec n q (fun k' =>
            (Q * matOfVec n q z) (finProdFinEquiv.symm k').1 (finProdFinEquiv.symm k').2) =
            Q * matOfVec n q z := by ext i j; simp [matOfVec]
        rw [hmat, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
        dsimp only [matOfVec]; rw [finProdFinEquiv.apply_symm_apply] }
  have hT_norm : ∀ z, sqNormVec (T z) = sqNormVec z := fun z => by
    have hl : sqNormVec (T z) = Matrix.trace ((Qᵀ * matOfVec n q z)ᵀ * (Qᵀ * matOfVec n q z)) := by
      unfold sqNormVec Matrix.trace
      rw [show ∑ k : Fin (n * q), (T z k) ^ 2 = ∑ p : Fin n × Fin q, (T z (finProdFinEquiv p)) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
      simp only [T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Tfun,
        Equiv.symm_apply_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _
    have hr : sqNormVec z = Matrix.trace ((matOfVec n q z)ᵀ * matOfVec n q z) := by
      unfold sqNormVec Matrix.trace
      rw [show ∑ k : Fin (n * q), (z k) ^ 2 = ∑ p : Fin n × Fin q, (z (finProdFinEquiv p)) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
      simp only [matOfVec, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sq _
    rw [hl, hr, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q Qᵀ, hQQt, Matrix.one_mul]
  exact ⟨T, fun _ _ => rfl, orthEquiv_measurePreserving_stdGauss T hT_norm⟩

private lemma weighted_row_gram_unit_tail {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ x : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hx : 0 ≤ x) (u : Fin n → ℝ) (hu_sq : sqNormVec u = 1) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let t := 2 * Real.sqrt (Q_k * x) + 2 * L₂ * x
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      t < |dotProduct u ((X₂ * X₂ᵀ - S_k • 1).mulVec u)|} ≤
      ENNReal.ofReal (2 * Real.exp (-x)) := by
  intro S_k Q_k t
  obtain ⟨Q, hQtQ, hQQt, hQe0⟩ := exists_orth_map_e0_to_unit hn hu_sq
  obtain ⟨T, hT_coe, hmp⟩ := row_rotate_equiv_mp Q hQtQ hQQt
  have hquad_eq : ∀ z : Fin (n * q) → ℝ,
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      dotProduct u ((X₂ * X₂ᵀ - S_k • 1).mulVec u) =
        (∑ j : Fin q, s₂ j * (matOfVec n q (T z) ⟨0, hn⟩ j) ^ 2) - S_k := fun z => by
    intro X₂
    have huu : dotProduct u u = 1 := by simpa [sqNormVec, dotProduct, sq] using hu_sq
    have hsub_q : dotProduct u ((X₂ * X₂ᵀ - S_k • 1).mulVec u) =
        dotProduct u ((X₂ * X₂ᵀ).mulVec u) - S_k := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, huu, mul_one]
    rw [hsub_q]; congr 1
    have h1 : dotProduct u ((X₂ * X₂ᵀ).mulVec u) = dotProduct (X₂ᵀ.mulVec u) (X₂ᵀ.mulVec u) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [h1]
    have hrow : ∀ j : Fin q, (X₂ᵀ.mulVec u) j = Real.sqrt (s₂ j) * matOfVec n q (T z) ⟨0, hn⟩ j := fun j => by
      dsimp only [X₂, matOfVec]
      rw [hT_coe, Equiv.symm_apply_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hQi : Q i ⟨0, hn⟩ = u i := by
        have := congr_fun hQe0 i
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at this
        exact this
      rw [hQi]; ring
    simp only [dotProduct, hrow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (s₂ j) * Real.sqrt (s₂ j) = s₂ j := Real.mul_self_sqrt (hs0 j)
    calc (Real.sqrt (s₂ j) * matOfVec n q (T z) ⟨0, hn⟩ j) *
          (Real.sqrt (s₂ j) * matOfVec n q (T z) ⟨0, hn⟩ j)
        = (Real.sqrt (s₂ j) * Real.sqrt (s₂ j)) * (matOfVec n q (T z) ⟨0, hn⟩ j) ^ 2 := by ring
      _ = s₂ j * (matOfVec n q (T z) ⟨0, hn⟩ j) ^ 2 := by rw [hsq]
  let E : Set (Fin (n * q) → ℝ) := {w | t < |(∑ j : Fin q, s₂ j * (matOfVec n q w ⟨0, hn⟩ j) ^ 2) - S_k|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      (((Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((measurable_pi_apply (finProdFinEquiv (⟨0, hn⟩, j))).pow_const 2)).sub_const _).abs)
  have hpre : {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      t < |dotProduct u ((X₂ * X₂ᵀ - S_k • 1).mulVec u)|} = T ⁻¹' E := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_preimage, E]; rw [hquad_eq z]
  rw [hpre, hmp.measure_preimage hE_meas.nullMeasurableSet]
  exact stdGaussMeasure_weighted_row0_tail hn s₂ hL₂ hs0 hsL hx

private lemma weighted_wishart_union_bound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : Finset ι) (badAll : Set Ω) (badU : ι → Set Ω) {n : ℕ} {x s : ℝ}
    (hsub : badAll ⊆ ⋃ u ∈ N, badU u)
    (hunit : ∀ u ∈ N, μ (badU u) ≤ ENNReal.ofReal (2 * Real.exp (-x)))
    (hNcard : (N.card : ℝ) ≤ (9 : ℝ) ^ n) (hx : x = (n : ℝ) * Real.log 9 + s) :
    μ badAll ≤ ENNReal.ofReal (2 * Real.exp (-s)) := by
  have hlog : (N.card : ℝ) * Real.exp (-x) ≤ Real.exp (-s) := by
    have h9 : (9 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 9) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9)]; ring_nf
    calc (N.card : ℝ) * Real.exp (-x)
        ≤ (9 : ℝ) ^ n * Real.exp (-x) := mul_le_mul_of_nonneg_right hNcard (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log 9 - x) := by rw [h9, ← Real.exp_add, sub_eq_add_neg]
      _ = Real.exp (-s) := by congr 1; rw [hx]; ring
  calc μ badAll
      ≤ ∑ u ∈ N, μ (badU u) := (measure_mono hsub).trans (measure_biUnion_finset_le N badU)
    _ ≤ ∑ _u ∈ N, ENNReal.ofReal (2 * Real.exp (-x)) := Finset.sum_le_sum fun u hu => hunit u hu
    _ = ENNReal.ofReal (2 * ((N.card : ℝ) * Real.exp (-x))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    _ ≤ ENNReal.ofReal (2 * Real.exp (-s)) := ENNReal.ofReal_le_ofReal (by linarith)

/-- **BLT (2020) Lemma 9 — Anisotropic Tail Row-Gram Wishart Concentration**:
For ANY `n ≥ 1, q : ℕ`, `s₂ : Fin q → ℝ` (`0 ≤ s₂_j ≤ L₂`), `S_k = ∑ s₂_j`, `Q_k = ∑ s₂_j²`,
`X₂ = Z₂ * diag(√s₂)`, and ANY `s ≥ 0`:
with `x = n log 9 + s` and `ε = 2 (2√(Q_k x) + 2 L₂ x)`:
`ℙ_{Z₂ ~ N(0, I_{nq})}(¬ OpNormLe (X₂ X₂ᵀ - S_k I_n) ε) ≤ 2 e^{-s}`! -/
theorem weighted_wishart_row_gram_conc {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let x := (n : ℝ) * Real.log 9 + s
    let ε := 2 * (2 * Real.sqrt (Q_k * x) + 2 * L₂ * x)
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ OpNormLe (X₂ * X₂ᵀ - S_k • (1 : Matrix (Fin n) (Fin n) ℝ)) ε} ≤
      ENNReal.ofReal (2 * Real.exp (-s)) := by
  intro S_k Q_k x ε
  have hx : 0 ≤ x := add_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))) hs
  set t : ℝ := 2 * Real.sqrt (Q_k * x) + 2 * L₂ * x
  have ht_nn : 0 ≤ t := by positivity
  obtain ⟨N, hNu, hNcov, hNcard⟩ := exists_sphere_quarter_net n
  refine weighted_wishart_union_bound (stdGaussMeasure (n * q)) N _
    (fun u => {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      t < |dotProduct u ((X₂ * X₂ᵀ - S_k • 1).mulVec u)|})
    ?_ ?_ hNcard rfl
  · intro z hz
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnone
    let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    have hsym : (X₂ * X₂ᵀ - S_k • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, Matrix.one_apply, eq_comm, mul_comm]
    exact hz (opNormLe_of_quarter_net hsym hNu hNcov ht_nn hnone)
  · intro u hu
    have hu_sq : sqNormVec u = 1 := by
      have h := hNu u hu; rw [euclNorm] at h
      have h1 : euclNormSq u = 1 := by rw [← Real.sq_sqrt (euclNormSq_nonneg u), h]; norm_num
      simpa [sqNormVec, euclNormSq, dotProduct, sq] using h1
    exact weighted_row_gram_unit_tail hn s₂ hL₂ hs0 hsL hx u hu_sq

/-- Effective-rank corollary: `r_k = S_k / L₂ ≥ 256 (n log 9 + s)` yields
`(S_k / 2) I_n ⪯ X₂ X₂ᵀ ⪯ (3 S_k / 2) I_n` with probability `≥ 1 - 2 e^{-s}`! -/
theorem weighted_wishart_row_gram_sandwich {n q : ℕ} (hn : 1 ≤ n)
    (s₂ : Fin q → ℝ) {L₂ s : ℝ} (hL₂ : 0 ≤ L₂) (hs0 : ∀ j, 0 ≤ s₂ j) (hsL : ∀ j, s₂ j ≤ L₂)
    (hs : 0 ≤ s) (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s) ≤ ∑ j : Fin q, s₂ j) :
    let S_k := ∑ j : Fin q, s₂ j
    stdGaussMeasure (n * q) {z : Fin (n * q) → ℝ |
      let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
      ¬ (∀ v : Fin n → ℝ,
          (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
          dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)} ≤
      ENNReal.ofReal (2 * Real.exp (-s)) := by
  intro S_k
  set Q_k := ∑ j : Fin q, s₂ j ^ 2
  set x := (n : ℝ) * Real.log 9 + s
  set ε := 2 * (2 * Real.sqrt (Q_k * x) + 2 * L₂ * x)
  have hQ_le : Q_k ≤ L₂ * S_k := by
    dsimp only [Q_k, S_k]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hs0 j, hsL j]
  have hx_nn : 0 ≤ x := add_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by norm_num))) hs
  have hS_nn : 0 ≤ S_k := Finset.sum_nonneg fun j _ => hs0 j
  have hε_le : ε ≤ S_k / 2 := by
    have h1 : Q_k * x ≤ (S_k / 16) ^ 2 := by nlinarith [hQ_le, hrk]
    have hsq : Real.sqrt (Q_k * x) ≤ S_k / 16 := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ S_k / 16)]; exact Real.sqrt_le_sqrt h1
    dsimp only [ε]; linarith [hrk]
  have hconc := weighted_wishart_row_gram_conc hn s₂ hL₂ hs0 hsL hs
  refine (measure_mono ?_).trans hconc
  intro z hz hOp
  apply hz; intro v
  let X₂ := matOfVec n q z * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
  have hcs : |dotProduct v ((X₂ * X₂ᵀ - S_k • 1).mulVec v)| ≤ ε * euclNormSq v := by
    calc |dotProduct v ((X₂ * X₂ᵀ - S_k • 1).mulVec v)|
        ≤ euclNorm v * euclNorm ((X₂ * X₂ᵀ - S_k • 1).mulVec v) := abs_dotProduct_le_euclNorm_mul _ _
      _ ≤ euclNorm v * (ε * euclNorm v) := mul_le_mul_of_nonneg_left (hOp v) (euclNorm_nonneg v)
      _ = ε * euclNormSq v := by rw [← mul_left_comm, ← sq, euclNorm_sq]
  have hdiff : dotProduct v ((X₂ * X₂ᵀ - S_k • 1).mulVec v) =
      dotProduct v ((X₂ * X₂ᵀ).mulVec v) - S_k * euclNormSq v := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rfl
  rw [hdiff, abs_le] at hcs
  have hnn : 0 ≤ euclNormSq v := euclNormSq_nonneg v
  constructor <;> nlinarith

/-! ### 3. Exact `λ = 0` Minimum-Norm Interpolator & 3-Line Non-Commuting Woodbury Lemma -/

private lemma pd_matrix_inv_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA_symm : A.IsSymm) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v (A.mulVec v)) :
    IsUnit A ∧ A⁻¹.IsSymm ∧ A * A⁻¹ = 1 ∧ A⁻¹ * A = 1 ∧
    (∀ v : Fin n → ℝ, dotProduct v (A⁻¹.mulVec v) ≤ c⁻¹ * euclNormSq v) ∧
    (∀ v : Fin n → ℝ, euclNorm (A⁻¹.mulVec v) ≤ c⁻¹ * euclNorm v) := by
  have hinj : Function.Injective (Matrix.toLin' A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hAv : A.mulVec v = 0 := hv
    have h := hpd v; rw [hAv, dotProduct_zero] at h
    have h0 : euclNormSq v = 0 := le_antisymm (by nlinarith) (euclNormSq_nonneg v)
    funext i
    have hle := Finset.single_le_sum (f := fun j : Fin n => v j * v j) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact mul_self_eq_zero.mp (le_antisymm (by simp [euclNormSq, dotProduct] at h0; linarith) (mul_self_nonneg _))
  have hunit : IsUnit A := by
    have hsurj : Function.Surjective (Matrix.toLin' A) := LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective (Matrix.toLin' A) ⟨hinj, hsurj⟩
    let B : Matrix (Fin n) (Fin n) ℝ := fun i j => e.symm (Pi.single j 1) i
    have hAB : A * B = 1 := by
      ext i j
      change A.mulVec (e.symm (Pi.single j 1)) i = (1 : Matrix (Fin n) (Fin n) ℝ) i j
      have h := congr_fun (e.apply_symm_apply (Pi.single j 1)) i
      change A.mulVec (e.symm (Pi.single j (1 : ℝ))) i = (Pi.single j (1 : ℝ) : Fin n → ℝ) i at h
      rw [h, Pi.single_apply, Matrix.one_apply]
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (by
      have hd := congr_arg Matrix.det hAB; rw [Matrix.det_mul, Matrix.det_one] at hd
      exact IsUnit.of_mul_eq_one _ hd)
  have hmul1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  have hmul2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit)
  have hinv_symm : A⁻¹.IsSymm := by
    have ht : (A⁻¹)ᵀ * A = 1 := by
      have := congr_arg Matrix.transpose hmul1
      rw [Matrix.transpose_mul, hA_symm.eq, Matrix.transpose_one] at this; exact this
    have : (A⁻¹)ᵀ = A⁻¹ := by
      calc (A⁻¹)ᵀ = (A⁻¹)ᵀ * (A * A⁻¹) := by rw [hmul1, Matrix.mul_one]
        _ = ((A⁻¹)ᵀ * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = A⁻¹ := by rw [ht, Matrix.one_mul]
    exact this
  have hop : ∀ v : Fin n → ℝ, euclNorm (A⁻¹.mulVec v) ≤ c⁻¹ * euclNorm v := fun v => by
    set w : Fin n → ℝ := A⁻¹.mulVec v
    have hAw : A.mulVec w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
    have h1 := hpd w
    have hcs : dotProduct w (A.mulVec w) ≤ euclNorm w * euclNorm v := by
      rw [hAw]; exact le_of_abs_le (abs_dotProduct_le_euclNorm_mul w v)
    have h2 : c * euclNorm w ^ 2 ≤ euclNorm w * euclNorm v := by rw [euclNorm_sq]; linarith
    by_cases hw0 : euclNorm w = 0
    · rw [hw0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (euclNorm_nonneg v)
    · have hwpos : 0 < euclNorm w := lt_of_le_of_ne (euclNorm_nonneg w) (Ne.symm hw0)
      have h3 : c * euclNorm w ≤ euclNorm v := by nlinarith
      rw [show c⁻¹ * euclNorm v = euclNorm v / c by ring, le_div_iff₀ hc]; linarith
  have hq : ∀ v : Fin n → ℝ, dotProduct v (A⁻¹.mulVec v) ≤ c⁻¹ * euclNormSq v := fun v => by
    calc dotProduct v (A⁻¹.mulVec v)
        ≤ euclNorm v * euclNorm (A⁻¹.mulVec v) := le_of_abs_le (abs_dotProduct_le_euclNorm_mul _ _)
      _ ≤ euclNorm v * (c⁻¹ * euclNorm v) := mul_le_mul_of_nonneg_left (hop v) (euclNorm_nonneg v)
      _ = c⁻¹ * euclNormSq v := by rw [← mul_left_comm, ← sq, euclNorm_sq]
  exact ⟨hunit, hinv_symm, hmul1, hmul2, hq, hop⟩

/-- **Exact `λ = 0` Minimum-`ℓ₂`-Norm Interpolator**:
Whenever `A = X Xᵀ ⪰ c I_n` (`c > 0`), `βhat = Xᵀ (A⁻¹ y)` achieves EXACT zero training error
`X βhat = y` and is the unique minimum-`ℓ₂`-norm interpolator! -/
theorem min_norm_interpolator_exists_unique {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v : Fin n → ℝ, c * euclNormSq v ≤ dotProduct v ((X * Xᵀ).mulVec v)) :
    let βhat := Xᵀ.mulVec ((X * Xᵀ)⁻¹.mulVec y)
    X.mulVec βhat = y ∧
    ∀ β' : Fin p → ℝ, X.mulVec β' = y →
      euclNormSq βhat ≤ euclNormSq β' ∧ (euclNormSq β' = euclNormSq βhat → β' = βhat) := by
  intro βhat
  have hsym : (X * Xᵀ).IsSymm := by
    ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨_, _, hmul1, _, _, _⟩ := pd_matrix_inv_exists hsym hc hpd
  have hfit : X.mulVec βhat = y := by
    dsimp only [βhat]; rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmul1, Matrix.one_mulVec]
  refine ⟨hfit, fun β' hβ' => ?_⟩
  have horth : dotProduct βhat (β' - βhat) = 0 := by
    dsimp only [βhat]
    have htr : dotProduct (Xᵀ.mulVec ((X * Xᵀ)⁻¹.mulVec y)) (β' - βhat) =
        dotProduct ((X * Xᵀ)⁻¹.mulVec y) (X.mulVec (β' - βhat)) := by
      rw [Matrix.dotProduct_mulVec]
      congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [htr, Matrix.mulVec_sub, hβ', hfit, sub_self, dotProduct_zero]
  have hpyth : euclNormSq β' = euclNormSq βhat + euclNormSq (β' - βhat) := by
    have h : β' = βhat + (β' - βhat) := by abel
    conv_lhs => rw [h]
    unfold euclNormSq
    rw [dotProduct_add, add_dotProduct, add_dotProduct, horth, dotProduct_comm (β' - βhat) βhat, horth]
    ring
  have hnn : 0 ≤ euclNormSq (β' - βhat) := euclNormSq_nonneg _
  refine ⟨by linarith, fun heq => ?_⟩
  have h0 : euclNormSq (β' - βhat) = 0 := by linarith
  funext j
  have hle := Finset.single_le_sum (f := fun i : Fin p => (β' i - βhat i) * (β' i - βhat i))
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h0' : ∑ i : Fin p, (β' i - βhat i) * (β' i - βhat i) = 0 := by simpa [euclNormSq, dotProduct] using h0
  have hj := mul_self_eq_zero.mp (le_antisymm (hle.trans_eq h0') (mul_self_nonneg _))
  linarith

/-- **3-Line Non-Commuting Woodbury Energy Bound**:
For ANY positive diagonal `s₁ : Fin k → ℝ`, ANY symmetric `G ⪰ c I_k` (`c > 0`),
`M = Σ₁^{1/2} G Σ₁^{1/2}`, and `(I_k + M) y = w`:
`∑ s₁_j y_j² ≤ c⁻² ∑ s₁_j⁻¹ w_j²` (zero commutativity between `Σ₁` and `G`!). -/
theorem woodbury_energy_bound {k : ℕ} (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    {G : Matrix (Fin k) (Fin k) ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ∀ v : Fin k → ℝ, c * euclNormSq v ≤ dotProduct v (G.mulVec v))
    (y w : Fin k → ℝ)
    (heq : let D := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
           (1 + D * G * D).mulVec y = w) :
    ∑ j : Fin k, s₁ j * y j ^ 2 ≤ c⁻¹ ^ 2 * ∑ j : Fin k, (s₁ j)⁻¹ * w j ^ 2 := by
  dsimp only at heq
  set D := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
  set u := D.mulVec y
  set r := fun j : Fin k => (Real.sqrt (s₁ j))⁻¹ * w j
  have hu_sq : euclNormSq u = ∑ j : Fin k, s₁ j * y j ^ 2 := by
    simp only [euclNormSq, dotProduct, u, D, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (Real.sqrt (s₁ j) * y j) * (Real.sqrt (s₁ j) * y j)
        = (Real.sqrt (s₁ j) * Real.sqrt (s₁ j)) * y j ^ 2 := by ring
      _ = s₁ j * y j ^ 2 := by rw [Real.mul_self_sqrt (hs₁ j).le]
  have hr_sq : euclNormSq r = ∑ j : Fin k, (s₁ j)⁻¹ * w j ^ 2 := by
    simp only [euclNormSq, dotProduct, r]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : Real.sqrt (s₁ j) * Real.sqrt (s₁ j) = s₁ j := Real.mul_self_sqrt (hs₁ j).le
    have hpos : 0 < Real.sqrt (s₁ j) := Real.sqrt_pos.mpr (hs₁ j)
    field_simp [hpos.ne', (hs₁ j).ne']; nlinarith
  have hdot_yw : dotProduct y w = dotProduct u r := by
    simp only [dotProduct, u, r, D, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpos : 0 < Real.sqrt (s₁ j) := Real.sqrt_pos.mpr (hs₁ j)
    field_simp [hpos.ne']
  have hquad : dotProduct u (G.mulVec u) ≤ dotProduct y w := by
    have h := congr_arg (fun v => dotProduct y v) heq
    dsimp only at h; rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec] at h
    have hDGD : dotProduct y ((D * G * D).mulVec y) = dotProduct u (G.mulVec u) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [u]; rw [Matrix.dotProduct_mulVec]
      congr 1; ext j; simp [D, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_comm]
    have hnn : 0 ≤ dotProduct y y := euclNormSq_nonneg y
    linarith
  have hcs : dotProduct u r ≤ euclNorm u * euclNorm r :=
    le_of_abs_le (abs_dotProduct_le_euclNorm_mul u r)
  have hbound : c * euclNorm u ^ 2 ≤ euclNorm u * euclNorm r := by
    rw [euclNorm_sq]; linarith [hG u, hquad, hdot_yw, hcs]
  have hlin : euclNorm u ≤ c⁻¹ * euclNorm r := by
    by_cases hu0 : euclNorm u = 0
    · rw [hu0]; exact mul_nonneg (inv_nonneg.mpr hc.le) (euclNorm_nonneg r)
    · have hupos : 0 < euclNorm u := lt_of_le_of_ne (euclNorm_nonneg u) (Ne.symm hu0)
      have : c * euclNorm u ≤ euclNorm r := by nlinarith
      rw [show c⁻¹ * euclNorm r = euclNorm r / c by ring, le_div_iff₀ hc]; linarith
  have hsq_bd := pow_le_pow_left₀ (euclNorm_nonneg u) hlin 2
  rw [mul_pow, euclNorm_sq, euclNorm_sq, hu_sq, hr_sq] at hsq_bd
  exact hsq_bd

/-! ### 4. End-to-End Finite-Sample BLT (2020) `λ = 0` Benign Overfitting Theorem -/

/-- Exact Woodbury splitting identity for `A = A₂ + X₁ X₁ᵀ`. -/
private lemma woodbury_split {n k : ℕ} {A₂ : Matrix (Fin n) (Fin n) ℝ}
    (X₁ : Matrix (Fin n) (Fin k) ℝ) {c₂ : ℝ} (hc₂ : 0 < c₂)
    (hA₂_symm : A₂.IsSymm)
    (hA₂_pd : ∀ v : Fin n → ℝ, c₂ * euclNormSq v ≤ dotProduct v (A₂.mulVec v)) :
    let A := A₂ + X₁ * X₁ᵀ
    let M := X₁ᵀ * A₂⁻¹ * X₁
    (∀ v : Fin n → ℝ, c₂ * euclNormSq v ≤ dotProduct v (A.mulVec v)) ∧
    A⁻¹ * X₁ = A₂⁻¹ * X₁ * (1 + M)⁻¹ ∧
    (1 : Matrix (Fin k) (Fin k) ℝ) - X₁ᵀ * A⁻¹ * X₁ = (1 + M)⁻¹ := by
  intro A M
  obtain ⟨_, hA₂inv_symm, hA₂_r, hA₂_l, _, _⟩ := pd_matrix_inv_exists hA₂_symm hc₂ hA₂_pd
  have hA_symm : A.IsSymm := by
    ext i j; simp [A, hA₂_symm.apply i j, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hA_pd : ∀ v : Fin n → ℝ, c₂ * euclNormSq v ≤ dotProduct v (A.mulVec v) := fun v => by
    have hnn : 0 ≤ dotProduct v ((X₁ * X₁ᵀ).mulVec v) := by
      have : dotProduct v ((X₁ * X₁ᵀ).mulVec v) = euclNormSq (X₁ᵀ.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        congr 1; ext j; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [this]; exact euclNormSq_nonneg _
    rw [Matrix.add_mulVec, dotProduct_add]; linarith [hA₂_pd v]
  obtain ⟨_, _, hA_r, hA_l, _, _⟩ := pd_matrix_inv_exists hA_symm hc₂ hA_pd
  have hM_symm : M.IsSymm := by
    dsimp only [M]; change (X₁ᵀ * A₂⁻¹ * X₁)ᵀ = X₁ᵀ * A₂⁻¹ * X₁
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA₂inv_symm.eq, Matrix.mul_assoc]
  have hIM_pd : ∀ v : Fin k → ℝ, 1 * euclNormSq v ≤ dotProduct v ((1 + M).mulVec v) := fun v => by
    have hnn : 0 ≤ dotProduct v (M.mulVec v) := by
      set u := X₁.mulVec v
      have heq : dotProduct v (M.mulVec v) = dotProduct u (A₂⁻¹.mulVec u) := by
        dsimp only [M, u]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rw [Matrix.dotProduct_mulVec]
        congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [heq]
      set z := A₂⁻¹.mulVec u
      have : dotProduct u (A₂⁻¹.mulVec u) = dotProduct z (A₂.mulVec z) := by
        have hu_eq : u = A₂.mulVec z := by dsimp only [z]; rw [Matrix.mulVec_mulVec, hA₂_r, Matrix.one_mulVec]
        calc dotProduct u (A₂⁻¹.mulVec u) = dotProduct (A₂.mulVec z) z := by rw [← hu_eq]
          _ = dotProduct z (A₂.mulVec z) := dotProduct_comm _ _
      rw [this]; exact le_trans (mul_nonneg hc₂.le (euclNormSq_nonneg z)) (hA₂_pd z)
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, one_mul]; change euclNormSq v ≤ euclNormSq v + dotProduct v (M.mulVec v); linarith
  obtain ⟨_, _, hIM_r, hIM_l, _, _⟩ := pd_matrix_inv_exists
    (by ext i j; simp [hM_symm.apply i j, Matrix.one_apply, eq_comm]) one_pos hIM_pd
  have hW : A⁻¹ * X₁ = A₂⁻¹ * X₁ * (1 + M)⁻¹ := by
    have hkey : A * (A₂⁻¹ * X₁) = X₁ * (1 + M) := by
      dsimp only [A, M]
      rw [Matrix.add_mul, ← Matrix.mul_assoc A₂, hA₂_r, Matrix.one_mul,
        Matrix.mul_add, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    calc A⁻¹ * X₁ = A⁻¹ * (X₁ * (1 + M)) * (1 + M)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hIM_r, Matrix.mul_one]
      _ = A⁻¹ * (A * (A₂⁻¹ * X₁)) * (1 + M)⁻¹ := by rw [hkey]
      _ = (A⁻¹ * A) * (A₂⁻¹ * X₁) * (1 + M)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A₂⁻¹ * X₁ * (1 + M)⁻¹ := by rw [hA_l, Matrix.one_mul]
  have hIsub : (1 : Matrix (Fin k) (Fin k) ℝ) - X₁ᵀ * A⁻¹ * X₁ = (1 + M)⁻¹ := by
    rw [Matrix.mul_assoc, hW, ← Matrix.mul_assoc X₁ᵀ, ← Matrix.mul_assoc X₁ᵀ]
    change 1 - M * (1 + M)⁻¹ = (1 + M)⁻¹
    calc 1 - M * (1 + M)⁻¹ = (1 + M) * (1 + M)⁻¹ - M * (1 + M)⁻¹ := by rw [hIM_r]
      _ = ((1 + M) - M) * (1 + M)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (1 + M)⁻¹ := by simp
  exact ⟨hA_pd, hW, hIsub⟩

set_option maxHeartbeats 1600000 in
/-- **Deterministic BLT Excess-Risk Bound** under the good event on `(Z₁, Z₂, ε)`. -/
theorem blt_deterministic_excess_risk {n k q : ℕ}
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (Z₂ : Matrix (Fin n) (Fin q) ℝ)
    (β₁ : Fin k → ℝ) (ε : Fin n → ℝ) {σ s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn : 1 ≤ n)
    (hZ₁_lo : ∀ v : Fin k → ℝ, ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v ((Z₁ᵀ * Z₁).mulVec v))
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hX₂_sw : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
              let S_k := ∑ j : Fin q, s₂ j
              ∀ v : Fin n → ℝ,
                (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
                dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v)
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j)
    (hspike_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                    let A₂ := X₂ * X₂ᵀ
                    euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) ≤
                      (6 * (n : ℝ) / (∑ j : Fin q, s₂ j) ^ 2) *
                        ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε))
    (htail_tr : ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (Z₂ i j) ^ 2 ≤
                  2 * (n : ℝ) * (∑ j : Fin q, s₂ j ^ 2) + 3 * L₂ ^ 2 * s₂t)
    (htail_noise : let X₂ := Z₂ * Matrix.diagonal (fun j => Real.sqrt (s₂ j))
                   let A := X₂ * X₂ᵀ + (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j))) *
                              (Z₁ * Matrix.diagonal (fun j => Real.sqrt (s₁ j)))ᵀ
                   let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
                   dotProduct ε (B.mulVec ε) ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B) :
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    let X₁ := Z₁ * D₁
    let X₂ := Z₂ * D₂
    let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
    let y := X₁.mulVec β₁ + σ • ε
    let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
    let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
    X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
    (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
      20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
      σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
        8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2) := by
  intro S_k Q_k D₁ D₂ X₁ X₂ A y b₁ b₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A₂ := X₂ * X₂ᵀ
  have hA₂_symm : A₂.IsSymm := by ext i j; simp [A₂, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  have hA₂_pd : ∀ v, (S_k / 2) * euclNormSq v ≤ dotProduct v (A₂.mulVec v) := fun v => (hX₂_sw v).1
  obtain ⟨_, hA₂inv_symm, hA₂_r, hA₂_l, hA₂inv_q, hA₂inv_op⟩ :=
    pd_matrix_inv_exists hA₂_symm (by positivity : 0 < S_k / 2) hA₂_pd
  have hA₂inv_lo : ∀ v : Fin n → ℝ, (2 / (3 * S_k)) * euclNormSq v ≤ dotProduct v (A₂⁻¹.mulVec v) := fun v => by
    have hH : A₂.IsHermitian := hA₂_symm
    let Q := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    let μ := hH.eigenvalues
    have hQ1 : Q * Qᵀ = 1 := by
      have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hQ2 : Qᵀ * Q = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
      simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
    have hspec : A₂ = Q * Matrix.diagonal μ * Qᵀ := by
      have hs' := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs'
      change A₂ = Q * Matrix.diagonal (RCLike.ofReal ∘ μ) * Qᴴ at hs'
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
        RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs'
    have hμ_band : ∀ i : Fin n, 0 < μ i ∧ μ i ≤ 3 * S_k / 2 := fun i => by
      let e := Q.mulVec (Pi.single i 1)
      have he : euclNormSq e = 1 := by
        dsimp only [e, euclNormSq]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]; simp [dotProduct, Pi.single_apply]
      have hAe : A₂.mulVec e = μ i • e := by
        dsimp only [e]
        calc A₂.mulVec (Q.mulVec (Pi.single i 1))
            = (Q * Matrix.diagonal μ * Qᵀ).mulVec (Q.mulVec (Pi.single i 1)) := by rw [hspec]
          _ = Q.mulVec ((Matrix.diagonal μ).mulVec ((Qᵀ * Q).mulVec (Pi.single i 1))) := by
                simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = Q.mulVec ((Matrix.diagonal μ).mulVec (Pi.single i 1)) := by
                rw [hQ2, Matrix.one_mulVec]
          _ = μ i • Q.mulVec (Pi.single i 1) := by
                have hdiag_e : (Matrix.diagonal μ).mulVec (Pi.single i (1 : ℝ) : Fin n → ℝ) = μ i • (Pi.single i (1 : ℝ) : Fin n → ℝ) := by
                  ext r; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; split_ifs with hr; exact congrArg μ hr; rfl
                rw [hdiag_e, Matrix.mulVec_smul]
      have h1 := (hX₂_sw e).1; have h2 := (hX₂_sw e).2
      rw [hAe, dotProduct_smul, smul_eq_mul] at h1 h2
      have h1' : euclNormSq e = dotProduct e e := rfl
      rw [← h1', he, mul_one] at h1 h2
      exact ⟨by linarith, by dsimp only [S_k] at h2 ⊢; linarith⟩
    have hinv_spec : A₂⁻¹ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by
      have hmul : A₂ * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) = 1 := by
        rw [hspec]
        calc Q * Matrix.diagonal μ * Qᵀ * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)
            = Q * Matrix.diagonal μ * (Qᵀ * Q) * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by
                simp only [Matrix.mul_assoc]
          _ = Q * (Matrix.diagonal μ * Matrix.diagonal (fun i => (μ i)⁻¹)) * Qᵀ := by
                rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * 1 * Qᵀ := by
                congr 2; rw [Matrix.diagonal_mul_diagonal]
                ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, (hμ_band i).1.ne']
          _ = 1 := by rw [Matrix.mul_one, hQ1]
      calc A₂⁻¹ = A₂⁻¹ * (A₂ * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ)) := by
              rw [hmul, Matrix.mul_one]
        _ = (A₂⁻¹ * A₂) * (Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ) := (Matrix.mul_assoc _ _ _).symm
        _ = Q * Matrix.diagonal (fun i => (μ i)⁻¹) * Qᵀ := by rw [hA₂_l, Matrix.one_mul]
    rw [hinv_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set g := Qᵀ.mulVec v
    have htr' : dotProduct v (Q.mulVec ((Matrix.diagonal (fun i => (μ i)⁻¹)).mulVec g)) =
        dotProduct g ((Matrix.diagonal (fun i => (μ i)⁻¹)).mulVec g) := by
      rw [Matrix.dotProduct_mulVec]; congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm, g]
    rw [htr']
    have hg_sq : euclNormSq g = euclNormSq v := by
      dsimp only [euclNormSq, g]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
    rw [← hg_sq]; unfold euclNormSq
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinv_lo : 2 / (3 * S_k) ≤ (μ i)⁻¹ := by
      rw [show 2 / (3 * S_k) = (3 * S_k / 2)⁻¹ by field_simp [hS_pos.ne']]
      exact inv_anti₀ (hμ_band i).1 (hμ_band i).2
    have : 0 ≤ g i * g i := mul_self_nonneg _
    nlinarith
  obtain ⟨hA_pd, hW, hIsub⟩ := woodbury_split X₁ (by positivity : 0 < S_k / 2) hA₂_symm hA₂_pd
  have hA_symm : A.IsSymm := by
    ext i j; simp [A, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
  obtain ⟨_, hAinv_symm, hA_r, _, _, hAinv_op⟩ :=
    pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
  have hfit : X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y := by
    calc X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y))
        = (X₁ * X₁ᵀ + X₂ * X₂ᵀ).mulVec (A⁻¹.mulVec y) := by
            rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec (v := A⁻¹.mulVec y),
              ← Matrix.mulVec_mulVec (v := A⁻¹.mulVec y)]
      _ = A.mulVec (A⁻¹.mulVec y) := by show (X₁ * X₁ᵀ + X₂ * X₂ᵀ).mulVec (A⁻¹.mulVec y) = (X₂ * X₂ᵀ + X₁ * X₁ᵀ).mulVec (A⁻¹.mulVec y); rw [add_comm]
      _ = y := by rw [Matrix.mulVec_mulVec, hA_r, Matrix.one_mulVec]
  -- Lower bound `G = Z₁ᵀ A₂⁻¹ Z₁ ⪰ (n / (3 S_k)) I_k`
  let G := Z₁ᵀ * A₂⁻¹ * Z₁
  set cG : ℝ := (n : ℝ) / (3 * S_k)
  have hcG_pos : 0 < cG := by positivity
  have hG_lo : ∀ v : Fin k → ℝ, cG * euclNormSq v ≤ dotProduct v (G.mulVec v) := fun v => by
    set u := Z₁.mulVec v
    have heq : dotProduct v (G.mulVec v) = dotProduct u (A₂⁻¹.mulVec u) := by
      dsimp only [G, u]; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec]; congr 1; ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    rw [heq]
    have hZ_eq : euclNormSq u = dotProduct v ((Z₁ᵀ * Z₁).mulVec v) := by
      dsimp only [euclNormSq, u]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    calc cG * euclNormSq v
        = (2 / (3 * S_k)) * (((n : ℝ) / 2) * euclNormSq v) := by dsimp only [cG]; ring
      _ ≤ (2 / (3 * S_k)) * dotProduct v ((Z₁ᵀ * Z₁).mulVec v) :=
          mul_le_mul_of_nonneg_left (hZ₁_lo v) (by positivity)
      _ = (2 / (3 * S_k)) * euclNormSq u := by rw [hZ_eq]
      _ ≤ dotProduct u (A₂⁻¹.mulVec u) := hA₂inv_lo u
  let M := X₁ᵀ * A₂⁻¹ * X₁
  have hM_eq : M = D₁ * G * D₁ := by
    have hD₁t : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
    dsimp only [M, X₁, G]; rw [Matrix.transpose_mul, hD₁t]; simp only [Matrix.mul_assoc]
  have hIM_r : (1 + M) * (1 + M)⁻¹ = 1 := by
    have hIM_symm : (1 + M).IsSymm := by
      have : M.IsSymm := by
        change (X₁ᵀ * A₂⁻¹ * X₁)ᵀ = X₁ᵀ * A₂⁻¹ * X₁
        rw [Matrix.transpose_mul (X₁ᵀ * A₂⁻¹) X₁, Matrix.transpose_mul X₁ᵀ A₂⁻¹,
          Matrix.transpose_transpose X₁, hA₂inv_symm.eq, Matrix.mul_assoc]
      ext i j; simp [this.apply i j, Matrix.one_apply, eq_comm]
    have hIM_pd : ∀ v, 1 * euclNormSq v ≤ dotProduct v ((1 + M).mulVec v) := fun v => by
      have hnn : 0 ≤ dotProduct v (M.mulVec v) := by
        rw [hM_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        set d := D₁.mulVec v
        have : dotProduct v (D₁.mulVec (G.mulVec d)) = dotProduct d (G.mulVec d) := by
          rw [Matrix.dotProduct_mulVec]; congr 1; ext j
          dsimp only [d]; simp only [D₁, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
        rw [this]; exact le_trans (mul_nonneg hcG_pos.le (euclNormSq_nonneg d)) (hG_lo d)
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, one_mul]; change euclNormSq v ≤ euclNormSq v + dotProduct v (M.mulVec v); linarith
    exact (pd_matrix_inv_exists hIM_symm one_pos hIM_pd).2.2.1
  -- Split `b₁ = b₁_sig + b₁_var` and `b₂ = b₂_sig + b₂_var`
  let b₁_sig := -((1 + M)⁻¹.mulVec β₁)
  let b₁_var := σ • (1 + M)⁻¹.mulVec (X₁ᵀ.mulVec (A₂⁻¹.mulVec ε))
  let b₂_sig := X₂ᵀ.mulVec (A₂⁻¹.mulVec (X₁.mulVec ((1 + M)⁻¹.mulVec β₁)))
  let b₂_var := σ • X₂ᵀ.mulVec (A⁻¹.mulVec ε)
  have hb₁_eq : b₁ = b₁_sig + b₁_var := by
    have hsig : X₁ᵀ.mulVec (A⁻¹.mulVec (X₁.mulVec β₁)) - β₁ = b₁_sig := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have : X₁ᵀ * A⁻¹ * X₁ = 1 - (1 + M)⁻¹ := by
        calc X₁ᵀ * A⁻¹ * X₁ = 1 - (1 - X₁ᵀ * A⁻¹ * X₁) := by abel
          _ = 1 - (1 + M)⁻¹ := by rw [hIsub]
      rw [this, Matrix.sub_mulVec, Matrix.one_mulVec]; dsimp only [b₁_sig]; abel
    have hvar : X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) = b₁_var := by
      dsimp only [b₁_var]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      have hWt : X₁ᵀ * A⁻¹ = (1 + M)⁻¹ * X₁ᵀ * A₂⁻¹ := by
        have h1 : (A⁻¹ * X₁)ᵀ = (A₂⁻¹ * X₁ * (1 + M)⁻¹)ᵀ := congr_arg Matrix.transpose hW
        have hIMt : ((1 + M)⁻¹)ᵀ = (1 + M)⁻¹ := by
          have hIM_symm : (1 + M).IsSymm := by
            have : M.IsSymm := by
              change (X₁ᵀ * A₂⁻¹ * X₁)ᵀ = X₁ᵀ * A₂⁻¹ * X₁
              rw [Matrix.transpose_mul (X₁ᵀ * A₂⁻¹) X₁, Matrix.transpose_mul X₁ᵀ A₂⁻¹,
                Matrix.transpose_transpose X₁, hA₂inv_symm.eq, Matrix.mul_assoc]
            ext i j; simp [this.apply i j, Matrix.one_apply, eq_comm]
          have hIM_pd : ∀ v, 1 * euclNormSq v ≤ dotProduct v ((1 + M).mulVec v) := fun v => by
            have hnn : 0 ≤ dotProduct v (M.mulVec v) := by
              rw [hM_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
              set d := D₁.mulVec v
              have : dotProduct v (D₁.mulVec (G.mulVec d)) = dotProduct d (G.mulVec d) := by
                rw [Matrix.dotProduct_mulVec]; congr 1; ext j
                dsimp only [d]; simp only [D₁, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]
              rw [this]; exact le_trans (mul_nonneg hcG_pos.le (euclNormSq_nonneg d)) (hG_lo d)
            rw [Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, one_mul]; change euclNormSq v ≤ euclNormSq v + dotProduct v (M.mulVec v); linarith
          exact (pd_matrix_inv_exists hIM_symm one_pos hIM_pd).2.1.eq
        rw [Matrix.transpose_mul A⁻¹ X₁, hAinv_symm.eq,
          Matrix.transpose_mul (A₂⁻¹ * X₁) (1 + M)⁻¹, Matrix.transpose_mul A₂⁻¹ X₁,
          hIMt, hA₂inv_symm.eq, ← Matrix.mul_assoc] at h1
        exact h1
      rw [hWt]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    dsimp only [b₁, y]; rw [Matrix.mulVec_add, Matrix.mulVec_add]
    have : X₁ᵀ.mulVec (A⁻¹.mulVec (X₁.mulVec β₁)) + X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) - β₁ =
        (X₁ᵀ.mulVec (A⁻¹.mulVec (X₁.mulVec β₁)) - β₁) + X₁ᵀ.mulVec (A⁻¹.mulVec (σ • ε)) := by abel
    rw [this, hsig, hvar]
  have hb₂_eq : b₂ = b₂_sig + b₂_var := by
    dsimp only [b₂, y, b₂_sig, b₂_var]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    rw [show A⁻¹.mulVec (X₁.mulVec β₁) = (A⁻¹ * X₁).mulVec β₁ from Matrix.mulVec_mulVec β₁ A⁻¹ X₁, hW]
    dsimp only [M]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  -- Bound 1: Spike bias via `woodbury_energy_bound`!
  have hB1 : ∑ j : Fin k, s₁ j * b₁_sig j ^ 2 ≤
      9 * (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 := by
    have h := woodbury_energy_bound s₁ hs₁ hcG_pos hG_lo ((1 + M)⁻¹.mulVec β₁) β₁ (by
      dsimp only; rw [← hM_eq, Matrix.mulVec_mulVec, hIM_r, Matrix.one_mulVec])
    have heq_sq : ∑ j : Fin k, s₁ j * b₁_sig j ^ 2 = ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec β₁) j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by simp [b₁_sig]
    have hc_inv : cG⁻¹ ^ 2 = 9 * (S_k ^ 2 / (n : ℝ) ^ 2) := by
      dsimp only [cG]; field_simp [hn_pos.ne', hS_pos.ne']; ring
    rw [heq_sq, ← hc_inv]; exact h
  -- Bound 2: Tail bias via `hB1` + `r_k ≥ 256 n`!
  have hB2 : ∑ j : Fin q, s₂ j * b₂_sig j ^ 2 ≤
      (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 := by
    set u := A₂⁻¹.mulVec (X₁.mulVec ((1 + M)⁻¹.mulVec β₁))
    have _hD₂t : D₂ᵀ = D₂ := Matrix.diagonal_transpose _
    have hsum_eq : ∑ j : Fin q, s₂ j * b₂_sig j ^ 2 = dotProduct u ((X₂ * Matrix.diagonal s₂ * X₂ᵀ).mulVec u) := by
      have h1 : dotProduct u ((X₂ * Matrix.diagonal s₂ * X₂ᵀ).mulVec u) =
          dotProduct (X₂ᵀ.mulVec u) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec u)) := by
        calc dotProduct u ((X₂ * Matrix.diagonal s₂ * X₂ᵀ).mulVec u)
            = dotProduct u ((X₂ * (Matrix.diagonal s₂ * X₂ᵀ)).mulVec u) := by rw [Matrix.mul_assoc]
          _ = dotProduct u (X₂.mulVec ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec u))) := by
                simp only [← Matrix.mulVec_mulVec]
          _ = dotProduct (X₂ᵀ.mulVec u) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec u)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [h1]; simp only [dotProduct, Matrix.mulVec_diagonal, b₂_sig, u]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hle_L₂ : dotProduct u ((X₂ * Matrix.diagonal s₂ * X₂ᵀ).mulVec u) ≤
        L₂ * dotProduct u (A₂.mulVec u) := by
      have h1 : dotProduct u ((X₂ * Matrix.diagonal s₂ * X₂ᵀ).mulVec u) =
          ∑ j : Fin q, s₂ j * (X₂ᵀ.mulVec u j) ^ 2 := by
        rw [← hsum_eq]
      have h2 : dotProduct u (A₂.mulVec u) = ∑ j : Fin q, (X₂ᵀ.mulVec u j) ^ 2 := by
        dsimp only [A₂]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have : dotProduct (X₂ᵀ.mulVec u) (X₂ᵀ.mulVec u) = ∑ j : Fin q, (X₂ᵀ.mulVec u j) ^ 2 := by
          simp [dotProduct, sq]
        rw [← this]; congr 1; ext j
        simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
      rw [h1, h2, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hs₂L j) (sq_nonneg _)
    have hu_sq : euclNormSq u ≤ (6 * (n : ℝ) / S_k ^ 2) * ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec β₁) j ^ 2 := by
      set v := (1 + M)⁻¹.mulVec β₁
      have h1 : euclNormSq u ≤ (2 / S_k) ^ 2 * euclNormSq (X₁.mulVec v) := by
        have h := hA₂inv_op (X₁.mulVec v)
        have hsq := pow_le_pow_left₀ (euclNorm_nonneg _) h 2
        rw [mul_pow, euclNorm_sq, euclNorm_sq, show (S_k / 2)⁻¹ = 2 / S_k by field_simp [hS_pos.ne']] at hsq
        exact hsq
      have h2 : euclNormSq (X₁.mulVec v) ≤ (3 * (n : ℝ) / 2) * ∑ j : Fin k, s₁ j * v j ^ 2 := by
        have hD₁v_sq : euclNormSq (D₁.mulVec v) = ∑ j : Fin k, s₁ j * v j ^ 2 := by
          simp only [euclNormSq, dotProduct, D₁, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun j _ => by
            calc (Real.sqrt (s₁ j) * v j) * (Real.sqrt (s₁ j) * v j)
                = (Real.sqrt (s₁ j) * Real.sqrt (s₁ j)) * v j ^ 2 := by ring
              _ = s₁ j * v j ^ 2 := by rw [Real.mul_self_sqrt (hs₁ j).le]
        have hZ : euclNormSq (X₁.mulVec v) = dotProduct (D₁.mulVec v) ((Z₁ᵀ * Z₁).mulVec (D₁.mulVec v)) := by
          dsimp only [euclNormSq, X₁]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
        rw [hZ, ← hD₁v_sq]; exact hZ₁_hi (D₁.mulVec v)
      calc euclNormSq u ≤ (2 / S_k) ^ 2 * ((3 * (n : ℝ) / 2) * ∑ j : Fin k, s₁ j * v j ^ 2) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        _ = (6 * (n : ℝ) / S_k ^ 2) * ∑ j : Fin k, s₁ j * v j ^ 2 := by ring
    have hrk_n : 256 * L₂ * (n : ℝ) ≤ S_k := by
      have hlog : (1 : ℝ) ≤ Real.log 9 := by
        have h9 : Real.exp 1 < 9 := by linarith [Real.exp_one_lt_d9]
        exact (Real.le_log_iff_exp_le (by norm_num)).mpr h9.le
      nlinarith
    have hcoef : (3 / 2 : ℝ) * L₂ * S_k * (6 * (n : ℝ) / S_k ^ 2) * (9 * (S_k ^ 2 / (n : ℝ) ^ 2)) ≤
        S_k ^ 2 / (n : ℝ) ^ 2 := by
      have hnn : 0 ≤ S_k ^ 2 / (n : ℝ) ^ 2 := by positivity
      have h81 : (3 / 2 : ℝ) * L₂ * S_k * (6 * (n : ℝ) / S_k ^ 2) * 9 = 81 * L₂ * (n : ℝ) / S_k := by
        field_simp [hS_pos.ne']; ring
      rw [show (3 / 2 : ℝ) * L₂ * S_k * (6 * (n : ℝ) / S_k ^ 2) * (9 * (S_k ^ 2 / (n : ℝ) ^ 2)) =
          (81 * L₂ * (n : ℝ) / S_k) * (S_k ^ 2 / (n : ℝ) ^ 2) by rw [← h81]; ring]
      have hfrac : 81 * L₂ * (n : ℝ) / S_k ≤ 1 := (div_le_one hS_pos).mpr (by nlinarith)
      exact mul_le_of_le_one_left hnn hfrac
    have hB1' : ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec β₁) j ^ 2 ≤
        9 * (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 := by
      have heq_b1 : ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec β₁) j ^ 2 = ∑ j : Fin k, s₁ j * b₁_sig j ^ 2 :=
        Finset.sum_congr rfl fun j _ => by simp [b₁_sig]
      rwa [heq_b1]
    calc ∑ j : Fin q, s₂ j * b₂_sig j ^ 2
        ≤ L₂ * dotProduct u (A₂.mulVec u) := hsum_eq ▸ hle_L₂
      _ ≤ L₂ * ((3 * S_k / 2) * euclNormSq u) := mul_le_mul_of_nonneg_left (hX₂_sw u).2 hL₂
      _ = (3 / 2 : ℝ) * L₂ * S_k * euclNormSq u := by ring
      _ ≤ (3 / 2 : ℝ) * L₂ * S_k * ((6 * (n : ℝ) / S_k ^ 2) *
            ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec β₁) j ^ 2) :=
          mul_le_mul_of_nonneg_left hu_sq (by positivity)
      _ ≤ (3 / 2 : ℝ) * L₂ * S_k * ((6 * (n : ℝ) / S_k ^ 2) *
            (9 * (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB1' (by positivity)) (by positivity)
      _ = (3 / 2 : ℝ) * L₂ * S_k * (6 * (n : ℝ) / S_k ^ 2) * (9 * (S_k ^ 2 / (n : ℝ) ^ 2)) *
            ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 := by ring
      _ ≤ (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (hs₁ j).le) (sq_nonneg _))
  -- Bound 3: Spike variance via `woodbury_energy_bound` + `hspike_noise`!
  have hV1 : ∑ j : Fin k, s₁ j * b₁_var j ^ 2 ≤
      σ ^ 2 * (54 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ)) := by
    have h := woodbury_energy_bound s₁ hs₁ hcG_pos hG_lo
      ((1 + M)⁻¹.mulVec (X₁ᵀ.mulVec (A₂⁻¹.mulVec ε))) (X₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) (by
        dsimp only; rw [← hM_eq, Matrix.mulVec_mulVec, hIM_r, Matrix.one_mulVec])
    have hw_eq : ∑ j : Fin k, (s₁ j)⁻¹ * (X₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) j ^ 2 =
        euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) := by
      simp only [euclNormSq, dotProduct, X₁, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, D₁]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hD : (Matrix.diagonal (fun i => Real.sqrt (s₁ i)))ᵀ.mulVec (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) j =
          Real.sqrt (s₁ j) * (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) j := by
        simp [Matrix.mulVec_diagonal]
      rw [hD]; field_simp [(hs₁ j).ne']
      rw [Real.sq_sqrt (hs₁ j).le, sq]
    rw [hw_eq] at h
    have hc_inv : cG⁻¹ ^ 2 = 9 * S_k ^ 2 / (n : ℝ) ^ 2 := by
      dsimp only [cG]; field_simp [hn_pos.ne', hS_pos.ne']; ring
    have hpull : ∑ j : Fin k, s₁ j * b₁_var j ^ 2 =
        σ ^ 2 * ∑ j : Fin k, s₁ j * ((1 + M)⁻¹.mulVec (X₁ᵀ.mulVec (A₂⁻¹.mulVec ε))) j ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [b₁_var]; ring
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
    calc _ ≤ (9 * S_k ^ 2 / (n : ℝ) ^ 2) * euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) := by rwa [← hc_inv]
      _ ≤ (9 * S_k ^ 2 / (n : ℝ) ^ 2) * ((6 * (n : ℝ) / S_k ^ 2) *
            ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε)) :=
          mul_le_mul_of_nonneg_left hspike_noise (by positivity)
      _ = 54 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) := by
          have hsimp : (9 * S_k ^ 2 / (n : ℝ) ^ 2) * (6 * (n : ℝ) / S_k ^ 2) = 54 / (n : ℝ) := by
            calc (9 * S_k ^ 2 / (n : ℝ) ^ 2) * (6 * (n : ℝ) / S_k ^ 2)
                = (54 / (n : ℝ)) * (S_k ^ 2 / S_k ^ 2) * ((n : ℝ) / (n : ℝ)) := by ring
              _ = 54 / (n : ℝ) := by
                  rw [div_self (pow_ne_zero 2 hS_pos.ne'), div_self hn_pos.ne']; ring
          rw [← mul_assoc, hsimp]; ring
  -- Bound 4: Tail variance via `htail_noise` + `tr(B) ≤ (4 / S_k²) tr(X₂ Σ₂ X₂ᵀ)` + `htail_tr`!
  have hV2 : ∑ j : Fin q, s₂ j * b₂_var j ^ 2 ≤
      σ ^ 2 * (4 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2) := by
    let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
    have hpull : ∑ j : Fin q, s₂ j * b₂_var j ^ 2 = σ ^ 2 * dotProduct ε (B.mulVec ε) := by
      have h1 : dotProduct ε (B.mulVec ε) =
          dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec ε)) ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec ε))) := by
        dsimp only [B]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hstep1 : Matrix.vecMul ε A⁻¹ = A⁻¹.mulVec ε := by
          rw [← Matrix.mulVec_transpose, hAinv_symm.eq]
        rw [hstep1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      rw [h1]; unfold dotProduct; simp only [Matrix.mulVec_diagonal]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [b₂_var, Matrix.mulVec_diagonal]; ring
    have htrB : Matrix.trace B ≤ (4 / S_k ^ 2) * ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (Z₂ i j) ^ 2 := by
      have hB_tr : Matrix.trace B =
          ∑ j : Fin q, s₂ j * euclNormSq (A⁻¹.mulVec (fun i => X₂ i j)) := by
        calc Matrix.trace B
            = Matrix.trace (A⁻¹ * (X₂ * Matrix.diagonal s₂) * X₂ᵀ * A⁻¹) := by
                simp only [B, Matrix.mul_assoc]
          _ = Matrix.trace ((A⁻¹ * (X₂ * Matrix.diagonal s₂)) * (X₂ᵀ * A⁻¹)) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.trace ((X₂ᵀ * A⁻¹) * (A⁻¹ * (X₂ * Matrix.diagonal s₂))) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace (X₂ᵀ * (A⁻¹ * A⁻¹) * (X₂ * Matrix.diagonal s₂)) := by
                simp only [Matrix.mul_assoc]
          _ = ∑ j : Fin q, s₂ j * dotProduct (fun i => X₂ i j) ((A⁻¹ * A⁻¹).mulVec (fun i => X₂ i j)) := by
                unfold Matrix.trace
                refine Finset.sum_congr rfl fun j _ => ?_
                simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
                  Matrix.transpose_apply, Matrix.mulVec, dotProduct, mul_ite, mul_zero,
                  Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
                  Finset.sum_congr rfl fun x _ => by ring
          _ = ∑ j : Fin q, s₂ j * euclNormSq (A⁻¹.mulVec (fun i => X₂ i j)) := by
                refine Finset.sum_congr rfl fun j _ => ?_; congr 1
                rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_symm.eq]
                rfl
      rw [hB_tr, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hsq : euclNormSq (A⁻¹.mulVec (fun i => X₂ i j)) ≤ (4 / S_k ^ 2) * euclNormSq (fun i => X₂ i j) := by
        have h := hAinv_op (fun i => X₂ i j)
        have h2 := pow_le_pow_left₀ (euclNorm_nonneg _) h 2
        rw [mul_pow, euclNorm_sq, euclNorm_sq, show (S_k / 2)⁻¹ ^ 2 = 4 / S_k ^ 2 by
          field_simp [hS_pos.ne']; ring] at h2
        exact h2
      have hcol_sq : euclNormSq (fun i => X₂ i j) = s₂ j * ∑ i : Fin n, (Z₂ i j) ^ 2 := by
        simp only [euclNormSq, dotProduct, X₂, D₂, Matrix.mul_apply, Matrix.diagonal_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        have hs := Real.mul_self_sqrt (hs₂ j)
        calc (Z₂ i j * Real.sqrt (s₂ j)) * (Z₂ i j * Real.sqrt (s₂ j))
            = (Real.sqrt (s₂ j) * Real.sqrt (s₂ j)) * (Z₂ i j) ^ 2 := by ring
          _ = s₂ j * (Z₂ i j) ^ 2 := by rw [hs]
      rw [Finset.mul_sum]
      have hbd := mul_le_mul_of_nonneg_left hsq (hs₂ j)
      rw [hcol_sq] at hbd
      calc s₂ j * euclNormSq (A⁻¹.mulVec (fun i => X₂ i j))
          ≤ s₂ j * (4 / S_k ^ 2 * (s₂ j * ∑ i : Fin n, (Z₂ i j) ^ 2)) := hbd
        _ = (4 / S_k ^ 2) * (s₂ j ^ 2 * ∑ i : Fin n, (Z₂ i j) ^ 2) := by ring
        _ = ∑ i : Fin n, (4 / S_k ^ 2) * (s₂ j ^ 2 * (Z₂ i j) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
    rw [hpull]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg σ)
    calc dotProduct ε (B.mulVec ε)
        ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B := htail_noise
      _ ≤ (1 + 2 * Real.sqrt sε + 2 * sε) *
            ((4 / S_k ^ 2) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t)) :=
          mul_le_mul_of_nonneg_left (htrB.trans (mul_le_mul_of_nonneg_left htail_tr (by positivity))) (by positivity)
      _ = 4 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2 := by ring
  -- Combine via `(a + b)² ≤ 2 a² + 2 b²`!
  refine ⟨hfit, ?_⟩
  have hc1 : ∑ j : Fin k, s₁ j * b₁ j ^ 2 ≤
      2 * ∑ j : Fin k, s₁ j * b₁_sig j ^ 2 + 2 * ∑ j : Fin k, s₁ j * b₁_var j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [hb₁_eq, Pi.add_apply]; nlinarith [hs₁ j, sq_nonneg (b₁_sig j - b₁_var j)]
  have hc2 : ∑ j : Fin q, s₂ j * b₂ j ^ 2 ≤
      2 * ∑ j : Fin q, s₂ j * b₂_sig j ^ 2 + 2 * ∑ j : Fin q, s₂ j * b₂_var j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => by
      rw [hb₂_eq, Pi.add_apply]; nlinarith [hs₂ j, sq_nonneg (b₂_sig j - b₂_var j)]
  calc ∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2
      ≤ (2 * ∑ j : Fin k, s₁ j * b₁_sig j ^ 2 + 2 * ∑ j : Fin k, s₁ j * b₁_var j ^ 2) +
        (2 * ∑ j : Fin q, s₂ j * b₂_sig j ^ 2 + 2 * ∑ j : Fin q, s₂ j * b₂_var j ^ 2) :=
          add_le_add hc1 hc2
    _ = 2 * (∑ j : Fin k, s₁ j * b₁_sig j ^ 2 + ∑ j : Fin q, s₂ j * b₂_sig j ^ 2) +
        2 * (∑ j : Fin k, s₁ j * b₁_var j ^ 2 + ∑ j : Fin q, s₂ j * b₂_var j ^ 2) := by ring
    _ ≤ 2 * (9 * (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 +
             (S_k ^ 2 / (n : ℝ) ^ 2) * ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        2 * (σ ^ 2 * (54 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ)) +
             σ ^ 2 * (4 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hB1 hB2) (by norm_num))
                     (mul_le_mul_of_nonneg_left (add_le_add hV1 hV2) (by norm_num))
    _ = 20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
          8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2) := by ring

private lemma measurable_mat_inv {n : ℕ} {α : Type*} [MeasurableSpace α]
    (M : α → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, Measurable fun a => M a i j) :
    ∀ i j, Measurable fun a => (M a)⁻¹ i j := by
  have hdet : Measurable fun a => (M a).det := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
    exact Finset.measurable_prod _ fun i _ => hM (σ i) i
  have hadj : ∀ i j, Measurable fun a => (M a).adjugate i j := fun i j => by
    simp only [Matrix.adjugate_apply, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine Finset.measurable_sum _ fun σ _ => measurable_const.mul ?_
    refine Finset.measurable_prod _ fun r _ => ?_
    by_cases hr : σ r = j
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact measurable_const
    · simp only [Matrix.updateRow_apply, hr, ↓reduceIte]; exact hM (σ r) r
  intro i j
  have heq : (fun a => (M a)⁻¹ i j) = fun a => ((M a).det)⁻¹ * (M a).adjugate i j := by
    funext a; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]; exact hdet.inv.mul (hadj i j)

private lemma measurableSet_quad_sandwich {n : ℕ} {α : Type*} [MeasurableSpace α]
    (M : α → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable fun a => M a i j) (lo hi : ℝ) :
    MeasurableSet {a : α | ∀ v : Fin n → ℝ,
      lo * euclNormSq v ≤ dotProduct v ((M a).mulVec v) ∧
      dotProduct v ((M a).mulVec v) ≤ hi * euclNormSq v} := by
  have hrew : {a : α | ∀ v : Fin n → ℝ,
        lo * euclNormSq v ≤ dotProduct v ((M a).mulVec v) ∧
        dotProduct v ((M a).mulVec v) ≤ hi * euclNormSq v} =
      ⋂ v : Fin n → ℚ, {a : α |
        lo * euclNormSq (fun i => (v i : ℝ)) ≤
          dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) ∧
        dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) ≤
          hi * euclNormSq (fun i => (v i : ℝ))} := by
    ext a; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    refine ⟨fun h q => h _, fun h v => ?_⟩
    have hcontQ : Continuous fun w : Fin n → ℝ => dotProduct w ((M a).mulVec w) := by
      unfold dotProduct; simp only [Matrix.mulVec]
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul
        (continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_apply j))
    have hcontN : Continuous fun w : Fin n → ℝ => euclNormSq w := by
      unfold euclNormSq dotProduct
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    constructor
    · by_contra hlt; push_neg at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hcontQ (continuous_const.mul hcontN)) v hlt
      choose q hq using fun i : Fin n => exists_rat_btwn (show v i - δ < v i + δ by linarith)
      have hmem : (fun i => (q i : ℝ)) ∈ Metric.ball v δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(hq i).1], by linarith [(hq i).2]⟩
      exact absurd (h q).1 (not_le_of_gt (hball hmem))
    · by_contra hlt; push_neg at hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt (continuous_const.mul hcontN) hcontQ) v hlt
      choose q hq using fun i : Fin n => exists_rat_btwn (show v i - δ < v i + δ by linarith)
      have hmem : (fun i => (q i : ℝ)) ∈ Metric.ball v δ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(hq i).1], by linarith [(hq i).2]⟩
      exact absurd (h q).2 (not_le_of_gt (hball hmem))
  rw [hrew]
  refine MeasurableSet.iInter fun v => ?_
  have hm : Measurable fun a : α =>
      dotProduct (fun i => (v i : ℝ)) ((M a).mulVec (fun i => (v i : ℝ))) := by
    unfold dotProduct; simp only [Matrix.mulVec]
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (Finset.measurable_sum _ fun j _ => (hM i j).mul_const _)
  exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)

private lemma y1_sampleCov_opNormLe {n k : ℕ} (hn : 1 ≤ n) {S_k : ℝ} (hS_pos : 0 < S_k)
    (Z₁ : Matrix (Fin n) (Fin k) ℝ) (A₂ : Matrix (Fin n) (Fin n) ℝ)
    (hZ₁_hi : ∀ v : Fin k → ℝ, dotProduct v ((Z₁ᵀ * Z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v)
    (hA₂inv_op : ∀ v : Fin n → ℝ, euclNorm (A₂⁻¹.mulVec v) ≤ (S_k / 2)⁻¹ * euclNorm v) :
    OpNormLe (D48WishartRidge.sampleCov n k (A₂⁻¹ * Z₁)) (6 / S_k ^ 2) := by
  intro v
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let Y₁ := A₂⁻¹ * Z₁
  have hq : ∀ w : Fin k → ℝ,
      dotProduct w ((D48WishartRidge.sampleCov n k Y₁).mulVec w) ≤ (6 / S_k ^ 2) * euclNormSq w := fun w => by
    have h1_op : euclNorm (Y₁.mulVec w) ≤ (2 / S_k) * euclNorm (Z₁.mulVec w) := by
      dsimp only [Y₁]; rw [← Matrix.mulVec_mulVec]
      simpa [show (S_k / 2)⁻¹ = 2 / S_k by field_simp [hS_pos.ne']] using hA₂inv_op (Z₁.mulVec w)
    have h2_sq : euclNormSq (Z₁.mulVec w) ≤ (3 * (n : ℝ) / 2) * euclNormSq w := by
      have : euclNormSq (Z₁.mulVec w) = dotProduct w ((Z₁ᵀ * Z₁).mulVec w) := by
        dsimp only [euclNormSq]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w Z₁ᵀ (Z₁.mulVec w), Matrix.vecMul_transpose]
      rw [this]; exact hZ₁_hi w
    rw [D48WishartRidge.sampleCov, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have heq : dotProduct w ((Y₁ᵀ * Y₁).mulVec w) = euclNormSq (Y₁.mulVec w) := by
      dsimp only [euclNormSq]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w Y₁ᵀ (Y₁.mulVec w), Matrix.vecMul_transpose]
    rw [heq]
    have hs1 := pow_le_pow_left₀ (euclNorm_nonneg _) h1_op 2
    rw [mul_pow, euclNorm_sq, euclNorm_sq] at hs1
    have hbd := mul_le_mul_of_nonneg_left h2_sq (sq_nonneg (2 / S_k))
    have hsc := mul_le_mul_of_nonneg_left (hs1.trans hbd) (inv_nonneg.mpr hn_pos.le)
    have hcoef : (n : ℝ)⁻¹ * ((2 / S_k) ^ 2 * (3 * (n : ℝ) / 2)) = 6 / S_k ^ 2 := by
      field_simp [hn_pos.ne', hS_pos.ne']; ring
    have hrhs : (n : ℝ)⁻¹ * ((2 / S_k) ^ 2 * (3 * (n : ℝ) / 2 * euclNormSq w)) = (6 / S_k ^ 2) * euclNormSq w := by
      rw [← hcoef]; ring
    linarith
  have hsym_Y : (D48WishartRidge.sampleCov n k Y₁).IsSymm := sampleCov_isSymm Y₁
  have hH : (D48WishartRidge.sampleCov n k Y₁).IsHermitian := hsym_Y
  let Q := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℝ)
  let μe := hH.eigenvalues
  have hQ1 : Q * Qᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ2 : Qᵀ * Q = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
    simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : D48WishartRidge.sampleCov n k Y₁ = Q * Matrix.diagonal μe * Qᵀ := by
    have hs' := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs'
    change D48WishartRidge.sampleCov n k Y₁ = Q * Matrix.diagonal (RCLike.ofReal ∘ μe) * Qᴴ at hs'
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs'
  have hμ_bd : ∀ i : Fin k, 0 ≤ μe i ∧ μe i ≤ 6 / S_k ^ 2 := fun i => by
    let e : Fin k → ℝ := Q.mulVec (Pi.single i (1 : ℝ))
    have he : euclNormSq e = 1 := by
      dsimp only [e, euclNormSq]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]; simp [dotProduct, Pi.single_apply]
    have hAe : (D48WishartRidge.sampleCov n k Y₁).mulVec e = μe i • e := by
      dsimp only [e]
      calc (D48WishartRidge.sampleCov n k Y₁).mulVec (Q.mulVec (Pi.single i (1 : ℝ)))
          = (Q * Matrix.diagonal μe * Qᵀ).mulVec (Q.mulVec (Pi.single i (1 : ℝ))) := by rw [hspec]
        _ = Q.mulVec ((Matrix.diagonal μe).mulVec ((Qᵀ * Q).mulVec (Pi.single i (1 : ℝ)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = Q.mulVec ((Matrix.diagonal μe).mulVec (Pi.single i (1 : ℝ))) := by
              rw [hQ2, Matrix.one_mulVec]
        _ = μe i • Q.mulVec (Pi.single i (1 : ℝ)) := by
              have hdiag_e : (Matrix.diagonal μe).mulVec (Pi.single i (1 : ℝ) : Fin k → ℝ) = μe i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
                ext r; simp only [Matrix.mulVec_diagonal, Pi.single_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]; split_ifs with hr; exact congrArg μe hr; rfl
              rw [hdiag_e, Matrix.mulVec_smul]
    have hhi := hq e; rw [hAe, dotProduct_smul, smul_eq_mul] at hhi
    have hlo : 0 ≤ dotProduct e ((D48WishartRidge.sampleCov n k Y₁).mulVec e) := by
      rw [D48WishartRidge.sampleCov, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have : dotProduct e ((Y₁ᵀ * Y₁).mulVec e) = euclNormSq (Y₁.mulVec e) := by
        dsimp only [euclNormSq]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
      rw [this]; exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (euclNormSq_nonneg _)
    rw [hAe, dotProduct_smul, smul_eq_mul] at hlo
    have he' : dotProduct e e = 1 := he
    rw [he', mul_one] at hlo; rw [he', mul_one, he, mul_one] at hhi; exact ⟨hlo, hhi⟩
  have hsq_op : euclNormSq ((D48WishartRidge.sampleCov n k Y₁).mulVec v) ≤ (6 / S_k ^ 2) ^ 2 * euclNormSq v := by
    set g := Qᵀ.mulVec v
    have hg_sq : euclNormSq g = euclNormSq v := by
      dsimp only [euclNormSq, g]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.mulVec_mulVec, hQ1, Matrix.one_mulVec]
    have hl : euclNormSq ((D48WishartRidge.sampleCov n k Y₁).mulVec v) = ∑ i : Fin k, μe i ^ 2 * g i ^ 2 := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      dsimp only [euclNormSq]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ2, Matrix.one_mulVec]
      simp [dotProduct, Matrix.mulVec_diagonal, g]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hl, ← hg_sq]; unfold euclNormSq; simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := pow_le_pow_left₀ (hμ_bd i).1 (hμ_bd i).2 2
      nlinarith [mul_self_nonneg (g i), sq (g i)]
  rw [← Real.sqrt_sq (mul_nonneg (by positivity : 0 ≤ 6 / S_k ^ 2) (euclNorm_nonneg v)),
    mul_pow, euclNorm_sq]
  exact Real.sqrt_le_sqrt hsq_op

set_option maxHeartbeats 800000 in
/-- **D51 Main Theorem (`FULL_TARGET` — Finite-Sample BLT 2020 `λ = 0` Benign Overfitting)**:
On the genuine product Lebesgue-density Gaussian law
`μ = (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))`,
for arbitrary `n, k ≥ 1`, `q : ℕ`, positive diagonal spikes `s₁ : Fin k → ℝ`, arbitrary tail
`s₂ : Fin q → ℝ` (`0 ≤ s₂_j ≤ L₂`, `r_k = S_k / L₂ ≥ 256 (n log 9 + s₂t)`), `n ≥ 256 (k log 9 + s₁t)`,
arbitrary spike signal `β₁ : Fin k → ℝ`, and ANY noise scale `σ ≥ 0`:
with probability **`≥ 1 - 2 e^{-s₁t} - 3 e^{-s₂t} - 2 e^{-sε}`**, the **`λ = 0`** minimum-norm
interpolator `βhat = Xᵀ (X Xᵀ)⁻¹ y` **interpolates ALL `n` noisy labels (`X βhat = y`)** and
satisfies the exact finite-sample BLT excess-risk bound (bias `O((S_k²/n²) ∑ β₁_j²/s₁_j)` +
variance `O(σ² (k/n + n/R_k(Σ)))`)! -/
theorem blt_finite_sample_benign_overfitting {n k q : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (s₁ : Fin k → ℝ) (hs₁ : ∀ j, 0 < s₁ j)
    (s₂ : Fin q → ℝ) (hs₂ : ∀ j, 0 ≤ s₂ j) {L₂ : ℝ} (hL₂ : 0 ≤ L₂) (hs₂L : ∀ j, s₂ j ≤ L₂)
    (β₁ : Fin k → ℝ) {σ s₁t s₂t sε : ℝ}
    (hσ : 0 ≤ σ) (hs₁t : 0 ≤ s₁t) (hs₂t : 0 ≤ s₂t) (hsε : 0 ≤ sε)
    (hn_spikes : 256 * ((k : ℝ) * Real.log 9 + s₁t) ≤ (n : ℝ))
    (hrk : 256 * L₂ * ((n : ℝ) * Real.log 9 + s₂t) ≤ ∑ j : Fin q, s₂ j)
    (hS_pos : 0 < ∑ j : Fin q, s₂ j) :
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let S_k := ∑ j : Fin q, s₂ j
    let Q_k := ∑ j : Fin q, s₂ j ^ 2
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1
      let Z₂ := matOfVec n q ω.2.1
      let ε := ω.2.2
      let X₁ := Z₁ * D₁
      let X₂ := Z₂ * D₂
      let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + σ • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁
      let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
        20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
        σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
          8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)} ≥
      1 - ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε)) := by
  intro μ S_k Q_k D₁ D₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let G1 : Set (Fin (n * k) → ℝ) := {z₁ | ∀ v : Fin k → ℝ,
    ((n : ℝ) / 2) * euclNormSq v ≤ dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ∧
    dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤ (3 * (n : ℝ) / 2) * euclNormSq v}
  let G2a : Set (Fin (n * q) → ℝ) := {z₂ |
    let X₂ := matOfVec n q z₂ * D₂
    ∀ v : Fin n → ℝ,
      (S_k / 2) * euclNormSq v ≤ dotProduct v ((X₂ * X₂ᵀ).mulVec v) ∧
      dotProduct v ((X₂ * X₂ᵀ).mulVec v) ≤ (3 * S_k / 2) * euclNormSq v}
  let G2b : Set (Fin (n * q) → ℝ) := {z₂ |
    ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (matOfVec n q z₂ i j) ^ 2 ≤
      2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t}
  have hE1_bd : stdGaussMeasure (n * k) G1ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hconc := wishart_isotropic_opNorm_concentration hn hk hs₁t
    refine (measure_mono ?_).trans hconc
    intro z₁ hz₁ hOp; apply hz₁; intro v
    set x₁ := (k : ℝ) * Real.log 9 + s₁t
    set ε₁ := 2 * (2 * Real.sqrt (x₁ / (n : ℝ)) + 2 * x₁ / (n : ℝ))
    have hε₁ : ε₁ ≤ 1 / 2 := by
      have hx₁_nn : 0 ≤ x₁ := add_nonneg (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))) hs₁t
      have hdiv : x₁ / (n : ℝ) ≤ 1 / 256 := by rw [div_le_iff₀ hn_pos]; dsimp only [x₁]; linarith
      have hsq : Real.sqrt (x₁ / (n : ℝ)) ≤ 1 / 16 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 16)]; exact Real.sqrt_le_sqrt (by linarith)
      dsimp only [ε₁]; rw [mul_div_assoc]; linarith
    have hcs : |dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v)| ≤ ε₁ * euclNormSq v := by
      calc |dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v)|
          ≤ euclNorm v * euclNorm ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v) :=
            abs_dotProduct_le_euclNorm_mul _ _
        _ ≤ euclNorm v * (ε₁ * euclNorm v) := mul_le_mul_of_nonneg_left (hOp v) (euclNorm_nonneg v)
        _ = ε₁ * euclNormSq v := by rw [← mul_left_comm, ← sq, euclNorm_sq]
    have hdiff : dotProduct v ((D48WishartRidge.sampleCov n k (matOfVec n k z₁) - 1).mulVec v) =
        (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) - euclNormSq v := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, D48WishartRidge.sampleCov, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul]; rfl
    rw [hdiff, abs_le] at hcs
    have h1 : (1 - ε₁) * euclNormSq v ≤ (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) := by
      linarith
    have h2 : (n : ℝ)⁻¹ * dotProduct v (((matOfVec n k z₁)ᵀ * matOfVec n k z₁).mulVec v) ≤ (1 + ε₁) * euclNormSq v := by
      linarith
    have hnn := euclNormSq_nonneg v
    have hlo := mul_le_mul_of_nonneg_left h1 hn_pos.le
    have hhi := mul_le_mul_of_nonneg_left h2 hn_pos.le
    rw [← mul_assoc (n : ℝ) ((n : ℝ)⁻¹), mul_inv_cancel₀ hn_pos.ne', one_mul] at hlo hhi
    constructor
    · refine le_trans ?_ hlo
      rw [show (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((1 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hnn) hn_pos.le
    · refine le_trans hhi ?_
      rw [show 3 * (n : ℝ) / 2 * euclNormSq v = (n : ℝ) * ((3 / 2 : ℝ) * euclNormSq v) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hnn) hn_pos.le
  have hE2a_bd : stdGaussMeasure (n * q) G2aᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) :=
    weighted_wishart_row_gram_sandwich hn s₂ hL₂ hs₂ hs₂L hs₂t hrk
  have hE2b_bd : stdGaussMeasure (n * q) G2bᶜ ≤ ENNReal.ofReal (Real.exp (-s₂t)) := by
    let w : Fin (n * q) → ℝ := fun r => s₂ (finProdFinEquiv.symm r).2 ^ 2
    have hw0 : ∀ r, 0 ≤ w r := fun r => sq_nonneg _
    have hwL : ∀ r, w r ≤ L₂ ^ 2 := fun r => by
      dsimp only [w]; nlinarith [hs₂ (finProdFinEquiv.symm r).2, hs₂L (finProdFinEquiv.symm r).2]
    have hSw : ∑ r : Fin (n * q), w r = (n : ℝ) * Q_k := by
      rw [show ∑ r : Fin (n * q), w r = ∑ p : Fin n × Fin q, w (finProdFinEquiv p) from
        (Equiv.sum_comp finProdFinEquiv w).symm, Fintype.sum_prod_type]
      simp only [w, Equiv.symm_apply_apply, Q_k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hQw : ∑ r : Fin (n * q), w r ^ 2 ≤ L₂ ^ 2 * ((n : ℝ) * Q_k) := by
      rw [← hSw, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => by nlinarith [hw0 r, hwL r]
    have hthr : 2 * Real.sqrt ((∑ r : Fin (n * q), w r ^ 2) * s₂t) + 2 * L₂ ^ 2 * s₂t ≤
        (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t := by
      have ham : 2 * Real.sqrt ((∑ r : Fin (n * q), w r ^ 2) * s₂t) ≤ (n : ℝ) * Q_k + L₂ ^ 2 * s₂t := by
        have h1 : (∑ r : Fin (n * q), w r ^ 2) * s₂t ≤ ((n : ℝ) * Q_k) * (L₂ ^ 2 * s₂t) := by
          nlinarith [hQw]
        have h2 : 2 * Real.sqrt (((n : ℝ) * Q_k) * (L₂ ^ 2 * s₂t)) ≤ (n : ℝ) * Q_k + L₂ ^ 2 * s₂t := by
          have ha : 0 ≤ (n : ℝ) * Q_k := mul_nonneg hn_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hb : 0 ≤ L₂ ^ 2 * s₂t := mul_nonneg (sq_nonneg _) hs₂t
          nlinarith [Real.sq_sqrt (mul_nonneg ha hb),
            sq_nonneg (Real.sqrt ((n : ℝ) * Q_k) - Real.sqrt (L₂ ^ 2 * s₂t)),
            Real.sqrt_mul ha (L₂ ^ 2 * s₂t), Real.sq_sqrt ha, Real.sq_sqrt hb]
        exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h1) (by norm_num)).trans h2
      linarith
    have hu := stdGaussMeasure_weighted_chiSq_upper_tail w (sq_nonneg L₂) hw0 hwL hs₂t
    dsimp only at hu
    refine (measure_mono ?_).trans hu
    intro z₂ hz₂
    simp only [Set.mem_compl_iff, G2b, Set.mem_setOf_eq, not_le] at hz₂
    simp only [Set.mem_setOf_eq]
    have hsum_eq : ∑ r : Fin (n * q), w r * z₂ r ^ 2 =
        ∑ i : Fin n, ∑ j : Fin q, s₂ j ^ 2 * (matOfVec n q z₂ i j) ^ 2 := by
      rw [show ∑ r : Fin (n * q), w r * z₂ r ^ 2 =
          ∑ p : Fin n × Fin q, w (finProdFinEquiv p) * z₂ (finProdFinEquiv p) ^ 2 from
        (Equiv.sum_comp finProdFinEquiv _).symm, Fintype.sum_prod_type]
      simp only [w, Equiv.symm_apply_apply, matOfVec]
    rw [hsum_eq, hSw]; linarith
  let Bsp : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := {ω |
    ω.1 ∈ G1 ∧ ω.2.1 ∈ G2a ∧
    let A₂ := (matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ
    (6 * (n : ℝ) / S_k ^ 2) * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) <
      euclNormSq ((matOfVec n k ω.1)ᵀ.mulVec (A₂⁻¹.mulVec ω.2.2))}
  let Btl : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := {ω |
    ω.1 ∈ G1 ∧ ω.2.1 ∈ G2a ∧
    let X₂ := matOfVec n q ω.2.1 * D₂
    let A := X₂ * X₂ᵀ + (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ
    let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
    (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B < dotProduct ω.2.2 (B.mulVec ω.2.2)}
  have hM_Z₁ : ∀ i j, Measurable fun z₁ : Fin (n * k) → ℝ => matOfVec n k z₁ i j :=
    fun i j => measurable_pi_apply _
  have hM_Z₂ : ∀ i j, Measurable fun z₂ : Fin (n * q) → ℝ => matOfVec n q z₂ i j :=
    fun i j => measurable_pi_apply _
  have hG1_meas : MeasurableSet G1 := measurableSet_quad_sandwich
    (fun z₁ => (matOfVec n k z₁)ᵀ * matOfVec n k z₁)
    (fun i j => by
      change Measurable fun z₁ => ∑ r : Fin n, matOfVec n k z₁ r i * matOfVec n k z₁ r j
      exact Finset.measurable_sum _ fun r _ => (hM_Z₁ r i).mul (hM_Z₁ r j)) _ _
  have hM_X₂ : ∀ i j, Measurable fun z₂ : Fin (n * q) → ℝ => (matOfVec n q z₂ * D₂) i j :=
    fun i j => by
      simp only [Matrix.mul_apply, D₂, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hM_Z₂ i j).mul_const _
  have hG2a_meas : MeasurableSet G2a := measurableSet_quad_sandwich
    (fun z₂ => (matOfVec n q z₂ * D₂) * (matOfVec n q z₂ * D₂)ᵀ)
    (fun i j => by
      change Measurable fun z₂ => ∑ r : Fin q, (matOfVec n q z₂ * D₂) i r * (matOfVec n q z₂ * D₂) j r
      exact Finset.measurable_sum _ fun r _ => (hM_X₂ i r).mul (hM_X₂ j r)) _ _
  have hM_A₂inv : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹ i j :=
    measurable_mat_inv _ fun i j => by
      change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        ∑ r : Fin q, (matOfVec n q ω.2.1 * D₂) i r * (matOfVec n q ω.2.1 * D₂) j r
      exact Finset.measurable_sum _ fun r _ =>
        ((hM_X₂ i r).comp (measurable_fst.comp measurable_snd)).mul
          ((hM_X₂ j r).comp (measurable_fst.comp measurable_snd))
  have hM_X₁ : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      (matOfVec n k ω.1 * D₁) i j := fun i j => by
    simp only [Matrix.mul_apply, D₁, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact ((hM_Z₁ i j).comp measurable_fst).mul_const _
  have hM_Ainv : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
      ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
       (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ)⁻¹ i j :=
    measurable_mat_inv _ fun i j => by
      change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        (∑ r : Fin q, (matOfVec n q ω.2.1 * D₂) i r * (matOfVec n q ω.2.1 * D₂) j r) +
        (∑ r : Fin k, (matOfVec n k ω.1 * D₁) i r * (matOfVec n k ω.1 * D₁) j r)
      exact (Finset.measurable_sum _ fun r _ =>
        ((hM_X₂ i r).comp (measurable_fst.comp measurable_snd)).mul
          ((hM_X₂ j r).comp (measurable_fst.comp measurable_snd))).add
        (Finset.measurable_sum _ fun r _ => (hM_X₁ i r).mul (hM_X₁ j r))
  have hBsp_meas : MeasurableSet Bsp := by
    refine (hG1_meas.preimage measurable_fst).inter
      ((hG2a_meas.preimage (measurable_fst.comp measurable_snd)).inter ?_)
    change MeasurableSet {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      (6 * (n : ℝ) / S_k ^ 2) * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) <
      ∑ j : Fin k,
        ((matOfVec n k ω.1)ᵀ.mulVec (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec ω.2.2)) j *
        ((matOfVec n k ω.1)ᵀ.mulVec (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec ω.2.2)) j}
    refine measurableSet_lt measurable_const (Finset.measurable_sum _ fun j _ => ?_)
    have hv : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        ((matOfVec n k ω.1)ᵀ.mulVec (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec ω.2.2)) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.measurable_sum _ fun i _ =>
        ((hM_Z₁ i j).comp measurable_fst).mul (Finset.measurable_sum _ fun r _ =>
          (hM_A₂inv i r).mul ((measurable_pi_apply r).comp (measurable_snd.comp measurable_snd)))
    exact hv.mul hv
  have hBtl_meas : MeasurableSet Btl := by
    refine (hG1_meas.preimage measurable_fst).inter
      ((hG2a_meas.preimage (measurable_fst.comp measurable_snd)).inter ?_)
    have hM_B : ∀ i j, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        let X₂ := matOfVec n q ω.2.1 * D₂
        let A := X₂ * X₂ᵀ + (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ
        (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹) i j := fun i j => by
      have hM_mid : ∀ a b, Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
          ((matOfVec n q ω.2.1 * D₂) * Matrix.diagonal s₂ * (matOfVec n q ω.2.1 * D₂)ᵀ) a b :=
        fun a b => by
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Finset.measurable_sum _ fun r _ =>
            (((hM_X₂ a r).comp (measurable_fst.comp measurable_snd)).mul_const _).mul
              ((hM_X₂ b r).comp (measurable_fst.comp measurable_snd))
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun b _ =>
        (Finset.measurable_sum _ fun a _ => (hM_Ainv i a).mul (hM_mid a b)).mul (hM_Ainv b j)
    have hM_rhs : Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        let X₂ := matOfVec n q ω.2.1 * D₂
        let A := X₂ * X₂ᵀ + (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ
        let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
        dotProduct ω.2.2 (B.mulVec ω.2.2) := by
      change Measurable fun ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) =>
        ∑ i : Fin n, ω.2.2 i * ∑ j : Fin n,
          (let X₂ := matOfVec n q ω.2.1 * D₂
           let A := X₂ * X₂ᵀ + (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ
           (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹) i j) * ω.2.2 j
      refine Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).mul
          (Finset.measurable_sum _ fun j _ =>
            (hM_B i j).mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    exact measurableSet_lt
      (measurable_const.mul (Finset.measurable_sum _ fun i _ => hM_B i i))
      hM_rhs
  -- Tonelli bounds on `Bsp` and `Btl`!
  have hBsp_bd : μ Bsp ≤ ENNReal.ofReal (Real.exp (-sε)) := by
    rw [show μ Bsp = ∫⁻ z₁, ∫⁻ z₂, stdGaussMeasure n {ε | (z₁, z₂, ε) ∈ Bsp}
        ∂stdGaussMeasure (n * q) ∂stdGaussMeasure (n * k) by
      dsimp only [μ]; rw [Measure.prod_apply hBsp_meas]
      refine lintegral_congr fun z₁ => ?_
      exact Measure.prod_apply (hBsp_meas.preimage (measurable_const.prodMk measurable_id))]
    calc _ ≤ ∫⁻ _z₁, ∫⁻ _z₂, ENNReal.ofReal (Real.exp (-sε))
              ∂stdGaussMeasure (n * q) ∂stdGaussMeasure (n * k) := by
            refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
            by_cases h1 : z₁ ∈ G1
            · by_cases h2 : z₂ ∈ G2a
              · let Z₁ := matOfVec n k z₁
                let X₂ := matOfVec n q z₂ * D₂
                let A₂ := X₂ * X₂ᵀ
                have hA₂_symm : A₂.IsSymm := by ext i j; simp [A₂, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
                obtain ⟨_, hA₂inv_symm, _, _, _, hA₂inv_op⟩ :=
                  pd_matrix_inv_exists hA₂_symm (by positivity : 0 < S_k / 2) (fun v => (h2 v).1)
                let Y₁ := A₂⁻¹ * Z₁
                have hY_op : OpNormLe (D48WishartRidge.sampleCov n k Y₁) (6 / S_k ^ 2) :=
                  y1_sampleCov_opNormLe hn hS_pos Z₁ A₂ (fun v => (h1 v).2) hA₂inv_op
                have htail := fixed_design_noise_tail hn hk Y₁ (by positivity) hY_op hsε
                refine (measure_mono ?_).trans htail
                intro ε hε
                simp only [Set.mem_setOf_eq, Bsp, h1, h2, true_and] at hε
                simp only [Set.mem_setOf_eq]
                have hYtr : Y₁ᵀ.mulVec ε = Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε) := by
                  dsimp only [Y₁]; rw [Matrix.transpose_mul, hA₂inv_symm.eq, Matrix.mulVec_mulVec]
                rw [hYtr]
                have hsq_n : euclNorm ((n : ℝ)⁻¹ • Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) =
                    (n : ℝ)⁻¹ * euclNorm (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) := by
                  have hnn : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr hn_pos.le
                  rw [euclNorm, euclNorm, show euclNormSq ((n : ℝ)⁻¹ • Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) =
                    (n : ℝ)⁻¹ ^ 2 * euclNormSq (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) by
                    simp [euclNormSq, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnn]
                rw [hsq_n]
                have hgt : Real.sqrt ((6 * (n : ℝ) / S_k ^ 2) * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε)) <
                    euclNorm (Z₁ᵀ.mulVec (A₂⁻¹.mulVec ε)) := by
                  exact lt_of_pow_lt_pow_left₀ 2 (euclNorm_nonneg _) (by
                    rw [Real.sq_sqrt (by positivity), euclNorm_sq]; exact hε)
                have hrew : (n : ℝ)⁻¹ * Real.sqrt ((6 * (n : ℝ) / S_k ^ 2) * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε)) =
                    Real.sqrt (6 / S_k ^ 2 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ)) := by
                  rw [← Real.sqrt_sq (inv_nonneg.mpr hn_pos.le), ← Real.sqrt_mul (sq_nonneg _)]
                  congr 1; field_simp [hn_pos.ne', hS_pos.ne']
                rw [← hrew]; exact mul_lt_mul_of_pos_left hgt (inv_pos.mpr hn_pos)
              · simp [Bsp, h2]
            · simp [Bsp, h1]
      _ = ENNReal.ofReal (Real.exp (-sε)) := by
            simp [lintegral_const, measure_univ]
  have hBtl_bd : μ Btl ≤ ENNReal.ofReal (Real.exp (-sε)) := by
    rw [show μ Btl = ∫⁻ z₁, ∫⁻ z₂, stdGaussMeasure n {ε | (z₁, z₂, ε) ∈ Btl}
        ∂stdGaussMeasure (n * q) ∂stdGaussMeasure (n * k) by
      dsimp only [μ]; rw [Measure.prod_apply hBtl_meas]
      refine lintegral_congr fun z₁ => ?_
      exact Measure.prod_apply (hBtl_meas.preimage (measurable_const.prodMk measurable_id))]
    calc _ ≤ ∫⁻ _z₁, ∫⁻ _z₂, ENNReal.ofReal (Real.exp (-sε))
              ∂stdGaussMeasure (n * q) ∂stdGaussMeasure (n * k) := by
            refine lintegral_mono fun z₁ => lintegral_mono fun z₂ => ?_
            by_cases h1 : z₁ ∈ G1
            · by_cases h2 : z₂ ∈ G2a
              · let X₁ := matOfVec n k z₁ * D₁
                let X₂ := matOfVec n q z₂ * D₂
                let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
                have hA₂_symm : (X₂ * X₂ᵀ).IsSymm := by ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
                have hA_symm : A.IsSymm := by ext i j; simp [A, Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
                obtain ⟨hA_pd, _, _⟩ := woodbury_split X₁ (by positivity : 0 < S_k / 2) hA₂_symm (fun v => (h2 v).1)
                obtain ⟨_, hAinv_symm, _, _, _, _⟩ := pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd
                let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
                have hB_symm : B.IsSymm := by
                  dsimp only [B]; change (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹)ᵀ = _
                  rw [Matrix.transpose_mul (A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ)) A⁻¹,
                    Matrix.transpose_mul A⁻¹ (X₂ * Matrix.diagonal s₂ * X₂ᵀ), hAinv_symm.eq,
                    Matrix.transpose_mul (X₂ * Matrix.diagonal s₂) X₂ᵀ,
                    Matrix.transpose_mul X₂ (Matrix.diagonal s₂),
                    Matrix.transpose_transpose X₂]
                  have hDs : (Matrix.diagonal s₂)ᵀ = Matrix.diagonal s₂ := by
                    ext i j; by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, eq_comm]
                  rw [hDs]; simp only [Matrix.mul_assoc]
                have hB_psd : ∀ v, 0 ≤ dotProduct v (B.mulVec v) := fun v => by
                  have h1_eq : dotProduct v (B.mulVec v) =
                      dotProduct (X₂ᵀ.mulVec (A⁻¹.mulVec v))
                        ((Matrix.diagonal s₂).mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec v))) := by
                    dsimp only [B]; rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
                      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
                    have : Matrix.vecMul v A⁻¹ = A⁻¹.mulVec v := by
                      ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, hAinv_symm.apply, mul_comm]
                    rw [this, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                      ← Matrix.mulVec_mulVec]
                  rw [h1_eq]; simp only [dotProduct, Matrix.mulVec_diagonal]
                  exact Finset.sum_nonneg fun j _ => by nlinarith [hs₂ j, sq_nonneg (X₂ᵀ.mulVec (A⁻¹.mulVec v) j)]
                have ht := psd_quadForm_upper_tail hB_symm hB_psd hsε
                refine (measure_mono ?_).trans ht
                intro ε hε; simp only [Set.mem_setOf_eq, Btl, h1, h2, true_and] at hε ⊢; exact hε
              · simp [Btl, h2]
            · simp [Btl, h1]
      _ = ENNReal.ofReal (Real.exp (-sε)) := by
            simp [lintegral_const, measure_univ]
  -- Assemble union bound on `μ (Goodᶜ) ≤ 2 e^{-s₁t} + 3 e^{-s₂t} + 2 e^{-sε}`!
  let E1 : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := Prod.fst ⁻¹' G1ᶜ
  let E2a : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := (Prod.fst ∘ Prod.snd) ⁻¹' G2aᶜ
  let E2b : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) := (Prod.fst ∘ Prod.snd) ⁻¹' G2bᶜ
  have hE1_m : μ E1 ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) := by
    have hm : μ E1 = stdGaussMeasure (n * k) G1ᶜ := by
      dsimp only [μ, E1]; rw [Measure.prod_apply_symm (hG1_meas.compl.preimage measurable_fst)]
      simp [measure_univ]
    exact hm ▸ hE1_bd
  have hE2a_m : μ E2a ≤ ENNReal.ofReal (2 * Real.exp (-s₂t)) := by
    have hm : μ E2a = stdGaussMeasure (n * q) G2aᶜ := by
      dsimp only [μ, E2a]; rw [Measure.prod_apply (hG2a_meas.compl.preimage (measurable_fst.comp measurable_snd))]
      have hmid : ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n)) (Prod.fst ⁻¹' G2aᶜ) =
          stdGaussMeasure (n * q) G2aᶜ := by
        rw [Measure.prod_apply_symm (hG2a_meas.compl.preimage measurable_fst)]
        simp [measure_univ]
      simp [hmid, measure_univ]
    exact hm ▸ hE2a_bd
  have hG2b_meas : MeasurableSet G2b :=
    measurableSet_le (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        measurable_const.mul ((hM_Z₂ i j).pow_const 2)) measurable_const
  have hE2b_m : μ E2b ≤ ENNReal.ofReal (Real.exp (-s₂t)) := by
    have hm : μ E2b = stdGaussMeasure (n * q) G2bᶜ := by
      dsimp only [μ, E2b]; rw [Measure.prod_apply (hG2b_meas.compl.preimage (measurable_fst.comp measurable_snd))]
      have hmid : ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n)) (Prod.fst ⁻¹' G2bᶜ) =
          stdGaussMeasure (n * q) G2bᶜ := by
        rw [Measure.prod_apply_symm (hG2b_meas.compl.preimage measurable_fst)]
        simp [measure_univ]
      simp [hmid, measure_univ]
    exact hm ▸ hE2b_bd
  let Good : Set ((Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ)) :=
    {ω | let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
         let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
         let y := X₁.mulVec β₁ + σ • ε
         let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
         IsUnit A ∧
         X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
         (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤
           20 * (S_k ^ 2 / (n : ℝ) ^ 2) * (∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2) +
           σ ^ 2 * (108 * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) / (n : ℝ) +
             8 * (1 + 2 * Real.sqrt sε + 2 * sε) * (2 * (n : ℝ) * Q_k + 3 * L₂ ^ 2 * s₂t) / S_k ^ 2)}
  have hsub : Goodᶜ ⊆ E1 ∪ E2a ∪ E2b ∪ Bsp ∪ Btl := by
    intro ω hω
    by_contra hnone
    simp only [Set.mem_union, not_or, E1, E2a, E2b, Set.mem_preimage, Set.mem_compl_iff,
      Function.comp_apply, not_not] at hnone
    obtain ⟨⟨⟨⟨h1, h2a⟩, h2b⟩, hsp⟩, htl⟩ := hnone
    have hsp' : euclNormSq ((matOfVec n k ω.1)ᵀ.mulVec
        (((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ)⁻¹.mulVec ω.2.2)) ≤
        (6 * (n : ℝ) / S_k ^ 2) * ((k : ℝ) + 2 * Real.sqrt ((k : ℝ) * sε) + 2 * sε) := by
      by_contra hgt; push_neg at hgt; exact hsp ⟨h1, h2a, hgt⟩
    have htl' : let X₂ := matOfVec n q ω.2.1 * D₂
        let A := X₂ * X₂ᵀ + (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ
        let B := A⁻¹ * (X₂ * Matrix.diagonal s₂ * X₂ᵀ) * A⁻¹
        dotProduct ω.2.2 (B.mulVec ω.2.2) ≤ (1 + 2 * Real.sqrt sε + 2 * sε) * Matrix.trace B := by
      by_contra hgt; push_neg at hgt; exact htl ⟨h1, h2a, hgt⟩
    have hdet := blt_deterministic_excess_risk s₁ hs₁ s₂ hs₂ hL₂ hs₂L
      (matOfVec n k ω.1) (matOfVec n q ω.2.1) β₁ ω.2.2 hσ hs₂t hsε hn
      (fun v => (h1 v).1) (fun v => (h1 v).2) h2a hrk hS_pos hsp' h2b htl'
    have hA₂_symm : ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
    have hA_symm : ((matOfVec n q ω.2.1 * D₂) * (matOfVec n q ω.2.1 * D₂)ᵀ +
        (matOfVec n k ω.1 * D₁) * (matOfVec n k ω.1 * D₁)ᵀ).IsSymm := by
      ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
    obtain ⟨hA_pd, _, _⟩ := woodbury_split (matOfVec n k ω.1 * D₁) (by positivity : 0 < S_k / 2)
      hA₂_symm (fun v => (h2a v).1)
    have hunit := (pd_matrix_inv_exists hA_symm (by positivity : 0 < S_k / 2) hA_pd).1
    exact hω ⟨hunit, hdet.1, hdet.2⟩
  have hbad : μ Goodᶜ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε)) := by
    calc μ Goodᶜ
        ≤ μ (E1 ∪ E2a ∪ E2b ∪ Bsp ∪ Btl) := measure_mono hsub
      _ ≤ μ E1 + μ E2a + μ E2b + μ Bsp + μ Btl := by
          have u1 := measure_union_le (E1 ∪ E2a ∪ E2b ∪ Bsp) Btl (μ := μ)
          have u2 := measure_union_le (E1 ∪ E2a ∪ E2b) Bsp (μ := μ)
          have u3 := measure_union_le (E1 ∪ E2a) E2b (μ := μ)
          have u4 := measure_union_le E1 E2a (μ := μ)
          calc μ (E1 ∪ E2a ∪ E2b ∪ Bsp ∪ Btl)
              ≤ μ (E1 ∪ E2a ∪ E2b ∪ Bsp) + μ Btl := u1
            _ ≤ (μ (E1 ∪ E2a ∪ E2b) + μ Bsp) + μ Btl := add_le_add u2 le_rfl
            _ ≤ ((μ (E1 ∪ E2a) + μ E2b) + μ Bsp) + μ Btl := add_le_add (add_le_add u3 le_rfl) le_rfl
            _ ≤ (((μ E1 + μ E2a) + μ E2b) + μ Bsp) + μ Btl := add_le_add (add_le_add (add_le_add u4 le_rfl) le_rfl) le_rfl
      _ ≤ ENNReal.ofReal (2 * Real.exp (-s₁t)) + ENNReal.ofReal (2 * Real.exp (-s₂t)) +
            ENNReal.ofReal (Real.exp (-s₂t)) + ENNReal.ofReal (Real.exp (-sε)) +
            ENNReal.ofReal (Real.exp (-sε)) :=
          add_le_add (add_le_add (add_le_add (add_le_add hE1_m hE2a_m) hE2b_m) hBsp_bd) hBtl_bd
      _ = ENNReal.ofReal (2 * Real.exp (-s₁t) + 3 * Real.exp (-s₂t) + 2 * Real.exp (-sε)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hprob : μ Good + μ Goodᶜ ≥ 1 := by
    calc (1 : ℝ≥0∞) = μ Set.univ := (measure_univ).symm
      _ = μ (Good ∪ Goodᶜ) := by rw [Set.union_compl_self]
      _ ≤ μ Good + μ Goodᶜ := measure_union_le Good Goodᶜ
  exact tsub_le_iff_right.mpr (hprob.trans (add_le_add le_rfl hbad))

/-! ### 5. Concrete Quantitative Witness (`n = 2000, k = 1, q = 2×10⁶`, `λ = 0`) -/

private lemma d51_witness_param (n k q : ℕ) (hn_eq : n = 2000) (hk_eq : k = 1) (hq_eq : q = 2000000) :
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 7 * Real.exp (-2) ∧
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 1} ≥
      ENNReal.ofReal (1 - 7 * Real.exp (-2)) := by
  intro s₁ s₂ β₁ μ D₁ D₂
  have hexp_lt : 7 * Real.exp (-2) < 1 := by
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (7.3 : ℝ) < Real.exp 2 := by
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]; nlinarith
    rw [Real.exp_neg, show 7 * (Real.exp 2)⁻¹ = 7 / Real.exp 2 by ring, div_lt_one (Real.exp_pos _)]
    linarith
  have hlog9 : Real.log 9 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 9)]
    have he : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h3]; nlinarith
  have hcard_q : ((Finset.univ : Finset (Fin q)).card : ℝ) = 2000000 := by
    rw [Finset.card_univ, Fintype.card_fin, hq_eq]; norm_num
  have hS_eq : ∑ j : Fin q, s₂ j = 1 := by
    calc ∑ j : Fin q, s₂ j = ∑ _j : Fin q, ((1 : ℝ) / 2000000) := Finset.sum_congr rfl fun _ _ => rfl
      _ = (Finset.univ : Finset (Fin q)).card • ((1 : ℝ) / 2000000) := Finset.sum_const _
      _ = ((Finset.univ : Finset (Fin q)).card : ℝ) * ((1 : ℝ) / 2000000) := nsmul_eq_mul _ _
      _ = 1 := by rw [hcard_q]; norm_num
  have hQ_eq : ∑ j : Fin q, s₂ j ^ 2 = 1 / 2000000 := by
    calc ∑ j : Fin q, s₂ j ^ 2 = ∑ _j : Fin q, (((1 : ℝ) / 2000000) ^ 2) := Finset.sum_congr rfl fun _ _ => rfl
      _ = (Finset.univ : Finset (Fin q)).card • (((1 : ℝ) / 2000000) ^ 2) := Finset.sum_const _
      _ = ((Finset.univ : Finset (Fin q)).card : ℝ) * (((1 : ℝ) / 2000000) ^ 2) := nsmul_eq_mul _ _
      _ = 1 / 2000000 := by rw [hcard_q]; norm_num
  have hn_cast : (n : ℝ) = 2000 := by rw [hn_eq]; norm_num
  have hk_cast : (k : ℝ) = 1 := by rw [hk_eq]; norm_num
  have hn_sp' : 256 * ((k : ℝ) * Real.log 9 + 2) ≤ (n : ℝ) := by rw [hn_cast, hk_cast]; linarith only [hlog9]
  have hrk : 256 * ((1 : ℝ) / 2000000) * ((n : ℝ) * Real.log 9 + 2) ≤ ∑ j : Fin q, s₂ j := by
    rw [hS_eq, hn_cast]; linarith only [hlog9]
  have hs₁_pos : ∀ j : Fin k, 0 < s₁ j := fun _ => one_pos
  have hs₂_nn : ∀ j : Fin q, 0 ≤ s₂ j := fun _ => div_nonneg zero_le_one (by norm_num)
  have hS_pos : 0 < ∑ j : Fin q, s₂ j := by rw [hS_eq]; exact one_pos
  have hmain := blt_finite_sample_benign_overfitting (n := n) (k := k) (q := q)
    (by omega) (by omega)
    s₁ hs₁_pos s₂ hs₂_nn
    (L₂ := 1 / 2000000) (div_nonneg zero_le_one (by norm_num)) (fun _ => le_rfl) β₁ (σ := 1)
    (s₁t := 2) (s₂t := 2) (sε := 2) zero_le_one (by norm_num) (by norm_num) (by norm_num)
    hn_sp' hrk hS_pos
  refine ⟨by linarith only [hexp_lt], ?_⟩
  have hprob_eq : (1 : ℝ≥0∞) - ENNReal.ofReal (2 * Real.exp (-2) + 3 * Real.exp (-2) + 2 * Real.exp (-2)) =
      ENNReal.ofReal (1 - 7 * Real.exp (-2)) := by
    rw [show 2 * Real.exp (-2) + 3 * Real.exp (-2) + 2 * Real.exp (-2) = 7 * Real.exp (-2) by ring,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
  rw [← hprob_eq]
  have hrt2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsum_b : ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 = 1 := by
    have hconst : ∀ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 = (1 : ℝ) := fun _ => by dsimp only [s₁, β₁]; norm_num
    calc ∑ j : Fin k, (s₁ j)⁻¹ * β₁ j ^ 2 = ∑ _j : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun j _ => hconst j
      _ = (Finset.univ : Finset (Fin k)).card • (1 : ℝ) := Finset.sum_const _
      _ = ((Finset.univ : Finset (Fin k)).card : ℝ) * 1 := nsmul_eq_mul _ _
      _ = 1 := by rw [Finset.card_univ, Fintype.card_fin, hk_cast]; ring
  refine hmain.trans (measure_mono fun ω hω => ?_)
  dsimp only [Set.mem_setOf_eq] at hω ⊢
  refine ⟨hω.1, hω.2.1, hω.2.2.trans ?_⟩
  rw [hS_eq, hQ_eq, hsum_b, hn_cast, hk_cast, one_mul]
  nlinarith only [hrt2]

/-- **D51 Concrete Benign Overfitting Witness**:
`k = 1, n = 2000, q = 2,000,000`, `s₁ = ![1]`, `s₂ = fun _ => 1/(2×10⁶)`, `β₁ = ![1]`, `σ = 1`:
exact `S_k = 1, L₂ = Q_k = 5×10⁻⁷, r_k = R_k = 2×10⁶ ≥ 256 (2000 log 9 + 2)`:
with probability **`≥ 1 - 7 e^{-2} > 0`** on the genuine `4,000,002,000`-dimensional product
Gaussian law, `A = X Xᵀ` is invertible, **`βhat = Xᵀ A⁻¹ y` (`λ = 0`) achieves exact zero
training error on all `2000` noisy samples**, and its population excess risk is **`≤ 1`**
(in fact `≤ 0.631` despite `q = 2×10⁶ ≫ n = 2000` and `σ = 1` noise!). -/
theorem d51_benign_overfitting_witness :
    let n : ℕ := 2000
    let k : ℕ := 1
    let q : ℕ := 2000000
    let s₁ : Fin k → ℝ := fun _ => 1
    let s₂ : Fin q → ℝ := fun _ => (1 : ℝ) / 2000000
    let β₁ : Fin k → ℝ := fun _ => 1
    let μ := (stdGaussMeasure (n * k)).prod ((stdGaussMeasure (n * q)).prod (stdGaussMeasure n))
    let D₁ := Matrix.diagonal (fun j => Real.sqrt (s₁ j))
    let D₂ := Matrix.diagonal (fun j => Real.sqrt (s₂ j))
    (0 : ℝ) < 1 - 7 * Real.exp (-2) ∧
    μ {ω : (Fin (n * k) → ℝ) × (Fin (n * q) → ℝ) × (Fin n → ℝ) |
      let Z₁ := matOfVec n k ω.1; let Z₂ := matOfVec n q ω.2.1; let ε := ω.2.2
      let X₁ := Z₁ * D₁; let X₂ := Z₂ * D₂; let A := X₂ * X₂ᵀ + X₁ * X₁ᵀ
      let y := X₁.mulVec β₁ + (1 : ℝ) • ε
      let b₁ := X₁ᵀ.mulVec (A⁻¹.mulVec y) - β₁; let b₂ := X₂ᵀ.mulVec (A⁻¹.mulVec y)
      IsUnit A ∧
      X₁.mulVec (X₁ᵀ.mulVec (A⁻¹.mulVec y)) + X₂.mulVec (X₂ᵀ.mulVec (A⁻¹.mulVec y)) = y ∧
      (∑ j : Fin k, s₁ j * b₁ j ^ 2 + ∑ j : Fin q, s₂ j * b₂ j ^ 2) ≤ 1} ≥
      ENNReal.ofReal (1 - 7 * Real.exp (-2)) :=
  d51_witness_param 2000 1 2000000 rfl rfl rfl

end TheoryLab.NNSubRiemannian.D51BenignOverfitting

