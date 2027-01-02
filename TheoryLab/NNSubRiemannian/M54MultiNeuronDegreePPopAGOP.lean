import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M53DegreePNFAAndDispersion

/-!
# M54 (`M-2` | Multi-Neuron Upgrade of `M53`):
# Exact Arbitrary-`(m, d, p)` Gaussian Population `AGOP`,
# Odd-Degree Mean-Gradient Cross-Term Obstruction, and
# Universal Centered-Dispersion `M₁^{p+1}` NFA Exponent Theorem

Directly closes the #1 open gap left by `M53DegreePNFAAndDispersion` (`FRAMEWORK.md` row **`M-2`**):
`M53` established `popAGOP_p = c_p • M₁^{p+1}` for a **single neuron (`m = 1`)** under `stdGaussMeasure d`.
Here we generalize to **arbitrary width `m : ℕ`, input dimension `d ≥ 1`, and degree `p ≥ 1`**:

1. **Exact `d`-Dimensional Joint Gaussian Projection Moment (`integral_stdGauss_two_dot_pow`)**:
   For ALL `d ≥ 1`, `q : ℕ`, and `u v : Fin d → ℝ` (zero orthogonality/unit-norm assumptions):
   `∫ (uᵀ x)^q (vᵀ x)^q ∂stdGaussMeasure d = ∑_{t=0}^{⌊q/2⌋} C(q, 2t) (2q - 2t - 1)!! (2t - 1)!! ⟨u, v⟩^{q - 2t} (‖u‖² ‖v‖² - ⟨u, v⟩²)^t`.
   Proved via two-stage `O(d)` reduction (`D48.exists_orth_map_e0_to_unit` + `M37.orthEquiv_measurePreserving_stdGauss`).

2. **Exact Multi-Neuron Degree-`p` Mean Input Gradient, `AGOP`, and Centered Covariance**:
   - `powActMultiPopMeanGrad_even`: `ḡ = 0` identically for all even `p ≥ 1`.
   - `powActMultiPopMeanGrad_odd`: exact closed-form `ḡ` for all odd `p = 2k + 1`.
   - `powActMultiPopAGOP_eq_sum`: exact finite double sum for ALL `m, d ≥ 1, p ≥ 1`.
   - `powActMulti_quad_popAGOP_eq`: `p = 2` matches `M53`'s `Wᵀ (S_a (W Wᵀ) S_a) W` exactly.
   - `powActMulti_cubic_popAGOP_eq`: `p = 3` gives `ḡ ḡᵀ + (1/2) ∑_{j,l} a_j a_l ⟨w_j, w_l⟩² w_j w_lᵀ`.

3. **Universal All-`(m, d, p)` Orthogonal `1 : p`-Balanced Centered-Dispersion NFA Theorem**:
   - `featGram_pow_of_orth`: `(featGram W)^n = ∑_j ‖w_j‖^{2(n-1)} w_j w_jᵀ` for orthogonal rows.
   - `powActMulti_orth_bal_popAGOP_even`: even `p` ⇒ **`popAGOP = popGradCov = ((2p-3)!!/(p((p-1)!)²)) • M₁^{p+1}`**.
   - `powActMulti_orth_bal_popGradCov_odd`: odd `p = 2k+1` ⇒
     **`popGradCov = (((2p-3)!! - ((p-2)!!)²)/(p((p-1)!)²)) • M₁^{p+1}`** (ALL signs `a_j = ±‖w_j‖/√p`!
     Yields `p = 1 → 0`, `p = 3 → (1/6) M₁⁴`, `p = 5 → (1/30) M₁⁶`), while `popAGOP = ḡ ḡᵀ + popGradCov`!

4. **Concrete `m = 2, d = 2` Witness (`m54_multi_neuron_degree_p_witness`)**:
   - Cubic `p = 3` orthogonal `1:3`-balanced `m = 2`: `popAGOP 0 1 = ±27/4 ≠ 0` (refuting naive
     `m ≥ 2` transfer of `M53`'s `(1/4) M₁⁴` formula!), while `popGradCov = (1/6) M₁⁴ = (27/2) I₂`
     identically for both `a = ![1, 1]` and `a = ![1, -1]`.
   - Quartic `p = 4` orthogonal `1:4`-balanced `m = 2` (`W = 2 I₂, a = ![1, 1]`):
     `popAGOP = popGradCov = (5/48) M₁⁵ = (320/3) I₂`.
-/

open scoped BigOperators Matrix
open MeasureTheory
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.M31
open TheoryLab.NNSubRiemannian.M36
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar
open TheoryLab.NNSubRiemannian.D48WishartRidge
open TheoryLab.NNSubRiemannian.M53DegreePNFA

namespace TheoryLab.NNSubRiemannian.M54MultiNeuronDegreeP

/-! ### 1. Exact 1D & `d`-D Gaussian Moment Helpers -/

private lemma integrable_pow_stdGauss1 (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * stdGaussPdf1 x) volume := by
  let C : ℝ := 2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * (Real.sqrt (2 * Real.pi))⁻¹
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
  refine hdom.mono' ((measurable_id.pow_const n).mul stdGaussPdf1_measurable).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (stdGaussPdf1_pos x)]
  have hpow_exp : (x ^ 2 / 4) ^ n / (n.factorial : ℝ) ≤ Real.exp (x ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) (n + 1)
    exact (Finset.single_le_sum (f := fun i : ℕ => (x ^ 2 / 4) ^ i / (i.factorial : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans hsum
  have hbound : |x| ^ n ≤ 2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hterm : x ^ (2 * n) ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) := by
      have h1 : (x ^ 2) ^ n / (4 : ℝ) ^ n ≤ (n.factorial : ℝ) * Real.exp (x ^ 2 / 4) := by
        rw [← div_pow]; rw [div_le_iff₀ hfac] at hpow_exp; linarith
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ n)] at h1
      rw [pow_mul]; linarith
    have habs_le : |x| ^ n ≤ 1 + x ^ (2 * n) := by
      by_cases hx : |x| ≤ 1
      · have hnn : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; positivity
        linarith [pow_le_one₀ (abs_nonneg x) hx (n := n)]
      · push_neg at hx
        have : |x| ^ n ≤ |x| ^ (2 * n) := pow_le_pow_right₀ hx.le (by omega)
        rw [pow_mul, sq_abs, ← pow_mul] at this; linarith
    have hbig : (1 : ℝ) ≤ (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n)
          (one_le_pow₀ (by norm_num)))
        (Real.one_le_exp (by positivity))
    linarith
  unfold stdGaussPdf1
  have hexp_eq : Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2) = Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      ≤ (2 * (n.factorial : ℝ) * (4 : ℝ) ^ n * Real.exp (x ^ 2 / 4)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hbound (by positivity)
    _ = C * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 2)) := by dsimp only [C]; ring
    _ = C * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by rw [hexp_eq]

lemma integral_stdGaussPdf1_mul_pow_odd (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 1) * stdGaussPdf1 x = 0 := by
  have hodd : ∀ x : ℝ, (-x) ^ (2 * k + 1) * stdGaussPdf1 (-x) = -(x ^ (2 * k + 1) * stdGaussPdf1 x) := by
    intro x
    have hp : (-x) ^ (2 * k + 1) = -(x ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ x
    have hg : stdGaussPdf1 (-x) = stdGaussPdf1 x := by unfold stdGaussPdf1; simp
    rw [hp, hg]; ring
  have hsym := integral_neg_eq_self (fun x : ℝ => x ^ (2 * k + 1) * stdGaussPdf1 x) volume
  have hneg : ∫ x : ℝ, (-x) ^ (2 * k + 1) * stdGaussPdf1 (-x) =
      -(∫ x : ℝ, x ^ (2 * k + 1) * stdGaussPdf1 x) := by
    simp_rw [hodd]; exact integral_neg _
  linarith

private lemma pi_prod_integral_m54 {k : ℕ} (f : Fin k → ℝ → ℝ) (hf : ∀ i, Integrable (f i) volume) :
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
      funext z; simp [Fin.prod_univ_succ, Fin.tail]
    refine ⟨?_, ?_⟩
    · rw [hrew]; exact hmp.integrable_comp_of_integrable hprod_int
    · rw [hrew]
      exact (hmp.integral_comp (MeasurableEquiv.piFinSuccAbove _ 0).measurableEmbedding
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i))).trans
        (by
          rw [Measure.volume_eq_prod,
            MeasureTheory.integral_prod_mul (f 0) (fun y : Fin k → ℝ => ∏ i : Fin k, f i.succ (y i)),
            hrest.2, Fin.prod_univ_succ])

private lemma integral_stdGauss_two_coords {d : ℕ} (hd : 2 ≤ d) (a b : ℕ) :
    Integrable (fun z : Fin d → ℝ => (z ⟨0, by omega⟩) ^ a * (z ⟨1, by omega⟩) ^ b) (stdGaussMeasure d) ∧
    ∫ z : Fin d → ℝ, (z ⟨0, by omega⟩) ^ a * (z ⟨1, by omega⟩) ^ b ∂stdGaussMeasure d =
      (∫ x : ℝ, x ^ a * stdGaussPdf1 x) * (∫ x : ℝ, x ^ b * stdGaussPdf1 x) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; norm_num [i0, i1] at this
  let f : Fin d → ℝ → ℝ := fun i x =>
    if i = i0 then x ^ a * stdGaussPdf1 x
    else if i = i1 then x ^ b * stdGaussPdf1 x
    else stdGaussPdf1 x
  have hf_int : ∀ i : Fin d, Integrable (f i) volume := fun i => by
    dsimp only [f]; split_ifs
    · exact integrable_pow_stdGauss1 a
    · exact integrable_pow_stdGauss1 b
    · exact integrable_stdGaussPdf1
  have hprod : (fun z : Fin d → ℝ => (z i0) ^ a * (z i1) ^ b * stdGaussDensity d z) =
      fun z => ∏ i : Fin d, f i (z i) := by
    funext z; unfold stdGaussDensity
    have h1 : (∏ i : Fin d, if i = i0 then (z i) ^ a else if i = i1 then (z i) ^ b else 1) =
        (z i0) ^ a * (z i1) ^ b := by
      have ha : (∏ i : Fin d, if i = i0 then (z i) ^ a else if i = i1 then (z i) ^ b else 1) =
          (∏ i : Fin d, if i = i0 then (z i) ^ a else 1) *
          (∏ i : Fin d, if i = i1 then (z i) ^ b else 1) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          by_cases h0 : i = i0
          · subst h0; simp [h01]
          · by_cases h1 : i = i1 <;> simp [h0, h1, h01.symm]
      rw [ha]; simp [Finset.prod_ite_eq']
    rw [← h1, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> ring
  have hpi := pi_prod_integral_m54 f hf_int
  have hint_d : Integrable (fun z : Fin d → ℝ => (z i0) ^ a * (z i1) ^ b) (stdGaussMeasure d) := by
    unfold stdGaussMeasure
    rw [integrable_withDensity_iff (stdGaussDensity_measurable d).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hpi.1.congr (ae_of_all _ fun z => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (stdGaussDensity_pos d z).le]
    exact (congrFun hprod z).symm
  refine ⟨hint_d, ?_⟩
  have heq : ∫ z : Fin d → ℝ, (z i0) ^ a * (z i1) ^ b ∂stdGaussMeasure d =
      ∫ z : Fin d → ℝ, ∏ i : Fin d, f i (z i) := by
    unfold stdGaussMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (stdGaussDensity_measurable d).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine congr_arg _ (funext fun z => ?_)
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos d z).le, smul_eq_mul, mul_comm]
    exact congrFun hprod z
  rw [heq, hpi.2]
  have hval : ∀ i : Fin d, ∫ x : ℝ, f i x =
      if i = i0 then ∫ x : ℝ, x ^ a * stdGaussPdf1 x
      else if i = i1 then ∫ x : ℝ, x ^ b * stdGaussPdf1 x
      else 1 := fun i => by
    dsimp only [f]; split_ifs <;> first | rfl | exact integral_stdGaussPdf1
  simp_rw [hval]
  have hsplit : (∏ i : Fin d,
      if i = i0 then ∫ x : ℝ, x ^ a * stdGaussPdf1 x
      else if i = i1 then ∫ x : ℝ, x ^ b * stdGaussPdf1 x
      else 1) =
      (∏ i : Fin d, if i = i0 then ∫ x : ℝ, x ^ a * stdGaussPdf1 x else 1) *
      (∏ i : Fin d, if i = i1 then ∫ x : ℝ, x ^ b * stdGaussPdf1 x else 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      by_cases h0 : i = i0
      · subst h0; simp [h01]
      · by_cases h1 : i = i1 <;> simp [h0, h1, h01.symm]
  rw [hsplit]; simp [Finset.prod_ite_eq']

private lemma integral_stdGauss_coord0_pow {d : ℕ} (hd : 1 ≤ d) (a : ℕ) :
    Integrable (fun z : Fin d → ℝ => (z ⟨0, hd⟩) ^ a) (stdGaussMeasure d) ∧
    ∫ z : Fin d → ℝ, (z ⟨0, hd⟩) ^ a ∂stdGaussMeasure d = ∫ x : ℝ, x ^ a * stdGaussPdf1 x := by
  let i0 : Fin d := ⟨0, hd⟩
  let f : Fin d → ℝ → ℝ := fun i x => if i = i0 then x ^ a * stdGaussPdf1 x else stdGaussPdf1 x
  have hf_int : ∀ i : Fin d, Integrable (f i) volume := fun i => by
    dsimp only [f]; split_ifs
    · exact integrable_pow_stdGauss1 a
    · exact integrable_stdGaussPdf1
  have hprod : (fun z : Fin d → ℝ => (z i0) ^ a * stdGaussDensity d z) =
      fun z => ∏ i : Fin d, f i (z i) := by
    funext z; unfold stdGaussDensity
    calc (z i0) ^ a * ∏ i : Fin d, stdGaussPdf1 (z i)
        = (∏ i : Fin d, if i = i0 then (z i) ^ a else 1) *
            ∏ i : Fin d, stdGaussPdf1 (z i) := by congr 1; simp [Finset.prod_ite_eq']
      _ = ∏ i : Fin d, f i (z i) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => by dsimp only [f]; split_ifs <;> ring
  have hpi := pi_prod_integral_m54 f hf_int
  have hint : Integrable (fun z : Fin d → ℝ => (z i0) ^ a) (stdGaussMeasure d) := by
    unfold stdGaussMeasure
    rw [integrable_withDensity_iff (stdGaussDensity_measurable d).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine hpi.1.congr (ae_of_all _ fun z => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (stdGaussDensity_pos d z).le]
    exact (congrFun hprod z).symm
  refine ⟨hint, ?_⟩
  unfold stdGaussMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (stdGaussDensity_measurable d).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have heq : (fun z : Fin d → ℝ => ENNReal.toReal (ENNReal.ofReal (stdGaussDensity d z)) • (z i0) ^ a) =
      fun z => ∏ i : Fin d, f i (z i) := funext fun z => by
    rw [ENNReal.toReal_ofReal (stdGaussDensity_pos d z).le, smul_eq_mul, mul_comm]
    exact congrFun hprod z
  rw [heq, hpi.2]
  have hval : ∀ i : Fin d, ∫ x : ℝ, f i x =
      if i = i0 then ∫ x : ℝ, x ^ a * stdGaussPdf1 x else 1 := fun i => by
    dsimp only [f]; split_ifs <;> first | rfl | exact integral_stdGaussPdf1
  simp_rw [hval]; simp [Finset.prod_ite_eq']

private lemma orth_equiv_of_unit {d : ℕ} (hd : 1 ≤ d) {u : Fin d → ℝ} (hu : sqNormVec u = 1) :
    ∃ T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ),
      (∀ z, sqNormVec (T z) = sqNormVec z) ∧
      (∀ z, dotVec u (T z) = z ⟨0, hd⟩) := by
  obtain ⟨Q, hQtQ, hQQt, hQe0⟩ := exists_orth_map_e0_to_unit hd hu
  let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun z => Q.mulVec z
      invFun := fun y => Qᵀ.mulVec y
      map_add' := fun x y => Matrix.mulVec_add Q x y
      map_smul' := fun c x => Matrix.mulVec_smul Q c x
      left_inv := fun z => by simp [Matrix.mulVec_mulVec, hQtQ]
      right_inv := fun y => by simp [Matrix.mulVec_mulVec, hQQt] }
  have hdotQ : ∀ x y : Fin d → ℝ, dotProduct (Q.mulVec x) (Q.mulVec y) = dotProduct x y := fun x y => by
    have hvec : Matrix.vecMul (Q.mulVec x) Q = Qᵀ.mulVec (Q.mulVec x) := by
      ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  refine ⟨T, fun z => ?_, fun z => ?_⟩
  · simpa [sqNormVec, dotProduct, sq] using hdotQ z z
  · change dotProduct u (Q.mulVec z) = z ⟨0, hd⟩
    rw [← hQe0, hdotQ]; simp [dotProduct, Pi.single_apply]

/-- Integrability and exact value of `∫ (uᵀ x)^q ∂stdGaussMeasure d` for ALL `d ≥ 1, q : ℕ`. -/
theorem integral_stdGauss_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q ∂stdGaussMeasure d =
      if Even q then (sqNormVec u) ^ (q / 2) * (oddDoubleFact (q / 2) : ℝ) else 0 := by
  by_cases hu : u = 0
  · subst hu
    cases q with
    | zero =>
      have h0 := integral_stdGauss_coord0_pow hd 0
      have hint : Integrable (fun _ : Fin d → ℝ => (1 : ℝ)) (stdGaussMeasure d) := by
        simpa using h0.1
      have hval : ∫ _ : Fin d → ℝ, (1 : ℝ) ∂stdGaussMeasure d = 1 := by
        simpa [integral_stdGaussPdf1] using h0.2
      exact ⟨by simpa using hint, by simp [oddDoubleFact, hval]⟩
    | succ m =>
      have hd0 : ∀ x : Fin d → ℝ, dotVec (0 : Fin d → ℝ) x = 0 := fun _ => by unfold dotVec; simp
      refine ⟨by simpa [hd0] using integrable_zero _ _ _, ?_⟩
      simp only [hd0, zero_pow (Nat.succ_ne_zero m), integral_zero]
      split_ifs with hev
      · have hpos : (m + 1) / 2 ≠ 0 := by
          obtain ⟨k, hk⟩ := hev; omega
        simp [show sqNormVec (0 : Fin d → ℝ) = 0 by unfold sqNormVec; simp, zero_pow hpos]
      · rfl
  · set r : ℝ := Real.sqrt (sqNormVec u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sqNormVec_pos_of_ne_zero hu)
    let u0 : Fin d → ℝ := fun i => r⁻¹ * u i
    have hu0 : sqNormVec u0 = 1 := by
      unfold sqNormVec u0
      rw [show ∑ i : Fin d, (r⁻¹ * u i) ^ 2 = (r ^ 2)⁻¹ * ∑ i : Fin d, u i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [Real.sq_sqrt (sqNormVec_nonneg u)]
      exact inv_mul_cancel₀ (sqNormVec_pos_of_ne_zero hu).ne'
    obtain ⟨T, hT_norm, hT_dot⟩ := orth_equiv_of_unit hd hu0
    have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
    have hemb := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hc := integral_stdGauss_coord0_pow hd q
    have hscale : ∀ x : Fin d → ℝ, (dotVec u x) ^ q = r ^ q * (dotVec u0 x) ^ q := fun x => by
      have : dotVec u x = r * dotVec u0 x := by
        unfold dotVec u0; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by field_simp [hr_pos.ne']
      rw [this, mul_pow]
    have hint_u0 : Integrable (fun x : Fin d → ℝ => (dotVec u0 x) ^ q) (stdGaussMeasure d) := by
      have hcomp_eq : (fun z : Fin d → ℝ => (dotVec u0 (T z)) ^ q) = fun z => (z ⟨0, hd⟩) ^ q :=
        funext fun z => by rw [hT_dot z]
      have h1 : Integrable ((fun x : Fin d → ℝ => (dotVec u0 x) ^ q) ∘ T) (stdGaussMeasure d) := by
        change Integrable (fun z => (dotVec u0 (T z)) ^ q) _
        rw [hcomp_eq]; exact hc.1
      exact (hmp.integrable_comp_emb hemb).mp h1
    refine ⟨(hint_u0.const_mul (r ^ q)).congr (ae_of_all _ fun x => (hscale x).symm), ?_⟩
    simp_rw [hscale, integral_const_mul]
    rw [← hmp.integral_comp hemb (fun x : Fin d → ℝ => (dotVec u0 x) ^ q)]
    simp_rw [hT_dot]; rw [hc.2]
    by_cases hev : Even q
    · obtain ⟨k, hk⟩ := hev
      rw [if_pos ⟨k, hk⟩]
      have hq2 : q = 2 * k := by omega
      have hdiv : q / 2 = k := by omega
      rw [hdiv, hq2, integral_stdGaussPdf1_mul_pow_even k, pow_mul, Real.sq_sqrt (sqNormVec_nonneg u)]
    · rw [if_neg hev]
      have hodd : q = 2 * (q / 2) + 1 := by
        rcases Nat.even_or_odd q with h | ⟨k, hk⟩
        · exact absurd h hev
        · omega
      rw [hodd, integral_stdGaussPdf1_mul_pow_odd (q / 2), mul_zero]

/-- **Exact `d`-Dimensional Joint Gaussian Projection Moment (ALL `d ≥ 1, q : ℕ, u, v : Fin d → ℝ`)**:
`∫ (uᵀ x)^q (vᵀ x)^q ∂stdGaussMeasure d =
 ∑_{t=0}^{⌊q/2⌋} C(q, 2t) (2q - 2t - 1)!! (2t - 1)!! ⟨u, v⟩^{q - 2t} (‖u‖² ‖v‖² - ⟨u, v⟩²)^t`. -/
theorem integral_stdGauss_two_dot_pow {d : ℕ} (hd : 1 ≤ d) (q : ℕ) (u v : Fin d → ℝ) :
    Integrable (fun x : Fin d → ℝ => (dotVec u x) ^ q * (dotVec v x) ^ q) (stdGaussMeasure d) ∧
    ∫ x : Fin d → ℝ, (dotVec u x) ^ q * (dotVec v x) ^ q ∂stdGaussMeasure d =
      ∑ t ∈ Finset.range (q / 2 + 1),
        (q.choose (2 * t) : ℝ) * (oddDoubleFact (q - t) : ℝ) * (oddDoubleFact t : ℝ) *
          (dotVec u v) ^ (q - 2 * t) *
          (sqNormVec u * sqNormVec v - (dotVec u v) ^ 2) ^ t := by
  -- Helper for 2D canonical pair `(r * e₀, c * e₀ + s * e₁)` when `d ≥ 2`.
  have h2d : ∀ (hd2 : 2 ≤ d) (r c s : ℝ),
      Integrable (fun z : Fin d → ℝ =>
        (r * z ⟨0, by omega⟩) ^ q * (c * z ⟨0, by omega⟩ + s * z ⟨1, by omega⟩) ^ q)
        (stdGaussMeasure d) ∧
      ∫ z : Fin d → ℝ,
        (r * z ⟨0, by omega⟩) ^ q * (c * z ⟨0, by omega⟩ + s * z ⟨1, by omega⟩) ^ q
        ∂stdGaussMeasure d =
        ∑ t ∈ Finset.range (q / 2 + 1),
          (q.choose (2 * t) : ℝ) * (oddDoubleFact (q - t) : ℝ) * (oddDoubleFact t : ℝ) *
            (r * c) ^ (q - 2 * t) * (r ^ 2 * s ^ 2) ^ t := fun hd2 r c s => by
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    have hexp : ∀ z : Fin d → ℝ,
        (r * z i0) ^ q * (c * z i0 + s * z i1) ^ q =
        ∑ k ∈ Finset.range (q + 1),
          (r ^ q * c ^ k * s ^ (q - k) * (q.choose k : ℝ)) *
            ((z i0) ^ (q + k) * (z i1) ^ (q - k)) := fun z => by
      rw [mul_pow, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow, pow_add]; ring
    have hterm_int : ∀ k ∈ Finset.range (q + 1),
        Integrable (fun z : Fin d → ℝ =>
          (r ^ q * c ^ k * s ^ (q - k) * (q.choose k : ℝ)) *
            ((z i0) ^ (q + k) * (z i1) ^ (q - k))) (stdGaussMeasure d) := fun k _ =>
      (integral_stdGauss_two_coords hd2 (q + k) (q - k)).1.const_mul _
    refine ⟨(integrable_finset_sum _ hterm_int).congr (ae_of_all _ fun z => (hexp z).symm), ?_⟩
    have hfun := funext hexp
    change ∫ z : Fin d → ℝ, (r * z i0) ^ q * (c * z i0 + s * z i1) ^ q ∂stdGaussMeasure d = _
    rw [hfun, integral_finset_sum _ hterm_int]
    have hterm_val : ∀ k ∈ Finset.range (q + 1),
        ∫ z : Fin d → ℝ,
          (r ^ q * c ^ k * s ^ (q - k) * (q.choose k : ℝ)) *
            ((z i0) ^ (q + k) * (z i1) ^ (q - k)) ∂stdGaussMeasure d =
        if Even (q - k) then
          (q.choose (2 * ((q - k) / 2)) : ℝ) *
            (oddDoubleFact (q - (q - k) / 2) : ℝ) *
            (oddDoubleFact ((q - k) / 2) : ℝ) *
            (r * c) ^ (q - 2 * ((q - k) / 2)) *
            (r ^ 2 * s ^ 2) ^ ((q - k) / 2)
        else 0 := fun k hk => by
      have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [integral_const_mul, (integral_stdGauss_two_coords hd2 (q + k) (q - k)).2]
      by_cases hev : Even (q - k)
      · rw [if_pos hev]
        set t : ℕ := (q - k) / 2
        have hqk : q - k = 2 * t := by obtain ⟨m, hm⟩ := hev; omega
        have hkq : k = q - 2 * t := by omega
        have hqpk : q + k = 2 * (q - t) := by omega
        have hch : q.choose k = q.choose (2 * t) := by rw [hkq, Nat.choose_symm (by omega)]
        rw [hqpk, hqk, integral_stdGaussPdf1_mul_pow_even (q - t),
            integral_stdGaussPdf1_mul_pow_even t, hch]
        have hrpow : r ^ q = r ^ (q - 2 * t) * (r ^ 2) ^ t := by
          rw [← pow_mul, ← pow_add, show q - 2 * t + 2 * t = q by omega]
        rw [hkq, hrpow, mul_pow, mul_pow, show s ^ (2 * t) = (s ^ 2) ^ t by rw [pow_mul]]
        ring
      · rw [if_neg hev]
        have hodd : q - k = 2 * ((q - k) / 2) + 1 := by
          rcases Nat.even_or_odd (q - k) with h | ⟨m, hm⟩
          · exact absurd h hev
          · omega
        rw [hodd, integral_stdGaussPdf1_mul_pow_odd ((q - k) / 2), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm_val, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun t _ => q - 2 * t) ?_ ?_ ?_ ?_
    · intro t ht
      have htl : t < q / 2 + 1 := Finset.mem_range.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
      exact ⟨t, by dsimp only; omega⟩
    · intro t1 ht1 t2 ht2 heq
      have h1 : t1 < q / 2 + 1 := Finset.mem_range.mp ht1
      have h2 : t2 < q / 2 + 1 := Finset.mem_range.mp ht2
      dsimp only at heq; omega
    · intro k hk
      obtain ⟨hkr, hev⟩ := Finset.mem_filter.mp hk
      have hkle : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
      refine ⟨(q - k) / 2, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only; obtain ⟨m, hm⟩ := hev; omega
    · intro t ht
      have htl : t < q / 2 + 1 := Finset.mem_range.mp ht
      have hdiv : (q - (q - 2 * t)) / 2 = t := by omega
      rw [hdiv]
  -- Case split on `u = 0`.
  by_cases hu : u = 0
  · subst hu
    cases q with
    | zero =>
      have h0 := integral_stdGauss_dot_pow hd 0 0
      exact ⟨by simp, by simp [oddDoubleFact]⟩
    | succ m =>
      have hd0 : ∀ x : Fin d → ℝ, dotVec (0 : Fin d → ℝ) x = 0 := fun _ => by unfold dotVec; simp
      have hRHS : ∑ t ∈ Finset.range ((m + 1) / 2 + 1),
          ((m + 1).choose (2 * t) : ℝ) * (oddDoubleFact (m + 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            (dotVec (0 : Fin d → ℝ) v) ^ (m + 1 - 2 * t) *
            (sqNormVec (0 : Fin d → ℝ) * sqNormVec v - (dotVec (0 : Fin d → ℝ) v) ^ 2) ^ t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have h1 : dotVec (0 : Fin d → ℝ) v = 0 := by unfold dotVec; simp
          have h2 : sqNormVec (0 : Fin d → ℝ) = 0 := by unfold sqNormVec; simp
          rw [h1, h2]
          by_cases ht0 : t = 0
          · subst ht0; simp
          · simp [zero_pow ht0]
      exact ⟨by simp [hd0], by simp only [hd0, zero_pow (Nat.succ_ne_zero m), zero_mul, integral_zero]; exact hRHS.symm⟩
  · -- `u ≠ 0`: first orthogonal map sends `e₀ ↦ u / ‖u‖`.
    set r : ℝ := Real.sqrt (sqNormVec u)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (sqNormVec_pos_of_ne_zero hu)
    let u0 : Fin d → ℝ := fun i => r⁻¹ * u i
    have hu0 : sqNormVec u0 = 1 := by
      unfold sqNormVec u0
      rw [show ∑ i : Fin d, (r⁻¹ * u i) ^ 2 = (r ^ 2)⁻¹ * ∑ i : Fin d, u i ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [Real.sq_sqrt (sqNormVec_nonneg u)]
      exact inv_mul_cancel₀ (sqNormVec_pos_of_ne_zero hu).ne'
    obtain ⟨Q1, hQ1tQ1, hQ1Q1t, hQ1e0⟩ := exists_orth_map_e0_to_unit hd hu0
    have hdotQ1 : ∀ x y : Fin d → ℝ, dotProduct (Q1.mulVec x) (Q1.mulVec y) = dotProduct x y := by
      intro x y
      have hvec : Matrix.vecMul (Q1.mulVec x) Q1 = Q1ᵀ.mulVec (Q1.mulVec x) := by
        ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hQ1tQ1, Matrix.one_mulVec]
    let v' : Fin d → ℝ := Q1ᵀ.mulVec v
    have hrc : r * v' ⟨0, hd⟩ = dotVec u v := by
      have hv'0 : v' ⟨0, hd⟩ = dotProduct u0 v := by
        have h1 : dotProduct (Q1.mulVec (Pi.single ⟨0, hd⟩ 1)) v =
            dotProduct (Pi.single ⟨0, hd⟩ 1) (Q1ᵀ.mulVec v) := by
          have : Matrix.vecMul v Q1 = Q1ᵀ.mulVec v := by
            ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, this, dotProduct_comm]
        rw [hQ1e0] at h1
        simpa [v', dotProduct, Pi.single_apply] using h1.symm
      rw [hv'0]; unfold dotVec dotProduct u0; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by field_simp [hr_pos.ne']
    have hv'_norm : sqNormVec v' = sqNormVec v := by
      have h1 : Q1.mulVec v' = v := by simp [v', Matrix.mulVec_mulVec, hQ1Q1t]
      have h2 := hdotQ1 v' v'
      rw [h1] at h2; simpa [sqNormVec, dotProduct, sq] using h2.symm
    -- Split `d = 1` vs `d ≥ 2`.
    by_cases hd2 : d < 2
    · have hd1 : d = 1 := by omega
      subst hd1
      have hdet0 : sqNormVec u * sqNormVec v - (dotVec u v) ^ 2 = 0 := by
        unfold sqNormVec dotVec; simp; ring
      have hfn : (fun x : Fin 1 → ℝ => (dotVec u x) ^ q * (dotVec v x) ^ q) =
          fun x => (dotVec u v) ^ q * (x 0) ^ (2 * q) := funext fun x => by
        unfold dotVec; simp only [Fin.sum_univ_one]
        rw [show x 0 ^ (2 * q) = x 0 ^ q * x 0 ^ q by rw [← pow_add, show q + q = 2 * q by omega]]
        ring
      have hc := integral_stdGauss_coord0_pow (d := 1) (by decide : 1 ≤ 1) (2 * q)
      refine ⟨(hc.1.const_mul ((dotVec u v) ^ q)).congr (ae_of_all _ fun x => (congrFun hfn x).symm), ?_⟩
      rw [hfn, integral_const_mul, show (fun x : Fin 1 → ℝ => x 0 ^ (2 * q)) = fun x => x ⟨0, by decide⟩ ^ (2 * q) from rfl, hc.2, integral_stdGaussPdf1_mul_pow_even q]
      symm
      rw [Finset.sum_eq_single 0]
      · simp [oddDoubleFact]; ring
      · intro t _ hne; simp [hdet0, zero_pow hne]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · push_neg at hd2
      have hdm1 : 1 ≤ d - 1 := by omega
      let d' : ℕ := d - 1
      have hdd : d' + 1 = d := by omega
      let vTail : Fin d' → ℝ := fun i => v' ⟨i.val + 1, by omega⟩
      have htail_sq : sqNormVec vTail = sqNormVec v - (v' ⟨0, hd⟩) ^ 2 := by
        rw [← hv'_norm]; unfold sqNormVec vTail
        have hsum : ∑ i : Fin d, (v' i) ^ 2 = (v' ⟨0, hd⟩) ^ 2 + ∑ i : Fin d', (v' ⟨i.val + 1, by omega⟩) ^ 2 := by
          have := Fin.sum_univ_succ (fun i : Fin (d' + 1) => (v' ⟨i.val, by omega⟩) ^ 2)
          convert this using 1
          · exact Finset.sum_equiv (finCongr hdd.symm) (by simp) (by intro i _; rfl)
        linarith
      have hdet_eq : r ^ 2 * sqNormVec vTail = sqNormVec u * sqNormVec v - (dotVec u v) ^ 2 := by
        rw [Real.sq_sqrt (sqNormVec_nonneg u), htail_sq, ← hrc]
        have hrsq : r ^ 2 = sqNormVec u := Real.sq_sqrt (sqNormVec_nonneg u)
        rw [mul_sub, ← hrsq]; ring
      -- Handle `vTail = 0` vs `vTail ≠ 0` uniformly via `∃ Q2 ∈ O(d'), Q2 e₀ = vTail / s`.
      have hQ2_ex : ∃ (s : ℝ) (Q2 : Matrix (Fin d') (Fin d') ℝ),
          Q2ᵀ * Q2 = 1 ∧ Q2 * Q2ᵀ = 1 ∧ s ^ 2 = sqNormVec vTail ∧
          (∀ y : Fin d' → ℝ, dotProduct vTail (Q2.mulVec y) = s * y ⟨0, hdm1⟩) := by
        by_cases hvt : vTail = 0
        · refine ⟨0, 1, by simp, by simp, by simp [hvt, sqNormVec], fun y => by simp [hvt, dotProduct]⟩
        · set s : ℝ := Real.sqrt (sqNormVec vTail)
          have hs_pos : 0 < s := Real.sqrt_pos.mpr (sqNormVec_pos_of_ne_zero hvt)
          let vh : Fin d' → ℝ := fun i => s⁻¹ * vTail i
          have hvh : sqNormVec vh = 1 := by
            unfold sqNormVec vh
            rw [show ∑ i : Fin d', (s⁻¹ * vTail i) ^ 2 = (s ^ 2)⁻¹ * ∑ i : Fin d', vTail i ^ 2 by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
            rw [Real.sq_sqrt (sqNormVec_nonneg vTail)]
            exact inv_mul_cancel₀ (sqNormVec_pos_of_ne_zero hvt).ne'
          obtain ⟨Q2, hQtQ2, hQQ2t, hQ2e0⟩ := exists_orth_map_e0_to_unit hdm1 hvh
          refine ⟨s, Q2, hQtQ2, hQQ2t, Real.sq_sqrt (sqNormVec_nonneg vTail), fun y => ?_⟩
          have hdot2 : ∀ a b : Fin d' → ℝ, dotProduct (Q2.mulVec a) (Q2.mulVec b) = dotProduct a b := by
            intro a b
            have hvec : Matrix.vecMul (Q2.mulVec a) Q2 = Q2ᵀ.mulVec (Q2.mulVec a) := by
              ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
            rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hQtQ2, Matrix.one_mulVec]
          have hvh_dot : dotProduct vh (Q2.mulVec y) = y ⟨0, hdm1⟩ := by
            rw [← hQ2e0, hdot2]; simp [dotProduct, Pi.single_apply]
          have hsc : dotProduct vTail (Q2.mulVec y) = s * dotProduct vh (Q2.mulVec y) := by
            unfold dotProduct vh; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by field_simp [hs_pos.ne']
          rw [hsc, hvh_dot]
      obtain ⟨s, Q2, hQ2tQ2, hQ2Q2t, hs_sq, hQ2_dot⟩ := hQ2_ex
      let embed : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun z i =>
            if h0 : i.val = 0 then z ⟨0, hd⟩
            else Q2.mulVec (fun j : Fin d' => z ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
          map_add' := fun x y => by
            ext i; by_cases h0 : i.val = 0
            · simp [h0]
            · simp only [h0, ↓reduceDIte, Pi.add_apply]
              have := congrFun (Matrix.mulVec_add Q2
                (fun j : Fin d' => x ⟨j.val + 1, by omega⟩)
                (fun j : Fin d' => y ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩
              exact this
          map_smul' := fun α x => by
            ext i; by_cases h0 : i.val = 0
            · simp [h0]
            · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              exact congrFun (Matrix.mulVec_smul Q2 α
                (fun j : Fin d' => x ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩ }
      let embedInv : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun z i =>
            if h0 : i.val = 0 then z ⟨0, hd⟩
            else Q2ᵀ.mulVec (fun j : Fin d' => z ⟨j.val + 1, by omega⟩) ⟨i.val - 1, by omega⟩
          map_add' := fun x y => by
            ext i; by_cases h0 : i.val = 0
            · simp [h0]
            · simp only [h0, ↓reduceDIte, Pi.add_apply]
              exact congrFun (Matrix.mulVec_add Q2ᵀ
                (fun j : Fin d' => x ⟨j.val + 1, by omega⟩)
                (fun j : Fin d' => y ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩
          map_smul' := fun α x => by
            ext i; by_cases h0 : i.val = 0
            · simp [h0]
            · simp only [h0, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              exact congrFun (Matrix.mulVec_smul Q2ᵀ α
                (fun j : Fin d' => x ⟨j.val + 1, by omega⟩)) ⟨i.val - 1, by omega⟩ }
      let B : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
        { toLinearMap := embed
          invFun := embedInv
          left_inv := fun z => by
            ext i; by_cases h0 : i.val = 0
            · have hi : i = ⟨0, hd⟩ := Fin.ext h0; subst hi; simp [embed, embedInv]
            · simp only [embedInv, embed, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte]
              have htail : (fun j : Fin d' =>
                  if h : j.val + 1 = 0 then z ⟨0, hd⟩
                  else Q2.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) ⟨j.val, by omega⟩) =
                  Q2.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) := by
                funext j; simp
              rw [show (fun j : Fin d' =>
                  if h : j.val + 1 = 0 then z ⟨0, hd⟩
                  else Q2.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) ⟨j.val + 1 - 1, by omega⟩) =
                  Q2.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) from htail]
              rw [Matrix.mulVec_mulVec, hQ2tQ2, Matrix.one_mulVec]
              exact congrArg z (Fin.ext (by dsimp only; omega))
          right_inv := fun z => by
            ext i; by_cases h0 : i.val = 0
            · have hi : i = ⟨0, hd⟩ := Fin.ext h0; subst hi; simp [embed, embedInv]
            · simp only [embedInv, embed, LinearMap.coe_mk, AddHom.coe_mk, h0, ↓reduceDIte]
              have htail : (fun j : Fin d' =>
                  if h : j.val + 1 = 0 then z ⟨0, hd⟩
                  else Q2ᵀ.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) ⟨j.val + 1 - 1, by omega⟩) =
                  Q2ᵀ.mulVec (fun l : Fin d' => z ⟨l.val + 1, by omega⟩) := by
                funext j; simp
              rw [htail, Matrix.mulVec_mulVec, hQ2Q2t, Matrix.one_mulVec]
              exact congrArg z (Fin.ext (by dsimp only; omega)) }
      let Q1E : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
        { toFun := fun z => Q1.mulVec z
          invFun := fun y => Q1ᵀ.mulVec y
          map_add' := fun x y => Matrix.mulVec_add Q1 x y
          map_smul' := fun α x => Matrix.mulVec_smul Q1 α x
          left_inv := fun z => by simp [Matrix.mulVec_mulVec, hQ1tQ1]
          right_inv := fun y => by simp [Matrix.mulVec_mulVec, hQ1Q1t] }
      let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := B.trans Q1E
      have hdot2 : ∀ a b : Fin d' → ℝ, dotProduct (Q2.mulVec a) (Q2.mulVec b) = dotProduct a b := by
        intro a b
        have hvec : Matrix.vecMul (Q2.mulVec a) Q2 = Q2ᵀ.mulVec (Q2.mulVec a) := by
          ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        rw [Matrix.dotProduct_mulVec, hvec, Matrix.mulVec_mulVec, hQ2tQ2, Matrix.one_mulVec]
      have hsplit_sum : ∀ f : Fin d → ℝ,
          ∑ i : Fin d, f i = f ⟨0, hd⟩ + ∑ j : Fin d', f ⟨j.val + 1, by omega⟩ := fun f => by
        have := Fin.sum_univ_succ (fun i : Fin (d' + 1) => f ⟨i.val, by omega⟩)
        convert this using 1
        · exact Finset.sum_equiv (finCongr hdd.symm) (by simp) (by intro i _; rfl)
      have hT_norm : ∀ z : Fin d → ℝ, sqNormVec (T z) = sqNormVec z := fun z => by
        have h1 : sqNormVec (T z) = sqNormVec (B z) := by
          simpa [T, Q1E, sqNormVec, dotProduct, sq] using hdotQ1 (B z) (B z)
        rw [h1]; unfold sqNormVec
        rw [hsplit_sum (fun i => (B z i) ^ 2), hsplit_sum (fun i => (z i) ^ 2)]
        rw [show (B z ⟨0, hd⟩) ^ 2 = (z ⟨0, hd⟩) ^ 2 by change (embed z ⟨0, hd⟩) ^ 2 = _; simp [embed]]
        congr 1
        · have h2 : ∑ j : Fin d', (B z ⟨j.val + 1, by omega⟩) ^ 2 =
              dotProduct (Q2.mulVec (fun j : Fin d' => z ⟨j.val + 1, by omega⟩))
                (Q2.mulVec (fun j : Fin d' => z ⟨j.val + 1, by omega⟩)) := by
            unfold dotProduct; refine Finset.sum_congr rfl fun j _ => ?_
            change (embed z ⟨j.val + 1, by omega⟩) ^ 2 = _; simp [embed, sq]
          rw [h2, hdot2]; unfold dotProduct
          exact Finset.sum_congr rfl fun j _ => by simp [sq]
      have hTu : ∀ z : Fin d → ℝ, dotVec u (T z) = r * z ⟨0, hd⟩ := fun z => by
        have : dotVec u (T z) = r * dotVec u0 (Q1.mulVec (B z)) := by
          unfold dotVec u0; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by change u _ * (Q1.mulVec (B z)) _ = _; field_simp [hr_pos.ne']
        rw [this]
        have hu0_dot : dotVec u0 (Q1.mulVec (B z)) = B z ⟨0, hd⟩ := by
          change dotProduct u0 (Q1.mulVec (B z)) = B z ⟨0, hd⟩
          rw [← hQ1e0, hdotQ1]; simp [dotProduct, Pi.single_apply]
        rw [hu0_dot]; change r * embed z ⟨0, hd⟩ = _; simp [embed]
      have hTv : ∀ z : Fin d → ℝ, dotVec v (T z) =
          v' ⟨0, hd⟩ * z ⟨0, hd⟩ + s * z ⟨1, by omega⟩ := fun z => by
        have hv_eq : dotVec v (T z) = dotProduct v' (B z) := by
          change dotProduct v (Q1.mulVec (B z)) = dotProduct (Q1ᵀ.mulVec v) (B z)
          have : Matrix.vecMul v Q1 = Q1ᵀ.mulVec v := by
            ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [Matrix.dotProduct_mulVec, this]
        rw [hv_eq]; unfold dotProduct
        rw [hsplit_sum (fun i => v' i * B z i)]
        rw [show v' ⟨0, hd⟩ * B z ⟨0, hd⟩ = v' ⟨0, hd⟩ * z ⟨0, hd⟩ by change v' ⟨0, hd⟩ * embed z ⟨0, hd⟩ = _; simp [embed]]
        have ht : ∑ j : Fin d', v' ⟨j.val + 1, by omega⟩ * B z ⟨j.val + 1, by omega⟩ =
            dotProduct vTail (Q2.mulVec (fun j : Fin d' => z ⟨j.val + 1, by omega⟩)) := by
          unfold dotProduct vTail; refine Finset.sum_congr rfl fun j _ => ?_
          change _ * embed z ⟨j.val + 1, by omega⟩ = _; simp [embed]
        rw [ht, hQ2_dot]
      have hmp := orthEquiv_measurePreserving_stdGauss T hT_norm
      have hemb := T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      have hc2 := h2d hd2 r (v' ⟨0, hd⟩) s
      have hcomp_eq : (fun z : Fin d → ℝ => (dotVec u (T z)) ^ q * (dotVec v (T z)) ^ q) =
          fun z => (r * z ⟨0, by omega⟩) ^ q *
            (v' ⟨0, hd⟩ * z ⟨0, by omega⟩ + s * z ⟨1, by omega⟩) ^ q :=
        funext fun z => by rw [hTu z, hTv z]
      refine ⟨(hmp.integrable_comp_emb hemb).mp (by
        change Integrable (fun z => (dotVec u (T z)) ^ q * (dotVec v (T z)) ^ q) _
        rw [hcomp_eq]; exact hc2.1), ?_⟩
      rw [← hmp.integral_comp hemb (fun x => (dotVec u x) ^ q * (dotVec v x) ^ q)]
      change ∫ z, (dotVec u (T z)) ^ q * (dotVec v (T z)) ^ q ∂stdGaussMeasure d = _
      rw [hcomp_eq, hc2.2]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hrc, hs_sq, hdet_eq]

/-! ### 2. Multi-Neuron Degree-`p` Mean Input Gradient, Population `AGOP` & Centered Covariance -/

/-- Row `j` of weight matrix `W`. -/
def rowVec {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (j : Fin m) : Fin d → ℝ :=
  fun k => W j k

/-- Exact population mean input gradient `𝔼_{x ~ 𝒩(0, I_d)}[∇_x f(x)]` of a width-`m` degree-`p`
homogeneous network `f(x) = ∑_j a_j (w_jᵀ x)^p / p!`. -/
noncomputable def powActMultiPopMeanGrad {m d : ℕ} (p : ℕ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (k : Fin d) : ℝ :=
  ∫ x : Fin d → ℝ,
    ∑ j : Fin m, a j * powAct (p - 1) (dotVec (rowVec W j) x) * W j k
    ∂stdGaussMeasure d

/-- Exact population AGOP `𝔼_{x ~ 𝒩(0, I_d)}[∇_x f(x) ∇_x f(x)ᵀ]` of a width-`m` degree-`p`
homogeneous network. -/
noncomputable def powActMultiPopAGOP {m d : ℕ} (p : ℕ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ =>
    ∫ x : Fin d → ℝ,
      (∑ j : Fin m, a j * powAct (p - 1) (dotVec (rowVec W j) x) * W j k₁) *
      (∑ l : Fin m, a l * powAct (p - 1) (dotVec (rowVec W l) x) * W l k₂)
      ∂stdGaussMeasure d

/-- Exact centered population input-gradient covariance `popAGOP - ḡ ḡᵀ`. -/
noncomputable def powActMultiPopGradCov {m d : ℕ} (p : ℕ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  powActMultiPopAGOP p a W - rank1Mat (powActMultiPopMeanGrad p a W)

/-- Closed-form mean input gradient for ALL `m, d ≥ 1, p ≥ 1`. -/
theorem powActMultiPopMeanGrad_eq {m d p : ℕ} (hd : 1 ≤ d) (_hp : 1 ≤ p)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k : Fin d) :
    powActMultiPopMeanGrad p a W k =
      if Even (p - 1) then
        ((oddDoubleFact ((p - 1) / 2) : ℝ) / (Nat.factorial (p - 1) : ℝ)) *
          ∑ j : Fin m, a j * (sqNormVec (rowVec W j)) ^ ((p - 1) / 2) * W j k
      else 0 := by
  unfold powActMultiPopMeanGrad powAct
  have hint : ∀ j ∈ Finset.univ,
      Integrable (fun x : Fin d → ℝ =>
        a j * (dotVec (rowVec W j) x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * W j k)
        (stdGaussMeasure d) := fun j _ =>
    ((integral_stdGauss_dot_pow hd (p - 1) (rowVec W j)).1.const_mul
      (a j / (Nat.factorial (p - 1) : ℝ) * W j k)).congr
      (ae_of_all _ fun _ => by ring)
  rw [integral_finset_sum _ hint]
  have hterm : ∀ j : Fin m,
      ∫ x : Fin d → ℝ,
        a j * (dotVec (rowVec W j) x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * W j k
        ∂stdGaussMeasure d =
      if Even (p - 1) then
        ((oddDoubleFact ((p - 1) / 2) : ℝ) / (Nat.factorial (p - 1) : ℝ)) *
          (a j * (sqNormVec (rowVec W j)) ^ ((p - 1) / 2) * W j k)
      else 0 := fun j => by
    have hrew : (fun x : Fin d → ℝ =>
        a j * (dotVec (rowVec W j) x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * W j k) =
        fun x => (a j / (Nat.factorial (p - 1) : ℝ) * W j k) * (dotVec (rowVec W j) x) ^ (p - 1) :=
      funext fun _ => by ring
    rw [hrew, integral_const_mul, (integral_stdGauss_dot_pow hd (p - 1) (rowVec W j)).2]
    split_ifs <;> ring
  simp_rw [hterm]
  split_ifs
  · rw [← Finset.mul_sum]
  · simp

/-- **Exact Closed-Form Multi-Neuron Degree-`p` Population `AGOP` (ALL `m, d ≥ 1, p ≥ 1`)**! -/
theorem powActMultiPopAGOP_eq_sum {m d p : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (k₁ k₂ : Fin d) :
    powActMultiPopAGOP p a W k₁ k₂ =
      ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ *
      ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * W j k₁ * W l k₂ *
        ∑ t ∈ Finset.range ((p - 1) / 2 + 1),
          ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            (dotVec (rowVec W j) (rowVec W l)) ^ (p - 1 - 2 * t) *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
              (dotVec (rowVec W j) (rowVec W l)) ^ 2) ^ t := by
  unfold powActMultiPopAGOP powAct
  simp only [Matrix.of_apply]
  have hexp : ∀ x : Fin d → ℝ,
      (∑ j : Fin m, a j * (dotVec (rowVec W j) x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * W j k₁) *
      (∑ l : Fin m, a l * (dotVec (rowVec W l) x ^ (p - 1) / (Nat.factorial (p - 1) : ℝ)) * W l k₂) =
      ∑ j : Fin m, ∑ l : Fin m,
        (((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ * (a j * a l * W j k₁ * W l k₂)) *
          ((dotVec (rowVec W j) x) ^ (p - 1) * (dotVec (rowVec W l) x) ^ (p - 1)) := fun x => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  have hint_jl : ∀ j l : Fin m,
      Integrable (fun x : Fin d → ℝ =>
        (((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ * (a j * a l * W j k₁ * W l k₂)) *
          ((dotVec (rowVec W j) x) ^ (p - 1) * (dotVec (rowVec W l) x) ^ (p - 1)))
        (stdGaussMeasure d) := fun j l =>
    (integral_stdGauss_two_dot_pow hd (p - 1) (rowVec W j) (rowVec W l)).1.const_mul _
  simp_rw [hexp]
  rw [integral_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => hint_jl j l]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ fun l _ => hint_jl j l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_const_mul, (integral_stdGauss_two_dot_pow hd (p - 1) (rowVec W j) (rowVec W l)).2]
  ring

/-- **Width-`m` Quadratic (`p = 2`) Exact Population `AGOP`**:
`powActMultiPopAGOP 2 a W = Wᵀ (S_a (W Wᵀ) S_a) W` (matches `M53` empirical whitened law!). -/
theorem powActMulti_quad_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 2 a W = Wᵀ * (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a) * W := by
  ext k₁ k₂
  rw [powActMultiPopAGOP_eq_sum hd a W k₁ k₂]
  norm_num [Nat.factorial, Finset.sum_range_succ, oddDoubleFact]
  calc ∑ j : Fin m, ∑ l : Fin m, a j * a l * W j k₁ * W l k₂ * dotVec (rowVec W j) (rowVec W l)
      = ∑ l : Fin m, ∑ j : Fin m, (Wᵀ k₁ j * (a j * (W * Wᵀ) j l * a l)) * W l k₂ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.transpose_apply, Matrix.mul_apply, dotVec, rowVec]; ring
    _ = (Wᵀ * (Matrix.diagonal a * (W * Wᵀ) * Matrix.diagonal a) * W) k₁ k₂ := by
        simp [Matrix.mul_apply, Matrix.diagonal_apply, Finset.sum_mul]

/-- **Width-`m` Cubic (`p = 3`) Exact Population `AGOP` Decomposition**:
`popAGOP_3 = ḡ ḡᵀ + (1 / 2) ∑_{j,l} a_j a_l ⟨w_j, w_l⟩² w_j w_lᵀ`. -/
theorem powActMulti_cubic_popAGOP_eq {m d : ℕ} (hd : 1 ≤ d)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    powActMultiPopAGOP 3 a W =
      rank1Mat (powActMultiPopMeanGrad 3 a W) +
      (1 / 2 : ℝ) • Matrix.of fun k₁ k₂ =>
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * (dotVec (rowVec W j) (rowVec W l)) ^ 2 * W j k₁ * W l k₂ := by
  ext k₁ k₂
  rw [powActMultiPopAGOP_eq_sum hd a W k₁ k₂]
  unfold rank1Mat
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [powActMultiPopMeanGrad_eq hd (by decide) a W k₁,
      powActMultiPopMeanGrad_eq hd (by decide) a W k₂]
  have hmean : (if Even (3 - 1) then
        ((oddDoubleFact ((3 - 1) / 2) : ℝ) / (Nat.factorial (3 - 1) : ℝ)) *
          ∑ j : Fin m, a j * sqNormVec (rowVec W j) ^ ((3 - 1) / 2) * W j k₁ else 0) *
      (if Even (3 - 1) then
        ((oddDoubleFact ((3 - 1) / 2) : ℝ) / (Nat.factorial (3 - 1) : ℝ)) *
          ∑ l : Fin m, a l * sqNormVec (rowVec W l) ^ ((3 - 1) / 2) * W l k₂ else 0) =
      (1 / 4 : ℝ) * ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * W j k₁ * W l k₂ * (sqNormVec (rowVec W j) * sqNormVec (rowVec W l)) := by
    have hev : Even (3 - 1) := ⟨1, rfl⟩
    rw [if_pos hev, if_pos hev]
    norm_num [oddDoubleFact, Nat.factorial]
    have hmul : (∑ j : Fin m, a j * sqNormVec (rowVec W j) * W j k₁) *
        (∑ l : Fin m, a l * sqNormVec (rowVec W l) * W l k₂) =
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * W j k₁ * W l k₂ * (sqNormVec (rowVec W j) * sqNormVec (rowVec W l)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    rw [show (1 / 2 : ℝ) * (∑ j : Fin m, a j * sqNormVec (rowVec W j) * W j k₁) *
          ((1 / 2 : ℝ) * ∑ l : Fin m, a l * sqNormVec (rowVec W l) * W l k₂) =
        (1 / 4 : ℝ) * ((∑ j : Fin m, a j * sqNormVec (rowVec W j) * W j k₁) *
          (∑ l : Fin m, a l * sqNormVec (rowVec W l) * W l k₂)) by ring, hmul]
  rw [hmean]
  have hLHS : ((Nat.factorial (3 - 1) : ℝ) ^ 2)⁻¹ *
      ∑ j : Fin m, ∑ l : Fin m, a j * a l * W j k₁ * W l k₂ *
        ∑ t ∈ Finset.range ((3 - 1) / 2 + 1),
          ((3 - 1).choose (2 * t) : ℝ) * (oddDoubleFact (3 - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            dotVec (rowVec W j) (rowVec W l) ^ (3 - 1 - 2 * t) *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
              dotVec (rowVec W j) (rowVec W l) ^ 2) ^ t =
      (1 / 4 : ℝ) * ∑ j : Fin m, ∑ l : Fin m, a j * a l * W j k₁ * W l k₂ *
        (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) +
          2 * dotVec (rowVec W j) (rowVec W l) ^ 2) := by
    norm_num [Nat.factorial, Finset.sum_range_succ, oddDoubleFact]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hLHS]
  rw [show (1 / 2 : ℝ) * ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * dotVec (rowVec W j) (rowVec W l) ^ 2 * W j k₁ * W l k₂ =
      (1 / 4 : ℝ) * ∑ j : Fin m, ∑ l : Fin m,
        a j * a l * W j k₁ * W l k₂ * (2 * dotVec (rowVec W j) (rowVec W l) ^ 2) by
    rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) * 2 by norm_num, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

/-! ### 3. Universal All-`(m, d, p)` Orthogonal `1 : p`-Balanced Centered-Dispersion NFA Theorem -/

/-- Exact power law for `featGram W = Wᵀ W` when rows of `W` are pairwise orthogonal. -/
theorem featGram_pow_of_orth {m d : ℕ} (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0) :
    ∀ n : ℕ, 1 ≤ n →
      (featGram W) ^ n = ∑ j : Fin m, (sqNormVec (rowVec W j)) ^ (n - 1) • rank1Mat (rowVec W j) := by
  have h1 : featGram W = ∑ j : Fin m, rank1Mat (rowVec W j) := by
    ext k₁ k₂; simp [featGram, Matrix.mul_apply, rank1Mat, rowVec, Matrix.sum_apply]
  have hmul_r : ∀ j₁ j₂ : Fin m,
      rank1Mat (rowVec W j₁) * rank1Mat (rowVec W j₂) =
        if j₁ = j₂ then sqNormVec (rowVec W j₁) • rank1Mat (rowVec W j₁) else 0 := by
    intro j₁ j₂; ext k₁ k₂
    simp only [Matrix.mul_apply, rank1Mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    have hpull : ∑ r : Fin d, rowVec W j₁ k₁ * rowVec W j₁ r * (rowVec W j₂ r * rowVec W j₂ k₂) =
        dotVec (rowVec W j₁) (rowVec W j₂) * (rowVec W j₁ k₁ * rowVec W j₂ k₂) := by
      unfold dotVec; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    split_ifs with heq
    · subst heq; simp [sqNormVec, dotVec, sq]
    · simp [horth j₁ j₂ heq]
  intro n hn; induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h1
    | succ r =>
      rw [pow_succ, ih (by omega), h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single j₁]
      · rw [Matrix.smul_mul, hmul_r j₁ j₁, if_pos rfl, smul_smul,
            show r + 1 + 1 - 1 = (r + 1 - 1) + 1 by omega, pow_succ]
      · intro j₂ _ hne; rw [Matrix.smul_mul, hmul_r j₁ j₂, if_neg (Ne.symm hne), smul_zero]
      · intro h; exact (h (Finset.mem_univ j₁)).elim

/-- **Universal All-`(m, d, p)` Orthogonal `1 : p`-Balanced Even-Degree Population `AGOP` Law**:
For ALL `m, d ≥ 1`, ALL **even** `p ≥ 2`, ANY pairwise-orthogonal `W` with `‖w_j‖² = p a_j²`:
`popAGOP_p = popGradCov_p = ((2p - 3)!! / (p · ((p - 1)!)²)) • M₁^{p+1}` (exact zero mean gradient!). -/
theorem powActMulti_orth_bal_popAGOP_even {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (heven : Even p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopMeanGrad p a W = 0 ∧
    powActMultiPopAGOP p a W =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((featGram W) ^ (p + 1)) ∧
    powActMultiPopGradCov p a W = powActMultiPopAGOP p a W := by
  have hodd_q : ¬ Even (p - 1) := by obtain ⟨k, hk⟩ := heven; rintro ⟨r, hr⟩; omega
  have hmean : powActMultiPopMeanGrad p a W = 0 := by
    funext k; rw [powActMultiPopMeanGrad_eq hd hp a W k, if_neg hodd_q, Pi.zero_apply]
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hfne : (Nat.factorial (p - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
  have hbal_eq : ∀ j : Fin m, sqNormVec (rowVec W j) = (p : ℝ) * a j ^ 2 := fun j => by
    have h := hbal j; unfold degImb at h; unfold sqNormVec rowVec; linarith
  have hdiag : ∀ k₁ k₂ : Fin d,
      powActMultiPopAGOP p a W k₁ k₂ =
      (((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((featGram W) ^ (p + 1))) k₁ k₂ := fun k₁ k₂ => by
    rw [powActMultiPopAGOP_eq_sum hd a W k₁ k₂, featGram_pow_of_orth W horth (p + 1) (by omega),
        show p + 1 - 1 = p by omega]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, rank1Mat, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single 0]
      · simp only [Nat.mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          show oddDoubleFact 0 = 1 from rfl, mul_one, pow_zero]
        have hself : dotVec (rowVec W j) (rowVec W j) = sqNormVec (rowVec W j) := by
          unfold dotVec sqNormVec; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
        rw [hself]
        have hwp : sqNormVec (rowVec W j) ^ p = (p : ℝ) * a j ^ 2 * sqNormVec (rowVec W j) ^ (p - 1) := by
          rw [← hbal_eq j]; cases p with | zero => omega | succ r => simp [pow_succ']
        rw [hwp]; dsimp only [rowVec]; field_simp [hpne, hfne]
      · intro t ht ht0
        have hself : dotVec (rowVec W j) (rowVec W j) = sqNormVec (rowVec W j) := by
          unfold dotVec sqNormVec; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
        rw [hself, show sqNormVec (rowVec W j) * sqNormVec (rowVec W j) - sqNormVec (rowVec W j) ^ 2 = 0 by ring,
            zero_pow ht0, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    · intro l _ hne
      have hz : ∑ t ∈ Finset.range ((p - 1) / 2 + 1),
          ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
            dotVec (rowVec W j) (rowVec W l) ^ (p - 1 - 2 * t) *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
              dotVec (rowVec W j) (rowVec W l) ^ 2) ^ t = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have htl : t < (p - 1) / 2 + 1 := Finset.mem_range.mp ht
          have hpos : p - 1 - 2 * t ≠ 0 := by obtain ⟨k, hk⟩ := heven; omega
          rw [horth j l (Ne.symm hne), zero_pow hpos]; ring
      rw [hz, mul_zero]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hAG : powActMultiPopAGOP p a W =
      ((oddDoubleFact (p - 1) : ℝ) / ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
        ((featGram W) ^ (p + 1)) := Matrix.ext hdiag
  refine ⟨hmean, hAG, ?_⟩
  unfold powActMultiPopGradCov rank1Mat; rw [hmean]; ext k₁ k₂; simp

/-- **Universal All-`(m, d, p)` Orthogonal `1 : p`-Balanced Odd-Degree Centered-Dispersion NFA Law**:
For ALL `m, d ≥ 1`, ALL **odd** `p ≥ 1`, ANY pairwise-orthogonal `W` with `‖w_j‖² = p a_j²`
(arbitrary signs `a_j = ±‖w_j‖ / √p`!):
`popGradCov_p = (((2p - 3)!! - ((p - 2)!!)²) / (p · ((p - 1)!)²)) • M₁^{p+1}`!
(All cross-neuron terms cancel exactly upon subtracting `ḡ ḡᵀ`! Gives `p = 1 → 0`,
`p = 3 → (1/6) M₁⁴`, `p = 5 → (1/30) M₁⁶`!) -/
theorem powActMulti_orth_bal_popGradCov_odd {m d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p)
    (hodd : Odd p) (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (horth : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → dotVec (rowVec W j₁) (rowVec W j₂) = 0)
    (hbal : ∀ j : Fin m, degImb p a W j = 0) :
    powActMultiPopGradCov p a W =
      (((oddDoubleFact (p - 1) : ℝ) - (oddDoubleFact ((p - 1) / 2) : ℝ) ^ 2) /
        ((p : ℝ) * ((Nat.factorial (p - 1) : ℝ) ^ 2))) •
      ((featGram W) ^ (p + 1)) := by
  set k : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * k + 1 := by obtain ⟨r, hr⟩ := hodd; omega
  have hev_q : Even (p - 1) := ⟨k, by omega⟩
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hfne : (Nat.factorial (p - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p - 1)
  have hbal_eq : ∀ j : Fin m, sqNormVec (rowVec W j) = (p : ℝ) * a j ^ 2 := fun j => by
    have h := hbal j; unfold degImb at h; unfold sqNormVec rowVec; linarith
  ext k₁ k₂
  unfold powActMultiPopGradCov
  simp only [Matrix.sub_apply]
  rw [powActMultiPopAGOP_eq_sum hd a W k₁ k₂, featGram_pow_of_orth W horth (p + 1) (by omega),
      show p + 1 - 1 = p by omega]
  unfold rank1Mat
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [powActMultiPopMeanGrad_eq hd hp a W k₁, powActMultiPopMeanGrad_eq hd hp a W k₂,
      if_pos hev_q, if_pos hev_q]
  have hgg :
      ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) *
        ∑ j : Fin m, a j * sqNormVec (rowVec W j) ^ k * W j k₁) *
      ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) *
        ∑ l : Fin m, a l * sqNormVec (rowVec W l) ^ k * W l k₂) =
      ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ *
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * W j k₁ * W l k₂ *
            ((oddDoubleFact k : ℝ) ^ 2 *
              (sqNormVec (rowVec W j) * sqNormVec (rowVec W l)) ^ k) := by
    have hprod : (∑ j : Fin m, a j * sqNormVec (rowVec W j) ^ k * W j k₁) *
        (∑ l : Fin m, a l * sqNormVec (rowVec W l) ^ k * W l k₂) =
        ∑ j : Fin m, ∑ l : Fin m,
          a j * a l * W j k₁ * W l k₂ *
            (sqNormVec (rowVec W j) * sqNormVec (rowVec W l)) ^ k := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by rw [mul_pow]; ring
    rw [show ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) *
          ∑ j : Fin m, a j * sqNormVec (rowVec W j) ^ k * W j k₁) *
          ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) *
          ∑ l : Fin m, a l * sqNormVec (rowVec W l) ^ k * W l k₂) =
        ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ * (oddDoubleFact k : ℝ) ^ 2 *
          ((∑ j : Fin m, a j * sqNormVec (rowVec W j) ^ k * W j k₁) *
          (∑ l : Fin m, a l * sqNormVec (rowVec W l) ^ k * W l k₂)) by ring, hprod,
        mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  change ((Nat.factorial (p - 1) : ℝ) ^ 2)⁻¹ * _ -
    ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) * _) *
    ((oddDoubleFact k : ℝ) / (Nat.factorial (p - 1) : ℝ) * _) = _
  rw [hgg, ← mul_sub]
  rw [← Finset.sum_sub_distrib (s := Finset.univ)]
  rw [Finset.mul_sum (s := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · have hself : dotVec (rowVec W j) (rowVec W j) = sqNormVec (rowVec W j) := by
      unfold dotVec sqNormVec; exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hsum_j : ∑ t ∈ Finset.range (k + 1),
        ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
          dotVec (rowVec W j) (rowVec W j) ^ (p - 1 - 2 * t) *
          (sqNormVec (rowVec W j) * sqNormVec (rowVec W j) -
            dotVec (rowVec W j) (rowVec W j) ^ 2) ^ t =
        (oddDoubleFact (p - 1) : ℝ) * sqNormVec (rowVec W j) ^ (p - 1) := by
      rw [Finset.sum_eq_single 0]
      · simp [hself, oddDoubleFact]
      · intro t _ ht0
        rw [hself, show sqNormVec (rowVec W j) * sqNormVec (rowVec W j) -
            sqNormVec (rowVec W j) ^ 2 = 0 by ring, zero_pow ht0, mul_zero]
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [show (p - 1) / 2 = k from rfl, hsum_j,
        show (sqNormVec (rowVec W j) * sqNormVec (rowVec W j)) ^ k = sqNormVec (rowVec W j) ^ (p - 1) by
          rw [← sq, ← pow_mul, show 2 * k = p - 1 by omega]]
    have hwp : sqNormVec (rowVec W j) ^ p = (p : ℝ) * a j ^ 2 * sqNormVec (rowVec W j) ^ (p - 1) := by
      rw [← hbal_eq j]; cases p with | zero => omega | succ r => simp [pow_succ']
    dsimp only [rowVec]; rw [hwp]; field_simp [hpne, hfne]; ring
  · intro l _ hne
    have hsum_jl : ∑ t ∈ Finset.range (k + 1),
        ((p - 1).choose (2 * t) : ℝ) * (oddDoubleFact (p - 1 - t) : ℝ) * (oddDoubleFact t : ℝ) *
          dotVec (rowVec W j) (rowVec W l) ^ (p - 1 - 2 * t) *
          (sqNormVec (rowVec W j) * sqNormVec (rowVec W l) -
            dotVec (rowVec W j) (rowVec W l) ^ 2) ^ t =
        (oddDoubleFact k : ℝ) ^ 2 * (sqNormVec (rowVec W j) * sqNormVec (rowVec W l)) ^ k := by
      rw [Finset.sum_eq_single k]
      · rw [horth j l (Ne.symm hne), show p - 1 - 2 * k = 0 by omega,
            show p - 1 - k = k by omega, show (p - 1).choose (2 * k) = 1 by
              rw [show 2 * k = p - 1 by omega, Nat.choose_self]]
        simp [sq]; ring
      · intro t ht ht_ne
        have htl : t < k + 1 := Finset.mem_range.mp ht
        have hpos : p - 1 - 2 * t ≠ 0 := by omega
        rw [horth j l (Ne.symm hne), zero_pow hpos]; ring
      · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim
    rw [show (p - 1) / 2 = k from rfl, hsum_jl, sub_self]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-! ### 4. Concrete `m = 2, d = 2` Cubic (`p = 3`) & Quartic (`p = 4`) Witnesses -/

/-- **Master `M54` Witness (`m = 2, d = 2` Orthogonal `1 : p`-Balanced Separation)**:
1. **Cubic `p = 3`, `a = ![1, 1], W = √3 I₂`**:
   - `popGradCov = (1 / 6) • M₁⁴ = ![![27/2, 0], ![0, 27/2]]`,
   - `popAGOP 0 1 = 27 / 4 ≠ 0` (refuting naive `m = 2` transfer of `M53`'s `(1/4) M₁⁴`!).
2. **Cubic `p = 3`, `a = ![1, -1], W = √3 I₂`**:
   - Off-diagonal flips to **`-27 / 4`**, while **`popGradCov = (1 / 6) • M₁⁴`** stays identical!
3. **Quartic `p = 4`, `a = ![1, 1], W = 2 I₂`**:
   - `popMeanGrad = 0` and **`popAGOP = popGradCov = (5 / 48) • M₁⁵`** (`0 0 = 320/3, 0 1 = 0`)! -/
theorem m54_multi_neuron_degree_p_witness :
    let W3 : Matrix (Fin 2) (Fin 2) ℝ := ![![Real.sqrt 3, 0], ![0, Real.sqrt 3]]
    let W4 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 2]]
    (powActMultiPopGradCov 3 ![1, 1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopGradCov 3 ![1, 1] W3 0 0 = 27 / 2 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 0 1 = 27 / 4 ∧
      powActMultiPopAGOP 3 ![1, 1] W3 ≠ (1 / 4 : ℝ) • ((featGram W3) ^ 4)) ∧
    (powActMultiPopGradCov 3 ![1, -1] W3 = (1 / 6 : ℝ) • ((featGram W3) ^ 4) ∧
      powActMultiPopAGOP 3 ![1, -1] W3 0 1 = -(27 / 4)) ∧
    (powActMultiPopMeanGrad 4 ![1, 1] W4 = 0 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 = (5 / 48 : ℝ) • ((featGram W4) ^ 5) ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 0 = 320 / 3 ∧
      powActMultiPopAGOP 4 ![1, 1] W4 0 1 = 0) := by
  intro W3 W4
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hW3_orth : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → dotVec (rowVec W3 j₁) (rowVec W3 j₂) = 0 := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h
    · simp [dotVec, rowVec, W3, Fin.sum_univ_two]
    · simp [dotVec, rowVec, W3, Fin.sum_univ_two]
    · exact absurd rfl h
  have hW3_bal : ∀ s : Fin 2 → ℝ, s 0 ^ 2 = 1 → s 1 ^ 2 = 1 →
      ∀ j : Fin 2, degImb 3 s W3 j = 0 := fun s h0 h1 j => by
    fin_cases j <;> simp [degImb, W3, Fin.sum_univ_two, hsq3, h0, h1]
  have hW3_fg : featGram W3 = Matrix.diagonal (fun _ : Fin 2 => (3 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [featGram, W3, Matrix.mul_apply, hsq3]
  have hW3_fg4 : (featGram W3) ^ 4 = Matrix.diagonal (fun _ : Fin 2 => (81 : ℝ)) := by
    rw [hW3_fg, Matrix.diagonal_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hcov_pos := powActMulti_orth_bal_popGradCov_odd (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
    ⟨1, rfl⟩ ![1, 1] W3 hW3_orth (hW3_bal ![1, 1] (by norm_num) (by norm_num))
  have hcov_neg := powActMulti_orth_bal_popGradCov_odd (by decide : 1 ≤ 2) (by decide : 1 ≤ 3)
    ⟨1, rfl⟩ ![1, -1] W3 hW3_orth (hW3_bal ![1, -1] (by norm_num) (by norm_num))
  have hc3 : ((oddDoubleFact (3 - 1) : ℝ) - (oddDoubleFact ((3 - 1) / 2) : ℝ) ^ 2) /
      (((3 : ℕ) : ℝ) * ((Nat.factorial (3 - 1) : ℝ) ^ 2)) = 1 / 6 := by
    norm_num [oddDoubleFact, Nat.factorial]
  rw [hc3] at hcov_pos hcov_neg
  have hW4_orth : ∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ → dotVec (rowVec W4 j₁) (rowVec W4 j₂) = 0 := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl h
    · simp [dotVec, rowVec, W4, Fin.sum_univ_two]
    · simp [dotVec, rowVec, W4, Fin.sum_univ_two]
    · exact absurd rfl h
  have hW4_bal : ∀ j : Fin 2, degImb 4 ![1, 1] W4 j = 0 := fun j => by
    fin_cases j <;> simp [degImb, W4, Fin.sum_univ_two] <;> norm_num
  have hW4_fg : featGram W4 = Matrix.diagonal (fun _ : Fin 2 => (4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [featGram, W4, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW4_fg5 : (featGram W4) ^ 5 = Matrix.diagonal (fun _ : Fin 2 => (1024 : ℝ)) := by
    rw [hW4_fg, Matrix.diagonal_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have h4 := powActMulti_orth_bal_popAGOP_even (by decide : 1 ≤ 2) (by decide : 1 ≤ 4)
    ⟨2, rfl⟩ ![1, 1] W4 hW4_orth hW4_bal
  have hc4 : (oddDoubleFact (4 - 1) : ℝ) / (((4 : ℕ) : ℝ) * ((Nat.factorial (4 - 1) : ℝ) ^ 2)) =
      5 / 48 := by norm_num [oddDoubleFact, Nat.factorial]
  have h4ag : powActMultiPopAGOP 4 ![1, 1] W4 = (5 / 48 : ℝ) • ((featGram W4) ^ 5) := by
    rw [h4.2.1, hc4]
  have hcub_off : ∀ (a : Fin 2 → ℝ),
      powActMultiPopAGOP 3 a W3 0 1 = (27 / 4 : ℝ) * (a 0 * a 1) := fun a => by
    rw [powActMulti_cubic_popAGOP_eq (by decide : 1 ≤ 2) a W3]
    simp only [Matrix.add_apply, rank1Mat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [powActMultiPopMeanGrad_eq (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) a W3 0,
        powActMultiPopMeanGrad_eq (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) a W3 1]
    simp only [show Even (3 - 1) from ⟨1, rfl⟩, ↓reduceIte, Fin.sum_univ_two]
    norm_num [oddDoubleFact, Nat.factorial, sqNormVec, dotVec, rowVec, W3, hsq3]
    rw [show (1 / 2 : ℝ) * (a 0 * 3 * Real.sqrt 3) * (1 / 2 * (a 1 * 3 * Real.sqrt 3)) = (9 / 4 : ℝ) * Real.sqrt 3 ^ 2 * (a 0 * a 1) by ring, hsq3]; ring
  refine ⟨⟨hcov_pos, ?_, ?_, ?_⟩, ⟨hcov_neg, ?_⟩, ⟨h4.1, h4ag, ?_, ?_⟩⟩
  · rw [hcov_pos, hW3_fg4]; simp; norm_num
  · rw [hcub_off]; norm_num
  · intro heq
    have h01 := congrFun (congrFun heq 0) 1
    rw [hcub_off, hW3_fg4] at h01; norm_num at h01
  · rw [hcub_off]; norm_num
  · rw [h4ag, hW4_fg5]; simp; norm_num
  · rw [h4ag, hW4_fg5]; simp

end TheoryLab.NNSubRiemannian.M54MultiNeuronDegreeP
