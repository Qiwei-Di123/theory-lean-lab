import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M39SampleBatchPosteriorPolar

/-!
# M37-R Closure (`M37WidePolarGaussianLaw.lean` | Reuses Immutable ID `M37`):
# Genuine Mathlib Gaussian Random-Matrix Law, A.S. Full Rank & Eigenspace Mixing,
# and Exact Identification of Expected Post-Step Risk With `M37.oneStepRisk`

Closes the reopened `M37-R` obligation from the Post-R2 Audit in `CONJECTURES.md` by
building directly on `M39`'s Lebesgue-density probability space `stdGaussMeasure`:

1. **General Orthogonal Invariance & Polynomial Zero-Set Nullity**:
   - `orthEquiv_measurePreserving_stdGauss`: Every `sqNormVec`-preserving linear equivalence
     on `Fin k → ℝ` preserves `stdGaussMeasure k`.
   - `mvPolynomial_zero_set_volume_zero` & `stdGaussMeasure_mvPoly_zero_null`: Every nonzero
     real multivariate polynomial `p : MvPolynomial (Fin k) ℝ` vanishes on a set of exact
     Lebesgue and `stdGaussMeasure` measure `0` (induction via `MvPolynomial.finSuccEquiv`).
2. **Gaussian Random-Matrix Model `N = (X + τ Z / √B) / √(1 + τ² / B)`**:
   - `noisyGrad_cov_exact`: Exact mean `0` and identity covariance `δ_{i₁ i₂} δ_{j₁ j₂}`.
   - `noisyGrad_law_eq_gaussX`: Exact law equality `μ.map (noisyGrad B τ) = μ.map gaussX` via
     orthogonal 2D rotation (`rotEquiv`), proving `f(a), g(a)` are genuinely `B, τ`-independent!
   - `noisyGrad_posterior_condExp`: Exact conditional expectation
     `μ[gaussX i j | matComap (noisyGrad B τ)] =ᵐ batchSignalFactor B τ * noisyGrad B τ i j`
     (reusing `M39.condExp_dot_eq_zero_of_orth`).
3. **Exact Expected Post-Step Risk = `M37.oneStepRisk`**:
   - `gaussian_postStepRisk_eq_oneStepRisk`: For all `m, n`, `B > 0`, `τ ≥ 0`, `h ∈ ℝ`, any
     measurable polar map with `SpecLe (P a M) 1`, and any shaping matrix `R_b`:
     `𝔼[½ ‖X - h P_a(N) R_b‖_F²] = oneStepRisk (m * n) B τ h f g a`.
4. **A.S. Full Rank & A.S. Eigenspace Mixing (ALL `m, n`)**:
   - `noisyGrad_as_full_row_rank` (`m ≤ n`): `IsUnit (A(a) A(a)ᵀ).det` a.s.
   - `noisyGrad_as_full_col_rank` (`m ≥ n`): `IsUnit (A(a)ᵀ A(a)).det` a.s. (and `Π_a = I_n` a.s.,
     `g(a) = ∑ c_j^{1 - 2b}` constant a.s.).
   - `wide_noisyGrad_as_eigenspace_mixing` (`1 ≤ m < n`, `c i₀ ≠ c j₀`):
     `(Qᵀ Π_a(z) Q) i₀ j₀ ≠ 0` a.s. for every non-scalar SPD `C = Q diag(c) Qᵀ` and every `a ∈ ℝ`!
5. **End-to-End `1 × 2` Gaussian Witness (`gaussian_wide_1x2_end_to_end_witness`)**:
   Connects `stdGaussMeasure 4`, `noisyGrad`, `oneStepRisk`, a.s. mixing, dominated-convergence
   `g'(0) < 0` (via `M37.wide_projector_curvature_cost_hasDerivAt` & uniform bound), and
   `M37.lr_optimized_batch_size_nogo`!
-/

open scoped BigOperators Matrix
open MeasureTheory Filter
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.M37WidePolarRisk
open TheoryLab.NNSubRiemannian.M39SampleBatchPolar

namespace TheoryLab.NNSubRiemannian.M37GaussianLaw

/-! ### 1. General Orthogonal Invariance & Multivariate Polynomial Zero-Set Nullity -/

lemma dotVec_eq_polar {k : ℕ} (x y : Fin k → ℝ) :
    dotVec x y = (sqNormVec (x + y) - sqNormVec x - sqNormVec y) / 2 := by
  unfold dotVec sqNormVec
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

lemma orthEquiv_preserves_dotVec {k : ℕ} (T : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hnorm : ∀ z, sqNormVec (T z) = sqNormVec z) (x y : Fin k → ℝ) :
    dotVec (T x) (T y) = dotVec x y := by
  rw [dotVec_eq_polar, dotVec_eq_polar, ← map_add, hnorm, hnorm, hnorm]

/-- Every `sqNormVec`-preserving linear equivalence preserves `stdGaussMeasure k`. -/
theorem orthEquiv_measurePreserving_stdGauss {k : ℕ} (T : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hnorm : ∀ z, sqNormVec (T z) = sqNormVec z) :
    MeasurePreserving T (stdGaussMeasure k) (stdGaussMeasure k) := by
  have hm : Measurable T := (LinearMap.continuous_of_finiteDimensional T.toLinearMap).measurable
  have hdot := orthEquiv_preserves_dotVec T hnorm
  have hA_orth : (LinearMap.toMatrix' T.toLinearMap)ᵀ * LinearMap.toMatrix' T.toLinearMap = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hdot (Pi.single i 1) (Pi.single j 1)
    have hmul : ∀ l : Fin k, T (Pi.single l 1) = fun r => LinearMap.toMatrix' T.toLinearMap r l := by
      intro l; funext r; simp [LinearMap.toMatrix'_apply]
    rw [hmul i, hmul j] at h
    unfold dotVec at h
    simpa [Matrix.transpose_apply, Pi.single_apply, eq_comm] using h
  have hdet_sq : (LinearMap.det T.toLinearMap) ^ 2 = 1 := by
    rw [← LinearMap.det_toMatrix']
    have h := congrArg Matrix.det hA_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    exact h
  have hdet_abs : |LinearMap.det T.toLinearMap| = 1 := by
    rcases sq_eq_one_iff.mp hdet_sq with h | h <;> simp [h]
  have hsymm_det_abs : |LinearMap.det T.symm.toLinearMap| = 1 := by
    have hmul : LinearMap.det T.toLinearMap * LinearMap.det T.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp, show T.toLinearMap ∘ₗ T.symm.toLinearMap = LinearMap.id by
        ext z; simp, LinearMap.det_id]
    have h1 := congrArg abs hmul
    rw [abs_mul, hdet_abs, one_mul, abs_one] at h1; exact h1
  have hvol : MeasurePreserving T (volume : Measure (Fin k → ℝ)) volume := by
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    have hpre : T ⁻¹' s = T.symm.toLinearMap '' s := by
      ext z; constructor
      · intro hz; exact ⟨T z, hz, by simp⟩
      · rintro ⟨w, hw, rfl⟩; change T (T.symm w) ∈ s; simpa using hw
    rw [hpre, Measure.addHaar_image_linearMap volume T.symm.toLinearMap s, hsymm_det_abs,
      ENNReal.ofReal_one, one_mul]
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  unfold stdGaussMeasure
  rw [withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hinv_dens : ∀ z, stdGaussDensity k (T z) = stdGaussDensity k z := fun z => by
    rw [stdGaussDensity_eq_exp, stdGaussDensity_eq_exp, hnorm z]
  have hemb : MeasurableEmbedding T :=
    T.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hset := hvol.setLIntegral_comp_preimage_emb hemb
    (fun z => ENNReal.ofReal (stdGaussDensity k z)) s
  simpa [hinv_dens] using hset

private lemma measurable_mvPoly_eval {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Measurable (fun z : Fin k → ℝ => MvPolynomial.eval z p) := by
  have hcont : Continuous (fun z : Fin k → ℝ => MvPolynomial.eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q ihp ihq => simpa [map_add] using ihp.add ihq
    | mul_X p i ihp => simpa [map_mul] using ihp.mul (continuous_apply i)
  exact hcont.measurable

private lemma mvPoly_eval_finSuccEquiv {k : ℕ} (p : MvPolynomial (Fin (k + 1)) ℝ)
    (x : ℝ) (y : Fin k → ℝ) :
    MvPolynomial.eval (Fin.cons x y) p =
      Polynomial.eval x ((MvPolynomial.finSuccEquiv ℝ k p).map (MvPolynomial.eval y)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q ihp ihq => simp [map_add, Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ihp =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ihp]
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp

/-- Every nonzero real multivariate polynomial vanishes on a Lebesgue-null set. -/
theorem mvPolynomial_zero_set_volume_zero :
    ∀ (k : ℕ) (p : MvPolynomial (Fin k) ℝ), p ≠ 0 →
      (volume : Measure (Fin k → ℝ)) {z | MvPolynomial.eval z p = 0} = 0
  | 0, p, hp => by
      have hempty : {z : Fin 0 → ℝ | MvPolynomial.eval z p = 0} = ∅ := by
        ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro h0
        apply hp
        have hconst : p = MvPolynomial.C (MvPolynomial.eval z p) := by
          rw [MvPolynomial.eq_C_of_isEmpty p]; congr 1
          have := MvPolynomial.eval_C (MvPolynomial.constantCoeff p) (f := z)
          exact (by simpa [MvPolynomial.eq_C_of_isEmpty p] using this).symm
        rw [hconst, h0, map_zero]
      rw [hempty, measure_empty]
  | k + 1, p, hp => by
      let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
      have hq_ne : q ≠ 0 := by
        intro h0; exact hp ((MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using h0))
      have hlc_ne : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      have hbad0 : (volume : Measure (Fin k → ℝ)) {y | MvPolynomial.eval y q.leadingCoeff = 0} = 0 :=
        mvPolynomial_zero_set_volume_zero k q.leadingCoeff hlc_ne
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      let S_prod : Set (ℝ × (Fin k → ℝ)) :=
        {w | Polynomial.eval w.1 (q.map (MvPolynomial.eval w.2)) = 0}
      have hpre : e ⁻¹' S_prod = {z | MvPolynomial.eval z p = 0} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_setOf_eq, S_prod, e,
          MeasurableEquiv.piFinSuccAbove_apply, q]
        have hcons : Fin.cons (z 0) (fun j : Fin k => z ((0 : Fin (k + 1)).succAbove j)) = z := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        rw [← mvPoly_eval_finSuccEquiv p (z 0) (fun j => z ((0 : Fin (k + 1)).succAbove j)), hcons]
      have hSm : MeasurableSet S_prod := by
        have hm : Measurable (fun w : ℝ × (Fin k → ℝ) => MvPolynomial.eval (e.symm w) p) :=
          (measurable_mvPoly_eval p).comp e.symm.measurable
        have heq : (fun w : ℝ × (Fin k → ℝ) => MvPolynomial.eval (e.symm w) p) =
            fun w => Polynomial.eval w.1 (q.map (MvPolynomial.eval w.2)) := by
          funext ⟨x, y⟩
          have hsymm : e.symm (x, y) = Fin.cons x y := by
            funext i; refine Fin.cases ?_ ?_ i <;> simp [e]
          rw [hsymm, mvPoly_eval_finSuccEquiv]
        rw [heq] at hm
        exact measurableSet_eq_fun hm measurable_const
      rw [← hpre, hmp.measure_preimage hSm.nullMeasurableSet]
      change (volume.prod volume) S_prod = 0
      rw [Measure.prod_apply_symm hSm]
      have hgood : ∀ y : Fin k → ℝ, MvPolynomial.eval y q.leadingCoeff ≠ 0 →
          (volume : Measure ℝ) ((fun x : ℝ => (x, y)) ⁻¹' S_prod) = 0 := by
        intro y hy
        have hmap_ne : q.map (MvPolynomial.eval y) ≠ 0 := by
          intro h0
          have := congrArg (fun r : Polynomial ℝ => r.coeff q.natDegree) h0
          simp only [Polynomial.coeff_map, Polynomial.coeff_zero,
            show q.coeff q.natDegree = q.leadingCoeff from rfl] at this
          exact hy this
        have hfin : ((fun x : ℝ => (x, y)) ⁻¹' S_prod).Finite := by
          refine (q.map (MvPolynomial.eval y)).roots.toFinset.finite_toSet.subset ?_
          intro x hx
          simp only [Set.mem_preimage, Set.mem_setOf_eq, S_prod] at hx
          simpa [Polynomial.mem_roots hmap_ne] using hx
        exact hfin.measure_zero volume
      have hae : ∀ᵐ y : Fin k → ℝ ∂volume,
          (volume : Measure ℝ) ((fun x : ℝ => (x, y)) ⁻¹' S_prod) = 0 := by
        have hcompl : ∀ᵐ y : Fin k → ℝ ∂volume, MvPolynomial.eval y q.leadingCoeff ≠ 0 :=
          ae_iff.mpr (by simpa using hbad0)
        filter_upwards [hcompl] with y hy using hgood y hy
      rw [lintegral_congr_ae hae, lintegral_zero]

/-- Every nonzero real multivariate polynomial vanishes on a `stdGaussMeasure`-null set. -/
theorem stdGaussMeasure_mvPoly_zero_null {k : ℕ} (p : MvPolynomial (Fin k) ℝ) (hp : p ≠ 0) :
    stdGaussMeasure k {z | MvPolynomial.eval z p = 0} = 0 :=
  withDensity_absolutelyContinuous volume (fun z => ENNReal.ofReal (stdGaussDensity k z))
    (mvPolynomial_zero_set_volume_zero k p hp)

/-! ### 2. Gaussian Random-Matrix Law `N = (X + τ Z / √B) / √(1 + τ² / B)` -/

/-- True gradient matrix `X ∈ ℝ^{m × n}` with i.i.d. `N(0, 1)` entries. -/
def gaussX {m n : ℕ} (z : Fin (m * n + m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  gaussE (m := m) (n := n) (N := n) 1 z

/-- Independent mini-batch noise matrix `Z ∈ ℝ^{m × n}` with i.i.d. `N(0, 1)` entries. -/
def gaussZ {m n : ℕ} (z : Fin (m * n + m * n) → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  gaussXi (m := m) (n := n) (N := n) 1 z

/-- Normalized noisy gradient `N = (X + τ Z / √B) / √(1 + τ² / B)`. -/
noncomputable def noisyGrad {m n : ℕ} (B τ : ℝ) (z : Fin (m * n + m * n) → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  batchSignalFactor B τ • (gaussX z + (τ / Real.sqrt B) • gaussZ z)

private lemma batchSignalFactor_sq_mul {B τ : ℝ} (hB : 0 < B) :
    batchSignalFactor B τ ^ 2 * (1 + τ ^ 2 / B) = 1 := by
  unfold batchSignalFactor
  have hd : 0 < 1 + τ ^ 2 / B := by positivity
  rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']

private lemma batchSignalFactor_sq_add {B τ : ℝ} (hB : 0 < B) :
    batchSignalFactor B τ ^ 2 + (batchSignalFactor B τ * (τ / Real.sqrt B)) ^ 2 = 1 := by
  have hsq : (τ / Real.sqrt B) ^ 2 = τ ^ 2 / B := by
    rw [div_pow, Real.sq_sqrt hB.le]
  calc batchSignalFactor B τ ^ 2 + (batchSignalFactor B τ * (τ / Real.sqrt B)) ^ 2
      = batchSignalFactor B τ ^ 2 * (1 + (τ / Real.sqrt B) ^ 2) := by ring
    _ = batchSignalFactor B τ ^ 2 * (1 + τ ^ 2 / B) := by rw [hsq]
    _ = 1 := batchSignalFactor_sq_mul hB

/-- Orthogonal 2D rotation mapping `(X, Z) ↦ (N, N⊥)` on `Fin (m * n + m * n) → ℝ`. -/
noncomputable def rotVecMap {m n : ℕ} (c s : ℝ) (z : Fin (m * n + m * n) → ℝ) :
    Fin (m * n + m * n) → ℝ := fun t =>
  if h : t.val < m * n then
    c * z t + s * z ⟨m * n + t.val, by omega⟩
  else
    -s * z ⟨t.val - m * n, by omega⟩ + c * z t

noncomputable def rotEquiv {m n : ℕ} (B τ : ℝ) (hB : 0 < B) :
    (Fin (m * n + m * n) → ℝ) ≃ₗ[ℝ] (Fin (m * n + m * n) → ℝ) :=
  let c := batchSignalFactor B τ
  let s := c * (τ / Real.sqrt B)
  have hcs : c ^ 2 + s ^ 2 = 1 := batchSignalFactor_sq_add hB
  { toFun := rotVecMap c s
    invFun := rotVecMap c (-s)
    map_add' := fun x y => by
      funext t; dsimp only [rotVecMap]; split_ifs <;> simp only [Pi.add_apply] <;> ring
    map_smul' := fun r x => by
      funext t; dsimp only [rotVecMap]; split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring
    left_inv := fun z => by
      funext t; dsimp only [rotVecMap]
      by_cases ht : t.val < m * n
      · have hnot : ¬ (m * n + t.val < m * n) := by omega
        have heq1 : (⟨m * n + t.val - m * n, by omega⟩ : Fin (m * n + m * n)) = t :=
          Fin.ext (by dsimp only; omega)
        simp only [ht, dite_true, hnot, dite_false, heq1]
        linear_combination z t * hcs
      · have hlt : t.val - m * n < m * n := by omega
        have heq2 : (⟨m * n + (t.val - m * n), by omega⟩ : Fin (m * n + m * n)) = t :=
          Fin.ext (by dsimp only; omega)
        simp only [ht, dite_false, hlt, dite_true, heq2]
        linear_combination z t * hcs
    right_inv := fun z => by
      funext t; dsimp only [rotVecMap]
      by_cases ht : t.val < m * n
      · have hnot : ¬ (m * n + t.val < m * n) := by omega
        have heq1 : (⟨m * n + t.val - m * n, by omega⟩ : Fin (m * n + m * n)) = t :=
          Fin.ext (by dsimp only; omega)
        simp only [ht, dite_true, hnot, dite_false, heq1]
        linear_combination z t * hcs
      · have hlt : t.val - m * n < m * n := by omega
        have heq2 : (⟨m * n + (t.val - m * n), by omega⟩ : Fin (m * n + m * n)) = t :=
          Fin.ext (by dsimp only; omega)
        simp only [ht, dite_false, hlt, dite_true, heq2]
        linear_combination z t * hcs }

lemma rotEquiv_measurePreserving {m n : ℕ} {B τ : ℝ} (hB : 0 < B) :
    MeasurePreserving (rotEquiv (m := m) (n := n) B τ hB)
      (stdGaussMeasure (m * n + m * n)) (stdGaussMeasure (m * n + m * n)) := by
  refine orthEquiv_measurePreserving_stdGauss _ fun z => ?_
  set c := batchSignalFactor B τ
  set s := c * (τ / Real.sqrt B)
  have hcs : c ^ 2 + s ^ 2 = 1 := batchSignalFactor_sq_add hB
  unfold sqNormVec
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  change (rotVecMap c s z (Fin.castAdd (m * n) t)) ^ 2 +
      (rotVecMap c s z (Fin.natAdd (m * n) t)) ^ 2 =
    z (Fin.castAdd (m * n) t) ^ 2 + z (Fin.natAdd (m * n) t) ^ 2
  have hlt : (Fin.castAdd (m * n) t).val < m * n := t.isLt
  have hnot : ¬ (Fin.natAdd (m * n) t).val < m * n := by simp [Fin.natAdd]
  have heq1 : (⟨m * n + (Fin.castAdd (m * n) t).val, by omega⟩ : Fin (m * n + m * n)) =
      Fin.natAdd (m * n) t := Fin.ext rfl
  have heq2 : (⟨(Fin.natAdd (m * n) t).val - m * n, by omega⟩ : Fin (m * n + m * n)) =
      Fin.castAdd (m * n) t := Fin.ext (by simp [Fin.natAdd])
  simp only [rotVecMap, hlt, dite_true, hnot, dite_false, heq1, heq2]
  linear_combination (z (Fin.castAdd (m * n) t) ^ 2 + z (Fin.natAdd (m * n) t) ^ 2) * hcs

lemma gaussX_rotEquiv {m n : ℕ} {B τ : ℝ} (hB : 0 < B) (z : Fin (m * n + m * n) → ℝ) :
    gaussX (rotEquiv (m := m) (n := n) B τ hB z) = noisyGrad B τ z := by
  ext i j
  change 1 * rotVecMap (batchSignalFactor B τ) (batchSignalFactor B τ * (τ / Real.sqrt B)) z
      (eIdx (N := n) i j) =
    batchSignalFactor B τ * (1 * z (eIdx (N := n) i j) + (τ / Real.sqrt B) * (1 * z (xiIdx (n := n) i j)))
  have hlt : (eIdx (N := n) i j).val < m * n := by
    dsimp only [eIdx]; nlinarith [i.isLt, j.isLt]
  have hxi : (⟨m * n + (eIdx (N := n) i j).val, by omega⟩ : Fin (m * n + m * n)) = xiIdx (n := n) i j :=
    Fin.ext (by dsimp only [eIdx, xiIdx]; omega)
  simp only [rotVecMap, hlt, dite_true, hxi]; ring

/-- **M37-R Theorem 1a (`noisyGrad_law_eq_gaussX`)**:
The exact probability law of `N = (X + τ Z / √B) / √(1 + τ² / B)` equals i.i.d. `N(0, 1)^{m × n}`,
**completely independent of `B > 0` and `τ ∈ ℝ`**! -/
theorem noisyGrad_law_eq_gaussX {m n : ℕ} {B τ : ℝ} (hB : 0 < B) :
    let μ := stdGaussMeasure (m * n + m * n)
    μ.map (noisyGrad (m := m) (n := n) B τ) = μ.map (gaussX (m := m) (n := n)) := by
  intro μ
  have hmp := rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB
  have hX_meas : Measurable (gaussX (m := m) (n := n)) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
      measurable_const.mul (measurable_pi_apply (eIdx i j))
  calc μ.map (noisyGrad B τ)
      = μ.map (gaussX ∘ rotEquiv B τ hB) := by
          congr 1; funext z; exact (gaussX_rotEquiv hB z).symm
    _ = (μ.map (rotEquiv B τ hB)).map gaussX := (Measure.map_map hX_meas hmp.measurable).symm
    _ = μ.map gaussX := by rw [hmp.map_eq]

/-- Exact mean `0` and identity covariance `δ_{i₁ i₂} δ_{j₁ j₂}` of `noisyGrad`. -/
theorem noisyGrad_cov_exact {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    ∫ z, noisyGrad B τ z i₁ j₁ ∂μ = 0 ∧
    ∫ z, noisyGrad B τ z i₁ j₁ * noisyGrad B τ z i₂ j₂ ∂μ =
      if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
  intro μ
  have hmp := rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB
  have hemb : MeasurableEmbedding (rotEquiv (m := m) (n := n) B τ hB) :=
    (rotEquiv B τ hB).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  constructor
  · have h := hmp.integral_comp hemb (fun z => gaussX z i₁ j₁)
    simp_rw [gaussX_rotEquiv hB] at h
    rw [h]
    have hodd : ∫ z, gaussX (-z) i₁ j₁ ∂μ = ∫ z, gaussX z i₁ j₁ ∂μ := by
      have hneg_mp : MeasurePreserving (fun z : Fin (m * n + m * n) → ℝ => -z) μ μ :=
        orthEquiv_measurePreserving_stdGauss (LinearEquiv.neg ℝ) fun z => by
          unfold sqNormVec; simp
      exact hneg_mp.integral_comp (Homeomorph.neg _).measurableEmbedding (fun z => gaussX z i₁ j₁)
    have hfl : (fun z => gaussX (-z) i₁ j₁) = fun z => -(gaussX z i₁ j₁) := by
      funext z; simp [gaussX, gaussE]
    rw [hfl, integral_neg] at hodd; linarith
  · have h := hmp.integral_comp hemb (fun z => gaussX z i₁ j₁ * gaussX z i₂ j₂)
    simp_rw [gaussX_rotEquiv hB] at h
    rw [h]
    have heq : (fun z => gaussX z i₁ j₁ * gaussX z i₂ j₂) =
        fun z => z (eIdx (N := n) i₁ j₁) * z (eIdx (N := n) i₂ j₂) := by
      funext z; simp [gaussX, gaussE]
    rw [heq, integral_stdGauss_coord_mul]
    by_cases h12 : i₁ = i₂ ∧ j₁ = j₂
    · rcases h12 with ⟨rfl, rfl⟩; simp
    · have hne : eIdx (N := n) i₁ j₁ ≠ eIdx (N := n) i₂ j₂ := fun he => h12 (eIdx_inj he)
      simp [h12, hne]

private def nVec {m n : ℕ} (B τ : ℝ) (i : Fin m) (j : Fin n) : Fin (m * n + m * n) → ℝ :=
  fun t =>
    batchSignalFactor B τ *
      ((if t = eIdx (N := n) i j then 1 else 0) +
       (τ / Real.sqrt B) * (if t = xiIdx (n := n) i j then 1 else 0))

private def resVec {m n : ℕ} (B τ : ℝ) (i : Fin m) (j : Fin n) : Fin (m * n + m * n) → ℝ :=
  fun t => (if t = eIdx (N := n) i j then 1 else 0) - batchSignalFactor B τ * nVec B τ i j t

private lemma noisyGrad_eq_dot {m n : ℕ} (B τ : ℝ) (z : Fin (m * n + m * n) → ℝ)
    (i : Fin m) (j : Fin n) :
    noisyGrad B τ z i j = dotVec (nVec B τ i j) z := by
  unfold dotVec nVec noisyGrad gaussX gaussZ gaussE gaussXi
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_mul, mul_add, add_mul,
    ite_mul, zero_mul, Finset.sum_add_distrib, Finset.mul_sum]
  simp

private lemma res_eq_dot {m n : ℕ} (B τ : ℝ) (z : Fin (m * n + m * n) → ℝ)
    (i : Fin m) (j : Fin n) :
    gaussX z i j - batchSignalFactor B τ * noisyGrad B τ z i j = dotVec (resVec B τ i j) z := by
  rw [noisyGrad_eq_dot]
  unfold dotVec resVec gaussX gaussE
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, Finset.mul_sum]

private lemma dotVec_resVec_nVec_eq_zero {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    dotVec (resVec B τ i₁ j₁) (nVec B τ i₂ j₂) = 0 := by
  have hnn : dotVec (nVec B τ i₁ j₁) (nVec B τ i₂ j₂) = if i₁ = i₂ ∧ j₁ = j₂ then 1 else 0 := by
    unfold dotVec nVec
    have h1 : ∀ t,
        batchSignalFactor B τ * ((if t = eIdx (N := n) i₁ j₁ then 1 else 0) +
          (τ / Real.sqrt B) * (if t = xiIdx (n := n) i₁ j₁ then 1 else 0)) *
        (batchSignalFactor B τ * ((if t = eIdx (N := n) i₂ j₂ then 1 else 0) +
          (τ / Real.sqrt B) * (if t = xiIdx (n := n) i₂ j₂ then 1 else 0))) =
        batchSignalFactor B τ ^ 2 *
          ((if t = eIdx (N := n) i₁ j₁ then 1 else 0) * (if t = eIdx (N := n) i₂ j₂ then 1 else 0)) +
        (batchSignalFactor B τ * (τ / Real.sqrt B)) ^ 2 *
          ((if t = xiIdx (n := n) i₁ j₁ then 1 else 0) * (if t = xiIdx (n := n) i₂ j₂ then 1 else 0)) +
        batchSignalFactor B τ ^ 2 * (τ / Real.sqrt B) *
          ((if t = eIdx (N := n) i₁ j₁ then 1 else 0) * (if t = xiIdx (n := n) i₂ j₂ then 1 else 0)) +
        batchSignalFactor B τ ^ 2 * (τ / Real.sqrt B) *
          ((if t = xiIdx (n := n) i₁ j₁ then 1 else 0) * (if t = eIdx (N := n) i₂ j₂ then 1 else 0)) :=
      fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc1 : ∀ a b : Fin (m * n + m * n),
        ∑ t : Fin (m * n + m * n), (if t = a then (1 : ℝ) else 0) * (if t = b then 1 else 0) =
          if a = b then 1 else 0 := fun a b => by simp [mul_ite, eq_comm]
    rw [hc1, hc1, hc1, hc1]
    simp only [eIdx_ne_xiIdx, (eIdx_ne_xiIdx _ _ _ _).symm, ite_false, mul_zero, add_zero]
    by_cases h12 : i₁ = i₂ ∧ j₁ = j₂
    · rcases h12 with ⟨rfl, rfl⟩; simp [batchSignalFactor_sq_add hB]
    · have he : eIdx (N := n) i₁ j₁ ≠ eIdx (N := n) i₂ j₂ := fun h => h12 (eIdx_inj h)
      have hx : xiIdx (n := n) i₁ j₁ ≠ xiIdx (n := n) i₂ j₂ := fun h => h12 (xiIdx_inj h)
      simp [h12, he, hx]
  have hsplit : dotVec (resVec B τ i₁ j₁) (nVec B τ i₂ j₂) =
      nVec B τ i₂ j₂ (eIdx (N := n) i₁ j₁) -
        batchSignalFactor B τ * dotVec (nVec B τ i₁ j₁) (nVec B τ i₂ j₂) := by
    unfold dotVec resVec
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum]
  rw [hsplit, hnn]
  unfold nVec
  simp only [(eIdx_ne_xiIdx _ _ _ _), ite_false, mul_zero, add_zero]
  by_cases h12 : i₁ = i₂ ∧ j₁ = j₂
  · rcases h12 with ⟨rfl, rfl⟩; simp
  · have he : eIdx (N := n) i₁ j₁ ≠ eIdx (N := n) i₂ j₂ := fun h => h12 (eIdx_inj h)
    simp [h12, he]

/-- **M37-R Theorem 1b (`noisyGrad_posterior_condExp`)**:
Exact Bayesian posterior `μ[X_{ij} | σ(N)] =ᵐ α(B, τ) N_{ij}` under `stdGaussMeasure`! -/
theorem noisyGrad_posterior_condExp {m n : ℕ} {B τ : ℝ} (hB : 0 < B)
    (i : Fin m) (j : Fin n) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    μ[fun z => gaussX z i j | matComap N] =ᵐ[μ] fun z => batchSignalFactor B τ * N z i j := by
  intro μ N
  let Nfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i' j' => N z i' j'
  have hNm : Measurable Nfun := by
    refine measurable_pi_lambda _ fun i' => measurable_pi_lambda _ fun j' => ?_
    rw [show (fun z => Nfun z i' j') = fun z => dotVec (nVec B τ i' j') z from
      funext fun z => noisyGrad_eq_dot B τ z i' j']
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hR_zero : μ[fun z => gaussX z i j - batchSignalFactor B τ * N z i j | matComap N] =ᵐ[μ] 0 := by
    have hfun : (fun z => gaussX z i j - batchSignalFactor B τ * N z i j) =
        fun z => dotVec (resVec B τ i j) z := funext fun z => res_eq_dot B τ z i j
    rw [hfun]
    exact condExp_dot_eq_zero_of_orth (resVec B τ i j) Nfun hNm fun _ z => by
      funext i' j'
      change N (householderVec (resVec B τ i j) z) i' j' = N z i' j'
      rw [noisyGrad_eq_dot, noisyGrad_eq_dot]
      exact householderVec_dot_orth (by rw [dotVec_comm]; exact dotVec_resVec_nVec_eq_zero hB i i' j j') z
  have hN_sm : StronglyMeasurable[matComap N] (fun z => batchSignalFactor B τ * N z i j) := by
    have hm : Measurable (fun M : Fin m → Fin n → ℝ => batchSignalFactor B τ * M i j) :=
      measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
    exact (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hint_X : Integrable (fun z => gaussX z i j) μ := by
    simpa [gaussX, gaussE] using (integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j))
  have hint_N : Integrable (fun z => batchSignalFactor B τ * N z i j) μ := by
    rw [show (fun z => N z i j) = fun z => dotVec (nVec B τ i j) z from
      funext fun z => noisyGrad_eq_dot B τ z i j]
    exact (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).const_mul _
  have hadd := condExp_add hint_N (hint_X.sub hint_N) (matComap N)
  have hsum_eq : (fun z => batchSignalFactor B τ * N z i j) +
      ((fun z => gaussX z i j) - fun z => batchSignalFactor B τ * N z i j) =
      fun z => gaussX z i j := funext fun _ => by simp [Pi.add_apply, Pi.sub_apply]
  have hce_N := condExp_of_stronglyMeasurable hNm.comap_le hN_sm hint_N
  filter_upwards [hadd, hR_zero] with z hz hrz
  rw [hsum_eq, hce_N] at hz
  simp only [Pi.add_apply] at hz
  have hsub : ((fun w => gaussX w i j) - fun w => batchSignalFactor B τ * N w i j) =
      fun w => gaussX w i j - batchSignalFactor B τ * N w i j := rfl
  rw [hsub] at hz
  rw [hz, hrz, Pi.zero_apply, add_zero]

/-! ### 3. Exact Expected Post-Step Risk = `M37.oneStepRisk` -/

/-- **M37-R Theorem 2 (`gaussian_postStepRisk_eq_oneStepRisk`)**:
Identifies the exact Gaussian expected post-step risk with `M37.oneStepRisk (m * n) B τ h f g a`,
where `f` and `g` are defined on the **`B, τ`-independent** standard Gaussian law `gaussX`! -/
theorem gaussian_postStepRisk_eq_oneStepRisk {m n : ℕ} {B τ h : ℝ} (hB : 0 < B)
    (P : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    (hPm : ∀ i j, Measurable (fun M => P M i j))
    (hPbd : ∀ M, SpecLe (P M) 1)
    (Rmat : Matrix (Fin n) (Fin n) ℝ) :
    let μ := stdGaussMeasure (m * n + m * n)
    let N := noisyGrad (m := m) (n := n) B τ
    let f_val : ℝ := ∫ z, frobInner (gaussX z) (P (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_val : ℝ := ∫ z, frobNorm (P (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    ∫ z, (1 / 2 : ℝ) * frobNorm (gaussX z - h • (P (fun i j => N z i j) * Rmat)) ^ 2 ∂μ =
      oneStepRisk (m * n : ℝ) B τ h (fun _ => f_val) (fun _ => g_val) 0 := by
  intro μ N f_val g_val
  let Nfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => N z i j
  let Xfun : (Fin (m * n + m * n) → ℝ) → (Fin m → Fin n → ℝ) := fun z i j => gaussX z i j
  have hNm : Measurable Nfun := by
    refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    rw [show (fun z => Nfun z i j) = fun z => dotVec (nVec B τ i j) z from
      funext fun z => noisyGrad_eq_dot B τ z i j]
    exact Finset.measurable_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t)
  have hXm : Measurable Xfun :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => by
      simpa [Xfun, gaussX, gaussE] using (measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j))
  have hfrob_sq : ∀ A : Matrix (Fin m) (Fin n) ℝ, frobNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := fun A => by
    unfold frobNorm frobInner
    have htr : Matrix.trace (Aᵀ * A) = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]
      exact Finset.sum_comm
    rw [htr, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hfrob_in : ∀ A B : Matrix (Fin m) (Fin n) ℝ, frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := fun A B => by
    unfold frobInner; simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  let Cbd : ℝ := ∑ l : Fin n, ∑ j : Fin n, |Rmat l j|
  have hC_bd : ∀ M i j, |(P M * Rmat) i j| ≤ Cbd := fun M i j => by
    have hPentry : ∀ a b, |P M a b| ≤ 1 := fun a b => by
      have hv := (hPbd M).2 (Pi.single b 1)
      simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_pow] at hv
      have hsq : P M a b ^ 2 ≤ 1 :=
        (Finset.single_le_sum (f := fun a' => P M a' b ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans
          (by simpa [sq] using hv)
      nlinarith [abs_nonneg (P M a b), sq_abs (P M a b)]
    rw [Matrix.mul_apply]
    calc |∑ l : Fin n, P M i l * Rmat l j|
        ≤ ∑ l : Fin n, |P M i l * Rmat l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin n, |Rmat l j| := Finset.sum_le_sum fun l _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hPentry i l)
      _ ≤ Cbd := Finset.sum_le_sum fun l _ =>
          Finset.single_le_sum (f := fun j' => |Rmat l j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hPRm : ∀ i j, Measurable (fun z => (P (Nfun z) * Rmat) i j) := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => ((hPm i l).comp hNm).mul measurable_const
  have hint_Xsq : Integrable (fun z => frobNorm (gaussX z) ^ 2) μ := by
    simp_rw [hfrob_sq]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      simpa [gaussX, gaussE, sq] using
        (integrable_stdGauss_coord_mul (eIdx (m := m) (n := n) (N := n) i j) (eIdx i j))
  have hint_X_PR : Integrable (fun z => frobInner (gaussX z) (P (Nfun z) * Rmat)) μ := by
    simp_rw [hfrob_in]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      have hm : Measurable (fun z => gaussX z i j * (P (Nfun z) * Rmat) i j) :=
        (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j)).mul (hPRm i j)
      exact ((integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j)).norm.const_mul Cbd).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun z => by
          simp only [gaussX, gaussE, one_mul, norm_mul, Real.norm_eq_abs, mul_comm Cbd]
          exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))
  have hint_N_PR : Integrable (fun z => frobInner (N z) (P (Nfun z) * Rmat)) μ := by
    simp_rw [hfrob_in]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      have hNi : Integrable (fun z => ‖N z i j‖) μ := by
        rw [show (fun z => N z i j) = fun z => dotVec (nVec B τ i j) z from
          funext fun z => noisyGrad_eq_dot B τ z i j]
        exact (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).norm
      have hm : Measurable (fun z => N z i j * (P (Nfun z) * Rmat) i j) :=
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hNm)).mul (hPRm i j)
      exact (hNi.const_mul Cbd).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Cbd]
        exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))
  have hint_PRsq : Integrable (fun z => frobNorm (P (Nfun z) * Rmat) ^ 2) μ := by
    simp_rw [hfrob_sq]
    exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
      (integrable_const (Cbd ^ 2)).mono' ((hPRm i j).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_nonneg ((P (Nfun z) * Rmat) i j), sq_abs ((P (Nfun z) * Rmat) i j),
            hC_bd (Nfun z) i j])
  -- Pointwise expansion
  have hexp_pt : ∀ z, (1 / 2 : ℝ) * frobNorm (gaussX z - h • (P (Nfun z) * Rmat)) ^ 2 =
      (1 / 2 : ℝ) * frobNorm (gaussX z) ^ 2 -
      h * frobInner (gaussX z) (P (Nfun z) * Rmat) +
      (h ^ 2 / 2) * frobNorm (P (Nfun z) * Rmat) ^ 2 := fun z => by
    simp_rw [hfrob_sq, hfrob_in]
    have hcell : ∀ i j,
        (gaussX z i j - h * (P (Nfun z) * Rmat) i j) ^ 2 =
          gaussX z i j ^ 2 - 2 * h * (gaussX z i j * (P (Nfun z) * Rmat) i j) +
            h ^ 2 * (P (Nfun z) * Rmat) i j ^ 2 := fun _ _ => by ring
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hcell,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hX_norm : ∫ z, frobNorm (gaussX z) ^ 2 ∂μ = (m * n : ℝ) := by
    simp_rw [hfrob_sq]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      simpa [gaussX, gaussE, sq] using
        (integrable_stdGauss_coord_mul (eIdx (m := m) (n := n) (N := n) i j) (eIdx i j))]
    have hcell : ∀ i : Fin m, ∫ z, ∑ j : Fin n, gaussX z i j ^ 2 ∂μ = (n : ℝ) := fun i => by
      rw [integral_finset_sum _ fun j _ => by
        simpa [gaussX, gaussE, sq] using
          (integrable_stdGauss_coord_mul (eIdx (m := m) (n := n) (N := n) i j) (eIdx i j))]
      have h1 : ∀ j : Fin n, ∫ z, gaussX z i j ^ 2 ∂μ = 1 := fun j => by
        simpa [gaussX, gaussE, sq] using
          (integral_stdGauss_coord_mul (eIdx (m := m) (n := n) (N := n) i j) (eIdx i j))
      simp [h1]
    simp [hcell]
  -- Cross term via Householder reflection invariance (`𝔼[R_{ij} P_{ij}(N)] = 0`)
  have hcross_eq : ∫ z, frobInner (gaussX z) (P (Nfun z) * Rmat) ∂μ =
      batchSignalFactor B τ * ∫ z, frobInner (N z) (P (Nfun z) * Rmat) ∂μ := by
    have hres_zero : ∀ (i : Fin m) (j : Fin n),
        ∫ z, (gaussX z i j - batchSignalFactor B τ * N z i j) * (P (Nfun z) * Rmat) i j ∂μ = 0 := by
      intro i j
      set u := resVec B τ i j
      by_cases hu : u = 0
      · have h0 : ∀ z, gaussX z i j - batchSignalFactor B τ * N z i j = 0 := fun z => by
          rw [res_eq_dot, hu]; simp [dotVec]
        simp [h0]
      · have hmp := householder_measurePreserving_stdGauss hu
        have hemb := (MeasurableEquiv.ofInvolutive (householderVec u) (householderVec_invol hu)
          hmp.measurable).measurableEmbedding
        have hNinv : ∀ z, Nfun (householderVec u z) = Nfun z := fun z => by
          funext i' j'; change N (householderVec u z) i' j' = N z i' j'
          rw [noisyGrad_eq_dot, noisyGrad_eq_dot]
          exact householderVec_dot_orth (by rw [dotVec_comm]; exact dotVec_resVec_nVec_eq_zero hB i i' j j') z
        have hflip := hmp.integral_comp hemb
          (fun z => dotVec u z * (P (Nfun z) * Rmat) i j)
        have hpt : ∀ z, dotVec u (householderVec u z) * (P (Nfun (householderVec u z)) * Rmat) i j =
            -(dotVec u z * (P (Nfun z) * Rmat) i j) := fun z => by
          rw [householderVec_dot_self hu, hNinv z]; ring
        simp_rw [hpt, integral_neg] at hflip
        have hrew : (fun z => (gaussX z i j - batchSignalFactor B τ * N z i j) * (P (Nfun z) * Rmat) i j) =
            fun z => dotVec u z * (P (Nfun z) * Rmat) i j := funext fun z => by rw [res_eq_dot]
        rw [hrew]; linarith
    have hcell : ∀ i j,
        ∫ z, gaussX z i j * (P (Nfun z) * Rmat) i j ∂μ =
          batchSignalFactor B τ * ∫ z, N z i j * (P (Nfun z) * Rmat) i j ∂μ := fun i j => by
      have hi1 : Integrable (fun z => gaussX z i j * (P (Nfun z) * Rmat) i j) μ := by
        have hm := (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j)).mul (hPRm i j)
        exact ((integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j)).norm.const_mul Cbd).mono'
          hm.aestronglyMeasurable (ae_of_all _ fun z => by
            simp only [gaussX, gaussE, one_mul, norm_mul, Real.norm_eq_abs, mul_comm Cbd]
            exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))
      have hi2 : Integrable (fun z => batchSignalFactor B τ * N z i j * (P (Nfun z) * Rmat) i j) μ := by
        have hNi : Integrable (fun z => ‖N z i j‖) μ := by
          rw [show (fun z => N z i j) = fun z => dotVec (nVec B τ i j) z from
            funext fun z => noisyGrad_eq_dot B τ z i j]
          exact (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).norm
        have hm := (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hNm)).const_mul _).mul (hPRm i j)
        exact (hNi.const_mul (|batchSignalFactor B τ| * Cbd)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
          rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
          have := mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j)
            (mul_nonneg (abs_nonneg (batchSignalFactor B τ)) (abs_nonneg (N z i j)))
          linarith)
      have hz := hres_zero i j
      have hsub : (fun z => (gaussX z i j - batchSignalFactor B τ * N z i j) * (P (Nfun z) * Rmat) i j) =
          (fun z => gaussX z i j * (P (Nfun z) * Rmat) i j -
            batchSignalFactor B τ * N z i j * (P (Nfun z) * Rmat) i j) := funext fun _ => by ring
      rw [hsub, integral_sub hi1 hi2] at hz
      have hcm : (fun z => batchSignalFactor B τ * N z i j * (P (Nfun z) * Rmat) i j) =
          fun z => batchSignalFactor B τ * (N z i j * (P (Nfun z) * Rmat) i j) := funext fun _ => by ring
      rw [hcm, integral_const_mul] at hz
      linarith
    simp_rw [hfrob_in]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      have hm := (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j)).mul (hPRm i j)
      exact ((integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j)).norm.const_mul Cbd).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun z => by
          simp only [gaussX, gaussE, one_mul, norm_mul, Real.norm_eq_abs, mul_comm Cbd]
          exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))]
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => by
      have hNi : Integrable (fun z => ‖N z i j‖) μ := by
        rw [show (fun z => N z i j) = fun z => dotVec (nVec B τ i j) z from
          funext fun z => noisyGrad_eq_dot B τ z i j]
        exact (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).norm
      have hm := ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hNm)).mul (hPRm i j)
      exact (hNi.const_mul Cbd).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Cbd]
        exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => by
      have hm := (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := m) (n := n) (N := n) i j)).mul (hPRm i j)
      exact ((integrable_stdGauss_coord (eIdx (m := m) (n := n) (N := n) i j)).norm.const_mul Cbd).mono'
        hm.aestronglyMeasurable (ae_of_all _ fun z => by
          simp only [gaussX, gaussE, one_mul, norm_mul, Real.norm_eq_abs, mul_comm Cbd]
          exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))]
    rw [integral_finset_sum _ fun j _ => by
      have hNi : Integrable (fun z => ‖N z i j‖) μ := by
        rw [show (fun z => N z i j) = fun z => dotVec (nVec B τ i j) z from
          funext fun z => noisyGrad_eq_dot B τ z i j]
        exact (integrable_finset_sum _ fun t _ => (integrable_stdGauss_coord t).const_mul _).norm
      have hm := ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hNm)).mul (hPRm i j)
      exact (hNi.const_mul Cbd).mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm Cbd]
        exact mul_le_mul_of_nonneg_left (hC_bd (Nfun z) i j) (abs_nonneg _))]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hcell i j
  -- Rewrite both `N`-integrals to `B, τ`-independent `X`-integrals via `rotEquiv`
  have hmp := rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB
  have hemb : MeasurableEmbedding (rotEquiv (m := m) (n := n) B τ hB) :=
    (rotEquiv B τ hB).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hf_indep : ∫ z, frobInner (N z) (P (Nfun z) * Rmat) ∂μ = f_val := by
    have h := hmp.integral_comp hemb (fun z => frobInner (gaussX z) (P (Xfun z) * Rmat))
    dsimp only [f_val]
    have hrew : (fun z => frobInner (gaussX (rotEquiv B τ hB z)) (P (Xfun (rotEquiv B τ hB z)) * Rmat)) =
        fun z => frobInner (N z) (P (Nfun z) * Rmat) := funext fun z => by
      simp only [Xfun, Nfun, gaussX_rotEquiv hB]
    rwa [hrew] at h
  have hg_indep : ∫ z, frobNorm (P (Nfun z) * Rmat) ^ 2 ∂μ = g_val := by
    have h := hmp.integral_comp hemb (fun z => frobNorm (P (Xfun z) * Rmat) ^ 2)
    dsimp only [g_val]
    have hrew : (fun z => frobNorm (P (Xfun (rotEquiv B τ hB z)) * Rmat) ^ 2) =
        fun z => frobNorm (P (Nfun z) * Rmat) ^ 2 := funext fun z => by
      simp only [Xfun, Nfun, gaussX_rotEquiv hB]
    rwa [hrew] at h
  have h1_int := hint_Xsq.const_mul (1 / 2 : ℝ)
  have h2_int := hint_X_PR.const_mul h
  have h3_int := hint_PRsq.const_mul (h ^ 2 / 2)
  rw [show (fun z => (1 / 2 : ℝ) * frobNorm (gaussX z - h • (P (Nfun z) * Rmat)) ^ 2) =
      fun z => ((1 / 2 : ℝ) * frobNorm (gaussX z) ^ 2 -
        h * frobInner (gaussX z) (P (Nfun z) * Rmat)) +
        (h ^ 2 / 2) * frobNorm (P (Nfun z) * Rmat) ^ 2 from funext hexp_pt]
  rw [integral_add (h1_int.sub h2_int) h3_int, integral_sub h1_int h2_int,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hX_norm, hcross_eq, hf_indep, hg_indep]
  unfold oneStepRisk; ring

/-! ### 4. A.S. Full Rank (`m ≤ n` / `m ≥ n`) & A.S. Eigenspace Mixing (`1 ≤ m < n`) -/

/-- Orthogonal right-multiplication `(X, Z) ↦ (X * Q, Z)` on `Fin (m * n + m * n) → ℝ`. -/
noncomputable def orthRightEquiv {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    (Fin (m * n + m * n) → ℝ) ≃ₗ[ℝ] (Fin (m * n + m * n) → ℝ) where
  toFun z t :=
    if h : t.val < m * n then
      let i : Fin m := ⟨t.val / n, by
        have hn : 0 < n := by by_contra h0; push_neg at h0; interval_cases n; simp at h
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      let j : Fin n := ⟨t.val % n, Nat.mod_lt _ (by
        by_contra h0; push_neg at h0; interval_cases n; simp at h)⟩
      ∑ l : Fin n, z (eIdx (N := n) i l) * Q l j
    else z t
  invFun z t :=
    if h : t.val < m * n then
      let i : Fin m := ⟨t.val / n, by
        have hn : 0 < n := by by_contra h0; push_neg at h0; interval_cases n; simp at h
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
      let j : Fin n := ⟨t.val % n, Nat.mod_lt _ (by
        by_contra h0; push_neg at h0; interval_cases n; simp at h)⟩
      ∑ l : Fin n, z (eIdx (N := n) i l) * Qᵀ l j
    else z t
  map_add' x y := by
    funext t; split_ifs
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    · rfl
  map_smul' r x := by
    funext t; split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]
    · rfl
  left_inv z := by
    funext t; by_cases h : t.val < m * n
    · have hn : 0 < n := by by_contra h0; push_neg at h0; interval_cases n; simp at h
      simp only [h, dite_true]
      have hsub : ∀ l : Fin n,
          (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val < m * n :=
        fun l => by dsimp only [eIdx]; nlinarith [Nat.div_lt_of_lt_mul (by linarith : t.val < m * n), l.isLt]
      have hrow : ∀ l : Fin n, (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val / n = t.val / n :=
        fun l => by dsimp only [eIdx]; rw [Nat.mul_add_div hn, Nat.div_eq_of_lt l.isLt, add_zero]
      have hcol : ∀ l : Fin n, (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val % n = l.val :=
        fun l => by dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
      calc ∑ l : Fin n, (if hl : (eIdx (N := n) ⟨t.val / n, _⟩ l).val < m * n then
              ∑ r : Fin n, z (eIdx (N := n) ⟨(eIdx (N := n) ⟨t.val / n, _⟩ l).val / n, _⟩ r) *
                Q r ⟨(eIdx (N := n) ⟨t.val / n, _⟩ l).val % n, _⟩
            else _) * Qᵀ l ⟨t.val % n, _⟩
          = ∑ l : Fin n, (∑ r : Fin n, z (eIdx (N := n) ⟨t.val / n, _⟩ r) * Q r l) * Qᵀ l ⟨t.val % n, _⟩ := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [hsub l, dite_true, hrow l, hcol l]
        _ = ∑ r : Fin n, z (eIdx (N := n) ⟨t.val / n, _⟩ r) * (Q * Qᵀ) r ⟨t.val % n, _⟩ := by
              simp_rw [Finset.sum_mul, mul_assoc, Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_comm
        _ = z (eIdx (N := n) ⟨t.val / n, _⟩ ⟨t.val % n, _⟩) := by
              rw [hQ1]; simp [Matrix.one_apply]
        _ = z t := by
              congr 1; exact Fin.ext (by dsimp only [eIdx]; exact Nat.div_add_mod t.val n)
    · simp [h]
  right_inv z := by
    funext t; by_cases h : t.val < m * n
    · have hn : 0 < n := by by_contra h0; push_neg at h0; interval_cases n; simp at h
      simp only [h, dite_true]
      have hsub : ∀ l : Fin n,
          (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val < m * n :=
        fun l => by dsimp only [eIdx]; nlinarith [Nat.div_lt_of_lt_mul (by linarith : t.val < m * n), l.isLt]
      have hrow : ∀ l : Fin n, (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val / n = t.val / n :=
        fun l => by dsimp only [eIdx]; rw [Nat.mul_add_div hn, Nat.div_eq_of_lt l.isLt, add_zero]
      have hcol : ∀ l : Fin n, (eIdx (m := m) (n := n) (N := n) ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩ l).val % n = l.val :=
        fun l => by dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
      calc ∑ l : Fin n, (if hl : (eIdx (N := n) ⟨t.val / n, _⟩ l).val < m * n then
              ∑ r : Fin n, z (eIdx (N := n) ⟨(eIdx (N := n) ⟨t.val / n, _⟩ l).val / n, _⟩ r) *
                Qᵀ r ⟨(eIdx (N := n) ⟨t.val / n, _⟩ l).val % n, _⟩
            else _) * Q l ⟨t.val % n, _⟩
          = ∑ l : Fin n, (∑ r : Fin n, z (eIdx (N := n) ⟨t.val / n, _⟩ r) * Qᵀ r l) * Q l ⟨t.val % n, _⟩ := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp only [hsub l, dite_true, hrow l, hcol l]
        _ = ∑ r : Fin n, z (eIdx (N := n) ⟨t.val / n, _⟩ r) * (Qᵀ * Q) r ⟨t.val % n, _⟩ := by
              simp_rw [Finset.sum_mul, mul_assoc, Matrix.mul_apply, Finset.mul_sum]
              exact Finset.sum_comm
        _ = z (eIdx (N := n) ⟨t.val / n, _⟩ ⟨t.val % n, _⟩) := by
              rw [hQ2]; simp [Matrix.one_apply]
        _ = z t := by
              congr 1; exact Fin.ext (by dsimp only [eIdx]; exact Nat.div_add_mod t.val n)
    · simp [h]

lemma gaussX_orthRightEquiv {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (z : Fin (m * n + m * n) → ℝ) :
    gaussX (orthRightEquiv Q hQ1 hQ2 z) = gaussX z * Q := by
  ext i j
  by_cases hn : n = 0
  · subst hn; exact j.elim0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  have hlt : (eIdx (m := m) (n := n) (N := n) i j).val < m * n := by
    dsimp only [eIdx]; nlinarith [i.isLt, j.isLt]
  have hrow : (eIdx (m := m) (n := n) (N := n) i j).val / n = i.val := by
    dsimp only [eIdx]; rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hcol : (eIdx (m := m) (n := n) (N := n) i j).val % n = j.val := by
    dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  change 1 * orthRightEquiv Q hQ1 hQ2 z (eIdx (N := n) i j) =
    ∑ l : Fin n, (1 * z (eIdx (N := n) i l)) * Q l j
  simp only [orthRightEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    hlt, dite_true, hrow, hcol, one_mul]

lemma orthRightEquiv_measurePreserving {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) :
    MeasurePreserving (orthRightEquiv (m := m) Q hQ1 hQ2)
      (stdGaussMeasure (m * n + m * n)) (stdGaussMeasure (m * n + m * n)) := by
  refine orthEquiv_measurePreserving_stdGauss _ fun z => ?_
  unfold sqNormVec
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  have hright : ∑ t : Fin (m * n),
      (orthRightEquiv Q hQ1 hQ2 z (Fin.natAdd (m * n) t)) ^ 2 =
      ∑ t : Fin (m * n), z (Fin.natAdd (m * n) t) ^ 2 :=
    Finset.sum_congr rfl fun t _ => by
      have hnot : ¬ (Fin.natAdd (m * n) t).val < m * n := by simp [Fin.natAdd]
      simp [orthRightEquiv, hnot]
  rw [hright]; congr 1
  have hsum_mat : ∀ w : Fin (m * n + m * n) → ℝ,
      ∑ t : Fin (m * n), w (Fin.castAdd (m * n) t) ^ 2 =
        Matrix.trace ((gaussX w)ᵀ * gaussX w) := fun w => by
    have htr : Matrix.trace ((gaussX w)ᵀ * gaussX w) =
        ∑ i : Fin m, ∑ j : Fin n, w (eIdx (N := n) i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        gaussX, gaussE, one_mul, sq]
      exact Finset.sum_comm
    rw [htr]
    by_cases hn : n = 0
    · subst hn; simp
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    symm
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ => ⟨p.1.val * n + p.2.val, by nlinarith [p.1.isLt, p.2.isLt]⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ _ p₂ _ heq
      have hv := congrArg Fin.val heq
      have hd1 : (p₁.1.val * n + p₁.2.val) / n = p₁.1.val := by
        rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p₁.2.isLt, add_zero]
      have hd2 : (p₂.1.val * n + p₂.2.val) / n = p₂.1.val := by
        rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt p₂.2.isLt, add_zero]
      have hm1 : (p₁.1.val * n + p₁.2.val) % n = p₁.2.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p₁.2.isLt]
      have hm2 : (p₂.1.val * n + p₂.2.val) % n = p₂.2.val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p₂.2.isLt]
      exact Prod.ext (Fin.ext (by rw [← hd1, hv, hd2])) (Fin.ext (by rw [← hm1, hv, hm2]))
    · intro t _
      exact ⟨(⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith [t.isLt])⟩,
              ⟨t.val % n, Nat.mod_lt _ hn_pos⟩),
        Finset.mem_univ _, Fin.ext (Nat.div_add_mod t.val n)⟩
    · intro p _; rfl
  rw [hsum_mat, hsum_mat, gaussX_orthRightEquiv]
  calc Matrix.trace ((gaussX z * Q)ᵀ * (gaussX z * Q))
      = Matrix.trace (Qᵀ * ((gaussX z)ᵀ * gaussX z) * Q) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Matrix.trace (((gaussX z)ᵀ * gaussX z) * (Q * Qᵀ)) := by
          rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = Matrix.trace ((gaussX z)ᵀ * gaussX z) := by rw [hQ1, Matrix.mul_one]

/-- **M37-R Theorem 3a (`noisyGrad_as_full_row_rank`)**:
For ANY `m ≤ n`, `B > 0`, `τ ∈ ℝ`, orthogonal `Q`, positive eigenvalues `c > 0`, and `a ∈ ℝ`,
the scaled matrix `A(a, z) = noisyGrad B τ z * Q diag(c^{1/2-a}) Qᵀ` has **full row rank `m`
almost surely** (`IsUnit (A * Aᵀ).det`)! -/
theorem noisyGrad_as_full_row_rank {m n : ℕ} (hmn : m ≤ n) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (A * Aᵀ).det := by
  let μ := stdGaussMeasure (m * n + m * n)
  let d : Fin n → ℝ := fun j => c j ^ (1 / 2 - a)
  have hd_pos : ∀ j, 0 < d j := fun j => Real.rpow_pos_of_pos (hc j) _
  let Mpoly : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (m * n + m * n)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (eIdx (N := n) i j) * MvPolynomial.C (d j)
  let p : MvPolynomial (Fin (m * n + m * n)) ℝ := (Mpoly * Mpolyᵀ).det
  have hp_eval : ∀ z : Fin (m * n + m * n) → ℝ,
      MvPolynomial.eval z p =
        ((gaussX z * Matrix.diagonal d) * (gaussX z * Matrix.diagonal d)ᵀ).det := fun z => by
    dsimp only [p]
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Mpoly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.mul_diagonal, gaussX, gaussE, one_mul]
  have hp_ne : p ≠ 0 := by
    intro h0
    let z₀ : Fin (m * n + m * n) → ℝ := fun t =>
      if h : t.val < m * n then
        if t.val / n = t.val % n then 1 else 0
      else 0
    have hzero := congrArg (MvPolynomial.eval z₀) h0
    rw [map_zero, hp_eval] at hzero
    have hdiag : (gaussX z₀ * Matrix.diagonal d) * (gaussX z₀ * Matrix.diagonal d)ᵀ =
        Matrix.diagonal (fun i : Fin m => d ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ ^ 2) := by
      ext i j
      by_cases hn : n = 0
      · subst hn; have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn; subst hm0; exact i.elim0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hX0 : ∀ (r : Fin m) (l : Fin n), gaussX z₀ r l = if r.val = l.val then 1 else 0 := fun r l => by
        have hlt : (eIdx (m := m) (n := n) (N := n) r l).val < m * n := by
          dsimp only [eIdx]; nlinarith [r.isLt, l.isLt]
        have hr : (eIdx (m := m) (n := n) (N := n) r l).val / n = r.val := by
          dsimp only [eIdx]; rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt l.isLt, add_zero]
        have hl : (eIdx (m := m) (n := n) (N := n) r l).val % n = l.val := by
          dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
        simp [gaussX, gaussE, z₀, hlt, hr, hl]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, Matrix.mul_diagonal, hX0]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩]
        · simp [sq]
        · intro l _ hlne
          have : i.val ≠ l.val := fun h => hlne (Fin.ext h.symm)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Matrix.diagonal_apply_ne _ hij]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases h1 : i.val = l.val
        · have h2 : j.val ≠ l.val := fun h => hij (Fin.ext (h1.trans h.symm))
          simp [h1, h2]
        · simp [h1]
    rw [hdiag, Matrix.det_diagonal] at hzero
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero 2 (hd_pos _).ne') hzero
  have hnull := stdGaussMeasure_mvPoly_zero_null p hp_ne
  have hm_rot := rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB
  have hm_Q := orthRightEquiv_measurePreserving (m := m) Q hQ1 hQ2
  have hcomp_mp : MeasurePreserving (orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) μ μ :=
    hm_Q.comp hm_rot
  have hae_base : ∀ᵐ z ∂μ, MvPolynomial.eval z p ≠ 0 :=
    ae_iff.mpr (by simpa using hnull)
  have hae_pull : ∀ᵐ z ∂μ,
      MvPolynomial.eval ((orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) z) p ≠ 0 :=
    hcomp_mp.quasiMeasurePreserving.ae hae_base
  filter_upwards [hae_pull] with z hz
  rw [hp_eval] at hz
  have hU_eq : gaussX (orthRightEquiv Q hQ1 hQ2 (rotEquiv B τ hB z)) = noisyGrad B τ z * Q := by
    rw [gaussX_orthRightEquiv, gaussX_rotEquiv]
  change IsUnit ((noisyGrad B τ z * orthDiag Q d) * (noisyGrad B τ z * orthDiag Q d)ᵀ).det
  have hmat_eq : (noisyGrad B τ z * orthDiag Q d) * (noisyGrad B τ z * orthDiag Q d)ᵀ =
      (noisyGrad B τ z * Q * Matrix.diagonal d) * (noisyGrad B τ z * Q * Matrix.diagonal d)ᵀ := by
    unfold orthDiag
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    congr 1; congr 1
    rw [← Matrix.mul_assoc Qᵀ Q, hQ2, Matrix.one_mul]
  rw [hmat_eq, ← hU_eq]
  exact isUnit_iff_ne_zero.mpr hz

/-- **M37-R Theorem 3b (`noisyGrad_as_full_col_rank`)**:
For ANY `m ≥ n`, `B > 0`, `τ ∈ ℝ`, orthogonal `Q`, positive eigenvalues `c > 0`, and `a ∈ ℝ`,
the scaled matrix `A(a, z) = noisyGrad B τ z * orthDiag Q (c^{1/2-a})` has **full column rank `n`
almost surely**, so `Π_a = I_n` and `tr(C^{1-2b} Π_a) = ∑ c_j^{1-2b}` is constant a.s.! -/
theorem noisyGrad_as_full_col_rank {m n : ℕ} (hnm : n ≤ m) {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (Aᵀ * A).det := by
  let μ := stdGaussMeasure (m * n + m * n)
  let d : Fin n → ℝ := fun j => c j ^ (1 / 2 - a)
  have hd_pos : ∀ j, 0 < d j := fun j => Real.rpow_pos_of_pos (hc j) _
  let Mpoly : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (m * n + m * n)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (eIdx (N := n) i j) * MvPolynomial.C (d j)
  let p : MvPolynomial (Fin (m * n + m * n)) ℝ := (Mpolyᵀ * Mpoly).det
  have hp_eval : ∀ z : Fin (m * n + m * n) → ℝ,
      MvPolynomial.eval z p =
        ((gaussX z * Matrix.diagonal d)ᵀ * (gaussX z * Matrix.diagonal d)).det := fun z => by
    dsimp only [p]
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Mpoly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.mul_diagonal, gaussX, gaussE, one_mul]
  have hp_ne : p ≠ 0 := by
    intro h0
    let z₀ : Fin (m * n + m * n) → ℝ := fun t =>
      if h : t.val < m * n then
        if t.val / n = t.val % n then 1 else 0
      else 0
    have hzero := congrArg (MvPolynomial.eval z₀) h0
    rw [map_zero, hp_eval] at hzero
    have hdiag : (gaussX z₀ * Matrix.diagonal d)ᵀ * (gaussX z₀ * Matrix.diagonal d) =
        Matrix.diagonal (fun j : Fin n => d j ^ 2) := by
      ext i j
      by_cases hn : n = 0
      · subst hn; exact i.elim0
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hX0 : ∀ (r : Fin m) (l : Fin n), gaussX z₀ r l = if r.val = l.val then 1 else 0 := fun r l => by
        have hlt : (eIdx (m := m) (n := n) (N := n) r l).val < m * n := by
          dsimp only [eIdx]; nlinarith [r.isLt, l.isLt]
        have hr : (eIdx (m := m) (n := n) (N := n) r l).val / n = r.val := by
          dsimp only [eIdx]; rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt l.isLt, add_zero]
        have hl : (eIdx (m := m) (n := n) (N := n) r l).val % n = l.val := by
          dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
        simp [gaussX, gaussE, z₀, hlt, hr, hl]
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, Matrix.mul_diagonal, hX0]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Finset.sum_eq_single ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩]
        · simp [sq]
        · intro r _ hrne
          have : r.val ≠ i.val := fun h => hrne (Fin.ext h)
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Matrix.diagonal_apply_ne _ hij]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases h1 : r.val = i.val
        · have h2 : r.val ≠ j.val := fun h => hij (Fin.ext (h1.symm.trans h))
          simp [h1, h2]
        · simp [h1]
    rw [hdiag, Matrix.det_diagonal] at hzero
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero 2 (hd_pos j).ne') hzero
  have hnull := stdGaussMeasure_mvPoly_zero_null p hp_ne
  have hcomp_mp : MeasurePreserving (orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) μ μ :=
    (orthRightEquiv_measurePreserving (m := m) Q hQ1 hQ2).comp
      (rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB)
  have hae_pull : ∀ᵐ z ∂μ,
      MvPolynomial.eval ((orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) z) p ≠ 0 :=
    hcomp_mp.quasiMeasurePreserving.ae (ae_iff.mpr (by simpa using hnull))
  filter_upwards [hae_pull] with z hz
  rw [hp_eval] at hz
  have hU_eq : gaussX (orthRightEquiv Q hQ1 hQ2 (rotEquiv B τ hB z)) = noisyGrad B τ z * Q := by
    rw [gaussX_orthRightEquiv, gaussX_rotEquiv]
  change IsUnit ((noisyGrad B τ z * orthDiag Q d)ᵀ * (noisyGrad B τ z * orthDiag Q d)).det
  have hdet_eq : ((noisyGrad B τ z * orthDiag Q d)ᵀ * (noisyGrad B τ z * orthDiag Q d)).det =
      ((noisyGrad B τ z * Q * Matrix.diagonal d)ᵀ * (noisyGrad B τ z * Q * Matrix.diagonal d)).det := by
    have hsim : (noisyGrad B τ z * orthDiag Q d)ᵀ * (noisyGrad B τ z * orthDiag Q d) =
        Q * ((noisyGrad B τ z * Q * Matrix.diagonal d)ᵀ * (noisyGrad B τ z * Q * Matrix.diagonal d)) * Qᵀ := by
      unfold orthDiag
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
        Matrix.mul_assoc]
      congr 1; rw [← Matrix.mul_assoc Q Qᵀ, hQ1, Matrix.one_mul]
    rw [hsim, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hdetQ : Q.det * Q.det = 1 := by
      have h := congrArg Matrix.det hQ1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h; exact h
    linear_combination ((noisyGrad B τ z * Q * Matrix.diagonal d)ᵀ * (noisyGrad B τ z * Q * Matrix.diagonal d)).det * hdetQ
  rw [hdet_eq, ← hU_eq]
  exact isUnit_iff_ne_zero.mpr hz

/-- **M37-R Theorem 3c (`wide_noisyGrad_as_eigenspace_mixing`)**:
For **EVERY** wide shape `1 ≤ m < n`, **EVERY** `B > 0`, `τ ∈ ℝ`, `a ∈ ℝ`, orthogonal `Q`,
positive eigenvalues `c > 0`, and **EVERY** distinct pair `c i₀ ≠ c j₀`:
the random row-space projector `Π_a(z) = A(a, z)ᵀ (A(a, z) A(a, z)ᵀ)⁻¹ A(a, z)` satisfies
**`(Qᵀ * Π_a(z) * Q) i₀ j₀ ≠ 0` almost surely** under `stdGaussMeasure`! -/
theorem wide_noisyGrad_as_eigenspace_mixing {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    {B τ a : ℝ} (hB : 0 < B)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ j, 0 < c j)
    {i₀ j₀ : Fin n} (hne : i₀ ≠ j₀) :
    ∀ᵐ z ∂(stdGaussMeasure (m * n + m * n)),
      let A := noisyGrad B τ z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      let Proj := Aᵀ * (A * Aᵀ)⁻¹ * A
      IsUnit (A * Aᵀ).det ∧ (Qᵀ * Proj * Q) i₀ j₀ ≠ 0 := by
  let μ := stdGaussMeasure (m * n + m * n)
  let d : Fin n → ℝ := fun j => c j ^ (1 / 2 - a)
  have hd_pos : ∀ j, 0 < d j := fun j => Real.rpow_pos_of_pos (hc j) _
  let Mpoly : Matrix (Fin m) (Fin n) (MvPolynomial (Fin (m * n + m * n)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (eIdx (N := n) i j) * MvPolynomial.C (d j)
  let Gpoly := Mpoly * Mpolyᵀ
  let p_det : MvPolynomial (Fin (m * n + m * n)) ℝ := Gpoly.det
  let p_mix : MvPolynomial (Fin (m * n + m * n)) ℝ :=
    ∑ r : Fin m, ∑ s : Fin m, Mpoly r i₀ * Gpoly.adjugate r s * Mpoly s j₀
  have hp_det_eval : ∀ z, MvPolynomial.eval z p_det =
      ((gaussX z * Matrix.diagonal d) * (gaussX z * Matrix.diagonal d)ᵀ).det := fun z => by
    dsimp only [p_det, Gpoly]; rw [RingHom.map_det]
    congr 1; ext r s
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Mpoly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.mul_diagonal, gaussX, gaussE, one_mul]
  have hp_mix_eval : ∀ z, MvPolynomial.eval z p_mix =
      let M := gaussX z * Matrix.diagonal d
      ∑ r : Fin m, ∑ s : Fin m, M r i₀ * (M * Mᵀ).adjugate r s * M s j₀ := fun z => by
    dsimp only [p_mix]
    have hG_map : (MvPolynomial.eval z).mapMatrix Gpoly =
        (gaussX z * Matrix.diagonal d) * (gaussX z * Matrix.diagonal d)ᵀ := by
      ext r s
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Gpoly, Matrix.mul_apply,
        Matrix.transpose_apply, Mpoly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_X,
        MvPolynomial.eval_C, Matrix.mul_diagonal, gaussX, gaussE, one_mul]
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have hMr : MvPolynomial.eval z (Mpoly r i₀) = (gaussX z * Matrix.diagonal d) r i₀ := by
      simp [Mpoly, Matrix.mul_diagonal, gaussX, gaussE]
    have hMs : MvPolynomial.eval z (Mpoly s j₀) = (gaussX z * Matrix.diagonal d) s j₀ := by
      simp [Mpoly, Matrix.mul_diagonal, gaussX, gaussE]
    have hadj : MvPolynomial.eval z (Gpoly.adjugate r s) =
        ((gaussX z * Matrix.diagonal d) * (gaussX z * Matrix.diagonal d)ᵀ).adjugate r s := by
      rw [← hG_map, RingHom.map_adjugate]; rfl
    rw [hMr, hMs, hadj]
  -- Construct concrete witness `z₀` where row `0` = `e_{i₀} + e_{j₀}` and rows `1..m-1` use distinct indices ∉ `{i₀, j₀}`
  have hp_mix_ne : p_mix ≠ 0 := by
    intro h0
    let S_rest : Finset (Fin n) := (Finset.univ.erase i₀).erase j₀
    have hcard : m - 1 ≤ S_rest.card := by
      have h1 : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hc1 : S_rest.card = n - 2 := by
        dsimp only [S_rest]; rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]; omega
      omega
    obtain ⟨T_sub, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
    let equivT : Fin (m - 1) ≃ T_sub := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    let rowIdx : Fin m → Fin n → ℝ := fun r l =>
      if r.val = 0 then (if l = i₀ ∨ l = j₀ then 1 else 0)
      else if l = (equivT ⟨r.val - 1, by omega⟩).val then 1 else 0
    let z₀ : Fin (m * n + m * n) → ℝ := fun t =>
      if h : t.val < m * n then
        rowIdx ⟨t.val / n, Nat.div_lt_of_lt_mul (by linarith [show 0 < n by omega])⟩
               ⟨t.val % n, Nat.mod_lt _ (by omega)⟩
      else 0
    have hn_pos : 0 < n := by omega
    have hX0 : ∀ r l, gaussX z₀ r l = rowIdx r l := fun r l => by
      have hlt : (eIdx (m := m) (n := n) (N := n) r l).val < m * n := by
        dsimp only [eIdx]; nlinarith [r.isLt, l.isLt]
      have hr : (eIdx (m := m) (n := n) (N := n) r l).val / n = r.val := by
        dsimp only [eIdx]; rw [Nat.mul_add_div hn_pos, Nat.div_eq_of_lt l.isLt, add_zero]
      have hl : (eIdx (m := m) (n := n) (N := n) r l).val % n = l.val := by
        dsimp only [eIdx]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
      simp [gaussX, gaussE, z₀, hlt, hr, hl]
    let gdiag : Fin m → ℝ := fun r =>
      if r.val = 0 then d i₀ ^ 2 + d j₀ ^ 2
      else d (equivT ⟨r.val - 1, by omega⟩).val ^ 2
    have hG_diag : (gaussX z₀ * Matrix.diagonal d) * (gaussX z₀ * Matrix.diagonal d)ᵀ =
        Matrix.diagonal gdiag := by
      ext r s
      rw [Matrix.mul_apply]
      simp_rw [Matrix.transpose_apply, Matrix.mul_diagonal, hX0]
      by_cases hrs : r = s
      · subst hrs
        rw [Matrix.diagonal_apply_eq]
        dsimp only [gdiag, rowIdx]
        by_cases hr0 : r.val = 0
        · simp only [hr0, ite_true]
          have hsum2 : ∑ l : Fin n,
              (if l = i₀ ∨ l = j₀ then (1 : ℝ) else 0) * d l *
                ((if l = i₀ ∨ l = j₀ then (1 : ℝ) else 0) * d l) =
              ∑ l ∈ ({i₀, j₀} : Finset (Fin n)), d l ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ {i₀, j₀})]
            · refine Finset.sum_congr rfl fun l hl => ?_
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              simp [hl, sq]
            · intro l _ hl
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl
              simp [hl]
          rw [hsum2, Finset.sum_pair hne]
        · simp only [hr0, ite_false]
          rw [Finset.sum_eq_single (equivT ⟨r.val - 1, by omega⟩).val]
          · simp [sq]
          · intro l _ hlne; simp [hlne]
          · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Matrix.diagonal_apply_ne _ hrs]
        refine Finset.sum_eq_zero fun l _ => ?_
        dsimp only [rowIdx]
        by_cases hr0 : r.val = 0
        · have hs0 : s.val ≠ 0 := fun h => hrs (Fin.ext (hr0.trans h.symm))
          simp only [hr0, ite_true, hs0, ite_false]
          by_cases hls : l = (equivT ⟨s.val - 1, by omega⟩).val
          · have hmem : l ∈ S_rest := hls ▸ hT_sub (equivT ⟨s.val - 1, by omega⟩).property
            have hni : l ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
            have hnj : l ≠ j₀ := (Finset.mem_erase.mp hmem).1
            simp [hni, hnj]
          · simp [hls]
        · by_cases hs0 : s.val = 0
          · simp only [hr0, ite_false, hs0, ite_true]
            by_cases hlr : l = (equivT ⟨r.val - 1, by omega⟩).val
            · have hmem : l ∈ S_rest := hlr ▸ hT_sub (equivT ⟨r.val - 1, by omega⟩).property
              have hni : l ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
              have hnj : l ≠ j₀ := (Finset.mem_erase.mp hmem).1
              simp [hni, hnj]
            · simp [hlr]
          · simp only [hr0, hs0, ite_false]
            have hne_val : (equivT ⟨r.val - 1, by omega⟩).val ≠ (equivT ⟨s.val - 1, by omega⟩).val := by
              intro heq
              have := equivT.injective (Subtype.ext heq)
              have hv := congrArg Fin.val this
              dsimp only at hv
              exact hrs (Fin.ext (by omega))
            by_cases hlr : l = (equivT ⟨r.val - 1, by omega⟩).val
            · have hls : l ≠ (equivT ⟨s.val - 1, by omega⟩).val := hlr ▸ hne_val
              simp [hlr, hls]
            · simp [hlr]
    have hgdiag_pos : ∀ r : Fin m, 0 < gdiag r := fun r => by
      dsimp only [gdiag]; split_ifs
      · positivity
      · exact sq_pos_of_pos (hd_pos _)
    have hzero := congrArg (MvPolynomial.eval z₀) h0
    rw [map_zero, hp_mix_eval] at hzero
    dsimp only at hzero
    rw [hG_diag] at hzero
    let r0 : Fin m := ⟨0, hm⟩
    have hi₀_only : ∀ r : Fin m, (gaussX z₀ * Matrix.diagonal d) r i₀ = if r = r0 then d i₀ else 0 := fun r => by
      rw [Matrix.mul_diagonal, hX0]; dsimp only [rowIdx]
      by_cases hr0 : r.val = 0
      · have hreq : r = r0 := Fin.ext hr0; simp [hreq, hr0]
      · have hne0 : r ≠ r0 := fun h => hr0 (congrArg Fin.val h)
        have hmem : (equivT ⟨r.val - 1, by omega⟩).val ∈ S_rest := hT_sub (equivT _).property
        have hni : i₀ ≠ (equivT ⟨r.val - 1, by omega⟩).val :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1.symm
        simp [hr0, hne0, hni]
    have hj₀_only : ∀ s : Fin m, (gaussX z₀ * Matrix.diagonal d) s j₀ = if s = r0 then d j₀ else 0 := fun s => by
      rw [Matrix.mul_diagonal, hX0]; dsimp only [rowIdx]
      by_cases hs0 : s.val = 0
      · have hseq : s = r0 := Fin.ext hs0; simp [hseq, hs0]
      · have hne0 : s ≠ r0 := fun h => hs0 (congrArg Fin.val h)
        have hmem : (equivT ⟨s.val - 1, by omega⟩).val ∈ S_rest := hT_sub (equivT _).property
        have hnj : j₀ ≠ (equivT ⟨s.val - 1, by omega⟩).val := (Finset.mem_erase.mp hmem).1.symm
        simp [hs0, hne0, hnj]
    simp_rw [hi₀_only, hj₀_only] at hzero
    rw [Finset.sum_eq_single r0] at hzero
    · rw [Finset.sum_eq_single r0] at hzero
      · simp only [ite_true] at hzero
        have hadj_pos : 0 < (Matrix.diagonal gdiag).adjugate r0 r0 := by
          have hmul := congrArg (fun X : Matrix (Fin m) (Fin m) ℝ => X r0 r0)
            (Matrix.mul_adjugate (Matrix.diagonal gdiag))
          simp only [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one, Matrix.det_diagonal] at hmul
          have hdet_pos : 0 < ∏ r : Fin m, gdiag r := Finset.prod_pos fun r _ => hgdiag_pos r
          nlinarith [hgdiag_pos r0]
        nlinarith [hd_pos i₀, hd_pos j₀, hadj_pos]
      · intro s _ hsne; simp [hsne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro r _ hrne; simp [hrne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hae_det := noisyGrad_as_full_row_rank (a := a) hmn.le hB Q c hQ1 hQ2 hc
  have hcomp_mp : MeasurePreserving (orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) μ μ :=
    (orthRightEquiv_measurePreserving (m := m) Q hQ1 hQ2).comp
      (rotEquiv_measurePreserving (m := m) (n := n) (τ := τ) hB)
  have hae_mix : ∀ᵐ z ∂μ,
      MvPolynomial.eval ((orthRightEquiv (m := m) Q hQ1 hQ2 ∘ rotEquiv B τ hB) z) p_mix ≠ 0 :=
    hcomp_mp.quasiMeasurePreserving.ae (ae_iff.mpr (by simpa using stdGaussMeasure_mvPoly_zero_null p_mix hp_mix_ne))
  filter_upwards [hae_det, hae_mix] with z hdet hmix
  refine ⟨hdet, ?_⟩
  rw [hp_mix_eval] at hmix
  dsimp only at hmix
  have hU_eq : gaussX (orthRightEquiv Q hQ1 hQ2 (rotEquiv B τ hB z)) = noisyGrad B τ z * Q := by
    rw [gaussX_orthRightEquiv, gaussX_rotEquiv]
  rw [hU_eq] at hmix
  set M := noisyGrad B τ z * Q * Matrix.diagonal d
  set A := noisyGrad B τ z * orthDiag Q d
  have hG_eq : A * Aᵀ = M * Mᵀ := by
    dsimp only [A, M, orthDiag]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    congr 1; congr 1; rw [← Matrix.mul_assoc Qᵀ Q, hQ2, Matrix.one_mul]
  have hQA_eq : Qᵀ * (Aᵀ * (A * Aᵀ)⁻¹ * A) * Q = Mᵀ * (M * Mᵀ)⁻¹ * M := by
    rw [hG_eq]
    have hAQ : A * Q = M := by
      dsimp only [A, M, orthDiag]
      simp only [Matrix.mul_assoc]; rw [hQ2, Matrix.mul_one]
    have hQAT : Qᵀ * Aᵀ = Mᵀ := by
      have := congrArg Matrix.transpose hAQ
      simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using this
    calc Qᵀ * (Aᵀ * (A * Aᵀ)⁻¹ * A) * Q
        = (Qᵀ * Aᵀ) * (M * Mᵀ)⁻¹ * (A * Q) := by
            rw [← hG_eq]; simp only [Matrix.mul_assoc]
      _ = Mᵀ * (M * Mᵀ)⁻¹ * M := by rw [hQAT, hAQ]
  rw [hQA_eq]
  rw [Matrix.inv_def, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have hdet_ne : (M * Mᵀ).det ≠ 0 := by rw [← hG_eq]; exact hdet.ne_zero
  have hsum_eq : (Mᵀ * (M * Mᵀ).adjugate * M) i₀ j₀ =
      ∑ r : Fin m, ∑ s : Fin m, M r i₀ * (M * Mᵀ).adjugate r s * M s j₀ := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum_eq]
  exact mul_ne_zero (inv_ne_zero hdet_ne) hmix

/-! ### 5. End-to-End `1 × 2` Wide-Matrix Gaussian Law Witness (`M37-R` Complete!) -/

/-- **M37-R Witness (`gaussian_wide_1x2_end_to_end_witness`)**:
Full end-to-end instantiation on `stdGaussMeasure 4` (`m = 1, n = 2, C = diag(4, 1), b = 0, τ = 1`):
1. Exact posterior `μ[X_{0j} | σ(N)] =ᵐ α(B, 1) N_{0j}` for every `B > 0`;
2. Exact expected post-step risk equals `M37.oneStepRisk 2 B 1 h f g a` with **`B`-independent**
   `f, g` for EVERY `B > 0, h ∈ ℝ, a ∈ ℝ`;
3. A.s. full row rank AND a.s. eigenspace mixing `(Π_a)_{0, 1} ≠ 0` for every `a ∈ ℝ`;
4. Exact dominated-convergence derivative `g'(0) < 0` (via `M37.wide_projector_curvature_cost_hasDerivAt`
   and `M37.wide_projector_curvature_cost_deriv_uniform_bound`!) and exact batch-size no-go
   (`M37.lr_optimized_batch_size_nogo`) for every `B₁, B₂ > 0`! -/
theorem gaussian_wide_1x2_end_to_end_witness :
    let μ := stdGaussMeasure (1 * 2 + 1 * 2)
    let c : Fin 2 → ℝ := ![4, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let P_a : ℝ → (Fin 1 → Fin 2 → ℝ) → Matrix (Fin 1) (Fin 2) ℝ := fun a M =>
      let a₀ := M 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      let a₁ := M 0 1
      let nm := Real.sqrt (a₀ ^ 2 + a₁ ^ 2)
      Matrix.of fun _ j => if j = 0 then a₀ / nm else a₁ / nm
    let f_indep : ℝ → ℝ := fun a => ∫ z, frobInner (gaussX z) (P_a a (fun i j => gaussX z i j) * Rmat) ∂μ
    let g_indep : ℝ → ℝ := fun a => ∫ z, frobNorm (P_a a (fun i j => gaussX z i j) * Rmat) ^ 2 ∂μ
    (∀ B > 0, ∀ j : Fin 2,
      μ[fun z => gaussX z 0 j | matComap (noisyGrad (m := 1) (n := 2) B 1)] =ᵐ[μ]
        fun z => batchSignalFactor B 1 * noisyGrad B 1 z 0 j) ∧
    (∀ B > 0, ∀ h a : ℝ,
      ∫ z, (1 / 2 : ℝ) * frobNorm
        (gaussX z - h • (P_a a (fun i j => noisyGrad (m := 1) (n := 2) B 1 z i j) * Rmat)) ^ 2 ∂μ =
        oneStepRisk 2 B 1 h f_indep g_indep a) ∧
    (∀ B > 0, ∀ a : ℝ, ∀ᵐ z ∂μ,
      let A := noisyGrad (m := 1) (n := 2) B 1 z * orthDiag Q (fun j => c j ^ (1 / 2 - a))
      IsUnit (A * Aᵀ).det ∧ (Aᵀ * (A * Aᵀ)⁻¹ * A) 0 1 ≠ 0) ∧
    (∃ g' : ℝ, HasDerivAt g_indep g' 0 ∧ g' < 0) ∧
    (∀ B₁ > 0, ∀ B₂ > 0, ∀ S : Set ℝ, ∀ aStar ∈ S,
      (∀ a ∈ S, 0 < f_indep a ∧ 0 < g_indep a) →
      ((∀ a ∈ S,
          oneStepRisk 2 B₁ 1 (batchSignalFactor B₁ 1 * f_indep aStar / g_indep aStar) f_indep g_indep aStar ≤
          oneStepRisk 2 B₁ 1 (batchSignalFactor B₁ 1 * f_indep a / g_indep a) f_indep g_indep a) ↔
       (∀ a ∈ S,
          oneStepRisk 2 B₂ 1 (batchSignalFactor B₂ 1 * f_indep aStar / g_indep aStar) f_indep g_indep aStar ≤
          oneStepRisk 2 B₂ 1 (batchSignalFactor B₂ 1 * f_indep a / g_indep a) f_indep g_indep a))) := by
  intro μ c Q Rmat P_a f_indep g_indep
  have hQ1 : Q * Qᵀ = 1 := by simp [Q]
  have hQ2 : Qᵀ * Q = 1 := by simp [Q]
  have hc_pos : ∀ j : Fin 2, 0 < c j := fun j => by fin_cases j <;> norm_num [c]
  have hPm : ∀ a i j, Measurable (fun M : Fin 1 → Fin 2 → ℝ => P_a a M i j) := fun a i j => by
    have h0 : Measurable (fun M : Fin 1 → Fin 2 → ℝ => M 0 0 * (2 : ℝ) ^ (1 - 2 * a)) :=
      ((measurable_pi_apply 0).comp (measurable_pi_apply 0)).mul measurable_const
    have h1 : Measurable (fun M : Fin 1 → Fin 2 → ℝ => M 0 1) :=
      (measurable_pi_apply 1).comp (measurable_pi_apply 0)
    have hnm : Measurable (fun M : Fin 1 → Fin 2 → ℝ =>
        Real.sqrt ((M 0 0 * (2 : ℝ) ^ (1 - 2 * a)) ^ 2 + M 0 1 ^ 2)) :=
      Real.continuous_sqrt.measurable.comp ((h0.pow_const 2).add (h1.pow_const 2))
    dsimp only [P_a, Matrix.of_apply]
    split_ifs
    · exact h0.div hnm
    · exact h1.div hnm
  have hPbd : ∀ a M, SpecLe (P_a a M) 1 := fun a M => by
    refine ⟨by norm_num, fun v => ?_⟩
    rw [one_pow, one_mul]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_two, P_a, Matrix.of_apply,
      show (0 : Fin 2) = 0 from rfl, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    set a₀ := M 0 0 * (2 : ℝ) ^ (1 - 2 * a)
    set a₁ := M 0 1
    set nm := Real.sqrt (a₀ ^ 2 + a₁ ^ 2)
    by_cases h0 : nm = 0
    · simp only [h0, div_zero, zero_mul, add_zero]; positivity
    · have hnm_sq : nm ^ 2 = a₀ ^ 2 + a₁ ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : (a₀ * v 0 + a₁ * v 1) ^ 2 ≤ (a₀ ^ 2 + a₁ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (a₀ * v 1 - a₁ * v 0)]
      have hrew : (a₀ / nm * v 0 + a₁ / nm * v 1) * (a₀ / nm * v 0 + a₁ / nm * v 1) =
          (a₀ * v 0 + a₁ * v 1) ^ 2 / nm ^ 2 := by ring
      rw [hrew, hnm_sq, div_le_iff₀ (by
        have hpos : 0 < nm := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
        nlinarith [hnm_sq])]
      nlinarith
  refine ⟨fun B hB j => noisyGrad_posterior_condExp hB 0 j, ?_, ?_, ?_, ?_⟩
  · intro B hB h a
    have hr := gaussian_postStepRisk_eq_oneStepRisk (m := 1) (n := 2) (τ := 1) hB
      (P_a a) (hPm a) (hPbd a) Rmat
    simpa [μ, f_indep, g_indep, oneStepRisk] using hr
  · intro B hB a
    have hm := wide_noisyGrad_as_eigenspace_mixing (m := 1) (n := 2) (τ := 1) (a := a)
      le_rfl (by norm_num) hB Q c hQ1 hQ2 hc_pos (i₀ := 0) (j₀ := 1) (by decide)
    filter_upwards [hm] with z hz
    simpa [Q] using hz
  · -- Dominated-convergence `HasDerivAt g_indep g' 0` with `g' < 0`!
    let gp : (Fin (1 * 2 + 1 * 2) → ℝ) → ℝ → ℝ := fun z a =>
      let a₀ := gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      let a₁ := gaussX z 0 1
      (4 * a₀ ^ 2 + a₁ ^ 2) / (a₀ ^ 2 + a₁ ^ 2)
    let dgp : (Fin (1 * 2 + 1 * 2) → ℝ) → ℝ → ℝ := fun z a =>
      let a₀ := gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      let a₁ := gaussX z 0 1
      -6 * Real.log 4 * (a₀ ^ 2 * a₁ ^ 2) / (a₀ ^ 2 + a₁ ^ 2) ^ 2
    have hX_nz : ∀ᵐ z ∂μ, gaussX z 0 0 ≠ 0 ∧ gaussX z 0 1 ≠ 0 := by
      have h0 : μ {z | gaussX z 0 0 = 0} = 0 := by
        simpa [gaussX, gaussE, dotVec, Pi.single_apply] using
          stdGaussMeasure_linear_zero_null (k := 4) (v := Pi.single (eIdx (m := 1) (n := 2) (N := 2) 0 0) 1)
            (fun h => by have := congrFun h (eIdx (m := 1) (n := 2) (N := 2) 0 0); simp at this)
      have h1 : μ {z | gaussX z 0 1 = 0} = 0 := by
        simpa [gaussX, gaussE, dotVec, Pi.single_apply] using
          stdGaussMeasure_linear_zero_null (k := 4) (v := Pi.single (eIdx (m := 1) (n := 2) (N := 2) 0 1) 1)
            (fun h => by have := congrFun h (eIdx (m := 1) (n := 2) (N := 2) 0 1); simp at this)
      exact (ae_iff.mpr (by simpa using h0)).and (ae_iff.mpr (by simpa using h1))
    have hg_eq : g_indep = fun a => ∫ z, gp z a ∂μ := by
      funext a; dsimp only [g_indep, gp]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      unfold frobNorm frobInner
      have htr : Matrix.trace ((P_a a (fun i j => gaussX z i j) * Rmat)ᵀ *
          (P_a a (fun i j => gaussX z i j) * Rmat)) =
          ((gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)) /
            Real.sqrt ((gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)) ^ 2 + gaussX z 0 1 ^ 2) * 2) ^ 2 +
          (gaussX z 0 1 /
            Real.sqrt ((gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)) ^ 2 + gaussX z 0 1 ^ 2) * 1) ^ 2 := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, P_a, Rmat, sq]
      rw [htr, Real.sq_sqrt (by positivity)]
      set a₀ := gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      set a₁ := gaussX z 0 1
      by_cases hd : a₀ ^ 2 + a₁ ^ 2 = 0
      · have h0' : a₀ = 0 := by nlinarith
        have h1' : a₁ = 0 := by nlinarith
        simp [h0', h1']
      · have hsq : Real.sqrt (a₀ ^ 2 + a₁ ^ 2) ^ 2 = a₀ ^ 2 + a₁ ^ 2 := Real.sq_sqrt (by positivity)
        have hpos : 0 < a₀ ^ 2 + a₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hd)
        field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
        nlinarith [hsq]
    have hpt_deriv : ∀ z, gaussX z 0 0 ≠ 0 ∧ gaussX z 0 1 ≠ 0 → ∀ a : ℝ,
        HasDerivAt (gp z) (dgp z a) a ∧
        dgp z a < 0 ∧
        |dgp z a| ≤ (3 / 2 : ℝ) * Real.log 4 := by
      intro z hz a
      set a₀ := gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)
      set a₁ := gaussX z 0 1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have ha₀_ne : a₀ ≠ 0 := mul_ne_zero hz.1 (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hden_pos : 0 < a₀ ^ 2 + a₁ ^ 2 := by positivity
      have hda₀ : HasDerivAt (fun x => gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * x))
          (-a₀ * Real.log 4) a := by
        have heq : (fun x : ℝ => (2 : ℝ) ^ (1 - 2 * x)) = fun x => Real.exp ((1 - 2 * x) * Real.log 2) := by
          funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        have hlin : HasDerivAt (fun x : ℝ => (1 - 2 * x) * Real.log 2) (-2 * Real.log 2) a := by
          have := ((hasDerivAt_id a).const_mul 2).const_sub 1 |>.mul_const (Real.log 2)
          exact this.congr_deriv (by ring)
        have h1 : HasDerivAt (fun x => (2 : ℝ) ^ (1 - 2 * x))
            ((2 : ℝ) ^ (1 - 2 * a) * (-Real.log 4)) a := by
          rw [heq]
          exact ((Real.hasDerivAt_exp _).comp a hlin).congr_deriv (by
            rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) (1 - 2 * a), hlog4]; ring)
        exact (h1.const_mul (gaussX z 0 0)).congr_deriv (by dsimp only [a₀]; ring)
      have hnum_d : HasDerivAt (fun x => 4 * (gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * x)) ^ 2 + a₁ ^ 2)
          (-8 * a₀ ^ 2 * Real.log 4) a :=
        (((hda₀.pow 2).const_mul 4).add_const _).congr_deriv (by dsimp only [a₀]; ring)
      have hden_d : HasDerivAt (fun x => (gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * x)) ^ 2 + a₁ ^ 2)
          (-2 * a₀ ^ 2 * Real.log 4) a :=
        ((hda₀.pow 2).add_const _).congr_deriv (by dsimp only [a₀]; ring)
      have hd : HasDerivAt (gp z) (dgp z a) a :=
        (hnum_d.div hden_d hden_pos.ne').congr_deriv (by dsimp only [dgp, a₀, a₁]; ring)
      have hneg : dgp z a < 0 := by
        dsimp only [dgp]
        have hnum_neg : -6 * Real.log 4 * (a₀ ^ 2 * a₁ ^ 2) < 0 := by
          have : 0 < a₀ ^ 2 * a₁ ^ 2 := mul_pos (sq_pos_of_ne_zero ha₀_ne) (sq_pos_of_ne_zero hz.2)
          nlinarith
        exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hden_pos)
      have hbd : |dgp z a| ≤ (3 / 2 : ℝ) * Real.log 4 := by
        rw [abs_of_neg hneg]; dsimp only [dgp]
        rw [show -(-6 * Real.log 4 * (a₀ ^ 2 * a₁ ^ 2) / (a₀ ^ 2 + a₁ ^ 2) ^ 2) =
            (6 * Real.log 4 * (a₀ ^ 2 * a₁ ^ 2)) / (a₀ ^ 2 + a₁ ^ 2) ^ 2 by ring,
          div_le_iff₀ (sq_pos_of_pos hden_pos)]
        have hamgm : 4 * (a₀ ^ 2 * a₁ ^ 2) ≤ (a₀ ^ 2 + a₁ ^ 2) ^ 2 := by nlinarith [sq_nonneg (a₀ ^ 2 - a₁ ^ 2)]
        nlinarith
      exact ⟨hd, hneg, hbd⟩
    have hgm : ∀ a, Measurable (fun z => gp z a) := fun a => by
      have h0 : Measurable (fun z => gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * a)) :=
        (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 0)).mul measurable_const
      have h1 : Measurable (fun z => gaussX z 0 1) := by
        simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 1)
      exact (((h0.pow_const 2).const_mul 4).add (h1.pow_const 2)).div ((h0.pow_const 2).add (h1.pow_const 2))
    have hgi : Integrable (fun z => gp z 0) μ :=
      (integrable_const (4 : ℝ)).mono' (hgm 0).aestronglyMeasurable (ae_of_all _ fun z => by
        dsimp only [gp]
        set a₀ := gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * (0 : ℝ))
        set a₁ := gaussX z 0 1
        have hnn : 0 ≤ (4 * a₀ ^ 2 + a₁ ^ 2) / (a₀ ^ 2 + a₁ ^ 2) := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases h0 : a₀ ^ 2 + a₁ ^ 2 = 0
        · simp [h0]
        · exact (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))).mpr (by nlinarith [sq_nonneg a₁]))
    have hdgm : Measurable (fun z => dgp z 0) := by
      have h0 : Measurable (fun z => gaussX z 0 0 * (2 : ℝ) ^ (1 - 2 * (0 : ℝ))) :=
        (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 0)).mul measurable_const
      have h1 : Measurable (fun z => gaussX z 0 1) := by
        simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 1)
      exact (((h0.pow_const 2).mul (h1.pow_const 2)).const_mul (-6 * Real.log 4)).div
        (((h0.pow_const 2).add (h1.pow_const 2)).pow_const 2)
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one
      (Eventually.of_forall fun a => (hgm a).aestronglyMeasurable)
      hgi hdgm.aestronglyMeasurable
      (by filter_upwards [hX_nz] with z hz a _
          rw [Real.norm_eq_abs]; exact (hpt_deriv z hz a).2.2)
      (integrable_const ((3 / 2 : ℝ) * Real.log 4))
      (by filter_upwards [hX_nz] with z hz a _
          exact (hpt_deriv z hz a).1)
    have hneg_int : ∫ z, dgp z 0 ∂μ < 0 := by
      have hpos : 0 < ∫ z, -dgp z 0 ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae
          (by filter_upwards [hX_nz] with z hz; linarith [(hpt_deriv z hz 0).2.1])
          hdom.1.neg]
        have hsub : {z | gaussX z 0 0 ≠ 0 ∧ gaussX z 0 1 ≠ 0} ⊆ Function.support (fun z => -dgp z 0) :=
          fun z hz => by change -dgp z 0 ≠ 0; linarith [(hpt_deriv z hz 0).2.1]
        have hm : MeasurableSet {z | gaussX z 0 0 ≠ 0 ∧ gaussX z 0 1 ≠ 0} :=
          (measurableSet_eq_fun (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 0)) measurable_const).compl.inter
            (measurableSet_eq_fun (by simpa [gaussX, gaussE] using measurable_pi_apply (eIdx (m := 1) (n := 2) (N := 2) 0 1)) measurable_const).compl
        have hu := measure_add_measure_compl hm (μ := μ)
        have hc : μ {z | gaussX z 0 0 ≠ 0 ∧ gaussX z 0 1 ≠ 0}ᶜ = 0 := by
          rw [Set.compl_setOf]; exact ae_iff.mp hX_nz
        rw [hc, add_zero, measure_univ] at hu
        have h1 : μ (Function.support (fun z => -dgp z 0)) = 1 :=
          le_antisymm prob_le_one (hu ▸ measure_mono hsub)
        rw [h1]; exact zero_lt_one
      rw [integral_neg] at hpos; linarith
    refine ⟨∫ z, dgp z 0 ∂μ, ?_, hneg_int⟩
    rw [hg_eq]; exact hdom.2
  · intro B₁ hB1 B₂ hB2 S aStar haStar hpos
    exact ((lr_optimized_batch_size_nogo (mn := 2) (τ := 1) (f := f_indep) (g := g_indep)
      hB1 hB2).2 S aStar hpos haStar).2

end TheoryLab.NNSubRiemannian.M37GaussianLaw
