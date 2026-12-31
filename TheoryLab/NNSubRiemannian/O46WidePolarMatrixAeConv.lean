import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe

/-!
# O46-R Final Closure (`O46WidePolarMatrixAeConv.lean` | Reuses Immutable ID `O46`):
# Non-Principal Saddle Exclusion (`O(m)` Quotient + Cone-Tonelli + Finite Cayley Cover)
# and Unconditional General `m × n` Lebesgue-a.e. Principal-Subspace Convergence

Completes **`O46-R`** for ALL `1 ≤ m ≤ n`, `0 < lam_i < 1`, `0 < k_i`, `η, s > 0`, and
strictly simple multiplier spectrum `StrictAnti (fun i => k i / (2 - lam i))`:

1. **`nonprincipal_saddle_set_volume_zero`**:
   For every non-principal `m`-subset `S ⊆ Fin n` (`S.card = m`, `S ≠ topSet m n`), constructs
   an open neighborhood `V_S` around `(c diag(μ_S), 0)` in the `O(m)`-invariant quotient
   coordinates `(H, R) = (spdSqrt (Aᵀ A), H⁻¹ Aᵀ B)` whose persistent set
   `{U | ∀ t, (splitA (G^[t] U)).det ≠ 0 ∧ quotMap (G^[t] U) ∈ V_S}` has exact Lebesgue
   measure `0` (via `AnalyticNullity.local_cone_tonelli_null` + finite Cayley cover of `O(m)`).
2. **`wide_polar_matrix_ae_principal_convergence`**:
   For **Lebesgue-almost-every** initialization `Y₀ : Fin m → Fin n → ℝ`, the trajectory
   `Y_t = (1/k) ⊙ polarStepMat^[t] (Y₀ ⊙ k)`:
   1. Keeps full row rank for all `t : ℕ` (`∀ t, (U_t * U_tᵀ).det ≠ 0`);
   2. Sends every non-top column to `0` (`∀ j, m ≤ j.val → ∀ i, Tendsto (fun t => Y_t i j) atTop (nhds 0)`);
   3. Converges in polar subspace projector to `diag(1_T)` (`Tendsto (fun t => P_tᵀ * P_t) atTop (nhds (diag(1_T)))`);
   4. Converges in Gram matrix to `diag(fun j => if j.val < m then (c / b_j)² else 0)`;
   5. Converges in the nonconvex Lyapunov energy to the exact global floor `-(c² / 2) ∑_{j ∈ T} μ_j`!
-/

open scoped BigOperators Matrix
open MeasureTheory Filter Topology
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar
open TheoryLab.NNSubRiemannian.O46WideTwoCycle
open TheoryLab.NNSubRiemannian.M37GaussianLaw
open TheoryLab.Support.AnalyticNullity
open TheoryLab.NNSubRiemannian.O46WidePolarMatrixAe

namespace TheoryLab.NNSubRiemannian.O46WidePolarMatrixAeConv

/-! ### 1. Compactness of Stiefel / Orthogonal Matrices & Finite Cayley Cover -/

private lemma analyticAt_pi_mk' {ι E F : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → E → F} {x : E} (hf : ∀ i, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun u i => f i u) x := by
  have heq : (fun u i => f i u) = fun u => ∑ i : ι, (Pi.single i (f i u) : ι → F) := by
    funext u j; simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  have hterm : ∀ i : ι, AnalyticAt ℝ (fun u => (Pi.single i (f i u) : ι → F)) x := fun i => by
    let Li : F →L[ℝ] (ι → F) := ContinuousLinearMap.single (R := ℝ) (φ := fun _ : ι => F) i
    have hcomp : AnalyticAt ℝ (fun u => Li (f i u)) x :=
      AnalyticAt.comp (g := fun y : F => Li y) (f := f i) (x := x) (Li.analyticAt (f i x)) (hf i)
    have heqi : (fun u => Li (f i u)) = fun u => (Pi.single i (f i u) : ι → F) := by
      funext u; rfl
    rwa [heqi] at hcomp
  clear * - hterm
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (0 : ι → F)) x)
  | insert a s ha ih => simpa [Finset.sum_insert ha] using (hterm a).add ih

private lemma isCompact_stiefel (m n : ℕ) :
    IsCompact {P : Mat m n | O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1} := by
  have hclosed : IsClosed {P : Mat m n | O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1} := by
    have hcont : Continuous (fun P : Mat m n => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ)) :=
      continuous_pi fun i => continuous_pi fun j => by
        change Continuous fun P : Mat m n => ∑ l : Fin n, P i l * P j l
        exact continuous_finset_sum _ fun l _ =>
          ((continuous_apply l).comp (continuous_apply i)).mul
            ((continuous_apply l).comp (continuous_apply j))
    exact isClosed_singleton.preimage hcont
  have hsub : {P : Mat m n | O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1} ⊆ Metric.closedBall (0 : Mat m n) 1 := by
    intro P hP
    rw [Metric.mem_closedBall, dist_zero_right]
    refine pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun i => ?_
    refine pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun j => ?_
    have hdiag : ∑ l : Fin n, P i l ^ 2 = 1 := by
      have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hP
      simpa [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, sq] using h
    have hle : P i j ^ 2 ≤ 1 := by
      rw [← hdiag]
      exact Finset.single_le_sum (fun l _ => sq_nonneg (P i l)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (P i j), abs_nonneg (P i j)]
  exact (isCompact_closedBall (0 : Mat m n) 1).of_isClosed_subset hclosed hsub

private lemma orth_mul_eq_of_left_inv {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ}
    (hO1 : O * Oᵀ = 1) : Oᵀ * O = 1 :=
  Matrix.mul_eq_one_comm.mp hO1

private lemma det_orth_ne_zero {m : ℕ} {O : Matrix (Fin m) (Fin m) ℝ} (hO1 : O * Oᵀ = 1) :
    O.det ≠ 0 := by
  intro h0; have h := congrArg Matrix.det hO1
  rw [Matrix.det_mul, h0, zero_mul] at h; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [Matrix.det_one] using h.symm)

private lemma cayley_param_skew {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA1 : A * Aᵀ = 1) (hdet : (1 + A).det ≠ 0) :
    let Ω := (A - 1) * (A + 1)⁻¹
    Ωᵀ = -Ω ∧ (1 - Ω).det ≠ 0 ∧ (1 - Ω)⁻¹ * (1 + Ω) = A := by
  intro Ω
  have hdet' : (A + 1).det ≠ 0 := by rwa [add_comm]
  have hinv_r : (A + 1) * (A + 1)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet')
  have hinv_l : (A + 1)⁻¹ * (A + 1) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet')
  have hA2 : Aᵀ * A = 1 := orth_mul_eq_of_left_inv hA1
  have hcomm_A : A * (A + 1)⁻¹ = (A + 1)⁻¹ * A := by
    calc A * (A + 1)⁻¹ = (A + 1)⁻¹ * ((A + 1) * A) * (A + 1)⁻¹ := by
          rw [← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
      _ = (A + 1)⁻¹ * (A * (A + 1)) * (A + 1)⁻¹ := by
          congr 2; simp [Matrix.add_mul, Matrix.mul_add]
      _ = (A + 1)⁻¹ * A := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_r, Matrix.mul_one]
  have hskew : Ωᵀ = -Ω := by
    have hT_inv : ((A + 1)⁻¹)ᵀ = A * (A + 1)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      refine Matrix.inv_eq_right_inv ?_
      have h1 : (A + 1)ᵀ = Aᵀ + 1 := by simp [Matrix.transpose_add]
      rw [h1]
      calc (Aᵀ + 1) * (A * (A + 1)⁻¹) = (Aᵀ * A + A) * (A + 1)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul]
        _ = (1 + A) * (A + 1)⁻¹ := by rw [hA2]
        _ = (A + 1) * (A + 1)⁻¹ := by rw [add_comm]
        _ = 1 := hinv_r
    dsimp only [Ω]
    rw [Matrix.transpose_mul, hT_inv, Matrix.transpose_sub, Matrix.transpose_one]
    calc A * (A + 1)⁻¹ * (Aᵀ - 1) = (A + 1)⁻¹ * (A * (Aᵀ - 1)) := by
          rw [hcomm_A, Matrix.mul_assoc]
      _ = (A + 1)⁻¹ * (1 - A) := by rw [Matrix.mul_sub, hA1, Matrix.mul_one]
      _ = -(A + 1)⁻¹ * (A - 1) := by
          rw [show (1 : Matrix (Fin m) (Fin m) ℝ) - A = -(A - 1) by abel, Matrix.mul_neg,
            Matrix.neg_mul]
      _ = -((A - 1) * (A + 1)⁻¹) := by
          rw [Matrix.neg_mul]; congr 1
          calc (A + 1)⁻¹ * (A - 1)
              = (A + 1)⁻¹ * (A - 1) * ((A + 1) * (A + 1)⁻¹) := by rw [hinv_r, Matrix.mul_one]
            _ = (A + 1)⁻¹ * ((A + 1) * (A - 1)) * (A + 1)⁻¹ := by
                  have hcomm : (A - 1) * (A + 1) = (A + 1) * (A - 1) := by
                    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
                    abel
                  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (A - 1) (A + 1), hcomm]
            _ = (A - 1) * (A + 1)⁻¹ := by rw [← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
  have h1sub : 1 - Ω = (2 : ℝ) • (A + 1)⁻¹ := by
    dsimp only [Ω]
    calc 1 - (A - 1) * (A + 1)⁻¹
        = (A + 1) * (A + 1)⁻¹ - (A - 1) * (A + 1)⁻¹ := by rw [hinv_r]
      _ = ((A + 1) - (A - 1)) * (A + 1)⁻¹ := (Matrix.sub_mul _ _ _).symm
      _ = (2 : ℝ) • (A + 1)⁻¹ := by
          rw [show (A + 1) - (A - 1) = (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) by
            ext i j; simp; ring, Matrix.smul_mul, Matrix.one_mul]
  have h1add : 1 + Ω = ((2 : ℝ) • A) * (A + 1)⁻¹ := by
    dsimp only [Ω]
    calc 1 + (A - 1) * (A + 1)⁻¹
        = (A + 1) * (A + 1)⁻¹ + (A - 1) * (A + 1)⁻¹ := by rw [hinv_r]
      _ = ((A + 1) + (A - 1)) * (A + 1)⁻¹ := (Matrix.add_mul _ _ _).symm
      _ = ((2 : ℝ) • A) * (A + 1)⁻¹ := by
          congr 1; ext i j; simp; ring
  have hdet_1sub : (1 - Ω).det ≠ 0 := by
    rw [h1sub, Matrix.det_smul]
    have hinv_det : (A + 1)⁻¹.det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det hinv_r
      rw [Matrix.det_mul, h0, mul_zero] at h; exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [Matrix.det_one] using h.symm)
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hinv_det
  have hinv_1sub : (1 - Ω)⁻¹ = (1 / 2 : ℝ) • (A + 1) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [h1sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul, hinv_l]
  have hcay : (1 - Ω)⁻¹ * (1 + Ω) = A := by
    rw [hinv_1sub, h1add, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    calc (A + 1) * (A * (A + 1)⁻¹)
        = (A * (A + 1)) * (A + 1)⁻¹ := by
            rw [← Matrix.mul_assoc]; congr 1; simp [Matrix.add_mul, Matrix.mul_add]
      _ = A * ((A + 1) * (A + 1)⁻¹) := Matrix.mul_assoc _ _ _
      _ = A := by rw [hinv_r, Matrix.mul_one]
  exact ⟨hskew, hdet_1sub, hcay⟩

/-! ### 2. Column Splitting, `O(m)` Quotient Map & Non-Principal Saddle Exclusion -/

def topSet (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.val < m

lemma card_topSet {m n : ℕ} (hmn : m ≤ n) : (topSet m n).card = m := by
  have heq : topSet m n = Finset.univ.image (fun i : Fin m => ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩) := by
    ext j; simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, by ext; rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij; exact Fin.ext (congrArg (Fin.val (n := n)) hij)

private lemma measurePreserving_colSplit {m n : ℕ} (S : Finset (Fin n)) (hScard : S.card = m)
    (eS : Fin m ≃ {j : Fin n // j ∈ S}) (eSc : Fin (n - m) ≃ {j : Fin n // j ∉ S}) :
    let colEquiv : Fin m ⊕ Fin (n - m) ≃ Fin n :=
      (Equiv.sumCongr eS eSc).trans
        { toFun := fun s => s.elim Subtype.val Subtype.val
          invFun := fun j => if h : j ∈ S then Sum.inl ⟨j, h⟩ else Sum.inr ⟨j, h⟩
          left_inv := fun s => by cases s with | inl a => simp [a.2] | inr b => simp [b.2]
          right_inv := fun j => by by_cases h : j ∈ S <;> simp [h] }
    let splitAB : Mat m n ≃L[ℝ] (Mat m m × Mat m (n - m)) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun U => (fun i p => U i (colEquiv (Sum.inl p)), fun i q => U i (colEquiv (Sum.inr q)))
          invFun := fun ab i j =>
            match colEquiv.symm j with
            | Sum.inl p => ab.1 i p
            | Sum.inr q => ab.2 i q
          left_inv := fun U => by
            funext i j; cases h : colEquiv.symm j with
            | inl p =>
                have hj : colEquiv (Sum.inl p) = j := by rw [← h, Equiv.apply_symm_apply]
                simp [h, hj]
            | inr q =>
                have hj : colEquiv (Sum.inr q) = j := by rw [← h, Equiv.apply_symm_apply]
                simp [h, hj]
          right_inv := fun ab => by
            ext i p <;> simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    MeasurePreserving splitAB (volume : Measure (Mat m n))
      ((volume : Measure (Mat m m)).prod (volume : Measure (Mat m (n - m)))) := by
  intro colEquiv splitAB
  have hm : Measurable splitAB := splitAB.continuous.measurable
  refine ⟨hm, ?_⟩
  -- Direct `Measure.pi_eq` on `Mat m m × Mat m (n - m)` via `Measure.prod_eq`
  have hpi : ∀ (A : Fin m → Fin m → Set ℝ) (B : Fin m → Fin (n - m) → Set ℝ),
      (∀ i p, MeasurableSet (A i p)) → (∀ i q, MeasurableSet (B i q)) →
      (volume.map splitAB) ((Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ
        (Set.univ.pi fun i => Set.univ.pi fun q => B i q)) =
      volume (Set.univ.pi fun i => Set.univ.pi fun p => A i p) *
      volume (Set.univ.pi fun i => Set.univ.pi fun q => B i q) := by
    intro A B hAm hBm
    have hSA : MeasurableSet (Set.univ.pi fun i => Set.univ.pi fun p => A i p) :=
      MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun p => hAm i p
    have hSB : MeasurableSet (Set.univ.pi fun i => Set.univ.pi fun q => B i q) :=
      MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun q => hBm i q
    rw [Measure.map_apply hm (hSA.prod hSB)]
    let C : Fin m → Fin n → Set ℝ := fun i j =>
      match colEquiv.symm j with | Sum.inl p => A i p | Sum.inr q => B i q
    have hpre : splitAB ⁻¹' ((Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ
        (Set.univ.pi fun i => Set.univ.pi fun q => B i q)) =
        Set.univ.pi fun i => Set.univ.pi fun j => C i j := by
      ext U; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, splitAB,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, C]
      constructor
      · rintro ⟨h1, h2⟩ i j; cases h : colEquiv.symm j with
        | inl p =>
            have hj : colEquiv (Sum.inl p) = j := by rw [← h, Equiv.apply_symm_apply]
            simpa [hj] using h1 i p
        | inr q =>
            have hj : colEquiv (Sum.inr q) = j := by rw [← h, Equiv.apply_symm_apply]
            simpa [hj] using h2 i q
      · intro h; refine ⟨fun i p => by simpa using h i (colEquiv (Sum.inl p)),
          fun i q => by simpa using h i (colEquiv (Sum.inr q))⟩
    rw [hpre]
    change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ =
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => (volume : Measure ℝ)) _ *
      (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (n - m) => (volume : Measure ℝ)) _
    rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Fintype.prod_equiv colEquiv (fun s => volume (C i (colEquiv s))) (fun j => volume (C i j))
      (fun _ => rfl)]
    rw [Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun _ _ => by simp [C]
  -- Uniqueness of product measure via `Measure.prod_eq` + `Measure.pi_eq`
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  let μA : Measure (Mat m m) := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => volume
  let μB : Measure (Mat m (n - m)) := Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (n - m) => volume
  haveI : SigmaFinite μA := inferInstance
  haveI : SigmaFinite μB := inferInstance
  have h1 : ∀ (A : Fin m → Fin m → Set ℝ), (∀ i p, MeasurableSet (A i p)) →
      ∀ (B : Fin m → Fin (n - m) → Set ℝ), (∀ i q, MeasurableSet (B i q)) →
      (volume.map splitAB) ((Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ
        (Set.univ.pi fun i => Set.univ.pi fun q => B i q)) =
      (μA.prod μB) ((Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ
        (Set.univ.pi fun i => Set.univ.pi fun q => B i q)) := fun A hAm B hBm => by
    rw [Measure.prod_prod]; exact hpi A B hAm hBm
  -- Reduce general measurable `s, t` to `pi` boxes using `Measure.pi_eq` twice
  -- Upgrade `A` from boxes to arbitrary measurable `s` (exhaust `t` by bounded sets so `μB t_k < ⊤`)
  have hfin_s : ∀ t' : Set (Mat m (n - m)), MeasurableSet t' → μB t' ≠ ⊤ →
      (volume.map splitAB) (s ×ˢ t') = μA s * μB t' := by
    intro t' ht' ht'_top
    have hbox_gen : ∀ (A : Fin m → Fin m → Set ℝ), (∀ i p, MeasurableSet (A i p)) →
        (volume.map splitAB) ((Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ t') =
        μA (Set.univ.pi fun i => Set.univ.pi fun p => A i p) * μB t' := by
      intro A hAm
      let Ak : ℕ → Fin m → Fin m → Set ℝ := fun k i p => A i p ∩ Set.Icc (-(k : ℝ)) k
      let Bk : ℕ → Set (Mat m m) := fun k => Set.univ.pi fun i => Set.univ.pi fun p => Ak k i p
      have hBk_mono : Monotone Bk := fun k₁ k₂ hk M hM i _ p _ =>
        ⟨(hM i (Set.mem_univ _) p (Set.mem_univ _)).1,
          by
            have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
            have hm' := (hM i (Set.mem_univ _) p (Set.mem_univ _)).2
            exact ⟨by linarith [hm'.1], by linarith [hm'.2]⟩⟩
      have hBk_union : (⋃ k : ℕ, Bk k) = Set.univ.pi fun i => Set.univ.pi fun p => A i p := by
        ext M; constructor
        · rintro ⟨_, ⟨k, rfl⟩, hM⟩ i _ p _; exact (hM i (Set.mem_univ _) p (Set.mem_univ _)).1
        · intro hM
          obtain ⟨k, hk⟩ := exists_nat_ge (∑ i : Fin m, ∑ p : Fin m, |M i p|)
          refine Set.mem_iUnion.mpr ⟨k, fun i _ p _ => ⟨hM i (Set.mem_univ _) p (Set.mem_univ _),
            abs_le.mp (le_trans (le_trans
              (Finset.single_le_sum (fun p' _ => abs_nonneg (M i p')) (Finset.mem_univ p))
              (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun p' _ => abs_nonneg (M i' p'))
                (Finset.mem_univ i))) hk)⟩⟩
      have hBk_fin : ∀ k : ℕ, μA (Bk k) ≠ ⊤ := fun k => by
        have hle : μA (Bk k) ≤ μA (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin m => Set.Icc (-(k : ℝ)) k) :=
          measure_mono fun M hM i _ p _ => (hM i (Set.mem_univ _) p (Set.mem_univ _)).2
        refine ne_top_of_le_ne_top ?_ hle
        change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin m => (volume : Measure ℝ)) _ ≠ ⊤
        rw [Measure.pi_pi]; simp_rw [Measure.pi_pi, Real.volume_Icc]
        exact ENNReal.prod_ne_top fun _ _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
      rw [show (Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ t' = ⋃ k : ℕ, Bk k ×ˢ t' by
          rw [← Set.iUnion_prod_const, hBk_union],
        Monotone.measure_iUnion (fun k₁ k₂ hk => Set.prod_mono_left (hBk_mono hk)),
        ← hBk_union, Monotone.measure_iUnion hBk_mono, ENNReal.iSup_mul]
      refine iSup_congr fun k => ?_
      have hsub_t' := hpi (Ak k) (fun _ _ => Set.univ) (fun i p => (hAm i p).inter measurableSet_Icc)
        (fun _ _ => MeasurableSet.univ)
      let νk : Measure (Mat m (n - m)) := (Measure.restrict (volume.map splitAB) (Bk k ×ˢ Set.univ)).map Prod.snd
      have hνk_eq : νk = (μA (Bk k)) • μB := by
        by_cases hk0 : μA (Bk k) = 0
        · have hB_univ : (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin (n - m) => (Set.univ : Set ℝ)) = Set.univ := by ext; simp
          rw [hB_univ] at hsub_t'
          have h0 : (volume.map splitAB) (Bk k ×ˢ Set.univ) = 0 :=
            hsub_t'.trans (by rw [show volume (Bk k) = 0 from hk0, zero_mul])
          ext u hu
          rw [Measure.map_apply measurable_snd hu, Measure.restrict_apply (measurable_snd hu),
            Measure.smul_apply, smul_eq_mul, hk0, zero_mul]
          exact le_antisymm (by rw [← h0]; exact measure_mono Set.inter_subset_right) (zero_le _)
        · let ec := matVecCLE m (n - m)
          have hmec : Measurable ec := ec.continuous.measurable
          have hmp_c := measurePreserving_matVecCLE m (n - m)
          have hsc : ((μA (Bk k))⁻¹ • (νk.map ec)) = Measure.pi (fun _ : Fin (m * (n - m)) => (volume : Measure ℝ)) := by
            refine (Measure.pi_eq fun r' hr' => ?_).symm
            let e' := finProdFinEquiv (m := m) (n := n - m)
            let B' : Fin m → Fin (n - m) → Set ℝ := fun i q => r' (e' (i, q))
            have hpreB' : ec ⁻¹' Set.univ.pi r' = Set.univ.pi fun i => Set.univ.pi fun q => B' i q := by
              ext M; simp only [Set.mem_preimage, Set.mem_univ_pi, ec, matVecCLE, B',
                LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk]
              exact ⟨fun h i q => by
                  have h1 := h (e' (i, q))
                  change M (e'.symm (e' (i, q))).1 (e'.symm (e' (i, q))).2 ∈ r' (e' (i, q)) at h1
                  rwa [e'.symm_apply_apply] at h1,
                fun h l => by
                  have h1 := h (e'.symm l).1 (e'.symm l).2
                  change M (e'.symm l).1 (e'.symm l).2 ∈ r' (e' (e'.symm l)) at h1
                  rwa [e'.apply_symm_apply] at h1⟩
            have hSB' : MeasurableSet (Set.univ.pi fun i => Set.univ.pi fun q => B' i q) :=
              MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun q => hr' _
            rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmec (MeasurableSet.univ_pi hr'),
              hpreB', Measure.map_apply measurable_snd hSB', Measure.restrict_apply (measurable_snd hSB')]
            have hi' : Prod.snd ⁻¹' (Set.univ.pi fun i => Set.univ.pi fun q => B' i q) ∩ (Bk k ×ˢ Set.univ) =
                Bk k ×ˢ (Set.univ.pi fun i => Set.univ.pi fun q => B' i q) := by ext ⟨a, b⟩; simp [and_comm]
            rw [hi', hpi (Ak k) B' (fun i p => (hAm i p).inter measurableSet_Icc) (fun i q => hr' _)]
            change (μA (Bk k))⁻¹ * (μA (Bk k) * μB (Set.univ.pi fun i => Set.univ.pi fun q => B' i q)) = _
            rw [← mul_assoc, ENNReal.inv_mul_cancel hk0 (hBk_fin k), one_mul]
            rw [← hpreB', ← Measure.map_apply hmec (MeasurableSet.univ_pi hr'),
              (show μB.map ec = _ from hmp_c.map_eq)]
            exact Measure.pi_pi (fun _ : Fin (m * (n - m)) => (volume : Measure ℝ)) r'
          have hm' : νk.map ec = ((μA (Bk k)) • μB).map ec := by
            rw [Measure.map_smul, (show μB.map ec = _ from hmp_c.map_eq)]
            calc νk.map ec = (μA (Bk k)) • ((μA (Bk k))⁻¹ • (νk.map ec)) := by
                  rw [smul_smul, ENNReal.mul_inv_cancel hk0 (hBk_fin k), one_smul]
              _ = _ := by rw [hsc]; rfl
          rw [show νk = (νk.map ec).map ec.symm by
              rw [Measure.map_map ec.symm.continuous.measurable hmec,
                show (⇑ec.symm ∘ ⇑ec) = id from funext ec.symm_apply_apply, Measure.map_id],
            hm', Measure.map_map ec.symm.continuous.measurable hmec,
            show (⇑ec.symm ∘ ⇑ec) = id from funext ec.symm_apply_apply, Measure.map_id]
      have hv := congrArg (fun μ => μ t') hνk_eq
      simp only [νk, Measure.map_apply measurable_snd ht',
        Measure.restrict_apply (measurable_snd ht'), Measure.smul_apply, smul_eq_mul] at hv
      rwa [show Prod.snd ⁻¹' t' ∩ (Bk k ×ˢ Set.univ) = Bk k ×ˢ t' by ext ⟨a, b⟩; simp [and_comm]] at hv
    by_cases ht0 : μB t' = 0
    · have hS_univ : (Set.univ.pi fun _ : Fin m => Set.univ.pi fun _ : Fin m => (Set.univ : Set ℝ)) = Set.univ := by
        ext M; simp
      have hnull : (volume.map splitAB) (Set.univ ×ˢ t') = 0 := by
        have := hbox_gen (fun _ _ => Set.univ) (fun _ _ => MeasurableSet.univ)
        rwa [hS_univ, ht0, mul_zero] at this
      have hle := measure_mono (μ := volume.map splitAB) (Set.prod_mono_left (Set.subset_univ s) : s ×ˢ t' ⊆ _)
      rw [hnull, nonpos_iff_eq_zero] at hle
      rw [hle, ht0, mul_zero]
    · let ν₂ : Measure (Mat m m) := (Measure.restrict (volume.map splitAB) (Set.univ ×ˢ t')).map Prod.fst
      let ea := matVecCLE m m
      have hmea : Measurable ea := ea.continuous.measurable
      have hmp_a := measurePreserving_matVecCLE m m
      have hscaled : ((μB t')⁻¹ • (ν₂.map ea)) = Measure.pi (fun _ : Fin (m * m) => (volume : Measure ℝ)) := by
        refine (Measure.pi_eq fun r hr => ?_).symm
        let e := finProdFinEquiv (m := m) (n := m)
        let A : Fin m → Fin m → Set ℝ := fun i p => r (e (i, p))
        have hpreA : ea ⁻¹' Set.univ.pi r = Set.univ.pi fun i => Set.univ.pi fun p => A i p := by
          ext M; simp only [Set.mem_preimage, Set.mem_univ_pi, ea, matVecCLE, A,
            LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk]
          exact ⟨fun h i p => by
              have h1 := h (e (i, p))
              change M (e.symm (e (i, p))).1 (e.symm (e (i, p))).2 ∈ r (e (i, p)) at h1
              rwa [e.symm_apply_apply] at h1,
            fun h l => by
              have h1 := h (e.symm l).1 (e.symm l).2
              change M (e.symm l).1 (e.symm l).2 ∈ r (e (e.symm l)) at h1
              rwa [e.apply_symm_apply] at h1⟩
        have hSA : MeasurableSet (Set.univ.pi fun i => Set.univ.pi fun p => A i p) :=
          MeasurableSet.univ_pi fun i => MeasurableSet.univ_pi fun p => hr _
        have hμA_eq : μA (Set.univ.pi fun i => Set.univ.pi fun p => A i p) =
            ∏ l : Fin (m * m), volume (r l) := by
          rw [← hpreA, ← Measure.map_apply hmea (MeasurableSet.univ_pi hr)]
          rw [(show μA.map ea = _ from hmp_a.map_eq)]
          exact Measure.pi_pi (fun _ : Fin (m * m) => (volume : Measure ℝ)) r
        rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hmea (MeasurableSet.univ_pi hr), hpreA]
        simp only [ν₂, Measure.map_apply measurable_fst hSA,
          Measure.restrict_apply (measurable_fst hSA)]
        have hinter : Prod.fst ⁻¹' (Set.univ.pi fun i => Set.univ.pi fun p => A i p) ∩
            (Set.univ ×ˢ t') = (Set.univ.pi fun i => Set.univ.pi fun p => A i p) ×ˢ t' := by
          ext ⟨a, b⟩; simp
        rw [hinter]
        rw [hbox_gen A (fun i p => hr _), mul_comm (μA _), ← mul_assoc, ENNReal.inv_mul_cancel ht0 ht'_top, one_mul, hμA_eq]
      have heq_map : ν₂.map ea = ((μB t') • μA).map ea := by
        rw [Measure.map_smul, (show μA.map ea = _ from hmp_a.map_eq)]
        calc ν₂.map ea = (μB t') • ((μB t')⁻¹ • (ν₂.map ea)) := by
              rw [smul_smul, ENNReal.mul_inv_cancel ht0 ht'_top, one_smul]
          _ = _ := by rw [hscaled]; rfl
      have hν₂_eq : ν₂ = (μB t') • μA := by
        rw [show ν₂ = (ν₂.map ea).map ea.symm by
            rw [Measure.map_map ea.symm.continuous.measurable hmea,
              show (⇑ea.symm ∘ ⇑ea) = id from funext ea.symm_apply_apply, Measure.map_id],
          heq_map, Measure.map_map ea.symm.continuous.measurable hmea,
          show (⇑ea.symm ∘ ⇑ea) = id from funext ea.symm_apply_apply, Measure.map_id]
      have hval := congrArg (fun μ => μ s) hν₂_eq
      simp only [ν₂, Measure.map_apply measurable_fst hs,
        Measure.restrict_apply (measurable_fst hs), Measure.smul_apply, smul_eq_mul] at hval
      rwa [show Prod.fst ⁻¹' s ∩ (Set.univ ×ˢ t') = s ×ˢ t' by ext ⟨a, b⟩; simp, mul_comm] at hval
  -- Exhaust arbitrary measurable `t` by bounded sets `t_k = t ∩ [-k, k]^{m(n-m)}`
  let tk : ℕ → Set (Mat m (n - m)) := fun k =>
    t ∩ Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-(k : ℝ)) k
  have htk_mono : Monotone tk := fun k₁ k₂ hk M ⟨hMt, hMb⟩ =>
    ⟨hMt, fun i _ q _ => by
      have hk' : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
      have hb := hMb i (Set.mem_univ _) q (Set.mem_univ _)
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  have htk_union : (⋃ k : ℕ, tk k) = t := by
    ext N; constructor
    · rintro ⟨_, ⟨k, rfl⟩, hNt, _⟩; exact hNt
    · intro hNt
      obtain ⟨k, hk⟩ := exists_nat_ge (∑ i : Fin m, ∑ q : Fin (n - m), |N i q|)
      refine Set.mem_iUnion.mpr ⟨k, hNt, fun i _ q _ => abs_le.mp (le_trans (le_trans
        (Finset.single_le_sum (fun q' _ => abs_nonneg (N i q')) (Finset.mem_univ q))
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun q' _ => abs_nonneg (N i' q'))
          (Finset.mem_univ i))) hk)⟩
  have htk_fin : ∀ k : ℕ, μB (tk k) ≠ ⊤ := fun k => by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun _ h => h.2))
    change (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin (n - m) => (volume : Measure ℝ)) _ ≠ ⊤
    rw [Measure.pi_pi]; simp_rw [Measure.pi_pi, Real.volume_Icc]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  rw [show s ×ˢ t = ⋃ k : ℕ, s ×ˢ tk k by rw [← Set.prod_iUnion, htk_union],
    Monotone.measure_iUnion (fun k₁ k₂ hk => Set.prod_mono_right (htk_mono hk)),
    ← htk_union, Monotone.measure_iUnion htk_mono, ENNReal.mul_iSup]
  exact iSup_congr fun k => hfin_s (tk k)
    (ht.inter (MeasurableSet.univ_pi fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Icc))
    (htk_fin k)

private lemma add_pt_apply {ι : Type} (u v : ι → ℝ) (i : ι) : (u + v) i = u i + v i := rfl
private lemma smul_pt_apply {ι : Type} (r : ℝ) (u : ι → ℝ) (i : ι) : (r • u) i = r * u i := rfl
private lemma add_mat_apply {a b : ℕ} (M N : Mat a b) (i : Fin a) (j : Fin b) : (M + N) i j = M i j + N i j := rfl
private lemma smul_mat_apply {a b : ℕ} (r : ℝ) (M : Mat a b) (i : Fin a) (j : Fin b) : (r • M) i j = r * M i j := rfl

set_option maxHeartbeats 4000000 in
/-- **Non-Principal Saddle Avoidance (`nonprincipal_saddle_set_volume_zero`)**:
For every non-principal `m`-subset `S ⊆ Fin n` (`S.card = m`, `S ≠ topSet m n`), there exists
an open neighborhood `W_S` of the entire two-cycle manifold `M_S = {c P diag(μ) : P Pᵀ = 1, Pᵀ P = diag(1_S)}`
such that the set of initial matrices `U` whose orbit remains inside `W_S` for all `t : ℕ`
has exact Lebesgue measure **`0`**! -/
theorem nonprincipal_saddle_set_volume_zero {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {c : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hc : 0 < c)
    (hμ : StrictAnti (fun j => k j / (2 - lam j)))
    (S : Finset (Fin n)) (hScard : S.card = m) (hSne : S ≠ topSet m n) :
    let G := polarStepMat (m := m) (n := n) lam k c
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    ∃ W : Set (Mat m n),
      IsOpen W ∧
      (∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
        (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) →
        (fun i j => c * P i j * μ j) ∈ W) ∧
      (volume : Measure (Mat m n)) (⋂ t : ℕ, G^[t] ⁻¹' W) = 0 := by
  intro G μ
  have hb_pos : ∀ j, 0 < 2 - lam j := fun j => by linarith [hlam1 j]
  have hb_lt2 : ∀ j, 2 - lam j < 2 := fun j => by linarith [hlam0 j]
  have hμ_pos : ∀ j, 0 < μ j := fun j => div_pos (hk j) (hb_pos j)
  -- Enumerate `S` and `Sᶜ`
  have hSc_card : (Sᶜ : Finset (Fin n)).card = n - m := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
  let eS : Fin m ≃ {j : Fin n // j ∈ S} :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hScard)).symm
  let eSc : Fin (n - m) ≃ {j : Fin n // j ∉ S} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_coe, hScard])).symm
  let idxS : Fin m → Fin n := fun p => (eS p).1
  let idxC : Fin (n - m) → Fin n := fun q => (eSc q).1
  let lamS : Fin m → ℝ := fun p => lam (idxS p)
  let kS : Fin m → ℝ := fun p => k (idxS p)
  let μS : Fin m → ℝ := fun p => μ (idxS p)
  let lamC : Fin (n - m) → ℝ := fun q => lam (idxC q)
  let kC : Fin (n - m) → ℝ := fun q => k (idxC q)
  let bC : Fin (n - m) → ℝ := fun q => 2 - lamC q
  let μC : Fin (n - m) → ℝ := fun q => μ (idxC q)
  have hμ_ne : ∀ (p : Fin m) (q : Fin (n - m)), μS p ≠ μC q := fun p q h => by
    have hidx : idxS p = idxC q := hμ.injective h
    exact (eSc q).2 (show idxC q ∈ S by rw [← hidx]; exact (eS p).2)
  have hex_exp : ∃ r : Fin m × Fin (n - m), μS r.1 < μC r.2 := by
    have hne_diff : (topSet m n \ S).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hSne (Finset.eq_of_subset_of_card_le hempty (by rw [card_topSet hmn, hScard])).symm
    have hne_in : (S \ topSet m n).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hSne (Finset.eq_of_subset_of_card_le hempty (by rw [card_topSet hmn, hScard]))
    obtain ⟨jt, hjt⟩ := hne_diff
    obtain ⟨ji, hji⟩ := hne_in
    have hlt_val : jt < ji := by
      rw [Finset.mem_sdiff, topSet, Finset.mem_filter] at hjt hji
      have h1 : jt.val < m := hjt.1.2
      have h2 : ¬ji.val < m := fun h => hji.2 ⟨Finset.mem_univ _, h⟩
      exact Fin.mk_lt_mk.mpr (by omega)
    have hμ_lt : μ ji < μ jt := hμ hlt_val
    let p := eS.symm ⟨ji, (Finset.mem_sdiff.mp hji).1⟩
    let q := eSc.symm ⟨jt, (Finset.mem_sdiff.mp hjt).2⟩
    refine ⟨(p, q), ?_⟩
    simpa [μS, μC, idxS, idxC, p, q] using hμ_lt
  -- Column split & join equivalences
  let colEquiv : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    (Equiv.sumCongr eS eSc).trans
      { toFun := fun s => s.elim Subtype.val Subtype.val
        invFun := fun j => if h : j ∈ S then Sum.inl ⟨j, h⟩ else Sum.inr ⟨j, h⟩
        left_inv := fun s => by cases s with | inl a => simp [a.2] | inr b => simp [b.2]
        right_inv := fun j => by by_cases h : j ∈ S <;> simp [h] }
  let splitAB : Mat m n ≃L[ℝ] (Mat m m × Mat m (n - m)) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun U => (fun i p => U i (colEquiv (Sum.inl p)), fun i q => U i (colEquiv (Sum.inr q)))
        invFun := fun ab i j =>
          match colEquiv.symm j with
          | Sum.inl p => ab.1 i p
          | Sum.inr q => ab.2 i q
        left_inv := fun U => by
          funext i j; cases h : colEquiv.symm j with
          | inl p =>
              have hj : colEquiv (Sum.inl p) = j := by rw [← h, Equiv.apply_symm_apply]
              simp [h, hj]
          | inr q =>
              have hj : colEquiv (Sum.inr q) = j := by rw [← h, Equiv.apply_symm_apply]
              simp [h, hj]
        right_inv := fun ab => by
          rcases ab with ⟨A, B⟩
          ext i p
          · simp [colEquiv, (eS p).2]
          · simp [colEquiv, (eSc p).2]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hmp_split : MeasurePreserving splitAB (volume : Measure (Mat m n))
      ((volume : Measure (Mat m m)).prod (volume : Measure (Mat m (n - m)))) :=
    measurePreserving_colSplit S hScard eS eSc
  -- Quotient coordinate spaces: `XSpace = Sym(m) ⊕ Ctr`, `YSpace = Exp` (`q_dim > 0`)
  let SymIdx := {p : Fin m × Fin m // p.1 ≤ p.2}
  let SkewIdx := {p : Fin m × Fin m // p.1 < p.2}
  let CtrIdx := {r : Fin m × Fin (n - m) // μC r.2 < μS r.1}
  let ExpIdx := {r : Fin m × Fin (n - m) // μS r.1 < μC r.2}
  let s_dim := Fintype.card SkewIdx
  let p_dim := Fintype.card (SymIdx ⊕ CtrIdx)
  let q_dim := Fintype.card ExpIdx
  have hq_pos : 0 < q_dim := by
    obtain ⟨r, hr⟩ := hex_exp
    exact Fintype.card_pos_iff.mpr ⟨⟨r, hr⟩⟩
  let eSkew : Fin s_dim ≃ SkewIdx := (Fintype.equivFin SkewIdx).symm
  let eX : Fin p_dim ≃ (SymIdx ⊕ CtrIdx) := (Fintype.equivFin (SymIdx ⊕ CtrIdx)).symm
  let eY : Fin q_dim ≃ ExpIdx := (Fintype.equivFin ExpIdx).symm
  let XSp := Fin p_dim → ℝ
  let YSp := Fin q_dim → ℝ
  let WSp := Fin s_dim → ℝ
  -- Unpack/pack linear maps
  let unpackSkew : WSp →ₗ[ℝ] Mat m m :=
    { toFun := fun w i j =>
        if h1 : i < j then w (eSkew.symm ⟨(i, j), h1⟩)
        else if h2 : j < i then -w (eSkew.symm ⟨(j, i), h2⟩)
        else 0
      map_add' := fun w₁ w₂ => by
        funext i j; rw [add_mat_apply]; by_cases h1 : i < j
        · simp only [h1, ↓reduceDIte]; exact add_pt_apply w₁ w₂ _
        · by_cases h2 : j < i
          · simp only [h1, h2, ↓reduceDIte]; rw [add_pt_apply w₁ w₂ _]; ring
          · simp only [h1, h2, ↓reduceDIte, add_zero]
      map_smul' := fun r w => by
        funext i j; dsimp only [RingHom.id_apply]; rw [smul_mat_apply]; by_cases h1 : i < j
        · simp only [h1, ↓reduceDIte]; exact smul_pt_apply r w _
        · by_cases h2 : j < i
          · simp only [h1, h2, ↓reduceDIte]; rw [smul_pt_apply r w _]; ring
          · simp only [h1, h2, ↓reduceDIte, mul_zero] }
  let unpackH : XSp →ₗ[ℝ] Mat m m :=
    { toFun := fun x i j =>
        if h : i ≤ j then x (eX.symm (Sum.inl ⟨(i, j), h⟩))
        else x (eX.symm (Sum.inl ⟨(j, i), le_of_not_ge h⟩))
      map_add' := fun x₁ x₂ => by funext i j; rw [add_mat_apply]; by_cases h1 : i ≤ j <;> (simp only [h1, ↓reduceDIte]; exact add_pt_apply x₁ x₂ _)
      map_smul' := fun r x => by funext i j; dsimp only [RingHom.id_apply]; rw [smul_mat_apply]; by_cases h1 : i ≤ j <;> (simp only [h1, ↓reduceDIte]; exact smul_pt_apply r x _) }
  let unpackR : (XSp × YSp) →ₗ[ℝ] Mat m (n - m) :=
    { toFun := fun z i j =>
        if h : μC j < μS i then z.1 (eX.symm (Sum.inr ⟨(i, j), h⟩))
        else z.2 (eY.symm ⟨(i, j), lt_of_le_of_ne (le_of_not_gt h) (hμ_ne i j)⟩)
      map_add' := fun z₁ z₂ => by
        funext i j; rw [add_mat_apply]; by_cases h1 : μC j < μS i
        · simp only [h1, ↓reduceDIte]; exact add_pt_apply z₁.1 z₂.1 _
        · simp only [h1, ↓reduceDIte]; exact add_pt_apply z₁.2 z₂.2 _
      map_smul' := fun r z => by
        funext i j; dsimp only [RingHom.id_apply]; rw [smul_mat_apply]; by_cases h1 : μC j < μS i
        · simp only [h1, ↓reduceDIte]; exact smul_pt_apply r z.1 _
        · simp only [h1, ↓reduceDIte]; exact smul_pt_apply r z.2 _ }
  let packXY : (Mat m m × Mat m (n - m)) →ₗ[ℝ] (XSp × YSp) :=
    { toFun := fun HR =>
        (fun a => match eX a with
          | Sum.inl p => HR.1 p.1.1 p.1.2
          | Sum.inr r => HR.2 r.1.1 r.1.2,
         fun b => HR.2 (eY b).1.1 (eY b).1.2)
      map_add' := fun ⟨x1, x2⟩ ⟨y1, y2⟩ => by
        refine Prod.ext (funext fun a => ?_) rfl
        show (match eX a with | Sum.inl p => (x1 + y1) p.1.1 p.1.2 | Sum.inr r => (x2 + y2) r.1.1 r.1.2) =
          (match eX a with | Sum.inl p => x1 p.1.1 p.1.2 | Sum.inr r => x2 r.1.1 r.1.2) +
          (match eX a with | Sum.inl p => y1 p.1.1 p.1.2 | Sum.inr r => y2 r.1.1 r.1.2)
        cases eX a with
        | inl p => exact add_mat_apply x1 y1 p.1.1 p.1.2
        | inr r => exact add_mat_apply x2 y2 r.1.1 r.1.2
      map_smul' := fun r ⟨x1, x2⟩ => by
        refine Prod.ext (funext fun a => ?_) rfl
        show (match eX a with | Sum.inl p => (r • x1) p.1.1 p.1.2 | Sum.inr q => (r • x2) q.1.1 q.1.2) =
          r * (match eX a with | Sum.inl p => x1 p.1.1 p.1.2 | Sum.inr q => x2 q.1.1 q.1.2)
        cases eX a with
        | inl p => exact smul_mat_apply r x1 p.1.1 p.1.2
        | inr q => exact smul_mat_apply r x2 q.1.1 q.1.2 }
  have hunpackH_sym : ∀ x, (O46WidePolarMatrixAe.toMat (unpackH x))ᵀ = O46WidePolarMatrixAe.toMat (unpackH x) := fun x => by
    ext i j; change unpackH x j i = unpackH x i j
    dsimp only [unpackH, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h1 : j ≤ i
    · by_cases h2 : i ≤ j
      · have hij : i = j := le_antisymm h2 h1; subst hij; simp
      · simp [h1, h2]
    · have h2 : i ≤ j := le_of_not_ge h1; simp [h1, h2]
  have hpack_unpack : ∀ z : XSp × YSp, packXY (unpackH z.1, unpackR z) = z := fun z => by
    ext a
    · simp only [packXY, LinearMap.coe_mk, AddHom.coe_mk]
      cases h : eX a with
      | inl p =>
          simp only [unpackH, LinearMap.coe_mk, AddHom.coe_mk, p.2, ↓reduceDIte]
          have : eX.symm (Sum.inl p) = a := by rw [← h, Equiv.symm_apply_apply]
          rw [this]
      | inr r =>
          simp only [unpackR, LinearMap.coe_mk, AddHom.coe_mk, r.2, ↓reduceDIte]
          have : eX.symm (Sum.inr r) = a := by rw [← h, Equiv.symm_apply_apply]
          rw [this]
    · simp only [packXY, unpackR, LinearMap.coe_mk, AddHom.coe_mk]
      have hn : ¬μC (eY a).1.2 < μS (eY a).1.1 := not_lt.mpr (eY a).2.le
      have hsub : (⟨(eY a).1, lt_of_le_of_ne (le_of_not_gt hn) (hμ_ne (eY a).1.1 (eY a).1.2)⟩ : ExpIdx) = eY a := Subtype.ext rfl
      simp only [hn, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
  have hunpack_pack : ∀ H R, (O46WidePolarMatrixAe.toMat H)ᵀ = O46WidePolarMatrixAe.toMat H →
      (unpackH (packXY (H, R)).1, unpackR (packXY (H, R))) = (H, R) := fun H R hH => by
    ext i j
    · simp only [unpackH, packXY, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with hij
      · simp
      · simp; exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i j) hH
    · simp only [unpackR, packXY, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h <;> simp
  -- Reduced step map `redStepXY` and fixed point `z_* = (x_*, 0)`
  let Hstar : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun p => c * μS p)
  have hHstar_spd : IsSPD Hstar :=
    ⟨Matrix.diagonal_transpose _, fun v hv => by
      simp only [dotProduct, Hstar, Matrix.mulVec_diagonal]
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
      rw [show ∑ j, v j * (c * μS j * v j) = ∑ j, c * μS j * v j ^ 2 from
        Finset.sum_congr rfl fun j _ => by ring]
      exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_pos hc (hμ_pos _)).le (sq_nonneg _))
        ⟨i, Finset.mem_univ _, mul_pos (mul_pos hc (hμ_pos _)) (sq_pos_of_ne_zero hi)⟩⟩
  let zstar : XSp × YSp := packXY (O46WidePolarMatrixAe.ofMat Hstar, 0)
  have hzstar_H : O46WidePolarMatrixAe.toMat (unpackH zstar.1) = Hstar :=
    congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.fst (hunpack_pack (O46WidePolarMatrixAe.ofMat Hstar) 0 (Matrix.diagonal_transpose _)))
  have hzstar_R : O46WidePolarMatrixAe.toMat (unpackR zstar) = 0 :=
    congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.snd (hunpack_pack (O46WidePolarMatrixAe.ofMat Hstar) 0 (Matrix.diagonal_transpose _)))
  let StotF : (XSp × YSp) → Matrix (Fin m) (Fin m) ℝ := fun z =>
    let H := O46WidePolarMatrixAe.toMat (unpackH z.1)
    let R := O46WidePolarMatrixAe.toMat (unpackR z)
    H * H + R * Rᵀ
  let MF : (XSp × YSp) → Matrix (Fin m) (Fin m) ℝ := fun z =>
    let H := O46WidePolarMatrixAe.toMat (unpackH z.1)
    let X := spdSqrt (StotF z)
    (-H) * Matrix.diagonal (fun p => 1 - lamS p) + c • (X⁻¹ * H * Matrix.diagonal kS)
  let NF : (XSp × YSp) → Matrix (Fin m) (Fin (n - m)) ℝ := fun z =>
    let R := O46WidePolarMatrixAe.toMat (unpackR z)
    let X := spdSqrt (StotF z)
    (-R) * Matrix.diagonal (fun q => 1 - lamC q) + c • (X⁻¹ * R * Matrix.diagonal kC)
  let Ω_red : Set (XSp × YSp) :=
    {z | (StotF z).det ≠ 0 ∧ ((MF z)ᵀ * MF z).det ≠ 0}
  let redStepXY : (XSp × YSp) → (XSp × YSp) := fun z =>
    if (StotF z).det ≠ 0 ∧ ((MF z)ᵀ * MF z).det ≠ 0 then
      let H' := spdSqrt ((MF z)ᵀ * MF z)
      packXY (O46WidePolarMatrixAe.ofMat H', O46WidePolarMatrixAe.ofMat (H'⁻¹ * (MF z)ᵀ * NF z))
    else z
  have hMTM_quad : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ),
      dotProduct v ((Mᵀ * M).mulVec v) = dotProduct (M.mulVec v) (M.mulVec v) := by
    intro a b M v
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc ∑ i : Fin b, ∑ j : Fin b, ∑ k : Fin a, v i * (M k i * M k j * v j)
        = ∑ i : Fin b, ∑ k : Fin a, ∑ j : Fin b, v i * (M k i * M k j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : Fin a, ∑ i : Fin b, ∑ j : Fin b, v i * (M k i * M k j * v j) := Finset.sum_comm
      _ = ∑ k : Fin a, ∑ i : Fin b, ∑ j : Fin b, M k i * v i * (M k j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => by ring
  have hStot_spd : ∀ z, (StotF z).det ≠ 0 → IsSPD (StotF z) := fun z hdet => by
    refine isSPD_of_symm_psd_det_ne ?_ (fun v => ?_) hdet
    · simp [StotF, Matrix.transpose_add, Matrix.transpose_mul, hunpackH_sym z.1]
    · have h1 : dotProduct v ((O46WidePolarMatrixAe.toMat (unpackH z.1) * O46WidePolarMatrixAe.toMat (unpackH z.1)).mulVec v) =
          dotProduct ((O46WidePolarMatrixAe.toMat (unpackH z.1)).mulVec v) ((O46WidePolarMatrixAe.toMat (unpackH z.1)).mulVec v) := by
        conv_lhs => arg 2; arg 1; arg 1; rw [← hunpackH_sym z.1]
        rw [hMTM_quad]
      have h2 : dotProduct v ((O46WidePolarMatrixAe.toMat (unpackR z) * (O46WidePolarMatrixAe.toMat (unpackR z))ᵀ).mulVec v) =
          dotProduct ((O46WidePolarMatrixAe.toMat (unpackR z))ᵀ.mulVec v) ((O46WidePolarMatrixAe.toMat (unpackR z))ᵀ.mulVec v) := by
        simpa [Matrix.transpose_transpose] using hMTM_quad (O46WidePolarMatrixAe.toMat (unpackR z))ᵀ v
      change 0 ≤ dotProduct v ((O46WidePolarMatrixAe.toMat (unpackH z.1) * O46WidePolarMatrixAe.toMat (unpackH z.1) +
        O46WidePolarMatrixAe.toMat (unpackR z) * (O46WidePolarMatrixAe.toMat (unpackR z))ᵀ).mulVec v)
      rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hMTM_spd : ∀ z, ((MF z)ᵀ * MF z).det ≠ 0 → IsSPD ((MF z)ᵀ * MF z) := fun z hdet => by
    refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) hdet
    rw [hMTM_quad]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hStot_star : StotF zstar = Hstar * Hstar := by
    simp [StotF, hzstar_H, hzstar_R]
  have hX_star : spdSqrt (StotF zstar) = Hstar := by
    rw [hStot_star]
    have hHH_spd : IsSPD (Hstar * Hstar) := by
      rw [show Hstar * Hstar = Matrix.diagonal (fun p => (c * μS p) ^ 2) by
        dsimp only [Hstar]; rw [Matrix.diagonal_mul_diagonal]; congr 1; funext p; ring]
      exact ⟨Matrix.diagonal_transpose _, fun v hv => by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
        rw [show ∑ j, v j * ((c * μS j) ^ 2 * v j) = ∑ j, (c * μS j) ^ 2 * v j ^ 2 from
          Finset.sum_congr rfl fun j _ => by ring]
        exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
          ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero (mul_pos hc (hμ_pos _)).ne') (sq_pos_of_ne_zero hi)⟩⟩
    have hsp := spdSqrt_spec hHH_spd
    exact eq_of_isSPD_sq_eq hsp.1 hHstar_spd hsp.2
  have hHstar_inv : Hstar⁻¹ = Matrix.diagonal (fun p => (c * μS p)⁻¹) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 2; funext p
      exact mul_inv_cancel₀ (mul_pos hc (hμ_pos _)).ne')
  have hM_star : MF zstar = Hstar := by
    simp only [MF, hzstar_H, hX_star, hHstar_inv, Hstar]
    rw [Matrix.neg_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      have hk_eq : kS p = μS p * (2 - lamS p) := by
        dsimp only [kS, μS, lamS, μ]; field_simp [(hb_pos (idxS p)).ne']
      have hc_ne : c ≠ 0 := hc.ne'
      have hμ_ne' : μS p ≠ 0 := (hμ_pos (idxS p)).ne'
      rw [hk_eq]; field_simp [hc_ne, hμ_ne']; ring
    · simp [hpq]
  have hN_star : NF zstar = 0 := by simp [NF, hzstar_R]
  have hzstar_red : zstar ∈ Ω_red := by
    have hdetH : Hstar.det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne'
    refine ⟨?_, ?_⟩
    · rw [hStot_star, Matrix.det_mul]; exact mul_ne_zero hdetH hdetH
    · rw [hM_star, Matrix.diagonal_transpose, Matrix.det_mul]; exact mul_ne_zero hdetH hdetH
  -- Analyticity of `StotF`, `MF`, `NF`, and `redStepXY` at `zstar`
  have hStot_an : AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat (StotF z)) zstar := by
    have hH_an : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackH z.1) r s) zstar := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) r)).comp
        ((unpackH.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ XSp YSp))).analyticAt zstar
    have hR_an : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackR z) r s) zstar := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) r)).comp unpackR.toContinuousLinearMap).analyticAt zstar
    exact analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j =>
      (analyticAt_matMul hH_an hH_an i j).add
        (analyticAt_matMul hR_an (fun r s => hR_an s r) i j)
  have hX_an_at : ∀ z₀, (StotF z₀).det ≠ 0 →
      AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat (spdSqrt (StotF z))) z₀ ∧
      AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat (MF z)) z₀ ∧
      AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat (NF z)) z₀ := by
    intro z₀ hdet0
    have hS0 := hStot_spd z₀ hdet0
    obtain ⟨g, hg_an, hg_ev⟩ := exists_analytic_spdSqrt_branch hS0
    have hSt_an0 : AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat (StotF z)) z₀ := by
      have hH_an : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackH z.1) r s) z₀ := fun r s =>
        (((ContinuousLinearMap.proj (R := ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) r)).comp
          ((unpackH.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ XSp YSp))).analyticAt z₀
      have hR_an : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackR z) r s) z₀ := fun r s =>
        (((ContinuousLinearMap.proj (R := ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) r)).comp unpackR.toContinuousLinearMap).analyticAt z₀
      exact analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j =>
        (analyticAt_matMul hH_an hH_an i j).add
          (analyticAt_matMul hR_an (fun r s => hR_an s r) i j)
    have hcomp := hg_an.comp hSt_an0
    have hev_X : (fun z => O46WidePolarMatrixAe.ofMat (spdSqrt (StotF z))) =ᶠ[𝓝 z₀] fun z => g (O46WidePolarMatrixAe.ofMat (StotF z)) :=
      (hSt_an0.continuousAt.tendsto.eventually hg_ev).mono fun z hz => by
        have hsym : (Matrix.of (O46WidePolarMatrixAe.ofMat (StotF z)))ᵀ =
            Matrix.of (O46WidePolarMatrixAe.ofMat (StotF z)) := by
          change (StotF z)ᵀ = StotF z
          simp [StotF, Matrix.transpose_add, Matrix.transpose_mul, hunpackH_sym z.1]
        exact (hz hsym).symm
    have hX_an := hcomp.congr hev_X.symm
    have hXe : ∀ r s, AnalyticAt ℝ (fun z => spdSqrt (StotF z) r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).analyticAt _).comp hX_an
    have hdetX : (spdSqrt (StotF z₀)).det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det (spdSqrt_spec hS0).2
      rw [Matrix.det_mul, h0, zero_mul] at h; exact hdet0 h.symm
    have hXinv_e : ∀ r s, AnalyticAt ℝ (fun z => (spdSqrt (StotF z))⁻¹ r s) z₀ :=
      fun r s => analyticAt_matInv hXe hdetX r s
    have hH_e : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackH z.1) r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) r)).comp
        ((unpackH.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ XSp YSp))).analyticAt z₀
    have hR_e : ∀ r s, AnalyticAt ℝ (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackR z) r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) r)).comp unpackR.toContinuousLinearMap).analyticAt z₀
    refine ⟨hX_an, ?_, ?_⟩
    · refine analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j => ?_
      have ht1 := analyticAt_matMul
        (f := fun z : XSp × YSp => -O46WidePolarMatrixAe.toMat (unpackH z.1))
        (g := fun _ : XSp × YSp => Matrix.diagonal (fun p => 1 - lamS p))
        (fun r s => (hH_e r s).neg) (fun _ _ => analyticAt_const) i j
      have ht2 := analyticAt_matMul
        (f := fun z : XSp × YSp => (spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackH z.1))
        (g := fun _ : XSp × YSp => Matrix.diagonal kS)
        (fun r s => analyticAt_matMul hXinv_e hH_e r s) (fun _ _ => analyticAt_const) i j
      exact ht1.add (analyticAt_const.mul ht2)
    · refine analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j => ?_
      have ht1 := analyticAt_matMul
        (f := fun z : XSp × YSp => -O46WidePolarMatrixAe.toMat (unpackR z))
        (g := fun _ : XSp × YSp => Matrix.diagonal (fun q => 1 - lamC q))
        (fun r s => (hR_e r s).neg) (fun _ _ => analyticAt_const) i j
      have ht2 := analyticAt_matMul
        (f := fun z : XSp × YSp => (spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackR z))
        (g := fun _ : XSp × YSp => Matrix.diagonal kC)
        (fun r s => analyticAt_matMul hXinv_e hR_e r s) (fun _ _ => analyticAt_const) i j
      exact ht1.add (analyticAt_const.mul ht2)
  have hred_an_at : ∀ z₀ ∈ Ω_red, AnalyticAt ℝ redStepXY z₀ := fun z₀ ⟨hd1, hd2⟩ => by
    obtain ⟨_, hM_an, hN_an⟩ := hX_an_at z₀ hd1
    have hMe : ∀ r s, AnalyticAt ℝ (fun z => MF z r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).analyticAt _).comp hM_an
    have hNe : ∀ r s, AnalyticAt ℝ (fun z => NF z r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) r)).analyticAt _).comp hN_an
    have hMTM_an : AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat ((MF z)ᵀ * MF z)) z₀ :=
      analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j =>
        analyticAt_matMul (fun r s => hMe s r) hMe i j
    have hMTM0 := hMTM_spd z₀ hd2
    obtain ⟨g2, hg2_an, hg2_ev⟩ := exists_analytic_spdSqrt_branch hMTM0
    have hev_H' : (fun z => O46WidePolarMatrixAe.ofMat (spdSqrt ((MF z)ᵀ * MF z))) =ᶠ[𝓝 z₀]
        fun z => g2 (O46WidePolarMatrixAe.ofMat ((MF z)ᵀ * MF z)) :=
      (hMTM_an.continuousAt.tendsto.eventually hg2_ev).mono fun z hz => by
        have hsym : (Matrix.of (O46WidePolarMatrixAe.ofMat ((MF z)ᵀ * MF z)))ᵀ =
            Matrix.of (O46WidePolarMatrixAe.ofMat ((MF z)ᵀ * MF z)) := by
          change ((MF z)ᵀ * MF z)ᵀ = (MF z)ᵀ * MF z
          simp [Matrix.transpose_mul]
        exact (hz hsym).symm
    have hH'_an := (hg2_an.comp hMTM_an).congr hev_H'.symm
    have hH'e : ∀ r s, AnalyticAt ℝ (fun z => spdSqrt ((MF z)ᵀ * MF z) r s) z₀ := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).analyticAt _).comp hH'_an
    have hdetH' : (spdSqrt ((MF z₀)ᵀ * MF z₀)).det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det (spdSqrt_spec hMTM0).2
      rw [Matrix.det_mul, h0, zero_mul] at h; exact hd2 h.symm
    have hH'inv_an : ∀ r s, AnalyticAt ℝ (fun z => (spdSqrt ((MF z)ᵀ * MF z))⁻¹ r s) z₀ :=
      fun r s => analyticAt_matInv hH'e hdetH' r s
    have hR'_an : AnalyticAt ℝ (fun z => O46WidePolarMatrixAe.ofMat ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ * NF z)) z₀ :=
      analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j =>
        analyticAt_matMul (fun r s => analyticAt_matMul hH'inv_an (fun a b => hMe b a) r s) hNe i j
    have hpair_an : AnalyticAt ℝ (fun z =>
        packXY (O46WidePolarMatrixAe.ofMat (spdSqrt ((MF z)ᵀ * MF z)),
                O46WidePolarMatrixAe.ofMat ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ * NF z))) z₀ :=
      (packXY.toContinuousLinearMap.analyticAt _).comp (hH'_an.prod hR'_an)
    have hopen_red : Ω_red ∈ 𝓝 z₀ := by
      have hHe0 : ∀ r s, Continuous (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackH z.1) r s) :=
        fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).comp
          (unpackH.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ XSp YSp))).continuous
      have hRe0 : ∀ r s, Continuous (fun z : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackR z) r s) :=
        fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) r)).comp
          unpackR.toContinuousLinearMap).continuous
      have hSt_cont : Continuous (fun z : XSp × YSp => StotF z) :=
        continuous_pi fun i => continuous_pi fun j => by
          show Continuous fun z : XSp × YSp =>
            (O46WidePolarMatrixAe.toMat (unpackH z.1) * O46WidePolarMatrixAe.toMat (unpackH z.1)) i j +
            (O46WidePolarMatrixAe.toMat (unpackR z) * (O46WidePolarMatrixAe.toMat (unpackR z))ᵀ) i j
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact (continuous_finset_sum Finset.univ fun l _ => (hHe0 i l).mul (hHe0 l j)).add
            (continuous_finset_sum Finset.univ fun q _ => (hRe0 i q).mul (hRe0 j q))
      have hd1_c : ContinuousAt (fun z => (StotF z).det) z₀ :=
        (continuous_id.matrix_det.comp hSt_cont).continuousAt
      have hMTM_e : ∀ r s, ContinuousAt (fun z => ((MF z)ᵀ * MF z) r s) z₀ := fun r s =>
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).continuous.continuousAt).comp
          hMTM_an.continuousAt
      have hd2_c : ContinuousAt (fun z => ((MF z)ᵀ * MF z).det) z₀ :=
        continuous_id.matrix_det.continuousAt.comp
          (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hMTM_e i j)
      exact Filter.inter_mem (hd1_c.preimage_mem_nhds (isOpen_ne.mem_nhds hd1))
        (hd2_c.preimage_mem_nhds (isOpen_ne.mem_nhds hd2))
    exact hpair_an.congr (Filter.mem_of_superset hopen_red fun z hz => (if_pos hz).symm)
  -- Exact diagonal derivative `D : XSp × YSp →L[ℝ] XSp × YSp` at `zstar`
  let eigX : Fin p_dim → ℝ := fun a =>
    match eX a with
    | Sum.inl p => -((μS p.1.1 * (1 - lamS p.1.2) + μS p.1.2 * (1 - lamS p.1.1)) /
        (μS p.1.1 + μS p.1.2))
    | Sum.inr r => 1 + bC r.1.2 * (μC r.1.2 / μS r.1.1 - 1)
  let eigY : Fin q_dim → ℝ := fun b =>
    1 + bC (eY b).1.2 * (μC (eY b).1.2 / μS (eY b).1.1 - 1)
  let Dx : XSp →L[ℝ] XSp := LinearMap.toContinuousLinearMap
    { toFun := fun x a => eigX a * x a
      map_add' := fun x₁ x₂ => by funext a; change eigX a * (x₁ a + x₂ a) = eigX a * x₁ a + eigX a * x₂ a; ring
      map_smul' := fun r x => by funext a; change eigX a * (r * x a) = r * (eigX a * x a); ring }
  let Dy : YSp →L[ℝ] YSp := LinearMap.toContinuousLinearMap
    { toFun := fun y b => eigY b * y b
      map_add' := fun y₁ y₂ => by funext b; change eigY b * (y₁ b + y₂ b) = eigY b * y₁ b + eigY b * y₂ b; ring
      map_smul' := fun r y => by funext b; change eigY b * (r * y b) = r * (eigY b * y b); ring }
  let D : (XSp × YSp) →L[ℝ] (XSp × YSp) := Dx.prodMap Dy
  have hD_fderiv : HasFDerivAt redStepXY D zstar := by
    have hpi_fderiv : ∀ {a b : ℕ} {f : (XSp × YSp) → Mat a b} {L : (XSp × YSp) →L[ℝ] Mat a b},
        (∀ i j, HasFDerivAt (fun z => f z i j)
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b => ℝ) j).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => Fin b → ℝ) i)).comp L) zstar) →
        HasFDerivAt f L zstar := fun h =>
      (hasFDerivAt_pi.mpr fun i => hasFDerivAt_pi.mpr fun j => h i j).congr_fderiv
        (ContinuousLinearMap.ext fun _ => funext fun _ => funext fun _ => rfl)
    let dHL : (XSp × YSp) →L[ℝ] Mat m m :=
      unpackH.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ XSp YSp)
    let dRL : (XSp × YSp) →L[ℝ] Mat m (n - m) := unpackR.toContinuousLinearMap
    have hH_d : HasFDerivAt (fun z : XSp × YSp => unpackH z.1) dHL zstar := dHL.hasFDerivAt
    have hR_d : HasFDerivAt unpackR dRL zstar := dRL.hasFDerivAt
    have hStot_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat (StotF z))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz => O46WidePolarMatrixAe.ofMat (Hstar * O46WidePolarMatrixAe.toMat (dHL dz) + O46WidePolarMatrixAe.toMat (dHL dz) * Hstar)
            map_add' := fun a b => by
              funext i j
              have h : O46WidePolarMatrixAe.toMat (dHL (a + b)) = O46WidePolarMatrixAe.toMat (dHL a) + O46WidePolarMatrixAe.toMat (dHL b) := by
                rw [map_add]; rfl
              change (Hstar * O46WidePolarMatrixAe.toMat (dHL (a + b)) + O46WidePolarMatrixAe.toMat (dHL (a + b)) * Hstar) i j =
                (Hstar * O46WidePolarMatrixAe.toMat (dHL a) + O46WidePolarMatrixAe.toMat (dHL a) * Hstar +
                  (Hstar * O46WidePolarMatrixAe.toMat (dHL b) + O46WidePolarMatrixAe.toMat (dHL b) * Hstar)) i j
              rw [h, Matrix.mul_add, Matrix.add_mul]; simp only [Matrix.add_apply]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]
              have h : O46WidePolarMatrixAe.toMat (dHL (r • a)) = r • O46WidePolarMatrixAe.toMat (dHL a) := by
                rw [map_smul]; rfl
              funext i j
              rw [smul_mat_apply]
              change (Hstar * O46WidePolarMatrixAe.toMat (dHL (r • a)) + O46WidePolarMatrixAe.toMat (dHL (r • a)) * Hstar) i j =
                r * (Hstar * O46WidePolarMatrixAe.toMat (dHL a) + O46WidePolarMatrixAe.toMat (dHL a) * Hstar) i j
              rw [h, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
              rfl }) zstar := by
      have h1 := (((matMulBilin m).hasFDerivAt (x := unpackH zstar.1)).comp zstar hH_d).clm_apply hH_d
      have hRR_d : HasFDerivAt (fun z : XSp × YSp => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat (unpackR z) * (O46WidePolarMatrixAe.toMat (unpackR z))ᵀ))
          (0 : (XSp × YSp) →L[ℝ] Mat m m) zstar := by
        refine hpi_fderiv fun i j => ?_
        have hsum : HasFDerivAt (fun z : XSp × YSp => ∑ l : Fin (n - m), unpackR z i l * unpackR z j l)
            (0 : (XSp × YSp) →L[ℝ] ℝ) zstar := by
          have : ∑ _l : Fin (n - m), (0 : (XSp × YSp) →L[ℝ] ℝ) = 0 := by simp
          rw [← this]
          refine HasFDerivAt.fun_sum fun l _ => ?_
          have p1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) l).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) i)).hasFDerivAt.comp zstar hR_d
          have p2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) l).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) j)).hasFDerivAt.comp zstar hR_d
          refine (p1.mul p2).congr_fderiv ?_
          have h01 : unpackR zstar i l = 0 := congrArg (fun M : Matrix _ _ ℝ => M i l) hzstar_R
          have h02 : unpackR zstar j l = 0 := congrArg (fun M : Matrix _ _ ℝ => M j l) hzstar_R
          apply ContinuousLinearMap.ext; intro dz; simp [h01, h02]
        exact hsum.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
      refine (h1.add hRR_d).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz; funext i j
      change (matMulBilin m (unpackH zstar.1) (dHL dz) + matMulBilin m (dHL dz) (unpackH zstar.1) + 0) i j =
        (Hstar * O46WidePolarMatrixAe.toMat (dHL dz) + O46WidePolarMatrixAe.toMat (dHL dz) * Hstar) i j
      have hH_eq : unpackH zstar.1 = O46WidePolarMatrixAe.ofMat Hstar :=
        funext fun r => funext fun s => congrArg (fun M : Matrix _ _ ℝ => M r s) hzstar_H
      rw [hH_eq]
      simp [matMulBilin, O46WidePolarMatrixAe.toMat, O46WidePolarMatrixAe.ofMat, Matrix.mul_apply]
    have hX_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat (spdSqrt (StotF z))) dHL zstar := by
      have h1 := hasFDerivAt_spdSqrt_comp hStot_d
        (fun z => by simp [StotF, Matrix.transpose_add, Matrix.transpose_mul, hunpackH_sym z.1])
        (hStot_spd zstar hzstar_red.1)
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz; funext i j
      change (sylvesterInvCLM (spdSqrt (StotF zstar))
        (O46WidePolarMatrixAe.ofMat (Hstar * O46WidePolarMatrixAe.toMat (dHL dz) + O46WidePolarMatrixAe.toMat (dHL dz) * Hstar))) i j = dHL dz i j
      rw [hX_star]
      exact congrArg (fun M : Matrix _ _ ℝ => M i j)
        (sylvesterInvCLM_eq_of_eq hHstar_spd rfl)
    have hdetXstar : (spdSqrt (StotF zstar)).det ≠ 0 := by
      rw [hX_star, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne'
    have hXinv_d := hasFDerivAt_matInv_comp hX_d hdetXstar
    -- `dM(dz) = -dH * diag(1 - lamS)`, `dN(dz) = -dR * diag(1 - lamC) + c • Hstar⁻¹ * dR * diag(kC)`
    have hM_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat (MF z))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz => O46WidePolarMatrixAe.ofMat (-(O46WidePolarMatrixAe.toMat (dHL dz) * Matrix.diagonal (fun p => 1 - lamS p)))
            map_add' := fun a b => by
              funext i j; rw [add_mat_apply]
              have h : O46WidePolarMatrixAe.toMat (dHL (a + b)) = O46WidePolarMatrixAe.toMat (dHL a) + O46WidePolarMatrixAe.toMat (dHL b) := by
                rw [map_add]; rfl
              change (-(O46WidePolarMatrixAe.toMat (dHL (a + b)) * Matrix.diagonal (fun p => 1 - lamS p))) i j =
                (-(O46WidePolarMatrixAe.toMat (dHL a) * Matrix.diagonal (fun p => 1 - lamS p))) i j +
                (-(O46WidePolarMatrixAe.toMat (dHL b) * Matrix.diagonal (fun p => 1 - lamS p))) i j
              rw [h, Matrix.add_mul]; simp only [Matrix.neg_apply, Matrix.add_apply]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]; funext i j; rw [smul_mat_apply]
              have h : O46WidePolarMatrixAe.toMat (dHL (r • a)) = r • O46WidePolarMatrixAe.toMat (dHL a) := by
                rw [map_smul]; rfl
              change (-(O46WidePolarMatrixAe.toMat (dHL (r • a)) * Matrix.diagonal (fun p => 1 - lamS p))) i j =
                r * (-(O46WidePolarMatrixAe.toMat (dHL a) * Matrix.diagonal (fun p => 1 - lamS p))) i j
              rw [h, Matrix.smul_mul]; simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring }) zstar := by
      refine hpi_fderiv fun i j => ?_
      have hH_ij := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).hasFDerivAt.comp zstar hH_d
      have hPH_d : HasFDerivAt (fun z => ((spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackH z.1)) i j)
          (0 : (XSp × YSp) →L[ℝ] ℝ) zstar := by
        have hsum : HasFDerivAt (fun z => ∑ l : Fin m, (spdSqrt (StotF z))⁻¹ i l * unpackH z.1 l j)
            (0 : (XSp × YSp) →L[ℝ] ℝ) zstar := by
          have hterm := fun l : Fin m =>
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).hasFDerivAt.comp zstar hXinv_d).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).hasFDerivAt.comp zstar hH_d)
          refine (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm l).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro dz
          simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, ContinuousLinearMap.zero_apply,
            Function.comp_apply, toMat_ofMat, O46WidePolarMatrixAe.ofMat, hX_star]
          have hHstar_z : ∀ l : Fin m, unpackH zstar.1 l j = Hstar l j := fun l =>
            congrArg (fun M : Matrix _ _ ℝ => M l j) hzstar_H
          have hinv_z : ∀ l : Fin m, (O46WidePolarMatrixAe.matInvDerivCLM Hstar⁻¹ (dHL dz)) i l =
              (-(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar⁻¹)) i l := fun l => by
            simp [O46WidePolarMatrixAe.matInvDerivCLM, O46WidePolarMatrixAe.ofMat]
          have htot : (Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) +
              (-(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar⁻¹)) * Hstar) i j = 0 := by
            have hcancel : (-(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar⁻¹)) * Hstar =
                -(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz)) := by
              rw [Matrix.neg_mul, Matrix.mul_assoc,
                Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
                  rw [Matrix.det_diagonal]
                  exact Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne')),
                Matrix.mul_one]
            rw [hcancel, add_neg_cancel]; rfl
          rw [← htot]
          simp only [hHstar_z, hinv_z, Matrix.add_apply, Matrix.mul_apply]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          change Hstar⁻¹ i l * O46WidePolarMatrixAe.toMat (dHL dz) l j +
              Hstar l j * (-(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar⁻¹)) i l =
            Hstar⁻¹ i l * O46WidePolarMatrixAe.toMat (dHL dz) l j +
              (-(Hstar⁻¹ * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar⁻¹)) i l * Hstar l j
          ring
        exact hsum
      have hM_eq : (fun z => O46WidePolarMatrixAe.ofMat (MF z) i j) = fun z =>
          -(unpackH z.1 i j) * (1 - lamS j) +
            c * (((spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackH z.1)) i j) * kS j := by
        funext z
        simp only [MF, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal,
          Matrix.smul_apply, smul_eq_mul, O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat,
          Matrix.of_apply]
        ring
      rw [hM_eq]
      refine ((hH_ij.neg.mul_const (1 - lamS j)).add ((hPH_d.const_mul c).mul_const (kS j))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat, Matrix.neg_apply,
        Matrix.mul_diagonal, Matrix.of_apply]
      ring
    have hN_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat (NF z))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz => O46WidePolarMatrixAe.ofMat (fun i j =>
              (1 + bC j * (μC j / μS i - 1)) * O46WidePolarMatrixAe.toMat (dRL dz) i j)
            map_add' := fun a b => by
              funext i j; rw [add_mat_apply]
              have h : dRL (a + b) i j = dRL a i j + dRL b i j := by rw [map_add]; rfl
              change (1 + bC j * (μC j / μS i - 1)) * dRL (a + b) i j =
                (1 + bC j * (μC j / μS i - 1)) * dRL a i j + (1 + bC j * (μC j / μS i - 1)) * dRL b i j
              rw [h]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]; funext i j; rw [smul_mat_apply]
              have h : dRL (r • a) i j = r * dRL a i j := by rw [map_smul]; rfl
              change (1 + bC j * (μC j / μS i - 1)) * dRL (r • a) i j =
                r * ((1 + bC j * (μC j / μS i - 1)) * dRL a i j)
              rw [h]; ring }) zstar := by
      refine hpi_fderiv fun i j => ?_
      have hR_ij := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) i)).hasFDerivAt.comp zstar hR_d
      have hPR_d : HasFDerivAt (fun z => ((spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackR z)) i j)
          ((c * μS i)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.proj (R := ℝ) i)).comp dRL) zstar := by
        have hsum : HasFDerivAt (fun z => ∑ l : Fin m, (spdSqrt (StotF z))⁻¹ i l * unpackR z l j)
            ((c * μS i)⁻¹ • ((ContinuousLinearMap.proj (R := ℝ) j).comp
              (ContinuousLinearMap.proj (R := ℝ) i)).comp dRL) zstar := by
          have hterm := fun l : Fin m =>
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) l).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).hasFDerivAt.comp zstar hXinv_d).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) j).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) l)).hasFDerivAt.comp zstar hR_d)
          refine (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm l).congr_fderiv ?_
          apply ContinuousLinearMap.ext; intro dz
          simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, Function.comp_apply,
            toMat_ofMat, O46WidePolarMatrixAe.ofMat]
          have h0 : ∀ l : Fin m, unpackR zstar l j = 0 := fun l =>
            congrArg (fun M : Matrix _ _ ℝ => M l j) hzstar_R
          simp only [h0, mul_zero, add_zero, hX_star, hHstar_inv, Matrix.diagonal_apply,
            ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        exact hsum
      have hN_eq : (fun z => O46WidePolarMatrixAe.ofMat (NF z) i j) = fun z =>
          -(unpackR z i j) * (1 - lamC j) +
            c * (((spdSqrt (StotF z))⁻¹ * O46WidePolarMatrixAe.toMat (unpackR z)) i j) * kC j := by
        funext z
        simp only [NF, Matrix.add_apply, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal,
          Matrix.smul_apply, smul_eq_mul, O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat,
          Matrix.of_apply]
        ring
      rw [hN_eq]
      refine ((hR_ij.neg.mul_const (1 - lamC j)).add ((hPR_d.const_mul c).mul_const (kC j))).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, O46WidePolarMatrixAe.ofMat]
      have hk_eq : kC j = μC j * bC j := by
        dsimp only [kC, μC, bC, lamC, μ]; field_simp [(hb_pos (idxC j)).ne']
      rw [hk_eq]
      have hμ_ne0 : μS i ≠ 0 := (hμ_pos _).ne'
      have hc0 : c ≠ 0 := hc.ne'
      change (1 - lamC j) * -dRL dz i j + μC j * bC j * (c * ((c * μS i)⁻¹ * dRL dz i j)) =
        (1 + bC j * (μC j / μS i - 1)) * O46WidePolarMatrixAe.toMat (dRL dz) i j
      have hd : O46WidePolarMatrixAe.toMat (dRL dz) i j = dRL dz i j := rfl
      rw [hd]; dsimp only [bC] at *; field_simp [hc0, hμ_ne0]; ring
    -- `MTM' = -(Hstar * dH * diag(1 - lamS) + diag(1 - lamS) * dH * Hstar)`
    have hMTM_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat ((MF z)ᵀ * MF z))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz =>
              let E := O46WidePolarMatrixAe.toMat (dHL dz)
              let Dlam := Matrix.diagonal (fun p => 1 - lamS p)
              O46WidePolarMatrixAe.ofMat (-(Hstar * E * Dlam + Dlam * E * Hstar))
            map_add' := fun a b => by
              funext i j; rw [add_mat_apply]
              let Dlam := Matrix.diagonal (fun p => 1 - lamS p)
              have h : O46WidePolarMatrixAe.toMat (dHL (a + b)) = O46WidePolarMatrixAe.toMat (dHL a) + O46WidePolarMatrixAe.toMat (dHL b) := by
                rw [map_add]; rfl
              change (-(Hstar * O46WidePolarMatrixAe.toMat (dHL (a + b)) * Dlam + Dlam * O46WidePolarMatrixAe.toMat (dHL (a + b)) * Hstar)) i j =
                (-(Hstar * O46WidePolarMatrixAe.toMat (dHL a) * Dlam + Dlam * O46WidePolarMatrixAe.toMat (dHL a) * Hstar)) i j +
                (-(Hstar * O46WidePolarMatrixAe.toMat (dHL b) * Dlam + Dlam * O46WidePolarMatrixAe.toMat (dHL b) * Hstar)) i j
              rw [h]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.neg_apply, Matrix.add_apply]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]; funext i j; rw [smul_mat_apply]
              let Dlam := Matrix.diagonal (fun p => 1 - lamS p)
              have h : O46WidePolarMatrixAe.toMat (dHL (r • a)) = r • O46WidePolarMatrixAe.toMat (dHL a) := by
                rw [map_smul]; rfl
              change (-(Hstar * O46WidePolarMatrixAe.toMat (dHL (r • a)) * Dlam + Dlam * O46WidePolarMatrixAe.toMat (dHL (r • a)) * Hstar)) i j =
                r * (-(Hstar * O46WidePolarMatrixAe.toMat (dHL a) * Dlam + Dlam * O46WidePolarMatrixAe.toMat (dHL a) * Hstar)) i j
              rw [h]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.neg_apply, Matrix.add_apply,
                Matrix.smul_apply, smul_eq_mul]; ring }) zstar := by
      refine hpi_fderiv fun i j => ?_
      show HasFDerivAt (fun z => ∑ l : Fin m, MF z l i * MF z l j) _ zstar
      have hterm := fun l : Fin m =>
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).hasFDerivAt.comp zstar hM_d).mul
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).hasFDerivAt.comp zstar hM_d)
      refine (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm l).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, O46WidePolarMatrixAe.ofMat, hM_star]
      have hdH_sym : ∀ a b, dHL dz b a = dHL dz a b := fun a b =>
        congrArg (fun M : Matrix _ _ ℝ => M a b) (hunpackH_sym dz.1)
      simp only [Hstar, Matrix.diagonal_apply, Matrix.neg_apply, Matrix.add_apply,
        Matrix.mul_diagonal, Matrix.diagonal_mul, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
      rw [hdH_sym i j]
      ring
    have hH'_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat (spdSqrt ((MF z)ᵀ * MF z)))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz => O46WidePolarMatrixAe.ofMat (fun p q =>
              -((μS p * (1 - lamS q) + μS q * (1 - lamS p)) / (μS p + μS q)) * O46WidePolarMatrixAe.toMat (dHL dz) p q)
            map_add' := fun a b => by
              funext i j; rw [add_mat_apply]
              have h : dHL (a + b) i j = dHL a i j + dHL b i j := by rw [map_add]; rfl
              change -((μS i * (1 - lamS j) + μS j * (1 - lamS i)) / (μS i + μS j)) * dHL (a + b) i j =
                -((μS i * (1 - lamS j) + μS j * (1 - lamS i)) / (μS i + μS j)) * dHL a i j +
                -((μS i * (1 - lamS j) + μS j * (1 - lamS i)) / (μS i + μS j)) * dHL b i j
              rw [h]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]; funext i j; rw [smul_mat_apply]
              have h : dHL (r • a) i j = r * dHL a i j := by rw [map_smul]; rfl
              change -((μS i * (1 - lamS j) + μS j * (1 - lamS i)) / (μS i + μS j)) * dHL (r • a) i j =
                r * (-((μS i * (1 - lamS j) + μS j * (1 - lamS i)) / (μS i + μS j)) * dHL a i j)
              rw [h]; ring }) zstar := by
      have h1 := hasFDerivAt_spdSqrt_comp hMTM_d
        (fun z => by change ((MF z)ᵀ * MF z)ᵀ = (MF z)ᵀ * MF z; rw [Matrix.transpose_mul, Matrix.transpose_transpose])
        (hMTM_spd zstar hzstar_red.2)
      refine h1.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz; funext p q
      have hX2 : spdSqrt ((MF zstar)ᵀ * MF zstar) = Hstar := by
        rw [hM_star, Matrix.diagonal_transpose]; exact hStot_star ▸ hX_star
      simp only [toMat_ofMat, hX2]
      change (sylvesterInvCLM Hstar (O46WidePolarMatrixAe.ofMat (-(Hstar * O46WidePolarMatrixAe.toMat (dHL dz) * Matrix.diagonal (fun p => 1 - lamS p) + Matrix.diagonal (fun p => 1 - lamS p) * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar)))) p q = -((μS p * (1 - lamS q) + μS q * (1 - lamS p)) / (μS p + μS q)) * O46WidePolarMatrixAe.toMat (dHL dz) p q
      let target : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun a b =>
        -((μS a * (1 - lamS b) + μS b * (1 - lamS a)) / (μS a + μS b)) * O46WidePolarMatrixAe.toMat (dHL dz) a b
      have hsylv : Hstar * target + target * Hstar =
          -(Hstar * O46WidePolarMatrixAe.toMat (dHL dz) * Matrix.diagonal (fun a => 1 - lamS a) +
            Matrix.diagonal (fun a => 1 - lamS a) * O46WidePolarMatrixAe.toMat (dHL dz) * Hstar) := by
        ext a b
        simp only [Hstar, target, Matrix.add_apply, Matrix.neg_apply, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Matrix.of_apply]
        have hpos : μS a + μS b ≠ 0 := (add_pos (hμ_pos _) (hμ_pos _)).ne'
        field_simp [hpos]; ring
      exact congrArg (fun M : Matrix _ _ ℝ => M p q) (sylvesterInvCLM_eq_of_eq hHstar_spd hsylv)
    have hdetH'star : (spdSqrt ((MF zstar)ᵀ * MF zstar)).det ≠ 0 := by
      rw [hM_star, Matrix.diagonal_transpose, show spdSqrt (Hstar * Hstar) = Hstar from hStot_star ▸ hX_star,
        Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne'
    have hH'inv_d := hasFDerivAt_matInv_comp hH'_d hdetH'star
    have hR'_d : HasFDerivAt (fun z => O46WidePolarMatrixAe.ofMat ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ * NF z))
        (LinearMap.toContinuousLinearMap
          { toFun := fun dz => O46WidePolarMatrixAe.ofMat (fun i j =>
              (1 + bC j * (μC j / μS i - 1)) * O46WidePolarMatrixAe.toMat (dRL dz) i j)
            map_add' := fun a b => by
              funext i j; rw [add_mat_apply]
              have h : dRL (a + b) i j = dRL a i j + dRL b i j := by rw [map_add]; rfl
              change (1 + bC j * (μC j / μS i - 1)) * dRL (a + b) i j =
                (1 + bC j * (μC j / μS i - 1)) * dRL a i j + (1 + bC j * (μC j / μS i - 1)) * dRL b i j
              rw [h]; ring
            map_smul' := fun (r : ℝ) a => by
              dsimp only [RingHom.id_apply]; funext i j; rw [smul_mat_apply]
              have h : dRL (r • a) i j = r * dRL a i j := by rw [map_smul]; rfl
              change (1 + bC j * (μC j / μS i - 1)) * dRL (r • a) i j =
                r * ((1 + bC j * (μC j / μS i - 1)) * dRL a i j)
              rw [h]; ring }) zstar := by
      refine hpi_fderiv fun i j => ?_
      show HasFDerivAt (fun z => ∑ l : Fin m, ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ) i l * NF z l j) _ zstar
      have hterm := fun l : Fin m =>
        let p1 : HasFDerivAt (fun z => ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ) i l)
            (fderiv ℝ (fun z => ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ) i l) zstar) zstar :=
          ((HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).hasFDerivAt.comp zstar hH'inv_d).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) r).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).hasFDerivAt.comp zstar hM_d)).differentiableAt).hasFDerivAt
        let p2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) l)).hasFDerivAt.comp zstar hN_d
        p1.mul p2
      refine (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hterm l).congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro dz
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, O46WidePolarMatrixAe.ofMat]
      have hN0 : ∀ l : Fin m, NF zstar l j = 0 := fun l =>
        congrArg (fun M : Matrix _ _ ℝ => M l j) hN_star
      have hX2 : spdSqrt ((MF zstar)ᵀ * MF zstar) = Hstar := by
        rw [hM_star, Matrix.diagonal_transpose]; exact hStot_star ▸ hX_star
      have hprod_id : (spdSqrt ((MF zstar)ᵀ * MF zstar))⁻¹ * (MF zstar)ᵀ = 1 := by
        rw [hX2, hM_star, Matrix.diagonal_transpose]
        exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
          rw [Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne'))
      simp only [hN0, mul_zero, add_zero, hprod_id, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
    -- Combine into `packXY` and match diagonal `D = Dx.prodMap Dy`
    have hpack_d := (packXY.toContinuousLinearMap.hasFDerivAt).comp zstar (hH'_d.prodMk hR'_d)
    have hev_red : redStepXY =ᶠ[𝓝 zstar]
        fun z => packXY (O46WidePolarMatrixAe.ofMat (spdSqrt ((MF z)ᵀ * MF z)),
                         O46WidePolarMatrixAe.ofMat ((spdSqrt ((MF z)ᵀ * MF z))⁻¹ * (MF z)ᵀ * NF z)) := by
      have hopen : Ω_red ∈ 𝓝 zstar := by
        obtain ⟨_, hM_an, _⟩ := hX_an_at zstar hzstar_red.1
        have hSt_e : ∀ i j, ContinuousAt (fun z => StotF z i j) zstar := fun i j =>
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).continuous.continuousAt).comp
            hStot_an.continuousAt
        have hM_e : ∀ r s, ContinuousAt (fun z => MF z r s) zstar := fun r s =>
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).continuous.continuousAt).comp
            hM_an.continuousAt
        have hSt_c : ContinuousAt (fun z => (StotF z).det) zstar :=
          continuous_id.matrix_det.continuousAt.comp
            (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hSt_e i j)
        have hMTM_c : ContinuousAt (fun z => ((MF z)ᵀ * MF z).det) zstar :=
          continuous_id.matrix_det.continuousAt.comp
            (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
              rw [ContinuousAt]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
              exact tendsto_finset_sum Finset.univ fun l _ => (hM_e l i).mul (hM_e l j))
        exact Filter.inter_mem (hSt_c.preimage_mem_nhds (isOpen_ne.mem_nhds hzstar_red.1))
          (hMTM_c.preimage_mem_nhds (isOpen_ne.mem_nhds hzstar_red.2))
      filter_upwards [hopen] with z hz
      exact if_pos hz
    refine (hpack_d.congr_of_eventuallyEq hev_red).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro dz
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · simp only [ContinuousLinearMap.comp_apply, D, Dx, Dy, packXY, eigX,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
      change (match eX a with
        | Sum.inl p => -((μS p.1.1 * (1 - lamS p.1.2) + μS p.1.2 * (1 - lamS p.1.1)) / (μS p.1.1 + μS p.1.2)) * unpackH dz.1 p.1.1 p.1.2
        | Sum.inr r => (1 + bC r.1.2 * (μC r.1.2 / μS r.1.1 - 1)) * unpackR dz r.1.1 r.1.2) =
        (match eX a with
        | Sum.inl p => -((μS p.1.1 * (1 - lamS p.1.2) + μS p.1.2 * (1 - lamS p.1.1)) / (μS p.1.1 + μS p.1.2))
        | Sum.inr r => 1 + bC r.1.2 * (μC r.1.2 / μS r.1.1 - 1)) * dz.1 a
      cases h : eX a with
      | inl p =>
          simp only [unpackH, LinearMap.coe_mk, AddHom.coe_mk, p.2, ↓reduceDIte]
          have : eX.symm (Sum.inl p) = a := by rw [← h, Equiv.symm_apply_apply]
          rw [this]
      | inr r =>
          simp only [unpackR, LinearMap.coe_mk, AddHom.coe_mk, r.2, ↓reduceDIte]
          have : eX.symm (Sum.inr r) = a := by rw [← h, Equiv.symm_apply_apply]
          rw [this]
    · simp only [ContinuousLinearMap.comp_apply, D, Dx, Dy, packXY, eigY,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        O46WidePolarMatrixAe.ofMat, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
      change (1 + bC (eY a).1.2 * (μC (eY a).1.2 / μS (eY a).1.1 - 1)) * unpackR dz (eY a).1.1 (eY a).1.2 =
        (1 + bC (eY a).1.2 * (μC (eY a).1.2 / μS (eY a).1.1 - 1)) * dz.2 a
      simp only [unpackR, LinearMap.coe_mk, AddHom.coe_mk]
      have hn : ¬μC (eY a).1.2 < μS (eY a).1.1 := not_lt.mpr (eY a).2.le
      have hsub : (⟨(eY a).1, lt_of_le_of_ne (le_of_not_gt hn) (hμ_ne (eY a).1.1 (eY a).1.2)⟩ : ExpIdx) = eY a := Subtype.ext rfl
      simp only [hn, ↓reduceDIte, hsub, Equiv.symm_apply_apply]
  -- Spectral gap `ρ < 1 < ν` and cone-Tonelli radius `r > 0`
  have heigX_lt1 : ∀ a : Fin p_dim, |eigX a| < 1 := fun a => by
    dsimp only [eigX]
    cases eX a with
    | inl p =>
        rw [abs_neg, abs_of_pos (div_pos
          (add_pos (mul_pos (hμ_pos _) (by linarith [hlam1 (idxS p.1.2)]))
                   (mul_pos (hμ_pos _) (by linarith [hlam1 (idxS p.1.1)])))
          (add_pos (hμ_pos _) (hμ_pos _)))]
        rw [div_lt_one (add_pos (hμ_pos _) (hμ_pos _))]
        nlinarith [hμ_pos (idxS p.1.1), hμ_pos (idxS p.1.2), hlam0 (idxS p.1.1), hlam0 (idxS p.1.2)]
    | inr r =>
        rw [abs_lt]
        have hrat_pos : 0 < μC r.1.2 / μS r.1.1 := div_pos (hμ_pos _) (hμ_pos _)
        have hrat_lt1 : μC r.1.2 / μS r.1.1 < 1 := (div_lt_one (hμ_pos _)).mpr r.2
        constructor <;> nlinarith [hb_pos (idxC r.1.2), hb_lt2 (idxC r.1.2)]
  have heigY_gt1 : ∀ b : Fin q_dim, 1 < |eigY b| := fun b => by
    dsimp only [eigY]
    have hrat_gt1 : 1 < μC (eY b).1.2 / μS (eY b).1.1 := (one_lt_div (hμ_pos _)).mpr (eY b).2
    have hgt : 1 < 1 + bC (eY b).1.2 * (μC (eY b).1.2 / μS (eY b).1.1 - 1) := by
      nlinarith [hb_pos (idxC (eY b).1.2)]
    rwa [abs_of_pos (by linarith)]
  let ρ : ℝ := if hp : 0 < p_dim then
    Finset.sup' Finset.univ ⟨⟨0, hp⟩, Finset.mem_univ _⟩ (fun a => |eigX a|) else 0
  have hρ_nn : 0 ≤ ρ := by
    dsimp only [ρ]; split_ifs with hp
    · exact le_trans (abs_nonneg _) (Finset.le_sup' (fun a => |eigX a|) (Finset.mem_univ ⟨0, hp⟩))
    · norm_num
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]; split_ifs with hp
    · rw [Finset.sup'_lt_iff]; intro a _; exact heigX_lt1 a
    · norm_num
  have hρ_ge : ∀ a : Fin p_dim, |eigX a| ≤ ρ := fun a => by
    have hp : 0 < p_dim := Nat.zero_lt_of_lt a.isLt
    simp only [ρ, hp, ↓reduceDIte]
    exact Finset.le_sup' (fun a => |eigX a|) (Finset.mem_univ a)
  let ν : ℝ := Finset.inf' Finset.univ ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩ (fun b => |eigY b|)
  have hν_gt1 : 1 < ν := by
    rw [Finset.lt_inf'_iff]; intro b _; exact heigY_gt1 b
  have hν_le : ∀ b : Fin q_dim, ν ≤ |eigY b| := fun b =>
    Finset.inf'_le (fun b => |eigY b|) (Finset.mem_univ b)
  let ε : ℝ := min (1 - ρ) (ν - 1) / 4
  have hε_pos : 0 < ε :=
    div_pos (lt_min (sub_pos.mpr hρ_lt1) (sub_pos.mpr hν_gt1)) (by norm_num)
  let γ : ℝ := ν - 2 * ε
  have hγ_gt1 : 1 < γ := by
    have : ε ≤ (ν - 1) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  have hρ_le_ν : ρ + ε ≤ ν - ε := by
    have h1 : ε ≤ (1 - ρ) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : ε ≤ (ν - 1) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith
  -- Choose `r > 0` so `V = closedBall zstar.1 r ×ˢ closedBall zstar.2 r ⊆ Ω_red` and `‖fderiv - D‖ ≤ ε`
  have hred_cd : ContDiffAt ℝ (1 : WithTop ℕ∞) redStepXY zstar :=
    (hred_an_at zstar hzstar_red).contDiffAt
  have hfderiv_cont : ContinuousAt (fderiv ℝ redStepXY) zstar :=
    hred_cd.continuousAt_fderiv (by norm_num)
  have hfderiv_ev : ∀ᶠ z in 𝓝 zstar, ‖fderiv ℝ redStepXY z - D‖ ≤ ε := by
    have hmem : ∀ᶠ z in 𝓝 zstar, ‖fderiv ℝ redStepXY z - fderiv ℝ redStepXY zstar‖ < ε := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hfderiv_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hε_pos)
    filter_upwards [hmem] with z hz
    rw [hD_fderiv.fderiv] at hz; exact hz.le
  have hdiff_ev : ∀ᶠ z in 𝓝 zstar, DifferentiableAt ℝ redStepXY z :=
    (hred_cd.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hHe_c : ∀ r s, Continuous (fun w : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackH w.1) r s) :=
    fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).comp
      (unpackH.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ XSp YSp))).continuous
  have hRe_c : ∀ r s, Continuous (fun w : XSp × YSp => O46WidePolarMatrixAe.toMat (unpackR w) r s) :=
    fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) r)).comp
      unpackR.toContinuousLinearMap).continuous
  have hSt_cont_all : Continuous (fun w : XSp × YSp => StotF w) :=
    continuous_pi fun i => continuous_pi fun j => by
      show Continuous fun w : XSp × YSp =>
        (O46WidePolarMatrixAe.toMat (unpackH w.1) * O46WidePolarMatrixAe.toMat (unpackH w.1)) i j +
        (O46WidePolarMatrixAe.toMat (unpackR w) * (O46WidePolarMatrixAe.toMat (unpackR w))ᵀ) i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact (continuous_finset_sum Finset.univ fun l _ => (hHe_c i l).mul (hHe_c l j)).add
        (continuous_finset_sum Finset.univ fun q _ => (hRe_c i q).mul (hRe_c j q))
  have hΩ_red_open : IsOpen Ω_red := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hd1, hd2⟩
    obtain ⟨_, hM_an, _⟩ := hX_an_at z hd1
    have hMe_c : ∀ r s, ContinuousAt (fun w => MF w r s) z := fun r s =>
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).continuous.continuousAt).comp
        hM_an.continuousAt
    have hSt_c : ContinuousAt (fun w => (StotF w).det) z :=
      (continuous_id.matrix_det.comp hSt_cont_all).continuousAt
    have hMTM_c : ContinuousAt (fun w => ((MF w)ᵀ * MF w).det) z :=
      continuous_id.matrix_det.continuousAt.comp
        (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
          rw [ContinuousAt]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
          exact tendsto_finset_sum Finset.univ fun l _ => (hMe_c l i).mul (hMe_c l j))
    exact Filter.inter_mem (hSt_c.preimage_mem_nhds (isOpen_ne.mem_nhds hd1))
      (hMTM_c.preimage_mem_nhds (isOpen_ne.mem_nhds hd2))
  have hΩ_red_ev : ∀ᶠ z in 𝓝 zstar, z ∈ Ω_red := hΩ_red_open.mem_nhds hzstar_red
  have hball_ex : ∃ r₀ > 0, Metric.ball zstar r₀ ⊆
      ({z | ‖fderiv ℝ redStepXY z - D‖ ≤ ε} ∩ {z | DifferentiableAt ℝ redStepXY z}) ∩ Ω_red :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (Filter.inter_mem hfderiv_ev hdiff_ev) hΩ_red_ev)
  let r₀ : ℝ := hball_ex.choose
  have hr₀_pos : 0 < r₀ := hball_ex.choose_spec.1
  have hr₀_sub := hball_ex.choose_spec.2
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := by dsimp only [r]; linarith
  let V : Set (XSp × YSp) := Metric.closedBall zstar.1 r ×ˢ Metric.closedBall zstar.2 r
  have hV_sub : V ⊆ Metric.ball zstar r₀ := by
    intro z ⟨h1, h2⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt h1 (by dsimp only [r]; linarith), lt_of_le_of_lt h2 (by dsimp only [r]; linarith)⟩
  have hred_meas : Measurable redStepXY := by
    -- `redStepXY` is continuous on the open set `Ω_red` and `id` outside
    have hcont : ContinuousOn redStepXY Ω_red :=
      fun z hz => (hred_an_at z hz).continuousAt.continuousWithinAt
    refine measurable_of_isOpen fun s hs => ?_
    have hsplit : redStepXY ⁻¹' s = (Ω_red ∩ redStepXY ⁻¹' s) ∪ (Ω_redᶜ ∩ s) := by
      ext z; by_cases hz : z ∈ Ω_red
      · simp [hz]
      · have hfz : redStepXY z = z := by
          change (if (StotF z).det ≠ 0 ∧ ((MF z)ᵀ * MF z).det ≠ 0 then _ else z) = z
          exact if_neg hz
        simp [hz, hfz]
    rw [hsplit]
    exact ((hcont.isOpen_inter_preimage hΩ_red_open hs).measurableSet).union
      (hΩ_red_open.measurableSet.compl.inter hs.measurableSet)
  -- Apply `local_cone_tonelli_null`!
  let K_V : Set (XSp × YSp) := ⋂ t : ℕ, redStepXY^[t] ⁻¹' V
  have hKV_null : (volume : Measure (XSp × YSp)) K_V = 0 := by
    refine local_cone_tonelli_null hq_pos zstar.1 zstar.2 hγ_gt1 redStepXY hred_meas ?_
    intro z hz z' hz' hcone
    have hconv : Convex ℝ V :=
      (convex_closedBall zstar.1 r).prod (convex_closedBall zstar.2 r)
    have hrem : ‖(redStepXY z - D z) - (redStepXY z' - D z')‖ ≤ ε * ‖z - z'‖ := by
      refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun w => redStepXY w - D w)
        (f' := fun w => fderiv ℝ redStepXY w - D)
        (fun w hw => ((hr₀_sub (hV_sub hw)).1.2.hasFDerivAt.sub D.hasFDerivAt).hasFDerivWithinAt)
        (fun w hw => (hr₀_sub (hV_sub hw)).1.1) hz' hz
    have hnorm_z : ‖z - z'‖ = ‖z.2 - z'.2‖ := by
      rw [Prod.norm_def]; exact max_eq_right hcone
    rw [hnorm_z] at hrem
    have hDx_le : ‖Dx (z.1 - z'.1)‖ ≤ ρ * ‖z.2 - z'.2‖ := by
      refine pi_norm_le_iff_of_nonneg (mul_nonneg hρ_nn (norm_nonneg _)) |>.mpr fun a => ?_
      change ‖eigX a * (z.1 a - z'.1 a)‖ ≤ ρ * ‖z.2 - z'.2‖
      rw [norm_mul, Real.norm_eq_abs]
      calc |eigX a| * ‖z.1 a - z'.1 a‖
          ≤ ρ * ‖z.1 - z'.1‖ :=
              mul_le_mul (hρ_ge a) (norm_le_pi_norm (z.1 - z'.1) a) (norm_nonneg _) hρ_nn
        _ ≤ ρ * ‖z.2 - z'.2‖ := mul_le_mul_of_nonneg_left hcone hρ_nn
    have hDy_ge : ν * ‖z.2 - z'.2‖ ≤ ‖Dy (z.2 - z'.2)‖ := by
      have hne_y : (Finset.univ : Finset (Fin q_dim)).Nonempty := ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
      obtain ⟨b, _, hb_max⟩ := Finset.exists_mem_eq_sup' hne_y (fun b : Fin q_dim => ‖(z.2 - z'.2) b‖)
      have hb_eq : ‖z.2 - z'.2‖ = ‖(z.2 - z'.2) b‖ := le_antisymm
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
          have := Finset.le_sup' (fun b : Fin q_dim => ‖(z.2 - z'.2) b‖) (Finset.mem_univ i)
          rwa [hb_max] at this)
        (norm_le_pi_norm (z.2 - z'.2) b)
      rw [hb_eq]
      calc ν * ‖(z.2 - z'.2) b‖
          ≤ |eigY b| * ‖(z.2 - z'.2) b‖ :=
              mul_le_mul_of_nonneg_right (hν_le b) (norm_nonneg _)
        _ = ‖Dy (z.2 - z'.2) b‖ := by
              change |eigY b| * ‖z.2 b - z'.2 b‖ = ‖eigY b * (z.2 b - z'.2 b)‖
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖Dy (z.2 - z'.2)‖ := norm_le_pi_norm (Dy (z.2 - z'.2)) b
    have hr1 : ‖((redStepXY z).1 - (redStepXY z').1) - Dx (z.1 - z'.1)‖ ≤ ε * ‖z.2 - z'.2‖ := by
      calc _ ≤ ‖(redStepXY z - D z) - (redStepXY z' - D z')‖ := by
                have heq : ((redStepXY z).1 - (redStepXY z').1) - Dx (z.1 - z'.1) =
                    ((redStepXY z - D z) - (redStepXY z' - D z')).1 := by
                  ext a
                  change (redStepXY z).1 a - (redStepXY z').1 a - eigX a * (z.1 a - z'.1 a) =
                    ((redStepXY z).1 a - eigX a * z.1 a) - ((redStepXY z').1 a - eigX a * z'.1 a)
                  ring
                rw [heq]; exact le_max_left _ _
        _ ≤ ε * ‖z.2 - z'.2‖ := hrem
    have hr2 : ‖((redStepXY z).2 - (redStepXY z').2) - Dy (z.2 - z'.2)‖ ≤ ε * ‖z.2 - z'.2‖ := by
      calc _ ≤ ‖(redStepXY z - D z) - (redStepXY z' - D z')‖ := by
                have heq : ((redStepXY z).2 - (redStepXY z').2) - Dy (z.2 - z'.2) =
                    ((redStepXY z - D z) - (redStepXY z' - D z')).2 := by
                  ext b
                  change (redStepXY z).2 b - (redStepXY z').2 b - eigY b * (z.2 b - z'.2 b) =
                    ((redStepXY z).2 b - eigY b * z.2 b) - ((redStepXY z').2 b - eigY b * z'.2 b)
                  ring
                rw [heq]; exact le_max_right _ _
        _ ≤ ε * ‖z.2 - z'.2‖ := hrem
    have hΔx_le : ‖(redStepXY z).1 - (redStepXY z').1‖ ≤ (ρ + ε) * ‖z.2 - z'.2‖ := by
      have htri : ‖(redStepXY z).1 - (redStepXY z').1‖ ≤
          ‖Dx (z.1 - z'.1)‖ + ‖((redStepXY z).1 - (redStepXY z').1) - Dx (z.1 - z'.1)‖ := by
        simpa [add_sub_cancel] using norm_add_le (Dx (z.1 - z'.1))
          (((redStepXY z).1 - (redStepXY z').1) - Dx (z.1 - z'.1))
      linarith
    have hΔy_ge : (ν - ε) * ‖z.2 - z'.2‖ ≤ ‖(redStepXY z).2 - (redStepXY z').2‖ := by
      have htri : ‖Dy (z.2 - z'.2)‖ ≤
          ‖(redStepXY z).2 - (redStepXY z').2‖ +
          ‖((redStepXY z).2 - (redStepXY z').2) - Dy (z.2 - z'.2)‖ := by
        calc ‖Dy (z.2 - z'.2)‖
            = ‖((redStepXY z).2 - (redStepXY z').2) -
                (((redStepXY z).2 - (redStepXY z').2) - Dy (z.2 - z'.2))‖ := by
                  rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      linarith
    refine ⟨?_, ?_⟩
    · nlinarith [norm_nonneg (z.2 - z'.2)]
    · nlinarith [norm_nonneg (z.2 - z'.2)]
  -- Define open neighborhood `W` of `M_S` pulling back `V_open = ball zstar.1 r ×ˢ ball zstar.2 r`
  let V_open : Set (XSp × YSp) := Metric.ball zstar.1 r ×ˢ Metric.ball zstar.2 r
  let quotMap : Mat m n → (XSp × YSp) := fun U =>
    let A := O46WidePolarMatrixAe.toMat (splitAB U).1
    let B := O46WidePolarMatrixAe.toMat (splitAB U).2
    let H := spdSqrt (Aᵀ * A)
    packXY (O46WidePolarMatrixAe.ofMat H, O46WidePolarMatrixAe.ofMat (H⁻¹ * Aᵀ * B))
  let W : Set (Mat m n) :=
    {U | (O46WidePolarMatrixAe.toMat (splitAB U).1).det ≠ 0 ∧ quotMap U ∈ V_open}
  have hA_e : ∀ r s, Continuous (fun W' : Mat m n => O46WidePolarMatrixAe.toMat (splitAB W').1 r s) :=
    fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).comp
      ((ContinuousLinearMap.fst ℝ (Mat m m) (Mat m (n - m))).comp splitAB.toContinuousLinearMap)).continuous
  have hB_e : ∀ r s, Continuous (fun W' : Mat m n => O46WidePolarMatrixAe.toMat (splitAB W').2 r s) :=
    fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) r)).comp
      ((ContinuousLinearMap.snd ℝ (Mat m m) (Mat m (n - m))).comp splitAB.toContinuousLinearMap)).continuous
  have hinv_cont_at : ∀ M₀ : Mat m m, (O46WidePolarMatrixAe.toMat M₀).det ≠ 0 →
      ContinuousAt (fun M : Mat m m => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat M)⁻¹) M₀ :=
    fun M₀ hd =>
      (analyticAt_pi_mk' fun i => analyticAt_pi_mk' fun j =>
        analyticAt_matInv (f := fun M : Mat m m => O46WidePolarMatrixAe.toMat M) (fun r s =>
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).analyticAt M₀)) hd i j).continuousAt
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro U ⟨hdetA, hqU⟩
    have hATA_spd : IsSPD ((O46WidePolarMatrixAe.toMat (splitAB U).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB U).1) := by
      refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) (by
        rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hdetA hdetA)
      rw [hMTM_quad]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    obtain ⟨g, hg_an, hg_ev⟩ := exists_analytic_spdSqrt_branch hATA_spd
    have hATA_cont : Continuous (fun W' : Mat m n => O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1)) :=
      continuous_pi fun i => continuous_pi fun j => by
        show Continuous fun W' : Mat m n => ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1) i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact continuous_finset_sum Finset.univ fun l _ => (hA_e l i).mul (hA_e l j)
    have hdetH_U : (spdSqrt ((O46WidePolarMatrixAe.toMat (splitAB U).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB U).1)).det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det (spdSqrt_spec hATA_spd).2
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_mul, Matrix.det_transpose] at h
      exact mul_ne_zero hdetA hdetA h.symm
    have hdet_cont : Continuous (fun W' : Mat m n => (O46WidePolarMatrixAe.toMat (splitAB W').1).det) :=
      continuous_id.matrix_det.comp (continuous_fst.comp splitAB.continuous)
    have hq_cont : ContinuousAt quotMap U := by
      let Gof : Mat m n → Mat m m := fun W' =>
        g (O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1))
      have hg_u : ∀ᶠ W' in 𝓝 U, Gof W' =
          O46WidePolarMatrixAe.ofMat (spdSqrt ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1)) :=
        (hATA_cont.continuousAt.tendsto.eventually hg_ev).mono fun W' hW' => by
          have hsym : (Matrix.of (O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1)))ᵀ =
              Matrix.of (O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1)) := by
            change ((O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ = _
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]; rfl
          exact hW' hsym
      have hH_c : ContinuousAt Gof U := hg_an.continuousAt.comp hATA_cont.continuousAt
      have hdet_g_U : (O46WidePolarMatrixAe.toMat (Gof U)).det ≠ 0 := by
        rw [hg_u.self_of_nhds, toMat_ofMat]; exact hdetH_U
      have hHinv_c : ContinuousAt (fun W' : Mat m n => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat (Gof W'))⁻¹) U :=
        (hinv_cont_at (Gof U) hdet_g_U).comp hH_c
      have hHinv_e : ∀ r s, ContinuousAt (fun W' : Mat m n => (O46WidePolarMatrixAe.toMat (Gof W'))⁻¹ r s) U :=
        fun r s => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) r)).continuous.continuousAt).comp hHinv_c
      have hR_c : ContinuousAt (fun W' : Mat m n =>
          O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat (Gof W'))⁻¹ *
            (O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB W').2)) U := by
        refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
        have hM1 : ∀ s, ContinuousAt (fun W' : Mat m n =>
            ((O46WidePolarMatrixAe.toMat (Gof W'))⁻¹ * (O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ) i s) U :=
          fun s => by
            rw [ContinuousAt]; simp only [Matrix.mul_apply, Matrix.transpose_apply]
            exact tendsto_finset_sum Finset.univ fun l _ => (hHinv_e i l).mul (hA_e s l).continuousAt
        rw [ContinuousAt]; show Filter.Tendsto (fun W' : Mat m n => ∑ l : Fin m,
            ((O46WidePolarMatrixAe.toMat (Gof W'))⁻¹ * (O46WidePolarMatrixAe.toMat (splitAB W').1)ᵀ) i l *
            O46WidePolarMatrixAe.toMat (splitAB W').2 l j) (𝓝 U) (𝓝 _)
        exact tendsto_finset_sum Finset.univ fun l _ => (hM1 l).mul (hB_e l j).continuousAt
      exact (packXY.toContinuousLinearMap.continuous.continuousAt.comp (hH_c.prodMk hR_c)).congr
        (hg_u.mono fun W' hW' => by dsimp only [quotMap, Function.comp_apply]; rw [hW', toMat_ofMat]; rfl)
    exact Filter.inter_mem (hdet_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdetA))
      (hq_cont.preimage_mem_nhds ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hqU))
  -- Show `M_S ⊆ W`
  have hMS_sub : ∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
      (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) →
      (fun i j => c * P i j * μ j) ∈ W := fun P hPPT hPTP => by
    let U : Mat m n := fun i j => c * P i j * μ j
    let A := O46WidePolarMatrixAe.toMat (splitAB U).1
    let B := O46WidePolarMatrixAe.toMat (splitAB U).2
    have hB0 : B = 0 := by
      ext i q
      have hcol : ∑ r : Fin m, P r (idxC q) ^ 2 = 0 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (idxC q) (idxC q)) hPTP
        have hnot : idxC q ∉ S := (eSc q).2
        simpa [Matrix.mul_apply, Matrix.transpose_apply, hnot, sq] using h
      have hp0 : P i (idxC q) = 0 := by
        have hle := Finset.single_le_sum (fun r _ => sq_nonneg (P r (idxC q))) (Finset.mem_univ i)
        exact eq_zero_of_pow_eq_zero (le_antisymm (hcol ▸ hle) (sq_nonneg _))
      simp only [B, splitAB, U, colEquiv, O46WidePolarMatrixAe.toMat, Matrix.of_apply,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk, AddHom.coe_mk,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Matrix.zero_apply]
      dsimp only [idxC] at hp0
      simp [hp0]
    have hATA : Aᵀ * A = Hstar * Hstar := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, A, splitAB, U, colEquiv,
        Hstar, Matrix.diagonal_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hpq_P : ∑ r : Fin m, P r (idxS p) * P r (idxS q) = if p = q then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (idxS p) (idxS q)) hPTP
        have hin : idxS p ∈ S := (eS p).2
        have hiff : idxS p = idxS q ↔ p = q := ⟨fun h => eS.injective (Subtype.ext h), fun h => h ▸ rfl⟩
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, hin, hiff] using h
      have hrew : ∑ r : Fin m, (c * P r (idxS p) * μS p) * (c * P r (idxS q) * μS q) =
          (c * μS p) * (c * μS q) * ∑ r : Fin m, P r (idxS p) * P r (idxS q) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
      change ∑ r : Fin m, (c * P r (idxS p) * μS p) * (c * P r (idxS q) * μS q) = _
      rw [hrew, hpq_P]
      by_cases hpq : p = q <;> simp [hpq]
    have hdetA : A.det ≠ 0 := by
      intro h0
      have h := congrArg Matrix.det hATA
      rw [Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, Matrix.det_mul, Matrix.det_diagonal] at h
      have hpos : (∏ p : Fin m, c * μS p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => (mul_pos hc (hμ_pos _)).ne'
      exact mul_ne_zero hpos hpos h.symm
    have hq_eq : quotMap U = zstar := by
      have hH_eq : spdSqrt (Aᵀ * A) = Hstar := by rw [hATA]; exact hStot_star ▸ hX_star
      simp only [quotMap, A, B, hH_eq, hB0, zstar, Matrix.mul_zero]; rfl
    refine ⟨hdetA, ?_⟩
    rw [hq_eq]; exact ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩
  -- Semi-conjugacy `quotMap (G U) = redStepXY (quotMap U)` on `W ∩ G⁻¹' W`
  have hsemi : ∀ U ∈ W, G U ∈ W → quotMap (G U) = redStepXY (quotMap U) := by
    intro U ⟨hdetA, hqU⟩ ⟨hdetA', _⟩
    let A := O46WidePolarMatrixAe.toMat (splitAB U).1
    let B := O46WidePolarMatrixAe.toMat (splitAB U).2
    have hATA_spd : IsSPD (Aᵀ * A) := by
      refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) (by
        rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hdetA hdetA)
      rw [hMTM_quad]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    let H := spdSqrt (Aᵀ * A)
    let R := H⁻¹ * Aᵀ * B
    have hspH := spdSqrt_spec hATA_spd
    have hdetH : H.det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det hspH.2
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_mul, Matrix.det_transpose] at h
      exact mul_ne_zero hdetA hdetA h.symm
    let O := A * H⁻¹
    have hO2 : Oᵀ * O = 1 := by
      have hHinv_sym : H⁻¹ᵀ = H⁻¹ := (isSPD_inv hspH.1).1
      calc Oᵀ * O = H⁻¹ * (Aᵀ * A) * H⁻¹ := by
            simp only [O, Matrix.transpose_mul, hHinv_sym, Matrix.mul_assoc]
        _ = (H⁻¹ * H) * (H * H⁻¹) := by
            rw [← hspH.2]; simp only [H, Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetH),
                Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetH), Matrix.mul_one]
    have hO1 : O * Oᵀ = 1 := Matrix.mul_eq_one_comm.mp hO2
    have hA_eq : A = O * H := by
      simp only [O, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetH),
        Matrix.mul_one]
    have hB_eq : B = O * R := by
      have hHinv_sym : H⁻¹ᵀ = H⁻¹ := (isSPD_inv hspH.1).1
      calc B = 1 * B := (Matrix.one_mul _).symm
        _ = (O * Oᵀ) * B := by rw [hO1]
        _ = O * (H⁻¹ * Aᵀ * B) := by
            simp only [O, Matrix.transpose_mul, hHinv_sym, Matrix.mul_assoc]
    have hU_full : U ∈ fullRankSet m n := by
      have hgram : O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ = A * Aᵀ + B * Bᵀ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
          O46WidePolarMatrixAe.toMat, Matrix.of_apply]
        rw [← Fintype.sum_equiv colEquiv (fun s => U i (colEquiv s) * U j (colEquiv s))
          (fun l => U i l * U j l) (fun _ => rfl), Fintype.sum_sum_type]
        rfl
      have hspdU : IsSPD (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ) := by
        rw [hgram]
        refine ⟨by simp [Matrix.transpose_add, Matrix.transpose_mul], fun v hv => ?_⟩
        have h1 : dotProduct v ((A * Aᵀ).mulVec v) = dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) := by
          simpa [Matrix.transpose_transpose] using hMTM_quad Aᵀ v
        have h2 : dotProduct v ((B * Bᵀ).mulVec v) = dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) := by
          simpa [Matrix.transpose_transpose] using hMTM_quad Bᵀ v
        rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
        have hATv : Aᵀ.mulVec v ≠ 0 := fun h0 => hv <| by
          calc v = (1 : Matrix _ _ ℝ).mulVec v := (Matrix.one_mulVec v).symm
            _ = ((Aᵀ)⁻¹ * Aᵀ).mulVec v := by
                  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
                    rwa [Matrix.det_transpose]))]
            _ = (Aᵀ)⁻¹.mulVec (Aᵀ.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [h0, Matrix.mulVec_zero]
        obtain ⟨i, hi⟩ : ∃ i, Aᵀ.mulVec v i ≠ 0 := by
          by_contra h; push_neg at h; exact hATv (funext h)
        have hpos : 0 < dotProduct (Aᵀ.mulVec v) (Aᵀ.mulVec v) :=
          Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
        have hBnn : 0 ≤ dotProduct (Bᵀ.mulVec v) (Bᵀ.mulVec v) :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        linarith
      intro h0; obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hpos := hspdU.2 v hv_ne; rw [hv0, dotProduct_zero] at hpos; linarith
    have hz_H : O46WidePolarMatrixAe.toMat (unpackH (quotMap U).1) = H :=
      congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.fst (hunpack_pack (O46WidePolarMatrixAe.ofMat H) (O46WidePolarMatrixAe.ofMat R) hspH.1.1))
    have hz_R : O46WidePolarMatrixAe.toMat (unpackR (quotMap U)) = R :=
      congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.snd (hunpack_pack (O46WidePolarMatrixAe.ofMat H) (O46WidePolarMatrixAe.ofMat R) hspH.1.1))
    have hgram_eq : O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ = O * StotF (quotMap U) * Oᵀ := by
      rw [show StotF (quotMap U) = H * H + R * Rᵀ by simp [StotF, hz_H, hz_R]]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, Matrix.of_apply]
      rw [← Fintype.sum_equiv colEquiv (fun s => U i (colEquiv s) * U j (colEquiv s))
        (fun l => U i l * U j l) (fun _ => rfl), Fintype.sum_sum_type]
      change (A * Aᵀ + B * Bᵀ) i j = (O * (H * H + R * Rᵀ) * Oᵀ) i j
      rw [show A * Aᵀ + B * Bᵀ = O * (H * H + R * Rᵀ) * Oᵀ by
        calc A * Aᵀ + B * Bᵀ = (O * H) * (O * H)ᵀ + (O * R) * (O * R)ᵀ := by rw [← hA_eq, ← hB_eq]
          _ = O * (H * H + R * Rᵀ) * Oᵀ := by
              rw [Matrix.mul_add, Matrix.add_mul]
              rw [Matrix.transpose_mul O H, Matrix.transpose_mul O R, hspH.1.1]
              simp only [H, Matrix.mul_assoc]]
    have hStot_det : (StotF (quotMap U)).det ≠ 0 := by
      intro h0; apply hU_full
      rw [hgram_eq, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul]
    have hX_conj : spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ) = O * spdSqrt (StotF (quotMap U)) * Oᵀ := by
      rw [hgram_eq]; exact spdSqrt_conj_orth hO1 hO2 (hStot_spd _ hStot_det)
    have hXinv_conj : (spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ))⁻¹ =
        O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ := by
      have hspS := spdSqrt_spec (hStot_spd _ hStot_det)
      have hdetS : (spdSqrt (StotF (quotMap U))).det ≠ 0 := by
        intro h0; have h := congrArg Matrix.det hspS.2
        rw [Matrix.det_mul, h0, zero_mul] at h; exact hStot_det h.symm
      rw [hX_conj]
      refine Matrix.inv_eq_right_inv ?_
      calc O * spdSqrt (StotF (quotMap U)) * Oᵀ * (O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ)
          = O * spdSqrt (StotF (quotMap U)) * (Oᵀ * O) * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ := by
              simp only [Matrix.mul_assoc]
        _ = O * (spdSqrt (StotF (quotMap U)) * (spdSqrt (StotF (quotMap U)))⁻¹) * Oᵀ := by
              rw [hO2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetS), Matrix.mul_one, hO1]
    have hcolS : ∀ r p, (Oᵀ * O46WidePolarMatrixAe.toMat U) r (idxS p) = (Oᵀ * A) r p := fun r p => by
      simp only [Matrix.mul_apply]; rfl
    have hcolC : ∀ r q, (Oᵀ * O46WidePolarMatrixAe.toMat U) r (idxC q) = (Oᵀ * B) r q := fun r q => by
      simp only [Matrix.mul_apply]; rfl
    have hA'_eq : O46WidePolarMatrixAe.toMat (splitAB (G U)).1 = -O * MF (quotMap U) := by
      ext i p
      have hPU : ((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxS p) =
          (O * (spdSqrt (StotF (quotMap U)))⁻¹ * H) i p := by
        calc ((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxS p)
            = ((O * (spdSqrt (StotF (quotMap U)))⁻¹) * (Oᵀ * O46WidePolarMatrixAe.toMat U)) i (idxS p) := by
                rw [Matrix.mul_assoc]
          _ = ((O * (spdSqrt (StotF (quotMap U)))⁻¹) * (Oᵀ * A)) i p := by
                simp only [Matrix.mul_apply, hcolS]
          _ = (O * (spdSqrt (StotF (quotMap U)))⁻¹ * H) i p := by
                rw [hA_eq, ← Matrix.mul_assoc Oᵀ O, hO2, Matrix.one_mul]
      have hU_ip : U i (idxS p) = (O * H) i p := congrArg (fun M : Matrix _ _ ℝ => M i p) hA_eq
      have hG_ip : O46WidePolarMatrixAe.toMat (splitAB (G U)).1 i p =
          (1 - lamS p) * U i (idxS p) -
          c * (((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxS p)) * kS p := by
        have hdetU : (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 := hU_full
        change (1 - lam (idxS p)) * U i (idxS p) -
          c * ((if (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 then
            O46WidePolarMatrixAe.ofMat ((spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ))⁻¹ *
              O46WidePolarMatrixAe.toMat U) else 0) i (idxS p)) * k (idxS p) = _
        rw [if_pos hdetU]
        change (1 - lamS p) * U i (idxS p) -
          c * (((spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ))⁻¹ *
            O46WidePolarMatrixAe.toMat U) i (idxS p)) * kS p = _
        rw [hXinv_conj]
      rw [hG_ip, hPU, hU_ip]
      simp only [MF, hz_H, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        ← Matrix.mul_assoc, Matrix.mul_diagonal]
      ring
    have hB'_eq : O46WidePolarMatrixAe.toMat (splitAB (G U)).2 = -O * NF (quotMap U) := by
      ext i q
      have hPU : ((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxC q) =
          (O * (spdSqrt (StotF (quotMap U)))⁻¹ * R) i q := by
        calc ((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxC q)
            = ((O * (spdSqrt (StotF (quotMap U)))⁻¹) * (Oᵀ * O46WidePolarMatrixAe.toMat U)) i (idxC q) := by
                rw [Matrix.mul_assoc]
          _ = ((O * (spdSqrt (StotF (quotMap U)))⁻¹) * (Oᵀ * B)) i q := by
                simp only [Matrix.mul_apply, hcolC]
          _ = (O * (spdSqrt (StotF (quotMap U)))⁻¹ * R) i q := by
                rw [hB_eq, ← Matrix.mul_assoc Oᵀ O, hO2, Matrix.one_mul]
      have hU_iq : U i (idxC q) = (O * R) i q := congrArg (fun M : Matrix _ _ ℝ => M i q) hB_eq
      have hG_iq : O46WidePolarMatrixAe.toMat (splitAB (G U)).2 i q =
          (1 - lamC q) * U i (idxC q) -
          c * (((O * (spdSqrt (StotF (quotMap U)))⁻¹ * Oᵀ) * O46WidePolarMatrixAe.toMat U) i (idxC q)) * kC q := by
        have hdetU : (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 := hU_full
        change (1 - lam (idxC q)) * U i (idxC q) -
          c * ((if (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ).det ≠ 0 then
            O46WidePolarMatrixAe.ofMat ((spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ))⁻¹ *
              O46WidePolarMatrixAe.toMat U) else 0) i (idxC q)) * k (idxC q) = _
        rw [if_pos hdetU]
        change (1 - lamC q) * U i (idxC q) -
          c * (((spdSqrt (O46WidePolarMatrixAe.toMat U * (O46WidePolarMatrixAe.toMat U)ᵀ))⁻¹ *
            O46WidePolarMatrixAe.toMat U) i (idxC q)) * kC q = _
        rw [hXinv_conj]
      rw [hG_iq, hPU, hU_iq]
      simp only [NF, hz_R, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_apply,
        Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
        ← Matrix.mul_assoc, Matrix.mul_diagonal]
      ring
    have hA'TA' : (O46WidePolarMatrixAe.toMat (splitAB (G U)).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB (G U)).1 =
        (MF (quotMap U))ᵀ * MF (quotMap U) := by
      rw [hA'_eq, Matrix.transpose_mul, Matrix.transpose_neg]
      calc (MF (quotMap U))ᵀ * -Oᵀ * (-O * MF (quotMap U))
          = (MF (quotMap U))ᵀ * (Oᵀ * O) * MF (quotMap U) := by
              simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (MF (quotMap U))ᵀ * MF (quotMap U) := by rw [hO2, Matrix.mul_one]
    have hA'TB' : (O46WidePolarMatrixAe.toMat (splitAB (G U)).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB (G U)).2 =
        (MF (quotMap U))ᵀ * NF (quotMap U) := by
      rw [hA'_eq, hB'_eq, Matrix.transpose_mul, Matrix.transpose_neg]
      calc (MF (quotMap U))ᵀ * -Oᵀ * (-O * NF (quotMap U))
          = (MF (quotMap U))ᵀ * (Oᵀ * O) * NF (quotMap U) := by
              simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = (MF (quotMap U))ᵀ * NF (quotMap U) := by rw [hO2, Matrix.mul_one]
    have hMTM_det : ((MF (quotMap U))ᵀ * MF (quotMap U)).det ≠ 0 := by
      rw [← hA'TA', Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hdetA' hdetA'
    have hR'_eq :
        (spdSqrt ((O46WidePolarMatrixAe.toMat (splitAB (G U)).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB (G U)).1))⁻¹ *
          (O46WidePolarMatrixAe.toMat (splitAB (G U)).1)ᵀ * O46WidePolarMatrixAe.toMat (splitAB (G U)).2 =
        (spdSqrt ((MF (quotMap U))ᵀ * MF (quotMap U)))⁻¹ * (MF (quotMap U))ᵀ * NF (quotMap U) := by
      rw [hA'TA', Matrix.mul_assoc, hA'TB', ← Matrix.mul_assoc]
    dsimp only [quotMap, redStepXY]
    rw [if_pos ⟨hStot_det, hMTM_det⟩]
    exact congrArg packXY (Prod.ext (congrArg (fun M => O46WidePolarMatrixAe.ofMat (spdSqrt M)) hA'TA')
      (congrArg O46WidePolarMatrixAe.ofMat hR'_eq))
  -- Pull back `volume K_V = 0` via finite Cayley cover of compact `O(m)`!
  have hsub_K : (⋂ t : ℕ, G^[t] ⁻¹' W) ⊆ {U ∈ W | quotMap U ∈ K_V} := by
    intro U hU
    have hW0 : U ∈ W := Set.mem_iInter.mp hU 0
    refine ⟨hW0, Set.mem_iInter.mpr fun t => ?_⟩
    have hiter : ∀ t : ℕ, redStepXY^[t] (quotMap U) = quotMap (G^[t] U) := by
      intro t; induction t with
      | zero => rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact (hsemi _ (Set.mem_iInter.mp hU t) (by
            have h1 := Set.mem_iInter.mp hU (t + 1)
            rw [Set.mem_preimage, Function.iterate_succ_apply'] at h1
            exact h1)).symm
    rw [Set.mem_preimage, hiter t]
    exact ⟨Metric.ball_subset_closedBall (Set.mem_iInter.mp hU t).2.1,
      Metric.ball_subset_closedBall (Set.mem_iInter.mp hU t).2.2⟩
  refine ⟨W, hW_open, hMS_sub, ?_⟩
  refine measure_mono_null hsub_K ?_
  let OM : Set (Mat m m) := {O | O46WidePolarMatrixAe.toMat O * (O46WidePolarMatrixAe.toMat O)ᵀ = 1}
  have hOM_comp : IsCompact OM := isCompact_stiefel m m
  let cover : Mat m m → Set (Mat m m) := fun Q₀ => {O | (1 + (O46WidePolarMatrixAe.toMat Q₀)ᵀ * O46WidePolarMatrixAe.toMat O).det ≠ 0}
  have hcov_open : ∀ Q₀, IsOpen (cover Q₀) := fun Q₀ => by
    have hO_e : ∀ l j, Continuous (fun O : Mat m m => O l j) := fun l j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).continuous
    exact isOpen_ne.preimage (continuous_id.matrix_det.comp (continuous_pi fun i => continuous_pi fun j => by
      show Continuous fun O : Mat m m => (1 : Matrix (Fin m) (Fin m) ℝ) i j +
        ∑ l : Fin m, (O46WidePolarMatrixAe.toMat Q₀)ᵀ i l * O l j
      exact continuous_const.add (continuous_finset_sum Finset.univ fun l _ =>
        continuous_const.mul (hO_e l j))))
  have hcov_sub : OM ⊆ ⋃ Q₀ ∈ OM, cover Q₀ := fun Q₀ hQ₀ => by
    refine Set.mem_iUnion₂.mpr ⟨Q₀, hQ₀, ?_⟩
    change (1 + (O46WidePolarMatrixAe.toMat Q₀)ᵀ * O46WidePolarMatrixAe.toMat Q₀).det ≠ 0
    rw [orth_mul_eq_of_left_inv hQ₀, show (1 : Matrix (Fin m) (Fin m) ℝ) + 1 = (2 : ℝ) • 1 by
      ext i j; simp; ring, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num)
  obtain ⟨F_cov, hF_sub, hF_fin, hF_cov⟩ :=
    hOM_comp.elim_finite_subcover_image (fun Q₀ _ => hcov_open Q₀) hcov_sub
  -- Chart image for each `Q₀ ∈ F_cov`
  let D_skew : Set WSp := {w | (1 - O46WidePolarMatrixAe.toMat (unpackSkew w)).det ≠ 0}
  let chart : Mat m m → (WSp × (XSp × YSp)) → Mat m n := fun Q₀ wz =>
    let Ω := O46WidePolarMatrixAe.toMat (unpackSkew wz.1)
    let O := O46WidePolarMatrixAe.toMat Q₀ * (1 - Ω)⁻¹ * (1 + Ω)
    let H := O46WidePolarMatrixAe.toMat (unpackH wz.2.1)
    let R := O46WidePolarMatrixAe.toMat (unpackR wz.2)
    splitAB.symm (O46WidePolarMatrixAe.ofMat (O * H), O46WidePolarMatrixAe.ofMat (O * R))
  have hchart_null : ∀ Q₀ : Mat m m,
      (volume : Measure (Mat m n)) (chart Q₀ '' ((D_skew ×ˢ Set.univ) ∩ (Set.univ ×ˢ K_V))) = 0 := by
    intro Q₀
    have hD_open : IsOpen (D_skew ×ˢ (Set.univ : Set (XSp × YSp))) := by
      have hΩ_e : ∀ i j, Continuous (fun w : WSp => O46WidePolarMatrixAe.toMat (unpackSkew w) i j) :=
        fun i j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).comp
          unpackSkew.toContinuousLinearMap).continuous
      exact (isOpen_ne.preimage (continuous_id.matrix_det.comp
        (continuous_pi fun i => continuous_pi fun j => by
          show Continuous fun w : WSp => (1 : Matrix (Fin m) (Fin m) ℝ) i j -
            O46WidePolarMatrixAe.toMat (unpackSkew w) i j
          exact continuous_const.sub (hΩ_e i j)))).prod isOpen_univ
    have hdiff_chart : DifferentiableOn ℝ (chart Q₀) (D_skew ×ˢ Set.univ) := by
      intro wz ⟨hw, _⟩
      let Ωf : (WSp × (XSp × YSp)) → Mat m m := fun u =>
        O46WidePolarMatrixAe.ofMat (1 - O46WidePolarMatrixAe.toMat (unpackSkew u.1))
      have hΩf_d : DifferentiableAt ℝ Ωf wz := by
        exact (differentiableAt_const _).sub
          (unpackSkew.toContinuousLinearMap.differentiableAt.comp wz differentiableAt_fst)
      have hinv_d : DifferentiableAt ℝ (fun u => O46WidePolarMatrixAe.ofMat (O46WidePolarMatrixAe.toMat (Ωf u))⁻¹) wz :=
        (hasFDerivAt_matInv_comp hΩf_d.hasFDerivAt hw).differentiableAt
      have h1add_d : DifferentiableAt ℝ (fun u => O46WidePolarMatrixAe.ofMat (1 + O46WidePolarMatrixAe.toMat (unpackSkew u.1))) wz :=
        (differentiableAt_const _).add
          (unpackSkew.toContinuousLinearMap.differentiableAt.comp wz differentiableAt_fst)
      have hO_d : ∀ i j, DifferentiableAt ℝ (fun u =>
          (O46WidePolarMatrixAe.toMat Q₀ * (1 - O46WidePolarMatrixAe.toMat (unpackSkew u.1))⁻¹ * (1 + O46WidePolarMatrixAe.toMat (unpackSkew u.1))) i j) wz := by
        have hM1 : ∀ r s, DifferentiableAt ℝ (fun u =>
            (O46WidePolarMatrixAe.toMat Q₀ * (O46WidePolarMatrixAe.toMat (Ωf u))⁻¹) r s) wz := fun r s => by
          show DifferentiableAt ℝ (fun u => ∑ l : Fin m,
            O46WidePolarMatrixAe.toMat Q₀ r l * (O46WidePolarMatrixAe.toMat (Ωf u))⁻¹ l s) wz
          exact DifferentiableAt.fun_sum fun l _ =>
            (differentiableAt_const _).mul
              (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) s).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).differentiableAt.comp wz hinv_d)
        intro i j
        show DifferentiableAt ℝ (fun u => ∑ l : Fin m,
          (O46WidePolarMatrixAe.toMat Q₀ * (O46WidePolarMatrixAe.toMat (Ωf u))⁻¹) i l *
          (1 + O46WidePolarMatrixAe.toMat (unpackSkew u.1)) l j) wz
        exact DifferentiableAt.fun_sum fun l _ =>
          (hM1 i l).mul
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) l)).differentiableAt.comp wz h1add_d)
      have hH_d : ∀ i j, DifferentiableAt ℝ (fun u : WSp × (XSp × YSp) => O46WidePolarMatrixAe.toMat (unpackH u.2.1) i j) wz :=
        fun i j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).comp
          (unpackH.toContinuousLinearMap.comp
            ((ContinuousLinearMap.fst ℝ XSp YSp).comp
              (ContinuousLinearMap.snd ℝ WSp (XSp × YSp))))).differentiableAt
      have hR_d : ∀ i j, DifferentiableAt ℝ (fun u : WSp × (XSp × YSp) => O46WidePolarMatrixAe.toMat (unpackR u.2) i j) wz :=
        fun i j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n - m) => ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin (n - m) → ℝ) i)).comp
          (unpackR.toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ WSp (XSp × YSp)))).differentiableAt
      let Of : (WSp × (XSp × YSp)) → Matrix (Fin m) (Fin m) ℝ := fun u =>
        O46WidePolarMatrixAe.toMat Q₀ * (1 - O46WidePolarMatrixAe.toMat (unpackSkew u.1))⁻¹ * (1 + O46WidePolarMatrixAe.toMat (unpackSkew u.1))
      have hOH : DifferentiableAt ℝ (fun u => O46WidePolarMatrixAe.ofMat
          (Of u * O46WidePolarMatrixAe.toMat (unpackH u.2.1))) wz :=
        differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => by
          have heq : (fun u => O46WidePolarMatrixAe.ofMat (Of u * O46WidePolarMatrixAe.toMat (unpackH u.2.1)) i j) =
              fun u => ∑ l : Fin m, Of u i l * O46WidePolarMatrixAe.toMat (unpackH u.2.1) l j := by
            funext u; exact Matrix.mul_apply
          rw [heq]
          exact DifferentiableAt.fun_sum fun l _ => (hO_d i l).mul (hH_d l j)
      have hOR : DifferentiableAt ℝ (fun u => O46WidePolarMatrixAe.ofMat
          (Of u * O46WidePolarMatrixAe.toMat (unpackR u.2))) wz :=
        differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => by
          have heq : (fun u => O46WidePolarMatrixAe.ofMat (Of u * O46WidePolarMatrixAe.toMat (unpackR u.2)) i j) =
              fun u => ∑ l : Fin m, Of u i l * O46WidePolarMatrixAe.toMat (unpackR u.2) l j := by
            funext u; exact Matrix.mul_apply
          rw [heq]
          exact DifferentiableAt.fun_sum fun l _ => (hO_d i l).mul (hR_d l j)
      exact (splitAB.symm.differentiableAt.comp wz (hOH.prodMk hOR)).differentiableWithinAt
    -- Equiv `(WSp × (XSp × YSp)) ≃L[ℝ] (Fin (m * n) → ℝ)` matching dimensions!
    let eSkewSym : (SkewIdx ⊕ SymIdx) ≃ (Fin m × Fin m) :=
      { toFun := fun s => s.elim (fun p => (p.1.2, p.1.1)) (fun p => p.1)
        invFun := fun r => if h : r.2 < r.1 then Sum.inl ⟨(r.2, r.1), h⟩
          else Sum.inr ⟨r, le_of_not_gt h⟩
        left_inv := fun s => by
          cases s with
          | inl p => simp [p.2]
          | inr p => simp [not_lt.mpr p.2]
        right_inv := fun r => by dsimp only; split_ifs <;> rfl }
    let eCtrExp : (CtrIdx ⊕ ExpIdx) ≃ (Fin m × Fin (n - m)) :=
      { toFun := fun s => s.elim Subtype.val Subtype.val
        invFun := fun r => if h : μC r.2 < μS r.1 then Sum.inl ⟨r, h⟩
          else Sum.inr ⟨r, lt_of_le_of_ne (le_of_not_gt h) (hμ_ne r.1 r.2)⟩
        left_inv := fun s => by
          cases s with
          | inl p => simp [p.2]
          | inr p => simp [not_lt.mpr p.2.le]
        right_inv := fun r => by dsimp only; split_ifs <;> rfl }
    let eDim : (SkewIdx ⊕ (SymIdx ⊕ (CtrIdx ⊕ ExpIdx))) ≃ (Fin m × Fin n) :=
      (Equiv.sumAssoc SkewIdx SymIdx (CtrIdx ⊕ ExpIdx)).symm.trans
        ((Equiv.sumCongr eSkewSym eCtrExp).trans
          ((Equiv.prodSumDistrib (Fin m) (Fin m) (Fin (n - m))).symm.trans
            (Equiv.prodCongr (Equiv.refl _) colEquiv)))
    let chTo : (WSp × (XSp × YSp)) → (Fin (m * n) → ℝ) := fun wz l =>
      match eDim.symm (finProdFinEquiv.symm l) with
      | Sum.inl p => wz.1 (eSkew.symm p)
      | Sum.inr (Sum.inl a) => wz.2.1 (eX.symm (Sum.inl a))
      | Sum.inr (Sum.inr (Sum.inl b)) => wz.2.1 (eX.symm (Sum.inr b))
      | Sum.inr (Sum.inr (Sum.inr c')) => wz.2.2 (eY.symm c')
    let eCh : (WSp × (XSp × YSp)) ≃L[ℝ] (Fin (m * n) → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := chTo
          invFun := fun v =>
            (fun i => v (finProdFinEquiv (eDim (Sum.inl (eSkew i)))),
             (fun a => match eX a with
               | Sum.inl p => v (finProdFinEquiv (eDim (Sum.inr (Sum.inl p))))
               | Sum.inr q => v (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inl q))))),
              fun b => v (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inr (eY b))))))))
          left_inv := fun wz => Prod.ext
            (funext fun i => by dsimp only [chTo]; simp)
            (Prod.ext
              (funext fun a => by
                dsimp only [chTo]
                cases h : eX a with
                | inl p =>
                    simp only [Equiv.symm_apply_apply]
                    rw [show eX.symm (Sum.inl p) = a by rw [← h, Equiv.symm_apply_apply]]
                | inr q =>
                    simp only [Equiv.symm_apply_apply]
                    rw [show eX.symm (Sum.inr q) = a by rw [← h, Equiv.symm_apply_apply]])
              (funext fun b => by dsimp only [chTo]; simp))
          right_inv := fun v => funext fun l => by
            dsimp only [chTo]
            have hl : ∀ x, eDim.symm (finProdFinEquiv.symm l) = x →
                finProdFinEquiv (eDim x) = l := fun x hx => by
              rw [← hx, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            cases h : eDim.symm (finProdFinEquiv.symm l) with
            | inl p =>
                simp only [Equiv.apply_symm_apply, hl _ h]
            | inr s => cases s with
              | inl p =>
                  simp only [Equiv.apply_symm_apply, hl _ h]
              | inr t => cases t with
                | inl q =>
                    simp only [Equiv.apply_symm_apply, hl _ h]
                | inr c' =>
                    simp only [Equiv.apply_symm_apply, hl _ h]
          map_add' := fun a b => funext fun l => by
            dsimp only [chTo, Pi.add_apply]
            generalize eDim.symm (finProdFinEquiv.symm l) = u
            cases u with
            | inl _ => rfl
            | inr s => cases s with
              | inl _ => rfl
              | inr t => cases t <;> rfl
          map_smul' := fun r a => funext fun l => by
            dsimp only [chTo, RingHom.id_apply, Pi.smul_apply]
            generalize eDim.symm (finProdFinEquiv.symm l) = u
            cases u with
            | inl _ => rfl
            | inr s => cases s with
              | inl _ => rfl
              | inr t => cases t <;> rfl }
    have hmp_eCh : MeasurePreserving eCh (volume : Measure (WSp × (XSp × YSp)))
        (volume : Measure (Fin (m * n) → ℝ)) := by
      refine ⟨eCh.continuous.measurable, ?_⟩
      symm
      refine Measure.pi_eq fun r_box hr_box => ?_
      let Sw : Fin s_dim → Set ℝ := fun i => r_box (finProdFinEquiv (eDim (Sum.inl (eSkew i))))
      let Sx : Fin p_dim → Set ℝ := fun a => match eX a with
        | Sum.inl p => r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inl p))))
        | Sum.inr q => r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inl q)))))
      let Sy : Fin q_dim → Set ℝ := fun b =>
        r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inr (eY b))))))
      have heCh_eq : ∀ wz l, eCh wz l = chTo wz l := fun _ _ => rfl
      have hpre : eCh ⁻¹' Set.univ.pi r_box =
          (Set.univ.pi Sw) ×ˢ ((Set.univ.pi Sx) ×ˢ (Set.univ.pi Sy)) := by
        ext wz
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
        constructor
        · intro h
          refine ⟨fun i => ?_, fun a => ?_, fun b => ?_⟩
          · have hi := h (finProdFinEquiv (eDim (Sum.inl (eSkew i))))
            rw [heCh_eq] at hi; dsimp only [chTo] at hi
            simpa only [Equiv.symm_apply_apply] using hi
          · cases ha : eX a with
            | inl p =>
                have hx := h (finProdFinEquiv (eDim (Sum.inr (Sum.inl p))))
                rw [heCh_eq] at hx; dsimp only [chTo] at hx
                simp only [Equiv.symm_apply_apply] at hx
                rw [show eX.symm (Sum.inl p) = a by rw [← ha, Equiv.symm_apply_apply]] at hx
                dsimp only [Sx]; rw [ha]; exact hx
            | inr q =>
                have hx := h (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inl q)))))
                rw [heCh_eq] at hx; dsimp only [chTo] at hx
                simp only [Equiv.symm_apply_apply] at hx
                rw [show eX.symm (Sum.inr q) = a by rw [← ha, Equiv.symm_apply_apply]] at hx
                dsimp only [Sx]; rw [ha]; exact hx
          · have hb := h (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inr (eY b))))))
            rw [heCh_eq] at hb; dsimp only [chTo] at hb
            simpa only [Equiv.symm_apply_apply] using hb
        · rintro ⟨hw, hx, hy⟩ l
          rw [heCh_eq]; dsimp only [chTo]
          have hl : ∀ x, eDim.symm (finProdFinEquiv.symm l) = x →
              finProdFinEquiv (eDim x) = l := fun x h' => by
            rw [← h', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          cases h : eDim.symm (finProdFinEquiv.symm l) with
          | inl p =>
              have hi := hw (eSkew.symm p)
              dsimp only [Sw] at hi
              simp only [Equiv.apply_symm_apply] at hi
              rwa [hl _ h] at hi
          | inr s => cases s with
            | inl p =>
                have hi := hx (eX.symm (Sum.inl p))
                dsimp only [Sx] at hi
                simp only [Equiv.apply_symm_apply] at hi
                rwa [hl _ h] at hi
            | inr t => cases t with
              | inl q =>
                  have hi := hx (eX.symm (Sum.inr q))
                  dsimp only [Sx] at hi
                  simp only [Equiv.apply_symm_apply] at hi
                  rwa [hl _ h] at hi
              | inr c' =>
                  have hi := hy (eY.symm c')
                  dsimp only [Sy] at hi
                  simp only [Equiv.apply_symm_apply] at hi
                  rwa [hl _ h] at hi
      rw [Measure.map_apply eCh.continuous.measurable (MeasurableSet.univ_pi hr_box), hpre,
        Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
      change (Measure.pi fun _ : Fin s_dim => (volume : Measure ℝ)) (Set.univ.pi Sw) *
          ((Measure.pi fun _ : Fin p_dim => (volume : Measure ℝ)) (Set.univ.pi Sx) *
           (Measure.pi fun _ : Fin q_dim => (volume : Measure ℝ)) (Set.univ.pi Sy)) =
        ∏ l : Fin (m * n), volume (r_box l)
      rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      rw [← Fintype.prod_equiv finProdFinEquiv (fun ij => volume (r_box (finProdFinEquiv ij)))
            (fun l => volume (r_box l)) (fun _ => rfl),
          ← Fintype.prod_equiv eDim (fun t => volume (r_box (finProdFinEquiv (eDim t))))
            (fun ij => volume (r_box (finProdFinEquiv ij))) (fun _ => rfl),
          Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type]
      have h1 : ∏ i : Fin s_dim, volume (Sw i) =
          ∏ p : SkewIdx, volume (r_box (finProdFinEquiv (eDim (Sum.inl p)))) :=
        Fintype.prod_equiv eSkew _ _ (fun _ => rfl)
      have h2 : ∏ a : Fin p_dim, volume (Sx a) =
          (∏ p : SymIdx, volume (r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inl p)))))) *
          (∏ q : CtrIdx, volume (r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inl q))))))) := by
        rw [Fintype.prod_equiv eX
              (fun a => volume (Sx a))
              (fun u => match u with
                | Sum.inl p => volume (r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inl p)))))
                | Sum.inr q => volume (r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inl q)))))))
              (fun a => by cases ha : eX a <;> simp [Sx, ha]),
            Fintype.prod_sum_type]
      have h3 : ∏ b : Fin q_dim, volume (Sy b) =
          ∏ c' : ExpIdx, volume (r_box (finProdFinEquiv (eDim (Sum.inr (Sum.inr (Sum.inr c')))))) :=
        Fintype.prod_equiv eY _ _ (fun _ => rfl)
      rw [h1, h2, h3, mul_assoc]
    let Z_set : Set (WSp × (XSp × YSp)) := (D_skew ×ˢ Set.univ) ∩ (Set.univ ×ˢ K_V)
    have hZ_null : (volume : Measure (WSp × (XSp × YSp))) Z_set = 0 := by
      have hK_meas : MeasurableSet K_V :=
        MeasurableSet.iInter fun t => (hred_meas.iterate t)
          (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
      refine measure_mono_null Set.inter_subset_right ?_
      rw [Measure.volume_eq_prod, Measure.measure_prod_null (MeasurableSet.univ.prod hK_meas)]
      exact Filter.Eventually.of_forall fun _ => by simpa using hKV_null
    have hZ_vec_null : (volume : Measure (Fin (m * n) → ℝ)) (eCh.symm ⁻¹' Z_set) = 0 := by
      rw [← hmp_eCh.map_eq, Measure.map_apply eCh.continuous.measurable
        (by
          have hK_meas : MeasurableSet K_V :=
            MeasurableSet.iInter fun t => (hred_meas.iterate t)
              (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet)
          have hΩ_e : ∀ i j, Continuous (fun w : WSp => O46WidePolarMatrixAe.toMat (unpackSkew w) i j) :=
            fun i j => (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Fin m → ℝ) i)).comp
              unpackSkew.toContinuousLinearMap).continuous
          have hD_meas : MeasurableSet D_skew :=
            (isOpen_ne.preimage (continuous_id.matrix_det.comp
              (continuous_pi fun i => continuous_pi fun j => by
                show Continuous fun w : WSp => (1 : Matrix (Fin m) (Fin m) ℝ) i j -
                  O46WidePolarMatrixAe.toMat (unpackSkew w) i j
                exact continuous_const.sub (hΩ_e i j)))).measurableSet
          exact eCh.symm.continuous.measurable
            ((hD_meas.prod MeasurableSet.univ).inter (MeasurableSet.univ.prod hK_meas)))]
      have heq_pre : eCh ⁻¹' (eCh.symm ⁻¹' Z_set) = Z_set := by ext w; simp
      rwa [heq_pre]
    let eL := matVecCLE m n
    let g_vec : (Fin (m * n) → ℝ) → (Fin (m * n) → ℝ) := fun v => eL (chart Q₀ (eCh.symm v))
    have hdiff_vec : DifferentiableOn ℝ g_vec (eCh.symm ⁻¹' Z_set) := by
      intro v hv
      have hd := (hdiff_chart.mono Set.inter_subset_left) (eCh.symm v) hv
      exact eL.differentiableAt.comp_differentiableWithinAt _
        (hd.comp v eCh.symm.differentiableWithinAt (fun _ hw => hw))
    have himg_vec := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hdiff_vec hZ_vec_null
    have hpre_img : chart Q₀ '' Z_set = eL ⁻¹' (g_vec '' (eCh.symm ⁻¹' Z_set)) := by
      ext U; constructor
      · rintro ⟨wz, hwz, rfl⟩; exact ⟨eCh wz, by simpa using hwz, by simp [g_vec]⟩
      · rintro ⟨v, hv, hgv⟩
        refine ⟨eCh.symm v, hv, ?_⟩
        exact congrArg eL.symm hgv |> fun h => by simpa [g_vec] using h
    rw [hpre_img]
    exact (measurePreserving_matVecCLE m n).quasiMeasurePreserving.preimage_null himg_vec
  have hcover_W : {U ∈ W | quotMap U ∈ K_V} ⊆
      ⋃ Q₀ ∈ F_cov, chart Q₀ '' ((D_skew ×ˢ Set.univ) ∩ (Set.univ ×ˢ K_V)) := by
    intro U ⟨⟨hdetA, _⟩, hUK⟩
    let A := O46WidePolarMatrixAe.toMat (splitAB U).1
    let B := O46WidePolarMatrixAe.toMat (splitAB U).2
    have hATA_spd : IsSPD (Aᵀ * A) := by
      refine isSPD_of_symm_psd_det_ne (by simp [Matrix.transpose_mul]) (fun v => ?_) (by
        rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hdetA hdetA)
      rw [hMTM_quad]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    let H := spdSqrt (Aᵀ * A)
    let R := H⁻¹ * Aᵀ * B
    have hspH := spdSqrt_spec hATA_spd
    have hdetH : H.det ≠ 0 := by
      intro h0; have h := congrArg Matrix.det hspH.2
      rw [Matrix.det_mul, h0, zero_mul, Matrix.det_mul, Matrix.det_transpose] at h
      exact mul_ne_zero hdetA hdetA h.symm
    let O := A * H⁻¹
    have hO2 : Oᵀ * O = 1 := by
      have hHinv_sym : H⁻¹ᵀ = H⁻¹ := (isSPD_inv hspH.1).1
      calc Oᵀ * O = H⁻¹ * (Aᵀ * A) * H⁻¹ := by
            simp only [O, Matrix.transpose_mul, hHinv_sym, Matrix.mul_assoc]
        _ = (H⁻¹ * H) * (H * H⁻¹) := by rw [← hspH.2]; simp only [H, Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetH),
                Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetH), Matrix.mul_one]
    have hO1 : O * Oᵀ = 1 := Matrix.mul_eq_one_comm.mp hO2
    have hO_mem : O46WidePolarMatrixAe.ofMat O ∈ OM := hO1
    obtain ⟨Q₀, hQ₀F, hQ₀c⟩ := Set.mem_iUnion₂.mp (hF_cov hO_mem)
    have hQ₀_mem : O46WidePolarMatrixAe.toMat Q₀ * (O46WidePolarMatrixAe.toMat Q₀)ᵀ = 1 := hF_sub hQ₀F
    have hQ₀2 : (O46WidePolarMatrixAe.toMat Q₀)ᵀ * O46WidePolarMatrixAe.toMat Q₀ = 1 := orth_mul_eq_of_left_inv hQ₀_mem
    let Arel : Matrix (Fin m) (Fin m) ℝ := (O46WidePolarMatrixAe.toMat Q₀)ᵀ * O
    have hArel1 : Arel * Arelᵀ = 1 := by
      calc Arel * Arelᵀ = (O46WidePolarMatrixAe.toMat Q₀)ᵀ * (O * Oᵀ) * O46WidePolarMatrixAe.toMat Q₀ := by
            simp only [Arel, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = 1 := by rw [hO1, Matrix.mul_one, hQ₀2]
    obtain ⟨hskew, hdet_1sub, hcay⟩ := cayley_param_skew hArel1 hQ₀c
    let Ω : Matrix (Fin m) (Fin m) ℝ := (Arel - 1) * (Arel + 1)⁻¹
    let w : WSp := fun i => Ω (eSkew i).1.1 (eSkew i).1.2
    have hunpack_w : O46WidePolarMatrixAe.toMat (unpackSkew w) = Ω := by
      ext i j
      change unpackSkew w i j = Ω i j
      dsimp only [unpackSkew, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h1 : i < j
      · simp [h1, w]
      · by_cases h2 : j < i
        · simp only [h1, h2, ↓reduceDIte, w, Equiv.apply_symm_apply]
          have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M j i) hskew
          dsimp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
        · have hij : i = j := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          subst hij
          simp only [lt_irrefl, ↓reduceDIte]
          have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hskew
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
          linarith
    have hw_D : w ∈ D_skew := by change (1 - O46WidePolarMatrixAe.toMat (unpackSkew w)).det ≠ 0; rwa [hunpack_w]
    have hO_rec : O46WidePolarMatrixAe.toMat Q₀ * (1 - Ω)⁻¹ * (1 + Ω) = O := by
      rw [Matrix.mul_assoc, hcay]; dsimp only [Arel]; rw [← Matrix.mul_assoc, hQ₀_mem, Matrix.one_mul]
    have hz_H : O46WidePolarMatrixAe.toMat (unpackH (quotMap U).1) = H :=
      congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.fst (hunpack_pack (O46WidePolarMatrixAe.ofMat H) (O46WidePolarMatrixAe.ofMat R) hspH.1.1))
    have hz_R : O46WidePolarMatrixAe.toMat (unpackR (quotMap U)) = R :=
      congrArg O46WidePolarMatrixAe.toMat (congrArg Prod.snd (hunpack_pack (O46WidePolarMatrixAe.ofMat H) (O46WidePolarMatrixAe.ofMat R) hspH.1.1))
    have hA_eq : O * H = A := by
      simp only [O, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetH),
        Matrix.mul_one]
    have hB_eq : O * R = B := by
      have hHinv_sym : H⁻¹ᵀ = H⁻¹ := (isSPD_inv hspH.1).1
      calc O * R = (O * Oᵀ) * B := by
            simp only [O, R, Matrix.transpose_mul, hHinv_sym, Matrix.mul_assoc]
        _ = B := by rw [hO1, Matrix.one_mul]
    refine Set.mem_iUnion₂.mpr ⟨Q₀, hQ₀F, (w, quotMap U), ⟨⟨hw_D, Set.mem_univ _⟩, ⟨Set.mem_univ _, hUK⟩⟩, ?_⟩
    change splitAB.symm (O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat Q₀ * (1 - O46WidePolarMatrixAe.toMat (unpackSkew w))⁻¹ * (1 + O46WidePolarMatrixAe.toMat (unpackSkew w))) *
        O46WidePolarMatrixAe.toMat (unpackH (quotMap U).1)),
      O46WidePolarMatrixAe.ofMat ((O46WidePolarMatrixAe.toMat Q₀ * (1 - O46WidePolarMatrixAe.toMat (unpackSkew w))⁻¹ * (1 + O46WidePolarMatrixAe.toMat (unpackSkew w))) *
        O46WidePolarMatrixAe.toMat (unpackR (quotMap U)))) = U
    rw [hunpack_w, hO_rec, hz_H, hz_R, hA_eq, hB_eq]
    exact splitAB.symm_apply_apply U
  refine measure_mono_null hcover_W ?_
  exact (measure_biUnion_null_iff hF_fin.countable).mpr fun Q₀ _ => hchart_null Q₀

/-! ### 3. Unconditional General `m × n` Lebesgue-a.e. Principal-Subspace Convergence -/

private lemma diagScale_preimage_null {m n : ℕ} (k : Fin n → ℝ) (hk : ∀ j, 0 < k j)
    {N : Set (Mat m n)} (hN : (volume : Measure (Mat m n)) N = 0) :
    (volume : Measure (Mat m n)) ((fun (Y : Mat m n) (i : Fin m) (j : Fin n) => Y i j * k j) ⁻¹' N) = 0 := by
  let eL := matVecCLE m n
  let L_inv : (Fin (m * n) → ℝ) →ₗ[ℝ] (Fin (m * n) → ℝ) :=
    { toFun := fun v l => (k (finProdFinEquiv.symm l).2)⁻¹ * v l
      map_add' := fun a b => by funext l; simp [mul_add]
      map_smul' := fun r a => by funext l; simp; ring }
  have hpre : (fun (Y : Mat m n) (i : Fin m) (j : Fin n) => Y i j * k j) ⁻¹' N =
      eL ⁻¹' (L_inv '' (eL.symm ⁻¹' N)) := by
    ext Y
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hY
      refine ⟨eL (fun i j => Y i j * k j), by simpa using hY, ?_⟩
      funext l
      simp only [L_inv, LinearMap.coe_mk, AddHom.coe_mk, eL, matVecCLE,
        LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk]
      have hne : k (finProdFinEquiv.symm l).2 ≠ 0 := (hk _).ne'
      field_simp [hne]
    · rintro ⟨v, hv, hLv⟩
      have hEq : (fun i j => Y i j * k j) = eL.symm v := by
        funext i j
        have hl := congrArg (fun w : Fin (m * n) → ℝ => w (finProdFinEquiv (i, j))) hLv
        simp only [L_inv, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
          eL, matVecCLE, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk] at hl ⊢
        have hne : k j ≠ 0 := (hk j).ne'
        have := congrArg (· * k j) hl
        field_simp [hne] at this ⊢
        change k j * Y i j = v (finProdFinEquiv (i, j))
        linarith
      rwa [hEq]
  rw [hpre]
  have hmp_eL : MeasurePreserving (eL.toHomeomorph.toMeasurableEquiv)
      (volume : Measure (Mat m n)) (volume : Measure (Fin (m * n) → ℝ)) :=
    measurePreserving_matVecCLE m n
  have hN_vec : (volume : Measure (Fin (m * n) → ℝ)) (eL.symm ⁻¹' N) = 0 :=
    hmp_eL.symm.quasiMeasurePreserving.preimage_null hN
  have hImg : (volume : Measure (Fin (m * n) → ℝ)) (L_inv '' (eL.symm ⁻¹' N)) = 0 := by
    rw [Measure.addHaar_image_linearMap volume L_inv _, hN_vec, mul_zero]
  exact (measurePreserving_matVecCLE m n).quasiMeasurePreserving.preimage_null hImg

private lemma entry_abs_le_one_of_stiefel {m n : ℕ} {P : Mat m n}
    (hP : O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1) (i : Fin m) (j : Fin n) : |P i j| ≤ 1 := by
  have hdiag : ∑ l : Fin n, P i l ^ 2 = 1 := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i) hP
    simpa [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, sq] using h
  have hle : P i j ^ 2 ≤ 1 := by
    rw [← hdiag]
    exact Finset.single_le_sum (fun l _ => sq_nonneg (P i l)) (Finset.mem_univ j)
  nlinarith [sq_abs (P i j), abs_nonneg (P i j)]

private lemma col_sq_sum_eq_diag_of_proj {m n : ℕ} {P : Mat m n} {S : Finset (Fin n)}
    (hPTP : (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0))
    (j : Fin n) : ∑ i : Fin m, P i j ^ 2 = if j ∈ S then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hPTP
  simpa [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, sq] using h

private lemma exists_subset_of_stiefel_sym_diag {m n : ℕ} {μ : Fin n → ℝ}
    (hμ_inj : Function.Injective μ) {P : Mat m n}
    (hPPT : O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1)
    (hsym : ((O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P * Matrix.diagonal μ)ᵀ =
      (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P * Matrix.diagonal μ) :
    ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
      (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) := by
  let G := (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P
  have hG_sym : Gᵀ = G := by simp [G, Matrix.transpose_mul]
  have hG_diag : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → G j₁ j₂ = 0 := by
    intro j₁ j₂ hne
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ j₂) hsym
    simp only [Matrix.transpose_apply, Matrix.mul_diagonal] at h
    have hG21 : G j₂ j₁ = G j₁ j₂ := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ j₂) hG_sym
    change G j₂ j₁ * μ j₁ = G j₁ j₂ * μ j₂ at h
    rw [hG21] at h
    have hfac : G j₁ j₂ * (μ j₁ - μ j₂) = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr (fun he => hne (hμ_inj he)))
  have hG_idem : G * G = G := by
    calc G * G = (O46WidePolarMatrixAe.toMat P)ᵀ * (O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ) * O46WidePolarMatrixAe.toMat P := by
          simp only [G, Matrix.mul_assoc]
      _ = G := by rw [hPPT, Matrix.mul_one]
  have hG_bit : ∀ j : Fin n, G j j = 0 ∨ G j j = 1 := fun j => by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j j) hG_idem
    simp only [Matrix.mul_apply] at h
    have hsum : ∑ l : Fin n, G j l * G l j = G j j * G j j := by
      refine Finset.sum_eq_single j (fun l _ hlj => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      rw [hG_diag j l hlj.symm, zero_mul]
    rw [hsum] at h
    have hfac : G j j * (G j j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact h0
    · right; linarith
  let S : Finset (Fin n) := Finset.univ.filter fun j => G j j = 1
  have hG_eq : G = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) := by
    ext j₁ j₂
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [Matrix.diagonal_apply_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hG_bit j₁ with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp [Matrix.diagonal_apply_ne _ h12, hG_diag j₁ j₂ h12]
  have hScard : S.card = m := by
    have htr1 : Matrix.trace G = (S.card : ℝ) := by
      rw [hG_eq, Matrix.trace_diagonal]
      simp
    have htr2 : Matrix.trace G = (m : ℝ) := by
      dsimp only [G]
      rw [Matrix.trace_mul_comm, hPPT, Matrix.trace_one, Fintype.card_fin]
    exact_mod_cast htr1.symm.trans htr2
  exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩, hG_eq⟩

private lemma frobInner_self_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A A = ∑ j : Fin n, ∑ i : Fin m, A i j ^ 2 := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma tendsto_entry_zero_of_frobInner {m n : ℕ} (A : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (hlim : Filter.Tendsto (fun t => frobInner (A t) (A t)) Filter.atTop (nhds 0))
    (i : Fin m) (j : Fin n) : Filter.Tendsto (fun t => A t i j) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun t => A t i j ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hlim
    rw [frobInner_self_eq_sum]
    exact le_trans (Finset.single_le_sum (fun r _ => sq_nonneg (A t r j)) (Finset.mem_univ i))
      (Finset.single_le_sum (fun c _ => Finset.sum_nonneg fun r _ => sq_nonneg (A t r c))
        (Finset.mem_univ j))
  have habs : Filter.Tendsto (fun t => |A t i j|) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using this
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private lemma stiefel_sep_lower_bound {m n : ℕ} (hm : 0 < m) {μ : Fin n → ℝ} {c μmin : ℝ}
    (hc : 0 < c) (hμmin_pos : 0 < μmin) (hμ_ge : ∀ j, μmin ≤ μ j)
    {S₁ S₂ : Finset (Fin n)} (hS1 : S₁.card = m) (hS2 : S₂.card = m) (hne : S₁ ≠ S₂)
    {P₁ P₂ : Mat m n}
    (hPTP1 : (O46WidePolarMatrixAe.toMat P₁)ᵀ * O46WidePolarMatrixAe.toMat P₁ = Matrix.diagonal (fun j => if j ∈ S₁ then (1 : ℝ) else 0))
    (hPTP2 : (O46WidePolarMatrixAe.toMat P₂)ᵀ * O46WidePolarMatrixAe.toMat P₂ = Matrix.diagonal (fun j => if j ∈ S₂ then (1 : ℝ) else 0)) :
    c * μmin / Real.sqrt (m : ℝ) ≤
      ‖(fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j)‖ := by
  have hdiff_ne : (S₂ \ S₁).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (by rw [hS1, hS2])).symm
  obtain ⟨j, hj⟩ := hdiff_ne
  obtain ⟨hj2, hj1⟩ := Finset.mem_sdiff.mp hj
  have hcol1 : ∑ i : Fin m, P₁ i j ^ 2 = 0 := by
    simpa [hj1] using col_sq_sum_eq_diag_of_proj hPTP1 j
  have hcol2 : ∑ i : Fin m, P₂ i j ^ 2 = 1 := by
    simpa [hj2] using col_sq_sum_eq_diag_of_proj hPTP2 j
  have hex_i : ∃ i : Fin m, 1 / (m : ℝ) ≤ P₂ i j ^ 2 := by
    by_contra hall; push_neg at hall
    have hlt : ∑ i : Fin m, P₂ i j ^ 2 < ∑ _i : Fin m, (1 / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun i _ => hall i)
    rw [hcol2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one_div_cancel (by positivity)] at hlt
    exact lt_irrefl 1 hlt
  obtain ⟨i, hi⟩ := hex_i
  have hp1_zero : P₁ i j = 0 := by
    have hle := Finset.single_le_sum (fun r _ => sq_nonneg (P₁ r j)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (P₁ i j)]
  have hp2_abs : 1 / Real.sqrt (m : ℝ) ≤ |P₂ i j| := by
    have hsq_pos : (1 / Real.sqrt (m : ℝ)) ^ 2 ≤ |P₂ i j| ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity), sq_abs]; exact hi
    nlinarith [abs_nonneg (P₂ i j), show 0 < 1 / Real.sqrt (m : ℝ) by positivity]
  have hle_norm : |c * P₂ i j * μ j - c * (-P₁ i j) * μ j| ≤
      ‖(fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j)‖ := by
    have h1 := norm_le_pi_norm ((fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j)) i
    have h2 := norm_le_pi_norm (((fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j)) i) j
    exact le_trans (by simpa [Real.norm_eq_abs] using h2) h1
  calc c * μmin / Real.sqrt (m : ℝ)
      = c * (1 / Real.sqrt (m : ℝ)) * μmin := by ring
    _ ≤ c * |P₂ i j| * μ j := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hp2_abs hc.le) (hμ_ge j) hμmin_pos.le
          (mul_nonneg hc.le (abs_nonneg _))
    _ = |c * P₂ i j * μ j - c * (-P₁ i j) * μ j| := by
        rw [hp1_zero, neg_zero, mul_zero, zero_mul, sub_zero, abs_mul, abs_mul,
          abs_of_pos hc, abs_of_pos (lt_of_lt_of_le hμmin_pos (hμ_ge j))]
    _ ≤ _ := hle_norm

set_option maxHeartbeats 800000 in
/-- **O46-R Complete General `m × n` Lebesgue-a.e. Principal-Subspace Convergence
(`wide_polar_matrix_ae_principal_convergence`)**:

For ALL dimensions `1 ≤ m ≤ n`, asymmetric decay `0 < lam j < 1`, positive gains `0 < k j`,
step/scale `0 < η`, `0 < s` (`c = η * s`), and strictly simple multiplier spectrum
`StrictAnti (fun j => k j / (2 - lam j))`, for **Lebesgue-almost-every** initialization
`Y₀ : Fin m → Fin n → ℝ`, the wide asymmetric polar descent trajectory
`Y_{t+1} = Y_t (1 - diag(lam)) - c * polarMat (Y_t ⊙ k)` (equivalently `U_t = Y_t ⊙ k = G^[t] (Y₀ ⊙ k)`):
1. Follows the exact asymmetric polar update equation for all `t : ℕ`;
2. Maintains full row rank for all `t : ℕ` (`∀ t, (U_t * U_tᵀ).det ≠ 0`);
3. Drives every non-top column `j ≥ m` to `0`;
4. Converges in polar subspace projector `P_tᵀ * P_t → diag(1_T)` (`T = {j | j.val < m}`);
5. Converges in Gram matrix `Y_tᵀ * Y_t → diag(if j.val < m then (c / (2 - lam j))² else 0)`;
6. Converges in nonconvex Lyapunov energy to the exact sharp floor `-(c² / 2) * ∑_{j ∈ T} μ_j`. -/
theorem wide_polar_matrix_ae_principal_convergence {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (lam k : Fin n → ℝ) {η s : ℝ}
    (hlam0 : ∀ j, 0 < lam j) (hlam1 : ∀ j, lam j < 1)
    (hk : ∀ j, 0 < k j) (hη : 0 < η) (hs : 0 < s)
    (hμ : StrictAnti (fun j => k j / (2 - lam j))) :
    let c : ℝ := η * s
    let μ : Fin n → ℝ := fun j => k j / (2 - lam j)
    let G := polarStepMat (m := m) (n := n) lam k c
    let T := topSet m n
    ∀ᵐ Y₀ : Mat m n ∂(volume : Measure (Mat m n)),
      let U : ℕ → Mat m n := fun t => G^[t] (fun i j => Y₀ i j * k j)
      let Y : ℕ → Mat m n := fun t i j => U t i j / k j
      let P : ℕ → Mat m n := fun t => polarMat (U t)
      let Z : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
        Matrix.of fun i j => U t i j / Real.sqrt (k j)
      let Λs : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => Real.sqrt (lam j))
      let V : ℕ → ℝ := fun t =>
        frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
        c * Matrix.trace ((O46WidePolarMatrixAe.toMat (U t))ᵀ * (spdSqrt (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (U t))
      (∀ t i j, Y (t + 1) i j = (1 - lam j) * Y t i j - c * P t i j) ∧
      (∀ t : ℕ, (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ).det ≠ 0) ∧
      (∀ j : Fin n, m ≤ j.val → ∀ i : Fin m, Filter.Tendsto (fun t => Y t i j) Filter.atTop (nhds 0)) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0))) ∧
      Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0))) ∧
      Filter.Tendsto V Filter.atTop (nhds (-(c ^ 2 / 2) * ∑ j ∈ T, μ j)) := by
  intro c μ G T
  have hc : 0 < c := mul_pos hη hs
  have hb_pos : ∀ j, 0 < 2 - lam j := fun j => by linarith [hlam1 j]
  have hμ_pos : ∀ j, 0 < μ j := fun j => div_pos (hk j) (hb_pos j)
  have hn_pos : 0 < n := lt_of_lt_of_le hm hmn
  let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
  let μmin : ℝ := μ jlast
  have hμmin_pos : 0 < μmin := hμ_pos jlast
  have hμ_ge : ∀ j : Fin n, μmin ≤ μ j := fun j =>
    hμ.antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))
  let allSub : Finset (Finset (Fin n)) := Finset.univ.powersetCard m
  let nonTop : Finset (Finset (Fin n)) := allSub.erase T
  have hT_mem : T ∈ allSub := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_topSet hmn⟩
  -- For each `S ∈ nonTop`, get open `W_S ⊇ M_S` with null persistent set
  have hex_W : ∀ S : Finset (Fin n), S ∈ nonTop →
      ∃ W : Set (Mat m n),
        IsOpen W ∧
        (∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
          (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) →
          (fun i j => c * P i j * μ j) ∈ W) ∧
        (volume : Measure (Mat m n)) (⋂ t : ℕ, G^[t] ⁻¹' W) = 0 := fun S hS => by
    have hmem := Finset.mem_erase.mp hS
    exact nonprincipal_saddle_set_volume_zero hm hmn lam k hlam0 hlam1 hk hc hμ S
      (Finset.mem_powersetCard.mp hmem.2).2 hmem.1
  choose W_of hW_open hW_mem hW_null using fun S : {S // S ∈ nonTop} => hex_W S.1 S.2
  -- Build global null bad set in `U`-space and pull back via `Dk`
  let badBase : Set (Mat m n) :=
    (fullRankSet m n)ᶜ ∪ ⋃ S : {S // S ∈ nonTop}, ⋂ t : ℕ, G^[t] ⁻¹' W_of S
  have hbadBase_null : (volume : Measure (Mat m n)) badBase = 0 := by
    refine measure_union_null (volume_fullRankSet_compl_eq_zero hmn) ?_
    exact measure_iUnion_null fun S => hW_null S
  have hqmp_G : Measure.QuasiMeasurePreserving G (volume : Measure (Mat m n)) volume :=
    quasiMeasurePreserving_polarStepMat hmn lam k c hlam1
  let badAll : Set (Mat m n) := ⋃ t : ℕ, G^[t] ⁻¹' badBase
  have hbadAll_null : (volume : Measure (Mat m n)) badAll = 0 :=
    measure_iUnion_null fun t => (hqmp_G.iterate t).preimage_null hbadBase_null
  have hDk_null : (volume : Measure (Mat m n))
      ((fun (Y₀ : Mat m n) (i : Fin m) (j : Fin n) => Y₀ i j * k j) ⁻¹' badAll) = 0 :=
    diagScale_preimage_null k hk hbadAll_null
  -- Uniform thickening radius `δ_S` for each `S ∈ nonTop` so `B_{δ_S}(M_S) ⊆ W_of S`
  have hex_δS : ∀ S : {S // S ∈ nonTop}, ∃ δ > 0,
      ∀ P : Mat m n, O46WidePolarMatrixAe.toMat P * (O46WidePolarMatrixAe.toMat P)ᵀ = 1 →
        (O46WidePolarMatrixAe.toMat P)ᵀ * O46WidePolarMatrixAe.toMat P = Matrix.diagonal (fun j => if j ∈ S.1 then (1 : ℝ) else 0) →
        ∀ U : Mat m n, ‖U - (fun i j => c * P i j * μ j)‖ < δ → U ∈ W_of S := by
    intro S
    by_contra hno; push_neg at hno
    choose P hPPT hPTP U hU_dist hU_not using fun r : ℕ => hno (1 / ((r : ℝ) + 1)) (by positivity)
    obtain ⟨Pstar, hPstar_mem, φ, hφ_mono, hφ_lim⟩ := (isCompact_stiefel m n).tendsto_subseq hPPT
    have hPTP_star : (O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar =
        Matrix.diagonal (fun j => if j ∈ S.1 then (1 : ℝ) else 0) := by
      ext j₁ j₂
      have ht : Filter.Tendsto (fun r => ((O46WidePolarMatrixAe.toMat (P (φ r)))ᵀ * O46WidePolarMatrixAe.toMat (P (φ r))) j₁ j₂)
          Filter.atTop (nhds (((O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar) j₁ j₂)) := by
        change Filter.Tendsto (fun r => ∑ i : Fin m, P (φ r) i j₁ * P (φ r) i j₂)
          Filter.atTop (nhds (∑ i : Fin m, Pstar i j₁ * Pstar i j₂))
        exact tendsto_finset_sum _ fun i _ =>
          (((continuous_apply j₁).comp (continuous_apply i)).tendsto Pstar |>.comp hφ_lim).mul
          (((continuous_apply j₂).comp (continuous_apply i)).tendsto Pstar |>.comp hφ_lim)
      have hconst : (fun r => ((O46WidePolarMatrixAe.toMat (P (φ r)))ᵀ * O46WidePolarMatrixAe.toMat (P (φ r))) j₁ j₂) =
          fun _ => Matrix.diagonal (fun j => if j ∈ S.1 then (1 : ℝ) else 0) j₁ j₂ := by
        funext r; rw [hPTP (φ r)]
      rw [hconst] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    have hU_lim : Filter.Tendsto (fun r => U (φ r)) Filter.atTop
        (nhds (fun i j => c * Pstar i j * μ j)) := by
      refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
      have hP_ij : Filter.Tendsto (fun r => c * P (φ r) i j * μ j) Filter.atTop
          (nhds (c * Pstar i j * μ j)) :=
        ((((continuous_apply j).comp (continuous_apply i)).tendsto Pstar |>.comp hφ_lim).const_mul c).mul_const (μ j)
      have hdiff_ij : Filter.Tendsto (fun r => U (φ r) i j - c * P (φ r) i j * μ j)
          Filter.atTop (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
          (fun r => ?_) (by
            have h1 : Filter.Tendsto (fun r : ℕ => 1 / ((r : ℝ) + 1)) Filter.atTop (nhds 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            exact h1.comp hφ_mono.tendsto_atTop))
        have h1 := norm_le_pi_norm (U (φ r) - (fun i j => c * P (φ r) i j * μ j)) i
        have h2 := norm_le_pi_norm ((U (φ r) - (fun i j => c * P (φ r) i j * μ j)) i) j
        exact le_trans h2 (le_trans h1 (hU_dist (φ r)).le)
      simpa using hdiff_ij.add hP_ij
    have hev := hU_lim.eventually ((hW_open S).mem_nhds (hW_mem S Pstar hPstar_mem hPTP_star))
    obtain ⟨r, hr⟩ := hev.exists
    exact hU_not (φ r) hr
  choose δ_of hδ_pos hδ_sub using hex_δS
  let δ_sep : ℝ := c * μmin / (3 * Real.sqrt (m : ℝ))
  have hδ_sep_pos : 0 < δ_sep := by positivity
  let δ₀ : ℝ :=
    if hne : (Finset.univ : Finset {S // S ∈ nonTop}).Nonempty then
      min δ_sep (Finset.inf' Finset.univ hne δ_of)
    else δ_sep
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]; split_ifs with hne
    · refine lt_min hδ_sep_pos ?_
      rw [Finset.lt_inf'_iff]; intro S _; exact hδ_pos S
    · exact hδ_sep_pos
  have hδ₀_le_sep : δ₀ ≤ δ_sep := by
    dsimp only [δ₀]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hδ₀_le_W : ∀ S : {S // S ∈ nonTop}, δ₀ ≤ δ_of S := fun S => by
    have hne : (Finset.univ : Finset {S // S ∈ nonTop}).Nonempty := ⟨S, Finset.mem_univ _⟩
    simp only [δ₀, hne, ↓reduceDIte]
    exact le_trans (min_le_right _ _) (Finset.inf'_le δ_of (Finset.mem_univ S))
  -- Now prove all 6 conclusions for every `Y₀` outside the null preimage!
  refine ae_iff.mpr (measure_mono_null (fun Y₀ hnot => ?_) hDk_null)
  by_contra hgood
  apply hnot
  dsimp only
  let U : ℕ → Mat m n := fun t => G^[t] (fun i j => Y₀ i j * k j)
  let Y : ℕ → Mat m n := fun t i j => U t i j / k j
  let P : ℕ → Mat m n := fun t => polarMat (U t)
  let Z : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t =>
    Matrix.of fun i j => U t i j / Real.sqrt (k j)
  let Λs : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j => Real.sqrt (lam j))
  let V : ℕ → ℝ := fun t =>
    frobInner (Z t) (Z t) - (1 / 2) * frobInner (Z t * Λs) (Z t * Λs) -
    c * Matrix.trace ((O46WidePolarMatrixAe.toMat (U t))ᵀ * (spdSqrt (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (U t))
  have hnot_bad : ∀ t : ℕ, U t ∉ badBase := fun t ht =>
    hgood (Set.mem_iUnion.mpr ⟨t, ht⟩)
  have hfull : ∀ t : ℕ, U t ∈ fullRankSet m n := fun t => by
    by_contra h; exact hnot_bad t (Or.inl h)
  have hnot_W : ∀ (S : {S // S ∈ nonTop}) (t : ℕ), ∃ k : ℕ, U (t + k) ∉ W_of S := by
    intro S t
    by_contra hall; push_neg at hall
    refine hnot_bad t (Or.inr (Set.mem_iUnion.mpr ⟨S, Set.mem_iInter.mpr fun r => ?_⟩))
    have heq : G^[r] (U t) = U (t + r) := by
      dsimp only [U]; rw [← Function.iterate_add_apply, add_comm]
    simpa [heq] using hall r
  -- Conclusion 1: exact asymmetric polar update equation
  have hY_step : ∀ t i j, Y (t + 1) i j = (1 - lam j) * Y t i j - c * P t i j := by
    intro t i j
    have hU_succ : U (t + 1) i j = (1 - lam j) * U t i j - c * P t i j * k j := by
      dsimp only [U, P]; rw [Function.iterate_succ_apply']; rfl
    dsimp only [Y]; rw [hU_succ]
    have hne : k j ≠ 0 := (hk j).ne'
    field_simp [hne]
  -- Conclusion 2: full row rank for all `t`
  have hdet_ne : ∀ t : ℕ, (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ).det ≠ 0 := hfull
  -- Invoke `wide_polar_lyapunov_descent_and_sign_reversal` with `Q = 1`
  let S_mat : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t => (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (U t)
  have hpol_Z : ∀ t : ℕ,
      IsRectPolar (Z t * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun j => Real.sqrt (k j)))
        (O46WidePolarMatrixAe.toMat (P t)) (S_mat t) := by
    intro t
    have hZU : Z t * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun j => Real.sqrt (k j)) =
        O46WidePolarMatrixAe.toMat (U t) := by
      ext i j
      simp only [orthDiag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_diagonal, Z, Matrix.of_apply,
        O46WidePolarMatrixAe.toMat]
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hk j)).ne'
    rw [hZU]
    exact isRectPolar_polarMat (hfull t)
  have hstep_Z : ∀ t : ℕ,
      Z (t + 1) = Z t * (1 - orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) lam) -
        c • (O46WidePolarMatrixAe.toMat (P t) * orthDiag (1 : Matrix (Fin n) (Fin n) ℝ) (fun j => Real.sqrt (k j))) := by
    intro t; ext i j
    have hU_succ : U (t + 1) i j = (1 - lam j) * U t i j - c * P t i j * k j := by
      dsimp only [U, P]; rw [Function.iterate_succ_apply']; rfl
    simp only [Z, Matrix.of_apply, orthDiag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.sub_apply, Matrix.mul_sub, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      O46WidePolarMatrixAe.toMat]
    rw [hU_succ]
    have hsq : Real.sqrt (k j) ≠ 0 := (Real.sqrt_pos.mpr (hk j)).ne'
    field_simp [hsq]
    rw [Real.sq_sqrt (hk j).le]
  have hlyap := wide_polar_lyapunov_descent_and_sign_reversal
    (1 : Matrix (Fin n) (Fin n) ℝ) lam k Z (fun t => O46WidePolarMatrixAe.toMat (P t)) S_mat
    (by simp) (by simp) hlam0 hlam1 hk hη hs hpol_Z hstep_Z
  have hZZ_frob : Filter.Tendsto (fun t => frobInner (Z t + Z (t + 1)) (Z t + Z (t + 1)))
      Filter.atTop (nhds 0) := hlyap.2.2.2
  have hZZ_ij : ∀ i j, Filter.Tendsto (fun t => Z t i j + Z (t + 1) i j) Filter.atTop (nhds 0) :=
    fun i j => tendsto_entry_zero_of_frobInner (fun t => Z t + Z (t + 1)) hZZ_frob i j
  -- Exact algebraic error identity `E_t = U_t - c P_t diag(μ) = (Z_t + Z_{t+1}) diag(√k / b)`
  let E : ℕ → Mat m n := fun t i j => U t i j - c * P t i j * μ j
  have hE_eq : ∀ t i j, E t i j = (Z t i j + Z (t + 1) i j) * (Real.sqrt (k j) / (2 - lam j)) := by
    intro t i j
    have hstep_ij := congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => M i j) (hstep_Z t)
    simp only [orthDiag, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_sub,
      Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, O46WidePolarMatrixAe.toMat, Matrix.of_apply] at hstep_ij
    have hZB : Z t i j * (2 - lam j) = (Z t i j + Z (t + 1) i j) + c * P t i j * Real.sqrt (k j) := by
      linarith
    have hU_eq : U t i j = Z t i j * Real.sqrt (k j) := by
      dsimp only [Z]; simp only [Matrix.of_apply]
      exact (div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hk j)).ne').symm
    have hne : 2 - lam j ≠ 0 := (hb_pos j).ne'
    dsimp only [E, μ]
    rw [hU_eq]
    calc Z t i j * Real.sqrt (k j) - c * P t i j * (k j / (2 - lam j))
        = (Z t i j * (2 - lam j) - c * P t i j * Real.sqrt (k j)) * (Real.sqrt (k j) / (2 - lam j)) := by
            field_simp [hne]
            calc Z t i j * Real.sqrt (k j) * (2 - lam j) - c * P t i j * k j
                = Z t i j * Real.sqrt (k j) * (2 - lam j) - c * P t i j * (Real.sqrt (k j) * Real.sqrt (k j)) := by
                    rw [Real.mul_self_sqrt (hk j).le]
              _ = Real.sqrt (k j) * (Z t i j * (2 - lam j) - Real.sqrt (k j) * c * P t i j) := by ring
      _ = (Z t i j + Z (t + 1) i j) * (Real.sqrt (k j) / (2 - lam j)) := by
            rw [show Z t i j * (2 - lam j) - c * P t i j * Real.sqrt (k j) = Z t i j + Z (t + 1) i j by linarith]
  have hE_ij : ∀ i j, Filter.Tendsto (fun t => E t i j) Filter.atTop (nhds 0) := fun i j => by
    have := (hZZ_ij i j).mul_const (Real.sqrt (k j) / (2 - lam j))
    simpa [hE_eq] using this
  have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hE_ij i j
  have hE_norm : Filter.Tendsto (fun t => ‖E t‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hE_lim
  have hUU_norm : Filter.Tendsto (fun t => ‖U t + U (t + 1)‖) Filter.atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
    have heq : (fun t => (U t + U (t + 1)) i j) = fun t => (Z t i j + Z (t + 1) i j) * Real.sqrt (k j) := by
      funext t; dsimp only [Pi.add_apply, Z, Matrix.of_apply]
      rw [add_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hk j)).ne',
        div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hk j)).ne']
    rw [heq]; simpa using (hZZ_ij i j).mul_const (Real.sqrt (k j))
  -- Key cluster-point trapping lemma: for EVERY `r > 0`, eventually `U_t ∈ B_r(⋃_{|S|=m} M_S)`
  have hnear_all : ∀ r > 0, ∀ᶠ t : ℕ in Filter.atTop,
      ∃ S ∈ allSub, ∃ P' : Mat m n,
        O46WidePolarMatrixAe.toMat P' * (O46WidePolarMatrixAe.toMat P')ᵀ = 1 ∧
        (O46WidePolarMatrixAe.toMat P')ᵀ * O46WidePolarMatrixAe.toMat P' = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) ∧
        ‖U t - (fun i j => c * P' i j * μ j)‖ < r := by
    intro r hr
    by_contra hnot_ev
    rw [Filter.not_eventually] at hnot_ev
    have hfreq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ q : ℕ,
        ¬∃ S ∈ allSub, ∃ P' : Mat m n,
          O46WidePolarMatrixAe.toMat P' * (O46WidePolarMatrixAe.toMat P')ᵀ = 1 ∧
          (O46WidePolarMatrixAe.toMat P')ᵀ * O46WidePolarMatrixAe.toMat P' = Matrix.diagonal (fun j => if j ∈ S then (1 : ℝ) else 0) ∧
          ‖U (φ q) - (fun i j => c * P' i j * μ j)‖ < r :=
      Filter.extraction_of_frequently_atTop hnot_ev
    obtain ⟨φ, hφ_mono, hφ_bad⟩ := hfreq
    have hPPT : ∀ q : ℕ, O46WidePolarMatrixAe.toMat (P (φ q)) * (O46WidePolarMatrixAe.toMat (P (φ q)))ᵀ = 1 :=
      fun q => polarMat_mul_transpose (hfull (φ q))
    obtain ⟨Pstar, hPstar_st, ψ, hψ_mono, hψ_lim⟩ := (isCompact_stiefel m n).tendsto_subseq hPPT
    have hsub_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have hsym_star : ((O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar * Matrix.diagonal μ)ᵀ =
        (O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar * Matrix.diagonal μ := by
      ext j₁ j₂
      have hS_sym : ∀ t : ℕ, (S_mat t)ᵀ = S_mat t := fun t => (isRectPolar_polarMat (hfull t)).2.1
      have hU_lim_sub : ∀ i j, Filter.Tendsto (fun q => U (φ (ψ q)) i j)
          Filter.atTop (nhds (c * Pstar i j * μ j)) := fun i j => by
        have h1 := ((hE_ij i j).comp hsub_mono.tendsto_atTop)
        have h2 : Filter.Tendsto (fun q => c * P (φ (ψ q)) i j * μ j)
            Filter.atTop (nhds (c * Pstar i j * μ j)) :=
          ((((continuous_apply j).comp (continuous_apply i)).tendsto Pstar |>.comp hψ_lim).const_mul c).mul_const (μ j)
        simpa [E] using h1.add h2
      have hS_lim : ∀ a b, Filter.Tendsto (fun q => S_mat (φ (ψ q)) a b)
          Filter.atTop (nhds (c * ((O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar * Matrix.diagonal μ) a b)) := by
        intro a b
        have ht : Filter.Tendsto (fun q => ∑ i : Fin m, P (φ (ψ q)) i a * U (φ (ψ q)) i b)
            Filter.atTop (nhds (∑ i : Fin m, Pstar i a * (c * Pstar i b * μ b))) :=
          tendsto_finset_sum _ fun i _ =>
            (((continuous_apply a).comp (continuous_apply i)).tendsto Pstar |>.comp hψ_lim).mul
            (hU_lim_sub i b)
        have heq_lim : ∑ i : Fin m, Pstar i a * (c * Pstar i b * μ b) =
            c * ((O46WidePolarMatrixAe.toMat Pstar)ᵀ * O46WidePolarMatrixAe.toMat Pstar * Matrix.diagonal μ) a b := by
          rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, Matrix.of_apply]; ring
        rw [heq_lim] at ht
        simpa [S_mat, Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat] using ht
      have h1 := hS_lim j₂ j₁
      have h2 := hS_lim j₁ j₂
      have heq_fn : (fun q => S_mat (φ (ψ q)) j₂ j₁) = fun q => S_mat (φ (ψ q)) j₁ j₂ :=
        funext fun q => congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j₁ j₂) (hS_sym (φ (ψ q)))
      rw [heq_fn] at h1
      have hce := tendsto_nhds_unique h1 h2
      exact mul_left_cancel₀ hc.ne' hce
    obtain ⟨Sstar, hSstar_mem, hPTP_star⟩ := exists_subset_of_stiefel_sym_diag hμ.injective hPstar_st hsym_star
    have hU_close : Filter.Tendsto (fun q => ‖U (φ (ψ q)) - (fun i j => c * Pstar i j * μ j)‖)
        Filter.atTop (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)
      have h1 := (hE_ij i j).comp hsub_mono.tendsto_atTop
      have h2 : Filter.Tendsto (fun q => c * (P (φ (ψ q)) i j - Pstar i j) * μ j)
          Filter.atTop (nhds 0) := by
        have hp : Filter.Tendsto (fun q => P (φ (ψ q)) i j - Pstar i j) Filter.atTop (nhds 0) := by
          simpa using (((continuous_apply j).comp (continuous_apply i)).tendsto Pstar |>.comp hψ_lim).sub_const (Pstar i j)
        simpa using (hp.const_mul c).mul_const (μ j)
      have hadd := h1.add h2
      rw [add_zero] at hadd
      exact hadd.congr (fun q => by dsimp only [E, Pi.sub_apply, Function.comp_apply]; ring)
    obtain ⟨q, hq⟩ := (hU_close.eventually (gt_mem_nhds hr)).exists
    exact hφ_bad (ψ q) ⟨Sstar, hSstar_mem, Pstar, hPstar_st, hPTP_star, hq⟩
  -- Trapping theorem: for every `ε > 0`, eventually `U_t ∈ B_ε(M_T)`!
  have htrap_T : ∀ ε > 0, ∀ᶠ t : ℕ in Filter.atTop,
      ∃ P' : Mat m n,
        O46WidePolarMatrixAe.toMat P' * (O46WidePolarMatrixAe.toMat P')ᵀ = 1 ∧
        (O46WidePolarMatrixAe.toMat P')ᵀ * O46WidePolarMatrixAe.toMat P' = Matrix.diagonal (fun j => if j ∈ T then (1 : ℝ) else 0) ∧
        ‖U t - (fun i j => c * P' i j * μ j)‖ < ε := by
    intro ε hε
    let δ : ℝ := min δ₀ ε
    have hδ_pos' : 0 < δ := lt_min hδ₀_pos hε
    have hδ_sep' : 3 * δ ≤ c * μmin / Real.sqrt (m : ℝ) := by
      have : δ ≤ c * μmin / (3 * Real.sqrt (m : ℝ)) := le_trans (min_le_left _ _) hδ₀_le_sep
      have hsqp : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
      field_simp [hsqp.ne'] at this ⊢; linarith
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (Filter.Eventually.and (hnear_all δ hδ_pos') (hUU_norm.eventually (gt_mem_nhds hδ_pos')))
    obtain ⟨S₀, hS₀_mem, P₀, hP₀1, hP₀2, hU₀_d⟩ := (hT₀ T₀ le_rfl).1
    have hstay : ∀ k : ℕ, ∃ P' : Mat m n,
        O46WidePolarMatrixAe.toMat P' * (O46WidePolarMatrixAe.toMat P')ᵀ = 1 ∧
        (O46WidePolarMatrixAe.toMat P')ᵀ * O46WidePolarMatrixAe.toMat P' = Matrix.diagonal (fun j => if j ∈ S₀ then (1 : ℝ) else 0) ∧
        ‖U (T₀ + k) - (fun i j => c * P' i j * μ j)‖ < δ := by
      intro k; induction k with
      | zero => exact ⟨P₀, hP₀1, hP₀2, hU₀_d⟩
      | succ k ih =>
          obtain ⟨P₁, hP₁1, hP₁2, hU₁_d⟩ := ih
          obtain ⟨S₂, hS₂_mem, P₂, hP₂1, hP₂2, hU₂_d⟩ := (hT₀ (T₀ + (k + 1)) (by omega)).1
          have hstep_d : ‖U (T₀ + k) + U (T₀ + (k + 1))‖ < δ := by
            simpa [Nat.add_assoc] using (hT₀ (T₀ + k) (by omega)).2
          have hS_eq : S₂ = S₀ := by
            by_contra hne
            have hlb := stiefel_sep_lower_bound hm hc hμmin_pos hμ_ge
              (Finset.mem_powersetCard.mp hS₀_mem).2
              (Finset.mem_powersetCard.mp hS₂_mem).2
              (Ne.symm hne) hP₁2 hP₂2
            have hub : ‖(fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j)‖ < 3 * δ := by
              have hsplit : (fun i j => c * P₂ i j * μ j) - (fun i j => c * (-P₁ i j) * μ j) =
                  -(U (T₀ + (k + 1)) - (fun i j => c * P₂ i j * μ j)) +
                    ((U (T₀ + k) + U (T₀ + (k + 1))) -
                      (U (T₀ + k) - (fun i j => c * P₁ i j * μ j))) := by
                funext i j; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
              rw [hsplit]
              calc ‖-(U (T₀ + (k + 1)) - (fun i j => c * P₂ i j * μ j)) +
                      ((U (T₀ + k) + U (T₀ + (k + 1))) -
                        (U (T₀ + k) - (fun i j => c * P₁ i j * μ j)))‖
                  ≤ ‖U (T₀ + (k + 1)) - (fun i j => c * P₂ i j * μ j)‖ +
                    (‖U (T₀ + k) + U (T₀ + (k + 1))‖ +
                     ‖U (T₀ + k) - (fun i j => c * P₁ i j * μ j)‖) := by
                        calc _ ≤ ‖-(U (T₀ + (k + 1)) - (fun i j => c * P₂ i j * μ j))‖ +
                                ‖(U (T₀ + k) + U (T₀ + (k + 1))) -
                                  (U (T₀ + k) - (fun i j => c * P₁ i j * μ j))‖ := norm_add_le _ _
                          _ ≤ _ := by
                            rw [norm_neg]
                            linarith [norm_sub_le (U (T₀ + k) + U (T₀ + (k + 1))) (U (T₀ + k) - (fun i j => c * P₁ i j * μ j))]
                _ < δ + (δ + δ) := by linarith
                _ = 3 * δ := by ring
            linarith
          subst hS_eq
          exact ⟨P₂, hP₂1, hP₂2, hU₂_d⟩
    have hS₀_T : S₀ = T := by
      by_contra hne
      let Ssub : {S // S ∈ nonTop} := ⟨S₀, Finset.mem_erase.mpr ⟨hne, hS₀_mem⟩⟩
      obtain ⟨k, hk_not⟩ := hnot_W Ssub T₀
      obtain ⟨P', hP'1, hP'2, hU'_d⟩ := hstay k
      have hlt : ‖U (T₀ + k) - (fun i j => c * P' i j * μ j)‖ < δ_of Ssub :=
        lt_of_lt_of_le hU'_d (le_trans (min_le_left _ _) (hδ₀_le_W Ssub))
      exact hk_not (hδ_sub Ssub P' hP'1 hP'2 (U (T₀ + k)) hlt)
    subst hS₀_T
    refine Filter.eventually_atTop.mpr ⟨T₀, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨P', hP'1, hP'2, hU'_d⟩ := hstay k
    exact ⟨P', hP'1, hP'2, lt_of_lt_of_le hU'_d (min_le_right _ _)⟩
  -- Conclusion 3: every non-top column `j ≥ m` converges to `0`
  have hnon_top_zero : ∀ j : Fin n, m ≤ j.val → ∀ i : Fin m,
      Filter.Tendsto (fun t => Y t i j) Filter.atTop (nhds 0) := by
    intro j hj i
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hj_not : j ∉ T := fun h => by
      simp only [T, topSet, Finset.mem_filter, Finset.mem_univ, true_and] at h; omega
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htrap_T (ε * k j) (mul_pos hε (hk j)))
    refine ⟨N, fun t ht => ?_⟩
    obtain ⟨P', _, hP'2, hU_d⟩ := hN t ht
    have hcol : ∑ r : Fin m, P' r j ^ 2 = 0 := by simpa [hj_not] using col_sq_sum_eq_diag_of_proj hP'2 j
    have hp0 : P' i j = 0 := by
      have hle := Finset.single_le_sum (fun r _ => sq_nonneg (P' r j)) (Finset.mem_univ i)
      nlinarith [sq_nonneg (P' i j)]
    have hU_abs : |U t i j| < ε * k j := by
      have h1 := norm_le_pi_norm (U t - (fun r c' => c * P' r c' * μ c')) i
      have h2 := norm_le_pi_norm ((U t - (fun r c' => c * P' r c' * μ c')) i) j
      have h3 : |U t i j - c * P' i j * μ j| < ε * k j := by
        have := lt_of_le_of_lt (le_trans h2 h1) hU_d
        simpa [Real.norm_eq_abs] using this
      simpa [hp0] using h3
    rw [Real.dist_eq, sub_zero]; dsimp only [Y]
    rw [abs_div, abs_of_pos (hk j), div_lt_iff₀ (hk j)]
    exact hU_abs
  -- Conclusion 4: `P_tᵀ * P_t → diag(1_T)`
  have hPTP_lim : Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) Filter.atTop
      (nhds (Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0))) := by
    refine tendsto_pi_nhds.mpr fun j₁ => tendsto_pi_nhds.mpr fun j₂ => ?_
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    let r : ℝ := ε * c * μmin / (4 * (m : ℝ) + 1)
    have hr_pos : 0 < r := by positivity
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Filter.Eventually.and (htrap_T r hr_pos) (hE_norm.eventually (gt_mem_nhds hr_pos)))
    refine ⟨N, fun t ht => ?_⟩
    obtain ⟨⟨P', hP'1, hP'2, hU_d⟩, hE_d⟩ := hN t ht
    have hP_diff : ∀ i j, |P t i j - P' i j| < 2 * r / (c * μmin) := fun i j => by
      have h1 : |U t i j - c * P' i j * μ j| < r :=
        lt_of_le_of_lt (le_trans
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm ((U t - (fun a b => c * P' a b * μ b)) i) j)
          (norm_le_pi_norm (U t - (fun a b => c * P' a b * μ b)) i)) hU_d
      have h2 : |E t i j| < r := by
        exact lt_of_le_of_lt (le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (E t i) j)
          (norm_le_pi_norm (E t) i)) hE_d
      have htri : |c * (P t i j - P' i j) * μ j| < 2 * r := by
        have heq : c * (P t i j - P' i j) * μ j = (U t i j - c * P' i j * μ j) - E t i j := by
          dsimp only [E]; ring
        rw [heq]; linarith [abs_sub (U t i j - c * P' i j * μ j) (E t i j)]
      rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (hμ_pos j)] at htri
      rw [lt_div_iff₀ (mul_pos hc hμmin_pos)]
      nlinarith [hμ_ge j, abs_nonneg (P t i j - P' i j)]
    rw [Real.dist_eq, ← hP'2]
    change |∑ i : Fin m, P t i j₁ * P t i j₂ - ∑ i : Fin m, P' i j₁ * P' i j₂| < ε
    rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin m, (P t i j₁ * P t i j₂ - P' i j₁ * P' i j₂)|
        ≤ ∑ i : Fin m, |P t i j₁ * P t i j₂ - P' i j₁ * P' i j₂| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (4 * r / (c * μmin)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hp1 : |P t i j₁| ≤ 1 := entry_abs_le_one_of_stiefel (polarMat_mul_transpose (hfull t)) i j₁
          have hp2' : |P' i j₂| ≤ 1 := entry_abs_le_one_of_stiefel hP'1 i j₂
          have hsp : P t i j₁ * P t i j₂ - P' i j₁ * P' i j₂ =
              P t i j₁ * (P t i j₂ - P' i j₂) + (P t i j₁ - P' i j₁) * P' i j₂ := by ring
          rw [hsp]
          have ht1 : |P t i j₁ * (P t i j₂ - P' i j₂)| ≤ |P t i j₂ - P' i j₂| := by
            rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hp1
          have ht2 : |(P t i j₁ - P' i j₁) * P' i j₂| ≤ |P t i j₁ - P' i j₁| := by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hp2'
          have heq4 : 2 * r / (c * μmin) + 2 * r / (c * μmin) = 4 * r / (c * μmin) := by ring
          linarith [abs_add_le (P t i j₁ * (P t i j₂ - P' i j₂)) ((P t i j₁ - P' i j₁) * P' i j₂),
            hP_diff i j₁, hP_diff i j₂, heq4]
      _ = (m : ℝ) * (4 * r / (c * μmin)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ < ε := by
          dsimp only [r]
          have hden1 : 0 < c * μmin := mul_pos hc hμmin_pos
          have hden2 : 0 < 4 * (m : ℝ) + 1 := by positivity
          field_simp [hden1.ne', hden2.ne']
          nlinarith
  -- Conclusion 5: `Y_tᵀ * Y_t → diag(if j.val < m then (c / (2 - lam j))² else 0)`
  have hYTY_lim : Filter.Tendsto (fun t => (O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) Filter.atTop
      (nhds (Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0))) := by
    refine tendsto_pi_nhds.mpr fun j₁ => tendsto_pi_nhds.mpr fun j₂ => ?_
    let a : Fin n → ℝ := fun j => c / (2 - lam j)
    have hmain : Filter.Tendsto (fun t => a j₁ * a j₂ * ((O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) j₁ j₂)
        Filter.atTop
        (nhds (Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0) j₁ j₂)) := by
      have ht := (((continuous_apply j₂).comp (continuous_apply j₁)).tendsto _ |>.comp hPTP_lim).const_mul (a j₁ * a j₂)
      have heq_t : a j₁ * a j₂ * Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0) j₁ j₂ =
          Matrix.diagonal (fun j : Fin n => if j.val < m then (c / (2 - lam j)) ^ 2 else 0) j₁ j₂ := by
        by_cases h12 : j₁ = j₂
        · subst h12
          simp only [Matrix.diagonal_apply_eq, T, topSet, Finset.mem_filter, Finset.mem_univ, true_and, a]
          split_ifs <;> ring
        · simp [Matrix.diagonal_apply_ne _ h12]
      simpa [Function.comp_def, heq_t] using ht
    have herr : Filter.Tendsto (fun t =>
        ((O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) j₁ j₂ - a j₁ * a j₂ * ((O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) j₁ j₂)
        Filter.atTop (nhds 0) := by
      have hterm : ∀ i : Fin m, Filter.Tendsto (fun t =>
          Y t i j₁ * Y t i j₂ - a j₁ * a j₂ * (P t i j₁ * P t i j₂)) Filter.atTop (nhds 0) := by
        intro i
        have hY_eq : ∀ t j, Y t i j = a j * P t i j + E t i j / k j := fun t j => by
          dsimp only [Y, E, a, μ]
          have hk_ne : k j ≠ 0 := (hk j).ne'
          have hb_ne : 2 - lam j ≠ 0 := (hb_pos j).ne'
          field_simp [hk_ne, hb_ne]; ring
        have hdiff_eq : (fun t => Y t i j₁ * Y t i j₂ - a j₁ * a j₂ * (P t i j₁ * P t i j₂)) =
            fun t => a j₁ * P t i j₁ * (E t i j₂ / k j₂) +
              (E t i j₁ / k j₁) * (a j₂ * P t i j₂) +
              (E t i j₁ / k j₁) * (E t i j₂ / k j₂) := by
          funext t; rw [hY_eq t j₁, hY_eq t j₂]; ring
        rw [hdiff_eq]
        have hG1 : Filter.Tendsto (fun t => |E t i j₁ / k j₁|) Filter.atTop (nhds 0) := by
          simpa using ((hE_ij i j₁).div_const (k j₁)).abs
        have hG2 : Filter.Tendsto (fun t => |E t i j₂ / k j₂|) Filter.atTop (nhds 0) := by
          simpa using ((hE_ij i j₂).div_const (k j₂)).abs
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
          (by simpa using ((hG2.const_mul (a j₁)).add (hG1.const_mul (a j₂))).add (hG1.mul hG2)))
        have hp1 : |P t i j₁| ≤ 1 := entry_abs_le_one_of_stiefel (polarMat_mul_transpose (hfull t)) i j₁
        have hp2 : |P t i j₂| ≤ 1 := entry_abs_le_one_of_stiefel (polarMat_mul_transpose (hfull t)) i j₂
        have ha1 : 0 < a j₁ := div_pos hc (hb_pos j₁)
        have ha2 : 0 < a j₂ := div_pos hc (hb_pos j₂)
        rw [Real.norm_eq_abs]
        have ht1 : |a j₁ * P t i j₁ * (E t i j₂ / k j₂)| ≤ a j₁ * |E t i j₂ / k j₂| := by
          rw [abs_mul, abs_mul, abs_of_pos ha1]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha1.le hp1) (abs_nonneg _)
        have ht2 : |(E t i j₁ / k j₁) * (a j₂ * P t i j₂)| ≤ a j₂ * |E t i j₁ / k j₁| := by
          rw [abs_mul, abs_mul, abs_of_pos ha2]
          have : a j₂ * |P t i j₂| ≤ a j₂ := mul_le_of_le_one_right ha2.le hp2
          nlinarith [abs_nonneg (E t i j₁ / k j₁)]
        have ht3 : |(E t i j₁ / k j₁) * (E t i j₂ / k j₂)| = |E t i j₁ / k j₁| * |E t i j₂ / k j₂| :=
          abs_mul _ _
        linarith [abs_add_le (a j₁ * P t i j₁ * (E t i j₂ / k j₂) +
            (E t i j₁ / k j₁) * (a j₂ * P t i j₂)) ((E t i j₁ / k j₁) * (E t i j₂ / k j₂)),
          abs_add_le (a j₁ * P t i j₁ * (E t i j₂ / k j₂)) ((E t i j₁ / k j₁) * (a j₂ * P t i j₂))]
      have hsum_eq : (fun t => ((O46WidePolarMatrixAe.toMat (Y t))ᵀ * O46WidePolarMatrixAe.toMat (Y t)) j₁ j₂ -
            a j₁ * a j₂ * ((O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) j₁ j₂) =
          fun t => ∑ i : Fin m, (Y t i j₁ * Y t i j₂ - a j₁ * a j₂ * (P t i j₁ * P t i j₂)) := by
        funext t
        simp only [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat, Matrix.of_apply,
          Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hsum_eq]
      simpa using tendsto_finset_sum Finset.univ fun i _ => hterm i
    simpa using herr.add hmain
  -- Conclusion 6: `V_t → -(c² / 2) * ∑ j ∈ T, μ j`
  have hV_lim : Filter.Tendsto V Filter.atTop (nhds (-(c ^ 2 / 2) * ∑ j ∈ T, μ j)) := by
    let Vhat : ℕ → ℝ := fun t => ∑ j : Fin n, (-(c ^ 2 / 2) * μ j) * ((O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (P t)) j j
    have hVhat_lim : Filter.Tendsto Vhat Filter.atTop (nhds (-(c ^ 2 / 2) * ∑ j ∈ T, μ j)) := by
      have ht : Filter.Tendsto Vhat Filter.atTop
          (nhds (∑ j : Fin n, (-(c ^ 2 / 2) * μ j) *
            Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0) j j)) :=
        tendsto_finset_sum Finset.univ fun j _ =>
          (((continuous_apply j).comp (continuous_apply j)).tendsto _ |>.comp hPTP_lim).const_mul _
      have heq_sum : ∑ j : Fin n, (-(c ^ 2 / 2) * μ j) *
            Matrix.diagonal (fun j : Fin n => if j ∈ T then (1 : ℝ) else 0) j j =
          -(c ^ 2 / 2) * ∑ j ∈ T, μ j := by
        rw [Finset.mul_sum]
        simp only [Matrix.diagonal_apply_eq, mul_ite, mul_one, mul_zero,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      rwa [heq_sum] at ht
    have hV_diff : Filter.Tendsto (fun t => V t - Vhat t) Filter.atTop (nhds 0) := by
      have hV_eq : ∀ t, V t - Vhat t = ∑ j : Fin n, ∑ i : Fin m,
          let F_ij := E t i j / Real.sqrt (k j)
          let Zh_ij := c * P t i j * (μ j / Real.sqrt (k j))
          (1 - lam j / 2) * (2 * Zh_ij * F_ij + F_ij ^ 2) - c * P t i j * E t i j := by
        intro t
        have hS_eq : (O46WidePolarMatrixAe.toMat (U t))ᵀ * (spdSqrt (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ))⁻¹ * O46WidePolarMatrixAe.toMat (U t) =
            (O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (U t) := by
          have hdetU : (O46WidePolarMatrixAe.toMat (U t) * (O46WidePolarMatrixAe.toMat (U t))ᵀ).det ≠ 0 := hfull t
          have hXinv_sym := (isSPD_inv (spdSqrt_spec (isSPD_gram hdetU)).1).1
          dsimp only [P, polarMat]
          rw [if_pos hdetU, toMat_ofMat, Matrix.transpose_mul, hXinv_sym, Matrix.mul_assoc]
        have hterm1 : frobInner (Z t) (Z t) =
            ∑ j : Fin n, ∑ i : Fin m, (c * P t i j * (μ j / Real.sqrt (k j)) + E t i j / Real.sqrt (k j)) ^ 2 := by
          rw [frobInner_self_eq_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          congr 1; dsimp only [Z, E, Matrix.of_apply]; ring
        have hterm2 : frobInner (Z t * Λs) (Z t * Λs) =
            ∑ j : Fin n, ∑ i : Fin m, lam j * (c * P t i j * (μ j / Real.sqrt (k j)) + E t i j / Real.sqrt (k j)) ^ 2 := by
          rw [frobInner_self_eq_sum]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          simp only [Λs, Matrix.mul_diagonal, mul_pow, Real.sq_sqrt (hlam0 j).le, Z, E, Matrix.of_apply]
          have hsq_ne : Real.sqrt (k j) ≠ 0 := (Real.sqrt_pos.mpr (hk j)).ne'
          field_simp [hsq_ne]; ring
        have hterm3 : Matrix.trace ((O46WidePolarMatrixAe.toMat (P t))ᵀ * O46WidePolarMatrixAe.toMat (U t)) =
            ∑ j : Fin n, ∑ i : Fin m, P t i j * (c * P t i j * μ j + E t i j) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
            O46WidePolarMatrixAe.toMat, Matrix.of_apply]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          congr 1; dsimp only [E]; ring
        have hhat : Vhat t = ∑ j : Fin n, ∑ i : Fin m,
            ((1 - lam j / 2) * (c * P t i j * (μ j / Real.sqrt (k j))) ^ 2 -
              c * (P t i j * (c * P t i j * μ j))) := by
          dsimp only [Vhat]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, O46WidePolarMatrixAe.toMat,
            Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsq : Real.sqrt (k j) ^ 2 = k j := Real.sq_sqrt (hk j).le
          have hk_ne : k j ≠ 0 := (hk j).ne'
          have hb_ne : 2 - lam j ≠ 0 := (hb_pos j).ne'
          rw [show (c * P t i j * (μ j / Real.sqrt (k j))) ^ 2 = c ^ 2 * P t i j ^ 2 * (μ j ^ 2 / k j) by
            rw [mul_pow, mul_pow, div_pow, hsq]]
          dsimp only [μ]
          field_simp [hk_ne, hb_ne]; ring
        dsimp only [V]
        rw [hS_eq, hterm1, hterm2, hterm3, hhat, Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [show (fun t => V t - Vhat t) = _ from funext hV_eq]
      have hsumm : ∀ (j : Fin n) (i : Fin m), Filter.Tendsto (fun t =>
          (1 - lam j / 2) * (2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)) +
            (E t i j / Real.sqrt (k j)) ^ 2) - c * P t i j * E t i j) Filter.atTop (nhds 0) := by
        intro j i
        have hF : Filter.Tendsto (fun t => |E t i j / Real.sqrt (k j)|) Filter.atTop (nhds 0) := by
          simpa using ((hE_ij i j).div_const (Real.sqrt (k j))).abs
        have hEa : Filter.Tendsto (fun t => |E t i j|) Filter.atTop (nhds 0) := by
          simpa using (hE_ij i j).abs
        let c1 : ℝ := 1 - lam j / 2
        have hc1_pos : 0 < c1 := by dsimp only [c1]; linarith [hlam1 j]
        let Bz : ℝ := c * (μ j / Real.sqrt (k j))
        have hBz_pos : 0 < Bz := mul_pos hc (div_pos (hμ_pos j) (Real.sqrt_pos.mpr (hk j)))
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_)
          (by simpa using (((hF.const_mul (2 * Bz)).add (hF.pow 2)).const_mul c1).add (hEa.const_mul c)))
        have hp : |P t i j| ≤ 1 := entry_abs_le_one_of_stiefel (polarMat_mul_transpose (hfull t)) i j
        rw [Real.norm_eq_abs]
        have hzh : |c * P t i j * (μ j / Real.sqrt (k j))| ≤ Bz := by
          rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_pos (div_pos (hμ_pos j) (Real.sqrt_pos.mpr (hk j)))]
          dsimp only [Bz]; nlinarith [div_pos (hμ_pos j) (Real.sqrt_pos.mpr (hk j))]
        have h1 : |2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)) +
            (E t i j / Real.sqrt (k j)) ^ 2| ≤
            2 * Bz * |E t i j / Real.sqrt (k j)| + |E t i j / Real.sqrt (k j)| ^ 2 := by
          have htri := abs_add_le
            (2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)))
            ((E t i j / Real.sqrt (k j)) ^ 2)
          have ha1 : |2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j))| ≤
              2 * Bz * |E t i j / Real.sqrt (k j)| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            nlinarith [abs_nonneg (E t i j / Real.sqrt (k j))]
          rw [show |(E t i j / Real.sqrt (k j)) ^ 2| = |E t i j / Real.sqrt (k j)| ^ 2 by
            rw [abs_pow]] at htri
          linarith
        have h2 : |c * P t i j * E t i j| ≤ c * |E t i j| := by
          rw [abs_mul, abs_mul, abs_of_pos hc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hp) hc.le
        calc |c1 * (2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)) +
                (E t i j / Real.sqrt (k j)) ^ 2) - c * P t i j * E t i j|
            ≤ |c1 * (2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)) +
                (E t i j / Real.sqrt (k j)) ^ 2)| + |c * P t i j * E t i j| := abs_sub _ _
          _ = c1 * |2 * (c * P t i j * (μ j / Real.sqrt (k j))) * (E t i j / Real.sqrt (k j)) +
                (E t i j / Real.sqrt (k j)) ^ 2| + |c * P t i j * E t i j| := by
                rw [abs_mul, abs_of_pos hc1_pos]
          _ ≤ c1 * (2 * Bz * |E t i j / Real.sqrt (k j)| + |E t i j / Real.sqrt (k j)| ^ 2) +
                c * |E t i j| := add_le_add (mul_le_mul_of_nonneg_left h1 hc1_pos.le) h2
          _ = c1 * (2 * Bz * |E t i j / Real.sqrt (k j)| + (E t i j / Real.sqrt (k j)) ^ 2) +
                c * |E t i j| := by rw [sq_abs]
      simpa using tendsto_finset_sum Finset.univ fun j _ =>
        tendsto_finset_sum Finset.univ fun i _ => hsumm j i
    simpa using hV_diff.add hVhat_lim
  exact ⟨hY_step, hdet_ne, hnon_top_zero, hPTP_lim, hYTY_lim, hV_lim⟩

end TheoryLab.NNSubRiemannian.O46WidePolarMatrixAeConv
