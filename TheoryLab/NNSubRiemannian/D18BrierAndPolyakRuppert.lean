import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M16KVQuantHellingerAndMajority
import TheoryLab.NNSubRiemannian.M17PipelineChinchillaAndRenyi
import TheoryLab.NNSubRiemannian.O19ProjSubgradNS3IterAndCond

/-!
# D18 (`D01 × D04 × D15 × D16 × D17 × O19 × M16 × M17` | Deepens `D-1`, `D-2`, `D-3`, `D-4`, `D-5`):
# Strictly Proper `Brier` Scoring Rule & `Gini–TV–KL` Calibration Chain, and Hilbert `Polyak–Ruppert` Bias–Variance Averaging

Formalizes two tightly cross-coupled learning-dynamics & calibration theorems uniting
`M16`, `M17`, `D15`, and `O19`:

1. **Strict Properness of `Brier` Score, `Gini`–`collProb` Minimum & `TV–KL` Calibration Chain
   (`brier_strictly_proper_and_kl_bound`)**:
   - Reuses `M17.collProb`, `M16.tvDist`, `M16.tv_hellinger_kl_hierarchy`, and `D15.klDiv`.
   - Defines `brierLoss p q = ∑_i p_i * (1 - 2 * q_i + collProb q)`.
   - For ANY `K ≥ 1` and distributions `p, q : Fin K → ℝ` (`0 ≤ p_i, 0 ≤ q_i, ∑ p = ∑ q = 1`):
     - Exact excess-risk identity: **`brierLoss p q - brierLoss p p = ∑_i (p_i - q_i)²`**;
     - Global minimum & **strict properness**: **`brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p)`**;
     - Exact Gini-impurity minimum: **`brierLoss p p = 1 - collProb p`** with
       **`0 ≤ brierLoss p p ∧ brierLoss p p ≤ 1 - 1 / K`**;
     - Exact `L₁/TV` calibration bounds: **`∑ (p_i - q_i)² ≤ 2 * tvDist p q`** and
       **`∑ (p_i - q_i)² ≤ 4 * (tvDist p q)²`**;
     - For strictly positive `p, q`: exact **`KL` calibration upper bound**
       **`brierLoss p q - brierLoss p p ≤ 4 * klDiv p q`**!

2. **Hilbert-Space `Polyak–Ruppert` Parallel-Axis Decomposition & `O(1/√T)` Ergodic Convergence
   (`hilbert_polyak_ruppert_and_psgd`)**:
   - Reuses `O19.hilbert_proj_subgrad_regret` and `O18.gradClip`.
   - Over ANY real inner-product space `E`, `T ≥ 1`, defines `avgIter x T = (T : ℝ)⁻¹ • ∑_{t < T} x t`:
     - Exact Hilbert bias–variance / parallel-axis identity:
       **`(1 / T) * ∑_{t < T} ‖x t - x_*‖² = ‖avgIter x T - x_*‖² + (1 / T) * ∑_{t < T} ‖x t - avgIter x T‖²`**;
     - Exact Jensen inequality: **`‖avgIter x T - x_*‖² ≤ (1 / T) * ∑_{t < T} ‖x t - x_*‖²`**;
     - Direct `O19` coupling: for ANY convex `f : E → ℝ` satisfying `f (avgIter x T) ≤ (1/T) ∑ f (x t)`
       and `∀ t < T, f (x t) - f x_* ≤ ⟪g t, x t - x_*⟫_ℝ` along `x (t+1) = gradClip C (x t - η* • g t)`
       with `η* = D / (G √T)`, exact last-iterate-free guarantee **`f (avgIter x T) - f x_* ≤ D * G / √T`**!

3. **Concrete Quantitative Witnesses (`brier_pr_d18_witness`)**:
   - `K = 3`, `p = (1/2, 1/4, 1/4)`, `q = (1/3, 1/3, 1/3)`:
     `brierLoss p p = 5/8`, `brierLoss p q = 2/3`, exact gap `1/24`, `tvDist p q = 1/6`, `1/24 ≤ 1/9`;
   - `ℝ²` `Polyak–Ruppert` average of `x_0 = (1, 3), x_1 = (3, 1)` around `(0, 0)`:
     `avgIter = (2, 2)`, exact `10 = 8 + 2`.
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Strictly Proper `Brier` Scoring Rule & `Gini–TV–KL` Calibration Chain -/

section BrierScore

/-- Expected multi-class Brier scoring rule `∑_i p_i * (1 - 2 * q_i + ∑_j q_j²)`, reusing `M17.collProb`. -/
def brierLoss {K : ℕ} (p q : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, p i * (1 - 2 * q i + collProb q)

/-- **D18 Theorem 1 (Strict Properness of `Brier` Score, `Gini`–`collProb` Minimum & `TV–KL` Chain)**:
Reusing `M17.collProb`, `M16.tvDist`, `M16.tv_hellinger_kl_hierarchy`, and `D15.klDiv`:
1. Exact excess-risk identity: `brierLoss p q - brierLoss p p = ∑_i (p_i - q_i)²`;
2. Strict properness: `brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p)`;
3. Exact Gini-impurity minimum: `brierLoss p p = 1 - collProb p ∧ 0 ≤ brierLoss p p ∧ brierLoss p p ≤ 1 - 1 / K`;
4. `TV` calibration bounds: `∑_i (p_i - q_i)² ≤ 2 * tvDist p q ∧ ∑_i (p_i - q_i)² ≤ 4 * (tvDist p q)²`;
5. `KL` calibration bound (for strictly positive `p, q`): `brierLoss p q - brierLoss p p ≤ 4 * klDiv p q`. -/
theorem brier_strictly_proper_and_kl_bound {K : ℕ} (hK : 1 ≤ K) (p q : Fin K → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ i, 0 ≤ q i)
    (hsp : ∑ i : Fin K, p i = 1) (hsq : ∑ i : Fin K, q i = 1) :
    (brierLoss p q - brierLoss p p = ∑ i : Fin K, (p i - q i) ^ 2) ∧
    (brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p)) ∧
    (brierLoss p p = 1 - collProb p ∧ 0 ≤ brierLoss p p ∧ brierLoss p p ≤ 1 - 1 / (K : ℝ)) ∧
    (∑ i : Fin K, (p i - q i) ^ 2 ≤ 2 * tvDist p q ∧
      ∑ i : Fin K, (p i - q i) ^ 2 ≤ 4 * (tvDist p q) ^ 2) ∧
    ((∀ i, 0 < p i) → (∀ i, 0 < q i) → brierLoss p q - brierLoss p p ≤ 4 * klDiv p q) := by
  have hrewrite : ∀ r : Fin K → ℝ, brierLoss p r = 1 - 2 * ∑ i : Fin K, p i * r i + collProb r := by
    intro r
    unfold brierLoss
    have : ∀ i : Fin K, p i * (1 - 2 * r i + collProb r) =
        p i - 2 * (p i * r i) + p i * collProb r := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsp]
    ring
  have hpp : brierLoss p p = 1 - collProb p := by
    rw [hrewrite p]
    have hdiag : ∑ i : Fin K, p i * p i = collProb p := by
      unfold collProb; refine Finset.sum_congr rfl fun i _ => (sq (p i)).symm
    rw [hdiag]; ring
  have hexcess : brierLoss p q - brierLoss p p = ∑ i : Fin K, (p i - q i) ^ 2 := by
    rw [hrewrite q, hpp]
    have hsq_exp : ∑ i : Fin K, (p i - q i) ^ 2 =
        collProb p - 2 * ∑ i : Fin K, p i * q i + collProb q := by
      have ht : ∀ i : Fin K, (p i - q i) ^ 2 = p i ^ 2 - 2 * (p i * q i) + q i ^ 2 := fun i => by ring
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    linarith [hsq_exp]
  have hsum_nn : 0 ≤ ∑ i : Fin K, (p i - q i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hproper : brierLoss p p ≤ brierLoss p q ∧ (brierLoss p q = brierLoss p p ↔ q = p) := by
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hz : ∑ i : Fin K, (p i - q i) ^ 2 = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (p i - q i))).mp hz
      funext i
      have hi := hall i (Finset.mem_univ i)
      nlinarith
    · intro hqp; rw [hqp]
  have hglo : 0 ≤ brierLoss p p := by
    rw [hpp]
    have hp_le1 : ∀ i : Fin K, p i ≤ 1 := fun i =>
      (Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)).trans_eq hsp
    have hcle : collProb p ≤ 1 := by
      unfold collProb
      calc ∑ i : Fin K, p i ^ 2
          ≤ ∑ i : Fin K, p i := Finset.sum_le_sum fun i _ => by nlinarith [hp0 i, hp_le1 i]
        _ = 1 := hsp
    linarith
  have hghi : brierLoss p p ≤ 1 - 1 / (K : ℝ) := by
    rw [hpp]
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqnn : 0 ≤ ∑ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2 = collProb p - 1 / (K : ℝ) := by
      have ht : ∀ i : Fin K, (p i - 1 / (K : ℝ)) ^ 2 =
          p i ^ 2 - (2 / (K : ℝ)) * p i + (1 / (K : ℝ)) ^ 2 := fun i => by ring
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hsp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      unfold collProb
      field_simp [hKpos.ne']
      ring
    linarith
  have htv_lin : ∑ i : Fin K, (p i - q i) ^ 2 ≤ 2 * tvDist p q := by
    unfold tvDist
    have h2tv : 2 * ((1 / 2) * ∑ i : Fin K, |p i - q i|) = ∑ i : Fin K, |p i - q i| := by ring
    rw [h2tv]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp1 : p i ≤ 1 :=
      (Finset.single_le_sum (f := p) (fun j _ => hp0 j) (Finset.mem_univ i)).trans_eq hsp
    have hq1 : q i ≤ 1 :=
      (Finset.single_le_sum (f := q) (fun j _ => hq0 j) (Finset.mem_univ i)).trans_eq hsq
    have habs : |p i - q i| ≤ 1 := abs_le.mpr ⟨by linarith [hp0 i], by linarith [hq0 i]⟩
    have hsqabs : (p i - q i) ^ 2 = |p i - q i| ^ 2 := (sq_abs _).symm
    rw [hsqabs]
    nlinarith [abs_nonneg (p i - q i)]
  have htv_sq : ∑ i : Fin K, (p i - q i) ^ 2 ≤ 4 * (tvDist p q) ^ 2 := by
    unfold tvDist
    have h4 : 4 * ((1 / 2) * ∑ i : Fin K, |p i - q i|) ^ 2 = (∑ i : Fin K, |p i - q i|) ^ 2 := by ring
    rw [h4]
    have hsum_abs : ∑ i : Fin K, (p i - q i) ^ 2 = ∑ i : Fin K, |p i - q i| ^ 2 :=
      Finset.sum_congr rfl fun i _ => (sq_abs _).symm
    rw [hsum_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)
  have hkl : (∀ i, 0 < p i) → (∀ i, 0 < q i) → brierLoss p q - brierLoss p p ≤ 4 * klDiv p q := by
    intro hp hq
    have hhier := tv_hellinger_kl_hierarchy p q hp hq hsp hsq
    have hpin := hhier.2.2.2
    have htv_nn : 0 ≤ tvDist p q := by
      unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hkl_nn : 0 ≤ klDiv p q := by
      have h2 := hhier.2.2.1; linarith [hhier.1.2.1]
    have hsq_kl : (tvDist p q) ^ 2 ≤ klDiv p q := by
      calc (tvDist p q) ^ 2
          ≤ (Real.sqrt (klDiv p q)) ^ 2 := by nlinarith [Real.sqrt_nonneg (klDiv p q)]
        _ = klDiv p q := Real.sq_sqrt hkl_nn
    linarith [hexcess, htv_sq]
  exact ⟨hexcess, hproper, ⟨hpp, hglo, hghi⟩, ⟨htv_lin, htv_sq⟩, hkl⟩

end BrierScore

/-! ### 2. Hilbert-Space `Polyak–Ruppert` Bias–Variance Decomposition & `O(1/√T)` Ergodic Rate -/

section PolyakRuppert

/-- Uniform `Polyak–Ruppert` iterate average `(1 / T) • ∑_{t < T} x t` in any real normed space `E`. -/
noncomputable def avgIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℕ → E) (T : ℕ) : E :=
  ((T : ℝ)⁻¹) • ∑ t ∈ Finset.range T, x t

/-- **D18 Theorem 2 (Hilbert-Space `Polyak–Ruppert` Parallel-Axis Law & `O(1/√T)` Ergodic Rate)**:
Over ANY real inner-product space `E` and `T ≥ 1`:
1. Exact parallel-axis / bias–variance identity:
   `(1 / T) * ∑_{t < T} ‖x t - x_*‖² = ‖avgIter x T - x_*‖² + (1 / T) * ∑_{t < T} ‖x t - avgIter x T‖²`;
2. Exact Jensen bound: `‖avgIter x T - x_*‖² ≤ (1 / T) * ∑_{t < T} ‖x t - x_*‖²`;
3. Direct `O19` coupling: for ANY convex `f : E → ℝ` obeying `f (avgIter x T) ≤ (1/T) ∑ f (x t)`
   and `∀ t < T, f (x t) - f x_* ≤ ⟪g t, x t - x_*⟫_ℝ` along `x (t+1) = gradClip C (x t - η* • g t)`
   (`η* = D / (G √T)`), proves last-iterate-free **`f (avgIter x T) - f x_* ≤ D * G / √T`**! -/
theorem hilbert_polyak_ruppert_and_psgd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (xStar : E) {T : ℕ} (hT : 1 ≤ T) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2 =
      ‖avgIter x T - xStar‖ ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - avgIter x T‖ ^ 2) ∧
    (‖avgIter x T - xStar‖ ^ 2 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2) ∧
    (∀ (f : E → ℝ) (g : ℕ → E) {C D G : ℝ},
      0 < C → ‖xStar‖ ≤ C → 0 < D → 0 < G →
      let η := D / (G * Real.sqrt T)
      ‖x 0 - xStar‖ ≤ D →
      (∀ t < T, ‖g t‖ ≤ G) →
      (∀ t < T, x (t + 1) = gradClip C (x t - η • g t)) →
      f (avgIter x T) ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (x t) →
      (∀ t < T, f (x t) - f xStar ≤ inner ℝ (g t) (x t - xStar)) →
      f (avgIter x T) - f xStar ≤ D * G / Real.sqrt T) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hzero : ∑ t ∈ Finset.range T, (x t - avgIter x T) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ T (avgIter x T)]
    unfold avgIter
    rw [smul_smul, mul_inv_cancel₀ hT_pos.ne', one_smul, sub_self]
  have hpar : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2 =
      ‖avgIter x T - xStar‖ ^ 2 +
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - avgIter x T‖ ^ 2 := by
    have hpt : ∀ t : ℕ, ‖x t - xStar‖ ^ 2 =
        ‖x t - avgIter x T‖ ^ 2 + 2 * inner ℝ (x t - avgIter x T) (avgIter x T - xStar) +
          ‖avgIter x T - xStar‖ ^ 2 := by
      intro t
      have hd : x t - xStar = (x t - avgIter x T) + (avgIter x T - xStar) := by abel
      rw [hd, norm_add_sq_real]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← sum_inner, hzero, inner_zero_left, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hT_pos.ne']
    ring
  have hjensen : ‖avgIter x T - xStar‖ ^ 2 ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - xStar‖ ^ 2 := by
    have hvar : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ‖x t - avgIter x T‖ ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [hpar]
  refine ⟨hpar, hjensen, ?_⟩
  intro f g C D G hC hxS hD hG η hD0 hGb hstep hfjens hsub
  have hreg := (hilbert_proj_subgrad_regret (E := E) hC x g xStar hxS).2 hD hG hT hD0 hGb hstep
  have hfsum : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (x t) - f xStar ≤
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, inner ℝ (g t) (x t - xStar) := by
    have hconst : (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, f xStar = f xStar := by
      simp [Finset.sum_const, Finset.card_range]; field_simp [hT_pos.ne']
    have hlhs : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f (x t) - f xStar =
        (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (f (x t) - f xStar) := by
      rw [Finset.sum_sub_distrib, mul_sub, hconst]
    rw [hlhs]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun t ht => hsub t (Finset.mem_range.mp ht)) (by positivity)
  linarith

end PolyakRuppert

/-! ### 3. Concrete Quantitative Witnesses (`brier_pr_d18_witness`) -/

section Witnesses

/-- **D18 Theorem 3 (Concrete Quantitative Witnesses)**:
1. `K = 3`, `p = (1/2, 1/4, 1/4)`, `q = (1/3, 1/3, 1/3)`:
   `brierLoss p p = 5/8`, `brierLoss p q = 2/3`, exact excess `1/24`, `tvDist p q = 1/6`, `1/24 ≤ 1/9`;
2. `ℝ²` `Polyak–Ruppert` average of `x_0 = (1, 3), x_1 = (3, 1)` around `(0, 0)`:
   `avgIter x 2 = (2, 2)`, exact `10 = 8 + 2`. -/
theorem brier_pr_d18_witness :
    (let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
     let q : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
     brierLoss p p = 5 / 8 ∧ brierLoss p q = 2 / 3 ∧
     brierLoss p q - brierLoss p p = 1 / 24 ∧
     tvDist p q = 1 / 6 ∧
     (1 / 24 : ℝ) ≤ 4 * (tvDist p q) ^ 2) ∧
    (let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t =>
       if t = 0 then (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 3]
       else (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 1]
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t‖ ^ 2 = 10 ∧
     ‖avgIter x 2‖ ^ 2 = 8 ∧
     (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t - avgIter x 2‖ ^ 2 = 2) := by
  refine ⟨?_, ?_⟩
  · intro p q
    have hp0 : ∀ i : Fin 3, 0 ≤ p i := fun i => by fin_cases i <;> simp [p] <;> norm_num
    have hq0 : ∀ i : Fin 3, 0 ≤ q i := fun i => by fin_cases i <;> simp [q] <;> norm_num
    have hsp : ∑ i : Fin 3, p i = 1 := by simp [p, Fin.sum_univ_three]; norm_num
    have hsq : ∑ i : Fin 3, q i = 1 := by simp [q, Fin.sum_univ_three]; norm_num
    have hpp : brierLoss p p = 5 / 8 := by
      unfold brierLoss collProb; simp [p, Fin.sum_univ_three]; norm_num
    have hpq : brierLoss p q = 2 / 3 := by
      unfold brierLoss collProb; simp [p, q, Fin.sum_univ_three]; norm_num
    have htv : tvDist p q = 1 / 6 := by
      unfold tvDist; simp [p, q, Fin.sum_univ_three]; norm_num
    have hbd := (brier_strictly_proper_and_kl_bound (by norm_num) p q hp0 hq0 hsp hsq).2.2.2.1.2
    have hgap : brierLoss p q - brierLoss p p = 1 / 24 := by linarith
    refine ⟨hpp, hpq, hgap, htv, ?_⟩
    rw [htv]; norm_num
  · intro x
    have hsum1 : (1 / 2 : ℝ) * ∑ t ∈ Finset.range 2, ‖x t‖ ^ 2 = 10 := by
      simp [Finset.sum_range_succ, x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have havg : ‖avgIter x 2‖ ^ 2 = 8 := by
      unfold avgIter
      simp [Finset.sum_range_succ, x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    have hpar := (hilbert_polyak_ruppert_and_psgd.{0} (E := EuclideanSpace ℝ (Fin 2)) x 0
      (by norm_num : 1 ≤ 2)).1
    simp only [sub_zero, Nat.cast_ofNat] at hpar
    exact ⟨hsum1, havg, by linarith⟩

end Witnesses

end TheoryLab.NNSubRiemannian
