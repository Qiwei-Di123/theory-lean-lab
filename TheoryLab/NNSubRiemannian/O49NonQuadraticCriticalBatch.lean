import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O05AdaptiveAndCriticalBatch

/-!
# O49 (`O-4` | `O05 × D04 × O37`):
# Non-Quadratic Critical Batch Size Under Trajectory-Dependent Sampling
# (With/Without Replacement, Expected Smoothness, `PL` Phase Transitions & Proxy Failures)

Closes the open gap in `FRAMEWORK.md` **`O-4`** (*"open: non-quadratic critical batch size under
trajectory-dependent sampling"*), extending `O05` (which handled only a 1-step static quadratic
with fixed uncorrelated additive noise `σ²`):

1. **Exact Finite-Population Mini-Batch Variance (With & Without Replacement)**:
   - `finset_mb_mean_and_var_with_repl`: exact unbiasedness, variance `V(g) / B`, and second
     moment `‖μ‖² + V(g) / B` over all `n^B` uniform with-replacement mini-batches (via a clean
     `Fin.consEquiv` induction on `B`).
   - `finset_mb_mean_and_var_without_repl`: exact unbiasedness, finite-population correction (FPC)
     variance `((n - B) / (B * (n - 1))) * V(g)` over all `C(n, B)` uniform without-replacement
     subsets (`2 ≤ n`, `1 ≤ B ≤ n`), exact `0` at full batch `B = n`, and strict variance
     reduction over with-replacement for all `2 ≤ B ≤ n` whenever `V(g) > 0`.
   - `wo_onestep_optimal_step_and_improvement`: bridges directly into `O05.batchDescent` and
     `O05.critical_batch_size_and_pareto_law` to give the exact finite-dataset `B_crit` shift and
     strict 1-step optimal-descent advantage of without-replacement sampling.

2. **Individual Smoothness → State-Dependent Expected Smoothness & Dynamic NSR Sandwich**:
   - `individual_smooth_implies_expected_smoothness`: proves WITHOUT assuming any ABG/SGC
     inequality that individual `L_i`-smoothness (`L_i ≤ L_max`) + lower bounds `f_i ≥ f_i^*` yield
     `V(x) ≤ 2 L_max (F(x) - F_*) + σ_int² - ‖∇F(x)‖²`, where `σ_int² = 2 L_max (F_* - (1/n) ∑ f_i^*)`.
   - `trajectory_nsr_two_sided_sandwich`: two-sided bound on the instantaneous noise-to-signal
     ratio `V(x) / ‖∇F(x)‖²` along any `L`-smooth `μ`-PL trajectory, proving uniform `O(1)`
     boundedness when `σ² = 0` vs. `Ω(1 / (F(x) - F_*))` divergence when `σ² > 0`.

3. **Exact Multi-Step Trajectory-Dependent `PL` Convergence & `B_crit` Phase Transitions**:
   - `trajExpectWR` / `trajExpectWO`: genuine recursive expectation over all `(n^B)^t` / `C(n, B)^t`
     mini-batch trajectories with monotonicity, affinity, and exact geometric tower unrolling.
   - `nonquad_interp_global_linear_conv_wr` & `_wo`: global linear convergence (NO convexity,
     NO noise floor) for arbitrary `L`-smooth, `μ`-PL finite sums under interpolation (`σ² = 0`).
   - `nonquad_wo_eval_dichotomy`: exact 3-way linear-in-`B` dichotomy for without-replacement
     total gradient evaluations `B + ((n - B)/(n - 1))(ρ - 1)`: `B = 1` uniquely wins for `ρ < n`,
     all `B` tie at `ρ = n`, and full-batch `B = n` uniquely wins for `ρ > n`.
   - `nonquad_noninterp_target_phase_transition_wr` & `_wo`: exact `ε`-target admissible step size
     `η_adm(B, ε) = min (1/(L(1 + c(B)(ρ - 1)))) (μ ε / (L c(B) σ²))`, exact `B_crit(ε) =
     σ² / (μ ε) - (ρ - 1)` separating Phase I (curvature-limited) from Phase II (`Θ(1/ε)`
     exploding `B_crit` with linear-scaling regime vs. saturating regime), and full `t`-step
     guarantee `𝔼[F(x_t) - F_*] ≤ ε`.
   - `nonquad_expected_smoothness_pl_conv_wr` & `_wo`: chains `individual_smooth_implies_expected_smoothness`
     directly into multi-step `PL` convergence with NO SGC assumption.

4. **Concrete Non-Quadratic Witnesses & Static-Proxy Failure Separations**:
   - `nonconvexPLObj x = (1/2) x^2 + sin^2 x`: strictly non-convex (`F''(π/2) = -1 < 0`), globally
     `3`-smooth and `(1/27)`-PL on all of `ℝ`; interpolated split has constant `NSR = 1/4` and
     global linear convergence, while non-interpolated split has `σ² = 1 > 0` and unbounded NSR
     divergence as `x → 0`.
   - `interp2D`: convex interpolated non-orthogonal 2-sample sum `f₀(x,y) = ½(x-2y)²`,
     `f₁(x,y) = ½(x+2y)²` on `EuclideanSpace ℝ (Fin 2)` exhibiting a `16×` fast-to-slow dynamic
     NSR jump (`1/4 → 4`), flipping without-replacement optimality from `B = 1` (`5/4 < 2`) to
     full batch `B = 2` (`2 < 5`), and causing a fixed `B = 1` step size `η = 1/4` calibrated on
     early-stage gradient diversity to drop loss at `(0, 1)` (`-15/8`) yet **increase** expected
     loss at `(1, 0)` (`+9/32 > 0`) while full-batch `B = 2` drops (`-7/32 < 0`).
-/

namespace TheoryLab.NNSubRiemannian.O49NonQuadCritBatch

open Finset
open TheoryLab.NNSubRiemannian (batchDescent critical_batch_size_and_pareto_law)

/-! ## Section 1: Exact Finite-Population Mini-Batch Mean & Variance -/

section FinitePopMB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Empirical mean of `n` vectors in a real inner product space. -/
noncomputable def empMean {n : ℕ} (g : Fin n → E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i

/-- Empirical per-sample variance `(1/n) ∑_i ‖g_i - μ‖²`. -/
noncomputable def empVar {n : ℕ} (g : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i - empMean g‖ ^ 2

/-- Average over a with-replacement index tuple `idx : Fin B → Fin n`. -/
noncomputable def batchAvgWR {n B : ℕ} (g : Fin n → E) (idx : Fin B → Fin n) : E :=
  (B : ℝ)⁻¹ • ∑ k : Fin B, g (idx k)

/-- Average over a without-replacement subset `S ⊆ Fin n` of target size `B`. -/
noncomputable def batchAvgWO {n : ℕ} (B : ℕ) (g : Fin n → E) (S : Finset (Fin n)) : E :=
  (B : ℝ)⁻¹ • ∑ i ∈ S, g i

/-- Exact uniform expectation over all `n^B` with-replacement mini-batches. -/
noncomputable def unifExpectWR {n B : ℕ} (φ : (Fin B → Fin n) → ℝ) : ℝ :=
  ((n : ℝ) ^ B)⁻¹ * ∑ idx : Fin B → Fin n, φ idx

/-- Exact uniform vector expectation over all `n^B` with-replacement mini-batches. -/
noncomputable def unifExpectWRVec {n B : ℕ} (φ : (Fin B → Fin n) → E) : E :=
  ((n : ℝ) ^ B)⁻¹ • ∑ idx : Fin B → Fin n, φ idx

/-- Exact uniform expectation over all `C(n, B)` without-replacement subsets of size `B`. -/
noncomputable def unifExpectWO {n B : ℕ} (φ : Finset (Fin n) → ℝ) : ℝ :=
  ((Nat.choose n B : ℕ) : ℝ)⁻¹ * ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, φ S

/-- Exact uniform vector expectation over all `C(n, B)` without-replacement subsets of size `B`. -/
noncomputable def unifExpectWOVec {n B : ℕ} (φ : Finset (Fin n) → E) : E :=
  ((Nat.choose n B : ℕ) : ℝ)⁻¹ • ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, φ S

/-- Variance factor `1/B` for with-replacement mini-batches. -/
noncomputable def sampleCoeffWR (B : ℕ) : ℝ :=
  (B : ℝ)⁻¹

/-- Finite-population-corrected variance factor `(n - B) / (B * (n - 1))` without replacement. -/
noncomputable def sampleCoeffWO (n B : ℕ) : ℝ :=
  ((n : ℝ) - (B : ℝ)) / ((B : ℝ) * ((n : ℝ) - 1))

lemma empVar_nonneg {n : ℕ} (g : Fin n → E) : 0 ≤ empVar g := by
  unfold empVar
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (sum_nonneg fun _ _ => sq_nonneg _)

lemma sum_sub_empMean_eq_zero {n : ℕ} (hn : 0 < n) (g : Fin n → E) :
    ∑ i : Fin n, (g i - empMean g) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, empMean,
    smul_smul, mul_inv_cancel₀ hn_ne, one_smul, sub_self]

/-- Exact bias-variance identity `empVar g = (1/n) ∑ ‖g_i‖² - ‖empMean g‖²`. -/
lemma empVar_eq_secondMoment_sub {n : ℕ} (hn : 0 < n) (g : Fin n → E) :
    empVar g = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i‖ ^ 2 - ‖empMean g‖ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hexp : ∀ i : Fin n, ‖g i - empMean g‖ ^ 2 =
      ‖g i‖ ^ 2 - 2 * inner ℝ (g i) (empMean g) + ‖empMean g‖ ^ 2 := fun i =>
    norm_sub_sq_real (g i) (empMean g)
  unfold empVar
  simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_eq : ∑ i : Fin n, g i = (n : ℝ) • empMean g := by
    simp only [empMean, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  rw [hsum_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp [hn_ne]
  ring

lemma sampleCoeffWO_nonneg {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) :
    0 ≤ sampleCoeffWO n B := by
  unfold sampleCoeffWO
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB1)
  have hnum : (0 : ℝ) ≤ (n : ℝ) - (B : ℝ) := by
    have : (B : ℝ) ≤ n := by exact_mod_cast hBn
    linarith
  exact div_nonneg hnum (mul_pos hB_pos hn_sub).le

lemma sampleCoeffWO_le_WR {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (_hBn : B ≤ n) :
    sampleCoeffWO n B ≤ sampleCoeffWR B := by
  unfold sampleCoeffWO sampleCoeffWR
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB1)
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hB_pos hn_sub) hB_pos]
  have h1 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  nlinarith

lemma sampleCoeffWO_lt_WR {n B : ℕ} (h2 : 2 ≤ n) (hB2 : 2 ≤ B) (_hBn : B ≤ n) :
    sampleCoeffWO n B < sampleCoeffWR B := by
  unfold sampleCoeffWO sampleCoeffWR
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hn_sub : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  rw [inv_eq_one_div, div_lt_div_iff₀ (mul_pos hB_pos hn_sub) hB_pos]
  have h1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  nlinarith

/-- Induction for the unnormalized sum of batch sums over `Fin B → Fin n`. -/
lemma sum_batch_vec_with_repl (n : ℕ) (v : Fin n → E) :
    ∀ B : ℕ, ∑ idx : Fin B → Fin n, ∑ k : Fin B, v (idx k) =
      ((B * n ^ (B - 1) : ℕ) : ℝ) • ∑ a : Fin n, v a
  | 0 => by simp
  | B + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (B + 1) => Fin n)).sum_comp
      (fun idx : Fin (B + 1) → Fin n => ∑ k : Fin (B + 1), v (idx k)), Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin n) (idx' : Fin B → Fin n),
        ∑ k : Fin (B + 1), v ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin n) (a, idx')) k) =
          v a + ∑ k : Fin B, v (idx' k) := by
      intro a idx'
      rw [Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hsplit, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [sum_batch_vec_with_repl n v B]
    have h1 : ∀ a : Fin n, n ^ B • v a = ((n ^ B : ℕ) : ℝ) • v a := fun a =>
      (Nat.cast_smul_eq_nsmul ℝ (n ^ B) (v a)).symm
    have h2 : ∑ a : Fin n, n ^ B • v a = ((n ^ B : ℕ) : ℝ) • ∑ a : Fin n, v a := by
      rw [smul_sum]; exact sum_congr rfl fun a _ => h1 a
    rw [h2, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
    cases B with
    | zero =>
      simp
    | succ B' =>
      congr 1
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Clean `Fin.consEquiv` induction for exact i.i.d. mini-batch squared-norm sum. -/
lemma sum_batch_norm_sq_with_repl {n : ℕ} (v : Fin n → E) (hv0 : ∑ a : Fin n, v a = 0) :
    ∀ B : ℕ, ∑ idx : Fin B → Fin n, ‖∑ k : Fin B, v (idx k)‖ ^ 2 =
      (B : ℝ) * (n : ℝ) ^ (B - 1) * ∑ a : Fin n, ‖v a‖ ^ 2
  | 0 => by simp
  | B + 1 => by
    rw [← (Fin.consEquiv (fun _ : Fin (B + 1) => Fin n)).sum_comp
      (fun idx : Fin (B + 1) → Fin n => ‖∑ k : Fin (B + 1), v (idx k)‖ ^ 2), Fintype.sum_prod_type]
    have hsplit : ∀ (a : Fin n) (idx' : Fin B → Fin n),
        ‖∑ k : Fin (B + 1), v ((Fin.consEquiv (fun _ : Fin (B + 1) => Fin n) (a, idx')) k)‖ ^ 2 =
          ‖v a‖ ^ 2 + 2 * inner ℝ (v a) (∑ k : Fin B, v (idx' k)) +
            ‖∑ k : Fin B, v (idx' k)‖ ^ 2 := by
      intro a idx'
      rw [Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      exact norm_add_sq_real (v a) _
    simp_rw [hsplit, sum_add_distrib]
    have hcross : ∑ a : Fin n, ∑ idx' : Fin B → Fin n,
        2 * inner ℝ (v a) (∑ k : Fin B, v (idx' k)) = 0 := by
      rw [sum_comm]
      apply sum_eq_zero
      intro idx' _
      rw [← mul_sum, ← sum_inner, hv0, inner_zero_left, mul_zero]
    rw [hcross, add_zero]
    simp_rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, sum_batch_norm_sq_with_repl v hv0 B]
    cases B with
    | zero =>
      simp
    | succ B' =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Exact unbiasedness, variance `empVar g / B`, and second moment for uniform
with-replacement mini-batches of any size `B ≥ 1` on any dataset size `n ≥ 1`. -/
theorem finset_mb_mean_and_var_with_repl {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (g : Fin n → E) :
    unifExpectWRVec (batchAvgWR (B := B) g) = empMean g ∧
    unifExpectWR (fun idx : Fin B → Fin n => ‖batchAvgWR g idx - empMean g‖ ^ 2) =
      sampleCoeffWR B * empVar g ∧
    unifExpectWR (fun idx : Fin B → Fin n => ‖batchAvgWR g idx‖ ^ 2) =
      ‖empMean g‖ ^ 2 + sampleCoeffWR B * empVar g := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  have hpow : (n : ℝ) ^ B = (n : ℝ) * (n : ℝ) ^ (B - 1) := by
    cases B with
    | zero => omega
    | succ B' => simp [pow_succ']
  have hmean : unifExpectWRVec (batchAvgWR (B := B) g) = empMean g := by
    unfold unifExpectWRVec batchAvgWR empMean
    rw [← smul_sum, sum_batch_vec_with_repl n g B, smul_smul, smul_smul]
    congr 1
    push_cast
    rw [hpow]
    field_simp [hn_ne, hB_ne, pow_ne_zero (B - 1) hn_ne]
  have hvar : unifExpectWR (fun idx : Fin B → Fin n => ‖batchAvgWR g idx - empMean g‖ ^ 2) =
      sampleCoeffWR B * empVar g := by
    set v : Fin n → E := fun i => g i - empMean g
    have hv0 : ∑ i : Fin n, v i = 0 := sum_sub_empMean_eq_zero hn g
    have hdiff : ∀ idx : Fin B → Fin n,
        batchAvgWR g idx - empMean g = (B : ℝ)⁻¹ • ∑ k : Fin B, v (idx k) := by
      intro idx
      simp only [batchAvgWR, v, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
    unfold unifExpectWR sampleCoeffWR empVar
    simp_rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)),
      mul_pow, ← mul_sum, sum_batch_norm_sq_with_repl v hv0 B]
    rw [hpow]
    field_simp [hn_ne, hB_ne, pow_ne_zero (B - 1) hn_ne]
    rfl
  have hsec : unifExpectWR (fun idx : Fin B → Fin n => ‖batchAvgWR g idx‖ ^ 2) =
      ‖empMean g‖ ^ 2 + sampleCoeffWR B * empVar g := by
    have hrew : ∀ idx : Fin B → Fin n, ‖batchAvgWR g idx‖ ^ 2 =
        ‖batchAvgWR g idx - empMean g‖ ^ 2 +
          2 * inner ℝ (batchAvgWR g idx - empMean g) (empMean g) +
          ‖empMean g‖ ^ 2 := by
      intro idx
      have := norm_add_sq_real (batchAvgWR g idx - empMean g) (empMean g)
      simpa only [sub_add_cancel] using this
    have hsum_avg : ∑ idx : Fin B → Fin n, batchAvgWR g idx =
        ((n : ℝ) ^ B) • empMean g := by
      have h1 := congrArg (fun x : E => ((n : ℝ) ^ B) • x) hmean
      dsimp only at h1
      unfold unifExpectWRVec at h1
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero B hn_ne), one_smul] at h1
      exact h1
    have hcross : unifExpectWR (fun idx : Fin B → Fin n =>
        2 * inner ℝ (batchAvgWR g idx - empMean g) (empMean g)) = 0 := by
      unfold unifExpectWR
      rw [← mul_sum, ← sum_inner, sum_sub_distrib, hsum_avg, sum_const, card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        Nat.cast_pow, sub_self, inner_zero_left, mul_zero, mul_zero]
    unfold unifExpectWR at hcross ⊢
    simp_rw [hrew, sum_add_distrib, mul_add]
    have hconst : ((n : ℝ) ^ B)⁻¹ * ∑ _idx : Fin B → Fin n, ‖empMean g‖ ^ 2 =
        ‖empMean g‖ ^ 2 := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      field_simp [pow_ne_zero B hn_ne]
    rw [hcross, hconst, add_zero, add_comm]
    exact congrArg (‖empMean g‖ ^ 2 + ·) hvar
  exact ⟨hmean, hvar, hsec⟩

/-- Number of `B`-subsets of `Fin n` containing a fixed element `i`. -/
lemma card_powersetCard_mem {n B : ℕ} (hB1 : 1 ≤ B) (i : Fin n) :
    (((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S)).card =
      Nat.choose (n - 1) (B - 1) := by
  have hbij : (((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S)).card =
      ((univ.erase i).powersetCard (B - 1)).card := by
    apply Finset.card_bij (fun S _ => S.erase i)
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      refine ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩, ?_⟩
      rw [card_erase_of_mem hS.2, hS.1.2]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [mem_filter] at hS₁ hS₂
      have := congrArg (insert i) heq
      rwa [insert_erase hS₁.2, insert_erase hS₂.2] at this
    · intro T hT
      simp only [mem_powersetCard] at hT
      have hiT : i ∉ T := fun h => (mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert i T, ?_, erase_insert hiT⟩
      simp only [mem_filter, mem_powersetCard, mem_insert_self, and_true]
      exact ⟨subset_univ _, by rw [card_insert_of_notMem hiT, hT.2]; omega⟩
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Number of `B`-subsets of `Fin n` containing two distinct elements `i ≠ j` (for `B ≥ 2`). -/
lemma card_powersetCard_mem_pair {n B : ℕ} (hB2 : 2 ≤ B) {i j : Fin n} (hij : i ≠ j) :
    (((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ j ∈ S)).card =
      Nat.choose (n - 2) (B - 2) := by
  have hbij : (((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ j ∈ S)).card =
      (((univ.erase i).erase j).powersetCard (B - 2)).card := by
    apply Finset.card_bij (fun S _ => (S.erase i).erase j)
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS ⊢
      refine ⟨fun x hx => ?_, ?_⟩
      · have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        exact mem_erase.mpr ⟨hx1.1, mem_erase.mpr ⟨hx2.1, mem_univ x⟩⟩
      · have hj' : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hS.2.2⟩
        rw [card_erase_of_mem hj', card_erase_of_mem hS.2.1, hS.1.2]
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [mem_filter] at hS₁ hS₂
      have hj₁ : j ∈ S₁.erase i := mem_erase.mpr ⟨hij.symm, hS₁.2.2⟩
      have hj₂ : j ∈ S₂.erase i := mem_erase.mpr ⟨hij.symm, hS₂.2.2⟩
      have h1 := congrArg (insert j) heq
      rw [insert_erase hj₁, insert_erase hj₂] at h1
      have h2 := congrArg (insert i) h1
      rwa [insert_erase hS₁.2.1, insert_erase hS₂.2.1] at h2
    · intro T hT
      simp only [mem_powersetCard] at hT
      have hjT : j ∉ T := fun h => (mem_erase.mp (hT.1 h)).1 rfl
      have hiT : i ∉ T := fun h => (mem_erase.mp (mem_erase.mp (hT.1 h)).2).1 rfl
      have hiJT : i ∉ insert j T := by simp [hij, hiT]
      refine ⟨insert i (insert j T), ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard, mem_insert_self, mem_insert_of_mem, and_self,
          and_true]
        refine ⟨subset_univ _, ?_⟩
        rw [card_insert_of_notMem hiJT, card_insert_of_notMem hjT, hT.2]
        omega
      · rw [erase_insert hiJT, erase_insert hjT]
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ j⟩),
    card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.sub_sub]

/-- Pure binomial identity behind the finite-population correction `(n - B) / (B * (n - 1))`. -/
lemma choose_wo_identity {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) :
    n * (n - 1) * Nat.choose (n - 2) (B - 1) = B * (n - B) * Nat.choose n B := by
  by_cases hlt : B = n
  · subst hlt
    have hzero : Nat.choose (B - 2) (B - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega : B - 2 < B - 1)
    simp [hzero]
  · have hB_lt : B < n := lt_of_le_of_ne hBn hlt
    have hpos : 0 < Nat.factorial (B - 1) * Nat.factorial (n - B - 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : Nat.choose (n - 2) (B - 1) * Nat.factorial (B - 1) * Nat.factorial (n - B - 1) =
        Nat.factorial (n - 2) := by
      have heq : (n - 2) - (B - 1) = n - B - 1 := by omega
      rw [← heq]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    have h2' : Nat.choose n B * Nat.factorial B * Nat.factorial (n - B) = Nat.factorial n :=
      Nat.choose_mul_factorial_mul_factorial hBn
    have hfB : B * Nat.factorial (B - 1) = Nat.factorial B :=
      Nat.mul_factorial_pred (by omega : B ≠ 0)
    have hfNB : (n - B) * Nat.factorial (n - B - 1) = Nat.factorial (n - B) :=
      Nat.mul_factorial_pred (by omega : n - B ≠ 0)
    have hfn : n * ((n - 1) * Nat.factorial (n - 2)) = Nat.factorial n := by
      have h1' : (n - 1) * Nat.factorial (n - 2) = Nat.factorial (n - 1) := by
        simpa [show n - 1 - 1 = n - 2 by omega] using Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
      rw [h1', Nat.mul_factorial_pred (by omega : n ≠ 0)]
    calc n * (n - 1) * Nat.choose (n - 2) (B - 1) *
          (Nat.factorial (B - 1) * Nat.factorial (n - B - 1))
        = n * (n - 1) * (Nat.choose (n - 2) (B - 1) *
            Nat.factorial (B - 1) * Nat.factorial (n - B - 1)) := by ring
      _ = n * ((n - 1) * Nat.factorial (n - 2)) := by rw [h1]; ring
      _ = Nat.factorial n := hfn
      _ = Nat.choose n B * Nat.factorial B * Nat.factorial (n - B) := h2'.symm
      _ = Nat.choose n B * (B * Nat.factorial (B - 1)) * ((n - B) * Nat.factorial (n - B - 1)) := by
          rw [← hfB, ← hfNB]
      _ = B * (n - B) * Nat.choose n B *
            (Nat.factorial (B - 1) * Nat.factorial (n - B - 1)) := by ring

/-- Unnormalized sum of subset sums over `powersetCard B univ`. -/
lemma sum_batch_vec_without_repl {n B : ℕ} (hB1 : 1 ≤ B) (v : Fin n → E) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ∑ i ∈ S, v i =
      (Nat.choose (n - 1) (B - 1) : ℝ) • ∑ i : Fin n, v i := by
  have hswap : ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ∑ i ∈ S, v i =
      ∑ i : Fin n, ∑ _S ∈ ((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S),
        v i := by
    trans ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ∑ i : Fin n, if i ∈ S then v i else 0
    · apply sum_congr rfl
      intro S _
      simp [sum_ite_mem]
    · rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
  rw [hswap]
  simp_rw [sum_const, card_powersetCard_mem hB1]
  have hcast : ∀ x : E, Nat.choose (n - 1) (B - 1) • x =
      (Nat.choose (n - 1) (B - 1) : ℝ) • x := fun x => (Nat.cast_smul_eq_nsmul ℝ _ x).symm
  simp_rw [hcast]
  rw [← smul_sum]

/-- Exact unnormalized squared-norm sum over `powersetCard B univ` for centered vectors. -/
lemma sum_batch_norm_sq_without_repl {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B)
    (v : Fin n → E) (hv0 : ∑ i : Fin n, v i = 0) :
    ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ‖∑ i ∈ S, v i‖ ^ 2 =
      (Nat.choose (n - 2) (B - 1) : ℝ) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  by_cases hB_eq1 : B = 1
  · subst hB_eq1
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [powersetCard_one, sum_map]
    simp [Function.Embedding.coeFn_mk]
  · have hB2 : 2 ≤ B := by omega
    have hswap : ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ‖∑ i ∈ S, v i‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          ((((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) *
            inner ℝ (v i) (v j) := by
      trans ∑ S ∈ (univ : Finset (Fin n)).powersetCard B,
          ∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ j ∈ S then inner ℝ (v i) (v j) else 0
      · apply sum_congr rfl
        intro S _
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum]
        symm
        have hsub : ∑ i ∈ S, ∑ j ∈ S, inner ℝ (v i) (v j) =
            ∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ j ∈ S then inner ℝ (v i) (v j) else 0 := by
          trans ∑ i ∈ S, ∑ j : Fin n, if i ∈ S ∧ j ∈ S then inner ℝ (v i) (v j) else 0
          · apply sum_congr rfl
            intro i hi
            trans ∑ j ∈ S, if i ∈ S ∧ j ∈ S then inner ℝ (v i) (v j) else 0
            · apply sum_congr rfl; intro j hj; simp [hi, hj]
            · exact sum_subset (subset_univ S) fun j _ hj => by simp [hj]
          · exact sum_subset (subset_univ S) fun i _ hi =>
              sum_eq_zero fun j _ => by simp [hi]
        exact hsub.symm
      · rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [hswap]
    have hpascal : Nat.choose (n - 1) (B - 1) =
        Nat.choose (n - 2) (B - 2) + Nat.choose (n - 2) (B - 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hb1 : B - 1 = (B - 2) + 1 := by omega
      rw [hn1, hb1, Nat.choose_succ_succ]
    have hinner_split : ∀ i : Fin n,
        ∑ j : Fin n,
          ((((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) *
            inner ℝ (v i) (v j) =
        (Nat.choose (n - 2) (B - 1) : ℝ) * ‖v i‖ ^ 2 +
          (Nat.choose (n - 2) (B - 2) : ℝ) * ∑ j : Fin n, inner ℝ (v i) (v j) := by
      intro i
      rw [← add_sum_erase _ _ (mem_univ i)]
      have hdiag :
          ((((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ i ∈ S)).card : ℝ) *
            inner ℝ (v i) (v i) =
          (Nat.choose (n - 1) (B - 1) : ℝ) * ‖v i‖ ^ 2 := by
        simp only [and_self, card_powersetCard_mem hB1 i, real_inner_self_eq_norm_sq]
      have hoff : ∑ j ∈ univ.erase i,
          ((((univ : Finset (Fin n)).powersetCard B).filter (fun S => i ∈ S ∧ j ∈ S)).card : ℝ) *
            inner ℝ (v i) (v j) =
          (Nat.choose (n - 2) (B - 2) : ℝ) * ∑ j ∈ univ.erase i, inner ℝ (v i) (v j) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [card_powersetCard_mem_pair hB2 (mem_erase.mp hj).1.symm]
      rw [hdiag, hoff, hpascal, Nat.cast_add, add_mul]
      have htot : (Nat.choose (n - 2) (B - 2) : ℝ) * ‖v i‖ ^ 2 +
          (Nat.choose (n - 2) (B - 1) : ℝ) * ‖v i‖ ^ 2 +
          (Nat.choose (n - 2) (B - 2) : ℝ) * ∑ j ∈ univ.erase i, inner ℝ (v i) (v j) =
          (Nat.choose (n - 2) (B - 1) : ℝ) * ‖v i‖ ^ 2 +
          (Nat.choose (n - 2) (B - 2) : ℝ) *
            (inner ℝ (v i) (v i) + ∑ j ∈ univ.erase i, inner ℝ (v i) (v j)) := by
        rw [real_inner_self_eq_norm_sq]; ring
      rw [htot, add_sum_erase univ (fun j => inner ℝ (v i) (v j)) (mem_univ i)]
    simp_rw [hinner_split, sum_add_distrib, ← mul_sum]
    have hzero : ∑ i : Fin n, ∑ j : Fin n, inner ℝ (v i) (v j) = 0 := by
      simp_rw [← inner_sum, hv0, inner_zero_right, sum_const_zero]
    rw [hzero, mul_zero, add_zero]

/-- Exact unbiasedness, finite-population-corrected variance, and second moment for uniform
without-replacement mini-batches (`2 ≤ n`, `1 ≤ B ≤ n`). -/
theorem finset_mb_mean_and_var_without_repl {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) (g : Fin n → E) :
    unifExpectWOVec (B := B) (batchAvgWO B g) = empMean g ∧
    unifExpectWO (B := B) (fun S => ‖batchAvgWO B g S - empMean g‖ ^ 2) =
      sampleCoeffWO n B * empVar g ∧
    unifExpectWO (B := B) (fun S => ‖batchAvgWO B g S‖ ^ 2) =
      ‖empMean g‖ ^ 2 + sampleCoeffWO n B * empVar g := by
  have hn : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_pos : 0 < Nat.choose n B := Nat.choose_pos hBn
  have hch_ne : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch_pos.ne'
  have hmean_nat : B * Nat.choose n B = n * Nat.choose (n - 1) (B - 1) := by
    have hmul := Nat.add_one_mul_choose_eq (n - 1) (B - 1)
    have hn1 : n - 1 + 1 = n := by omega
    have hb1 : B - 1 + 1 = B := by omega
    rw [hn1, hb1] at hmul
    linarith
  have hmean : unifExpectWOVec (B := B) (batchAvgWO B g) = empMean g := by
    unfold unifExpectWOVec batchAvgWO empMean
    rw [← smul_sum, sum_batch_vec_without_repl hB1 g, smul_smul, smul_smul]
    congr 1
    have hcast : (B : ℝ) * (Nat.choose n B : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (B - 1) : ℝ) := by
      exact_mod_cast hmean_nat
    field_simp [hn_ne, hB_ne, hch_ne]
    linarith
  have hvar : unifExpectWO (B := B) (fun S => ‖batchAvgWO B g S - empMean g‖ ^ 2) =
      sampleCoeffWO n B * empVar g := by
    set v : Fin n → E := fun i => g i - empMean g
    have hv0 : ∑ i : Fin n, v i = 0 := sum_sub_empMean_eq_zero hn g
    have hdiff : ∀ S ∈ (univ : Finset (Fin n)).powersetCard B,
        batchAvgWO B g S - empMean g = (B : ℝ)⁻¹ • ∑ i ∈ S, v i := by
      intro S hS
      have hcard : S.card = B := (mem_powersetCard.mp hS).2
      simp only [batchAvgWO, v, sum_sub_distrib, sum_const, hcard]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
    unfold unifExpectWO sampleCoeffWO empVar
    have hsum_eq :
        ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ‖batchAvgWO B g S - empMean g‖ ^ 2 =
        (B : ℝ)⁻¹ ^ 2 * ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, ‖∑ i ∈ S, v i‖ ^ 2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [hdiff S hS, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B)), mul_pow]
    rw [hsum_eq, sum_batch_norm_sq_without_repl h2 hB1 v hv0]
    have hwo_cast : (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (B - 1) : ℝ) =
        (B : ℝ) * ((n : ℝ) - (B : ℝ)) * (Nat.choose n B : ℝ) := by
      have hnat := choose_wo_identity h2 hB1 hBn
      have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
      have hnB_cast : ((n - B : ℕ) : ℝ) = (n : ℝ) - (B : ℝ) := Nat.cast_sub (R := ℝ) hBn
      have hc := congrArg (fun m : ℕ => (m : ℝ)) hnat
      push_cast at hc
      rwa [hn1_cast, hnB_cast] at hc
    field_simp [hn_ne, hn1_ne, hB_ne, hch_ne]
    linear_combination (∑ i : Fin n, ‖v i‖ ^ 2) * hwo_cast
  have hsec : unifExpectWO (B := B) (fun S => ‖batchAvgWO B g S‖ ^ 2) =
      ‖empMean g‖ ^ 2 + sampleCoeffWO n B * empVar g := by
    have hrew : ∀ S : Finset (Fin n), ‖batchAvgWO B g S‖ ^ 2 =
        ‖batchAvgWO B g S - empMean g‖ ^ 2 +
          2 * inner ℝ (batchAvgWO B g S - empMean g) (empMean g) +
          ‖empMean g‖ ^ 2 := by
      intro S
      have := norm_add_sq_real (batchAvgWO B g S - empMean g) (empMean g)
      simpa only [sub_add_cancel] using this
    have hcard_pc : ((univ : Finset (Fin n)).powersetCard B).card = Nat.choose n B := by
      rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hsum_avg : ∑ S ∈ (univ : Finset (Fin n)).powersetCard B, batchAvgWO B g S =
        (Nat.choose n B : ℝ) • empMean g := by
      have h1 := congrArg (fun x : E => (Nat.choose n B : ℝ) • x) hmean
      dsimp only at h1
      unfold unifExpectWOVec at h1
      rw [smul_smul, mul_inv_cancel₀ hch_ne, one_smul] at h1
      exact h1
    have hcross : unifExpectWO (B := B) (fun S =>
        2 * inner ℝ (batchAvgWO B g S - empMean g) (empMean g)) = 0 := by
      unfold unifExpectWO
      rw [← mul_sum, ← sum_inner, sum_sub_distrib, hsum_avg, sum_const, hcard_pc,
        ← Nat.cast_smul_eq_nsmul ℝ, sub_self, inner_zero_left, mul_zero, mul_zero]
    unfold unifExpectWO at hcross ⊢
    simp_rw [hrew, sum_add_distrib, mul_add]
    have hconst : (Nat.choose n B : ℝ)⁻¹ *
        ∑ _S ∈ (univ : Finset (Fin n)).powersetCard B, ‖empMean g‖ ^ 2 = ‖empMean g‖ ^ 2 := by
      rw [sum_const, hcard_pc, nsmul_eq_mul]
      field_simp [hch_ne]
    rw [hcross, hconst, add_zero, add_comm]
    exact congrArg (‖empMean g‖ ^ 2 + ·) hvar
  exact ⟨hmean, hvar, hsec⟩

/-- Direct bridge to `O05.batchDescent` & `O05.critical_batch_size_and_pareto_law`:
without-replacement sampling shifts the effective noise-to-signal ratio by `(n - B)/(n - 1)`,
yielding exact optimal step size `η_wo*(B)` and strictly higher 1-step descent for `2 ≤ B ≤ n`
whenever `empVar g > 0`. -/
theorem wo_onestep_optimal_step_and_improvement {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n) {L : ℝ} (hL : 0 < L)
    (g : Fin n → E) (hμ : 0 < ‖empMean g‖ ^ 2) :
    let gSq := ‖empMean g‖ ^ 2
    let σSq := empVar g
    let α := ((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)
    let ηWO := (1 / L) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWO := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + α * σSq / gSq))
    let ΔWR := (gSq / (2 * L)) * ((B : ℝ) / ((B : ℝ) + σSq / gSq))
    (∀ η : ℝ, batchDescent L gSq (α * σSq) η (B : ℝ) ≤ ΔWO ∧
      (batchDescent L gSq (α * σSq) η (B : ℝ) = ΔWO ↔ η = ηWO)) ∧
    ΔWR ≤ ΔWO ∧
    (2 ≤ B → 0 < σSq → ΔWR < ΔWO) ∧
    (B = n → ηWO = 1 / L ∧ ΔWO = gSq / (2 * L)) := by
  intro gSq σSq α ηWO ΔWO ΔWR
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hα_nn : 0 ≤ α := div_nonneg (by
    have : (B : ℝ) ≤ n := by exact_mod_cast hBn
    linarith) hn1_pos.le
  have hσ_nn : 0 ≤ σSq := empVar_nonneg g
  have hα_le1 : α ≤ 1 := by
    rw [div_le_one hn1_pos]
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    linarith
  have ho05 := (critical_batch_size_and_pareto_law hL hμ (mul_nonneg hα_nn hσ_nn)).1 B hB_pos
  refine ⟨fun η => ⟨(ho05 η).2.1, (ho05 η).2.2⟩, ?_, ?_, ?_⟩
  · have hd1 : 0 < (B : ℝ) + α * σSq / gSq := by positivity
    have hle : α * σSq / gSq ≤ σSq / gSq := by
      apply div_le_div_of_nonneg_right _ hμ.le
      exact mul_le_of_le_one_left hσ_nn hα_le1
    have hfrac : (B : ℝ) / ((B : ℝ) + σSq / gSq) ≤ (B : ℝ) / ((B : ℝ) + α * σSq / gSq) :=
      div_le_div_of_nonneg_left hB_pos.le hd1 (by linarith)
    exact mul_le_mul_of_nonneg_left hfrac (by positivity)
  · intro hB2 hσ_pos
    have hα_lt1 : α < 1 := by
      rw [div_lt_one hn1_pos]
      have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
      linarith
    have hd1 : 0 < (B : ℝ) + α * σSq / gSq := by positivity
    have hlt : α * σSq / gSq < σSq / gSq := by
      apply div_lt_div_of_pos_right _ hμ
      nlinarith
    have hfrac : (B : ℝ) / ((B : ℝ) + σSq / gSq) < (B : ℝ) / ((B : ℝ) + α * σSq / gSq) :=
      div_lt_div_of_pos_left hB_pos hd1 (by linarith)
    exact mul_lt_mul_of_pos_left hfrac (by positivity)
  · intro hBn_eq
    have hα0 : α = 0 := by simp [α, hBn_eq]
    exact ⟨by simp [ηWO, hα0, hB_pos.ne'], by simp [ΔWO, hα0, hB_pos.ne']⟩

end FinitePopMB

/-! ## Section 2: Non-Quadratic Smoothness, Expected Smoothness & Dynamic NSR Sandwich -/

section SmoothPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `L`-smoothness (descent lemma) in any real inner product space `E`. -/
def IsLSmooth (L : ℝ) (f : E → ℝ) (grad : E → E) : Prop :=
  ∀ x y : E, f y ≤ f x + inner ℝ (grad x) (y - x) + (L / 2) * ‖y - x‖ ^ 2

/-- Global `μ`-Polyak–Łojasiewicz (PL) condition with lower bound `fStar` (NO convexity required). -/
def IsMuPL (μ fStar : ℝ) (f : E → ℝ) (grad : E → E) : Prop :=
  (∀ x : E, fStar ≤ f x) ∧ ∀ x : E, 2 * μ * (f x - fStar) ≤ ‖grad x‖ ^ 2

/-- `L`-smoothness implies `‖∇f(x)‖² ≤ 2 L (f(x) - f_*)` whenever `f ≥ f_*`. -/
lemma grad_sq_le_two_L_gap {L fStar : ℝ} {f : E → ℝ} {grad : E → E}
    (hs : IsLSmooth L f grad) (hlb : ∀ y : E, fStar ≤ f y) (hL : 0 ≤ L) (x : E) :
    ‖grad x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ‖grad x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖grad x‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      let t : ℝ := (f x - fStar + 1) / ‖grad x‖ ^ 2
      have ht := hs x (x - t • grad x)
      have hlb' := hlb (x - t • grad x)
      simp only [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, zero_div, zero_mul, add_zero] at ht
      have hmul : t * ‖grad x‖ ^ 2 = f x - fStar + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith
    simp [h0]
  · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hstep := hs x (x - L⁻¹ • grad x)
    have hlb' := hlb (x - L⁻¹ • grad x)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL_pos.le), mul_pow] at hstep
    have hred : fStar ≤ f x - (2 * L)⁻¹ * ‖grad x‖ ^ 2 := by
      have : L⁻¹ * ‖grad x‖ ^ 2 - L / 2 * (L⁻¹ ^ 2 * ‖grad x‖ ^ 2) =
          (2 * L)⁻¹ * ‖grad x‖ ^ 2 := by field_simp [hL_pos.ne']; ring
      linarith
    have := mul_le_mul_of_nonneg_left (show (2 * L)⁻¹ * ‖grad x‖ ^ 2 ≤ f x - fStar by linarith)
      (show 0 ≤ 2 * L by positivity)
    have hlhs : 2 * L * ((2 * L)⁻¹ * ‖grad x‖ ^ 2) = ‖grad x‖ ^ 2 := by field_simp [hL_pos.ne']
    linarith

/-- Every `L`-smooth `μ`-PL function with at least one non-optimal point obeys `μ ≤ L`. -/
lemma mu_le_L_of_smooth_pl {L μ fStar : ℝ} {f : E → ℝ} {grad : E → E}
    (hs : IsLSmooth L f grad) (hpl : IsMuPL μ fStar f grad) (hL : 0 < L)
    (hnondeg : ∃ x : E, fStar < f x) : μ ≤ L := by
  rcases hnondeg with ⟨x, hx⟩
  have h1 := hpl.2 x
  have h2 := grad_sq_le_two_L_gap hs hpl.1 hL.le x
  have hgap : 0 < f x - fStar := sub_pos.mpr hx
  nlinarith

/-- Equivalence between strong-growth second-moment bound and variance bound. -/
lemma sgc_second_moment_iff_var {n : ℕ} (hn : 0 < n) (ρ σSq : ℝ) (g : Fin n → E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i‖ ^ 2 ≤ ρ * ‖empMean g‖ ^ 2 + σSq ↔
    empVar g ≤ (ρ - 1) * ‖empMean g‖ ^ 2 + σSq := by
  rw [empVar_eq_secondMoment_sub hn g]
  constructor <;> intro h <;> linarith

/-- **Individual `L_i`-smoothness implies state-dependent Expected Smoothness**:
NO ABG/SGC inequality is assumed! From individual `L_i`-smoothness (`L_i ≤ Lmax`) and individual
lower bounds `f_i ≥ fStarI i`, the empirical gradient variance obeys
`V(x) ≤ 2 Lmax (F(x) - F_*) + 2 Lmax (F_* - (1/n) ∑ fStarI) - ‖∇F(x)‖²`. -/
theorem individual_smooth_implies_expected_smoothness {n : ℕ} (hn : 0 < n)
    {Lmax FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hLi_nn : ∀ i : Fin n, 0 ≤ Li i) (hLi_le : ∀ i : Fin n, Li i ≤ Lmax)
    (hs : ∀ i : Fin n, IsLSmooth (Li i) (f i) (g i))
    (hlb : ∀ i : Fin n, ∀ y : E, fStarI i ≤ f i y) (x : E) :
    let F_x := (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
    let avgStar := (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i
    empVar (fun i => g i x) ≤
      2 * Lmax * (F_x - FStar) + 2 * Lmax * (FStar - avgStar) - ‖empMean (fun i => g i x)‖ ^ 2 := by
  intro F_x avgStar
  rw [empVar_eq_secondMoment_sub hn (fun i => g i x)]
  have hpoint : ∀ i : Fin n, ‖g i x‖ ^ 2 ≤ 2 * Lmax * (f i x - fStarI i) := by
    intro i
    have h1 := grad_sq_le_two_L_gap (hs i) (hlb i) (hLi_nn i) x
    have hgap : 0 ≤ f i x - fStarI i := sub_nonneg.mpr (hlb i x)
    nlinarith [hLi_le i]
  have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * Lmax * (f i x - fStarI i) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hpoint i) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hrhs : (n : ℝ)⁻¹ * ∑ i : Fin n, 2 * Lmax * (f i x - fStarI i) =
      2 * Lmax * (F_x - FStar) + 2 * Lmax * (FStar - avgStar) := by
    rw [← mul_sum, sum_sub_distrib]
    dsimp only [F_x, avgStar]
    ring
  linarith

/-- Two-sided trajectory-dependent noise-to-signal ratio (NSR) sandwich along any `L`-smooth
`μ`-PL trajectory: uniformly bounded `≤ ρ - 1` under interpolation (`σ² = 0`), vs. `Ω(1/(F - F*))`
divergence when irreducible variance `σ_lo² > 0`. -/
theorem trajectory_nsr_two_sided_sandwich {n : ℕ} {L μ fStar ρ ρLo σSq σLoSq : ℝ}
    {F : E → ℝ} {gradF : E → E} {g : Fin n → E → E}
    (hs : IsLSmooth L F gradF) (hpl : IsMuPL μ fStar F gradF) (hL : 0 < L) (hμ : 0 < μ)
    (hvar_up : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖gradF x‖ ^ 2 + σSq)
    (hvar_lo : ∀ x : E, (ρLo - 1) * ‖gradF x‖ ^ 2 + σLoSq ≤ empVar (fun i => g i x))
    (hσ_nn : 0 ≤ σSq) (hσLo_nn : 0 ≤ σLoSq) (x : E) (hx : fStar < F x) :
    (ρLo - 1) + σLoSq / (2 * L * (F x - fStar)) ≤ empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ∧
    empVar (fun i => g i x) / ‖gradF x‖ ^ 2 ≤ (ρ - 1) + σSq / (2 * μ * (F x - fStar)) := by
  have hgap : 0 < F x - fStar := sub_pos.mpr hx
  have hpl_x : 2 * μ * (F x - fStar) ≤ ‖gradF x‖ ^ 2 := hpl.2 x
  have hsm_x : ‖gradF x‖ ^ 2 ≤ 2 * L * (F x - fStar) := grad_sq_le_two_L_gap hs hpl.1 hL.le x
  have hgn_pos : 0 < ‖gradF x‖ ^ 2 := lt_of_lt_of_le (by positivity) hpl_x
  constructor
  · have h1 := div_le_div_of_nonneg_right (hvar_lo x) hgn_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hgn_pos.ne'] at h1
    have h2 : σLoSq / (2 * L * (F x - fStar)) ≤ σLoSq / ‖gradF x‖ ^ 2 :=
      div_le_div_of_nonneg_left hσLo_nn hgn_pos hsm_x
    linarith
  · have h1 := div_le_div_of_nonneg_right (hvar_up x) hgn_pos.le
    rw [add_div, mul_div_cancel_right₀ _ hgn_pos.ne'] at h1
    have h2 : σSq / ‖gradF x‖ ^ 2 ≤ σSq / (2 * μ * (F x - fStar)) :=
      div_le_div_of_nonneg_left hσ_nn (by positivity) hpl_x
    linarith

end SmoothPL

/-! ## Section 3: Multi-Step Trajectory-Dependent `PL` Convergence & `B_crit` Phase Transitions -/

section TrajectoryPL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single with-replacement mini-batch SGD step. -/
noncomputable def mbStepWR {n B : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x : E) (idx : Fin B → Fin n) : E :=
  x - η • batchAvgWR (fun i => g i x) idx

/-- Single without-replacement mini-batch SGD step. -/
noncomputable def mbStepWO {n B : ℕ} (g : Fin n → E → E) (η : ℝ)
    (x : E) (S : Finset (Fin n)) : E :=
  x - η • batchAvgWO B (fun i => g i x) S

/-- Exact `t`-step trajectory expectation over all `(n^B)^t` with-replacement mini-batch sequences. -/
noncomputable def trajExpectWR {n B : ℕ} (step : E → (Fin B → Fin n) → E)
    (φ : E → ℝ) : ℕ → E → ℝ
  | 0, x => φ x
  | t + 1, x => unifExpectWR (fun idx => trajExpectWR step φ t (step x idx))

/-- Exact `t`-step trajectory expectation over all `C(n, B)^t` without-replacement sequences. -/
noncomputable def trajExpectWO {n B : ℕ} (step : E → Finset (Fin n) → E)
    (φ : E → ℝ) : ℕ → E → ℝ
  | 0, x => φ x
  | t + 1, x => unifExpectWO (B := B) (fun S => trajExpectWO (B := B) step φ t (step x S))

lemma unifExpectWR_mono {n B : ℕ} {φ₁ φ₂ : (Fin B → Fin n) → ℝ}
    (h : ∀ idx, φ₁ idx ≤ φ₂ idx) : unifExpectWR φ₁ ≤ unifExpectWR φ₂ :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun idx _ => h idx) (inv_nonneg.mpr (by positivity))

lemma unifExpectWR_const {n B : ℕ} (hn : 0 < n) (c : ℝ) :
    unifExpectWR (n := n) (B := B) (fun _ => c) = c := by
  unfold unifExpectWR
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [pow_ne_zero B hn_ne]

lemma unifExpectWR_affine {n B : ℕ} (hn : 0 < n) (a b : ℝ) (φ : (Fin B → Fin n) → ℝ) :
    unifExpectWR (fun idx => a * φ idx + b) = a * unifExpectWR φ + b := by
  unfold unifExpectWR
  simp_rw [sum_add_distrib, ← mul_sum, mul_add]
  have hc : ((n : ℝ) ^ B)⁻¹ * ∑ _idx : Fin B → Fin n, b = b := unifExpectWR_const hn b
  rw [hc]
  ring

lemma unifExpectWO_mono {n B : ℕ} {φ₁ φ₂ : Finset (Fin n) → ℝ}
    (h : ∀ S ∈ (univ : Finset (Fin n)).powersetCard B, φ₁ S ≤ φ₂ S) :
    unifExpectWO (B := B) φ₁ ≤ unifExpectWO (B := B) φ₂ :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma unifExpectWO_const {n B : ℕ} (hBn : B ≤ n) (c : ℝ) :
    unifExpectWO (n := n) (B := B) (fun _ => c) = c := by
  unfold unifExpectWO
  rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hBn).ne']

lemma unifExpectWO_affine {n B : ℕ} (hBn : B ≤ n) (a b : ℝ) (φ : Finset (Fin n) → ℝ) :
    unifExpectWO (B := B) (fun S => a * φ S + b) = a * unifExpectWO (B := B) φ + b := by
  unfold unifExpectWO
  simp_rw [sum_add_distrib, ← mul_sum, mul_add]
  have hc : (Nat.choose n B : ℝ)⁻¹ *
      ∑ _S ∈ (univ : Finset (Fin n)).powersetCard B, b = b := unifExpectWO_const hBn b
  rw [hc]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Exact geometric tower unrolling for with-replacement trajectory expectations. -/
theorem trajExpectWR_unroll_exact {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) :
    ∀ t x, trajExpectWR step Δ t x ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q))
  | 0, x => by simp [trajExpectWR]
  | t + 1, x => by
    have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq1).ne'
    simp only [trajExpectWR]
    calc unifExpectWR (fun idx => trajExpectWR step Δ t (step x idx))
        ≤ unifExpectWR (fun idx => q ^ t * Δ (step x idx) + d * ((1 - q ^ t) / (1 - q))) :=
          unifExpectWR_mono fun idx => trajExpectWR_unroll_exact hn step Δ hq hq1 hstep t _
      _ = q ^ t * unifExpectWR (fun idx => Δ (step x idx)) + d * ((1 - q ^ t) / (1 - q)) :=
          unifExpectWR_affine hn _ _ _
      _ ≤ q ^ t * (q * Δ x + d) + d * ((1 - q ^ t) / (1 - q)) := by
          gcongr
          exact hstep x
      _ = q ^ (t + 1) * Δ x + d * ((1 - q ^ (t + 1)) / (1 - q)) := by
          field_simp [h1q]
          ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Steady-floor corollary `trajExpectWR step Δ t x ≤ q^t * Δ x + d / (1 - q)`. -/
theorem trajExpectWR_unroll {n B : ℕ} (hn : 0 < n) (step : E → (Fin B → Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWR (fun idx => Δ (step x idx)) ≤ q * Δ x + d) (t : ℕ) (x : E) :
    trajExpectWR step Δ t x ≤ q ^ t * Δ x + d / (1 - q) := by
  have h1 := trajExpectWR_unroll_exact hn step Δ hq hq1 hstep t x
  have h2 : (1 - q ^ t) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hq t]) (sub_pos.mpr hq1).le
  calc trajExpectWR step Δ t x
      ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q)) := h1
    _ ≤ q ^ t * Δ x + d * (1 / (1 - q)) := by gcongr
    _ = q ^ t * Δ x + d / (1 - q) := by ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Exact geometric tower unrolling for without-replacement trajectory expectations. -/
theorem trajExpectWO_unroll_exact {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ x, unifExpectWO (B := B) (fun S => Δ (step x S)) ≤ q * Δ x + d) :
    ∀ t x, trajExpectWO (B := B) step Δ t x ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q))
  | 0, x => by simp [trajExpectWO]
  | t + 1, x => by
    have h1q : (1 - q) ≠ 0 := (sub_pos.mpr hq1).ne'
    simp only [trajExpectWO]
    calc unifExpectWO (B := B) (fun S => trajExpectWO (B := B) step Δ t (step x S))
        ≤ unifExpectWO (B := B) (fun S => q ^ t * Δ (step x S) + d * ((1 - q ^ t) / (1 - q))) :=
          unifExpectWO_mono fun S _ => trajExpectWO_unroll_exact hBn step Δ hq hq1 hstep t _
      _ = q ^ t * unifExpectWO (B := B) (fun S => Δ (step x S)) + d * ((1 - q ^ t) / (1 - q)) :=
          unifExpectWO_affine hBn _ _ _
      _ ≤ q ^ t * (q * Δ x + d) + d * ((1 - q ^ t) / (1 - q)) := by
          gcongr
          exact hstep x
      _ = q ^ (t + 1) * Δ x + d * ((1 - q ^ (t + 1)) / (1 - q)) := by
          field_simp [h1q]
          ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
/-- Steady-floor corollary for without-replacement trajectory expectations. -/
theorem trajExpectWO_unroll {n B : ℕ} (hBn : B ≤ n) (step : E → Finset (Fin n) → E)
    (Δ : E → ℝ) {q d : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (hd : 0 ≤ d)
    (hstep : ∀ x, unifExpectWO (B := B) (fun S => Δ (step x S)) ≤ q * Δ x + d) (t : ℕ) (x : E) :
    trajExpectWO (B := B) step Δ t x ≤ q ^ t * Δ x + d / (1 - q) := by
  have h1 := trajExpectWO_unroll_exact hBn step Δ hq hq1 hstep t x
  have h2 : (1 - q ^ t) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (by linarith [pow_nonneg hq t]) (sub_pos.mpr hq1).le
  calc trajExpectWO (B := B) step Δ t x
      ≤ q ^ t * Δ x + d * ((1 - q ^ t) / (1 - q)) := h1
    _ ≤ q ^ t * Δ x + d * (1 / (1 - q)) := by gcongr
    _ = q ^ t * Δ x + d / (1 - q) := by ring

/-- Exact 1-step non-quadratic expected descent inequality (with replacement). -/
theorem nonquad_onestep_descent_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g η x idx)) ≤
      F x - η * (1 - L * η / 2) * ‖gradF_x‖ ^ 2 +
        (L * sampleCoeffWR B * η ^ 2 / 2) * empVar (fun i => g i x) := by
  intro gradF_x
  have hpt : ∀ idx : Fin B → Fin n, F (mbStepWR g η x idx) ≤
      F x - η * inner ℝ gradF_x (batchAvgWR (fun i => g i x) idx) +
        (L * η ^ 2 / 2) * ‖batchAvgWR (fun i => g i x) idx‖ ^ 2 := by
    intro idx
    have h1 := hs x (mbStepWR (B := B) g η x idx)
    have hdiff : mbStepWR (B := B) g η x idx - x = -(η • batchAvgWR (fun i => g i x) idx) := by
      simp [mbStepWR]
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h1
    change F (mbStepWR (B := B) g η x idx) ≤ _
    linarith
  have hmb := finset_mb_mean_and_var_with_repl hn hB (fun i => g i x)
  have hlin : unifExpectWR (fun idx : Fin B → Fin n =>
      inner ℝ gradF_x (batchAvgWR (fun i => g i x) idx)) = ‖gradF_x‖ ^ 2 := by
    unfold unifExpectWR
    rw [← inner_sum]
    have hsum_avg : ∑ idx : Fin B → Fin n, batchAvgWR (fun i => g i x) idx =
        ((n : ℝ) ^ B) • gradF_x := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have h1 := congrArg (fun v : E => ((n : ℝ) ^ B) • v) hmb.1
      dsimp only at h1
      unfold unifExpectWRVec at h1
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero B hn_ne), one_smul] at h1
      exact h1
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hsum_avg, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [pow_ne_zero B hn_ne]
  have havg := unifExpectWR_mono hpt
  have hrhs : unifExpectWR (fun idx : Fin B → Fin n =>
      F x - η * inner ℝ gradF_x (batchAvgWR (fun i => g i x) idx) +
        (L * η ^ 2 / 2) * ‖batchAvgWR (fun i => g i x) idx‖ ^ 2) =
      F x - η * unifExpectWR (fun idx : Fin B → Fin n => inner ℝ gradF_x (batchAvgWR (fun i => g i x) idx)) +
        (L * η ^ 2 / 2) * unifExpectWR (fun idx : Fin B → Fin n => ‖batchAvgWR (fun i => g i x) idx‖ ^ 2) := by
    unfold unifExpectWR
    have hc : ((n : ℝ) ^ B)⁻¹ * ∑ _idx : Fin B → Fin n, F x = F x := unifExpectWR_const hn (F x)
    simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_add, mul_sub]
    rw [hc]
    ring
  rw [hrhs, hlin, hmb.2.2] at havg
  linarith

/-- Exact 1-step non-quadratic expected descent inequality (without replacement). -/
theorem nonquad_onestep_descent_wo {n B : ℕ} (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x))) (η : ℝ) (x : E) :
    let gradF_x := empMean (fun i => g i x)
    unifExpectWO (B := B) (fun S => F (mbStepWO (B := B) g η x S)) ≤
      F x - η * (1 - L * η / 2) * ‖gradF_x‖ ^ 2 +
        (L * sampleCoeffWO n B * η ^ 2 / 2) * empVar (fun i => g i x) := by
  intro gradF_x
  have hpt : ∀ S : Finset (Fin n), F (mbStepWO (B := B) g η x S) ≤
      F x - η * inner ℝ gradF_x (batchAvgWO B (fun i => g i x) S) +
        (L * η ^ 2 / 2) * ‖batchAvgWO B (fun i => g i x) S‖ ^ 2 := by
    intro S
    have h1 := hs x (mbStepWO (B := B) g η x S)
    have hdiff : mbStepWO (B := B) g η x S - x = -(η • batchAvgWO B (fun i => g i x) S) := by
      simp [mbStepWO]
    rw [hdiff, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at h1
    change F (mbStepWO (B := B) g η x S) ≤ _
    linarith
  have hmb := finset_mb_mean_and_var_without_repl h2 hB1 hBn (fun i => g i x)
  have hch_ne : (Nat.choose n B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hBn).ne'
  have hlin : unifExpectWO (B := B) (fun S =>
      inner ℝ gradF_x (batchAvgWO B (fun i => g i x) S)) = ‖gradF_x‖ ^ 2 := by
    unfold unifExpectWO
    rw [← inner_sum]
    have hsum_avg : ∑ S ∈ (univ : Finset (Fin n)).powersetCard B,
        batchAvgWO B (fun i => g i x) S = (Nat.choose n B : ℝ) • gradF_x := by
      have h1 := congrArg (fun v : E => (Nat.choose n B : ℝ) • v) hmb.1
      dsimp only at h1
      unfold unifExpectWOVec at h1
      rw [smul_smul, mul_inv_cancel₀ hch_ne, one_smul] at h1
      exact h1
    rw [hsum_avg, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hch_ne]
  have havg := unifExpectWO_mono (B := B) (fun S _ => hpt S)
  have hrhs : unifExpectWO (B := B) (fun S =>
      F x - η * inner ℝ gradF_x (batchAvgWO B (fun i => g i x) S) +
        (L * η ^ 2 / 2) * ‖batchAvgWO B (fun i => g i x) S‖ ^ 2) =
      F x - η * unifExpectWO (B := B) (fun S => inner ℝ gradF_x (batchAvgWO B (fun i => g i x) S)) +
        (L * η ^ 2 / 2) * unifExpectWO (B := B) (fun S => ‖batchAvgWO B (fun i => g i x) S‖ ^ 2) := by
    unfold unifExpectWO
    have hc : (Nat.choose n B : ℝ)⁻¹ *
        ∑ _S ∈ (univ : Finset (Fin n)).powersetCard B, F x = F x := unifExpectWO_const hBn (F x)
    simp_rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_add, mul_sub]
    rw [hc]
    ring
  rw [hrhs, hlin, hmb.2.2] at havg
  linarith

/-- Helper: under SGC + additive variance, `0 ≤ F_x - fStar`, and `0 ≤ η ≤ 1/(L(1 + c(ρ - 1)))`,
one-step descent yields `(1 - μ η) Δ + (L c η² / 2) σ²`. -/
lemma pl_onestep_from_sgc {L μ fStar ρ σSq c η F_x gradSq varX : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hρ : 1 ≤ ρ) (hc : 0 ≤ c) (hη_nn : 0 ≤ η)
    (hη_le : η ≤ 1 / (L * (1 + c * (ρ - 1))))
    (hgap : 0 ≤ F_x - fStar) (hpl : 2 * μ * (F_x - fStar) ≤ gradSq)
    (hvar : varX ≤ (ρ - 1) * gradSq + σSq) :
    F_x - η * (1 - L * η / 2) * gradSq + (L * c * η ^ 2 / 2) * varX - fStar ≤
      (1 - μ * η) * (F_x - fStar) + (L * c * η ^ 2 / 2) * σSq := by
  have hρ0 : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hden : 0 < L * (1 + c * (ρ - 1)) := by positivity
  have hprod : L * (1 + c * (ρ - 1)) * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hη_le hden.le
    have h2 : L * (1 + c * (ρ - 1)) * (1 / (L * (1 + c * (ρ - 1)))) = 1 :=
      mul_one_div_cancel hden.ne'
    linarith
  have hcoeff_ge : (1 : ℝ) / 2 ≤ 1 - (L * η / 2) * (1 + c * (ρ - 1)) := by linarith
  have hgn_nn : 0 ≤ gradSq := le_trans (by nlinarith) hpl
  have hv : (L * c * η ^ 2 / 2) * varX ≤
      (L * c * η ^ 2 / 2) * ((ρ - 1) * gradSq + σSq) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have h1 : η / 2 * (2 * μ * (F_x - fStar)) ≤ η * (1 - (L * η / 2) * (1 + c * (ρ - 1))) * gradSq := by
    calc η / 2 * (2 * μ * (F_x - fStar))
        ≤ η / 2 * gradSq := mul_le_mul_of_nonneg_left hpl (by linarith)
      _ ≤ η * (1 - (L * η / 2) * (1 + c * (ρ - 1))) * gradSq :=
          mul_le_mul_of_nonneg_right (by nlinarith) hgn_nn
  nlinarith

/-- Global linear convergence for non-convex `L`-smooth `μ`-PL finite sums under interpolation
(`σ² = 0`, with replacement): NO convexity, NO noise floor! -/
theorem nonquad_interp_global_linear_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B := B) (mbStepWR (B := B) g ηStar) (fun x => F x - fStar) t x₀ ≤ qStar ^ t * (F x₀ - fStar) := by
  intro ηStar qStar
  have hc_nn : 0 ≤ sampleCoeffWR B := inv_nonneg.mpr (Nat.cast_nonneg B)
  have hρ0 : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hden_ge : L ≤ L * (1 + sampleCoeffWR B * (ρ - 1)) := by nlinarith [mul_nonneg hc_nn hρ0]
  have hη_pos : 0 < ηStar := by dsimp only [ηStar]; positivity
  have hη_le : ηStar ≤ 1 / L := one_div_le_one_div_of_le hL hden_ge
  have hq0 : 0 ≤ qStar := by
    dsimp only [qStar]
    have : μ * ηStar ≤ 1 := by
      calc μ * ηStar ≤ L * (1 / L) := mul_le_mul hμL hη_le hη_pos.le hL.le
        _ = 1 := by field_simp [hL.ne']
    linarith
  have hq1 : qStar < 1 := by dsimp only [qStar]; linarith [mul_pos hμ hη_pos]
  refine ⟨hq0, hq1, ?_⟩
  have hstep : ∀ x : E,
      unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx) - fStar) ≤
        qStar * (F x - fStar) + 0 := by
    intro x
    have haff := unifExpectWR_affine (n := n) (B := B) hn 1 (-fStar)
      (fun idx => F (mbStepWR g ηStar x idx))
    have hsub : unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx) - fStar) =
        unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx)) - fStar := by
      simpa [sub_eq_add_neg] using haff
    rw [hsub]
    have hd := nonquad_onestep_descent_wr hn hB hs ηStar x
    have hp := pl_onestep_from_sgc (σSq := 0) hL hμ hρ hc_nn hη_pos.le le_rfl
      (sub_nonneg.mpr (hpl.1 x)) (hpl.2 x) (by linarith [hsgc x])
    rw [mul_zero, add_zero] at hp
    linarith
  simpa using trajExpectWR_unroll_exact hn (mbStepWR (B := B) g ηStar) (fun x => F x - fStar) hq0 hq1 hstep t x₀

/-- Global linear convergence for non-convex `L`-smooth `μ`-PL finite sums under interpolation
(`σ² = 0`, without replacement): exact full-batch recovery `η* = 1/L` at `B = n`! -/
theorem nonquad_interp_global_linear_conv_wo {n B : ℕ}
    (h2 : 2 ≤ n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {L μ fStar ρ : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hsgc : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2)
    (t : ℕ) (x₀ : E) :
    let ηStar := 1 / (L * (1 + sampleCoeffWO n B * (ρ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWO (B := B) (mbStepWO (B := B) g ηStar) (fun x => F x - fStar) t x₀ ≤
      qStar ^ t * (F x₀ - fStar) := by
  intro ηStar qStar
  have hc_nn : 0 ≤ sampleCoeffWO n B := sampleCoeffWO_nonneg h2 hB1 hBn
  have hρ0 : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
  have hden_ge : L ≤ L * (1 + sampleCoeffWO n B * (ρ - 1)) := by nlinarith [mul_nonneg hc_nn hρ0]
  have hη_pos : 0 < ηStar := by dsimp only [ηStar]; positivity
  have hη_le : ηStar ≤ 1 / L := one_div_le_one_div_of_le hL hden_ge
  have hq0 : 0 ≤ qStar := by
    dsimp only [qStar]
    have : μ * ηStar ≤ 1 := by
      calc μ * ηStar ≤ L * (1 / L) := mul_le_mul hμL hη_le hη_pos.le hL.le
        _ = 1 := by field_simp [hL.ne']
    linarith
  have hq1 : qStar < 1 := by dsimp only [qStar]; linarith [mul_pos hμ hη_pos]
  refine ⟨hq0, hq1, ?_⟩
  have hstep : ∀ x : E,
      unifExpectWO (B := B) (fun S => F (mbStepWO (B := B) g ηStar x S) - fStar) ≤
        qStar * (F x - fStar) + 0 := by
    intro x
    have haff := unifExpectWO_affine (n := n) (B := B) hBn 1 (-fStar)
      (fun S => F (mbStepWO (B := B) g ηStar x S))
    have hsub : unifExpectWO (B := B) (fun S => F (mbStepWO (B := B) g ηStar x S) - fStar) =
        unifExpectWO (B := B) (fun S => F (mbStepWO (B := B) g ηStar x S)) - fStar := by
      simpa [sub_eq_add_neg] using haff
    rw [hsub]
    have hd := nonquad_onestep_descent_wo h2 hB1 hBn hs ηStar x
    have hp := pl_onestep_from_sgc (σSq := 0) hL hμ hρ hc_nn hη_pos.le le_rfl
      (sub_nonneg.mpr (hpl.1 x)) (hpl.2 x) (by linarith [hsgc x])
    rw [mul_zero, add_zero] at hp
    linarith
  simpa using trajExpectWO_unroll_exact hBn (mbStepWO (B := B) g ηStar) (fun x => F x - fStar) hq0 hq1 hstep t x₀

/-- Total sample-evaluation complexity factor `B * (1 + sampleCoeffWO n B * (ρ - 1))`
for without-replacement interpolated SGD. -/
noncomputable def evalFactorWO (n B : ℕ) (ρ : ℝ) : ℝ :=
  (B : ℝ) * (1 + sampleCoeffWO n B * (ρ - 1))

/-- **Exact 3-way Without-Replacement Sample-Complexity Dichotomy**:
`evalFactorWO n B ρ = B + ((n - B)/(n - 1)) * (ρ - 1)` is strictly affine in `B`, so:
- `ρ < n`: `B = 1` (pure SGD) uniquely minimizes total gradient evaluations;
- `ρ = n`: ALL batch sizes `1 ≤ B ≤ n` tie identically at `n`;
- `ρ > n`: full batch `B = n` uniquely minimizes total gradient evaluations! -/
theorem nonquad_wo_eval_dichotomy {n : ℕ} (h2 : 2 ≤ n) (ρ : ℝ) :
    (∀ B : ℕ, 1 ≤ B → B ≤ n →
      evalFactorWO n B ρ = (B : ℝ) + (((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)) * (ρ - 1)) ∧
    (∀ B₁ B₂ : ℕ, 1 ≤ B₁ → 1 ≤ B₂ →
      evalFactorWO n B₁ ρ - evalFactorWO n B₂ ρ =
        ((B₁ : ℝ) - (B₂ : ℝ)) * (((n : ℝ) - ρ) / ((n : ℝ) - 1))) ∧
    (ρ < (n : ℝ) → ∀ B : ℕ, 2 ≤ B → B ≤ n → evalFactorWO n 1 ρ < evalFactorWO n B ρ) ∧
    (ρ = (n : ℝ) → ∀ B : ℕ, 1 ≤ B → B ≤ n → evalFactorWO n B ρ = (n : ℝ)) ∧
    ((n : ℝ) < ρ → ∀ B : ℕ, 1 ≤ B → B < n → evalFactorWO n n ρ < evalFactorWO n B ρ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hlin : ∀ B : ℕ, 1 ≤ B → B ≤ n →
      evalFactorWO n B ρ = (B : ℝ) + (((n : ℝ) - (B : ℝ)) / ((n : ℝ) - 1)) * (ρ - 1) := by
    intro B hB1 _
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold evalFactorWO sampleCoeffWO
    field_simp [hB_ne, hn1_pos.ne']
  have hdiff : ∀ B₁ B₂ : ℕ, 1 ≤ B₁ → 1 ≤ B₂ →
      evalFactorWO n B₁ ρ - evalFactorWO n B₂ ρ =
        ((B₁ : ℝ) - (B₂ : ℝ)) * (((n : ℝ) - ρ) / ((n : ℝ) - 1)) := by
    intro B₁ B₂ h1 h2'
    have hB₁_ne : (B₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB₂_ne : (B₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold evalFactorWO sampleCoeffWO
    field_simp [hB₁_ne, hB₂_ne, hn1_pos.ne']
    ring
  refine ⟨hlin, hdiff, ?_, ?_, ?_⟩
  · intro hρ B hB2 _
    have hd := hdiff B 1 (by omega) le_rfl
    have hB_gt : (0 : ℝ) < (B : ℝ) - 1 := by
      have : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
      linarith
    have hsl : 0 < ((n : ℝ) - ρ) / ((n : ℝ) - 1) := div_pos (sub_pos.mpr hρ) hn1_pos
    have hmul : 0 < ((B : ℝ) - 1) * (((n : ℝ) - ρ) / ((n : ℝ) - 1)) := mul_pos hB_gt hsl
    push_cast at hd
    linarith
  · intro hρ B hB1 hBn
    rw [hlin B hB1 hBn, hρ]
    field_simp [hn1_pos.ne']
    ring
  · intro hρ B hB1 hBn
    have hd := hdiff n B (by omega) hB1
    have hB_gt : (0 : ℝ) < (n : ℝ) - (B : ℝ) := by
      have : (B : ℝ) < n := by exact_mod_cast hBn
      linarith
    have hsl : ((n : ℝ) - ρ) / ((n : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hρ) hn1_pos
    nlinarith

/-- **Non-Interpolated `ε`-Target Critical Batch Size Phase Transition (`B_crit(ε)`)**:
For arbitrary non-convex `L`-smooth `μ`-PL finite sums with `V(x) ≤ (ρ - 1) ‖∇F(x)‖² + σ²`
(`σ² > 0`), the largest admissible step size guaranteeing stationary floor `≤ ε / 2` and
curvature stability is `η_adm(B, ε) = min (1 / (L(1 + (ρ - 1)/B))) (μ ε B / (L σ²))`:
1. Exact transition `η_curv(B) ≤ η_noise(B, ε) ↔ B ≥ σ² / (μ ε) - (ρ - 1) =: B_crit(ε)`;
2. Phase I (`μ ε ≥ σ² / ρ`): curvature-limited for ALL `B ≥ 1`;
3. Phase II (`0 < μ ε < σ² / ρ`): linear scaling `η ∝ B` with `B`-independent total sample
   complexity `L σ² / (μ² ε)` for `B ≤ B_crit(ε)` vs. saturated `η` and linear-in-`B`
   complexity `(L / μ)(B + ρ - 1)` for `B ≥ B_crit(ε)`;
4. Exact end-to-end guarantee `trajExpectWR ... t x₀ ≤ ε` whenever
   `t ≥ (1 / (μ * η_adm)) * log (2 * (F x₀ - fStar) / ε)`. -/
theorem nonquad_noninterp_target_phase_transition_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L μ fStar ρ σSq ε : ℝ} {F : E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hρ : 1 ≤ ρ) (hσ : 0 < σSq) (hε : 0 < ε)
    (hs : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ fStar F (fun x => empMean (fun i => g i x)))
    (hvar : ∀ x : E, empVar (fun i => g i x) ≤ (ρ - 1) * ‖empMean (fun i => g i x)‖ ^ 2 + σSq) :
    let Bcrit := σSq / (μ * ε) - (ρ - 1)
    let ηCurv := 1 / (L * (1 + sampleCoeffWR B * (ρ - 1)))
    let ηNoise := μ * ε * (B : ℝ) / (L * σSq)
    let ηAdm := min ηCurv ηNoise
    (ηCurv ≤ ηNoise ↔ Bcrit ≤ (B : ℝ)) ∧
    (σSq / ρ ≤ μ * ε → Bcrit ≤ 1 ∧ ηAdm = ηCurv) ∧
    (μ * ε < σSq / ρ → 1 < Bcrit) ∧
    ((B : ℝ) ≤ Bcrit → ηAdm = ηNoise ∧
      (B : ℝ) / (μ * ηAdm) = L * σSq / (μ ^ 2 * ε)) ∧
    (Bcrit ≤ (B : ℝ) → ηAdm = ηCurv ∧
      (B : ℝ) / (μ * ηAdm) = (L / μ) * ((B : ℝ) + (ρ - 1))) ∧
    (∀ (t : ℕ) (x₀ : E), 0 < F x₀ - fStar →
      Real.log (2 * (F x₀ - fStar) / ε) / (μ * ηAdm) ≤ (t : ℝ) →
      trajExpectWR (B := B) (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar) t x₀ ≤ ε) := by
  intro Bcrit ηCurv ηNoise ηAdm
  have hB_pos : (0 : ℝ) < B := by exact_mod_cast hB
  have hBρ_pos : 0 < (B : ℝ) + (ρ - 1) := by linarith
  have hηCurv_eq : ηCurv = (B : ℝ) / (L * ((B : ℝ) + (ρ - 1))) := by
    dsimp only [ηCurv, sampleCoeffWR]
    field_simp [hB_pos.ne', hL.ne', hBρ_pos.ne']
  have hiff : ηCurv ≤ ηNoise ↔ Bcrit ≤ (B : ℝ) := by
    rw [hηCurv_eq]
    dsimp only [ηNoise, Bcrit]
    rw [div_le_div_iff₀ (mul_pos hL hBρ_pos) (mul_pos hL hσ)]
    have hμε_pos : 0 < μ * ε := mul_pos hμ hε
    have hBL_pos : 0 < (B : ℝ) * L := mul_pos hB_pos hL
    constructor
    · intro h
      have h1 : σSq ≤ ((B : ℝ) + (ρ - 1)) * (μ * ε) := by
        apply le_of_mul_le_mul_left _ hBL_pos
        linarith
      have := (div_le_iff₀ hμε_pos).mpr h1
      linarith
    · intro h
      have h1 : σSq ≤ ((B : ℝ) + (ρ - 1)) * (μ * ε) :=
        (div_le_iff₀ hμε_pos).mp (by linarith)
      have := mul_le_mul_of_nonneg_left h1 hBL_pos.le
      linarith
  have hphase1 : σSq / ρ ≤ μ * ε → Bcrit ≤ 1 ∧ ηAdm = ηCurv := by
    intro h
    have hρ_pos : 0 < ρ := by linarith
    have h1 : σSq ≤ μ * ε * ρ := (div_le_iff₀ hρ_pos).mp h
    have hBc : Bcrit ≤ 1 := by
      dsimp only [Bcrit]
      have : σSq / (μ * ε) ≤ ρ := (div_le_iff₀ (mul_pos hμ hε)).mpr (by linarith)
      linarith
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    exact ⟨hBc, min_eq_left (hiff.mpr (le_trans hBc hB1))⟩
  have hphase2 : μ * ε < σSq / ρ → 1 < Bcrit := by
    intro h
    have hρ_pos : 0 < ρ := by linarith
    have h1 : μ * ε * ρ < σSq := (lt_div_iff₀ hρ_pos).mp h
    dsimp only [Bcrit]
    have : ρ < σSq / (μ * ε) := (lt_div_iff₀ (mul_pos hμ hε)).mpr (by linarith)
    linarith
  have hnoise_reg : (B : ℝ) ≤ Bcrit → ηAdm = ηNoise ∧
      (B : ℝ) / (μ * ηAdm) = L * σSq / (μ ^ 2 * ε) := by
    intro hle
    have hη_eq : ηAdm = ηNoise := by
      by_cases heq : (B : ℝ) = Bcrit
      · have hle' : ηCurv ≤ ηNoise := hiff.mpr heq.ge
        have hge' : ηNoise ≤ ηCurv := by
          rw [hηCurv_eq]; dsimp only [ηNoise, Bcrit] at heq ⊢
          rw [div_le_div_iff₀ (mul_pos hL hσ) (mul_pos hL hBρ_pos)]
          have h1 : μ * ε * ((B : ℝ) + (ρ - 1)) = σSq := by
            have h2 : σSq / (μ * ε) = (B : ℝ) + (ρ - 1) := by linarith
            rw [← h2]; field_simp [(mul_pos hμ hε).ne']
          have hgoal : μ * ε * (B : ℝ) * (L * ((B : ℝ) + (ρ - 1))) = (B : ℝ) * (L * σSq) := by
            calc μ * ε * (B : ℝ) * (L * ((B : ℝ) + (ρ - 1)))
                = (B : ℝ) * L * (μ * ε * ((B : ℝ) + (ρ - 1))) := by ring
              _ = (B : ℝ) * L * σSq := by rw [h1]
              _ = (B : ℝ) * (L * σSq) := by ring
          exact hgoal.le
        exact (min_eq_left hle').trans (le_antisymm hle' hge')
      · have hlt : ηNoise < ηCurv := lt_of_not_ge (mt hiff.mp (by intro h; exact heq (le_antisymm hle h)))
        exact min_eq_right hlt.le
    refine ⟨hη_eq, ?_⟩
    rw [hη_eq]
    dsimp only [ηNoise]
    field_simp [hB_pos.ne', hL.ne', hμ.ne', hε.ne', hσ.ne']
  have hcurv_reg : Bcrit ≤ (B : ℝ) → ηAdm = ηCurv ∧
      (B : ℝ) / (μ * ηAdm) = (L / μ) * ((B : ℝ) + (ρ - 1)) := by
    intro hge
    have hη_eq : ηAdm = ηCurv := min_eq_left (hiff.mpr hge)
    refine ⟨hη_eq, ?_⟩
    rw [hη_eq, hηCurv_eq]
    field_simp [hB_pos.ne', hL.ne', hμ.ne', hBρ_pos.ne']
  have hconv : ∀ (t : ℕ) (x₀ : E), 0 < F x₀ - fStar →
      Real.log (2 * (F x₀ - fStar) / ε) / (μ * ηAdm) ≤ (t : ℝ) →
      trajExpectWR (B := B) (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar) t x₀ ≤ ε := by
    intro t x₀ hΔ0 ht
    have hηCurv_pos : 0 < ηCurv := by rw [hηCurv_eq]; positivity
    have hηNoise_pos : 0 < ηNoise := by dsimp only [ηNoise]; positivity
    have hη_pos : 0 < ηAdm := lt_min hηCurv_pos hηNoise_pos
    have hη_le_curv : ηAdm ≤ ηCurv := min_le_left _ _
    have hη_le_noise : ηAdm ≤ ηNoise := min_le_right _ _
    have hη_le_L : ηAdm ≤ 1 / L := by
      have hden_ge : L ≤ L * (1 + sampleCoeffWR B * (ρ - 1)) := by
        have hc0 : 0 ≤ sampleCoeffWR B := inv_nonneg.mpr hB_pos.le
        have hρ0 : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
        nlinarith [mul_nonneg hc0 hρ0]
      exact le_trans hη_le_curv (one_div_le_one_div_of_le hL hden_ge)
    have hq0 : 0 ≤ 1 - μ * ηAdm := by
      have : μ * ηAdm ≤ 1 := by
        calc μ * ηAdm ≤ L * (1 / L) := mul_le_mul hμL hη_le_L hη_pos.le hL.le
          _ = 1 := by field_simp [hL.ne']
      linarith
    have hq1 : 1 - μ * ηAdm < 1 := by linarith [mul_pos hμ hη_pos]
    set d := (L * sampleCoeffWR B * ηAdm ^ 2 / 2) * σSq
    have hstep : ∀ x : E,
        unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηAdm x idx) - fStar) ≤
          (1 - μ * ηAdm) * (F x - fStar) + d := by
      intro x
      have haff := unifExpectWR_affine (n := n) (B := B) hn 1 (-fStar)
        (fun idx => F (mbStepWR g ηAdm x idx))
      have hsub : unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηAdm x idx) - fStar) =
          unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηAdm x idx)) - fStar := by
        simpa [sub_eq_add_neg] using haff
      rw [hsub]
      have hd' := nonquad_onestep_descent_wr hn hB hs ηAdm x
      have hc0 : 0 ≤ sampleCoeffWR B := inv_nonneg.mpr hB_pos.le
      have hp := pl_onestep_from_sgc hL hμ hρ hc0 hη_pos.le hη_le_curv
        (sub_nonneg.mpr (hpl.1 x)) (hpl.2 x) (hvar x)
      dsimp only [d]
      linarith
    have hd_nn : 0 ≤ d := by dsimp only [d, sampleCoeffWR]; positivity
    have hunr := trajExpectWR_unroll hn (mbStepWR (B := B) g ηAdm) (fun x => F x - fStar)
      hq0 hq1 hd_nn hstep t x₀
    have hfloor : d / (1 - (1 - μ * ηAdm)) ≤ ε / 2 := by
      have hsimpl : d / (1 - (1 - μ * ηAdm)) = (L * σSq / (2 * μ * (B : ℝ))) * ηAdm := by
        dsimp only [d, sampleCoeffWR]
        field_simp [hμ.ne', hη_pos.ne', hB_pos.ne']
        ring
      rw [hsimpl]
      calc (L * σSq / (2 * μ * (B : ℝ))) * ηAdm
          ≤ (L * σSq / (2 * μ * (B : ℝ))) * ηNoise :=
            mul_le_mul_of_nonneg_left hη_le_noise (by positivity)
        _ = ε / 2 := by
            dsimp only [ηNoise]
            field_simp [hL.ne', hμ.ne', hB_pos.ne', hσ.ne']
    have hdec : (1 - μ * ηAdm) ^ t * (F x₀ - fStar) ≤ ε / 2 := by
      have h1 : (1 - μ * ηAdm) ^ t ≤ Real.exp (-(μ * ηAdm) * (t : ℝ)) := by
        calc (1 - μ * ηAdm) ^ t
            ≤ (Real.exp (-(μ * ηAdm))) ^ t :=
              pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(μ * ηAdm))]) t
          _ = Real.exp ((t : ℝ) * -(μ * ηAdm)) := (Real.exp_nat_mul _ t).symm
          _ = Real.exp (-(μ * ηAdm) * (t : ℝ)) := by ring_nf
      have h2 : Real.log (2 * (F x₀ - fStar) / ε) ≤ (μ * ηAdm) * (t : ℝ) := by
        have := (div_le_iff₀ (mul_pos hμ hη_pos)).mp ht
        linarith
      have h3 : Real.exp (-(μ * ηAdm) * (t : ℝ)) ≤ ε / (2 * (F x₀ - fStar)) := by
        calc Real.exp (-(μ * ηAdm) * (t : ℝ))
            ≤ Real.exp (-Real.log (2 * (F x₀ - fStar) / ε)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (2 * (F x₀ - fStar) / ε)))⁻¹ := Real.exp_neg _
          _ = (2 * (F x₀ - fStar) / ε)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = ε / (2 * (F x₀ - fStar)) := by field_simp [hε.ne', hΔ0.ne']
      calc (1 - μ * ηAdm) ^ t * (F x₀ - fStar)
          ≤ (ε / (2 * (F x₀ - fStar))) * (F x₀ - fStar) :=
            mul_le_mul_of_nonneg_right (le_trans h1 h3) hΔ0.le
        _ = ε / 2 := by field_simp [hΔ0.ne']
    linarith
  exact ⟨hiff, hphase1, hphase2, hnoise_reg, hcurv_reg, hconv⟩

/-- **Chained Non-Quadratic Convergence from Individual Smoothness Alone (NO SGC assumption!)**:
Directly combines `individual_smooth_implies_expected_smoothness` with `trajExpectWR_unroll`
for any `μ`-PL finite sum of individually `L_i`-smooth functions (`L_i ≤ Lmax`). -/
theorem nonquad_expected_smoothness_pl_conv_wr {n B : ℕ} (hn : 0 < n) (hB : 0 < B)
    {L Lmax μ FStar : ℝ} {Li : Fin n → ℝ} {fStarI : Fin n → ℝ}
    {F : E → ℝ} {f : Fin n → E → ℝ} {g : Fin n → E → E}
    (hL : 0 < L) (_hLmax : 0 < Lmax) (hμ : 0 < μ) (hμL : μ ≤ L) (hμLmax : μ ≤ Lmax)
    (hLi_nn : ∀ i, 0 ≤ Li i) (hLi_le : ∀ i, Li i ≤ Lmax)
    (hsI : ∀ i, IsLSmooth (Li i) (f i) (g i))
    (hlbI : ∀ i y, fStarI i ≤ f i y)
    (hF_def : ∀ x, F x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
    (hsF : IsLSmooth L F (fun x => empMean (fun i => g i x)))
    (hpl : IsMuPL μ FStar F (fun x => empMean (fun i => g i x)))
    (hσ_nn : 0 ≤ 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i))
    (t : ℕ) (x₀ : E) :
    let σInt := 2 * Lmax * (FStar - (n : ℝ)⁻¹ * ∑ i : Fin n, fStarI i)
    let c := sampleCoeffWR B
    let ηStar := (1 / L) * (1 / (1 + c * (Lmax / μ - 1)))
    let qStar := 1 - μ * ηStar
    0 ≤ qStar ∧ qStar < 1 ∧
    trajExpectWR (B := B) (mbStepWR (B := B) g ηStar) (fun x => F x - FStar) t x₀ ≤
      qStar ^ t * (F x₀ - FStar) + (L * c * ηStar / (2 * μ)) * σInt := by
  intro σInt c ηStar qStar
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (Nat.cast_nonneg B)
  have hratio_nn : 0 ≤ Lmax / μ - 1 := by
    rw [sub_nonneg, one_le_div hμ]; exact hμLmax
  have hη_pos : 0 < ηStar := by positivity
  have hη_le_L : ηStar ≤ 1 / L := by
    dsimp only [ηStar]
    have h1 : 1 / (1 + c * (Lmax / μ - 1)) ≤ 1 := by
      rw [div_le_one (by nlinarith)]; nlinarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / L)
    linarith
  have hq0 : 0 ≤ qStar := by
    dsimp only [qStar]
    have : μ * ηStar ≤ 1 := by
      calc μ * ηStar ≤ L * (1 / L) := mul_le_mul hμL hη_le_L hη_pos.le hL.le
        _ = 1 := by field_simp [hL.ne']
    linarith
  have hq1 : qStar < 1 := by dsimp only [qStar]; linarith [mul_pos hμ hη_pos]
  refine ⟨hq0, hq1, ?_⟩
  set d := (L * c * ηStar ^ 2 / 2) * σInt
  have hstep : ∀ x : E,
      unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx) - FStar) ≤
        qStar * (F x - FStar) + d := by
    intro x
    have haff := unifExpectWR_affine (n := n) (B := B) hn 1 (-FStar)
      (fun idx => F (mbStepWR g ηStar x idx))
    have hsub : unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx) - FStar) =
        unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR g ηStar x idx)) - FStar := by
      simpa [sub_eq_add_neg] using haff
    rw [hsub]
    have hd' := nonquad_onestep_descent_wr hn hB hsF ηStar x
    have hes := individual_smooth_implies_expected_smoothness (FStar := FStar) hn hLi_nn hLi_le hsI hlbI x
    rw [← hF_def x] at hes
    have hgap : 0 ≤ F x - FStar := sub_nonneg.mpr (hpl.1 x)
    have hpl_x := hpl.2 x
    have hprod : L * (1 + c * (Lmax / μ - 1)) * ηStar = 1 := by
      have hden : 0 < 1 + c * (Lmax / μ - 1) :=
        add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc_nn hratio_nn)
      have hrew : L * (1 + c * (Lmax / μ - 1)) * ηStar =
          (L * (1 / L)) * ((1 + c * (Lmax / μ - 1)) * (1 / (1 + c * (Lmax / μ - 1)))) := by
        dsimp only [ηStar]; ring
      rw [hrew, mul_one_div_cancel hL.ne', mul_one_div_cancel hden.ne', mul_one]
    have hv : (L * c * ηStar ^ 2 / 2) * empVar (fun i => g i x) ≤
        (L * c * ηStar ^ 2 / 2) * (2 * Lmax * (F x - FStar) + σInt - ‖empMean (fun i => g i x)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hes (by positivity)
    have hlin_c : 0 ≤ 1 - L * ηStar / 2 * (1 - c) := by
      have hLη : L * ηStar ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hη_le_L hL.le
        have h2 : L * (1 / L) = 1 := mul_one_div_cancel hL.ne'
        linarith
      have hc_le1 : c ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hB)
      nlinarith
    have hpl_step :
        -(ηStar * (1 - L * ηStar / 2 * (1 - c)) * ‖empMean (fun i => g i x)‖ ^ 2) ≤
        -(ηStar * (1 - L * ηStar / 2 * (1 - c)) * (2 * μ * (F x - FStar))) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hpl_x (mul_nonneg hη_pos.le hlin_c))
    have hrate : L * c * Lmax * ηStar ^ 2 - 2 * μ * ηStar * (1 - L * ηStar / 2 * (1 - c)) ≤
        -(μ * ηStar) := by
      have h1 : L * c * Lmax * ηStar ^ 2 + L * μ * ηStar ^ 2 * (1 - c) =
          μ * ηStar * (L * ηStar * (1 + c * (Lmax / μ - 1))) := by
        field_simp [hμ.ne']
        ring
      have h2 : L * ηStar * (1 + c * (Lmax / μ - 1)) = 1 := by linarith [hprod]
      rw [h2, mul_one] at h1
      linarith
    have hmul : (L * c * Lmax * ηStar ^ 2 - 2 * μ * ηStar * (1 - L * ηStar / 2 * (1 - c))) *
        (F x - FStar) ≤ -(μ * ηStar) * (F x - FStar) :=
      mul_le_mul_of_nonneg_right hrate hgap
    have hcomb1 : unifExpectWR (fun idx : Fin B → Fin n => F (mbStepWR (B := B) g ηStar x idx)) ≤
        F x - ηStar * (1 - L * ηStar / 2 * (1 - c)) * ‖empMean (fun i => g i x)‖ ^ 2 +
          L * c * Lmax * ηStar ^ 2 * (F x - FStar) + d := by
      dsimp only [d]; linarith [hd', hv]
    have hcomb2 : F x - ηStar * (1 - L * ηStar / 2 * (1 - c)) * ‖empMean (fun i => g i x)‖ ^ 2 +
          L * c * Lmax * ηStar ^ 2 * (F x - FStar) + d - FStar ≤
        qStar * (F x - FStar) + d := by
      dsimp only [qStar]; linarith [hpl_step, hmul]
    linarith
  have hunr := trajExpectWR_unroll hn (mbStepWR (B := B) g ηStar) (fun x => F x - FStar)
    hq0 hq1 (by positivity) hstep t x₀
  have hfl : d / (1 - qStar) = (L * c * ηStar / (2 * μ)) * σInt := by
    dsimp only [d, qStar]
    field_simp [hμ.ne', hη_pos.ne']
    ring
  rwa [hfl] at hunr

end TrajectoryPL

/-! ## Section 4: Concrete Non-Quadratic Witnesses & Static-Proxy Failure Separations -/

section Witnesses

/-- Globally `3`-smooth, globally `(1/27)`-PL, strictly non-convex 1D objective
`F(x) = (1/2) x^2 + sin^2 x`. -/
noncomputable def nonconvexPLObj (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 + (Real.sin x) ^ 2

/-- Exact derivative `F'(x) = x + sin(2x)`. -/
noncomputable def nonconvexPLGrad (x : ℝ) : ℝ :=
  x + Real.sin (2 * x)

lemma hasDerivAt_nonconvexPLObj (x : ℝ) :
    HasDerivAt nonconvexPLObj (nonconvexPLGrad x) x := by
  have h1 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2) x x := by
    have := (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
    convert this using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2) (Real.sin (2 * x)) x := by
    have := (Real.hasDerivAt_sin x).pow 2
    convert this using 1
    rw [Real.sin_two_mul]; ring
  exact h1.add h2

lemma hasDerivAt_nonconvexPLGrad (x : ℝ) :
    HasDerivAt nonconvexPLGrad (1 + 2 * Real.cos (2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (2 * Real.cos (2 * x)) x := by
    have := (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)
    convert this using 1; ring
  exact h1.add h2

/-- `F''(π / 2) = -1 < 0`: genuinely strictly non-convex! -/
theorem nonconvexPLObj_strictly_nonconvex :
    deriv (deriv nonconvexPLObj) (Real.pi / 2) = -1 ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0 := by
  have hd1 : deriv nonconvexPLObj = nonconvexPLGrad := by
    funext x; exact (hasDerivAt_nonconvexPLObj x).deriv
  rw [hd1, (hasDerivAt_nonconvexPLGrad (Real.pi / 2)).deriv]
  have hval : 1 + 2 * Real.cos (2 * (Real.pi / 2)) = -1 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.cos_pi]; norm_num
  exact ⟨hval, by linarith⟩

/-- Reusable 1D smoothness helper from `|f''| ≤ L`. -/
lemma isLSmooth_real_of_second_deriv_abs_le {L : ℝ} {f f' f'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hb : ∀ x, |f'' x| ≤ L) : IsLSmooth L f f' := by
  intro x y
  let h : ℝ → ℝ := fun t => f t - f x - f' x * (t - x) - (L / 2) * (t - x) ^ 2
  have hh : ∀ t, HasDerivAt h (f' t - f' x - L * (t - x)) t := by
    intro t
    have h1 := (hf t).sub_const (f x)
    have h2 : HasDerivAt (fun s : ℝ => f' x * (s - x)) (f' x) t := by
      have := ((hasDerivAt_id t).sub_const x).const_mul (f' x)
      simpa [mul_one] using this
    have h3 : HasDerivAt (fun s : ℝ => (L / 2) * (s - x) ^ 2) (L * (t - x)) t := by
      have hd := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L / 2)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one, id_eq]
      ring
    exact (h1.sub h2).sub h3
  have hg_lip : ∀ t : ℝ, (x ≤ t → f' t - f' x ≤ L * (t - x)) ∧
      (t ≤ x → L * (t - x) ≤ f' t - f' x) := by
    intro t
    constructor
    · intro hxt
      let u : ℝ → ℝ := fun s => f' s - L * s
      have hu : ∀ s, HasDerivAt u (f'' s - L) s := fun s =>
        (hf' s).sub (by simpa using (hasDerivAt_id s).const_mul L)
      have hanti : Antitone u := antitone_of_deriv_nonpos
        (fun s => (hu s).differentiableAt)
        (fun s => by rw [(hu s).deriv]; linarith [(abs_le.mp (hb s)).2])
      have := hanti hxt
      dsimp only [u] at this; linarith
    · intro htx
      let u : ℝ → ℝ := fun s => f' s - L * s
      have hu : ∀ s, HasDerivAt u (f'' s - L) s := fun s =>
        (hf' s).sub (by simpa using (hasDerivAt_id s).const_mul L)
      have hanti : Antitone u := antitone_of_deriv_nonpos
        (fun s => (hu s).differentiableAt)
        (fun s => by rw [(hu s).deriv]; linarith [(abs_le.mp (hb s)).2])
      have := hanti htx
      dsimp only [u] at this; linarith
  have hhy : h y ≤ h x := by
    rcases le_total x y with hxy | hyx
    · have hanti : AntitoneOn h (Set.Ici x) := antitoneOn_of_deriv_nonpos (convex_Ici x)
        (fun s _ => (hh s).continuousAt.continuousWithinAt)
        (fun s _ => (hh s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hh s).deriv]
          linarith [(hg_lip s).1 (interior_subset hs)])
      exact hanti (Set.left_mem_Ici) hxy hxy
    · have hmono : MonotoneOn h (Set.Iic x) := monotoneOn_of_deriv_nonneg (convex_Iic x)
        (fun s _ => (hh s).continuousAt.continuousWithinAt)
        (fun s _ => (hh s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hh s).deriv]
          linarith [(hg_lip s).2 (le_of_lt (by simpa [interior_Iic] using hs))])
      exact hmono hyx (Set.right_mem_Iic) hyx
  have hhx : h x = 0 := by simp [h]
  have hinner : inner ℝ (f' x) (y - x) = f' x * (y - x) := by simp [mul_comm]
  have hnorm : ‖y - x‖ ^ 2 = (y - x) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm]
  dsimp only [h] at hhy hhx
  linarith

/-- `nonconvexPLObj` is globally `3`-smooth and globally `(1/27)`-PL on ALL of `ℝ`. -/
theorem nonconvexPLObj_smooth_and_pl :
    IsLSmooth 3 nonconvexPLObj nonconvexPLGrad ∧
    IsMuPL (1 / 27 : ℝ) 0 nonconvexPLObj nonconvexPLGrad := by
  have hs : IsLSmooth 3 nonconvexPLObj nonconvexPLGrad :=
    isLSmooth_real_of_second_deriv_abs_le hasDerivAt_nonconvexPLObj hasDerivAt_nonconvexPLGrad
      (fun x => by
        rw [abs_le]
        have := Real.neg_one_le_cos (2 * x)
        have := Real.cos_le_one (2 * x)
        constructor <;> linarith)
  have hgrad_lb : ∀ x : ℝ, (1 / 3 : ℝ) * |x| ≤ |nonconvexPLGrad x| := by
    have hpos : ∀ x : ℝ, 0 ≤ x → (1 / 3 : ℝ) * x ≤ nonconvexPLGrad x := by
      intro x hx
      unfold nonconvexPLGrad
      by_cases hle : x ≤ Real.pi / 2
      · have hsin : 0 ≤ Real.sin (2 * x) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      · have hgt : Real.pi / 2 < x := lt_of_not_ge hle
        have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hsin : -1 ≤ Real.sin (2 * x) := Real.neg_one_le_sin (2 * x)
        linarith
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (le_trans (by linarith) (hpos x hx))]
      exact hpos x hx
    · have hx' : 0 ≤ -x := by linarith
      have hodd : nonconvexPLGrad (-x) = -nonconvexPLGrad x := by
        unfold nonconvexPLGrad; rw [mul_neg, Real.sin_neg]; ring
      have h1 := hpos (-x) hx'
      rw [hodd] at h1
      rw [abs_of_neg hx, abs_of_neg (by linarith)]
      linarith
  have hpl : IsMuPL (1 / 27 : ℝ) 0 nonconvexPLObj nonconvexPLGrad := by
    refine ⟨fun x => by unfold nonconvexPLObj; positivity, fun x => ?_⟩
    have hsin_le : (Real.sin x) ^ 2 ≤ x ^ 2 := by
      have := Real.abs_sin_le_abs (x := x)
      nlinarith [sq_abs (Real.sin x), sq_abs x, abs_nonneg (Real.sin x), abs_nonneg x]
    have hf_le : nonconvexPLObj x ≤ (3 / 2 : ℝ) * x ^ 2 := by
      unfold nonconvexPLObj; linarith
    have hg_ge : (1 / 9 : ℝ) * x ^ 2 ≤ (nonconvexPLGrad x) ^ 2 := by
      have := hgrad_lb x
      have h1 : ((1 / 3 : ℝ) * |x|) ^ 2 ≤ |nonconvexPLGrad x| ^ 2 :=
        pow_le_pow_left₀ (by positivity) this 2
      have h1' : (1 / 9 : ℝ) * x ^ 2 = ((1 / 3 : ℝ) * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have h2' : |nonconvexPLGrad x| ^ 2 = (nonconvexPLGrad x) ^ 2 := sq_abs _
      linarith
    change 2 * (1 / 27 : ℝ) * (nonconvexPLObj x - 0) ≤ ‖nonconvexPLGrad x‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  exact ⟨hs, hpl⟩

/-- **Interpolated vs. Non-Interpolated Non-Convex `μ`-PL Separation**:
1. Multiplicative interpolated split `(½ F, 3/2 F)` keeps `NSR = 1/4` constant everywhere and
   converges globally linearly with `η = 4/15` (`q = 401/405 < 1`, zero noise floor);
2. Additive non-interpolated split `(F - x, F + x)` keeps `L_i = 3`, `σ² = 1 > 0`, and forces
   `NSR(x) → +∞` as `x → 0` (so `B_crit(x)` diverges dynamically along the trajectory!). -/
theorem nonconvex_pl_nsr_interp_vs_noisy :
    let gInterp : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then (1 / 2 : ℝ) * nonconvexPLGrad x else (3 / 2 : ℝ) * nonconvexPLGrad x
    let gNoisy : Fin 2 → ℝ → ℝ := fun i x => if i = 0 then nonconvexPLGrad x - 1 else nonconvexPLGrad x + 1
    (∀ x : ℝ, empMean (fun i => gInterp i x) = nonconvexPLGrad x) ∧
    (∀ x : ℝ, empVar (fun i => gInterp i x) = (1 / 4 : ℝ) * (nonconvexPLGrad x) ^ 2) ∧
    (∀ (t : ℕ) (x₀ : ℝ),
      trajExpectWR (B := 1) (mbStepWR gInterp (4 / 15 : ℝ)) nonconvexPLObj t x₀ ≤
        (401 / 405 : ℝ) ^ t * nonconvexPLObj x₀) ∧
    (∀ x : ℝ, empMean (fun i => gNoisy i x) = nonconvexPLGrad x) ∧
    (∀ x : ℝ, empVar (fun i => gNoisy i x) = 1) ∧
    (∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < |x| → |x| < δ →
      M < empVar (fun i => gNoisy i x) / ‖nonconvexPLGrad x‖ ^ 2) := by
  intro gInterp gNoisy
  have hmeanI : ∀ x : ℝ, empMean (fun i => gInterp i x) = nonconvexPLGrad x := by
    intro x
    simp only [empMean, gInterp, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      smul_eq_mul]
    norm_num
    ring
  have hvarI : ∀ x : ℝ, empVar (fun i => gInterp i x) = (1 / 4 : ℝ) * (nonconvexPLGrad x) ^ 2 := by
    intro x
    simp only [empVar, hmeanI, gInterp, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Real.norm_eq_abs, sq_abs]
    norm_num
    ring
  have hmeanN : ∀ x : ℝ, empMean (fun i => gNoisy i x) = nonconvexPLGrad x := by
    intro x
    simp only [empMean, gNoisy, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      smul_eq_mul]
    norm_num
    ring
  have hvarN : ∀ x : ℝ, empVar (fun i => gNoisy i x) = 1 := by
    intro x
    simp only [empVar, hmeanN, gNoisy, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      Fin.one_eq_zero_iff, Real.norm_eq_abs, sq_abs]
    norm_num
  have hconv : ∀ (t : ℕ) (x₀ : ℝ),
      trajExpectWR (B := 1) (mbStepWR gInterp (4 / 15 : ℝ)) nonconvexPLObj t x₀ ≤
        (401 / 405 : ℝ) ^ t * nonconvexPLObj x₀ := by
    intro t x₀
    have ⟨hs, hpl⟩ := nonconvexPLObj_smooth_and_pl
    have hfn_eq : (fun x => empMean (fun i => gInterp i x)) = nonconvexPLGrad := funext hmeanI
    have hlin := nonquad_interp_global_linear_conv_wr (n := 2) (B := 1) (by omega) (by omega)
      (L := 3) (μ := 1 / 27) (fStar := 0) (ρ := 5 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rwa [hfn_eq]) (by rwa [hfn_eq])
      (fun x => by
        rw [hvarI x, hmeanI x, Real.norm_eq_abs, sq_abs]
        linarith) t x₀
    have hη : 1 / ((3 : ℝ) * (1 + sampleCoeffWR 1 * (5 / 4 - 1))) = 4 / 15 := by
      unfold sampleCoeffWR; norm_num
    have hq : 1 - (1 / 27 : ℝ) * (4 / 15) = 401 / 405 := by norm_num
    have hres := hlin.2.2
    simp only [hη, hq, sub_zero] at hres
    exact hres
  have hdiv : ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 < |x| → |x| < δ →
      M < empVar (fun i => gNoisy i x) / ‖nonconvexPLGrad x‖ ^ 2 := by
    intro M hM
    refine ⟨1 / (3 * (M + 1)), by positivity, fun x hx0 hxδ => ?_⟩
    rw [hvarN, Real.norm_eq_abs, sq_abs]
    have hsin_le : |Real.sin (2 * x)| ≤ 2 * |x| := by
      calc |Real.sin (2 * x)| ≤ |2 * x| := Real.abs_sin_le_abs (x := 2 * x)
        _ = 2 * |x| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hg_le : |nonconvexPLGrad x| ≤ 3 * |x| := by
      unfold nonconvexPLGrad
      calc |x + Real.sin (2 * x)| ≤ |x| + |Real.sin (2 * x)| := abs_add_le _ _
        _ ≤ 3 * |x| := by linarith
    have hg_pos : 0 < (nonconvexPLGrad x) ^ 2 := by
      have hlb := (nonconvexPLObj_smooth_and_pl.2).2 x
      have hf_pos : 0 < nonconvexPLObj x := by
        unfold nonconvexPLObj
        have : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx0)
        linarith [sq_nonneg (Real.sin x)]
      have : 0 < ‖nonconvexPLGrad x‖ ^ 2 := lt_of_lt_of_le (by linarith) hlb
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hg_lt : (nonconvexPLGrad x) ^ 2 < 1 / M := by
      have h3x : 3 * |x| < 1 / (M + 1) := by
        have := mul_lt_mul_of_pos_left hxδ (by norm_num : (0 : ℝ) < 3)
        have heq : (3 : ℝ) * (1 / (3 * (M + 1))) = 1 / (M + 1) := by field_simp [(by linarith : M + 1 ≠ 0)]
        linarith
      have hsq : (nonconvexPLGrad x) ^ 2 ≤ (3 * |x|) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hg_le 2
        simpa [sq_abs] using this
      have h1 : (3 * |x|) ^ 2 < (1 / (M + 1)) ^ 2 :=
        pow_lt_pow_left₀ h3x (by positivity) (by norm_num)
      have h2 : (1 / (M + 1)) ^ 2 < 1 / M := by
        rw [one_div_pow, one_div_lt_one_div (by positivity) hM]
        nlinarith
      linarith
    rw [lt_div_iff₀ hg_pos]
    have := mul_lt_mul_of_pos_left hg_lt hM
    have heq : M * (1 / M) = 1 := by field_simp [hM.ne']
    linarith
  exact ⟨hmeanI, hvarI, hconv, hmeanN, hvarN, hdiv⟩

/-- 2D convex interpolated non-orthogonal component functions `f₀(x,y) = ½(x - 2y)²`,
`f₁(x,y) = ½(x + 2y)²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def interp2DF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ((x 0) ^ 2 + 4 * (x 1) ^ 2)

/-- Component gradient `∇f₀ = (x - 2y, -2x + 4y)`, `∇f₁ = (x + 2y, 2x + 4y)`. -/
noncomputable def interp2DG (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then
    WithLp.toLp 2 ![x 0 - 2 * x 1, -2 * x 0 + 4 * x 1]
  else
    WithLp.toLp 2 ![x 0 + 2 * x 1, 2 * x 0 + 4 * x 1]

/-- **2D Interpolated `16×` Dynamic NSR Jump, `B = 1` vs `B = 2` Reversal & Static-Proxy Failure**:
Even with exact interpolation (`σ_*² = 0`), `interp2DF` is `4`-smooth and `1`-PL, yet:
1. Fast-to-slow NSR jumps by **exact factor `16×`**: `r(0, 1) = 1/4` vs `r(1, 0) = 4`;
2. Local without-replacement optimality **flips** from `B = 1` (`ρ = 5/4 < 2`) at `(0, 1)` to
   full batch `B = 2` (`ρ = 5 > 2`) at `(1, 0)` (global `ρ = 5 > n = 2`!);
3. **Static-proxy LR failure**: With `B = 1` and `η = 1/4`, expected loss drops strictly at
   `(0, 1)` (`2 → 1/8`, `Δ = -15/8 < 0`) yet **strictly increases** at `(1, 0)`
   (`1/2 → 25/32`, `Δ = +9/32 > 0`), while full batch `B = 2` at the same `η = 1/4` drops
   strictly at `(1, 0)` (`1/2 → 9/32`, `Δ = -7/32 < 0`)! -/
theorem interp2D_dynamic_nsr_jump_and_proxy_failure :
    let xFast : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let xSlow : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x => empMean (fun i => interp2DG i x)
    IsLSmooth 4 interp2DF gradF ∧
    IsMuPL 1 0 interp2DF gradF ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), empVar (fun i => interp2DG i x) ≤ 4 * ‖gradF x‖ ^ 2) ∧
    empVar (fun i => interp2DG i xFast) / ‖gradF xFast‖ ^ 2 = 1 / 4 ∧
    empVar (fun i => interp2DG i xSlow) / ‖gradF xSlow‖ ^ 2 = 4 ∧
    evalFactorWO 2 1 (5 / 4) < evalFactorWO 2 2 (5 / 4) ∧
    evalFactorWO 2 2 5 < evalFactorWO 2 1 5 ∧
    unifExpectWR (B := 1) (fun idx => interp2DF (mbStepWR interp2DG (1 / 4) xFast idx)) -
      interp2DF xFast = -15 / 8 ∧
    unifExpectWR (B := 1) (fun idx => interp2DF (mbStepWR interp2DG (1 / 4) xSlow idx)) -
      interp2DF xSlow = 9 / 32 ∧
    unifExpectWO (B := 2) (fun S => interp2DF (mbStepWO (B := 2) interp2DG (1 / 4) xSlow S)) -
      interp2DF xSlow = -7 / 32 := by
  intro xFast xSlow gradF
  have hmean : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradF x = WithLp.toLp 2 ![x 0, 4 * x 1] := by
    intro x
    ext k
    fin_cases k <;>
      simp [gradF, empMean, interp2DG, Fin.sum_univ_two] <;> ring
  have hgn : ∀ x : EuclideanSpace ℝ (Fin 2), ‖gradF x‖ ^ 2 = (x 0) ^ 2 + 16 * (x 1) ^ 2 := by
    intro x
    rw [hmean x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, mul_pow, sq_abs]
    norm_num
  have hvar : ∀ x : EuclideanSpace ℝ (Fin 2),
      empVar (fun i => interp2DG i x) = 4 * (x 0) ^ 2 + 4 * (x 1) ^ 2 := by
    intro x
    have hm : empMean (fun i => interp2DG i x) = gradF x := rfl
    unfold empVar
    rw [hm, hmean x, Fin.sum_univ_two]
    simp only [interp2DG, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    norm_num
    ring
  have hs : IsLSmooth 4 interp2DF gradF := by
    intro x y
    rw [hmean x, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq]
    simp only [interp2DF, dotProduct, Fin.sum_univ_two, PiLp.sub_apply, star_trivial,
      Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [sq_nonneg (y 0 - x 0)]
  have hpl : IsMuPL 1 0 interp2DF gradF := by
    refine ⟨fun x => by unfold interp2DF; positivity, fun x => ?_⟩
    rw [hgn x]; unfold interp2DF; nlinarith [sq_nonneg (x 1)]
  have hsgc : ∀ x, empVar (fun i => interp2DG i x) ≤ 4 * ‖gradF x‖ ^ 2 := by
    intro x; rw [hvar x, hgn x]; nlinarith [sq_nonneg (x 1)]
  have hnsr_fast : empVar (fun i => interp2DG i xFast) / ‖gradF xFast‖ ^ 2 = 1 / 4 := by
    rw [hvar, hgn]; norm_num [xFast]
  have hnsr_slow : empVar (fun i => interp2DG i xSlow) / ‖gradF xSlow‖ ^ 2 = 4 := by
    rw [hvar, hgn]; norm_num [xSlow]
  have hflip1 : evalFactorWO 2 1 (5 / 4) < evalFactorWO 2 2 (5 / 4) :=
    (nonquad_wo_eval_dichotomy (n := 2) le_rfl (5 / 4)).2.2.1 (by norm_num) 2 le_rfl le_rfl
  have hflip2 : evalFactorWO 2 2 5 < evalFactorWO 2 1 5 :=
    (nonquad_wo_eval_dichotomy (n := 2) le_rfl 5).2.2.2.2 (by norm_num) 1 le_rfl (by omega)
  have hfast_step : unifExpectWR (B := 1) (fun idx =>
      interp2DF (mbStepWR interp2DG (1 / 4) xFast idx)) - interp2DF xFast = -15 / 8 := by
    have heq : ∑ idx : Fin 1 → Fin 2, interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xFast idx) =
        interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xFast (fun _ : Fin 1 => 0)) +
          interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xFast (fun _ : Fin 1 => 1)) := by
      have := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun idx : Fin 1 → Fin 2 => interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xFast idx))
        (fun a : Fin 2 => interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xFast (fun _ : Fin 1 => a)))
        (fun idx => by congr 1; ext j; fin_cases j; rfl)
      rw [this, Fin.sum_univ_two]
    unfold unifExpectWR
    rw [heq]
    norm_num [interp2DF, mbStepWR, batchAvgWR, interp2DG, xFast]
  have hslow_wr : unifExpectWR (B := 1) (fun idx =>
      interp2DF (mbStepWR interp2DG (1 / 4) xSlow idx)) - interp2DF xSlow = 9 / 32 := by
    have heq : ∑ idx : Fin 1 → Fin 2, interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xSlow idx) =
        interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xSlow (fun _ : Fin 1 => 0)) +
          interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xSlow (fun _ : Fin 1 => 1)) := by
      have := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        (fun idx : Fin 1 → Fin 2 => interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xSlow idx))
        (fun a : Fin 2 => interp2DF (mbStepWR (B := 1) interp2DG (1 / 4) xSlow (fun _ : Fin 1 => a)))
        (fun idx => by congr 1; ext j; fin_cases j; rfl)
      rw [this, Fin.sum_univ_two]
    unfold unifExpectWR
    rw [heq]
    norm_num [interp2DF, mbStepWR, batchAvgWR, interp2DG, xSlow]
  have hslow_wo : unifExpectWO (B := 2) (fun S =>
      interp2DF (mbStepWO (B := 2) interp2DG (1 / 4) xSlow S)) - interp2DF xSlow = -7 / 32 := by
    have hpc : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by
      ext S; simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
      exact ⟨fun h => eq_univ_of_card S (by simpa using h), fun h => by subst h; simp⟩
    unfold unifExpectWO
    rw [hpc, sum_singleton]
    norm_num [interp2DF, mbStepWO, batchAvgWO, interp2DG, xSlow, Fin.sum_univ_two]
  exact ⟨hs, hpl, hsgc, hnsr_fast, hnsr_slow, hflip1, hflip2, hfast_step, hslow_wr, hslow_wo⟩

/-- Dedicated witness summarizing FPC variance drop (`n = 4, B = 2: 1/3 < 1/2`),
Phase-II `B_crit(ε)` `100×+` explosion (`μ = 1, σ² = 1, ρ = 2`), and non-convex PL separation. -/
theorem o49_nonquad_critical_batch_witness :
    sampleCoeffWO 4 2 = 1 / 3 ∧
    sampleCoeffWO 4 2 < sampleCoeffWR 2 ∧
    ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1) = 99) ∧
    ((1 : ℝ) / (1 * (1 / 10000)) - (2 - 1) = 9999) ∧
    (100 * ((1 : ℝ) / (1 * (1 / 100)) - (2 - 1)) < (1 : ℝ) / (1 * (1 / 10000)) - (2 - 1)) ∧
    deriv (deriv nonconvexPLObj) (Real.pi / 2) < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, nonconvexPLObj_strictly_nonconvex.2⟩
  · unfold sampleCoeffWO; norm_num
  · exact sampleCoeffWO_lt_WR (by omega) (by omega) (by omega)
  · norm_num
  · norm_num
  · norm_num

end Witnesses

end TheoryLab.NNSubRiemannian.O49NonQuadCritBatch
