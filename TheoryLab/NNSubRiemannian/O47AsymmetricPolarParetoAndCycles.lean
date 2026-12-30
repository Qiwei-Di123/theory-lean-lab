import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O44NonAlignedAndMomentumMuon
import TheoryLab.NNSubRiemannian.O45AsymmetricPolarAndShapedWD

/-!
# O47 (`O-1` | `O02 × O05 × O15 × O41 × O44 × O45`):
# Non-Aligned `(a, b)` Asymmetric Polar Dynamics, Hidden Lyapunov No-Limit-Cycle Theorem,
# Pareto Frontier `(1/2, b)` vs. `(b, b)` & Fixed-Step Cycle Dichotomy

Motivated by `P01` (`arXiv:2612.47176v1`, *Toner*), this module generalizes `O45`'s `1×2`
three-line phase diagram and `O44`'s non-aligned `2×2` analysis to **arbitrary `m × n`
non-commuting error matrices `R` on `L(R) = ½ ‖R C^{1/2}‖_F²` (`G = R C`)** under
`D_{a,b}(G) = polar(G C^{-a}) C^{-b}`:

1. **Exact Metric-Coordinate Reduction & Sum-Invariance**
   (`asymPolar_metric_coord_reduction`, `asymPolar_sum_invariance`,
   `asymPolar_equilibration_line_isotropic_muon`):
   Under `R̃_t := R_t C^b`, the arbitrary non-commuting update
   `R_{t+1} = R_t - η polar(R_t C^{1-a}) C^{-b}` reduces identically to
   `R̃_{t+1} = R̃_t - η polar(R̃_t C^{1-(a+b)})`, depending **only on `a + b`**.
   In particular, every point on the equilibration line `a + b = 1` (even non-monotone `a ≠ b`!)
   executes exact isotropic Muon in `R̃`-coordinates, and on `2×2` matrices inherits `O44`'s
   exact `SO(2)` polar formula `mat2_polar_of_det_pos` with zero `κ` dependence.

2. **Hidden Global Lyapunov Function & Continuous-Time No-Limit-Cycle Theorem**
   (`asymPolar_lyapunov_one_step`, `asymPolar_lyapunov_and_loss_hasDerivAt`,
   `asymPolar_continuous_no_limit_cycle`):
   Even though `O45` proves `D_{a,b}` is **non-monotone with negative `det J_sym`** whenever
   `a ≠ b`, the flow `Ṙ = -D_{a,b}(R C)` admits the exact strict Lyapunov function
   `V_{a,b}(R) := ½ ‖R C^{(1+b-a)/2}‖_F²` with:
   - Exact discrete step identity:
     `V_{a,b}(R - η P C^{-b}) - V_{a,b}(R) = -η tr(S) + (η²/2) ⟨P, P C^{1-(a+b)}⟩_F`;
   - Exact continuous dissipation `V̇_{a,b} = -tr(S) < 0` and `L̇ = -⟨R C, P C^{-b}⟩_F < 0`
     (reusing `O45.asymmetric_polar_universal_descent`) whenever `R ≠ 0`;
   - **No-Limit-Cycle Theorem**: any differentiable periodic trajectory `R(t₀ + T) = R(t₀)`
     (`T > 0`) of `Ṙ = -D_{a,b}(R C)` satisfies `R(t) = 0` for all `t ∈ [t₀, t₀ + T]`!

3. **Global Non-Aligned Linear Convergence, `O(η²)` Absorbing Ball & Period-2 Cycles**
   (`asymPolar_nonaligned_global_exp_conv`, `asymPolar_fixed_step_absorbing_ball`,
   `asymPolar_exact_period2_cycle`):
   - For all `m, n ≥ 1`, `(a, b) ∈ ℝ²`, SPD `C` with `κ = c_hi / c_lo`, and non-commuting `R₀`,
     geometric-decay `D_{a,b}` achieves
     `V_{a,b}(R_t) ≤ (1 - 1 / (4 r_min κ^{|1-(a+b)|}))^t V_{a,b}(R₀)` and
     `L(R_t) ≤ κ^{|a-b|} (1 - 1 / (4 r_min κ^{|1-(a+b)|}))^t L(R₀)`.
   - Every fixed-step orbit (`η > 0`) hits the compact `O(η²)` absorbing sublevel set
     `V_{a,b} ≤ (η² r_min / 2) (r_min w_max² / w_min + w_max)` in finite time and remains there
     forever (no non-trivial limit cycles outside `O(η²)`).
   - Inside that ball, exact period-2 cycles `R_t = (-1)^t (η/2) c_i^{-b} u q_iᵀ` exist for all
     `(a, b) ∈ ℝ²`, all `η > 0`, and every eigenmode `q_i` of `C`.

4. **Pareto Frontier: Noise-Whitening Line `(1/2, b)` vs. Monotone Finsler Line `(b, b)`**
   (`asymPolar_pareto_frontier_and_cap`):
   Under `κ > 1`, `0 ≤ b < 1/2`, and shaped-WD cap `ηλ κ^{2b} < 2 ↔ b < log(2/(ηλ))/(2 log κ)`:
   - `(1/2, b)` strictly dominates `(b, b)` in conditioning (`κ^{1/2-b} < κ^{1-2b}`, exact square
     root!) and pre-polar noise whitening (`1 < κ^{1-2b}`), sharing the exact same WD cap `ηλ κ^{2b}`
     and outer tail amplification `κ^b`;
   - `(b, b)` avoids `(1/2, b)`'s two exact costs: `κ^{1-2b}`× smaller linearized tail parameter
     noise variance (`κ^{4b-1}` vs `κ^{2b}`) and zero curl overshoot prefactor (`1` vs `κ^{1/2-b}`);
   - Explicit finite crossover time: `(1/2, b)` beats `(b, b)`'s exponential upper bound for all
     `t > (1/2 - b) log κ / (α₁ - α₂)` (and `t > 8 r_min κ^{1/2-b} (1/2 - b) log κ` when
     `κ^{1/2-b} ≥ 2`).

5. **Concrete Separation & Curl-Overshoot Witness** (`o47_asymmetric_pareto_and_cycle_witness`):
   - Exact rational curl-induced loss overshoot on `1×2`, `C = diag(16, 1)`, `(a, b) = (1/2, 0)`,
     `x = (3/4, 4)`, `η = 4`: `ΔV_{1/2,0} = -84/25 < 0` while `ΔL = +48/5 > 0`, contrasted with
     monotone `(1/2, 1/2)` giving `ΔL = -12 < 0`!
   - Non-commuting `2×2` equilibration-line `(1, 0)` witness + exact period-2 cycle + `κ = 16, b = 1/8`
     Pareto witness.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.O44Muon
open TheoryLab.NNSubRiemannian.O45AsymmetricPolar

namespace TheoryLab.NNSubRiemannian.O47AsymPolarPareto

/-! ### Local Spectral & Frobenius Helpers -/

private lemma orthDiag_transpose' {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    (orthDiag Q d)ᵀ = orthDiag Q d := by
  simp [orthDiag, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma orthDiag_mul' {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) (d₁ d₂ : Fin n → ℝ) :
    orthDiag Q d₁ * orthDiag Q d₂ = orthDiag Q (fun i => d₁ i * d₂ i) := by
  unfold orthDiag
  calc Q * Matrix.diagonal d₁ * Qᵀ * (Q * Matrix.diagonal d₂ * Qᵀ)
      = Q * Matrix.diagonal d₁ * (Qᵀ * Q) * Matrix.diagonal d₂ * Qᵀ := by
          simp only [Matrix.mul_assoc]
    _ = Q * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Qᵀ := by
          rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i => d₁ i * d₂ i) * Qᵀ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma orthDiag_rpow_mul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ2 : Qᵀ * Q = 1) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p q : ℝ) :
    orthDiag Q (fun i => c i ^ p) * orthDiag Q (fun i => c i ^ q) =
      orthDiag Q (fun i => c i ^ (p + q)) := by
  rw [orthDiag_mul' hQ2]
  congr 1; funext i
  exact (Real.rpow_add (hc i) p q).symm

private lemma orthDiag_rpow_zero {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (c : Fin n → ℝ) :
    orthDiag Q (fun i => c i ^ (0 : ℝ)) = 1 := by
  simp [orthDiag, hQ1]

private lemma orthDiag_rpow_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) :
    orthDiag Q (fun i => c i ^ (1 : ℝ)) = orthDiag Q c := by
  simp [orthDiag]

private lemma orthDiag_mul_inv_rpow {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p : ℝ) :
    orthDiag Q (fun i => c i ^ p) * orthDiag Q (fun i => c i ^ (-p)) = 1 := by
  rw [orthDiag_rpow_mul hQ2 hc p (-p), add_neg_cancel, orthDiag_rpow_zero hQ1]

private lemma frobInner_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma frobInner_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner A B = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  unfold frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private lemma frobInner_mul_right_orthDiag {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) :
    frobInner A (B * orthDiag Q d) = frobInner (A * orthDiag Q d) B := by
  unfold frobInner
  have hT : (orthDiag Q d)ᵀ = orthDiag Q d := orthDiag_transpose' Q d
  calc Matrix.trace (Aᵀ * (B * orthDiag Q d))
      = Matrix.trace ((Aᵀ * B) * orthDiag Q d) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (orthDiag Q d * (Aᵀ * B)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((A * orthDiag Q d)ᵀ * B) := by
          rw [Matrix.transpose_mul, hT]; simp only [Matrix.mul_assoc]

private lemma frobInner_mul_orth_right {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobInner (A * Q) (B * Q) = frobInner A B := by
  unfold frobInner
  calc Matrix.trace ((A * Q)ᵀ * (B * Q))
      = Matrix.trace ((Qᵀ * (Aᵀ * B)) * Q) := by
          rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Q * (Qᵀ * (Aᵀ * B))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Q * Qᵀ) * (Aᵀ * B)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * B) := by rw [hQ1, Matrix.one_mul]

private lemma frobInner_mul_orthDiag_eq_sum {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    frobInner A (A * orthDiag Q d) = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 * d j := by
  have h1 : frobInner A (A * orthDiag Q d) = frobInner (A * Q) ((A * Q) * Matrix.diagonal d) := by
    rw [← frobInner_mul_orth_right hQ1 A (A * orthDiag Q d)]
    congr 1
    calc A * orthDiag Q d * Q
        = A * (Q * Matrix.diagonal d) * (Qᵀ * Q) := by
            unfold orthDiag; simp only [Matrix.mul_assoc]
      _ = A * Q * Matrix.diagonal d := by
            have hQ2 : Qᵀ * Q = 1 := Matrix.mul_eq_one_comm.mp hQ1
            rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, frobInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_diagonal, sq, mul_assoc]

private lemma frobNormSq_mul_orthDiag_eq_sum {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) :
    frobNormSq (A * orthDiag Q d) = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 * d j ^ 2 := by
  unfold frobNormSq
  rw [frobInner_mul_right_orthDiag, Matrix.mul_assoc, orthDiag_mul' hQ2,
    show (fun i => d i * d i) = (fun i => d i ^ 2) from funext fun i => (sq (d i)).symm,
    frobInner_comm]
  exact frobInner_mul_orthDiag_eq_sum hQ1 A (fun i => d i ^ 2)

private lemma frobInner_orthDiag_bounds {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ) {lo hi : ℝ}
    (hlo : ∀ j, lo ≤ d j) (hhi : ∀ j, d j ≤ hi) :
    lo * frobNormSq A ≤ frobInner A (A * orthDiag Q d) ∧
    frobInner A (A * orthDiag Q d) ≤ hi * frobNormSq A := by
  have hAQ : frobNormSq A = ∑ i : Fin m, ∑ j : Fin n, (A * Q) i j ^ 2 := by
    have := frobInner_mul_orth_right hQ1 A A
    rw [← frobNormSq_eq_sum (A * Q)]
    exact this.symm
  rw [frobInner_mul_orthDiag_eq_sum hQ1 A d, hAQ, Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((A * Q) i j), hlo j]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg ((A * Q) i j), hhi j]

private lemma frobNormSq_mul_orthDiag_bounds {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (d : Fin n → ℝ)
    {lo hi : ℝ} (hlo : ∀ j, lo ≤ d j ^ 2) (hhi : ∀ j, d j ^ 2 ≤ hi) :
    lo * frobNormSq A ≤ frobNormSq (A * orthDiag Q d) ∧
    frobNormSq (A * orthDiag Q d) ≤ hi * frobNormSq A := by
  have h := frobInner_orthDiag_bounds hQ1 A (fun j => d j ^ 2) hlo hhi
  have heq : frobNormSq (A * orthDiag Q d) = frobInner A (A * orthDiag Q (fun j => d j ^ 2)) := by
    rw [frobNormSq_mul_orthDiag_eq_sum hQ1 hQ2 A d,
      frobInner_mul_orthDiag_eq_sum hQ1 A (fun j => d j ^ 2)]
  rwa [← heq] at h

private lemma frobNormSq_mul_orthDiag_ge_mul_inner {m n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    {wlo : ℝ} (hwlo : 0 ≤ wlo) (hw : ∀ j, wlo ≤ w j) :
    wlo * frobInner A (A * orthDiag Q w) ≤ frobNormSq (A * orthDiag Q w) := by
  rw [frobInner_mul_orthDiag_eq_sum hQ1 A w, frobNormSq_mul_orthDiag_eq_sum hQ1 hQ2 A w,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    have hj := hw j
    have hnn : 0 ≤ (A * Q) i j ^ 2 * w j := mul_nonneg (sq_nonneg _) (hwlo.trans hj)
    have : wlo * ((A * Q) i j ^ 2 * w j) ≤ w j * ((A * Q) i j ^ 2 * w j) :=
      mul_le_mul_of_nonneg_right hj hnn
    linarith

private lemma rpow_bounds_any_exp {lo hi x p : ℝ} (hlo : 0 < lo) (hx_lo : lo ≤ x) (hx_hi : x ≤ hi) :
    min (lo ^ p) (hi ^ p) ≤ x ^ p ∧
    x ^ p ≤ max (lo ^ p) (hi ^ p) ∧
    0 < min (lo ^ p) (hi ^ p) ∧
    max (lo ^ p) (hi ^ p) / min (lo ^ p) (hi ^ p) = (hi / lo) ^ |p| := by
  have hhi : 0 < hi := hlo.trans_le (hx_lo.trans hx_hi)
  have hx : 0 < x := hlo.trans_le hx_lo
  by_cases hp : 0 ≤ p
  · have h1 : lo ^ p ≤ x ^ p := Real.rpow_le_rpow hlo.le hx_lo hp
    have h2 : x ^ p ≤ hi ^ p := Real.rpow_le_rpow hx.le hx_hi hp
    have h12 : lo ^ p ≤ hi ^ p := h1.trans h2
    rw [min_eq_left h12, max_eq_right h12, abs_of_nonneg hp]
    exact ⟨h1, h2, Real.rpow_pos_of_pos hlo p, (Real.div_rpow hhi.le hlo.le p).symm⟩
  · push_neg at hp
    have h1 : hi ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos hx hx_hi hp.le
    have h2 : x ^ p ≤ lo ^ p := Real.rpow_le_rpow_of_nonpos hlo hx_lo hp.le
    have h12 : hi ^ p ≤ lo ^ p := h1.trans h2
    rw [min_eq_right h12, max_eq_left h12, abs_of_neg hp]
    refine ⟨h1, h2, Real.rpow_pos_of_pos hhi p, ?_⟩
    rw [Real.div_rpow hhi.le hlo.le (-p), Real.rpow_neg hhi.le, Real.rpow_neg hlo.le]
    field_simp [(Real.rpow_pos_of_pos hhi p).ne', (Real.rpow_pos_of_pos hlo p).ne']

/-! ### 1. Exact Metric-Coordinate Reduction & Sum-Invariance -/

/-- Quadratic loss `L(R) = ½ ‖R C^{1/2}‖_F²` (`∇L(R) = R C`). -/
noncomputable def trueLoss {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (R * orthDiag Q (fun i => c i ^ ((1 : ℝ) / 2)))

/-- Hidden exact Lyapunov function `V_{a,b}(R) = ½ ‖R C^{(1 + b - a)/2}‖_F²`.
Equals `trueLoss` iff `a = b`, and strictly decreases along `Ṙ = -D_{a,b}(R C)` for ALL `(a, b) ∈ ℝ²`! -/
noncomputable def asymLyap {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (a b : ℝ) (R : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobNormSq (R * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2)))

/-- **O47 Theorem 1a (`asymPolar_metric_coord_reduction`)**:
For arbitrary `m, n : ℕ`, arbitrary non-commuting `R`, any `Q ∈ O(n)`, `c_i > 0`, and any `(a, b, η) ∈ ℝ³`,
under `R̃ := R C^b` the step `R' = R - η P C^{-b}` with `IsRectPolar (R C^{1-a}) P S` transforms
EXACTLY into `R̃' = R̃ - η P` with `IsRectPolar (R̃ C^{1-(a+b)}) P S`! -/
theorem asymPolar_metric_coord_reduction {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    let Rtilde := R * orthDiag Q (fun i => c i ^ b)
    let R' := R - η • (P * orthDiag Q (fun i => c i ^ (-b)))
    R' * orthDiag Q (fun i => c i ^ b) = Rtilde - η • P ∧
    IsRectPolar (Rtilde * orthDiag Q (fun i => c i ^ (1 - (a + b)))) P S := by
  intro Rtilde R'
  constructor
  · dsimp only [R', Rtilde]
    have hinv_b : orthDiag Q (fun i => c i ^ (-b)) * orthDiag Q (fun i => c i ^ b) = 1 := by
      simpa [neg_neg] using orthDiag_mul_inv_rpow hQ1 hQ2 hc (-b)
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hinv_b, Matrix.mul_one]
  · have heq : Rtilde * orthDiag Q (fun i => c i ^ (1 - (a + b))) =
        R * orthDiag Q (fun i => c i ^ (1 - a)) := by
      dsimp only [Rtilde]
      rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b (1 - (a + b))]
      congr 2; funext i; congr 1; ring
    rwa [heq]

/-- **O47 Theorem 1b (`asymPolar_sum_invariance`)**:
For arbitrary `m, n : ℕ` and arbitrary non-commuting initial errors, ANY two pairs `(a₁, b₁)` and
`(a₂, b₂)` with equal sum `a₁ + b₁ = a₂ + b₂` produce IDENTICAL trajectories in metric coordinates:
if `R₂ 0 = R₁ 0 * C^{b₁ - b₂}` and both sequences share the same polar step factors `P t`, then
`R₂ t = R₁ t * C^{b₁ - b₂}` (and `R₁ t C^{b₁} = R₂ t C^{b₂}`) for ALL `t : ℕ`! -/
theorem asymPolar_sum_invariance {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R₁ R₂ P : ℕ → Matrix (Fin m) (Fin n) ℝ)
    (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a₁ b₁ a₂ b₂ η : ℝ} (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hsum : a₁ + b₁ = a₂ + b₂)
    (hinit : R₂ 0 = R₁ 0 * orthDiag Q (fun i => c i ^ (b₁ - b₂)))
    (hpol₁ : ∀ t, IsRectPolar (R₁ t * orthDiag Q (fun i => c i ^ (1 - a₁))) (P t) (S t))
    (hstep₁ : ∀ t, R₁ (t + 1) = R₁ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₁))))
    (hstep₂ : ∀ t, R₂ (t + 1) = R₂ t - η • (P t * orthDiag Q (fun i => c i ^ (-b₂)))) :
    ∀ t : ℕ,
      R₂ t = R₁ t * orthDiag Q (fun i => c i ^ (b₁ - b₂)) ∧
      R₁ t * orthDiag Q (fun i => c i ^ b₁) = R₂ t * orthDiag Q (fun i => c i ^ b₂) ∧
      IsRectPolar (R₂ t * orthDiag Q (fun i => c i ^ (1 - a₂))) (P t) (S t) := by
  intro t
  have hmain : ∀ k : ℕ, R₂ k = R₁ k * orthDiag Q (fun i => c i ^ (b₁ - b₂)) := by
    intro k
    induction k with
    | zero => exact hinit
    | succ k ih =>
        rw [hstep₂ k, hstep₁ k, ih, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc,
          orthDiag_rpow_mul hQ2 hc (-b₁) (b₁ - b₂)]
        have hexp : (fun i => c i ^ (-b₁ + (b₁ - b₂))) = (fun i => c i ^ (-b₂)) :=
          funext fun i => by congr 1; ring
        rw [hexp]
  have hk := hmain t
  refine ⟨hk, ?_, ?_⟩
  · rw [hk, Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc (b₁ - b₂) b₂]
    congr 2; funext i; congr 1; ring
  · have harg : R₂ t * orthDiag Q (fun i => c i ^ (1 - a₂)) =
        R₁ t * orthDiag Q (fun i => c i ^ (1 - a₁)) := by
      rw [hk, Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc (b₁ - b₂) (1 - a₂)]
      congr 2; funext i; congr 1; linarith
    rw [harg]
    exact hpol₁ t

/-- **O47 Theorem 1c (`asymPolar_equilibration_line_isotropic_muon`)**:
Along the entire equilibration line `a + b = 1` (including non-monotone pairs `a ≠ b`!),
`R̃_t = R_t C^b` obeys **exact isotropic Muon** `R̃_{t+1} = R̃_t - η P_t` (`IsRectPolar R̃_t P_t S_t`),
independent of `c` and `κ`! Moreover, for `2×2` matrices with `det R̃_t > 0`, `P_t` is the exact
`SO(2)` rotation factor `rotPart R̃_t / rPlus R̃_t` from `O44.mat2_polar_of_det_pos`. -/
theorem asymPolar_equilibration_line_isotropic_muon {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hline : a + b = 1)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let Rtilde := fun t => R t * orthDiag Q (fun i => c i ^ b)
    (∀ t, Rtilde (t + 1) = Rtilde t - η • P t ∧ IsRectPolar (Rtilde t) (P t) (S t)) := by
  intro Rtilde t
  have hred := asymPolar_metric_coord_reduction Q c (R t) (P t) (S t) (a := a) (b := b) (η := η)
    hQ1 hQ2 hc (hpol t)
  refine ⟨?_, ?_⟩
  · simpa [Rtilde, hstep t] using hred.1
  · have h0 : 1 - (a + b) = 0 := by linarith
    have h1 : orthDiag Q (fun i => c i ^ (0 : ℝ)) = 1 := orthDiag_rpow_zero hQ1 c
    have hr := hred.2
    rw [h0, h1, Matrix.mul_one] at hr
    exact hr

/-! ### 2. Hidden Exact Lyapunov Function & Continuous-Time No-Limit-Cycle Theorem -/

/-- **O47 Theorem 2a (`asymPolar_lyapunov_one_step`)**:
Exact discrete one-step identity for `asymLyap` for ALL `m, n`, ALL `(a, b) ∈ ℝ²`, ALL
non-commuting `R`, and ALL `η ∈ ℝ`:
`V_{a,b}(R - η P C^{-b}) - V_{a,b}(R) = -η tr(S) + (η² / 2) ⟨P, P C^{1 - (a+b)}⟩_F`. -/
theorem asymPolar_lyapunov_one_step {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hpol : IsRectPolar (R * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    asymLyap Q c a b (R - η • (P * orthDiag Q (fun i => c i ^ (-b)))) -
      asymLyap Q c a b R =
    -η * Matrix.trace S +
      (η ^ 2 / 2) * frobInner P (P * orthDiag Q (fun i => c i ^ (1 - (a + b)))) := by
  set Rtilde := R * orthDiag Q (fun i => c i ^ b)
  set Whalf := orthDiag Q (fun i => c i ^ ((1 - (a + b)) / 2))
  set W := orthDiag Q (fun i => c i ^ (1 - (a + b)))
  have hred := asymPolar_metric_coord_reduction Q c R P S (a := a) (b := b) (η := η)
    hQ1 hQ2 hc hpol
  have hV_eq : ∀ X : Matrix (Fin m) (Fin n) ℝ,
      asymLyap Q c a b X = (1 / 2 : ℝ) * frobNormSq ((X * orthDiag Q (fun i => c i ^ b)) * Whalf) := by
    intro X
    unfold asymLyap
    rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b ((1 - (a + b)) / 2)]
    congr 4; funext i; congr 1; ring
  have hWhalf_sq : Whalf * Whalf = W := by
    dsimp only [Whalf, W]
    rw [orthDiag_rpow_mul hQ2 hc]
    congr 1; funext i; congr 1; ring
  rw [hV_eq, hV_eq, hred.1]
  have hexp : frobNormSq ((Rtilde - η • P) * Whalf) =
      frobNormSq (Rtilde * Whalf) - 2 * η * frobInner (Rtilde * Whalf) (P * Whalf) +
      η ^ 2 * frobNormSq (P * Whalf) := by
    rw [Matrix.sub_mul, Matrix.smul_mul]
    set A := Rtilde * Whalf
    set B := P * Whalf
    unfold frobNormSq
    rw [frobInner_sub_left, frobInner_smul_left,
      frobInner_comm A (A - η • B), frobInner_sub_left, frobInner_smul_left,
      frobInner_comm B (A - η • B), frobInner_sub_left, frobInner_smul_left,
      frobInner_comm B A]
    ring
  have hcross : frobInner (Rtilde * Whalf) (P * Whalf) = Matrix.trace S := by
    rw [frobInner_mul_right_orthDiag (Rtilde * Whalf) P Q _, Matrix.mul_assoc, hWhalf_sq]
    exact (rect_polar_vonNeumann_duality hred.2).1
  have hquad : frobNormSq (P * Whalf) = frobInner P (P * W) := by
    unfold frobNormSq
    rw [frobInner_mul_right_orthDiag (P * Whalf) P Q _, Matrix.mul_assoc, hWhalf_sq, frobInner_comm]
  rw [hexp, hcross, hquad]
  ring

/-- **O47 Theorem 2b (`asymPolar_lyapunov_and_loss_hasDerivAt`)**:
Along any differentiable curve `R(t)` solving `Ṙ(t) = -P(t) C^{-b}` (`IsRectPolar (R(t) C^{1-a}) P(t) S(t)`):
1. `d/dt V_{a,b}(R(t)) = -tr(S(t))` (strictly `< 0` whenever `R(t) ≠ 0`!);
2. `d/dt L(R(t)) = -⟨R(t) C, P(t) C^{-b}⟩_F` (strictly `< 0` whenever `R(t) ≠ 0`, by
   `O45.asymmetric_polar_universal_descent`!). -/
theorem asymPolar_lyapunov_and_loss_hasDerivAt {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R : ℝ → Matrix (Fin m) (Fin n) ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    {a b t : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i)
    (hderiv : ∀ i j, HasDerivAt (fun s => R s i j) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) P S) :
    HasDerivAt (fun s => asymLyap Q c a b (R s)) (-(Matrix.trace S)) t ∧
    HasDerivAt (fun s => trueLoss Q c (R s))
      (-(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b))))) t ∧
    (R t ≠ 0 → -(Matrix.trace S) < 0 ∧
      -(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b)))) < 0) := by
  -- Helper: derivative of `s ↦ ½ ‖R(s) * M‖_F²` equals `⟨R(t) * M, R' * M⟩_F`
  have hquad_deriv : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      HasDerivAt (fun s => (1 / 2 : ℝ) * frobNormSq (R s * M))
        (frobInner (R t * M) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) * M)) t := fun M => by
    have hentry : ∀ i j,
        HasDerivAt (fun s => (R s * M) i j)
          (((-(P * orthDiag Q (fun k => c k ^ (-b)))) * M) i j) t := fun i j => by
      simp only [Matrix.mul_apply]
      exact HasDerivAt.fun_sum fun k _ => (hderiv i k).mul_const (M k j)
    have hsq : ∀ i j,
        HasDerivAt (fun s => ((R s * M) i j) ^ 2)
          (2 * (R t * M) i j * ((-(P * orthDiag Q (fun k => c k ^ (-b)))) * M) i j) t := fun i j => by
      simpa [mul_assoc] using (hentry i j).pow 2
    have hsum : HasDerivAt (fun s => ∑ i : Fin m, ∑ j : Fin n, ((R s * M) i j) ^ 2)
        (∑ i : Fin m, ∑ j : Fin n,
          2 * (R t * M) i j * ((-(P * orthDiag Q (fun k => c k ^ (-b)))) * M) i j) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hsq i j
    have hhalf := hsum.const_mul (1 / 2 : ℝ)
    convert hhalf using 1
    · funext s; rw [frobNormSq_eq_sum]
    · rw [frobInner_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
  set Wl := orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))
  set Wh := orthDiag Q (fun i => c i ^ ((1 : ℝ) / 2))
  have hneg_in : ∀ (X Y : Matrix (Fin m) (Fin n) ℝ), frobInner X (-Y) = -frobInner X Y := fun X Y => by
    unfold frobInner; rw [Matrix.mul_neg, Matrix.trace_neg]
  have hdV_raw := hquad_deriv Wl
  have hdV_val : frobInner (R t * Wl) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) * Wl) =
      -(Matrix.trace S) := by
    rw [Matrix.neg_mul, hneg_in]
    apply congrArg Neg.neg
    rw [frobInner_mul_right_orthDiag (R t * Wl) (P * orthDiag Q (fun k => c k ^ (-b))) Q
        (fun i => c i ^ ((1 + b - a) / 2)),
      Matrix.mul_assoc (R t) Wl Wl, orthDiag_rpow_mul hQ2 hc,
      frobInner_mul_right_orthDiag _ P Q (fun k => c k ^ (-b)),
      Matrix.mul_assoc (R t), orthDiag_rpow_mul hQ2 hc]
    have hexp : ((1 + b - a) / 2 + (1 + b - a) / 2) + -b = 1 - a := by ring
    rw [hexp]
    exact (rect_polar_vonNeumann_duality hpol).1
  have hdL_raw := hquad_deriv Wh
  have hdL_val : frobInner (R t * Wh) ((-(P * orthDiag Q (fun k => c k ^ (-b)))) * Wh) =
      -(frobInner (R t * orthDiag Q c) (P * orthDiag Q (fun i => c i ^ (-b)))) := by
    rw [Matrix.neg_mul, hneg_in]
    apply congrArg Neg.neg
    rw [frobInner_mul_right_orthDiag (R t * Wh) (P * orthDiag Q (fun k => c k ^ (-b))) Q
        (fun i => c i ^ ((1 : ℝ) / 2)),
      Matrix.mul_assoc (R t) Wh Wh, orthDiag_rpow_mul hQ2 hc]
    have h1 : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1 := by ring
    rw [h1, orthDiag_rpow_one]
  refine ⟨by rw [← hdV_val]; exact hdV_raw,
    by rw [← hdL_val]; exact hdL_raw, ?_⟩
  intro hRne
  have hdesc := asymmetric_polar_universal_descent (R t * orthDiag Q c) P Q S
    (fun i => c i ^ (-a)) (fun i => c i ^ (-b)) hQ1 hQ2
    (fun i => Real.rpow_pos_of_pos (hc i) (-a))
    (fun i => Real.rpow_pos_of_pos (hc i) (-b))
    (by
      have heq : R t * orthDiag Q c * orthDiag Q (fun i => c i ^ (-a)) =
          R t * orthDiag Q (fun i => c i ^ (1 - a)) := by
        rw [Matrix.mul_assoc, ← orthDiag_rpow_one Q c, orthDiag_rpow_mul hQ2 hc]
        have hexp : (fun i => c i ^ ((1 : ℝ) + -a)) = (fun i => c i ^ (1 - a)) :=
          funext fun i => by simp only [sub_eq_add_neg]
        rw [hexp]
      rwa [heq])
  have hRC_ne : R t * orthDiag Q c ≠ 0 := by
    intro h0
    apply hRne
    calc R t = R t * 1 := (Matrix.mul_one _).symm
      _ = R t * (orthDiag Q (fun i => c i ^ (1 : ℝ)) * orthDiag Q (fun i => c i ^ (-1 : ℝ))) := by
            rw [orthDiag_mul_inv_rpow hQ1 hQ2 hc 1]
      _ = (R t * orthDiag Q c) * orthDiag Q (fun i => c i ^ (-1 : ℝ)) := by
            rw [orthDiag_rpow_one, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have hM_ne : R t * orthDiag Q (fun i => c i ^ (1 - a)) ≠ 0 := by
    intro h0
    apply hRne
    calc R t = R t * (orthDiag Q (fun i => c i ^ (1 - a)) * orthDiag Q (fun i => c i ^ (-(1 - a)))) := by
            rw [orthDiag_mul_inv_rpow hQ1 hQ2 hc (1 - a), Matrix.mul_one]
      _ = (R t * orthDiag Q (fun i => c i ^ (1 - a))) * orthDiag Q (fun i => c i ^ (-(1 - a))) := by
            rw [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.zero_mul]
  have htr_pos : 0 < Matrix.trace S := by
    by_contra hle
    push_neg at hle
    have hf0 : frobNormSq (R t * orthDiag Q (fun i => c i ^ (1 - a))) ≤ 0 := by
      have hsq := frobNormSq_le_nuclearNorm_sq hpol
      have htr0 : Matrix.trace S = 0 := le_antisymm hle (trace_nonneg_of_isRectPolar hpol)
      simpa [htr0] using hsq
    rw [frobNormSq_eq_sum] at hf0
    have hall0 : ∀ i j, (R t * orthDiag Q (fun k => c k ^ (1 - a))) i j = 0 := fun i j => by
      have hi : ∑ j' : Fin n, (R t * orthDiag Q (fun k => c k ^ (1 - a))) i j' ^ 2 ≤ 0 := by
        exact (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)
          (Finset.mem_univ i)).trans hf0
      have hij : (R t * orthDiag Q (fun k => c k ^ (1 - a))) i j ^ 2 ≤ 0 :=
        (Finset.single_le_sum (fun j' _ => sq_nonneg _) (Finset.mem_univ j)).trans hi
      nlinarith [sq_nonneg ((R t * orthDiag Q (fun k => c k ^ (1 - a))) i j)]
    exact hM_ne (by ext i j; exact hall0 i j)
  exact ⟨by linarith, by linarith [hdesc.2.2.2.2 hRC_ne]⟩

/-- **O47 Theorem 2c (`asymPolar_continuous_no_limit_cycle`)**:
Despite `O45`'s non-monotonicity curl (`det J_sym < 0` whenever `a ≠ b`), continuous-time
asymmetric polar flow `Ṙ = -D_{a,b}(R C)` admits **NO non-constant periodic orbits** on any
quadratic `L(R) = ½ ‖R C^{1/2}‖_F²` — for ALL `m, n`, ALL `(a, b) ∈ ℝ²`, and ALL SPD `C`! -/
theorem asymPolar_continuous_no_limit_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (R P : ℝ → Matrix (Fin m) (Fin n) ℝ) (S : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {a b t₀ T : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hT : 0 < T)
    (hderiv : ∀ t i j, HasDerivAt (fun s => R s i j) ((-(P t * orthDiag Q (fun k => c k ^ (-b)))) i j) t)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hper : R (t₀ + T) = R t₀) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), R t = 0 := by
  let φ : ℝ → ℝ := fun t => asymLyap Q c a b (R t)
  have hφ_deriv : ∀ t, HasDerivAt φ (-(Matrix.trace (S t))) t := fun t =>
    (asymPolar_lyapunov_and_loss_hasDerivAt Q c R (P t) (S t) hQ1 hQ2 hc (hderiv t) (hpol t)).1
  have hφ_anti : Antitone φ :=
    antitone_of_deriv_nonpos (fun t => (hφ_deriv t).differentiableAt) fun t => by
      rw [(hφ_deriv t).deriv]
      linarith [trace_nonneg_of_isRectPolar (hpol t)]
  have hφ_const : ∀ t ∈ Set.Icc t₀ (t₀ + T), φ t = φ t₀ := fun t ht =>
    le_antisymm (hφ_anti ht.1) (by
      have hp : φ (t₀ + T) = φ t₀ := by simp [φ, hper]
      rw [← hp]; exact hφ_anti ht.2)
  have hR_Ioo : ∀ t ∈ Set.Ioo t₀ (t₀ + T), R t = 0 := fun t ht => by
    have heq : φ =ᶠ[nhds t] fun _ => φ t₀ :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs => hφ_const s ⟨hs.1.le, hs.2.le⟩
    have hd0 : HasDerivAt φ 0 t := (hasDerivAt_const t (φ t₀)).congr_of_eventuallyEq heq
    have htr0 : Matrix.trace (S t) = 0 := by linarith [(hφ_deriv t).unique hd0]
    by_contra hne
    have hlt := (asymPolar_lyapunov_and_loss_hasDerivAt Q c R (P t) (S t) hQ1 hQ2 hc (hderiv t) (hpol t)).2.2 hne
    linarith
  intro t ht
  by_cases hmem : t ∈ Set.Ioo t₀ (t₀ + T)
  · exact hR_Ioo t hmem
  · -- Endpoint `t = t₀` or `t = t₀ + T`: deduce by continuity of each entry from `Ioo t₀ (t₀ + T)`
    have hzero_end : R t₀ = 0 := by
      ext i j
      have hcont : Continuous (fun s => R s i j) :=
        continuous_iff_continuousAt.mpr fun s => (hderiv s i j).continuousAt
      have hnhds : Filter.Tendsto (fun s => R s i j) (nhdsWithin t₀ (Set.Ioo t₀ (t₀ + T)))
          (nhds (R t₀ i j)) := hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hzero : Filter.Tendsto (fun s => R s i j) (nhdsWithin t₀ (Set.Ioo t₀ (t₀ + T)))
          (nhds (0 : ℝ)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [hR_Ioo s hs]
      haveI : (nhdsWithin t₀ (Set.Ioo t₀ (t₀ + T))).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith : t₀ ≠ t₀ + T)]; exact ⟨le_rfl, by linarith⟩)
      exact tendsto_nhds_unique hnhds hzero
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · exact hzero_end
    · have ht_eq : t = t₀ + T := by
        by_contra hne
        exact hmem ⟨hgt, lt_of_le_of_ne ht.2 hne⟩
      rw [ht_eq, hper, hzero_end]

/-! ### 3. Global Non-Aligned Convergence, Fixed-Step Absorbing Ball & Period-2 Cycles -/

/-- **O47 Theorem 3a (`asymPolar_nonaligned_global_exp_conv`)**:
For ALL `m, n ≥ 1`, ALL `(a, b) ∈ ℝ²`, ALL `Q ∈ O(n)`, ALL `0 < c_lo ≤ c_i ≤ c_hi` (`κ = c_hi / c_lo`),
and ANY non-commuting initial error `R₀`, the geometric-decay asymmetric polar iteration converges
globally at rate `1 - 1 / (4 r_min κ^{|1-(a+b)|})` in `V_{a,b}` and with overshoot factor `κ^{|a-b|}`
in the true quadratic loss `L(R)`:
- `V_{a,b}(R_t) ≤ (1 - α/4)^t V_{a,b}(R₀)`,
- `L(R_t) ≤ κ^{|a - b|} (1 - α/4)^t L(R₀)`! -/
theorem asymPolar_nonaligned_global_exp_conv {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t,
      let κ := c_hi / c_lo
      let rMin : ℝ := (min m n : ℝ)
      let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
      let q : ℝ := Real.sqrt (1 - α / 4)
      let w_min : ℝ := min (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let w_max : ℝ := max (c_lo ^ (1 - (a + b))) (c_hi ^ (1 - (a + b)))
      let η := (Real.sqrt (2 * w_min * asymLyap Q c a b (R 0)) / (2 * w_max * rMin)) * q ^ t
      R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let κ := c_hi / c_lo
    let rMin : ℝ := (min m n : ℝ)
    let α : ℝ := 1 / (rMin * κ ^ |1 - (a + b)|)
    ∀ t : ℕ,
      asymLyap Q c a b (R t) ≤ (1 - α / 4) ^ t * asymLyap Q c a b (R 0) ∧
      trueLoss Q c (R t) ≤ κ ^ |a - b| * (1 - α / 4) ^ t * trueLoss Q c (R 0) := by
  intro κ rMin α
  have hc : ∀ i, 0 < c i := fun i => hc_lo.trans_le (hlo i)
  have hc_hi : 0 < c_hi := hc_lo.trans_le ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩))
  have hκ_ge1 : 1 ≤ κ := (one_le_div hc_lo).mpr ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩))
  have hrMin_ge1 : (1 : ℝ) ≤ rMin := by
    dsimp only [rMin]; exact_mod_cast Nat.le_min.mpr ⟨hm, hn⟩
  have hrMin_pos : 0 < rMin := by linarith
  set p := 1 - (a + b)
  set w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
  set w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
  have hw_b : ∀ i, w_min ≤ c i ^ p ∧ c i ^ p ≤ w_max := fun i =>
    let h := rpow_bounds_any_exp hc_lo (hlo i) (hhi i) (p := p)
    ⟨h.1, h.2.1⟩
  have hw_meta := rpow_bounds_any_exp hc_lo (le_rfl) ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := p)
  have hw_min_pos : 0 < w_min := hw_meta.2.2.1
  have hw_le : w_min ≤ w_max := min_le_max
  have hw_max_pos : 0 < w_max := hw_min_pos.trans_le hw_le
  have hw_ratio : w_max / w_min = κ ^ |p| := hw_meta.2.2.2
  have hα_eq : α = w_min / (w_max * rMin) := by
    dsimp only [α]
    rw [← hw_ratio]
    field_simp [hw_min_pos.ne', hw_max_pos.ne', hrMin_pos.ne']
  have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos hw_min_pos (mul_pos hw_max_pos hrMin_pos)
  have hα_le1 : α ≤ 1 := by
    rw [hα_eq, div_le_one (mul_pos hw_max_pos hrMin_pos)]
    nlinarith
  set q : ℝ := Real.sqrt (1 - α / 4)
  have hq_sq : q ^ 2 = 1 - α / 4 := Real.sq_sqrt (by linarith)
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  set V := fun t => asymLyap Q c a b (R t)
  have hV_nn : ∀ t, 0 ≤ V t := fun t => by
    dsimp only [V, asymLyap]; rw [frobNormSq_eq_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hV_ind : ∀ t : ℕ, V t ≤ (1 - α / 4) ^ t * V 0 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
        let η := (Real.sqrt (2 * w_min * V 0) / (2 * w_max * rMin)) * q ^ t
        have hη_nn : 0 ≤ η := by
          dsimp only [η]
          exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (by positivity)) (pow_nonneg hq_nn t)
        have hstep_eq : V (t + 1) - V t =
            -η * Matrix.trace (S t) + (η ^ 2 / 2) * frobInner (P t) (P t * orthDiag Q (fun i => c i ^ p)) := by
          have hs := hstep t
          exact asymPolar_lyapunov_one_step Q c (R t) (P t) (S t) (a := a) (b := b) (η := η)
            hQ1 hQ2 hc (hpol t) |> fun h => by rwa [← hs] at h
        -- Lower bound `tr(S t) ≥ √(2 w_min V t)`
        have htr_lo : Real.sqrt (2 * w_min * V t) ≤ Matrix.trace (S t) := by
          have hMt : R t * orthDiag Q (fun i => c i ^ (1 - a)) =
              (R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ p) := by
            rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b p]
            congr 2; funext i; congr 1; dsimp only [p]; ring
          have hV_inner : 2 * V t = frobInner (R t * orthDiag Q (fun i => c i ^ b))
              ((R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ p)) := by
            dsimp only [V, asymLyap]
            have heq : R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2)) =
                (R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ (p / 2)) := by
              rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b (p / 2)]
              congr 2; funext i; congr 1; dsimp only [p]; ring
            rw [heq]
            have hhalf : frobNormSq ((R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ (p / 2))) =
                frobInner (R t * orthDiag Q (fun i => c i ^ b))
                  ((R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ p)) := by
              unfold frobNormSq
              rw [frobInner_mul_right_orthDiag _ _ Q _, Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc]
              have hp2 : p / 2 + p / 2 = p := by ring
              rw [hp2, frobInner_comm]
            linarith
          have hf_ge : 2 * w_min * V t ≤ frobNormSq (R t * orthDiag Q (fun i => c i ^ (1 - a))) := by
            rw [hMt]
            have hg := frobNormSq_mul_orthDiag_ge_mul_inner hQ1 hQ2
              (R t * orthDiag Q (fun i => c i ^ b)) (fun i => c i ^ p) hw_min_pos.le (fun i => (hw_b i).1)
            rw [← hV_inner] at hg
            linarith
          have hsq : 2 * w_min * V t ≤ Matrix.trace (S t) ^ 2 :=
            hf_ge.trans (frobNormSq_le_nuclearNorm_sq (hpol t))
          exact Real.sqrt_le_iff.mpr ⟨trace_nonneg_of_isRectPolar (hpol t), hsq⟩
        -- Upper bound `⟨P t, P t C^p⟩_F ≤ w_max * rMin`
        have hquad_hi : frobInner (P t) (P t * orthDiag Q (fun i => c i ^ p)) ≤ w_max * rMin := by
          have h1 := (frobInner_orthDiag_bounds hQ1 (P t) (fun i => c i ^ p)
            (fun i => (hw_b i).1) (fun i => (hw_b i).2)).2
          have h2 : frobNormSq (P t) ≤ rMin := frobNormSq_le_min_of_specLe_one (hpol t).spec_le_one
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hw_max_pos.le)
        have hq2t : q ^ (2 * t) = (1 - α / 4) ^ t := by rw [pow_mul, hq_sq]
        have h2wV0_nn : 0 ≤ 2 * w_min * V 0 := mul_nonneg (mul_nonneg (by norm_num) hw_min_pos.le) (hV_nn 0)
        have h2w_nn : 0 ≤ 2 * w_min := mul_nonneg (by norm_num) hw_min_pos.le
        have hquad_term : (η ^ 2 / 2) * (w_max * rMin) = (α / 4) * (1 - α / 4) ^ t * V 0 := by
          dsimp only [η]
          rw [mul_pow, div_pow, Real.sq_sqrt h2wV0_nn,
            show (q ^ t) ^ 2 = q ^ (2 * t) by rw [← pow_mul, mul_comm], hq2t]
          calc ((2 * w_min * V 0 / (2 * w_max * rMin) ^ 2 * (1 - α / 4) ^ t) / 2) * (w_max * rMin)
              = (w_min / (w_max * rMin) / 4) * (1 - α / 4) ^ t * V 0 := by
                  field_simp [hw_max_pos.ne', hrMin_pos.ne']; ring
            _ = (α / 4) * (1 - α / 4) ^ t * V 0 := by rw [← hα_eq]
        have hlin_term : η * Real.sqrt (2 * w_min * V t) =
            α * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
          dsimp only [η]
          rw [Real.sqrt_mul h2w_nn (V 0), Real.sqrt_mul h2w_nn (V t), hα_eq]
          have hsq : Real.sqrt (2 * w_min) * Real.sqrt (2 * w_min) = 2 * w_min :=
            Real.mul_self_sqrt h2w_nn
          calc (Real.sqrt (2 * w_min) * Real.sqrt (V 0) / (2 * w_max * rMin)) * q ^ t *
                (Real.sqrt (2 * w_min) * Real.sqrt (V t))
              = (Real.sqrt (2 * w_min) * Real.sqrt (2 * w_min) / (2 * w_max * rMin)) *
                  q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by ring
            _ = (w_min / (w_max * rMin)) * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
                  rw [hsq]; field_simp [hw_max_pos.ne', hrMin_pos.ne']
        have hsub : V (t + 1) ≤ V t - α * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) +
            (α / 4) * (1 - α / 4) ^ t * V 0 := by
          have h1 : -η * Matrix.trace (S t) ≤ -η * Real.sqrt (2 * w_min * V t) := by
            have := mul_le_mul_of_nonneg_left htr_lo hη_nn; linarith
          have h2 : (η ^ 2 / 2) * frobInner (P t) (P t * orthDiag Q (fun i => c i ^ p)) ≤
              (η ^ 2 / 2) * (w_max * rMin) :=
            mul_le_mul_of_nonneg_left hquad_hi (div_nonneg (sq_nonneg η) (by norm_num))
          linarith [hstep_eq, hquad_term, hlin_term]
        have hpow_nn : 0 ≤ (1 - α / 4) ^ t := pow_nonneg (by linarith) t
        have hV0_nn : 0 ≤ V 0 := hV_nn 0
        have hnext : (1 - α / 4) ^ (t + 1) = (1 - α / 4) ^ t * (1 - α / 4) := pow_succ _ t
        by_cases hbig : (1 / 4 : ℝ) * (1 - α / 4) ^ t * V 0 ≤ V t
        · have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0) :=
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq_nn t)) (Real.sqrt_nonneg _)
          have hrt_ge : (1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0) ≤ Real.sqrt (V t) := by
            rw [Real.le_sqrt hcoeff_nn (hV_nn t)]
            have hsq : ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0)) ^ 2 =
                (1 / 4 : ℝ) * (1 - α / 4) ^ t * V 0 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hV0_nn,
                show (q ^ t) ^ 2 = (1 - α / 4) ^ t by rw [← pow_mul, mul_comm, hq2t]]
              ring
            linarith
          have hαq_nn : 0 ≤ α * q ^ t * Real.sqrt (V 0) :=
            mul_nonneg (mul_nonneg hα_pos.le (pow_nonneg hq_nn t)) (Real.sqrt_nonneg _)
          have hlin_ge : (α / 2) * (1 - α / 4) ^ t * V 0 ≤
              α * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) := by
            have hmul := mul_le_mul_of_nonneg_left hrt_ge hαq_nn
            have hsimp : α * q ^ t * Real.sqrt (V 0) * ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0)) =
                (α / 2) * (1 - α / 4) ^ t * V 0 := by
              calc α * q ^ t * Real.sqrt (V 0) * ((1 / 2 : ℝ) * q ^ t * Real.sqrt (V 0))
                  = (α / 2) * (q ^ t * q ^ t) * (Real.sqrt (V 0) * Real.sqrt (V 0)) := by ring
                _ = (α / 2) * (1 - α / 4) ^ t * V 0 := by
                      rw [Real.mul_self_sqrt hV0_nn, ← pow_add, show t + t = 2 * t by ring, hq2t]
            linarith
          rw [hnext]; linarith
        · push_neg at hbig
          have hnonneg : 0 ≤ α * q ^ t * Real.sqrt (V 0) * Real.sqrt (V t) :=
            mul_nonneg (mul_nonneg (mul_nonneg hα_pos.le (pow_nonneg hq_nn t)) (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
          have hα_term : α * ((1 - α / 4) ^ t * V 0) ≤ 1 * ((1 - α / 4) ^ t * V 0) :=
            mul_le_mul_of_nonneg_right hα_le1 (mul_nonneg hpow_nn hV0_nn)
          rw [hnext]; linarith
  -- Convert `V_t ≤ (1 - α/4)^t V_0` to `trueLoss` via `c^{a - b}` bounds
  intro t
  refine ⟨hV_ind t, ?_⟩
  set e := (a - b) / 2
  have hL_eq : ∀ X : Matrix (Fin m) (Fin n) ℝ,
      trueLoss Q c X = (1 / 2 : ℝ) * frobNormSq ((X * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) *
        orthDiag Q (fun i => c i ^ e)) := fun X => by
    unfold trueLoss
    rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc]
    congr 4; funext i; congr 1; dsimp only [e]; ring
  have he_meta := rpow_bounds_any_exp hc_lo le_rfl ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := a - b)
  have he_sq : ∀ i, min (c_lo ^ (a - b)) (c_hi ^ (a - b)) ≤ (c i ^ e) ^ 2 ∧
      (c i ^ e) ^ 2 ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) := fun i => by
    have hsq : (c i ^ e) ^ 2 = c i ^ (a - b) := by
      rw [sq, ← Real.rpow_add (hc i)]; congr 1; dsimp only [e]; ring
    rw [hsq]
    have hb := rpow_bounds_any_exp hc_lo (hlo i) (hhi i) (p := a - b)
    exact ⟨hb.1, hb.2.1⟩
  have hRt := (frobNormSq_mul_orthDiag_bounds hQ1 hQ2
    (R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) (fun i => c i ^ e)
    (fun i => (he_sq i).1) (fun i => (he_sq i).2)).2
  have hR0 := (frobNormSq_mul_orthDiag_bounds hQ1 hQ2
    (R 0 * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2))) (fun i => c i ^ e)
    (fun i => (he_sq i).1) (fun i => (he_sq i).2)).1
  have hLt_le : trueLoss Q c (R t) ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * V t := by
    rw [hL_eq]; dsimp only [V, asymLyap]; linarith
  have hL0_ge : min (c_lo ^ (a - b)) (c_hi ^ (a - b)) * V 0 ≤ trueLoss Q c (R 0) := by
    rw [hL_eq]; dsimp only [V, asymLyap]; linarith
  have hV0_le : V 0 ≤ trueLoss Q c (R 0) / min (c_lo ^ (a - b)) (c_hi ^ (a - b)) := by
    rw [le_div_iff₀ he_meta.2.2.1]; linarith
  have hratio : max (c_lo ^ (a - b)) (c_hi ^ (a - b)) / min (c_lo ^ (a - b)) (c_hi ^ (a - b)) =
      κ ^ |a - b| := he_meta.2.2.2
  have hmax_nn : 0 ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) := he_meta.2.2.1.le.trans min_le_max
  have hpow_nn : 0 ≤ (1 - α / 4) ^ t := pow_nonneg (by linarith) t
  calc trueLoss Q c (R t)
      ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * V t := hLt_le
    _ ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) * ((1 - α / 4) ^ t * V 0) :=
          mul_le_mul_of_nonneg_left (hV_ind t) hmax_nn
    _ ≤ max (c_lo ^ (a - b)) (c_hi ^ (a - b)) *
          ((1 - α / 4) ^ t * (trueLoss Q c (R 0) / min (c_lo ^ (a - b)) (c_hi ^ (a - b)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV0_le hpow_nn) hmax_nn
    _ = (max (c_lo ^ (a - b)) (c_hi ^ (a - b)) / min (c_lo ^ (a - b)) (c_hi ^ (a - b))) *
          (1 - α / 4) ^ t * trueLoss Q c (R 0) := by ring
    _ = κ ^ |a - b| * (1 - α / 4) ^ t * trueLoss Q c (R 0) := by rw [hratio]

/-- **O47 Theorem 3b (`asymPolar_fixed_step_absorbing_ball`)**:
For ANY fixed step size `η > 0`, ANY `m, n ≥ 1`, ANY `(a, b) ∈ ℝ²`, and ANY non-commuting `R₀`,
let `B' := (η² r_min / 2) * (r_min w_max² / w_min + w_max)`. Every orbit strictly decreases
`asymLyap` by at least `δ := (η² / 2) * r_min * w_max` while outside `{V ≤ B'}`, enters `{V ≤ B'}`
in finite time `T ≤ ⌈V₀ / δ⌉₊`, and remains inside `{V ≤ B'}` for ALL `t ≥ T`! -/
theorem asymPolar_fixed_step_absorbing_ball {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    {a b c_lo c_hi η : ℝ} (hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1)
    (hc_lo : 0 < c_lo) (hlo : ∀ i, c_lo ≤ c i) (hhi : ∀ i, c i ≤ c_hi) (hη : 0 < η)
    (R P : ℕ → Matrix (Fin m) (Fin n) ℝ) (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hpol : ∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t))
    (hstep : ∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) :
    let p := 1 - (a + b)
    let rMin : ℝ := (min m n : ℝ)
    let w_min : ℝ := min (c_lo ^ p) (c_hi ^ p)
    let w_max : ℝ := max (c_lo ^ p) (c_hi ^ p)
    let B' : ℝ := (η ^ 2 * rMin / 2) * (rMin * w_max ^ 2 / w_min + w_max)
    let δ : ℝ := (η ^ 2 / 2) * rMin * w_max
    (∀ t, asymLyap Q c a b (R t) > B' → asymLyap Q c a b (R (t + 1)) ≤ asymLyap Q c a b (R t) - δ) ∧
    (∀ t, asymLyap Q c a b (R t) ≤ B' → asymLyap Q c a b (R (t + 1)) ≤ B') ∧
    (∃ T ≤ Nat.ceil (asymLyap Q c a b (R 0) / δ), ∀ t ≥ T, asymLyap Q c a b (R t) ≤ B') := by
  intro p rMin w_min w_max B' δ
  have hc : ∀ i, 0 < c i := fun i => hc_lo.trans_le (hlo i)
  have hrMin_pos : 0 < rMin := by
    dsimp only [rMin]; exact_mod_cast Nat.lt_min.mpr ⟨hm, hn⟩
  have hw_b : ∀ i, w_min ≤ c i ^ p ∧ c i ^ p ≤ w_max := fun i =>
    let h := rpow_bounds_any_exp hc_lo (hlo i) (hhi i) (p := p)
    ⟨h.1, h.2.1⟩
  have hw_meta := rpow_bounds_any_exp hc_lo le_rfl ((hlo ⟨0, hn⟩).trans (hhi ⟨0, hn⟩)) (p := p)
  have hw_min_pos : 0 < w_min := hw_meta.2.2.1
  have hw_max_pos : 0 < w_max := hw_min_pos.trans_le min_le_max
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  set V := fun t => asymLyap Q c a b (R t)
  have hV_nn : ∀ t, 0 ≤ V t := fun t => by
    dsimp only [V, asymLyap]; rw [frobNormSq_eq_sum]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hone : ∀ t, V (t + 1) ≤ V t - η * Real.sqrt (2 * w_min * V t) + δ := fun t => by
    have hstep_eq := asymPolar_lyapunov_one_step Q c (R t) (P t) (S t) (a := a) (b := b) (η := η)
      hQ1 hQ2 hc (hpol t)
    rw [← hstep t] at hstep_eq
    have htr_lo : Real.sqrt (2 * w_min * V t) ≤ Matrix.trace (S t) := by
      have hMt : R t * orthDiag Q (fun i => c i ^ (1 - a)) =
          (R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ p) := by
        rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b p]
        congr 2; funext i; congr 1; dsimp only [p]; ring
      have hV_inner : 2 * V t = frobInner (R t * orthDiag Q (fun i => c i ^ b))
          ((R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ p)) := by
        dsimp only [V, asymLyap]
        have heq : R t * orthDiag Q (fun i => c i ^ ((1 + b - a) / 2)) =
            (R t * orthDiag Q (fun i => c i ^ b)) * orthDiag Q (fun i => c i ^ (p / 2)) := by
          rw [Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc b (p / 2)]
          congr 2; funext i; congr 1; dsimp only [p]; ring
        rw [heq]
        unfold frobNormSq
        rw [frobInner_mul_right_orthDiag _ _ Q _, Matrix.mul_assoc, orthDiag_rpow_mul hQ2 hc]
        have hp2 : p / 2 + p / 2 = p := by ring
        rw [hp2, frobInner_comm]; ring
      have hf_ge : 2 * w_min * V t ≤ frobNormSq (R t * orthDiag Q (fun i => c i ^ (1 - a))) := by
        rw [hMt]
        have hg := frobNormSq_mul_orthDiag_ge_mul_inner hQ1 hQ2
          (R t * orthDiag Q (fun i => c i ^ b)) (fun i => c i ^ p) hw_min_pos.le (fun i => (hw_b i).1)
        rw [← hV_inner] at hg
        linarith
      exact Real.sqrt_le_iff.mpr ⟨trace_nonneg_of_isRectPolar (hpol t),
        hf_ge.trans (frobNormSq_le_nuclearNorm_sq (hpol t))⟩
    have hquad_hi : frobInner (P t) (P t * orthDiag Q (fun i => c i ^ p)) ≤ w_max * rMin := by
      have h1 := (frobInner_orthDiag_bounds hQ1 (P t) (fun i => c i ^ p)
        (fun i => (hw_b i).1) (fun i => (hw_b i).2)).2
      have h2 : frobNormSq (P t) ≤ rMin := frobNormSq_le_min_of_specLe_one (hpol t).spec_le_one
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hw_max_pos.le)
    have hδ_eq : (η ^ 2 / 2) * (w_max * rMin) = δ := by dsimp only [δ]; ring
    have h1 : -η * Matrix.trace (S t) ≤ -η * Real.sqrt (2 * w_min * V t) := by
      have := mul_le_mul_of_nonneg_left htr_lo hη.le; linarith
    have h2 : (η ^ 2 / 2) * frobInner (P t) (P t * orthDiag Q (fun i => c i ^ p)) ≤
        (η ^ 2 / 2) * (w_max * rMin) :=
      mul_le_mul_of_nonneg_left hquad_hi (div_nonneg (sq_nonneg η) (by norm_num))
    linarith [hstep_eq, hδ_eq]
  have hB_eq : B' = (η ^ 2 * rMin ^ 2 * w_max ^ 2) / (2 * w_min) + δ := by
    dsimp only [B', δ]; field_simp [hw_min_pos.ne']
  have hdec : ∀ t, V t > B' → V (t + 1) ≤ V t - δ := fun t hgt => by
    have hthr : (η ^ 2 * rMin ^ 2 * w_max ^ 2) / (2 * w_min) ≤ V t := by linarith
    have hηrw_nn : 0 ≤ η * rMin * w_max := mul_nonneg (mul_nonneg hη.le hrMin_pos.le) hw_max_pos.le
    have h2w_nn : 0 ≤ 2 * w_min := mul_nonneg (by norm_num) hw_min_pos.le
    have hsqrt : η * rMin * w_max ≤ Real.sqrt (2 * w_min * V t) := by
      rw [Real.le_sqrt hηrw_nn (mul_nonneg h2w_nn (hV_nn t))]
      have hmul := mul_le_mul_of_nonneg_left hthr h2w_nn
      have hsimp : 2 * w_min * ((η ^ 2 * rMin ^ 2 * w_max ^ 2) / (2 * w_min)) =
          (η * rMin * w_max) ^ 2 := by
        field_simp [hw_min_pos.ne']
      linarith
    have hη_sq : η * (η * rMin * w_max) = 2 * δ := by dsimp only [δ]; ring
    have hmul_η := mul_le_mul_of_nonneg_left hsqrt hη.le
    linarith [hone t]
  have hinv : ∀ t, V t ≤ B' → V (t + 1) ≤ B' := fun t hle => by
    by_cases hmid : (η ^ 2 * rMin ^ 2 * w_max ^ 2) / (2 * w_min) ≤ V t
    · have hηrw_nn : 0 ≤ η * rMin * w_max := mul_nonneg (mul_nonneg hη.le hrMin_pos.le) hw_max_pos.le
      have h2w_nn : 0 ≤ 2 * w_min := mul_nonneg (by norm_num) hw_min_pos.le
      have hsqrt : η * rMin * w_max ≤ Real.sqrt (2 * w_min * V t) := by
        rw [Real.le_sqrt hηrw_nn (mul_nonneg h2w_nn (hV_nn t))]
        have hmul := mul_le_mul_of_nonneg_left hmid h2w_nn
        have hsimp : 2 * w_min * ((η ^ 2 * rMin ^ 2 * w_max ^ 2) / (2 * w_min)) =
            (η * rMin * w_max) ^ 2 := by
          field_simp [hw_min_pos.ne']
        linarith
      have hη_sq : η * (η * rMin * w_max) = 2 * δ := by dsimp only [δ]; ring
      have hmul_η := mul_le_mul_of_nonneg_left hsqrt hη.le
      linarith [hone t]
    · push_neg at hmid
      have hnn : 0 ≤ η * Real.sqrt (2 * w_min * V t) := mul_nonneg hη.le (Real.sqrt_nonneg _)
      linarith [hone t]
  refine ⟨hdec, hinv, ?_⟩
  let N := Nat.ceil (V 0 / δ)
  have hex : ∃ T ≤ N, V T ≤ B' := by
    by_contra hall
    push_neg at hall
    have hdrop : ∀ k ≤ N, V k ≤ V 0 - (k : ℝ) * δ := fun k hk => by
      induction k with
      | zero => simp
      | succ k ih =>
          have h1 := ih (Nat.le_of_succ_le hk)
          have h2 := hdec k (hall k (Nat.le_of_succ_le hk))
          push_cast; linarith
    have hN := hdrop N le_rfl
    have hceil : V 0 / δ ≤ (N : ℝ) := Nat.le_ceil _
    have hle0 : V 0 - (N : ℝ) * δ ≤ 0 := by
      have := (div_le_iff₀ hδ_pos).mp hceil
      linarith
    have hB_pos : 0 < B' := by dsimp only [B']; positivity
    linarith [hall N le_rfl]
  rcases hex with ⟨T, hTN, hVT⟩
  have hstay : ∀ k : ℕ, V (T + k) ≤ B' := fun k => by
    induction k with
    | zero => simpa using hVT
    | succ k ih =>
        rw [← add_assoc]
        exact hinv (T + k) ih
  refine ⟨T, hTN, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hstay k

/-- **O47 Theorem 3c (`asymPolar_exact_period2_cycle`)**:
Inside the `O(η²)` absorbing ball, exact non-zero period-2 limit cycles exist for ALL `(a, b) ∈ ℝ²`,
ALL `η > 0`, ANY unit output vector `u : Fin m → ℝ`, and ANY eigenvector `q_i` of `C` (`c_i > 0`):
`R_t = (-1)^t (η / 2) c_i^{-b} u q_iᵀ` obeys the exact iteration with `R_{2k} = R_0`, `R_{2k+1} = -R_0`,
`R_0 ≠ -R_0`, constant `V_{a,b}(R_t) = (η² / 8) c_i^{1 - (a+b)}`, and constant `L(R_t) = (η² / 8) c_i^{1 - 2b}`! -/
theorem asymPolar_exact_period2_cycle {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ)
    (u : Fin m → ℝ) (i₀ : Fin n) {a b η : ℝ}
    (_hQ1 : Q * Qᵀ = 1) (hQ2 : Qᵀ * Q = 1) (hc : ∀ i, 0 < c i) (hη : 0 < η)
    (hu : dotProduct u u = 1) :
    let q : Fin n → ℝ := fun j => Q j i₀
    let E : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun r s => u r * q s
    let R : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b)) • E
    let P : ℕ → Matrix (Fin m) (Fin n) ℝ := fun t => ((-1 : ℝ) ^ t) • E
    let S : ℕ → Matrix (Fin n) (Fin n) ℝ := fun _ => ((η / 2) * c i₀ ^ (1 - (a + b))) • Matrix.of fun r s => q r * q s
    (∀ t, IsRectPolar (R t * orthDiag Q (fun i => c i ^ (1 - a))) (P t) (S t)) ∧
    (∀ t, R (t + 1) = R t - η • (P t * orthDiag Q (fun i => c i ^ (-b)))) ∧
    (∀ t, R (t + 2) = R t ∧ R 1 ≠ R 0) ∧
    (∀ t, asymLyap Q c a b (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - (a + b)) ∧
          trueLoss Q c (R t) = (η ^ 2 / 8) * c i₀ ^ (1 - 2 * b)) := by
  intro q E R P S
  have hq_norm : dotProduct q q = 1 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i₀ i₀) hQ2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, q] using h
  have hE_mul_orth : ∀ (d : Fin n → ℝ), E * orthDiag Q d = d i₀ • E := fun d => by
    ext r s
    have hrow : (orthDiag Q d).mulVec q = d i₀ • q := by
      have hQtq : Qᵀ.mulVec q = Pi.single i₀ (1 : ℝ) := by
        ext k
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M k i₀) hQ2
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, q]
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
      have hDq : (Matrix.diagonal d).mulVec (Pi.single i₀ (1 : ℝ)) = Pi.single i₀ (d i₀) := by
        ext k; by_cases hk : k = i₀ <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hk]
      have hQq : Q.mulVec (Pi.single i₀ (d i₀)) = d i₀ • q := by
        ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, q, mul_comm]
      change (Q * Matrix.diagonal d * Qᵀ).mulVec q = d i₀ • q
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQtq, hDq, hQq]
    have hsym := orthDiag_transpose' Q d
    calc (E * orthDiag Q d) r s
        = ∑ k : Fin n, u r * q k * (orthDiag Q d) k s := rfl
      _ = u r * ∑ k : Fin n, (orthDiag Q d) s k * q k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
            have hk : (orthDiag Q d) k s = (orthDiag Q d) s k := by
              have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M s k) hsym
              simpa [Matrix.transpose_apply] using this
            rw [hk]; ring
      _ = u r * ((orthDiag Q d).mulVec q s) := rfl
      _ = u r * (d i₀ * q s) := by rw [hrow]; rfl
      _ = (d i₀ • E) r s := by simp [E, mul_left_comm]
  have hEtE : Eᵀ * E = Matrix.of fun r s => q r * q s := by
    ext r s
    calc (Eᵀ * E) r s
        = ∑ k : Fin m, (u k * q r) * (u k * q s) := rfl
      _ = (∑ k : Fin m, u k * u k) * (q r * q s) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = q r * q s := by change dotProduct u u * (q r * q s) = _; rw [hu, one_mul]
  have hQQ_sq : (Matrix.of fun r s => q r * q s) * (Matrix.of fun r s => q r * q s) =
      Matrix.of fun r s => q r * q s := by
    ext r s
    calc (∑ k : Fin n, (q r * q k) * (q k * q s))
        = q r * (∑ k : Fin n, q k * q k) * q s := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = q r * q s := by change q r * dotProduct q q * q s = _; rw [hq_norm, mul_one]
  have hE_frob : frobNormSq E = 1 := by
    unfold frobNormSq frobInner
    rw [hEtE]
    simpa [Matrix.trace, Matrix.diag, dotProduct] using hq_norm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨by norm_num, fun v => ?_⟩
      dsimp only [P]
      have hsq1 : ((-1 : ℝ) ^ t) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hEv : dotProduct (E.mulVec v) (E.mulVec v) = (dotProduct q v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, E, Matrix.of_apply]
        calc ∑ r : Fin m, (∑ s : Fin n, u r * q s * v s) * (∑ s : Fin n, u r * q s * v s)
            = ∑ r : Fin m, (u r * u r) * ((∑ s : Fin n, q s * v s) * (∑ s : Fin n, q s * v s)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                have hfac : ∑ s : Fin n, u r * q s * v s = u r * ∑ s : Fin n, q s * v s := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
                rw [hfac]; ring
          _ = (∑ r : Fin m, u r * u r) * ((∑ s : Fin n, q s * v s) ^ 2) := by
                rw [← Finset.sum_mul, sq]
          _ = (∑ s : Fin n, q s * v s) ^ 2 := by change dotProduct u u * _ = _; rw [hu, one_mul]
      have hcs : (dotProduct q v) ^ 2 ≤ dotProduct v v := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q v
        have hq2 : ∑ s : Fin n, q s ^ 2 = 1 := by simpa [dotProduct, sq] using hq_norm
        rw [hq2, one_mul] at h
        simpa [dotProduct, sq] using h
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, hsq1, one_mul, hEv]
      simpa using hcs
    · refine ⟨by ext r s; simp [S, mul_comm], fun v => ?_⟩
      dsimp only [S]
      have hc_nn : 0 ≤ (η / 2) * c i₀ ^ (1 - (a + b)) :=
        mul_nonneg (by linarith) (Real.rpow_pos_of_pos (hc i₀) _).le
      have hqv : dotProduct v ((Matrix.of fun r s => q r * q s).mulVec v) = (dotProduct q v) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, sq]
        calc ∑ r : Fin n, v r * ∑ s : Fin n, q r * q s * v s
            = ∑ r : Fin n, (q r * v r) * ∑ s : Fin n, q s * v s :=
                Finset.sum_congr rfl fun r _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun s _ => by ring
          _ = (∑ r : Fin n, q r * v r) * ∑ s : Fin n, q s * v s := by rw [← Finset.sum_mul]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hqv]
      exact mul_nonneg hc_nn (sq_nonneg _)
    · dsimp only [R, P, S]
      rw [Matrix.smul_mul, hE_mul_orth, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hE_QQ : E * (Matrix.of fun r s => q r * q s) = E := by
        ext r s
        calc (∑ k : Fin n, (u r * q k) * (q k * q s))
            = u r * (∑ k : Fin n, q k * q k) * q s := by
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = u r * q s := by change u r * dotProduct q q * q s = _; rw [hq_norm, mul_one]
      rw [hE_QQ]
      congr 1
      have hcp : c i₀ ^ (-b) * c i₀ ^ (1 - a) = c i₀ ^ (1 - (a + b)) := by
        rw [← Real.rpow_add (hc i₀)]; congr 1; ring
      calc (-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b) * c i₀ ^ (1 - a)
          = (-1 : ℝ) ^ t * ((η / 2) * (c i₀ ^ (-b) * c i₀ ^ (1 - a))) := by ring
        _ = (-1 : ℝ) ^ t * ((η / 2) * c i₀ ^ (1 - (a + b))) := by rw [hcp]
    · dsimp only [P, S]
      have hsq1 : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
        rw [← pow_add, show t + t = 2 * t by ring, pow_mul]; norm_num
      have hPtP : ((-1 : ℝ) ^ t • E)ᵀ * ((-1 : ℝ) ^ t • E) = Matrix.of fun r s => q r * q s := by
        rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq1, one_smul, hEtE]
      rw [hPtP, Matrix.mul_smul, hQQ_sq]
  · intro t
    dsimp only [R, P]
    rw [Matrix.smul_mul, hE_mul_orth, smul_smul, smul_smul, ← sub_smul]
    congr 1
    rw [pow_succ]; ring
  · intro t
    constructor
    · dsimp only [R]
      rw [show (-1 : ℝ) ^ (t + 2) = (-1 : ℝ) ^ t by rw [pow_add]; norm_num]
    · intro heq
      have h0 : ((-1 : ℝ) ^ 1 * (η / 2) * c i₀ ^ (-b)) • E =
          ((-1 : ℝ) ^ 0 * (η / 2) * c i₀ ^ (-b)) • E := heq
      have hE_ne : E ≠ 0 := by
        intro hEz
        rw [hEz] at hE_frob
        have : frobNormSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by unfold frobNormSq frobInner; simp
        linarith
      have hcoef : (η * c i₀ ^ (-b)) • E = 0 := by
        have hsub : (((-1 : ℝ) ^ 0 * (η / 2) * c i₀ ^ (-b)) -
            ((-1 : ℝ) ^ 1 * (η / 2) * c i₀ ^ (-b))) • E = 0 := by
          rw [sub_smul, h0, sub_self]
        simpa [show ((-1 : ℝ) ^ 0 * (η / 2) * c i₀ ^ (-b)) -
            ((-1 : ℝ) ^ 1 * (η / 2) * c i₀ ^ (-b)) = η * c i₀ ^ (-b) by norm_num; ring] using hsub
      have hc_ne : η * c i₀ ^ (-b) ≠ 0 := mul_ne_zero hη.ne' (Real.rpow_pos_of_pos (hc i₀) (-b)).ne'
      exact hE_ne ((smul_eq_zero.mp hcoef).resolve_left hc_ne)
  · intro t
    have hnorm_pow : ∀ p : ℝ,
        frobNormSq (R t * orthDiag Q (fun i => c i ^ p)) = (η ^ 2 / 4) * c i₀ ^ (2 * (p - b)) := fun p => by
      dsimp only [R]
      rw [Matrix.smul_mul, hE_mul_orth, smul_smul]
      unfold frobNormSq
      rw [frobInner_smul_left, frobInner_comm, frobInner_smul_left,
        show frobInner E E = frobNormSq E from rfl, hE_frob, mul_one]
      have h1 : (-1 : ℝ) ^ t * (-1 : ℝ) ^ t = 1 := by
        rw [← pow_add, show t + t = 2 * t by ring, pow_mul]; norm_num
      have h2 : c i₀ ^ (-b) * c i₀ ^ p * (c i₀ ^ (-b) * c i₀ ^ p) = c i₀ ^ (2 * (p - b)) := by
        rw [← Real.rpow_add (hc i₀), ← Real.rpow_add (hc i₀)]; congr 1; ring
      calc ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b) * c i₀ ^ p) *
            ((-1 : ℝ) ^ t * (η / 2) * c i₀ ^ (-b) * c i₀ ^ p)
          = ((-1 : ℝ) ^ t * (-1 : ℝ) ^ t) * (η ^ 2 / 4) *
              (c i₀ ^ (-b) * c i₀ ^ p * (c i₀ ^ (-b) * c i₀ ^ p)) := by ring
        _ = (η ^ 2 / 4) * c i₀ ^ (2 * (p - b)) := by rw [h1, one_mul, h2]
    constructor
    · unfold asymLyap
      rw [hnorm_pow ((1 + b - a) / 2), show 2 * ((1 + b - a) / 2 - b) = 1 - (a + b) by ring]
      ring
    · unfold trueLoss
      rw [hnorm_pow ((1 : ℝ) / 2), show 2 * ((1 : ℝ) / 2 - b) = 1 - 2 * b by ring]
      ring

/-! ### 4. Pareto Frontier: `(1/2, b)` vs. `(b, b)` Under the Discrete Tail-Stability Cap -/

/-- **O47 Theorem 4 (`asymPolar_pareto_frontier_and_cap`)**:
On normalized spectrum `c_max = 1, c_min = κ⁻¹` (`κ > 1`), `η > 0, lam > 0, ηλ < 2`, `r_min ≥ 1`,
and `0 ≤ b < 1/2`:
1. Exact shaped-WD stability cap (`O45`): `η * lam * κ^{2b} < 2 ↔ b < log(2/(ηλ)) / (2 log κ)`
   and monotone cap `η * lam * κ^{2b} ≤ 1 ↔ b ≤ log(1/(ηλ)) / (2 log κ)` (identical for `(1/2, b)` and `(b, b)`);
2. Effective conditioning: `κ^{1/2 - b} < κ^{1 - 2b}` and `κ^{1 - 2b} = (κ^{1/2 - b})²`
   (and pre-polar noise condition number is `1` on `(1/2, b)` vs `κ^{1 - 2b} > 1` on `(b, b)`);
3. Exact Pareto trade-off price (linearized tail parameter noise variance `κ^{2(a+b)-1}`):
   `(b, b)` has `κ^{4b - 1} = κ^{2b} / κ^{1 - 2b} < κ^{2b}` (smaller by exact factor `κ^{1 - 2b}`)
   AND zero curl overshoot prefactor (`1` vs `κ^{1/2 - b} > 1`);
4. Explicit finite crossover time: for all `t : ℕ` with `t > (1/2 - b) log κ / (α₁ - α₂)`
   (in particular, `t > 8 r_min κ^{1/2 - b} (1/2 - b) log κ` when `κ^{1/2 - b} ≥ 2`),
   `(1/2, b)`'s non-aligned exponential upper bound strictly beats `(b, b)`'s! -/
theorem asymPolar_pareto_frontier_and_cap {κ b η lam rMin : ℝ}
    (hκ : 1 < κ) (_hb0 : 0 ≤ b) (hb1 : b < 1 / 2)
    (hη : 0 < η) (hlam : 0 < lam) (hrMin : 1 ≤ rMin) :
    let α₁ := 1 / (4 * rMin * κ ^ (1 / 2 - b))
    let α₂ := 1 / (4 * rMin * κ ^ (1 - 2 * b))
    (η * lam * κ ^ (2 * b) < 2 ↔ b < Real.log (2 / (η * lam)) / (2 * Real.log κ)) ∧
    (η * lam * κ ^ (2 * b) ≤ 1 ↔ b ≤ Real.log (1 / (η * lam)) / (2 * Real.log κ)) ∧
    (κ ^ (1 / 2 - b) < κ ^ (1 - 2 * b) ∧ κ ^ (1 - 2 * b) = (κ ^ (1 / 2 - b)) ^ 2) ∧
    (κ ^ (4 * b - 1) = κ ^ (2 * b) / κ ^ (1 - 2 * b) ∧ κ ^ (4 * b - 1) < κ ^ (2 * b)) ∧
    (1 < κ ^ (1 / 2 - b)) ∧
    (∀ t : ℕ, (1 / 2 - b) * Real.log κ / (α₁ - α₂) < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t) ∧
    (2 ≤ κ ^ (1 / 2 - b) → ∀ t : ℕ,
      8 * rMin * κ ^ (1 / 2 - b) * (1 / 2 - b) * Real.log κ < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t) := by
  intro α₁ α₂
  have hκ_pos : 0 < κ := by linarith
  have hlogκ_pos : 0 < Real.log κ := Real.log_pos hκ
  have h2logκ_pos : 0 < 2 * Real.log κ := by linarith
  have hηl_pos : 0 < η * lam := mul_pos hη hlam
  have hcap_iff : ∀ M : ℝ, 0 < M →
      (η * lam * κ ^ (2 * b) < M ↔ b < Real.log (M / (η * lam)) / (2 * Real.log κ)) := fun M hM => by
    rw [← lt_div_iff₀' hηl_pos, lt_div_iff₀ h2logκ_pos]
    constructor
    · intro h
      have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hκ_pos (2 * b)) h
      rw [Real.log_rpow hκ_pos] at hlog; linarith
    · intro h
      have hexp := Real.exp_lt_exp.mpr (by linarith : 2 * b * Real.log κ < Real.log (M / (η * lam)))
      rw [Real.exp_log (div_pos hM hηl_pos)] at hexp
      simpa [Real.rpow_def_of_pos hκ_pos, mul_comm] using hexp
  have hcap_le_iff : η * lam * κ ^ (2 * b) ≤ 1 ↔
      b ≤ Real.log (1 / (η * lam)) / (2 * Real.log κ) := by
    rw [← le_div_iff₀' hηl_pos, le_div_iff₀ h2logκ_pos]
    constructor
    · intro h
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos hκ_pos (2 * b)) h
      rw [Real.log_rpow hκ_pos] at hlog; linarith
    · intro h
      have hexp := Real.exp_le_exp.mpr (by linarith : 2 * b * Real.log κ ≤ Real.log (1 / (η * lam)))
      rw [Real.exp_log (div_pos one_pos hηl_pos)] at hexp
      simpa [Real.rpow_def_of_pos hκ_pos, mul_comm] using hexp
  have hcond_gt : κ ^ (1 / 2 - b) < κ ^ (1 - 2 * b) :=
    Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  have hcond_sq : κ ^ (1 - 2 * b) = (κ ^ (1 / 2 - b)) ^ 2 := by
    rw [sq, ← Real.rpow_add hκ_pos]; congr 1; ring
  have hnoise_div : κ ^ (4 * b - 1) = κ ^ (2 * b) / κ ^ (1 - 2 * b) := by
    rw [← Real.rpow_sub hκ_pos]; congr 1; ring
  have hnoise_lt : κ ^ (4 * b - 1) < κ ^ (2 * b) :=
    Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith)
  have hcurl_gt : 1 < κ ^ (1 / 2 - b) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt hκ (by linarith : (0 : ℝ) < 1 / 2 - b)
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; positivity
  have hα₂_pos : 0 < α₂ := by dsimp only [α₂]; positivity
  have hα₂_lt_α₁ : α₂ < α₁ := by
    dsimp only [α₁, α₂]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hα₁_lt1 : α₁ < 1 := by
    dsimp only [α₁]; rw [div_lt_one (by positivity)]; nlinarith
  have hα₂_lt1 : α₂ < 1 := hα₂_lt_α₁.trans hα₁_lt1
  have hlog_gap : α₁ - α₂ ≤ Real.log ((1 - α₂) / (1 - α₁)) := by
    have h1 : 0 < (1 - α₁) / (1 - α₂) := div_pos (by linarith) (by linarith)
    have hlog := Real.log_le_sub_one_of_pos h1
    rw [Real.log_div (by linarith) (by linarith)] at hlog
    rw [Real.log_div (by linarith) (by linarith)]
    have hfrac : α₁ - α₂ ≤ 1 - (1 - α₁) / (1 - α₂) := by
      have : 1 - (1 - α₁) / (1 - α₂) = (α₁ - α₂) / (1 - α₂) := by
        field_simp [(by linarith : 1 - α₂ ≠ 0)]; ring
      rw [this, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  have hcross : ∀ t : ℕ, (1 / 2 - b) * Real.log κ / (α₁ - α₂) < (t : ℝ) →
      κ ^ (1 / 2 - b) * (1 - α₁) ^ t < (1 - α₂) ^ t := fun t ht => by
    have hmul : (1 / 2 - b) * Real.log κ < (t : ℝ) * (α₁ - α₂) :=
      (div_lt_iff₀ (by linarith)).mp ht
    have hlog_ineq : (1 / 2 - b) * Real.log κ < (t : ℝ) * Real.log ((1 - α₂) / (1 - α₁)) :=
      hmul.trans_le (mul_le_mul_of_nonneg_left hlog_gap (Nat.cast_nonneg t))
    have hexp := Real.exp_lt_exp.mpr hlog_ineq
    rw [show Real.exp ((1 / 2 - b) * Real.log κ) = κ ^ (1 / 2 - b) by
        rw [Real.rpow_def_of_pos hκ_pos, mul_comm],
      show Real.exp ((t : ℝ) * Real.log ((1 - α₂) / (1 - α₁))) = ((1 - α₂) / (1 - α₁)) ^ t by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos (by linarith) (by linarith)), mul_comm],
      div_pow] at hexp
    exact (lt_div_iff₀ (pow_pos (by linarith) t)).mp hexp
  refine ⟨hcap_iff 2 (by norm_num), hcap_le_iff, ⟨hcond_gt, hcond_sq⟩, ⟨hnoise_div, hnoise_lt⟩,
    hcurl_gt, hcross, ?_⟩
  intro hge2 t ht
  apply hcross t
  have hα_half : α₁ / 2 ≤ α₁ - α₂ := by
    have hα₂_le : α₂ ≤ α₁ / 2 := by
      dsimp only [α₁, α₂]
      rw [hcond_sq, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hc1 : 0 < 4 * rMin * κ ^ (1 / 2 - b) := by positivity
      nlinarith
    linarith
  have hinv_eq : (1 / 2 - b) * Real.log κ / (α₁ / 2) =
      8 * rMin * κ ^ (1 / 2 - b) * (1 / 2 - b) * Real.log κ := by
    dsimp only [α₁]
    field_simp [(by positivity : 4 * rMin * κ ^ (1 / 2 - b) ≠ 0)]
    ring
  have hle_div : (1 / 2 - b) * Real.log κ / (α₁ - α₂) ≤
      (1 / 2 - b) * Real.log κ / (α₁ / 2) :=
    div_le_div_of_nonneg_left (mul_nonneg (by linarith) hlogκ_pos.le) (by linarith) hα_half
  linarith

/-! ### 5. Concrete Separation, Curl-Overshoot & Non-Commuting Witness -/

/-- **O47 Witness (`o47_asymmetric_pareto_and_cycle_witness`)**:
1. **Exact rational curl-induced loss overshoot** on `1×2`, `C = diag(16, 1)`, `(a, b) = (1/2, 0)`,
   `x = ![![3/4, 4]]`, `η = 4`:
   - `asymLyap` **strictly decreases** (`ΔV = -84/25 < 0`);
   - `trueLoss` **strictly increases** (`ΔL = +48/5 > 0`);
   - Monotone `(1/2, 1/2)` at the exact same `(x, η = 4)` **strictly decreases** `trueLoss` (`ΔL = -12 < 0`)!
2. **Exact non-commuting `2×2` equilibration-line `(1, 0)` witness**: `C = diag(4, 1)`,
   `R₀ = !![2, 1; 1, 2]` (`R₀ C ≠ C R₀`), matching exact isotropic Muon `R₁ = R₀ - η P₀`!
3. **Exact `κ = 16, b = 1/8` Pareto numerical check**: `ηλ κ^{2b} = 1/2 ≤ 1`,
   `κ_eff(1/2, 1/8) < κ_eff(1/8, 1/8) = 8`, tail noise variance ratio `κ^{1 - 2b} = 8`! -/
theorem o47_asymmetric_pareto_and_cycle_witness :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Fin 2 → ℝ := ![16, 1]
    let x : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 4, 4]]
    let P : Matrix (Fin 1) (Fin 2) ℝ := ![![3 / 5, 4 / 5]]
    let x_asym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(0 : ℝ))))
    let x_sym : Matrix (Fin 1) (Fin 2) ℝ := x - (4 : ℝ) • (P * orthDiag Q (fun i => c i ^ (-(1 / 2 : ℝ))))
    (asymLyap Q c (1 / 2) 0 x_asym - asymLyap Q c (1 / 2) 0 x = -84 / 25 ∧
      trueLoss Q c x_asym - trueLoss Q c x = 48 / 5 ∧
      trueLoss Q c x_sym - trueLoss Q c x = -12) ∧
    (let c2 : Fin 2 → ℝ := ![4, 1]
      let R0 : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
      R0 * orthDiag Q c2 ≠ orthDiag Q c2 * R0 ∧
      ∀ (P0 : Matrix (Fin 2) (Fin 2) ℝ) (S0 : Matrix (Fin 2) (Fin 2) ℝ),
        IsRectPolar (R0 * orthDiag Q (fun i => c2 i ^ (1 - (1 : ℝ)))) P0 S0 →
        IsRectPolar R0 P0 S0) ∧
    ((1 / 4 : ℝ) * 1 * (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) = 1 / 2 ∧
      (16 : ℝ) ^ (1 / 2 - (1 / 8 : ℝ)) < (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) ∧
      (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) = 8 ∧
      (16 : ℝ) ^ (2 * (1 / 8 : ℝ)) / (16 : ℝ) ^ (4 * (1 / 8 : ℝ) - 1) = 8) := by
  have h16_qtr : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h16_three_qtr : (16 : ℝ) ^ ((3 : ℝ) / 4) = 8 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h16_three_qtr' : (16 : ℝ) ^ (1 - 2 * (1 / 8 : ℝ)) = 8 := by
    rw [show (1 : ℝ) - 2 * (1 / 8 : ℝ) = (3 : ℝ) / 4 by norm_num, h16_three_qtr]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, h16_three_qtr', ?_⟩⟩
  · -- `ΔV = -84/25`
    simp [asymLyap, orthDiag, frobNormSq_eq_sum, Fin.sum_univ_two]
    norm_num
  · -- `ΔL(1/2, 0) = 48/5`
    simp [trueLoss, orthDiag, frobNormSq_eq_sum, Fin.sum_univ_two]
    norm_num
  · -- `ΔL(1/2, 1/2) = -12`
    simp [trueLoss, orthDiag, frobNormSq_eq_sum, Fin.sum_univ_two]
    norm_num
  · -- `R₀ C ≠ C R₀`
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    simp [orthDiag, Matrix.mul_apply, Fin.sum_univ_two] at h01
  · -- `(1, 0)` equilibration line gives exact `IsRectPolar R₀ P₀ S₀`
    intro P0 S0 hpol
    simpa [orthDiag] using hpol
  · -- `η λ κ^{2b} = 1/2`
    rw [show (2 : ℝ) * (1 / 8 : ℝ) = (1 : ℝ) / 4 by norm_num, h16_qtr]
    norm_num
  · -- `κ^{3/8} < κ^{3/4}`
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 16) (by norm_num)
  · -- `κ^{1/4} / κ^{-1/2} = 8`
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 16),
      show 2 * (1 / 8 : ℝ) - (4 * (1 / 8 : ℝ) - 1) = (3 : ℝ) / 4 by norm_num, h16_three_qtr]

end TheoryLab.NNSubRiemannian.O47AsymPolarPareto
