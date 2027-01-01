import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.O49NonQuadraticCriticalBatch

/-!
# O56 (`O-4` | `O49 × O50`):
# Optimal Importance Sampling & Non-Convex `μ`-PL `SVRG` Global Linear Convergence
# (Exact Finite-Sum Variance Minimization, Zero Noise Floor & `O(n + n^{2/3} κ)` Restart)

Closes the adaptive/importance-sampling and variance-reduction gap in `FRAMEWORK.md` **`O-4`**
(*"open: adaptive/importance sampling"*), complementing `O49` (`WR-SGD` / `WO-SGD`, `O(η σ²)`
noise floor) and `O50` (Random Reshuffling, `O(η² σ²)` noise floor) on any real inner product
space `E` and any finite sum `f(x) = (1/n) ∑_{i<n} f_i(x)`:

1. **Weighted Finite-Sum Importance Sampling & Uniqueness**:
   - `importance_estimator_unbiased` & `importance_var_exact`: for ANY `p` with `p_i > 0, ∑ p_i = 1`,
     `v_i = (n p_i)⁻¹ • g_i` is unbiased for `empMean g` with exact variance
     `n⁻² ∑ ‖g_i‖² / p_i - ‖empMean g‖²`.
   - `importance_sampling_cauchy_schwarz_opt`: exact lower bound `(∑ w_i)² ≤ ∑ w_i² / p_i`
     with **equality iff `∀ i, p_i = w_i / ∑ w_j`** (when `∀ i, w_i > 0`).
   - `optimal_smoothness_importance_prob`: `p_i* = L_i / ∑ L_j` yields effective smoothness
     `L_eff = L̄ = (1/n) ∑ L_i`, strictly beating uniform `L_rms = √((1/n) ∑ L_i²)` whenever `L`
     is non-constant.
   - `optimal_grad_norm_importance_prob`: `p_i* = ‖g_i‖ / ∑ ‖g_j‖` uniquely minimizes exact
     gradient-estimator variance whenever `∀ i, g_i ≠ 0`.

2. **Importance-Weighted `SVRG` & Non-Convex Stationary Convergence (Reddi et al. 2016)**:
   - `svrgGrad_unbiased`, `svrgGrad_var_le`, `svrgGrad_second_moment_le`: exact variance bound
     `𝔼_p[‖v_i(x, x̃) - ∇f(x)‖²] ≤ leffSq n p L * ‖x - x̃‖²` (depends on `‖x - x̃‖²`, **NOT** `σ²`!).
   - Recursive exact expectation `svrgInnerExp`, `svrgInnerSumExp`, `svrgMultiEpochSumExp` over
     ALL `(n^m)^K` stochastic trajectories (zero measure-theory overhead).
   - `svrg_inner_lyapunov_ind`: exact backward Lyapunov `c_0 = 0`,
     `c_{r+1} = c_r (1 + η β + η² L_eff²) + L_f η² L_eff² / 2`, proved with linear bound
     `c_r ≤ L_eff / (64 k)` for ALL `r ≤ k³` under `β = L_eff / k`, `η = 1 / (8 L_eff k²)`.
   - `svrg_nonconvex_stationary_rate`: for ALL `n, k, K ≥ 1`, `m = k³`, arbitrary non-convex
     `L_f`-smooth `f` with `L_i`-Lipschitz component gradients and `L_f ≤ L_eff`:
     `𝔼[‖∇f(x_out)‖²] ≤ 16 L_eff (f(x̃_0) - f_*) / (K k)` (setting `k = ⌈n^{1/3}⌉` gives
     `O(n + n^{2/3} / ε)` stochastic-gradient complexity!).

3. **Non-Convex `μ`-PL Restarted `SVRG` Global Linear Convergence (Zero Noise Floor)**:
   - `svrg_nonconvex_pl_super_epoch_contraction` & `svrg_nonconvex_pl_global_linear_conv`:
     for ANY `μ`-PL `f` (NO convexity, NO interpolation `σ² = 0` needed!), taking
     `K ≥ 16 L_eff / (μ k)` epochs of length `m = k³` per super-epoch at constant step size
     `η = 1 / (8 L_eff k²)` proves exact geometric decay over ALL `((n^m)^K)^R` trajectories:
     **`𝔼[f(x̃_R) - f_*] ≤ (1/2)^R (f(x̃_0) - f_*)`**!
   - `svrg_optimal_importance_vs_uniform`: using `p* = L_i / ∑ L_j` shrinks `L_eff` from `L_rms`
     to `L̄`, reducing both the stationary bound and the restart count `K`.

4. **Concrete Witnesses & Separation (`o56_importance_svrg_witness`)**:
   - `n = 2, L = ![100, 1]`: optimal `p* = ![100/101, 1/101]` (`L_eff² = 10201/4`) beats uniform
     (`10001/2`) and crushes inverse `p_inv = ![1/101, 100/101]` (`101000101/400`, `> 99×` worse!).
   - Strictly non-convex, **non-interpolated (`σ² = 1 > 0` at `x* = 0`!)**, unequal-smoothness
     (`L₀ = 27, L₁ = 3`) finite sum `f₀(x) = 9 nonconvexPLObj x + x`,
     `f₁(x) = nonconvexPLObj x - x` (`f(x) = 5 nonconvexPLObj x`, `L_f = 15, μ = 5/27`):
     optimal `p* = ![9/10, 1/10]` achieves `L_eff = 15 < √369 = L_rms`, and restarted `SVRG` at
     constant `η = 1/120` drives **`𝔼[f(x̃_R)] ≤ (1/2)^R f(x̃_0) → 0`** for ALL `R : ℕ`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian.O49NonQuadCritBatch

namespace TheoryLab.NNSubRiemannian.O56ImportanceSVRG

/-! ### 1. Weighted Finite-Sum Expectations & Optimal Importance Sampling -/

/-- Strictly positive discrete probability vector on `Fin n`. -/
def IsProbVec {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < p i) ∧ ∑ i : Fin n, p i = 1

/-- Weighted scalar expectation `∑ p_i φ_i`. -/
def wExpect {n : ℕ} (p : Fin n → ℝ) (φ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i * φ i

/-- Weighted vector expectation `∑ p_i • φ_i`. -/
def wExpectVec {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ}
    (p : Fin n → ℝ) (φ : Fin n → E) : E :=
  ∑ i : Fin n, p i • φ i

/-- Uniform probability vector on `Fin n`. -/
noncomputable def unifProb (n : ℕ) : Fin n → ℝ :=
  fun _ => (n : ℝ)⁻¹

lemma isProbVec_unifProb {n : ℕ} (hn : 1 ≤ n) : IsProbVec (unifProb n) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun _ => inv_pos.mpr hpos, ?_⟩
  simp [unifProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hpos.ne']

lemma wExpect_const {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (c : ℝ) :
    wExpect p (fun _ => c) = c := by
  unfold wExpect; rw [← Finset.sum_mul, hp.2, one_mul]

lemma wExpect_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    {φ₁ φ₂ : Fin n → ℝ} (h : ∀ i, φ₁ i ≤ φ₂ i) :
    wExpect p φ₁ ≤ wExpect p φ₂ :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)

lemma wExpect_add {n : ℕ} (p φ₁ φ₂ : Fin n → ℝ) :
    wExpect p (fun i => φ₁ i + φ₂ i) = wExpect p φ₁ + wExpect p φ₂ := by
  unfold wExpect; simp only [mul_add, Finset.sum_add_distrib]

lemma wExpect_sub {n : ℕ} (p φ₁ φ₂ : Fin n → ℝ) :
    wExpect p (fun i => φ₁ i - φ₂ i) = wExpect p φ₁ - wExpect p φ₂ := by
  unfold wExpect; simp only [mul_sub, Finset.sum_sub_distrib]

lemma wExpect_const_mul {n : ℕ} (p : Fin n → ℝ) (c : ℝ) (φ : Fin n → ℝ) :
    wExpect p (fun i => c * φ i) = c * wExpect p φ := by
  unfold wExpect; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma wExpect_inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (p : Fin n → ℝ) (φ : Fin n → E) (u : E) :
    wExpect p (fun i => inner ℝ (φ i) u) = inner ℝ (wExpectVec p φ) u := by
  unfold wExpect wExpectVec
  rw [sum_inner]
  exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm

/-- Exact Pythagorean variance identity under any discrete probability vector `p`. -/
lemma wExpect_var_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (φ : Fin n → E) :
    wExpect p (fun i => ‖φ i - wExpectVec p φ‖ ^ 2) =
      wExpect p (fun i => ‖φ i‖ ^ 2) - ‖wExpectVec p φ‖ ^ 2 := by
  set μ := wExpectVec p φ
  have hexp : ∀ i : Fin n, ‖φ i - μ‖ ^ 2 = ‖φ i‖ ^ 2 - 2 * inner ℝ (φ i) μ + ‖μ‖ ^ 2 := fun i =>
    norm_sub_sq_real (φ i) μ
  calc wExpect p (fun i => ‖φ i - μ‖ ^ 2)
      = wExpect p (fun i => ‖φ i‖ ^ 2 - 2 * inner ℝ (φ i) μ + ‖μ‖ ^ 2) := by
          unfold wExpect; exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [hexp i]
    _ = wExpect p (fun i => ‖φ i‖ ^ 2) - 2 * wExpect p (fun i => inner ℝ (φ i) μ) +
          wExpect p (fun _ => ‖μ‖ ^ 2) := by
          rw [wExpect_add, wExpect_sub, wExpect_const_mul]
    _ = wExpect p (fun i => ‖φ i‖ ^ 2) - 2 * inner ℝ μ μ + ‖μ‖ ^ 2 := by
          rw [wExpect_inner_right, wExpect_const hp]
    _ = wExpect p (fun i => ‖φ i‖ ^ 2) - ‖μ‖ ^ 2 := by
          rw [real_inner_self_eq_norm_sq]; ring

/-- Unbiasedness of the importance-weighted empirical-mean estimator `(n p_i)⁻¹ • g_i`. -/
theorem importance_estimator_unbiased {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ≠ 0) (g : Fin n → E) :
    wExpectVec p (fun i => ((n : ℝ) * p i)⁻¹ • g i) = empMean g := by
  unfold wExpectVec empMean
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (hp i), one_mul]

/-- Exact variance of the importance-weighted estimator `(n p_i)⁻¹ • g_i`. -/
theorem importance_var_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p) (g : Fin n → E) :
    wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) =
      (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, ‖g i‖ ^ 2 / p i) - ‖empMean g‖ ^ 2 := by
  have hpne : ∀ i, p i ≠ 0 := fun i => (hp.1 i).ne'
  have hmean := importance_estimator_unbiased hpne g
  rw [← hmean, wExpect_var_eq hp, hmean]
  congr 1
  unfold wExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : 0 < p i := hp.1 i
  have hnn : 0 ≤ ((n : ℝ) * p i)⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) hpi.le)
  dsimp only
  rw [norm_smul, Real.norm_of_nonneg hnn, mul_pow, mul_inv_rev, mul_pow]
  field_simp [hpne i]

/-- **Exact Cauchy–Schwarz Importance-Sampling Optimality & Uniqueness**:
for any nonnegative weights `w : Fin n → ℝ` with `S = ∑ w_i > 0` and any positive
probability vector `p`, `S² ≤ ∑ w_i² / p_i`, with equality iff `∀ i, p_i = w_i / S`. -/
theorem importance_sampling_cauchy_schwarz_opt {n : ℕ} (w p : Fin n → ℝ)
    (hp : IsProbVec p) :
    let S := ∑ i : Fin n, w i
    S ^ 2 ≤ (∑ i : Fin n, w i ^ 2 / p i) ∧
    ((∑ i : Fin n, w i ^ 2 / p i) = S ^ 2 ↔ ∀ i : Fin n, p i * S = w i) := by
  intro S
  have hgap : (∑ i : Fin n, w i ^ 2 / p i) - S ^ 2 =
      ∑ i : Fin n, p i * (w i / p i - S) ^ 2 := by
    have hterm : ∀ i : Fin n, p i * (w i / p i - S) ^ 2 =
        w i ^ 2 / p i - 2 * S * w i + S ^ 2 * p i := fun i => by
      have hpne : p i ≠ 0 := (hp.1 i).ne'
      field_simp [hpne]; ring
    calc (∑ i : Fin n, w i ^ 2 / p i) - S ^ 2
        = (∑ i : Fin n, w i ^ 2 / p i) - 2 * S * (∑ i : Fin n, w i) + S ^ 2 * (∑ i : Fin n, p i) := by
            rw [hp.2]; dsimp only [S]; ring
      _ = ∑ i : Fin n, (w i ^ 2 / p i - 2 * S * w i + S ^ 2 * p i) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = ∑ i : Fin n, p i * (w i / p i - S) ^ 2 :=
            Finset.sum_congr rfl fun i _ => (hterm i).symm
  have hnn : ∀ i : Fin n, 0 ≤ p i * (w i / p i - S) ^ 2 := fun i =>
    mul_nonneg (hp.1 i).le (sq_nonneg _)
  have hsum_nn : 0 ≤ ∑ i : Fin n, p i * (w i / p i - S) ^ 2 :=
    Finset.sum_nonneg fun i _ => hnn i
  refine ⟨by linarith, ?_⟩
  constructor
  · intro heq
    have h0 : ∑ i : Fin n, p i * (w i / p i - S) ^ 2 = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).mp h0
    intro i
    have hi := hall i (Finset.mem_univ i)
    have hsq0 : (w i / p i - S) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (hp.1 i).ne'
    have hdiv : w i / p i = S := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hpne : p i ≠ 0 := (hp.1 i).ne'
    calc p i * S = p i * (w i / p i) := by rw [hdiv]
      _ = w i := mul_div_cancel₀ (w i) hpne
  · intro hall
    have h0 : ∑ i : Fin n, p i * (w i / p i - S) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hdiv : w i / p i = S := (div_eq_iff (hp.1 i).ne').mpr (by linarith [hall i])
        simp [hdiv]
    linarith

/-- Optimal importance distribution `p_i* = w_i / ∑ w_j`. -/
noncomputable def optProb {n : ℕ} (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w i / ∑ j : Fin n, w j

lemma isProbVec_optProb {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hn : 1 ≤ n) :
    IsProbVec (optProb w) := by
  have hS : 0 < ∑ j : Fin n, w j :=
    Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨fun i => div_pos (hw i) hS, ?_⟩
  unfold optProb; rw [← Finset.sum_div, div_self hS.ne']

/-- Effective squared smoothness constant `L_eff² = n⁻² ∑ L_i² / p_i`. -/
noncomputable def leffSq (n : ℕ) (p L : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, L i ^ 2 / p i

/-- Effective smoothness constant `L_eff = √(leffSq n p L)`. -/
noncomputable def leff (n : ℕ) (p L : Fin n → ℝ) : ℝ :=
  Real.sqrt (leffSq n p L)

lemma leffSq_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (L : Fin n → ℝ) :
    0 ≤ leffSq n p L :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hp i))

lemma leff_sq {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (L : Fin n → ℝ) :
    leff n p L ^ 2 = leffSq n p L :=
  Real.sq_sqrt (leffSq_nonneg hp L)

lemma leffSq_unif {n : ℕ} (hn : 1 ≤ n) (L : Fin n → ℝ) :
    leffSq n (unifProb n) L = (n : ℝ)⁻¹ * ∑ i : Fin n, L i ^ 2 := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold leffSq unifProb
  simp only [div_inv_eq_mul, ← Finset.sum_mul]
  field_simp [hpos.ne']

/-- **Optimal Smoothness Importance Sampling (`p* = L_i / ∑ L_j`)**:
achieves exact `L_eff = L̄ = (1/n) ∑ L_i`, globally minimizes `leffSq n p L` with strict
uniqueness, and strictly beats uniform sampling `L_rms` whenever `L` is non-constant! -/
theorem optimal_smoothness_importance_prob {n : ℕ} (hn : 1 ≤ n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 < L i) :
    let Lbar := (n : ℝ)⁻¹ * ∑ i : Fin n, L i
    IsProbVec (optProb L) ∧
    leffSq n (optProb L) L = Lbar ^ 2 ∧
    leff n (optProb L) L = Lbar ∧
    (∀ p : Fin n → ℝ, IsProbVec p →
      Lbar ^ 2 ≤ leffSq n p L ∧ (leffSq n p L = Lbar ^ 2 ↔ p = optProb L)) ∧
    leffSq n (optProb L) L ≤ leffSq n (unifProb n) L ∧
    ((∃ i j : Fin n, L i ≠ L j) → leffSq n (optProb L) L < leffSq n (unifProb n) L) := by
  intro Lbar
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS : 0 < ∑ i : Fin n, L i :=
    Finset.sum_pos (fun i _ => hL i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hopt_prob : IsProbVec (optProb L) := isProbVec_optProb hL hn
  have hopt_eq : leffSq n (optProb L) L = Lbar ^ 2 := by
    have hsum : ∑ i : Fin n, L i ^ 2 / optProb L i = (∑ i : Fin n, L i) ^ 2 := by
      have hterm : ∀ i : Fin n, L i ^ 2 / optProb L i = L i * (∑ j : Fin n, L j) := fun i => by
        unfold optProb; field_simp [(hL i).ne', hS.ne']
      calc ∑ i : Fin n, L i ^ 2 / optProb L i
          = ∑ i : Fin n, L i * (∑ j : Fin n, L j) := Finset.sum_congr rfl fun i _ => hterm i
        _ = (∑ i : Fin n, L i) ^ 2 := by rw [← Finset.sum_mul, sq]
    unfold leffSq; rw [hsum]; dsimp only [Lbar]; ring
  have hLbar_nn : 0 ≤ Lbar := mul_nonneg (inv_nonneg.mpr hpos.le) hS.le
  have hleff_eq : leff n (optProb L) L = Lbar := by
    unfold leff; rw [hopt_eq, Real.sqrt_sq hLbar_nn]
  have hmin : ∀ p : Fin n → ℝ, IsProbVec p →
      Lbar ^ 2 ≤ leffSq n p L ∧ (leffSq n p L = Lbar ^ 2 ↔ p = optProb L) := fun p hp => by
    obtain ⟨hle, hiff⟩ := importance_sampling_cauchy_schwarz_opt L p hp
    have hmul_eq : Lbar ^ 2 = (n : ℝ)⁻¹ ^ 2 * (∑ i : Fin n, L i) ^ 2 := by
      dsimp only [Lbar]; ring
    refine ⟨by rw [hmul_eq]; exact mul_le_mul_of_nonneg_left hle (sq_nonneg _), ?_⟩
    rw [hmul_eq]
    unfold leffSq
    rw [mul_right_inj' (pow_ne_zero 2 (inv_ne_zero hpos.ne')), hiff]
    constructor
    · intro h; funext i; unfold optProb; exact (eq_div_iff hS.ne').mpr (h i)
    · intro h; rw [h]; intro i; unfold optProb; exact div_mul_cancel₀ _ hS.ne'
  have hunif_le : leffSq n (optProb L) L ≤ leffSq n (unifProb n) L := by
    rw [hopt_eq]; exact (hmin (unifProb n) (isProbVec_unifProb hn)).1
  have hstrict : (∃ i j : Fin n, L i ≠ L j) → leffSq n (optProb L) L < leffSq n (unifProb n) L := by
    rintro ⟨i, j, hij⟩
    refine lt_of_le_of_ne hunif_le fun heq => ?_
    rw [hopt_eq] at heq
    have hpeq := ((hmin (unifProb n) (isProbVec_unifProb hn)).2).mp heq.symm
    have hi : (n : ℝ)⁻¹ = L i / ∑ k : Fin n, L k := congr_fun hpeq i
    have hj : (n : ℝ)⁻¹ = L j / ∑ k : Fin n, L k := congr_fun hpeq j
    have hdiv : L i / ∑ k : Fin n, L k = L j / ∑ k : Fin n, L k := hi.symm.trans hj
    exact hij ((div_left_inj' hS.ne').mp hdiv)
  exact ⟨hopt_prob, hopt_eq, hleff_eq, hmin, hunif_le, hstrict⟩

/-- **Optimal Gradient-Norm Importance Sampling (`p* = ‖g_i‖ / ∑ ‖g_j‖`)**:
globally and uniquely minimizes exact estimator variance whenever `∀ i, g_i ≠ 0`. -/
theorem optimal_grad_norm_importance_prob {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (g : Fin n → E) (hg : ∀ i, g i ≠ 0) :
    let w : Fin n → ℝ := fun i => ‖g i‖
    IsProbVec (optProb w) ∧
    ∀ p : Fin n → ℝ, IsProbVec p →
      wExpect (optProb w) (fun i => ‖((n : ℝ) * optProb w i)⁻¹ • g i - empMean g‖ ^ 2) ≤
      wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) ∧
      (wExpect p (fun i => ‖((n : ℝ) * p i)⁻¹ • g i - empMean g‖ ^ 2) =
       wExpect (optProb w) (fun i => ‖((n : ℝ) * optProb w i)⁻¹ • g i - empMean g‖ ^ 2) ↔
       p = optProb w) := by
  intro w
  have hw : ∀ i, 0 < w i := fun i => norm_pos_iff.mpr (hg i)
  have hopt := optimal_smoothness_importance_prob hn w hw
  refine ⟨hopt.1, fun p hp => ?_⟩
  rw [importance_var_exact hopt.1 g, importance_var_exact hp g]
  change leffSq n (optProb w) w - ‖empMean g‖ ^ 2 ≤ leffSq n p w - ‖empMean g‖ ^ 2 ∧
    (leffSq n p w - ‖empMean g‖ ^ 2 = leffSq n (optProb w) w - ‖empMean g‖ ^ 2 ↔ p = optProb w)
  rw [hopt.2.1]
  have h := hopt.2.2.2.1 p hp
  exact ⟨by linarith [h.1], by constructor <;> intro hh <;> [exact h.2.mp (by linarith); linarith [h.2.mpr hh]]⟩

/-! ### 2. Importance-Weighted `SVRG` & Non-Convex Stationary Convergence -/

section SVRG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Global `L`-Lipschitz gradient condition in any real inner product space `E`. -/
def IsGradLip (L : ℝ) (grad : E → E) : Prop :=
  ∀ x y : E, ‖grad x - grad y‖ ≤ L * ‖x - y‖

/-- `L_i`-Lipschitz component gradients imply `L̄`-Lipschitz empirical mean gradient. -/
lemma isGradLip_empMean {n : ℕ} (grad : Fin n → E → E) (L : Fin n → ℝ)
    (hLip : ∀ i : Fin n, IsGradLip (L i) (grad i)) :
    IsGradLip ((n : ℝ)⁻¹ * ∑ i : Fin n, L i) (fun x => empMean (fun i => grad i x)) := by
  intro x y
  unfold empMean
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
    ← Finset.sum_sub_distrib, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
  calc ‖∑ i : Fin n, (grad i x - grad i y)‖
      ≤ ∑ i : Fin n, ‖grad i x - grad i y‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, L i * ‖x - y‖ := Finset.sum_le_sum fun i _ => hLip i x y
    _ = (∑ i : Fin n, L i) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm

/-- `L`-Lipschitz gradient implies `L`-smoothness (`O49.IsLSmooth`) on `ℝ` via 1D MVT. -/
lemma isLSmooth_real_of_isGradLip {L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hLip : IsGradLip L f') :
    IsLSmooth L f f' := by
  intro x y
  let h : ℝ → ℝ := fun t => f t - f x - f' x * (t - x) - (L / 2) * (t - x) ^ 2
  have hh : ∀ t, HasDerivAt h (f' t - f' x - L * (t - x)) t := fun t => by
    have h1 := (hf t).sub_const (f x)
    have h2 : HasDerivAt (fun s : ℝ => f' x * (s - x)) (f' x) t := by
      simpa [mul_one] using ((hasDerivAt_id t).sub_const x).const_mul (f' x)
    have h3 : HasDerivAt (fun s : ℝ => (L / 2) * (s - x) ^ 2) (L * (t - x)) t := by
      have hd := (((hasDerivAt_id t).sub_const x).pow 2).const_mul (L / 2)
      refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one, id_eq]; ring
    exact (h1.sub h2).sub h3
  have hhy : h y ≤ h x := by
    rcases le_total x y with hxy | hyx
    · refine antitoneOn_of_deriv_nonpos (convex_Ici x)
        (fun s _ => (hh s).continuousAt.continuousWithinAt)
        (fun s _ => (hh s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) Set.left_mem_Ici hxy hxy
      rw [(hh s).deriv]
      have hxs : 0 ≤ s - x := sub_nonneg.mpr (interior_subset hs)
      have hbd := hLip s x
      simp only [Real.norm_eq_abs, abs_of_nonneg hxs] at hbd
      linarith [(abs_le.mp hbd).2]
    · refine monotoneOn_of_deriv_nonneg (convex_Iic x)
        (fun s _ => (hh s).continuousAt.continuousWithinAt)
        (fun s _ => (hh s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) hyx Set.right_mem_Iic hyx
      rw [(hh s).deriv]
      have hxs : s - x ≤ 0 := sub_nonpos.mpr (le_of_lt (by simpa [interior_Iic] using hs))
      have hbd := hLip s x
      simp only [Real.norm_eq_abs, abs_of_nonpos hxs] at hbd
      linarith [(abs_le.mp hbd).1]
  have hhx : h x = 0 := by simp [h]
  have hinner : inner ℝ (f' x) (y - x) = f' x * (y - x) := by simp [mul_comm]
  have hnorm : ‖y - x‖ ^ 2 = (y - x) ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
  rw [hinner, hnorm]; dsimp only [h] at hhy hhx; linarith

/-- Importance-weighted `SVRG` gradient estimator at `(x, xTilde)`. -/
noncomputable def svrgGrad {n : ℕ} (p : Fin n → ℝ) (grad : Fin n → E → E)
    (x xTilde : E) (i : Fin n) : E :=
  ((n : ℝ) * p i)⁻¹ • (grad i x - grad i xTilde) + empMean (fun j => grad j xTilde)

/-- One importance-weighted `SVRG` step. -/
noncomputable def svrgStep {n : ℕ} (η : ℝ) (p : Fin n → ℝ) (grad : Fin n → E → E)
    (x xTilde : E) (i : Fin n) : E :=
  x - η • svrgGrad p grad x xTilde i

/-- Exact unbiasedness of `svrgGrad` for `∇f(x) = empMean (grad · x)`. -/
theorem svrgGrad_unbiased {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (x xTilde : E) :
    wExpectVec p (svrgGrad p grad x xTilde) = empMean (fun j => grad j x) := by
  have hne : ∀ i, p i ≠ 0 := fun i => (hp.1 i).ne'
  calc wExpectVec p (svrgGrad p grad x xTilde)
      = wExpectVec p (fun i => ((n : ℝ) * p i)⁻¹ • (grad i x - grad i xTilde)) +
          wExpectVec p (fun _ => empMean (fun j => grad j xTilde)) := by
          unfold svrgGrad wExpectVec; simp only [smul_add, Finset.sum_add_distrib]
    _ = empMean (fun i => grad i x - grad i xTilde) + empMean (fun j => grad j xTilde) := by
          rw [importance_estimator_unbiased hne]
          congr 1; change ∑ i : Fin n, p i • empMean (fun j => grad j xTilde) = _
          rw [← Finset.sum_smul, hp.2, one_smul]
    _ = empMean (fun j => grad j x) := by
          unfold empMean; rw [← smul_add, ← Finset.sum_add_distrib]
          congr 1; exact Finset.sum_congr rfl fun j _ => sub_add_cancel _ _

/-- Exact `σ`-free variance bound of `svrgGrad`:
`𝔼_p[‖v_i(x, x̃) - ∇f(x)‖²] ≤ leffSq n p L * ‖x - x̃‖²`. -/
theorem svrgGrad_var_le {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i, IsGradLip (L i) (grad i)) (x xTilde : E) :
    wExpect p (fun i => ‖svrgGrad p grad x xTilde i - empMean (fun j => grad j x)‖ ^ 2) ≤
      leffSq n p L * ‖x - xTilde‖ ^ 2 := by
  set δ := fun i : Fin n => grad i x - grad i xTilde
  set ξ := fun i : Fin n => ((n : ℝ) * p i)⁻¹ • δ i
  have hne : ∀ i, p i ≠ 0 := fun i => (hp.1 i).ne'
  have hμδ : wExpectVec p ξ = empMean δ := importance_estimator_unbiased hne δ
  have hdiff : ∀ i : Fin n,
      svrgGrad p grad x xTilde i - empMean (fun j => grad j x) = ξ i - wExpectVec p ξ := fun i => by
    have hmean_sub : empMean δ = empMean (fun j => grad j x) - empMean (fun j => grad j xTilde) := by
      unfold empMean δ; rw [Finset.sum_sub_distrib, smul_sub]
    rw [hμδ, hmean_sub]; unfold svrgGrad ξ; abel
  calc wExpect p (fun i => ‖svrgGrad p grad x xTilde i - empMean (fun j => grad j x)‖ ^ 2)
      = wExpect p (fun i => ‖ξ i - wExpectVec p ξ‖ ^ 2) := by
          unfold wExpect; exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [hdiff i]
    _ = wExpect p (fun i => ‖ξ i‖ ^ 2) - ‖wExpectVec p ξ‖ ^ 2 := wExpect_var_eq hp ξ
    _ ≤ wExpect p (fun i => ‖ξ i‖ ^ 2) := by linarith [sq_nonneg ‖wExpectVec p ξ‖]
    _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ‖δ i‖ ^ 2 / p i := by
          unfold wExpect ξ
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hnn : 0 ≤ ((n : ℝ) * p i)⁻¹ := inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg n) (hp.1 i).le)
          dsimp only [ξ]
          rw [norm_smul, Real.norm_of_nonneg hnn, mul_pow, mul_inv_rev, mul_pow]
          field_simp [hne i]
    _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, (L i ^ 2 * ‖x - xTilde‖ ^ 2) / p i := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (sq_nonneg _)
          refine div_le_div_of_nonneg_right ?_ (hp.1 i).le
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hLip i x xTilde) 2
          rwa [mul_pow] at h1
    _ = leffSq n p L * ‖x - xTilde‖ ^ 2 := by
          unfold leffSq
          rw [mul_assoc, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact second-moment bound `𝔼_p[‖v_i‖²] ≤ ‖∇f(x)‖² + leffSq n p L * ‖x - x̃‖²`. -/
theorem svrgGrad_second_moment_le {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    (grad : Fin n → E → E) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hLip : ∀ i, IsGradLip (L i) (grad i)) (x xTilde : E) :
    wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) ≤
      ‖empMean (fun j => grad j x)‖ ^ 2 + leffSq n p L * ‖x - xTilde‖ ^ 2 := by
  have hvar := wExpect_var_eq hp (svrgGrad p grad x xTilde)
  rw [svrgGrad_unbiased hp] at hvar
  have hbd := svrgGrad_var_le hp grad L hL hLip x xTilde
  linarith

end SVRG

section SVRGTree

variable {E : Type*}

/-- Recursive exact expectation of `φ(x_r)` over all `n^r` inner-loop trajectories. -/
noncomputable def svrgInnerExp {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (xTilde : E) : ℕ → (E → ℝ) → E → ℝ
  | 0, φ, x => φ x
  | r + 1, φ, x => wExpect p (fun i => svrgInnerExp p step xTilde r φ (step x xTilde i))

/-- Recursive exact expectation of `∑_{t=0}^{r-1} φ(x_t)` over all `n^r` inner-loop trajectories. -/
noncomputable def svrgInnerSumExp {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (xTilde : E) : ℕ → (E → ℝ) → E → ℝ
  | 0, _, _ => 0
  | r + 1, φ, x => φ x + wExpect p (fun i => svrgInnerSumExp p step xTilde r φ (step x xTilde i))

/-- Recursive exact expectation of `∑_{s<K} ∑_{t<m} φ(x_t^s)` over all `(n^m)^K` trajectories. -/
noncomputable def svrgMultiEpochSumExp {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (m : ℕ) : ℕ → (E → ℝ) → E → ℝ
  | 0, _, _ => 0
  | K + 1, φ, xTilde =>
      svrgInnerSumExp p step xTilde m φ xTilde +
      svrgInnerExp p step xTilde m (svrgMultiEpochSumExp p step m K φ) xTilde

/-- Recursive exact expectation of `φ(x̃_K)` at the end of `K` epochs (snapshot `x̃_{s+1} = x_m^s`). -/
noncomputable def svrgMultiEpochEndExp {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (m : ℕ) : ℕ → (E → ℝ) → E → ℝ
  | 0, φ, xTilde => φ xTilde
  | K + 1, φ, xTilde =>
      svrgInnerExp p step xTilde m (svrgMultiEpochEndExp p step m K φ) xTilde

/-- Exact expectation of `φ(x̃_out)` after `R` super-epochs of Option-II restart (uniformly sampling
one iterate `x̃_{r+1}` from all `K m` iterates of super-epoch `r`). -/
noncomputable def svrgRestartExp {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (m K : ℕ) : ℕ → (E → ℝ) → E → ℝ
  | 0, φ, xTilde => φ xTilde
  | R + 1, φ, xTilde =>
      ((K * m : ℕ) : ℝ)⁻¹ *
        svrgMultiEpochSumExp p step m K (svrgRestartExp p step m K R φ) xTilde

lemma svrgInnerExp_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (step : E → E → Fin n → E) (xTilde : E) :
    ∀ r {φ₁ φ₂ : E → ℝ}, (∀ x, φ₁ x ≤ φ₂ x) →
      ∀ x, svrgInnerExp p step xTilde r φ₁ x ≤ svrgInnerExp p step xTilde r φ₂ x
  | 0, _, _, h, x => h x
  | r + 1, _, _, h, x =>
      wExpect_mono hp fun i => svrgInnerExp_mono hp step xTilde r h (step x xTilde i)

lemma svrgInnerSumExp_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (step : E → E → Fin n → E) (xTilde : E) :
    ∀ r {φ₁ φ₂ : E → ℝ}, (∀ x, φ₁ x ≤ φ₂ x) →
      ∀ x, svrgInnerSumExp p step xTilde r φ₁ x ≤ svrgInnerSumExp p step xTilde r φ₂ x
  | 0, _, _, _, _ => le_rfl
  | r + 1, _, _, h, x =>
      add_le_add (h x) (wExpect_mono hp fun i =>
        svrgInnerSumExp_mono hp step xTilde r h (step x xTilde i))

lemma svrgInnerSumExp_const_mul {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (xTilde : E) (c : ℝ) :
    ∀ r (φ : E → ℝ) x,
      svrgInnerSumExp p step xTilde r (fun y => c * φ y) x =
        c * svrgInnerSumExp p step xTilde r φ x
  | 0, _, _ => by simp [svrgInnerSumExp]
  | r + 1, φ, x => by
      simp only [svrgInnerSumExp, svrgInnerSumExp_const_mul p step xTilde c r φ,
        wExpect_const_mul, mul_add]

lemma svrgMultiEpochSumExp_mono {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (step : E → E → Fin n → E) (m : ℕ) :
    ∀ K {φ₁ φ₂ : E → ℝ}, (∀ x, φ₁ x ≤ φ₂ x) →
      ∀ x, svrgMultiEpochSumExp p step m K φ₁ x ≤ svrgMultiEpochSumExp p step m K φ₂ x
  | 0, _, _, _, _ => le_rfl
  | K + 1, _, _, h, x =>
      add_le_add (svrgInnerSumExp_mono hp step x m h x)
        (svrgInnerExp_mono hp step x m (svrgMultiEpochSumExp_mono hp step m K h) x)

lemma svrgInnerExp_add {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E) (xTilde : E) :
    ∀ r (φ₁ φ₂ : E → ℝ) x,
      svrgInnerExp p step xTilde r (fun y => φ₁ y + φ₂ y) x =
        svrgInnerExp p step xTilde r φ₁ x + svrgInnerExp p step xTilde r φ₂ x
  | 0, _, _, _ => rfl
  | r + 1, φ₁, φ₂, x => by
      simp only [svrgInnerExp, svrgInnerExp_add p step xTilde r φ₁ φ₂, wExpect_add]

lemma svrgInnerExp_const_mul {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (xTilde : E) (c : ℝ) :
    ∀ r (φ : E → ℝ) x,
      svrgInnerExp p step xTilde r (fun y => c * φ y) x =
        c * svrgInnerExp p step xTilde r φ x
  | 0, _, _ => rfl
  | r + 1, φ, x => by
      simp only [svrgInnerExp, svrgInnerExp_const_mul p step xTilde c r φ, wExpect_const_mul]

lemma svrgMultiEpochSumExp_const_mul {n : ℕ} (p : Fin n → ℝ) (step : E → E → Fin n → E)
    (m : ℕ) (c : ℝ) :
    ∀ K (φ : E → ℝ) x,
      svrgMultiEpochSumExp p step m K (fun y => c * φ y) x =
        c * svrgMultiEpochSumExp p step m K φ x
  | 0, _, _ => by simp [svrgMultiEpochSumExp]
  | K + 1, φ, x => by
      have hfun : svrgMultiEpochSumExp p step m K (fun y => c * φ y) =
          fun y => c * svrgMultiEpochSumExp p step m K φ y :=
        funext fun y => svrgMultiEpochSumExp_const_mul p step m c K φ y
      simp only [svrgMultiEpochSumExp, hfun,
        svrgInnerSumExp_const_mul p step x c m φ x,
        svrgInnerExp_const_mul p step x c m, mul_add]

end SVRGTree

section SVRG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Backward Lyapunov sequence `c_0 = 0`, `c_{r+1} = c_r (1 + η β + η² L_eff²) + L_f η² L_eff² / 2`. -/
noncomputable def svrgLyapC (L_f L_effSq η β : ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => svrgLyapC L_f L_effSq η β r * (1 + η * β + η ^ 2 * L_effSq) +
      L_f * η ^ 2 * L_effSq / 2

lemma svrgLyapC_nonneg {L_f L_effSq η β : ℝ} (hLf : 0 ≤ L_f) (hLeff : 0 ≤ L_effSq)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) : ∀ r, 0 ≤ svrgLyapC L_f L_effSq η β r
  | 0 => le_rfl
  | r + 1 => by
      have ih := svrgLyapC_nonneg hLf hLeff hη hβ r
      unfold svrgLyapC; positivity

/-- **Exact Linear Upper Bound on `svrgLyapC`**:
for `β = L_eff / k`, `η = 1 / (8 L_eff k²)`, `L_f ≤ L_eff`, and ALL `r ≤ k³`,
`c_r ≤ (L_eff / (64 k⁴)) * r ≤ L_eff / (64 k)` — zero exponentials! -/
lemma svrgLyapC_linear_bound {L_f L_eff : ℝ} (hLeff_pos : 0 < L_eff)
    (hLf_le : L_f ≤ L_eff) {k : ℕ} (hk : 1 ≤ k) :
    let β := L_eff / (k : ℝ)
    let η := 1 / (8 * L_eff * (k : ℝ) ^ 2)
    ∀ r : ℕ, r ≤ k ^ 3 →
      svrgLyapC L_f (L_eff ^ 2) η β r ≤ (L_eff / (64 * (k : ℝ) ^ 4)) * (r : ℝ) := by
  intro β η r
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hα : η * β + η ^ 2 * L_eff ^ 2 ≤ 9 / (64 * (k : ℝ) ^ 3) := by
    have h1 : η * β = 1 / (8 * (k : ℝ) ^ 3) := by
      dsimp only [η, β]; field_simp [hLeff_pos.ne', hk_pos.ne']
    have h2 : η ^ 2 * L_eff ^ 2 = 1 / (64 * (k : ℝ) ^ 4) := by
      dsimp only [η]; field_simp [hLeff_pos.ne', hk_pos.ne']; ring
    rw [h1, h2]
    have hle : 1 / (64 * (k : ℝ) ^ 4) ≤ 1 / (64 * (k : ℝ) ^ 3) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := by
        rw [show (k : ℝ) ^ 4 = (k : ℝ) ^ 3 * (k : ℝ) by ring]; nlinarith [pow_pos hk_pos 3]
      linarith
    linarith [show 1 / (8 * (k : ℝ) ^ 3) + 1 / (64 * (k : ℝ) ^ 3) = 9 / (64 * (k : ℝ) ^ 3) by ring]
  have hb : L_f * η ^ 2 * L_eff ^ 2 / 2 ≤ L_eff / (128 * (k : ℝ) ^ 4) := by
    have h2 : η ^ 2 * L_eff ^ 2 = 1 / (64 * (k : ℝ) ^ 4) := by
      dsimp only [η]; field_simp [hLeff_pos.ne', hk_pos.ne']; ring
    rw [mul_assoc, h2]
    calc L_f * (1 / (64 * (k : ℝ) ^ 4)) / 2
        ≤ L_eff * (1 / (64 * (k : ℝ) ^ 4)) / 2 := by
            have := mul_le_mul_of_nonneg_right hLf_le (by positivity : 0 ≤ 1 / (64 * (k : ℝ) ^ 4))
            linarith
      _ = L_eff / (128 * (k : ℝ) ^ 4) := by ring
  induction r with
  | zero => intro _; simp [svrgLyapC]
  | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      have hr_le : (r : ℝ) ≤ (k : ℝ) ^ 3 := by
        have : r ≤ k ^ 3 := Nat.le_of_succ_le hr
        exact_mod_cast this
      set M : ℝ := L_eff / (64 * (k : ℝ) ^ 4)
      have hM_nn : 0 ≤ M := by positivity
      have hrα : (r : ℝ) * (η * β + η ^ 2 * L_eff ^ 2) ≤ 1 / 2 := by
        have h1 := mul_le_mul_of_nonneg_left hα (Nat.cast_nonneg r)
        have h2 : (r : ℝ) * (9 / (64 * (k : ℝ) ^ 3)) ≤ (k : ℝ) ^ 3 * (9 / (64 * (k : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
        have h3 : (k : ℝ) ^ 3 * (9 / (64 * (k : ℝ) ^ 3)) = 9 / 64 := by
          field_simp [hk_pos.ne']
        linarith
      unfold svrgLyapC
      have hstep : svrgLyapC L_f (L_eff ^ 2) η β r * (1 + η * β + η ^ 2 * L_eff ^ 2) ≤
          (M * (r : ℝ)) * (1 + η * β + η ^ 2 * L_eff ^ 2) :=
        mul_le_mul_of_nonneg_right ih' (by
          have : 0 ≤ η := by positivity
          have : 0 ≤ β := by positivity
          positivity)
      have hmul : (M * (r : ℝ)) * (1 + η * β + η ^ 2 * L_eff ^ 2) =
          M * (r : ℝ) + M * ((r : ℝ) * (η * β + η ^ 2 * L_eff ^ 2)) := by ring
      have hb' : L_eff / (128 * (k : ℝ) ^ 4) = M / 2 := by dsimp only [M]; ring
      push_cast
      nlinarith

/-- **One-Step `SVRG` Lyapunov Inequality** for arbitrary `β > 0, η ≥ 0`. -/
lemma svrg_onestep_lyapunov {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η β : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hη : 0 ≤ η) (hβ : 0 < β) (cNext : ℝ) (hcNext : 0 ≤ cNext) (x xTilde : E) :
    let LeffSq := leffSq n p L
    let g := empMean (fun j => grad j x)
    let cCurr := cNext * (1 + η * β + η ^ 2 * LeffSq) + L_f * η ^ 2 * LeffSq / 2
    let γ := η - L_f * η ^ 2 / 2 - cNext * (η / β + η ^ 2)
    γ * ‖g‖ ^ 2 + wExpect p (fun i => (f (svrgStep η p grad x xTilde i) - fStar) +
        cNext * ‖svrgStep η p grad x xTilde i - xTilde‖ ^ 2) ≤
      (f x - fStar) + cCurr * ‖x - xTilde‖ ^ 2 := by
  intro LeffSq g cCurr γ
  have hmean := svrgGrad_unbiased hp grad x xTilde
  have h2m := svrgGrad_second_moment_le hp grad L hL hLip x xTilde
  have hf_step : wExpect p (fun i => f (svrgStep η p grad x xTilde i) - fStar) ≤
      (f x - fStar) - η * (1 - L_f * η / 2) * ‖g‖ ^ 2 +
        (L_f * η ^ 2 * LeffSq / 2) * ‖x - xTilde‖ ^ 2 := by
    have hpt : ∀ i : Fin n, f (svrgStep η p grad x xTilde i) - fStar ≤
        (f x - fStar) - η * inner ℝ g (svrgGrad p grad x xTilde i) +
          (L_f * η ^ 2 / 2) * ‖svrgGrad p grad x xTilde i‖ ^ 2 := fun i => by
      have hs := hSmooth x (svrgStep η p grad x xTilde i)
      have hsub : svrgStep η p grad x xTilde i - x = -(η • svrgGrad p grad x xTilde i) := by
        unfold svrgStep; abel
      rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
        Real.norm_of_nonneg hη, mul_pow] at hs
      linarith
    calc wExpect p (fun i => f (svrgStep η p grad x xTilde i) - fStar)
        ≤ wExpect p (fun i => (f x - fStar) - η * inner ℝ g (svrgGrad p grad x xTilde i) +
            (L_f * η ^ 2 / 2) * ‖svrgGrad p grad x xTilde i‖ ^ 2) :=
            wExpect_mono (fun i => (hp.1 i).le) hpt
      _ = (f x - fStar) - η * wExpect p (fun i => inner ℝ (svrgGrad p grad x xTilde i) g) +
            (L_f * η ^ 2 / 2) * wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) := by
            rw [wExpect_add, wExpect_sub, wExpect_const hp, wExpect_const_mul, wExpect_const_mul]
            congr 3; unfold wExpect; exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [real_inner_comm]
      _ = (f x - fStar) - η * ‖g‖ ^ 2 +
            (L_f * η ^ 2 / 2) * wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) := by
            rw [wExpect_inner_right, hmean, real_inner_self_eq_norm_sq]
      _ ≤ (f x - fStar) - η * ‖g‖ ^ 2 +
            (L_f * η ^ 2 / 2) * (‖g‖ ^ 2 + LeffSq * ‖x - xTilde‖ ^ 2) := by
            have := mul_le_mul_of_nonneg_left h2m (by positivity : 0 ≤ L_f * η ^ 2 / 2)
            linarith
      _ = (f x - fStar) - η * (1 - L_f * η / 2) * ‖g‖ ^ 2 +
            (L_f * η ^ 2 * LeffSq / 2) * ‖x - xTilde‖ ^ 2 := by ring
  have hd_step : wExpect p (fun i => ‖svrgStep η p grad x xTilde i - xTilde‖ ^ 2) ≤
      (1 + η * β + η ^ 2 * LeffSq) * ‖x - xTilde‖ ^ 2 + (η / β + η ^ 2) * ‖g‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖svrgStep η p grad x xTilde i - xTilde‖ ^ 2 =
        ‖x - xTilde‖ ^ 2 - 2 * η * inner ℝ (svrgGrad p grad x xTilde i) (x - xTilde) +
          η ^ 2 * ‖svrgGrad p grad x xTilde i‖ ^ 2 := fun i => by
      have hrew : svrgStep η p grad x xTilde i - xTilde =
          (x - xTilde) - η • svrgGrad p grad x xTilde i := by unfold svrgStep; abel
      rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xTilde),
        norm_smul, Real.norm_of_nonneg hη, mul_pow]; ring
    have hyoung : -2 * inner ℝ g (x - xTilde) ≤ β * ‖x - xTilde‖ ^ 2 + β⁻¹ * ‖g‖ ^ 2 := by
      have hcs : -inner ℝ g (x - xTilde) ≤ ‖g‖ * ‖x - xTilde‖ := by
        calc -inner ℝ g (x - xTilde) ≤ |inner ℝ g (x - xTilde)| := neg_le_abs _
          _ ≤ ‖g‖ * ‖x - xTilde‖ := abs_real_inner_le_norm g (x - xTilde)
      have hsq : 0 ≤ (Real.sqrt β * ‖x - xTilde‖ - (Real.sqrt β)⁻¹ * ‖g‖) ^ 2 := sq_nonneg _
      have hrb : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hinv : ((Real.sqrt β)⁻¹) ^ 2 = β⁻¹ := by rw [inv_pow, Real.sq_sqrt hβ.le]
      have hmid : 2 * (Real.sqrt β * ‖x - xTilde‖) * ((Real.sqrt β)⁻¹ * ‖g‖) =
          2 * (‖g‖ * ‖x - xTilde‖) := by field_simp [hrb.ne']
      nlinarith [Real.sq_sqrt hβ.le, hinv, hmid, hcs, hsq]
    calc wExpect p (fun i => ‖svrgStep η p grad x xTilde i - xTilde‖ ^ 2)
        = wExpect p (fun i => ‖x - xTilde‖ ^ 2 -
            2 * η * inner ℝ (svrgGrad p grad x xTilde i) (x - xTilde) +
            η ^ 2 * ‖svrgGrad p grad x xTilde i‖ ^ 2) := by
            unfold wExpect; exact Finset.sum_congr rfl fun i _ => by dsimp only; rw [hpt i]
      _ = ‖x - xTilde‖ ^ 2 - 2 * η * wExpect p (fun i => inner ℝ (svrgGrad p grad x xTilde i) (x - xTilde)) +
            η ^ 2 * wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) := by
            rw [wExpect_add, wExpect_sub, wExpect_const hp, wExpect_const_mul, wExpect_const_mul]
      _ = ‖x - xTilde‖ ^ 2 + η * (-2 * inner ℝ g (x - xTilde)) +
            η ^ 2 * wExpect p (fun i => ‖svrgGrad p grad x xTilde i‖ ^ 2) := by
            rw [wExpect_inner_right, hmean]; ring
      _ ≤ ‖x - xTilde‖ ^ 2 + η * (β * ‖x - xTilde‖ ^ 2 + β⁻¹ * ‖g‖ ^ 2) +
            η ^ 2 * (‖g‖ ^ 2 + LeffSq * ‖x - xTilde‖ ^ 2) := by
            have h1 := mul_le_mul_of_nonneg_left hyoung hη
            have h2 := mul_le_mul_of_nonneg_left h2m (sq_nonneg η)
            linarith
      _ = (1 + η * β + η ^ 2 * LeffSq) * ‖x - xTilde‖ ^ 2 + (η / β + η ^ 2) * ‖g‖ ^ 2 := by
            rw [div_eq_mul_inv]; ring
  rw [wExpect_add, wExpect_const_mul]
  have hd_mul := mul_le_mul_of_nonneg_left hd_step hcNext
  dsimp only [γ, cCurr]; linarith

/-- **Exact `r`-Step Backward `SVRG` Lyapunov Induction** over ALL `n^r` inner trajectories. -/
theorem svrg_inner_lyapunov_ind {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar η β γ : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hη : 0 ≤ η) (hβ : 0 < β) :
    ∀ r : ℕ,
      (∀ t < r, γ ≤ η - L_f * η ^ 2 / 2 - svrgLyapC L_f (leffSq n p L) η β t * (η / β + η ^ 2)) →
      ∀ x xTilde : E,
        γ * svrgInnerSumExp p (svrgStep η p grad) xTilde r (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x +
          svrgInnerExp p (svrgStep η p grad) xTilde r (fun y => f y - fStar) x ≤
        (f x - fStar) + svrgLyapC L_f (leffSq n p L) η β r * ‖x - xTilde‖ ^ 2
  | 0, _, x, _ => by simp [svrgInnerSumExp, svrgInnerExp, svrgLyapC]
  | r + 1, hγ, x, xTilde => by
      have hγ_sub : ∀ t < r, γ ≤ η - L_f * η ^ 2 / 2 -
          svrgLyapC L_f (leffSq n p L) η β t * (η / β + η ^ 2) := fun t ht => hγ t (Nat.lt_succ_of_lt ht)
      have hγ_r := hγ r (Nat.lt_succ_self r)
      have hc_nn : 0 ≤ svrgLyapC L_f (leffSq n p L) η β r :=
        svrgLyapC_nonneg hLf (leffSq_nonneg (fun i => (hp.1 i).le) L) hη hβ.le r
      have hih : ∀ i : Fin n,
          γ * svrgInnerSumExp p (svrgStep η p grad) xTilde r
              (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) (svrgStep η p grad x xTilde i) +
            svrgInnerExp p (svrgStep η p grad) xTilde r
              (fun y => f y - fStar) (svrgStep η p grad x xTilde i) ≤
          (f (svrgStep η p grad x xTilde i) - fStar) +
            svrgLyapC L_f (leffSq n p L) η β r * ‖svrgStep η p grad x xTilde i - xTilde‖ ^ 2 :=
        fun i => svrg_inner_lyapunov_ind hp hL hLip hLf hSmooth hη hβ r hγ_sub
          (svrgStep η p grad x xTilde i) xTilde
      have havg := wExpect_mono (fun i => (hp.1 i).le) hih
      rw [wExpect_add, wExpect_const_mul] at havg
      have hone := svrg_onestep_lyapunov (fStar := fStar) hp hL hLip hLf hSmooth hη hβ
        (svrgLyapC L_f (leffSq n p L) η β r) hc_nn x xTilde
      have hg_nn : 0 ≤ ‖empMean (fun j => grad j x)‖ ^ 2 := sq_nonneg _
      have hγ_mul := mul_le_mul_of_nonneg_right hγ_r hg_nn
      simp only [svrgInnerSumExp, svrgInnerExp, svrgLyapC]
      linarith

/-- **Multi-Epoch Exact `SVRG` Stationary Convergence (Reddi et al. 2016)**:
For ALL `n, k, K ≥ 1`, inner length `m = k³`, ANY non-convex `L_f`-smooth finite sum `f` with
`L_i`-Lipschitz component gradients (`L_f ≤ L_eff`), `β = L_eff / k`, and constant step size
`η = 1 / (8 L_eff k²)`:
`((K * m)⁻¹) * 𝔼[∑_{s<K} ∑_{t<m} ‖∇f(x_t^s)‖²] ≤ 16 * L_eff * (f(x̃_0) - f_*) / (K * k)`!
(Setting `k = ⌈n^{1/3}⌉` gives `O(n + n^{2/3} / ε)` stochastic-gradient complexity!) -/
theorem svrg_nonconvex_stationary_rate {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hlb : ∀ x : E, fStar ≤ f x)
    (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    ∀ x0 : E,
      ((K * m : ℕ) : ℝ)⁻¹ *
        svrgMultiEpochSumExp p (svrgStep η p grad) m K
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x0 ≤
        16 * Leff * (f x0 - fStar) / ((K : ℝ) * (k : ℝ)) := by
  intro Leff η m x0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set β : ℝ := Leff / (k : ℝ)
  set γ : ℝ := η / 2
  have hη_pos : 0 < η := by positivity
  have hβ_pos : 0 < β := by positivity
  have hLeff_sq : leffSq n p L = Leff ^ 2 := (leff_sq (fun i => (hp.1 i).le) L).symm
  have hγ_ok : ∀ t < m, γ ≤ η - L_f * η ^ 2 / 2 -
      svrgLyapC L_f (leffSq n p L) η β t * (η / β + η ^ 2) := fun t ht => by
    rw [hLeff_sq]
    have hct := svrgLyapC_linear_bound hLeff_pos hLf_le hk t (Nat.le_of_lt ht)
    have ht_le : (t : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast (Nat.le_of_lt ht)
    have hct' : svrgLyapC L_f (Leff ^ 2) η β t ≤ Leff / (64 * (k : ℝ)) := by
      calc svrgLyapC L_f (Leff ^ 2) η β t
          ≤ (Leff / (64 * (k : ℝ) ^ 4)) * (t : ℝ) := hct
        _ ≤ (Leff / (64 * (k : ℝ) ^ 4)) * (k : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ = Leff / (64 * (k : ℝ)) := by field_simp [hk_pos.ne']
    have hterm1 : L_f * η ^ 2 / 2 ≤ η / 16 := by
      have : L_f * η ≤ 1 / 8 := by
        calc L_f * η ≤ Leff * η := mul_le_mul_of_nonneg_right hLf_le hη_pos.le
          _ = 1 / (8 * (k : ℝ) ^ 2) := by dsimp only [η]; field_simp [hLeff_pos.ne', hk_pos.ne']; exact div_self hLeff_pos.ne'
          _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      nlinarith
    have hterm2 : svrgLyapC L_f (Leff ^ 2) η β t * (η / β + η ^ 2) ≤ η / 32 := by
      have hfac : Leff / (64 * (k : ℝ)) * (η / β + η ^ 2) =
          η * (1 / 64 + 1 / (512 * (k : ℝ) ^ 3)) := by
        dsimp only [η, β]; field_simp [hLeff_pos.ne', hk_pos.ne']; ring
      have hfrac : 1 / (512 * (k : ℝ) ^ 3) ≤ 1 / 512 :=
        one_div_le_one_div_of_le (by norm_num) (by
          have : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hk1
          linarith)
      have hmul := mul_le_mul_of_nonneg_right hct' (by positivity : 0 ≤ η / β + η ^ 2)
      rw [hfac] at hmul; nlinarith
    dsimp only [γ]; linarith
  have h1epoch : ∀ x : E,
      γ * svrgInnerSumExp p (svrgStep η p grad) x m
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x +
        svrgInnerExp p (svrgStep η p grad) x m (fun y => f y - fStar) x ≤ f x - fStar := fun x => by
    simpa only [sub_self, norm_zero, sq, mul_zero, add_zero] using
      svrg_inner_lyapunov_ind hp hL hLip hLf hSmooth hη_pos.le hβ_pos m hγ_ok x x
  have hmulti : ∀ j : ℕ, ∀ x : E,
      γ * svrgMultiEpochSumExp p (svrgStep η p grad) m j
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x +
        svrgMultiEpochEndExp p (svrgStep η p grad) m j (fun y => f y - fStar) x ≤ f x - fStar := by
    intro j
    induction j with
    | zero => intro x; simp [svrgMultiEpochSumExp, svrgMultiEpochEndExp]
    | succ j ih =>
        intro x
        have hstep := svrgInnerExp_mono (fun i => (hp.1 i).le) (svrgStep η p grad) x m ih x
        rw [svrgInnerExp_add, svrgInnerExp_const_mul] at hstep
        simp only [svrgMultiEpochSumExp, svrgMultiEpochEndExp]
        linarith [h1epoch x]
  have hend_nn : ∀ j : ℕ, ∀ x : E,
      0 ≤ svrgMultiEpochEndExp p (svrgStep η p grad) m j (fun y => f y - fStar) x := by
    intro j
    induction j with
    | zero => intro x; exact sub_nonneg.mpr (hlb x)
    | succ j ih =>
        intro x
        have h0 : ∀ y : E, (0 : ℝ) ≤ svrgMultiEpochEndExp p (svrgStep η p grad) m j
            (fun z => f z - fStar) y := ih
        have hzero : ∀ r (y : E), svrgInnerExp p (svrgStep η p grad) x r (fun _ => 0) y = 0 := by
          intro r; induction r with
          | zero => intro _; rfl
          | succ r ihr => intro _; simp [svrgInnerExp, ihr, wExpect]
        calc (0 : ℝ) = svrgInnerExp p (svrgStep η p grad) x m (fun _ => 0) x := (hzero m x).symm
          _ ≤ svrgInnerExp p (svrgStep η p grad) x m
                (svrgMultiEpochEndExp p (svrgStep η p grad) m j (fun z => f z - fStar)) x :=
              svrgInnerExp_mono (fun i => (hp.1 i).le) _ x m h0 x
  have hsum_bd : γ * svrgMultiEpochSumExp p (svrgStep η p grad) m K
      (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x0 ≤ f x0 - fStar := by
    linarith [hmulti K x0, hend_nn K x0]
  have hKmγ : ((K * m : ℕ) : ℝ) * γ = (K : ℝ) * (k : ℝ) / (16 * Leff) := by
    push_cast [m]; dsimp only [γ, η]; field_simp [hLeff_pos.ne', hk_pos.ne']; ring
  have hKm_pos : (0 : ℝ) < ((K * m : ℕ) : ℝ) := by
    have : 1 ≤ K * m := Nat.mul_pos hK (pow_pos hk 3)
    exact Nat.cast_pos.mpr this
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  rw [show 16 * Leff * (f x0 - fStar) / ((K : ℝ) * (k : ℝ)) =
      (f x0 - fStar) / (((K * m : ℕ) : ℝ) * γ) by
    rw [hKmγ]; field_simp [hLeff_pos.ne', hK_pos.ne', hk_pos.ne']]
  rw [le_div_iff₀ (mul_pos hKm_pos hγ_pos)]
  calc ((K * m : ℕ) : ℝ)⁻¹ *
        svrgMultiEpochSumExp p (svrgStep η p grad) m K
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x0 *
        (((K * m : ℕ) : ℝ) * γ)
      = γ * svrgMultiEpochSumExp p (svrgStep η p grad) m K
          (fun y => ‖empMean (fun j => grad j y)‖ ^ 2) x0 := by
          field_simp [hKm_pos.ne']
    _ ≤ f x0 - fStar := hsum_bd

/-! ### 3. Non-Convex `μ`-PL Restarted `SVRG` Global Linear Convergence (Zero Noise Floor) -/

/-- **One Super-Epoch `(1/2)`-Contraction on Non-Convex `μ`-PL Objectives**:
zero convexity, zero `σ² = 0` interpolation assumption! -/
theorem svrg_nonconvex_pl_super_epoch_contraction {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun j => grad j x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hK_ge : 16 * leff n p L / (μ * (k : ℝ)) ≤ (K : ℝ)) (x0 : E) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    ((K * m : ℕ) : ℝ)⁻¹ *
      svrgMultiEpochSumExp p (svrgStep η p grad) m K (fun y => f y - fStar) x0 ≤
      (1 / 2 : ℝ) * (f x0 - fStar) := by
  intro Leff η m
  have hstat := svrg_nonconvex_stationary_rate hp hL hLip hLf hSmooth hPL.1 hLeff_pos hLf_le hk hK x0
  have hpl_mono := svrgMultiEpochSumExp_mono (fun i => (hp.1 i).le) (svrgStep η p grad) m K hPL.2 x0
  rw [svrgMultiEpochSumExp_const_mul] at hpl_mono
  have hKm_nn : 0 ≤ ((K * m : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h1 : 2 * μ * (((K * m : ℕ) : ℝ)⁻¹ *
      svrgMultiEpochSumExp p (svrgStep η p grad) m K (fun y => f y - fStar) x0) ≤
      16 * Leff * (f x0 - fStar) / ((K : ℝ) * (k : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hpl_mono hKm_nn
    linarith [hstat]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hgap_nn : 0 ≤ f x0 - fStar := sub_nonneg.mpr (hPL.1 x0)
  have h2 : 16 * Leff * (f x0 - fStar) / ((K : ℝ) * (k : ℝ)) ≤ μ * (f x0 - fStar) := by
    rw [div_le_iff₀ (mul_pos hK_pos hk_pos)]
    have hmul : 16 * Leff ≤ (K : ℝ) * (μ * (k : ℝ)) := (div_le_iff₀ (mul_pos hμ hk_pos)).mp hK_ge
    nlinarith
  nlinarith

/-- **Global Linear Convergence of Restarted `SVRG` on Non-Convex `μ`-PL Finite Sums**:
for ALL `R : ℕ`, at **constant step size `η = 1 / (8 L_eff k²)`**, exact expectation over ALL
`((n^m)^K)^R` stochastic trajectories satisfies
`𝔼[f(x̃_R) - f_*] ≤ (1/2)^R * (f(x̃_0) - f_*) → 0` (ZERO noise floor even when `σ² > 0`!). -/
theorem svrg_nonconvex_pl_global_linear_conv {n : ℕ} {p : Fin n → ℝ} (hp : IsProbVec p)
    {f : E → ℝ} {grad : Fin n → E → E} {L : Fin n → ℝ} {L_f μ fStar : ℝ}
    (hL : ∀ i, 0 ≤ L i) (hLip : ∀ i, IsGradLip (L i) (grad i))
    (hLf : 0 ≤ L_f) (hSmooth : IsLSmooth L_f f (fun x => empMean (fun j => grad j x)))
    (hPL : IsMuPL μ fStar f (fun x => empMean (fun j => grad j x)))
    (hμ : 0 < μ) (hLeff_pos : 0 < leff n p L) (hLf_le : L_f ≤ leff n p L)
    {k K : ℕ} (hk : 1 ≤ k) (hK : 1 ≤ K)
    (hK_ge : 16 * leff n p L / (μ * (k : ℝ)) ≤ (K : ℝ)) (x0 : E) :
    let Leff := leff n p L
    let η := 1 / (8 * Leff * (k : ℝ) ^ 2)
    let m := k ^ 3
    (∀ R : ℕ,
      svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x0 ≤
        (1 / 2 : ℝ) ^ R * (f x0 - fStar)) ∧
    Tendsto (fun R : ℕ =>
      svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x0) atTop (𝓝 0) := by
  intro Leff η m
  have hbound : ∀ R : ℕ, ∀ x : E,
      svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x ≤
        (1 / 2 : ℝ) ^ R * (f x - fStar) := by
    intro R
    induction R with
    | zero => intro x; simp [svrgRestartExp]
    | succ R ih =>
        intro x
        have hmono := svrgMultiEpochSumExp_mono (fun i => (hp.1 i).le) (svrgStep η p grad) m K ih x
        rw [svrgMultiEpochSumExp_const_mul] at hmono
        have hcontr := svrg_nonconvex_pl_super_epoch_contraction hp hL hLip hLf hSmooth hPL hμ
          hLeff_pos hLf_le hk hK hK_ge x
        have hKm_nn : 0 ≤ ((K * m : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
        calc svrgRestartExp p (svrgStep η p grad) m K (R + 1) (fun y => f y - fStar) x
            = ((K * m : ℕ) : ℝ)⁻¹ *
                svrgMultiEpochSumExp p (svrgStep η p grad) m K
                  (svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar)) x := rfl
          _ ≤ ((K * m : ℕ) : ℝ)⁻¹ *
                ((1 / 2 : ℝ) ^ R *
                  svrgMultiEpochSumExp p (svrgStep η p grad) m K (fun y => f y - fStar) x) :=
              mul_le_mul_of_nonneg_left hmono hKm_nn
          _ = (1 / 2 : ℝ) ^ R * (((K * m : ℕ) : ℝ)⁻¹ *
                svrgMultiEpochSumExp p (svrgStep η p grad) m K (fun y => f y - fStar) x) := by ring
          _ ≤ (1 / 2 : ℝ) ^ R * ((1 / 2 : ℝ) * (f x - fStar)) :=
              mul_le_mul_of_nonneg_left hcontr (by positivity)
          _ = (1 / 2 : ℝ) ^ (R + 1) * (f x - fStar) := by ring
  have hnn : ∀ R : ℕ, ∀ x : E,
      0 ≤ svrgRestartExp p (svrgStep η p grad) m K R (fun y => f y - fStar) x := by
    intro R
    induction R with
    | zero => intro x; exact sub_nonneg.mpr (hPL.1 x)
    | succ R ih =>
        intro x
        have hz : ∀ j (y : E), svrgMultiEpochSumExp p (svrgStep η p grad) m j (fun _ => 0) y = 0 := by
          intro j; induction j with
          | zero => intro _; rfl
          | succ j ihj =>
              intro y
              have h1 : ∀ r (z : E), svrgInnerSumExp p (svrgStep η p grad) y r (fun _ => 0) z = 0 := by
                intro r; induction r with
                | zero => intro _; rfl
                | succ r ihr => intro _; simp [svrgInnerSumExp, ihr, wExpect]
              have h2 : ∀ r (z : E), svrgInnerExp p (svrgStep η p grad) y r (fun _ => 0) z = 0 := by
                intro r; induction r with
                | zero => intro _; rfl
                | succ r ihr => intro _; simp [svrgInnerExp, ihr, wExpect]
              have hfun : svrgMultiEpochSumExp p (svrgStep η p grad) m j (fun _ => 0) = fun _ => 0 := funext ihj
              simp [svrgMultiEpochSumExp, h1, hfun, h2]
        exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
          ((hz K x).symm.trans_le
            (svrgMultiEpochSumExp_mono (fun i => (hp.1 i).le) (svrgStep η p grad) m K ih x))
  have htend : Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ R * (f x0 - fStar)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (f x0 - fStar)
  exact ⟨fun R => hbound R x0,
    squeeze_zero (fun R => hnn R x0) (fun R => hbound R x0) htend⟩

end SVRG

/-! ### 4. Concrete Witnesses: Importance Sampling Separation & Non-Interpolated Non-Convex `SVRG` -/

/-- **O56 Concrete Witnesses**:
1. **3-Way Importance Sampling Separation (`n = 2, L = ![100, 1]`)**:
   optimal `p* = ![100/101, 1/101]` (`L_eff² = 10201/4`) strictly beats uniform (`10001/2`)
   and crushes inverse `p_inv = ![1/101, 100/101]` (`101000101/400`, `> 99×` worse!).
2. **Non-Convex, Non-Interpolated (`σ² = 1 > 0`!), Unequal-Smoothness (`L₀ = 27, L₁ = 3`) `SVRG`**:
   `f₀(x) = 9 * nonconvexPLObj x + x`, `f₁(x) = nonconvexPLObj x - x`,
   `f(x) = 5 * nonconvexPLObj x` (`f''(π/2) = -5 < 0`, `L_f = 15, μ = 5/27`, `f'(0) = 0`,
   yet `empVar(∇f_i(0)) = 1 > 0`!). Optimal `p* = ![9/10, 1/10]` attains `L_eff = 15 < √369 = L_rms`,
   and restarted `SVRG` at constant step size `η = 1/120` drives
   `𝔼[f(x̃_R)] ≤ (1/2)^R * f(x̃_0) → 0` for ALL `R : ℕ` (strictly zero noise floor!). -/
theorem o56_importance_svrg_witness :
    -- (1) 3-way importance-sampling separation on `L = ![100, 1]`
    let Lsep : Fin 2 → ℝ := ![100, 1]
    let pInv : Fin 2 → ℝ := ![1 / 101, 100 / 101]
    IsProbVec (optProb Lsep) ∧ IsProbVec pInv ∧
    leffSq 2 (optProb Lsep) Lsep = 10201 / 4 ∧
    leffSq 2 (unifProb 2) Lsep = 10001 / 2 ∧
    leffSq 2 pInv Lsep = 101000101 / 400 ∧
    leffSq 2 (optProb Lsep) Lsep < leffSq 2 (unifProb 2) Lsep ∧
    99 * leffSq 2 (optProb Lsep) Lsep < leffSq 2 pInv Lsep ∧
    -- (2) Non-convex, non-interpolated (`empVar = 1`), unequal-smoothness (`L = ![27, 3]`) SVRG
    let f : ℝ → ℝ := fun x => 5 * nonconvexPLObj x
    let gComp : Fin 2 → ℝ → ℝ := ![fun x => 9 * nonconvexPLGrad x + 1, fun x => nonconvexPLGrad x - 1]
    let Lnc : Fin 2 → ℝ := ![27, 3]
    let pOpt : Fin 2 → ℝ := optProb Lnc
    deriv (deriv f) (Real.pi / 2) = -5 ∧
    empVar (fun i => gComp i 0) = 1 ∧
    leff 2 pOpt Lnc = 15 ∧
    leffSq 2 pOpt Lnc < leffSq 2 (unifProb 2) Lnc ∧
    (∀ x0 : ℝ,
      (∀ R : ℕ, svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0 ≤
        (1 / 2 : ℝ) ^ R * f x0) ∧
      Tendsto (fun R : ℕ => svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0)
        atTop (𝓝 0)) := by
  intro Lsep pInv
  have hLsep_pos : ∀ i : Fin 2, 0 < Lsep i := fun i => by fin_cases i <;> norm_num [Lsep]
  have hopt_sep := optimal_smoothness_importance_prob (n := 2) (by norm_num) Lsep hLsep_pos
  have hpInv_prob : IsProbVec pInv := by
    refine ⟨fun i => by fin_cases i <;> norm_num [pInv], ?_⟩
    rw [Fin.sum_univ_two]; norm_num [pInv]
  have hsep_opt : leffSq 2 (optProb Lsep) Lsep = 10201 / 4 := by
    rw [hopt_sep.2.1, Fin.sum_univ_two]; norm_num [Lsep]
  have hsep_unif : leffSq 2 (unifProb 2) Lsep = 10001 / 2 := by
    rw [leffSq_unif (by norm_num) Lsep, Fin.sum_univ_two]; norm_num [Lsep]
  have hsep_inv : leffSq 2 pInv Lsep = 101000101 / 400 := by
    unfold leffSq; rw [Fin.sum_univ_two]; norm_num [Lsep, pInv]
  -- Part (2): non-convex, non-interpolated SVRG witness
  refine ⟨hopt_sep.1, hpInv_prob, hsep_opt, hsep_unif, hsep_inv,
    by rw [hsep_opt, hsep_unif]; norm_num,
    by rw [hsep_opt, hsep_inv]; norm_num, ?_⟩
  intro f gComp Lnc pOpt
  have hLnc_pos : ∀ i : Fin 2, 0 < Lnc i := fun i => by fin_cases i <;> norm_num [Lnc]
  have hopt_nc := optimal_smoothness_importance_prob (n := 2) (by norm_num) Lnc hLnc_pos
  have hleff_nc : leff 2 pOpt Lnc = 15 := by
    dsimp only [pOpt]; rw [hopt_nc.2.2.1, Fin.sum_univ_two]; norm_num [Lnc]
  have hstrict_nc : leffSq 2 pOpt Lnc < leffSq 2 (unifProb 2) Lnc :=
    hopt_nc.2.2.2.2.2 ⟨0, 1, by norm_num [Lnc]⟩
  have hf_d2 : deriv (deriv f) (Real.pi / 2) = -5 := by
    have hd1 : deriv f = fun x => 5 * nonconvexPLGrad x := by
      funext x; exact ((hasDerivAt_nonconvexPLObj x).const_mul 5).deriv
    rw [hd1, ((hasDerivAt_nonconvexPLGrad (Real.pi / 2)).const_mul 5).deriv]
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.cos_pi]; norm_num
  have hvar0 : empVar (fun i => gComp i 0) = 1 := by
    have hg0 : nonconvexPLGrad 0 = 0 := by simp [nonconvexPLGrad]
    have hm : empMean (fun i => gComp i 0) = 0 := by
      unfold empMean; rw [Fin.sum_univ_two]; simp [gComp, hg0]
    unfold empVar; rw [hm, Fin.sum_univ_two]; simp [gComp, hg0]; norm_num
  have hbase := nonconvexPLObj_smooth_and_pl
  have hmean_eq : (fun x : ℝ => empMean (fun j => gComp j x)) = fun x => 5 * nonconvexPLGrad x := by
    funext x; unfold empMean; rw [Fin.sum_univ_two]; simp [gComp]; ring
  have hLip_nc : ∀ i : Fin 2, IsGradLip (Lnc i) (gComp i) := by
    have hgrad_lip : IsGradLip 3 nonconvexPLGrad := fun x y => by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := nonconvexPLGrad) (f' := fun t => 1 + 2 * Real.cos (2 * t))
        (s := Set.univ) (C := 3)
        (fun t _ => (hasDerivAt_nonconvexPLGrad t).hasDerivWithinAt)
        (fun t _ => by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [Real.neg_one_le_cos (2 * t), Real.cos_le_one (2 * t)])
        convex_univ (Set.mem_univ y) (Set.mem_univ x)
      exact hmv
    intro i; fin_cases i
    · intro x y
      change ‖(9 * nonconvexPLGrad x + 1) - (9 * nonconvexPLGrad y + 1)‖ ≤ 27 * ‖x - y‖
      rw [show (9 * nonconvexPLGrad x + 1) - (9 * nonconvexPLGrad y + 1) =
          9 * (nonconvexPLGrad x - nonconvexPLGrad y) by ring, norm_mul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)]
      linarith [hgrad_lip x y]
    · intro x y
      change ‖(nonconvexPLGrad x - 1) - (nonconvexPLGrad y - 1)‖ ≤ 3 * ‖x - y‖
      rw [show (nonconvexPLGrad x - 1) - (nonconvexPLGrad y - 1) =
          nonconvexPLGrad x - nonconvexPLGrad y by ring]
      exact hgrad_lip x y
  have hSmooth_f : IsLSmooth 15 f (fun x => empMean (fun j => gComp j x)) := by
    rw [hmean_eq]; intro x y
    have h := hbase.1 x y
    have h1 : inner ℝ (5 * nonconvexPLGrad x) (y - x) = 5 * inner ℝ (nonconvexPLGrad x) (y - x) := by
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [h1]; dsimp only [f]; linarith
  have hPL_f : IsMuPL (5 / 27 : ℝ) 0 f (fun x => empMean (fun j => gComp j x)) := by
    rw [hmean_eq]
    refine ⟨fun x => by dsimp only [f]; linarith [hbase.2.1 x], fun x => ?_⟩
    have h := hbase.2.2 x
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), mul_pow]
    dsimp only [f]; linarith
  have hconv : ∀ x0 : ℝ,
      (∀ R : ℕ, svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0 ≤
        (1 / 2 : ℝ) ^ R * f x0) ∧
      Tendsto (fun R : ℕ => svrgRestartExp pOpt (svrgStep (1 / 120) pOpt gComp) 1 1296 R f x0)
        atTop (𝓝 0) := fun x0 => by
    have h := svrg_nonconvex_pl_global_linear_conv hopt_nc.1 (fun i => (hLnc_pos i).le) hLip_nc
      (by norm_num : (0 : ℝ) ≤ 15) hSmooth_f hPL_f (by norm_num : (0 : ℝ) < 5 / 27)
      (by rw [hleff_nc]; norm_num) (by rw [hleff_nc])
      (k := 1) (K := 1296) (by norm_num) (by norm_num)
      (by rw [hleff_nc]; norm_num) x0
    have hleff_nc' : leff 2 (optProb Lnc) Lnc = 15 := hleff_nc
    dsimp only [pOpt]
    simpa only [hleff_nc', sub_zero, Nat.cast_one,
      show (1 : ℝ) / (8 * 15 * (1 : ℝ) ^ 2) = 1 / 120 by norm_num,
      show (1 : ℕ) ^ 3 = 1 by norm_num] using h
  exact ⟨hf_d2, hvar0, hleff_nc, hstrict_nc, hconv⟩

end TheoryLab.NNSubRiemannian.O56ImportanceSVRG
