import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium
import TheoryLab.NNSubRiemannian.M04StructuredDataScalingLaws

/-!
# D05 (`D × M04` | Fills `D-4` Generalization + Upgrades `M-4` Scaling Laws):
# Minimum-Norm Interpolation, Benign Overfitting & Chinchilla Compute-Optimal Frontier

Bridges optimization/implicit bias (`C`, `E`, `D01–D04`) to **population excess risk** and
**finite-capacity + finite-time scaling laws**:

1. **Minimum-`ℓ₂`-Norm Interpolation & Variational Optimality (`minNormInterp_exact_and_optimal`)**:
   For any design matrix `X : Matrix ι_n ι_p ℝ` with invertible Gram matrix `X * Xᵀ` (inverse `G`),
   `ŵ = Xᵀ *ᵥ (G *ᵥ y)` satisfies `X *ᵥ ŵ = y` (zero empirical risk) and uniquely minimizes
   `w ⬝ᵥ w` among all exact interpolators via `‖w‖₂² = ‖ŵ‖₂² + ‖w - ŵ‖₂²`.

2. **Exact Population Excess-Risk Bias-Variance Decomposition (`excess_risk_bias_variance_decomp`)**:
   For any symmetric population covariance `SigmaM`, true signal `w*`, and finite zero-mean
   isotropic-covariance noise ensemble (`𝔼[ε εᵀ] = σ² I`),
   `𝔼[(ŵ - w*)ᵀ SigmaM (ŵ - w*)] = ((I - P) w*)ᵀ SigmaM ((I - P) w*) + σ² · tr(G X SigmaM Xᵀ G)`
   where `P = Xᵀ G X` is the orthogonal projector onto `row(X)`.

3. **Interpolation-Threshold Explosion vs. Overparameterized Shrinkage (`isotropic_varTrace_bounds`)**:
   For isotropic covariance `SigmaM = I`, `varTrace = σ² · tr(G)`:
   - Along any unit eigenvector with eigenvalue `s_min² > 0`, `varTrace ≥ σ² / s_min²`;
   - Whenever `X Xᵀ ≽ (c₁ p) I_n` (`c₁ > 0, p > 0`), `varTrace ≤ σ² · (n / (c₁ p))`.

4. **Bartlett–Long–Lugosi–Tsigler (2020) Benign Overfitting Theorem (`bartlett_benign_overfitting_variance_bound`)**:
   For split features `X = [Z_head diag(√λ_head), Z_tail diag(√λ_tail)]` (`k` positive spikes,
   `q` non-negative tail modes), under `μ_min I ≼ A_tail ≼ μ_max I`, `‖Z_head v‖² ≥ c_z n ‖v‖²`,
   `‖z_tail,j‖² ≤ C_z n`, and `μ_min ≥ c_μ S₁` (`S₁ = ∑ λ_tail`, `S₂ = ∑ λ_tail²`):
   `varTrace ≤ σ² · ((μ_max / (μ_min · c_z)) · (k / n) + (C_z / c_μ²) · (n · S₂ / S₁²))`.
   Crucially, `λ_head` cancels completely via the exact Woodbury identity.

5. **Two-Sided Finite-Capacity + Finite-Time Chinchilla Scaling Law (`chinchilla_scaling_law`)**:
   Extends `M04.spectral_powerlaw_scaling_law` (`λ_k = k^{-a}, c_k² = k^{-b}`, `a > 0, b > 1`)
   to finite capacity `N` and finite training horizon `T`:
   `L_{N,M}(T) = Θ(N^{-(b-1)} + T^{-(b-1)/a})`.

6. **Exact Compute-Optimal Frontier (`chinchilla_compute_optimal_allocation`)**:
   For `f(N, T) = A N^{-(b-1)} + B T^{-(b-1)/a}` under fixed compute `N · T = C`, strict weighted
   AM-GM gives the unique global minimizer `N*(C) ∝ C^{1/(a+1)}`, `T*(C) ∝ C^{a/(a+1)}`, frontier
   `f* = K · C^{-(b-1)/(a+1)}`, recovering the 50/50 Chinchilla law (`N* ∝ √C, T* ∝ √C`) at `a = 1`.

7. **Concrete Witnesses (`generalizationScaling_d05_witnesses`)**:
   - `2×2` singular-value explosion (`δ = 1/10 → varTrace = 101 σ² > 100 σ²`);
   - `1×100` isotropic benign interpolation (`train loss = 0, varTrace = σ² / 100`);
   - Exact `n × (1 + n m)` spiked benign-overfitting family (`n = 10, m = 100, λ_head = 10⁶ → varTrace ≤ 11/100`);
   - Zipfian Chinchilla `a = 1, b = 2, A = B = 1, C = 100 → N* = T* = 10, f* = 1/5 < 101/100`.
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Minimum-`ℓ₂`-Norm Interpolation & Exact Bias-Variance Decomposition -/

/-- Minimum-`ℓ₂`-norm interpolator `ŵ = Xᵀ (X Xᵀ)⁻¹ y` given an explicit inverse `G` of `X Xᵀ`. -/
def minNormInterp {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ) (y : ι_n → ℝ) : ι_p → ℝ :=
  Xᵀ *ᵥ (G *ᵥ y)

/-- Orthogonal projector `P = Xᵀ G X` onto the row space of `X`. -/
def rowProj {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ) : Matrix ι_p ι_p ℝ :=
  Xᵀ * G * X

/-- Population excess quadratic risk `(ŵ - w*)ᵀ SigmaM (ŵ - w*)`. -/
def excessRisk {ι_p : Type*} [Fintype ι_p]
    (SigmaM : Matrix ι_p ι_p ℝ) (wHat wStar : ι_p → ℝ) : ℝ :=
  (wHat - wStar) ⬝ᵥ (SigmaM *ᵥ (wHat - wStar))

/-- The two-sided inverse of a symmetric matrix is automatically symmetric. -/
lemma inv_eq_transpose_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A G : Matrix ι ι ℝ} (hA : Aᵀ = A) (_hAG : A * G = 1) (hGA : G * A = 1) :
    Gᵀ = G := by
  have hGA_t : A * Gᵀ = 1 := by
    have := congrArg Matrix.transpose hGA
    simpa [Matrix.transpose_mul, hA] using this
  calc Gᵀ = (G * A) * Gᵀ := by rw [hGA, Matrix.one_mul]
    _ = G * (A * Gᵀ) := Matrix.mul_assoc _ _ _
    _ = G := by rw [hGA_t, Matrix.mul_one]


private lemma dot_mulVec_eq_transpose {ι_m ι_n : Type*} [Fintype ι_m] [Fintype ι_n]
    (v : ι_m → ℝ) (M : Matrix ι_m ι_n ℝ) (u : ι_n → ℝ) :
    v ⬝ᵥ (M *ᵥ u) = (Mᵀ *ᵥ v) ⬝ᵥ u := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

private lemma orth_mulVec_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU2 : Uᵀ * U = 1) (w : ι → ℝ) :
    (U *ᵥ w) ⬝ᵥ (U *ᵥ w) = w ⬝ᵥ w := by
  rw [dot_mulVec_eq_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]

private lemma orth_spec_eig_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℝ} {d : ι → ℝ} (hU2 : Uᵀ * U = 1)
    (hspec : M = U * Matrix.diagonal d * Uᵀ) (i : ι) :
    (U *ᵥ Pi.single i 1) ⬝ᵥ (M *ᵥ (U *ᵥ Pi.single i 1)) = d i := by
  have h1 : M *ᵥ (U *ᵥ Pi.single i 1) = U *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by
    rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal d) Uᵀ U, hU2,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [h1, dot_mulVec_eq_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
  simp [Matrix.mulVec_diagonal, dotProduct, Pi.single_apply]

private lemma orth_spec_quad_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℝ} {d : ι → ℝ} (hspec : M = U * Matrix.diagonal d * Uᵀ) (z : ι → ℝ) :
    z ⬝ᵥ (M *ᵥ z) = ∑ i : ι, d i * ((Uᵀ *ᵥ z) i) ^ 2 := by
  have h1 : M *ᵥ z = U *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ z)) := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, dot_mulVec_eq_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private lemma orth_spec_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U M : Matrix ι ι ℝ} {d : ι → ℝ} (hU2 : Uᵀ * U = 1)
    (hspec : M = U * Matrix.diagonal d * Uᵀ) (z : ι → ℝ) :
    (M *ᵥ z) ⬝ᵥ (M *ᵥ z) = ∑ i : ι, (d i) ^ 2 * ((Uᵀ *ᵥ z) i) ^ 2 := by
  have h1 : M *ᵥ z = U *ᵥ (Matrix.diagonal d *ᵥ (Uᵀ *ᵥ z)) := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [h1, orth_mulVec_norm hU2]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Helper: `rowProj X G` is symmetric and idempotent whenever `G` inverts `X * Xᵀ`. -/
lemma rowProj_symm_and_idem {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p] [DecidableEq ι_n]
    {X : Matrix ι_n ι_p ℝ} {G : Matrix ι_n ι_n ℝ}
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1) :
    (rowProj X G)ᵀ = rowProj X G ∧ rowProj X G * rowProj X G = rowProj X G := by
  have hGram : (X * Xᵀ)ᵀ = X * Xᵀ := by simp [Matrix.transpose_mul]
  have hGt : Gᵀ = G := inv_eq_transpose_of_symm hGram hXG hGX
  refine ⟨?_, ?_⟩
  · unfold rowProj
    simp [Matrix.transpose_mul, hGt, Matrix.mul_assoc]
  · unfold rowProj
    calc (Xᵀ * G * X) * (Xᵀ * G * X)
        = Xᵀ * (G * (X * Xᵀ)) * G * X := by simp [Matrix.mul_assoc]
      _ = Xᵀ * G * X := by rw [hGX, Matrix.mul_one]

/-- **D05 Theorem 1 (Exact Interpolation & Minimum-`ℓ₂`-Norm Optimality)**:
When `X * Xᵀ` is invertible with inverse `G`, `ŵ = Xᵀ G y` achieves zero training residual
`X *ᵥ ŵ = y` and uniquely minimizes `w ⬝ᵥ w` among all exact interpolators. -/
theorem minNormInterp_exact_and_optimal {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p]
    [DecidableEq ι_n]
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ) (y : ι_n → ℝ)
    (hXG : (X * Xᵀ) * G = 1) :
    let wHat := minNormInterp X G y
    X *ᵥ wHat = y ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y →
      w ⬝ᵥ w = wHat ⬝ᵥ wHat + (w - wHat) ⬝ᵥ (w - wHat)) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → wHat ⬝ᵥ wHat ≤ w ⬝ᵥ w) ∧
    (∀ w : ι_p → ℝ, X *ᵥ w = y → (w ⬝ᵥ w = wHat ⬝ᵥ wHat ↔ w = wHat)) := by
  intro wHat
  have hfit : X *ᵥ wHat = y := by
    dsimp only [wHat, minNormInterp]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hXG, Matrix.one_mulVec]
  have hpyth : ∀ w : ι_p → ℝ, X *ᵥ w = y →
      w ⬝ᵥ w = wHat ⬝ᵥ wHat + (w - wHat) ⬝ᵥ (w - wHat) := by
    intro w hw
    have horth : (w - wHat) ⬝ᵥ wHat = 0 := by
      have hwHat_def : wHat = Xᵀ *ᵥ (G *ᵥ y) := rfl
      rw [hwHat_def, dot_mulVec_eq_transpose, Matrix.transpose_transpose, ← hwHat_def,
        Matrix.mulVec_sub, hw, hfit, sub_self, zero_dotProduct]
    have hsplit : w = wHat + (w - wHat) := by abel
    calc w ⬝ᵥ w = (wHat + (w - wHat)) ⬝ᵥ (wHat + (w - wHat)) := by rw [← hsplit]
      _ = wHat ⬝ᵥ wHat + 2 * ((w - wHat) ⬝ᵥ wHat) + (w - wHat) ⬝ᵥ (w - wHat) := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm wHat (w - wHat)]
          ring
      _ = wHat ⬝ᵥ wHat + (w - wHat) ⬝ᵥ (w - wHat) := by rw [horth]; ring
  have hnn : ∀ u : ι_p → ℝ, 0 ≤ u ⬝ᵥ u := fun u =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  refine ⟨hfit, hpyth, ?_, ?_⟩
  · intro w hw; linarith [hpyth w hw, hnn (w - wHat)]
  · intro w hw
    constructor
    · intro heq
      have hzero : (w - wHat) ⬝ᵥ (w - wHat) = 0 := by linarith [hpyth w hw]
      have hcomp : ∀ i : ι_p, (w - wHat) i = 0 := by
        intro i
        have hle := Finset.single_le_sum (f := fun j => (w - wHat) j * (w - wHat) j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        have hsq : (w - wHat) i * (w - wHat) i = 0 :=
          le_antisymm (by simpa [dotProduct] using hle.trans_eq hzero) (mul_self_nonneg _)
        exact mul_self_eq_zero.mp hsq
      funext i
      have := hcomp i
      simp only [Pi.sub_apply] at this
      linarith
    · intro heq; rw [heq]

/-- Helper: quadratic form trace formula `tr(Bᵀ SigmaM B) = ∑_i (B e_i)ᵀ SigmaM (B e_i)`. -/
lemma trace_conj_eq_sum_quad {ι_n ι_p : Type*} [Fintype ι_n] [Fintype ι_p] [DecidableEq ι_n]
    (B : Matrix ι_p ι_n ℝ) (SigmaM : Matrix ι_p ι_p ℝ) :
    Matrix.trace (Bᵀ * SigmaM * B) =
      ∑ i : ι_n, (B *ᵥ Pi.single i 1) ⬝ᵥ (SigmaM *ᵥ (B *ᵥ Pi.single i 1)) := by
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcol : B *ᵥ Pi.single i 1 = fun r => B r i := by
    ext r; simp [Matrix.mulVec_single]
  rw [hcol]
  calc (Bᵀ * SigmaM * B) i i
      = ∑ r : ι_p, (∑ s : ι_p, B s i * SigmaM s r) * B r i := by
          simp [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ r : ι_p, ∑ s : ι_p, B s i * (SigmaM s r * B r i) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s : ι_p, ∑ r : ι_p, B s i * (SigmaM s r * B r i) := Finset.sum_comm
    _ = (fun s => B s i) ⬝ᵥ (SigmaM *ᵥ (fun r => B r i)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- **D05 Theorem 2 (Exact Population Excess-Risk Bias-Variance Decomposition)**:
Under noisy labels `y_s = X *ᵥ w* + ε_s` drawn from any finite zero-mean isotropic-covariance
noise ensemble (`∑ wt = 1`, `𝔼[ε] = 0`, `𝔼[ε_i ε_j] = σ² δ_{ij}`), the expected excess risk
of the minimum-norm interpolator splits exactly into bias + variance:
`𝔼[R_excess(ŵ)] = ((I - P) w*)ᵀ SigmaM ((I - P) w*) + σ² · tr(G X SigmaM Xᵀ G)`.
Both terms are non-negative whenever `SigmaM` is PSD. -/
theorem excess_risk_bias_variance_decomp {ι_n ι_p S : Type*}
    [Fintype ι_n] [Fintype ι_p] [Fintype S] [DecidableEq ι_n] [DecidableEq ι_p]
    (SigmaM : Matrix ι_p ι_p ℝ) (hSigmaM : SigmaMᵀ = SigmaM)
    (X : Matrix ι_n ι_p ℝ) (G : Matrix ι_n ι_n ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1)
    (wStar : ι_p → ℝ) (σ : ℝ)
    (wt : S → ℝ) (ε : S → ι_n → ℝ)
    (hsum : ∑ s : S, wt s = 1)
    (hmean : ∀ i : ι_n, ∑ s : S, wt s * ε s i = 0)
    (hcov : ∀ i j : ι_n, ∑ s : S, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0) :
    let B := Xᵀ * G
    let bias := ((1 - rowProj X G) *ᵥ wStar) ⬝ᵥ (SigmaM *ᵥ ((1 - rowProj X G) *ᵥ wStar))
    let varTerm := σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G)
    (∑ s : S, wt s * excessRisk SigmaM (minNormInterp X G (X *ᵥ wStar + ε s)) wStar =
      bias + varTerm) ∧
    ((∀ v : ι_p → ℝ, 0 ≤ v ⬝ᵥ (SigmaM *ᵥ v)) → 0 ≤ bias ∧ 0 ≤ varTerm) := by
  intro B bias varTerm
  have hGram : (X * Xᵀ)ᵀ = X * Xᵀ := by simp [Matrix.transpose_mul]
  have hGt : Gᵀ = G := inv_eq_transpose_of_symm hGram hXG hGX
  have hBt : Bᵀ = G * X := by dsimp only [B]; simp [Matrix.transpose_mul, hGt]
  let a : ι_p → ℝ := (1 - rowProj X G) *ᵥ wStar
  have hdiff : ∀ s : S,
      minNormInterp X G (X *ᵥ wStar + ε s) - wStar = -a + B *ᵥ ε s := by
    intro s
    dsimp only [minNormInterp, B, a, rowProj]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hsym_dot : ∀ u v : ι_p → ℝ, v ⬝ᵥ (SigmaM *ᵥ u) = u ⬝ᵥ (SigmaM *ᵥ v) := by
    intro u v
    calc v ⬝ᵥ (SigmaM *ᵥ u) = (SigmaMᵀ *ᵥ v) ⬝ᵥ u := dot_mulVec_eq_transpose v SigmaM u
      _ = u ⬝ᵥ (SigmaM *ᵥ v) := by rw [hSigmaM, dotProduct_comm]
  have hpoint : ∀ s : S,
      excessRisk SigmaM (minNormInterp X G (X *ᵥ wStar + ε s)) wStar =
        bias - 2 * ((Bᵀ *ᵥ (SigmaM *ᵥ a)) ⬝ᵥ ε s) +
          (ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s) := by
    intro s
    unfold excessRisk
    rw [hdiff s]
    have h1 : (-a + B *ᵥ ε s) ⬝ᵥ (SigmaM *ᵥ (-a + B *ᵥ ε s)) =
        a ⬝ᵥ (SigmaM *ᵥ a) - 2 * (a ⬝ᵥ (SigmaM *ᵥ (B *ᵥ ε s))) +
          (B *ᵥ ε s) ⬝ᵥ (SigmaM *ᵥ (B *ᵥ ε s)) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_neg, add_dotProduct, neg_dotProduct,
        dotProduct_add, dotProduct_neg]
      rw [hsym_dot a (B *ᵥ ε s)]
      ring
    have hcross : a ⬝ᵥ (SigmaM *ᵥ (B *ᵥ ε s)) = (Bᵀ *ᵥ (SigmaM *ᵥ a)) ⬝ᵥ ε s := by
      rw [hsym_dot (B *ᵥ ε s) a, dotProduct_comm, dot_mulVec_eq_transpose]
    have hquad : (B *ᵥ ε s) ⬝ᵥ (SigmaM *ᵥ (B *ᵥ ε s)) =
        (ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s) := by
      calc (B *ᵥ ε s) ⬝ᵥ (SigmaM *ᵥ (B *ᵥ ε s))
          = (Bᵀ *ᵥ (SigmaM *ᵥ (B *ᵥ ε s))) ⬝ᵥ ε s := by
              rw [dotProduct_comm, dot_mulVec_eq_transpose]
        _ = (ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s) := by
              rw [dotProduct_comm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hcross, hquad]
  have hsum_cross : ∑ s : S, wt s * ((Bᵀ *ᵥ (SigmaM *ᵥ a)) ⬝ᵥ ε s) = 0 := by
    let c := Bᵀ *ᵥ (SigmaM *ᵥ a)
    calc ∑ s : S, wt s * (c ⬝ᵥ ε s)
        = ∑ s : S, ∑ i : ι_n, c i * (wt s * ε s i) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : ι_n, c i * (∑ s : S, wt s * ε s i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp [hmean]
  have hsum_var : ∑ s : S, wt s * ((ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s)) = varTerm := by
    let Q := Bᵀ * SigmaM * B
    have hQeq : Q = G * X * SigmaM * Xᵀ * G := by
      dsimp only [Q, B]; rw [hBt]; simp [Matrix.mul_assoc]
    calc ∑ s : S, wt s * ((ε s) ⬝ᵥ (Q *ᵥ ε s))
        = ∑ s : S, ∑ i : ι_n, ∑ j : ι_n, Q i j * (wt s * (ε s i * ε s j)) := by
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i : ι_n, ∑ j : ι_n, Q i j * (∑ s : S, wt s * (ε s i * ε s j)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ i : ι_n, Q i i * σ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by simp [hcov]
      _ = varTerm := by
            dsimp only [varTerm]
            rw [← hQeq, Matrix.trace]
            simp only [Matrix.diag, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · calc ∑ s : S, wt s * excessRisk SigmaM (minNormInterp X G (X *ᵥ wStar + ε s)) wStar
        = ∑ s : S, (wt s * bias - 2 * (wt s * ((Bᵀ *ᵥ (SigmaM *ᵥ a)) ⬝ᵥ ε s)) +
            wt s * ((ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s))) := by
            refine Finset.sum_congr rfl fun s _ => by rw [hpoint s]; ring
      _ = (∑ s : S, wt s) * bias - 2 * (∑ s : S, wt s * ((Bᵀ *ᵥ (SigmaM *ᵥ a)) ⬝ᵥ ε s)) +
            (∑ s : S, wt s * ((ε s) ⬝ᵥ ((Bᵀ * SigmaM * B) *ᵥ ε s))) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, ← Finset.mul_sum]
      _ = bias + varTerm := by rw [hsum, one_mul, hsum_cross, hsum_var]; ring
  · intro hpsd
    refine ⟨hpsd _, mul_nonneg (sq_nonneg σ) ?_⟩
    have hEq : G * X * SigmaM * Xᵀ * G = Bᵀ * SigmaM * B := by
      dsimp only [B]; rw [hBt]; simp [Matrix.mul_assoc]
    rw [hEq, trace_conj_eq_sum_quad]
    exact Finset.sum_nonneg fun i _ => hpsd _

/-- Non-vacuity witness: for any `n ≥ 1` and `σ : ℝ`, the discrete signed-basis ensemble on
`Fin n × Bool` satisfies all hypotheses of `excess_risk_bias_variance_decomp`. -/
theorem exists_isotropic_noise_ensemble {n : ℕ} (hn : 0 < n) (σ : ℝ) :
    ∃ (wt : Fin n × Bool → ℝ) (ε : Fin n × Bool → Fin n → ℝ),
      (∑ s, wt s = 1) ∧
      (∀ i, ∑ s, wt s * ε s i = 0) ∧
      (∀ i j, ∑ s, wt s * (ε s i * ε s j) = if i = j then σ ^ 2 else 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨fun _ => (1 : ℝ) / (2 * (n : ℝ)),
    fun s i => (if s.2 then (1 : ℝ) else -1) * Real.sqrt (n : ℝ) * σ * (if s.1 = i then 1 else 0),
    ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hn_pos.ne']
  · intro i
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    refine Finset.sum_eq_zero fun k _ => by ring
  · intro i j
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    by_cases hij : i = j
    · subst hij
      have hterm : ∀ k : Fin n,
          (1 / (2 * (n : ℝ)) *
            ((1 * Real.sqrt n * σ * if k = i then 1 else 0) *
             (1 * Real.sqrt n * σ * if k = i then 1 else 0)) +
           1 / (2 * (n : ℝ)) *
            ((-1 * Real.sqrt n * σ * if k = i then 1 else 0) *
             (-1 * Real.sqrt n * σ * if k = i then 1 else 0))) =
          if k = i then σ ^ 2 else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki
          simp only [↓reduceIte, mul_one]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hcalc : (1 / (2 * (n : ℝ))) *
              (2 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) * σ ^ 2)) = σ ^ 2 := by
            rw [hsq]; field_simp [hn_pos.ne']
          linarith
        · simp [hki]
      simp only [↓reduceIte, hterm, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-! ### 2. Spectral Helpers, Threshold Explosion & Bartlett–Long–Lugosi–Tsigler Benign Overfitting -/

/-- Spectral decomposition of a two-sided inverse `G` of a real symmetric matrix `M` with
eigenvalue lower bound `M ≽ μ_min I`. -/
lemma inv_symm_spectral_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M G : Matrix ι ι ℝ} (hMsym : Mᵀ = M) (_hMG : M * G = 1) (hGM : G * M = 1)
    {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hlo : ∀ v : ι → ℝ, μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, μ_min ≤ d i) ∧
      M = U * Matrix.diagonal d * Uᵀ ∧
      G = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by
  rcases real_symm_spectral hMsym with ⟨U, d, hU1, hU2, hspec⟩
  have hd_ge : ∀ i : ι, μ_min ≤ d i := by
    intro i
    let e : ι → ℝ := Pi.single i 1
    let v : ι → ℝ := U *ᵥ e
    have hv_norm : v ⬝ᵥ v = 1 := by
      dsimp only [v]; rw [orth_mulVec_norm hU2]; simp [e, dotProduct, Pi.single_apply]
    have hv_quad : v ⬝ᵥ (M *ᵥ v) = d i := orth_spec_eig_quad hU2 hspec i
    have h1 := hlo v
    rw [hv_norm, mul_one, hv_quad] at h1
    exact h1
  have hG_eq : G = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by
    have hprod : M * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ) = 1 := by
      rw [hspec]
      calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)
          = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
              simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => d i * (d i)⁻¹) * Uᵀ := by
              rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = U * Uᵀ := by
              have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
                ext i; exact mul_inv_cancel₀ (lt_of_lt_of_le hμ_min (hd_ge i)).ne'
              rw [this, Matrix.diagonal_one, Matrix.mul_one]
        _ = 1 := hU1
    calc G = G * (M * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)) := by
            rw [hprod, Matrix.mul_one]
      _ = (G * M) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ) := by
            simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by rw [hGM, Matrix.one_mul]
  exact ⟨U, d, hU1, hU2, hd_ge, hspec, hG_eq⟩

/-- Lower-bound-only inverse spectral estimates (`‖G z‖² ≤ μ_min⁻² ‖z‖²`, `tr G ≤ |ι| / μ_min`,
and `‖G z‖² ≤ μ_min⁻¹ (zᵀ G z)`). -/
lemma inv_symm_lower_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M G : Matrix ι ι ℝ} (hMsym : Mᵀ = M) (hMG : M * G = 1) (hGM : G * M = 1)
    {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hlo : ∀ v : ι → ℝ, μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    (∀ z : ι → ℝ, (G *ᵥ z) ⬝ᵥ (G *ᵥ z) ≤ (1 / μ_min ^ 2) * (z ⬝ᵥ z)) ∧
    (Matrix.trace G ≤ (Fintype.card ι : ℝ) / μ_min) ∧
    (∀ z : ι → ℝ, (G *ᵥ z) ⬝ᵥ (G *ᵥ z) ≤ (1 / μ_min) * (z ⬝ᵥ (G *ᵥ z))) := by
  rcases inv_symm_spectral_eq hMsym hMG hGM hμ_min hlo with ⟨U, d, hU1, hU2, hd_ge, _, hG_eq⟩
  have hd_pos : ∀ i : ι, 0 < d i := fun i => lt_of_lt_of_le hμ_min (hd_ge i)
  have hz_sum : ∀ z : ι → ℝ, z ⬝ᵥ z = ∑ i : ι, ((Uᵀ *ᵥ z) i) ^ 2 := by
    intro z
    have h1 := orth_mulVec_norm (U := Uᵀ) (by simpa [Matrix.transpose_transpose] using hU1) z
    rw [← h1]; simp only [dotProduct, sq]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [orth_spec_norm_eq hU2 hG_eq z, hz_sum z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinv : (d i)⁻¹ ≤ μ_min⁻¹ := inv_anti₀ hμ_min (hd_ge i)
    have hsq : (d i)⁻¹ ^ 2 ≤ 1 / μ_min ^ 2 := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hd_pos i).le) hinv 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · rw [hG_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
      Matrix.trace_diagonal]
    calc ∑ i : ι, (d i)⁻¹
        ≤ ∑ _i : ι, μ_min⁻¹ := Finset.sum_le_sum fun i _ => inv_anti₀ hμ_min (hd_ge i)
      _ = (Fintype.card ι : ℝ) / μ_min := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro z
    rw [orth_spec_norm_eq hU2 hG_eq z, orth_spec_quad_eq hG_eq z, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinv : (d i)⁻¹ ≤ 1 / μ_min := by
      rw [one_div]; exact inv_anti₀ hμ_min (hd_ge i)
    have hle : (d i)⁻¹ ^ 2 ≤ (1 / μ_min) * (d i)⁻¹ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hinv (inv_nonneg.mpr (hd_pos i).le)
    calc (d i)⁻¹ ^ 2 * ((Uᵀ *ᵥ z) i) ^ 2
        ≤ ((1 / μ_min) * (d i)⁻¹) * ((Uᵀ *ᵥ z) i) ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = (1 / μ_min) * ((d i)⁻¹ * ((Uᵀ *ᵥ z) i) ^ 2) := by ring

/-- Upper-bound inverse spectral estimate: if `M ≼ μ_max I` (and `M ≽ μ_min I`, `μ_min > 0`),
then `μ_max⁻¹ ‖z‖² ≤ zᵀ G z`. -/
lemma inv_symm_quad_ge_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M G : Matrix ι ι ℝ} (hMsym : Mᵀ = M) (hMG : M * G = 1) (hGM : G * M = 1)
    {μ_min μ_max : ℝ} (hμ_min : 0 < μ_min)
    (hlo : ∀ v : ι → ℝ, μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v))
    (hhi : ∀ v : ι → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ μ_max * (v ⬝ᵥ v))
    (z : ι → ℝ) :
    (1 / μ_max) * (z ⬝ᵥ z) ≤ z ⬝ᵥ (G *ᵥ z) := by
  rcases inv_symm_spectral_eq hMsym hMG hGM hμ_min hlo with ⟨U, d, hU1, hU2, hd_ge, hspec, hG_eq⟩
  have hd_le : ∀ i : ι, d i ≤ μ_max := by
    intro i
    let e : ι → ℝ := Pi.single i 1
    let v : ι → ℝ := U *ᵥ e
    have hv_norm : v ⬝ᵥ v = 1 := by
      dsimp only [v]; rw [orth_mulVec_norm hU2]; simp [e, dotProduct, Pi.single_apply]
    have hv_quad : v ⬝ᵥ (M *ᵥ v) = d i := orth_spec_eig_quad hU2 hspec i
    have h1 := hhi v
    rw [hv_norm, mul_one, hv_quad] at h1
    exact h1
  have hz_sum : z ⬝ᵥ z = ∑ i : ι, ((Uᵀ *ᵥ z) i) ^ 2 := by
    have h1 := orth_mulVec_norm (U := Uᵀ) (by simpa [Matrix.transpose_transpose] using hU1) z
    rw [← h1]; simp only [dotProduct, sq]
  rw [orth_spec_quad_eq hG_eq z, hz_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hinv : 1 / μ_max ≤ (d i)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (lt_of_lt_of_le hμ_min (hd_ge i)) (hd_le i)
  exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)

/-- Helper: a strictly positive-definite real symmetric matrix has a two-sided inverse. -/
lemma exists_inv_of_symm_pd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hMsym : Mᵀ = M)
    {μ_min : ℝ} (hμ_min : 0 < μ_min)
    (hlo : ∀ v : ι → ℝ, μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    ∃ G : Matrix ι ι ℝ, M * G = 1 ∧ G * M = 1 := by
  rcases real_symm_spectral hMsym with ⟨U, d, hU1, hU2, hspec⟩
  have hd_pos : ∀ i : ι, 0 < d i := by
    intro i
    let e : ι → ℝ := Pi.single i 1
    let v : ι → ℝ := U *ᵥ e
    have hv_norm : v ⬝ᵥ v = 1 := by
      dsimp only [v]; rw [orth_mulVec_norm hU2]; simp [e, dotProduct, Pi.single_apply]
    have hv_quad : v ⬝ᵥ (M *ᵥ v) = d i := orth_spec_eig_quad hU2 hspec i
    have h1 := hlo v
    rw [hv_norm, mul_one, hv_quad] at h1
    linarith
  refine ⟨U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ, ?_, ?_⟩
  · rw [hspec]
    calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
            simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => d i * (d i)⁻¹) * Uᵀ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * Uᵀ := by
            have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
              ext i; exact mul_inv_cancel₀ (hd_pos i).ne'
            rw [this, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := hU1
  · rw [hspec]
    calc (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
        = U * (Matrix.diagonal (fun i => (d i)⁻¹) * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
            simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (d i)⁻¹ * d i) * Uᵀ := by
            rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = U * Uᵀ := by
            have : (fun i => (d i)⁻¹ * d i) = fun _ => (1 : ℝ) := by
              ext i; exact inv_mul_cancel₀ (hd_pos i).ne'
            rw [this, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := hU1

/-- **D05 Theorem 3 (Isotropic Variance Identity, `p = n` Explosion & `p ≫ n` Shrinkage)**:
For isotropic population covariance `SigmaM = I_p`:
1. Exact identity: `σ² · tr(G X I_p Xᵀ G) = σ² · tr(G)`;
2. Explosion lower bound: if `(X Xᵀ) *ᵥ u = s_min² • u` for unit `u` (`s_min > 0`),
   then `σ² / s_min² ≤ σ² · tr(G)`;
3. Overparameterized shrinkage: if `X Xᵀ ≽ (c₁ p) I_n` (`c₁ > 0, p > 0`),
   then `σ² · tr(G) ≤ σ² · (n / (c₁ p))`. -/
theorem isotropic_varTrace_bounds {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (G : Matrix (Fin n) (Fin n) ℝ)
    (hXG : (X * Xᵀ) * G = 1) (hGX : G * (X * Xᵀ) = 1) (σ : ℝ) :
    (σ ^ 2 * Matrix.trace (G * X * (1 : Matrix (Fin p) (Fin p) ℝ) * Xᵀ * G) =
      σ ^ 2 * Matrix.trace G) ∧
    (∀ (s_min : ℝ) (u : Fin n → ℝ), 0 < s_min → u ⬝ᵥ u = 1 →
      (X * Xᵀ) *ᵥ u = (s_min ^ 2) • u →
      σ ^ 2 / s_min ^ 2 ≤ σ ^ 2 * Matrix.trace G) ∧
    (∀ (c₁ : ℝ), 0 < c₁ → 0 < p →
      (∀ v : Fin n → ℝ, c₁ * (p : ℝ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((X * Xᵀ) *ᵥ v)) →
      σ ^ 2 * Matrix.trace G ≤ σ ^ 2 * ((n : ℝ) / (c₁ * (p : ℝ)))) := by
  have hGram : (X * Xᵀ)ᵀ = X * Xᵀ := by simp [Matrix.transpose_mul]
  have htr : Matrix.trace (G * X * (1 : Matrix (Fin p) (Fin p) ℝ) * Xᵀ * G) =
      Matrix.trace G := by
    have : G * X * (1 : Matrix (Fin p) (Fin p) ℝ) * Xᵀ * G = G * ((X * Xᵀ) * G) := by
      simp [Matrix.mul_assoc]
    rw [this, hXG, Matrix.mul_one]
  refine ⟨by rw [htr], ?_, ?_⟩
  · intro s_min u hs hu heig
    have hs2 : 0 < s_min ^ 2 := sq_pos_of_pos hs
    have hGu : G *ᵥ u = (s_min ^ 2)⁻¹ • u := by
      have h1 : G *ᵥ ((X * Xᵀ) *ᵥ u) = u := by
        rw [Matrix.mulVec_mulVec, hGX, Matrix.one_mulVec]
      rw [heig, Matrix.mulVec_smul] at h1
      have h2 := congrArg ((s_min ^ 2)⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hs2.ne'] using h2
    rcases real_symm_spectral hGram with ⟨U, d, hU1, hU2, hspec⟩
    have hd_pos : ∀ i : Fin n, 0 < d i := by
      intro i
      let e : Fin n → ℝ := Pi.single i 1
      let v : Fin n → ℝ := U *ᵥ e
      have hne : d i ≠ 0 := by
        intro h0
        have hMv : (X * Xᵀ) *ᵥ v = 0 := by
          dsimp only [v]
          rw [hspec, Matrix.mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal d) Uᵀ U, hU2,
            Matrix.mul_one, ← Matrix.mulVec_mulVec]
          have hde : Matrix.diagonal d *ᵥ e = 0 := by
            ext r; simp only [Matrix.mulVec_diagonal, e, Pi.single_apply, Pi.zero_apply]
            split_ifs with hr
            · subst hr; rw [h0, zero_mul]
            · simp
          rw [hde, Matrix.mulVec_zero]
        have h0v : v = 0 := by
          calc v = (G * (X * Xᵀ)) *ᵥ v := by rw [hGX, Matrix.one_mulVec]
            _ = G *ᵥ ((X * Xᵀ) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = 0 := by rw [hMv, Matrix.mulVec_zero]
        have hvn : v ⬝ᵥ v = 1 := by
          dsimp only [v]; rw [orth_mulVec_norm hU2]; simp [e, dotProduct, Pi.single_apply]
        rw [h0v, zero_dotProduct] at hvn
        linarith
      have hnn : 0 ≤ d i := by
        have hdv : v ⬝ᵥ ((X * Xᵀ) *ᵥ v) = d i := orth_spec_eig_quad hU2 hspec i
        have hquad : v ⬝ᵥ ((X * Xᵀ) *ᵥ v) = (Xᵀ *ᵥ v) ⬝ᵥ (Xᵀ *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, dot_mulVec_eq_transpose]
        rw [← hdv, hquad]
        exact Finset.sum_nonneg fun j _ => mul_self_nonneg _
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    have hG_eq : G = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by
      have hprod : (X * Xᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ) = 1 := by
        rw [hspec]
        calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)
            = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
                simp [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => d i * (d i)⁻¹) * Uᵀ := by
                rw [hU2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          _ = U * Uᵀ := by
                have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) := by
                  ext i; exact mul_inv_cancel₀ (hd_pos i).ne'
                rw [this, Matrix.diagonal_one, Matrix.mul_one]
          _ = 1 := hU1
      calc G = G * ((X * Xᵀ) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ)) := by
              rw [hprod, Matrix.mul_one]
        _ = (G * (X * Xᵀ)) * (U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ) := by
              simp [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (d i)⁻¹) * Uᵀ := by rw [hGX, Matrix.one_mul]
    have htrG : Matrix.trace G = ∑ i : Fin n, (d i)⁻¹ := by
      rw [hG_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
        Matrix.trace_diagonal]
    let w : Fin n → ℝ := Uᵀ *ᵥ u
    have hw_norm : ∑ i : Fin n, (w i) ^ 2 = 1 := by
      have h1 : w ⬝ᵥ w = u ⬝ᵥ u :=
        orth_mulVec_norm (U := Uᵀ) (by simpa [Matrix.transpose_transpose] using hU1) u
      rw [hu] at h1
      simpa [dotProduct, sq] using h1
    have hquad_u : ∑ i : Fin n, (d i)⁻¹ * (w i) ^ 2 = (s_min ^ 2)⁻¹ := by
      have h1 : u ⬝ᵥ (G *ᵥ u) = (s_min ^ 2)⁻¹ := by
        rw [hGu, dotProduct_smul, hu, smul_eq_mul, mul_one]
      rw [← h1, orth_spec_quad_eq hG_eq u]
    have hsum_le : ∑ i : Fin n, (d i)⁻¹ * (w i) ^ 2 ≤ ∑ i : Fin n, (d i)⁻¹ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hwi_le : (w i) ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => (w j) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
        linarith
      calc (d i)⁻¹ * (w i) ^ 2 ≤ (d i)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hwi_le (inv_nonneg.mpr (hd_pos i).le)
        _ = (d i)⁻¹ := mul_one _
    rw [div_eq_mul_inv, htrG]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg σ)
  · intro c₁ hc₁ hp hlo
    have hcp : 0 < c₁ * (p : ℝ) := mul_pos hc₁ (Nat.cast_pos.mpr hp)
    have htr_le := (inv_symm_lower_bounds hGram hXG hGX hcp hlo).2.1
    rw [Fintype.card_fin] at htr_le
    exact mul_le_mul_of_nonneg_left htr_le (sq_nonneg σ)

/-- **D05 Theorem 4 (Bartlett–Long–Lugosi–Tsigler 2020 Benign Overfitting Variance Bound)**:
Split features into `k` head modes (`Z_head : n × k`, strictly positive `lam_head`) and `q` tail
modes (`Z_tail : n × q`, non-negative `lam_tail`), forming `X = [Z_head diag(√lam_head),
Z_tail diag(√lam_tail)]` and `SigmaM = diag(lam_head, lam_tail)`.
Let `A_tail = Z_tail diag(lam_tail) Z_tailᵀ`, `S₁ = ∑ lam_tail`, `S₂ = ∑ lam_tail²`.
Under `μ_min I ≼ A_tail ≼ μ_max I`, `‖Z_head v‖² ≥ c_z n ‖v‖²`, `‖z_tail,j‖² ≤ C_z n`, and
`μ_min ≥ c_μ S₁`:
`σ² · tr(G X SigmaM Xᵀ G) ≤ σ² · ((μ_max / (μ_min · c_z)) · (k / n) + (C_z / c_μ²) · (n · S₂ / S₁²))`.
Notice that `lam_head` cancels completely via the exact Woodbury identity. -/
theorem bartlett_benign_overfitting_variance_bound {n k q : ℕ}
    (Z_head : Matrix (Fin n) (Fin k) ℝ) (lam_head : Fin k → ℝ)
    (Z_tail : Matrix (Fin n) (Fin q) ℝ) (lam_tail : Fin q → ℝ)
    (hlam_head : ∀ j : Fin k, 0 < lam_head j)
    (hlam_tail : ∀ j : Fin q, 0 ≤ lam_tail j)
    {μ_min μ_max c_z C_z c_μ : ℝ}
    (hμ_min : 0 < μ_min) (hμ_max : μ_min ≤ μ_max)
    (hc_z : 0 < c_z) (hC_z : 0 ≤ C_z) (hc_μ : 0 < c_μ) (hn : 0 < n)
    (hA_tail_lo : ∀ v : Fin n → ℝ,
      μ_min * (v ⬝ᵥ v) ≤
        v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v))
    (hA_tail_hi : ∀ v : Fin n → ℝ,
      v ⬝ᵥ ((Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ) *ᵥ v) ≤
        μ_max * (v ⬝ᵥ v))
    (hZ_head_lo : ∀ v : Fin k → ℝ,
      c_z * (n : ℝ) * (v ⬝ᵥ v) ≤ (Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v))
    (hz_tail_hi : ∀ j : Fin q,
      (fun i => Z_tail i j) ⬝ᵥ (fun i => Z_tail i j) ≤ C_z * (n : ℝ))
    (hμ_tail : c_μ * (∑ j : Fin q, lam_tail j) ≤ μ_min)
    (σ : ℝ) :
    let X : Matrix (Fin n) (Fin k ⊕ Fin q) ℝ :=
      fun i j => Sum.elim (fun r => Z_head i r * Real.sqrt (lam_head r))
                          (fun s => Z_tail i s * Real.sqrt (lam_tail s)) j
    let SigmaM : Matrix (Fin k ⊕ Fin q) (Fin k ⊕ Fin q) ℝ :=
      Matrix.diagonal (Sum.elim lam_head lam_tail)
    let S1 : ℝ := ∑ j : Fin q, lam_tail j
    let S2 : ℝ := ∑ j : Fin q, (lam_tail j) ^ 2
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * ((μ_max / (μ_min * c_z)) * ((k : ℝ) / (n : ℝ)) +
                 (C_z / c_μ ^ 2) * ((n : ℝ) * S2 / S1 ^ 2)) := by
  intro X SigmaM S1 S2
  let A_head : Matrix (Fin n) (Fin n) ℝ := Z_head * Matrix.diagonal lam_head * Z_headᵀ
  let A_tail : Matrix (Fin n) (Fin n) ℝ := Z_tail * Matrix.diagonal lam_tail * Z_tailᵀ
  let A : Matrix (Fin n) (Fin n) ℝ := X * Xᵀ
  have hA_tail_sym : A_tailᵀ = A_tail := by
    dsimp only [A_tail]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hA_head_sym : A_headᵀ = A_head := by
    dsimp only [A_head]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
  have hA_eq : A = A_head + A_tail := by
    ext i j
    dsimp only [A, A_head, A_tail, X]
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hsq : Real.sqrt (lam_head r) * Real.sqrt (lam_head r) = lam_head r :=
        Real.mul_self_sqrt (hlam_head r).le
      calc Z_head i r * Real.sqrt (lam_head r) * (Z_head j r * Real.sqrt (lam_head r))
          = Z_head i r * (Real.sqrt (lam_head r) * Real.sqrt (lam_head r)) * Z_head j r := by ring
        _ = Z_head i r * lam_head r * Z_head j r := by rw [hsq]
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hsq : Real.sqrt (lam_tail s) * Real.sqrt (lam_tail s) = lam_tail s :=
        Real.mul_self_sqrt (hlam_tail s)
      calc Z_tail i s * Real.sqrt (lam_tail s) * (Z_tail j s * Real.sqrt (lam_tail s))
          = Z_tail i s * (Real.sqrt (lam_tail s) * Real.sqrt (lam_tail s)) * Z_tail j s := by ring
        _ = Z_tail i s * lam_tail s * Z_tail j s := by rw [hsq]
  have hA_sym : Aᵀ = A := by rw [hA_eq, Matrix.transpose_add, hA_head_sym, hA_tail_sym]
  have hA_head_psd : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A_head *ᵥ v) := by
    intro v
    dsimp only [A_head]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_eq_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_nonneg fun r _ => by
      have : (Z_headᵀ *ᵥ v) r * (lam_head r * (Z_headᵀ *ᵥ v) r) =
          lam_head r * ((Z_headᵀ *ᵥ v) r) ^ 2 := by ring
      rw [this]; exact mul_nonneg (hlam_head r).le (sq_nonneg _)
  have hA_lo : ∀ v : Fin n → ℝ, μ_min * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
    intro v
    rw [hA_eq, Matrix.add_mulVec, dotProduct_add]
    linarith [hA_head_psd v, hA_tail_lo v]
  rcases exists_inv_of_symm_pd hA_sym hμ_min hA_lo with ⟨G, hAG, hGA⟩
  rcases exists_inv_of_symm_pd hA_tail_sym hμ_min hA_tail_lo with ⟨G_tail, hTG, hGT⟩
  have hGt : Gᵀ = G := inv_eq_transpose_of_symm hA_sym hAG hGA
  have hG_tail_t : G_tailᵀ = G_tail := inv_eq_transpose_of_symm hA_tail_sym hTG hGT
  have hμ_max_pos : 0 < μ_max := lt_of_lt_of_le hμ_min hμ_max
  have hG_low := inv_symm_lower_bounds hA_sym hAG hGA hμ_min hA_lo
  have hG_tail_low := inv_symm_lower_bounds hA_tail_sym hTG hGT hμ_min hA_tail_lo
  -- Split exact variance trace into head + tail modes
  have hdecomp : Matrix.trace (G * X * SigmaM * Xᵀ * G) =
      Matrix.trace ((G * Z_head * Matrix.diagonal lam_head)ᵀ *
        (G * Z_head * Matrix.diagonal lam_head)) +
      ∑ s : Fin q, (lam_tail s) ^ 2 *
        ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s))) := by
    have hXSigmaMX : X * SigmaM * Xᵀ =
        Z_head * Matrix.diagonal (fun r => (lam_head r) ^ 2) * Z_headᵀ +
        Z_tail * Matrix.diagonal (fun s => (lam_tail s) ^ 2) * Z_tailᵀ := by
      ext i j
      dsimp only [X, SigmaM]
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
        Matrix.add_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Sum.elim_inl, Sum.elim_inr]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        have hsq : Real.sqrt (lam_head r) * Real.sqrt (lam_head r) = lam_head r :=
          Real.mul_self_sqrt (hlam_head r).le
        calc Z_head i r * Real.sqrt (lam_head r) * lam_head r *
              (Z_head j r * Real.sqrt (lam_head r))
            = Z_head i r * (Real.sqrt (lam_head r) * Real.sqrt (lam_head r)) * lam_head r *
                Z_head j r := by ring
          _ = Z_head i r * (lam_head r) ^ 2 * Z_head j r := by rw [hsq]; ring
      · refine Finset.sum_congr rfl fun s _ => ?_
        have hsq : Real.sqrt (lam_tail s) * Real.sqrt (lam_tail s) = lam_tail s :=
          Real.mul_self_sqrt (hlam_tail s)
        calc Z_tail i s * Real.sqrt (lam_tail s) * lam_tail s *
              (Z_tail j s * Real.sqrt (lam_tail s))
            = Z_tail i s * (Real.sqrt (lam_tail s) * Real.sqrt (lam_tail s)) * lam_tail s *
                Z_tail j s := by ring
          _ = Z_tail i s * (lam_tail s) ^ 2 * Z_tail j s := by rw [hsq]; ring
    have hGXSigmaMXG : G * X * SigmaM * Xᵀ * G =
        G * (Z_head * Matrix.diagonal (fun r => (lam_head r) ^ 2) * Z_headᵀ) * G +
        G * (Z_tail * Matrix.diagonal (fun s => (lam_tail s) ^ 2) * Z_tailᵀ) * G := by
      have : G * X * SigmaM * Xᵀ * G = G * (X * SigmaM * Xᵀ) * G := by simp [Matrix.mul_assoc]
      rw [this, hXSigmaMX, Matrix.mul_add, Matrix.add_mul]
    rw [hGXSigmaMXG, Matrix.trace_add]
    congr 1
    · have hd2 : Matrix.diagonal lam_head * Matrix.diagonal lam_head =
          Matrix.diagonal (fun r => (lam_head r) ^ 2) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext r; ring
      have hswap :
          Matrix.trace ((G * Z_head * Matrix.diagonal lam_head)ᵀ *
            (G * Z_head * Matrix.diagonal lam_head)) =
          Matrix.trace ((G * Z_head * Matrix.diagonal lam_head) *
            (G * Z_head * Matrix.diagonal lam_head)ᵀ) := Matrix.trace_mul_comm _ _
      rw [hswap]
      simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, hGt, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal lam_head) (Matrix.diagonal lam_head), hd2]
    · have hd2 : Matrix.diagonal lam_tail * Matrix.diagonal lam_tail =
          Matrix.diagonal (fun s => (lam_tail s) ^ 2) := by
        rw [Matrix.diagonal_mul_diagonal]; congr 1; ext s; ring
      have htr_tail :
          Matrix.trace (G * (Z_tail * Matrix.diagonal (fun s => (lam_tail s) ^ 2) * Z_tailᵀ) * G) =
          Matrix.trace ((G * Z_tail * Matrix.diagonal lam_tail)ᵀ *
            (G * Z_tail * Matrix.diagonal lam_tail)) := by
        rw [Matrix.trace_mul_comm (G * Z_tail * Matrix.diagonal lam_tail)ᵀ
          (G * Z_tail * Matrix.diagonal lam_tail)]
        simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, hGt, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (Matrix.diagonal lam_tail) (Matrix.diagonal lam_tail), hd2]
      rw [htr_tail, Matrix.trace]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
      calc ∑ i : Fin n,
            (G * Z_tail * Matrix.diagonal lam_tail) i s *
              (G * Z_tail * Matrix.diagonal lam_tail) i s
          = ∑ i : Fin n, (lam_tail s) ^ 2 *
              ((G *ᵥ (fun r => Z_tail r s)) i * (G *ᵥ (fun r => Z_tail r s)) i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hent : (G * Z_tail * Matrix.diagonal lam_tail) i s =
                  (G *ᵥ (fun r => Z_tail r s)) i * lam_tail s := by
                simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.mulVec, dotProduct]
              rw [hent]; ring
        _ = (lam_tail s) ^ 2 *
              ∑ i : Fin n, (G *ᵥ (fun r => Z_tail r s)) i * (G *ᵥ (fun r => Z_tail r s)) i := by
              rw [← Finset.mul_sum]
  -- Head bound via exact Woodbury identity: `G Z_head Λ_head = G_tail Z_head H⁻¹`
  have hhead_le :
      Matrix.trace ((G * Z_head * Matrix.diagonal lam_head)ᵀ *
        (G * Z_head * Matrix.diagonal lam_head)) ≤
      (μ_max / (μ_min * c_z)) * ((k : ℝ) / (n : ℝ)) := by
    let Mk : Matrix (Fin k) (Fin k) ℝ := Z_headᵀ * G_tail * Z_head
    let H : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun r => (lam_head r)⁻¹) + Mk
    let α : ℝ := c_z * (n : ℝ) / μ_max
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hα_pos : 0 < α := div_pos (mul_pos hc_z hn_pos) hμ_max_pos
    have hMk_sym : Mkᵀ = Mk := by
      dsimp only [Mk]; simp [Matrix.transpose_mul, hG_tail_t, Matrix.mul_assoc]
    have hH_sym : Hᵀ = H := by
      dsimp only [H]; rw [Matrix.transpose_add, Matrix.diagonal_transpose, hMk_sym]
    have hMk_le_H : ∀ v : Fin k → ℝ, v ⬝ᵥ (Mk *ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := by
      intro v
      dsimp only [H]
      rw [Matrix.add_mulVec, dotProduct_add]
      have hnn : 0 ≤ v ⬝ᵥ (Matrix.diagonal (fun r => (lam_head r)⁻¹) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_nonneg fun r _ => by
          have : v r * ((lam_head r)⁻¹ * v r) = (lam_head r)⁻¹ * (v r) ^ 2 := by ring
          rw [this]; exact mul_nonneg (inv_nonneg.mpr (hlam_head r).le) (sq_nonneg _)
      linarith
    have hH_lo : ∀ v : Fin k → ℝ, α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v) := by
      intro v
      have hMk_lo : α * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Mk *ᵥ v) := by
        dsimp only [Mk, α]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_eq_transpose]
        have h1 := inv_symm_quad_ge_of_le hA_tail_sym hTG hGT hμ_min hA_tail_lo hA_tail_hi
          (Z_head *ᵥ v)
        have h2 := hZ_head_lo v
        calc (c_z * (n : ℝ) / μ_max) * (v ⬝ᵥ v)
            = (1 / μ_max) * (c_z * (n : ℝ) * (v ⬝ᵥ v)) := by ring
          _ ≤ (1 / μ_max) * ((Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (Z_head *ᵥ v) ⬝ᵥ (G_tail *ᵥ (Z_head *ᵥ v)) := h1
      exact le_trans hMk_lo (hMk_le_H v)
    rcases exists_inv_of_symm_pd hH_sym hα_pos hH_lo with ⟨Hinv, hHHinv, hHinvH⟩
    have hHinv_t : Hinvᵀ = Hinv := inv_eq_transpose_of_symm hH_sym hHHinv hHinvH
    have hwoodbury : G * Z_head * Matrix.diagonal lam_head = G_tail * Z_head * Hinv := by
      have hmul : A * (G_tail * Z_head * Hinv) = Z_head * Matrix.diagonal lam_head := by
        rw [hA_eq, Matrix.add_mul, add_comm]
        have h1 : A_tail * (G_tail * Z_head * Hinv) = Z_head * Hinv := by
          calc A_tail * (G_tail * Z_head * Hinv)
              = (A_tail * G_tail) * (Z_head * Hinv) := by simp [Matrix.mul_assoc]
            _ = Z_head * Hinv := by rw [hTG, Matrix.one_mul]
        have h2 : A_head * (G_tail * Z_head * Hinv) =
            Z_head * Matrix.diagonal lam_head * Mk * Hinv := by
          dsimp only [A_head, Mk]; simp [Matrix.mul_assoc]
        have hdiag : Matrix.diagonal lam_head * Matrix.diagonal (fun r => (lam_head r)⁻¹) = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have : (fun r => lam_head r * (lam_head r)⁻¹) = fun _ => (1 : ℝ) := by
            ext r; exact mul_inv_cancel₀ (hlam_head r).ne'
          rw [this, Matrix.diagonal_one]
        rw [h1, h2]
        calc Z_head * Hinv + Z_head * Matrix.diagonal lam_head * Mk * Hinv
            = Z_head * (Matrix.diagonal lam_head * Matrix.diagonal (fun r => (lam_head r)⁻¹)) * Hinv +
              Z_head * Matrix.diagonal lam_head * Mk * Hinv := by rw [hdiag, Matrix.mul_one]
          _ = Z_head * Matrix.diagonal lam_head *
                (Matrix.diagonal (fun r => (lam_head r)⁻¹) + Mk) * Hinv := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = Z_head * Matrix.diagonal lam_head * (H * Hinv) := by
                dsimp only [H]; simp only [Matrix.mul_assoc]
          _ = Z_head * Matrix.diagonal lam_head := by rw [hHHinv, Matrix.mul_one]
      calc G * Z_head * Matrix.diagonal lam_head
          = G * (A * (G_tail * Z_head * Hinv)) := by rw [hmul]; simp [Matrix.mul_assoc]
        _ = (G * A) * (G_tail * Z_head * Hinv) := by simp [Matrix.mul_assoc]
        _ = G_tail * Z_head * Hinv := by rw [hGA, Matrix.one_mul]
    have htrHinv_le : Matrix.trace Hinv ≤ (k : ℝ) / α := by
      have := (inv_symm_lower_bounds hH_sym hHHinv hHinvH hα_pos hH_lo).2.1
      simpa [Fintype.card_fin] using this
    rw [hwoodbury]
    have hstep1 :
        Matrix.trace ((G_tail * Z_head * Hinv)ᵀ * (G_tail * Z_head * Hinv)) ≤
          (1 / μ_min) * Matrix.trace (Hinv * Mk * Hinv) := by
      have hLHS : (G_tail * Z_head * Hinv)ᵀ * (G_tail * Z_head * Hinv) =
          (G_tail * (Z_head * Hinv))ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ) *
            (G_tail * (Z_head * Hinv)) := by
        simp [Matrix.mul_assoc]
      have hRHS_eq : Hinv * Mk * Hinv = (Z_head * Hinv)ᵀ * G_tail * (Z_head * Hinv) := by
        dsimp only [Mk]; simp [Matrix.transpose_mul, hHinv_t, Matrix.mul_assoc]
      rw [hLHS, trace_conj_eq_sum_quad (G_tail * (Z_head * Hinv)) 1,
        hRHS_eq, trace_conj_eq_sum_quad (Z_head * Hinv) G_tail, Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      simpa [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] using
        hG_tail_low.2.2 ((Z_head * Hinv) *ᵥ Pi.single r 1)
    have hstep2 : Matrix.trace (Hinv * Mk * Hinv) ≤ Matrix.trace Hinv := by
      calc Matrix.trace (Hinv * Mk * Hinv)
          = Matrix.trace (Hinvᵀ * Mk * Hinv) := by rw [hHinv_t]
        _ = ∑ r : Fin k, (Hinv *ᵥ Pi.single r 1) ⬝ᵥ (Mk *ᵥ (Hinv *ᵥ Pi.single r 1)) :=
              trace_conj_eq_sum_quad Hinv Mk
        _ ≤ ∑ r : Fin k, (Hinv *ᵥ Pi.single r 1) ⬝ᵥ (H *ᵥ (Hinv *ᵥ Pi.single r 1)) :=
              Finset.sum_le_sum fun r _ => hMk_le_H _
        _ = Matrix.trace (Hinvᵀ * H * Hinv) := (trace_conj_eq_sum_quad Hinv H).symm
        _ = Matrix.trace Hinv := by rw [hHinv_t, Matrix.mul_assoc, hHHinv, Matrix.mul_one]
    calc Matrix.trace ((G_tail * Z_head * Hinv)ᵀ * (G_tail * Z_head * Hinv))
        ≤ (1 / μ_min) * Matrix.trace (Hinv * Mk * Hinv) := hstep1
      _ ≤ (1 / μ_min) * Matrix.trace Hinv :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ ≤ (1 / μ_min) * ((k : ℝ) / α) :=
          mul_le_mul_of_nonneg_left htrHinv_le (by positivity)
      _ = (μ_max / (μ_min * c_z)) * ((k : ℝ) / (n : ℝ)) := by
          dsimp only [α]
          field_simp [hμ_min.ne', hμ_max_pos.ne', hc_z.ne', hn_pos.ne']
  -- Tail bound via `‖G z_j‖² ≤ μ_min⁻² ‖z_j‖²` and `μ_min ≥ c_μ S₁`
  have htail_le :
      ∑ s : Fin q, (lam_tail s) ^ 2 *
        ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s))) ≤
      (C_z / c_μ ^ 2) * ((n : ℝ) * S2 / S1 ^ 2) := by
    have hstep1 :
        ∑ s : Fin q, (lam_tail s) ^ 2 *
          ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s))) ≤
        (C_z * (n : ℝ) / μ_min ^ 2) * S2 := by
      calc ∑ s : Fin q, (lam_tail s) ^ 2 *
            ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s)))
          ≤ ∑ s : Fin q, (lam_tail s) ^ 2 * ((1 / μ_min ^ 2) * (C_z * (n : ℝ))) := by
              refine Finset.sum_le_sum fun s _ => ?_
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact le_trans (hG_low.1 _)
                (mul_le_mul_of_nonneg_left (hz_tail_hi s) (by positivity))
        _ = (C_z * (n : ℝ) / μ_min ^ 2) * S2 := by
              dsimp only [S2]; rw [← Finset.sum_mul]; ring
    by_cases hS1 : S1 = 0
    · have hlam0 : ∀ s : Fin q, lam_tail s = 0 := fun s =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hlam_tail j)).mp hS1 s (Finset.mem_univ s)
      have hS2 : S2 = 0 := Finset.sum_eq_zero fun s _ => by simp [hlam0 s]
      have hLHS0 : ∑ s : Fin q, (lam_tail s) ^ 2 *
          ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s))) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [hlam0 s]
      rw [hLHS0, hS1, hS2]; simp
    · have hS1_pos : 0 < S1 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hlam_tail j) (Ne.symm hS1)
      have hμ_sq : (c_μ * S1) ^ 2 ≤ μ_min ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc_μ.le hS1_pos.le) hμ_tail 2
      have hdiv_le : 1 / μ_min ^ 2 ≤ 1 / (c_μ * S1) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (mul_pos hc_μ hS1_pos)) hμ_sq
      calc ∑ s : Fin q, (lam_tail s) ^ 2 *
            ((G *ᵥ (fun i => Z_tail i s)) ⬝ᵥ (G *ᵥ (fun i => Z_tail i s)))
          ≤ (C_z * (n : ℝ) / μ_min ^ 2) * S2 := hstep1
        _ = (1 / μ_min ^ 2) * (C_z * (n : ℝ) * S2) := by ring
        _ ≤ (1 / (c_μ * S1) ^ 2) * (C_z * (n : ℝ) * S2) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = (C_z / c_μ ^ 2) * ((n : ℝ) * S2 / S1 ^ 2) := by
            field_simp [hc_μ.ne', hS1_pos.ne']
  refine ⟨G, hAG, hGA, ?_⟩
  rw [hdecomp]
  exact mul_le_mul_of_nonneg_left (add_le_add hhead_le htail_le) (sq_nonneg σ)

/-! ### 3. Finite-Capacity + Finite-Time Chinchilla Scaling Law & Compute-Optimal Frontier -/

/-- Excess population loss under finite capacity `N` (first `min N M` modes trained up to time
`T`, remaining modes `N + 1 .. M` left as irreducible approximation error). -/
noncomputable def capTimeLoss (a b : ℝ) (N M : ℕ) (T : ℝ) : ℝ :=
  spectralLoss a b (min N M) T + ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ (-b))

/-- **D05 Theorem 5 (Two-Sided Finite-Capacity + Finite-Time Chinchilla Scaling Law)**:
Extending `M04.spectral_powerlaw_scaling_law` (`λ_k = k^{-a}`, `c_k² = k^{-b}`, `a > 0, b > 1`):
for all `N ≥ 1` and `T ≥ 1`,
- Upper bound (all `M : ℕ`): `capTimeLoss a b N M T ≤ c_cap_hi * N^{-(b-1)} + c_opt_hi * T^{-(b-1)/a}`;
- Lower bound (all `M ≥ max (2 * N) (2 * ⌈T^{1/a}⌉)`):
  `(1/2) * (c_cap_lo * N^{-(b-1)} + c_opt_lo * T^{-(b-1)/a}) ≤ capTimeLoss a b N M T`. -/
theorem chinchilla_scaling_law {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    let γ : ℝ := (b - 1) / a
    let p : ℕ := Nat.ceil (b / a)
    let c_cap_lo : ℝ := (2 : ℝ) ^ (-b)
    let c_cap_hi : ℝ := 1 + 1 / (b - 1)
    let c_opt_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
    let c_opt_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * a - b + 1) +
        (1 + 1 / (b - 1))
    (0 < b - 1 ∧ 0 < γ ∧ 0 < c_cap_lo ∧ 0 < c_cap_hi ∧ 0 < c_opt_lo ∧ 0 < c_opt_hi) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      capTimeLoss a b N M T ≤
        c_cap_hi * (N : ℝ) ^ (-(b - 1)) + c_opt_hi * T ^ (-γ)) ∧
    (∀ N : ℕ, 1 ≤ N → ∀ T : ℝ, 1 ≤ T → ∀ M : ℕ,
      max (2 * N) (2 * Nat.ceil (T ^ (1 / a))) ≤ M →
      (1 / 2) * (c_cap_lo * (N : ℝ) ^ (-(b - 1)) + c_opt_lo * T ^ (-γ)) ≤
        capTimeLoss a b N M T) := by
  intro γ p c_cap_lo c_cap_hi c_opt_lo c_opt_hi
  have hm04 := spectral_powerlaw_scaling_law ha hb
  rcases hm04 with ⟨⟨hγ_pos, hopt_lo_pos, hopt_hi_pos⟩, hm04_hi, hm04_lo⟩
  have hb1 : 0 < b - 1 := by linarith
  refine ⟨⟨hb1, hγ_pos, Real.rpow_pos_of_pos (by norm_num) _, by positivity,
      hopt_lo_pos, hopt_hi_pos⟩, ?_, ?_⟩
  · intro N hN T hT M
    unfold capTimeLoss
    have hopt := hm04_hi T hT (min N M)
    have hcap := rpow_neg_tail_sum_le hb (K := N + 1) (M := M) (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmono : ((N + 1 : ℕ) : ℝ) ^ (-(b - 1)) ≤ (N : ℝ) ^ (-(b - 1)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hN_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN_pos _)
        (Real.rpow_le_rpow hN_pos.le (by exact_mod_cast (by omega : N ≤ N + 1)) hb1.le)
    have hcap' : ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ (-b)) ≤
        c_cap_hi * (N : ℝ) ^ (-(b - 1)) :=
      le_trans hcap (mul_le_mul_of_nonneg_left hmono (by positivity))
    linarith
  · intro N hN T hT M hM
    have h2N : 2 * N ≤ M := le_trans (le_max_left _ _) hM
    have h2K : 2 * Nat.ceil (T ^ (1 / a)) ≤ M := le_trans (le_max_right _ _) hM
    have hmin_eq : min N M = N := Nat.min_eq_left (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlb_cap : c_cap_lo * (N : ℝ) ^ (-(b - 1)) ≤ capTimeLoss a b N M T := by
      unfold capTimeLoss
      have hspec_nn : 0 ≤ spectralLoss a b (min N M) T :=
        Finset.sum_nonneg fun k _ =>
          mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Real.exp_pos _).le
      have hsub : Finset.Icc (N + 1) (2 * N) ⊆ Finset.Icc (N + 1) M := by
        intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      have hcard : ((Finset.Icc (N + 1) (2 * N)).card : ℝ) = (N : ℝ) := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : 2 * N + 1 - (N + 1) = N)
      have hterm : ∀ k ∈ Finset.Icc (N + 1) (2 * N),
          (2 : ℝ) ^ (-b) * (N : ℝ) ^ (-b) ≤ (k : ℝ) ^ (-b) := by
        intro k hk; simp only [Finset.mem_Icc] at hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk_le : (k : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * N)
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le,
          Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos b)
          (Real.rpow_le_rpow hk_pos.le hk_le (by linarith))
      have hcomb : (N : ℝ) * ((2 : ℝ) ^ (-b) * (N : ℝ) ^ (-b)) =
          c_cap_lo * (N : ℝ) ^ (-(b - 1)) := by
        dsimp only [c_cap_lo]
        have : (N : ℝ) * (N : ℝ) ^ (-b) = (N : ℝ) ^ (-(b - 1)) := by
          calc (N : ℝ) * (N : ℝ) ^ (-b)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-b) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + (-b)) := (Real.rpow_add hN_pos _ _).symm
            _ = (N : ℝ) ^ (-(b - 1)) := by congr 1; ring
        calc (N : ℝ) * ((2 : ℝ) ^ (-b) * (N : ℝ) ^ (-b))
            = (2 : ℝ) ^ (-b) * ((N : ℝ) * (N : ℝ) ^ (-b)) := by ring
          _ = (2 : ℝ) ^ (-b) * (N : ℝ) ^ (-(b - 1)) := by rw [this]
      have hsum_ge : c_cap_lo * (N : ℝ) ^ (-(b - 1)) ≤
          ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ (-b)) := by
        calc c_cap_lo * (N : ℝ) ^ (-(b - 1))
            = ∑ _k ∈ Finset.Icc (N + 1) (2 * N), ((2 : ℝ) ^ (-b) * (N : ℝ) ^ (-b)) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard, hcomb]
          _ ≤ ∑ k ∈ Finset.Icc (N + 1) (2 * N), ((k : ℝ) ^ (-b)) := Finset.sum_le_sum hterm
          _ ≤ ∑ k ∈ Finset.Icc (N + 1) M, ((k : ℝ) ^ (-b)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
                  Real.rpow_nonneg (Nat.cast_nonneg k) _
      linarith
    have hlb_opt : c_opt_lo * T ^ (-γ) ≤ capTimeLoss a b N M T := by
      have hge_spec : spectralLoss a b M T ≤ capTimeLoss a b N M T := by
        unfold capTimeLoss spectralLoss
        rw [hmin_eq]
        have hpart : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        rw [hpart, Finset.sum_union hdisj]
        refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
        have hexp : Real.exp (-2 * (k : ℝ) ^ (-a) * T) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ (k : ℝ) ^ (-a) := Real.rpow_nonneg (Nat.cast_nonneg k) _
          nlinarith
        calc ((k : ℝ) ^ (-b)) * Real.exp (-2 * (k : ℝ) ^ (-a) * T)
            ≤ ((k : ℝ) ^ (-b)) * 1 :=
              mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (Nat.cast_nonneg k) _)
          _ = (k : ℝ) ^ (-b) := mul_one _
      exact le_trans (hm04_lo T hT M h2K) hge_spec
    linarith

/-- Self-contained strict weighted AM-GM inequality from `Real.add_one_lt_exp`. -/
lemma weighted_am_gm_strict {w₁ w₂ x y : ℝ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw : w₁ + w₂ = 1) (hx : 0 < x) (hy : 0 < y) :
    x ^ w₁ * y ^ w₂ ≤ w₁ * x + w₂ * y ∧
    (x ^ w₁ * y ^ w₂ = w₁ * x + w₂ * y ↔ x = y) := by
  set m : ℝ := w₁ * x + w₂ * y
  have hm : 0 < m := by positivity
  have hlog_le : ∀ t : ℝ, 0 < t → Real.log t ≤ t - 1 := by
    intro t ht
    linarith [Real.add_one_le_exp (Real.log t), Real.exp_log ht]
  have hlog_lt : ∀ t : ℝ, 0 < t → t ≠ 1 → Real.log t < t - 1 := by
    intro t ht hne
    have hlog_ne : Real.log t ≠ 0 := by
      intro h0
      have := congrArg Real.exp h0
      rw [Real.exp_log ht, Real.exp_zero] at this
      exact hne this
    linarith [Real.add_one_lt_exp hlog_ne, Real.exp_log ht]
  have hlhs_pos : 0 < x ^ w₁ * y ^ w₂ :=
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
  have hlog_ratio :
      Real.log ((x ^ w₁ * y ^ w₂) / m) = w₁ * Real.log (x / m) + w₂ * Real.log (y / m) := by
    rw [Real.log_div hlhs_pos.ne' hm.ne', Real.log_mul (Real.rpow_pos_of_pos hx _).ne'
      (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hx, Real.log_rpow hy,
      Real.log_div hx.ne' hm.ne', Real.log_div hy.ne' hm.ne']
    have : w₁ * Real.log m + w₂ * Real.log m = Real.log m := by
      rw [← add_mul, hw, one_mul]
    linarith
  have hsum_zero : w₁ * (x / m - 1) + w₂ * (y / m - 1) = 0 := by
    have h1 : w₁ * (x / m) + w₂ * (y / m) = 1 :=
      calc w₁ * (x / m) + w₂ * (y / m) = (w₁ * x + w₂ * y) / m := by ring
        _ = 1 := div_self hm.ne'
    linarith
  have hle_zero : Real.log ((x ^ w₁ * y ^ w₂) / m) ≤ 0 := by
    rw [hlog_ratio]
    have h1 := mul_le_mul_of_nonneg_left (hlog_le (x / m) (div_pos hx hm)) hw₁.le
    have h2 := mul_le_mul_of_nonneg_left (hlog_le (y / m) (div_pos hy hm)) hw₂.le
    linarith
  have hle : x ^ w₁ * y ^ w₂ ≤ m := by
    have hexp := Real.exp_le_exp.mpr hle_zero
    rw [Real.exp_log (div_pos hlhs_pos hm), Real.exp_zero] at hexp
    exact (div_le_one hm).mp hexp
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hx_ne : x / m ≠ 1 := by
      intro h1
      have hxm : x = m := (div_eq_one_iff_eq hm.ne').mp h1
      have : w₂ * y = w₂ * x := by
        have hw1m : w₁ * x + w₂ * x = x := by rw [← add_mul, hw, one_mul]
        dsimp only [m] at hxm; linarith
      exact hne (mul_left_cancel₀ hw₂.ne' this).symm
    have h1 := mul_lt_mul_of_pos_left (hlog_lt (x / m) (div_pos hx hm) hx_ne) hw₁
    have h2 := mul_le_mul_of_nonneg_left (hlog_le (y / m) (div_pos hy hm)) hw₂.le
    have hlt : Real.log ((x ^ w₁ * y ^ w₂) / m) < 0 := by rw [hlog_ratio]; linarith
    rw [heq, div_self hm.ne', Real.log_one] at hlt
    exact lt_irrefl 0 hlt
  · intro hxy; subst hxy
    have hmul : x ^ w₁ * x ^ w₂ = x := by
      rw [← Real.rpow_add hx, hw, Real.rpow_one]
    dsimp only [m]
    rw [hmul, ← add_mul, hw, one_mul]

/-- **D05 Theorem 6 (Exact Chinchilla Compute-Optimal Allocation & 50/50 Zipfian Law)**:
For `f(N, T) = A · N^{-(b-1)} + B · T^{-(b-1)/a}` (`A, B, a > 0`, `b > 1`) under fixed compute
budget `N · T = C` (`C > 0`):
1. `N*(C) ∝ C^{1/(a+1)}` and `T*(C) ∝ C^{a/(a+1)}` uniquely minimize `f` on `N · T = C`;
2. Exact frontier loss `f(N*, T*) = (a + 1) · a^{-a/(a+1)} · A^{1/(a+1)} · B^{a/(a+1)} · C^{-(b-1)/(a+1)}`;
3. Exact balance law `a · A · (N*)^{-(b-1)} = B · (T*)^{-(b-1)/a}`;
4. Classic Zipfian `a = 1` specialization: `N* / T* = (A / B)^{1/(b-1)}`, `N*, T* ∝ √C`. -/
theorem chinchilla_compute_optimal_allocation {A B a b C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 1 < b) (hC : 0 < C) :
    let α : ℝ := b - 1
    let β : ℝ := (b - 1) / a
    let r : ℝ := (a * A / B) ^ (1 / (α + β))
    let Nstar : ℝ := r * C ^ (1 / (a + 1))
    let Tstar : ℝ := r⁻¹ * C ^ (a / (a + 1))
    let fstar : ℝ := (a + 1) * a ^ (-a / (a + 1)) * A ^ (1 / (a + 1)) *
        B ^ (a / (a + 1)) * C ^ (-(b - 1) / (a + 1))
    (0 < Nstar ∧ 0 < Tstar ∧ Nstar * Tstar = C) ∧
    (a * A * Nstar ^ (-α) = B * Tstar ^ (-β)) ∧
    (A * Nstar ^ (-α) + B * Tstar ^ (-β) = fstar) ∧
    (∀ N T : ℝ, 0 < N → 0 < T → N * T = C →
      fstar ≤ A * N ^ (-α) + B * T ^ (-β) ∧
      (A * N ^ (-α) + B * T ^ (-β) = fstar ↔ N = Nstar ∧ T = Tstar)) ∧
    (a = 1 → Nstar / Tstar = (A / B) ^ (1 / (b - 1))) := by
  intro α β r Nstar Tstar fstar
  have hα : 0 < α := by dsimp only [α]; linarith
  have hβ : 0 < β := div_pos hα ha
  have hαβ : 0 < α + β := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hratio_pos : 0 < a * A / B := by positivity
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hratio_pos _
  have hNstar_pos : 0 < Nstar := mul_pos hr_pos (Real.rpow_pos_of_pos hC _)
  have hTstar_pos : 0 < Tstar := mul_pos (inv_pos.mpr hr_pos) (Real.rpow_pos_of_pos hC _)
  have hNT_eq : Nstar * Tstar = C := by
    dsimp only [Nstar, Tstar]
    calc (r * C ^ (1 / (a + 1))) * (r⁻¹ * C ^ (a / (a + 1)))
        = (r * r⁻¹) * (C ^ (1 / (a + 1)) * C ^ (a / (a + 1))) := by ring
      _ = C ^ (1 / (a + 1) + a / (a + 1)) := by
          rw [mul_inv_cancel₀ hr_pos.ne', one_mul, ← Real.rpow_add hC]
      _ = C := by
          have : 1 / (a + 1) + a / (a + 1) = 1 := by field_simp [ha1.ne']; ring
          rw [this, Real.rpow_one]
  have hNstar_pow : Nstar ^ (α + β) = (a * A / B) * C ^ β := by
    dsimp only [Nstar, r]
    rw [Real.mul_rpow hr_pos.le (Real.rpow_nonneg hC.le _),
      ← Real.rpow_mul hratio_pos.le, one_div_mul_cancel hαβ.ne', Real.rpow_one,
      ← Real.rpow_mul hC.le]
    have hexp : 1 / (a + 1) * (α + β) = β := by
      dsimp only [α, β]; field_simp [ha.ne', ha1.ne']
    rw [hexp]
  have hbalance_iff : ∀ N T : ℝ, 0 < N → 0 < T → N * T = C →
      (a * A * N ^ (-α) = B * T ^ (-β) ↔ N = Nstar ∧ T = Tstar) := by
    intro N T hN hT hNT
    have hT_eq : T = C / N := by field_simp [hN.ne']; linarith
    have hpow_equiv : a * A * N ^ (-α) = B * T ^ (-β) ↔ N ^ (α + β) = (a * A / B) * C ^ β := by
      rw [hT_eq, Real.rpow_neg hN.le, Real.rpow_neg (div_pos hC hN).le,
        Real.div_rpow hC.le hN.le, inv_div, Real.rpow_add hN]
      have hNp : (N ^ α) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      have hCp : (C ^ β) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
      constructor
      · intro h
        have h1 : a * A * C ^ β = B * (N ^ α * N ^ β) := by
          field_simp [hNp, hCp] at h; linarith
        field_simp [hB.ne']; linarith
      · intro h
        have h1 : B * (N ^ α * N ^ β) = a * A * C ^ β := by
          field_simp [hB.ne'] at h; linarith
        field_simp [hNp, hCp]; linarith
    rw [hpow_equiv, ← hNstar_pow]
    constructor
    · intro hEq
      have hN_eq : N = Nstar := by
        have h1 := congrArg (fun x => x ^ (1 / (α + β))) hEq
        dsimp only at h1
        rw [← Real.rpow_mul hN.le, ← Real.rpow_mul hNstar_pos.le,
          mul_one_div_cancel hαβ.ne', Real.rpow_one, Real.rpow_one] at h1
        exact h1
      have hT_eq' : T = Tstar := by
        have : Nstar * T = Nstar * Tstar := by rw [← hN_eq, hNT, ← hNT_eq, hN_eq]
        exact mul_left_cancel₀ hNstar_pos.ne' this
      exact ⟨hN_eq, hT_eq'⟩
    · rintro ⟨rfl, _⟩; rfl
  have hamgm : ∀ N T : ℝ, 0 < N → 0 < T → N * T = C →
      fstar ≤ A * N ^ (-α) + B * T ^ (-β) ∧
      (A * N ^ (-α) + B * T ^ (-β) = fstar ↔ N = Nstar ∧ T = Tstar) := by
    intro N T hN hT hNT
    set w₁ : ℝ := 1 / (a + 1)
    set w₂ : ℝ := a / (a + 1)
    set x : ℝ := (a + 1) * A * N ^ (-α)
    set y : ℝ := ((a + 1) / a) * B * T ^ (-β)
    have hw₁ : 0 < w₁ := div_pos zero_lt_one ha1
    have hw₂ : 0 < w₂ := div_pos ha ha1
    have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [ha1.ne']; ring
    have hx : 0 < x := by
      dsimp only [x]; exact mul_pos (mul_pos ha1 hA) (Real.rpow_pos_of_pos hN _)
    have hy : 0 < y := by
      dsimp only [y]; exact mul_pos (mul_pos (div_pos ha1 ha) hB) (Real.rpow_pos_of_pos hT _)
    have harith : w₁ * x + w₂ * y = A * N ^ (-α) + B * T ^ (-β) := by
      dsimp only [w₁, w₂, x, y]; field_simp [ha.ne', ha1.ne']
    have hgeom : x ^ w₁ * y ^ w₂ = fstar := by
      dsimp only [x, y, w₁, w₂, fstar]
      rw [Real.mul_rpow (mul_nonneg ha1.le hA.le) (Real.rpow_nonneg hN.le _),
        Real.mul_rpow ha1.le hA.le,
        Real.mul_rpow (mul_nonneg (div_nonneg ha1.le ha.le) hB.le) (Real.rpow_nonneg hT.le _),
        Real.mul_rpow (div_nonneg ha1.le ha.le) hB.le,
        Real.div_rpow ha1.le ha.le,
        ← Real.rpow_mul hN.le, ← Real.rpow_mul hT.le]
      have ha1_comb : (a + 1) ^ (1 / (a + 1)) * (a + 1) ^ (a / (a + 1)) = a + 1 := by
        rw [← Real.rpow_add ha1]
        have : 1 / (a + 1) + a / (a + 1) = 1 := by field_simp [ha1.ne']; ring
        rw [this, Real.rpow_one]
      have ha_inv : ((a ^ (a / (a + 1)))⁻¹ : ℝ) = a ^ (-a / (a + 1)) := by
        rw [← Real.rpow_neg ha.le]; congr 1; ring
      have hC_comb :
          N ^ (-α * (1 / (a + 1))) * T ^ (-β * (a / (a + 1))) =
            C ^ (-(b - 1) / (a + 1)) := by
        have e1 : -α * (1 / (a + 1)) = -(b - 1) / (a + 1) := by dsimp only [α]; ring
        have e2 : -β * (a / (a + 1)) = -(b - 1) / (a + 1) := by
          dsimp only [β]; field_simp [ha.ne', ha1.ne']
        rw [e1, e2, ← Real.mul_rpow hN.le hT.le, hNT]
      calc (a + 1) ^ (1 / (a + 1)) * A ^ (1 / (a + 1)) * N ^ (-α * (1 / (a + 1))) *
            ((a + 1) ^ (a / (a + 1)) / a ^ (a / (a + 1)) * B ^ (a / (a + 1)) *
              T ^ (-β * (a / (a + 1))))
          = ((a + 1) ^ (1 / (a + 1)) * (a + 1) ^ (a / (a + 1))) *
              (a ^ (a / (a + 1)))⁻¹ * A ^ (1 / (a + 1)) * B ^ (a / (a + 1)) *
              (N ^ (-α * (1 / (a + 1))) * T ^ (-β * (a / (a + 1)))) := by ring
        _ = (a + 1) * a ^ (-a / (a + 1)) * A ^ (1 / (a + 1)) *
              B ^ (a / (a + 1)) * C ^ (-(b - 1) / (a + 1)) := by
              rw [ha1_comb, ha_inv, hC_comb]
    have hxy_iff : x = y ↔ a * A * N ^ (-α) = B * T ^ (-β) := by
      dsimp only [x, y]
      constructor
      · intro h
        calc a * A * N ^ (-α) = (a / (a + 1)) * ((a + 1) * A * N ^ (-α)) := by field_simp [ha1.ne']
          _ = (a / (a + 1)) * ((a + 1) / a * B * T ^ (-β)) := by rw [h]
          _ = B * T ^ (-β) := by field_simp [ha.ne', ha1.ne']
      · intro h
        calc (a + 1) * A * N ^ (-α) = ((a + 1) / a) * (a * A * N ^ (-α)) := by field_simp [ha.ne']
          _ = ((a + 1) / a) * (B * T ^ (-β)) := by rw [h]
          _ = (a + 1) / a * B * T ^ (-β) := by ring
    have hwam := weighted_am_gm_strict hw₁ hw₂ hw hx hy
    rw [hgeom, harith] at hwam
    refine ⟨hwam.1, ?_⟩
    rw [eq_comm, hwam.2, hxy_iff, hbalance_iff N T hN hT hNT]
  have hstar_opt := hamgm Nstar Tstar hNstar_pos hTstar_pos hNT_eq
  refine ⟨⟨hNstar_pos, hTstar_pos, hNT_eq⟩,
    (hbalance_iff Nstar Tstar hNstar_pos hTstar_pos hNT_eq).mpr ⟨rfl, rfl⟩,
    hstar_opt.2.mpr ⟨rfl, rfl⟩, hamgm, ?_⟩
  intro ha1_eq
  subst ha1_eq
  dsimp only [Nstar, Tstar, r, α, β]
  have h1 : (1 : ℝ) * A / B = A / B := by ring
  have h2 : b - 1 + (b - 1) / 1 = 2 * (b - 1) := by ring
  have h3 : (1 : ℝ) / (1 + 1) = (1 / 2 : ℝ) := by norm_num
  rw [h1, h2, h3]
  have hC2 : C ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hC _).ne'
  have hABp : (A / B) ^ (1 / (2 * (b - 1))) ≠ 0 :=
    (Real.rpow_pos_of_pos (div_pos hA hB) _).ne'
  calc ((A / B) ^ (1 / (2 * (b - 1))) * C ^ (1 / 2 : ℝ)) /
        (((A / B) ^ (1 / (2 * (b - 1))))⁻¹ * C ^ (1 / 2 : ℝ))
      = (A / B) ^ (1 / (2 * (b - 1))) * (A / B) ^ (1 / (2 * (b - 1))) := by
          field_simp [hC2, hABp]
    _ = (A / B) ^ (1 / (2 * (b - 1)) + 1 / (2 * (b - 1))) :=
          (Real.rpow_add (div_pos hA hB) _ _).symm
    _ = (A / B) ^ (1 / (b - 1)) := by congr 1; field_simp [hα.ne']; ring

/-! ### 4. Concrete Quantitative Witnesses -/

/-- Exact spiked benign-overfitting family (`n` samples, `1` arbitrarily huge spike `λ_head = M`,
`n · m` tail modes of weight `1 / m` with `‖z_tail‖² = n`):
satisfies `A_tail = n I_n`, `S₁ = n`, `S₂ = n / m`, `R_k = n m`, and
`varTrace ≤ σ² · (1 / n + 1 / m)` independent of `M`! -/
theorem spiked_benign_overfitting_family {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {M : ℝ} (hM : 0 < M) (σ : ℝ) :
    let Z_head : Matrix (Fin n) (Fin 1) ℝ :=
      fun i _ => if i.1 = 0 then Real.sqrt (n : ℝ) else 0
    let Z_tail : Matrix (Fin n) (Fin (n * m)) ℝ :=
      fun i j => if i = (finProdFinEquiv.symm j).1 then Real.sqrt (n : ℝ) else 0
    let X : Matrix (Fin n) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      fun i j => Sum.elim (fun _ => Z_head i 0 * Real.sqrt M)
                          (fun s => Z_tail i s * Real.sqrt (1 / (m : ℝ))) j
    let SigmaM : Matrix (Fin 1 ⊕ Fin (n * m)) (Fin 1 ⊕ Fin (n * m)) ℝ :=
      Matrix.diagonal (Sum.elim (fun _ => M) (fun _ => 1 / (m : ℝ)))
    ∃ G : Matrix (Fin n) (Fin n) ℝ,
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤
        σ ^ 2 * (1 / (n : ℝ) + 1 / (m : ℝ)) := by
  intro Z_head Z_tail X SigmaM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hAtail_eq :
      Z_tail * Matrix.diagonal (fun _ : Fin (n * m) => 1 / (m : ℝ)) * Z_tailᵀ =
        (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Z_tail, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      have hterm : ∀ r : Fin n,
          ∑ _s : Fin m,
            (if i = r then Real.sqrt (n : ℝ) else 0) * (1 / (m : ℝ)) *
              (if i = r then Real.sqrt (n : ℝ) else 0) =
          if i = r then (n : ℝ) else 0 := by
        intro r
        by_cases hir : i = r
        · subst hir
          simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          calc (m : ℝ) * (Real.sqrt (n : ℝ) * (1 / (m : ℝ)) * Real.sqrt (n : ℝ))
              = ((m : ℝ) * (1 / (m : ℝ))) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
            _ = (n : ℝ) := by rw [mul_one_div_cancel hm_ne, one_mul, hsq]
        · simp [hir]
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun _ _ => ?_
      by_cases hir : i = r
      · subst hir; simp [Ne.symm hij]
      · simp [hir]
  have hS1 : ∑ _j : Fin (n * m), (1 / (m : ℝ)) = (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hm_pos.ne']
  have hS2 : ∑ _j : Fin (n * m), (1 / (m : ℝ)) ^ 2 = (n : ℝ) / (m : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hm_pos.ne']
  have hZ_head_lo : ∀ v : Fin 1 → ℝ,
      1 * (n : ℝ) * (v ⬝ᵥ v) ≤ (Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v) := by
    intro v
    have hRHS : (Z_head *ᵥ v) ⬝ᵥ (Z_head *ᵥ v) = (n : ℝ) * (v 0 * v 0) := by
      simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, Z_head]
      have hterm : ∀ i : Fin n,
          ((if i.1 = 0 then Real.sqrt (n : ℝ) else 0) * v 0) *
            ((if i.1 = 0 then Real.sqrt (n : ℝ) else 0) * v 0) =
          if i = ⟨0, hn⟩ then (n : ℝ) * (v 0 * v 0) else 0 := by
        intro i
        by_cases h0 : i = ⟨0, hn⟩
        · subst h0
          simp only [↓reduceIte]
          have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
            Real.mul_self_sqrt hn_pos.le
          calc Real.sqrt (n : ℝ) * v 0 * (Real.sqrt (n : ℝ) * v 0)
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * (v 0 * v 0) := by ring
            _ = (n : ℝ) * (v 0 * v 0) := by rw [hsq]
        · have hne : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          simp [h0, hne]
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp
    rw [hRHS]
    simp [dotProduct]
  have hz_tail_hi : ∀ j : Fin (n * m),
      (fun i => Z_tail i j) ⬝ᵥ (fun i => Z_tail i j) ≤ 1 * (n : ℝ) := by
    intro j
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt hn_pos.le
    have hterm : ∀ i : Fin n, Z_tail i j * Z_tail i j =
        if i = (finProdFinEquiv.symm j).1 then (n : ℝ) else 0 := by
      intro i; dsimp only [Z_tail]; split_ifs <;> simp [hsq]
    simp only [dotProduct, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, le_refl]
  have hmain := bartlett_benign_overfitting_variance_bound
    Z_head (fun _ => M) Z_tail (fun _ => 1 / (m : ℝ))
    (fun _ => hM) (fun _ => by positivity)
    (μ_min := (n : ℝ)) (μ_max := (n : ℝ)) (c_z := 1) (C_z := 1) (c_μ := 1)
    hn_pos le_rfl one_pos zero_le_one one_pos hn
    (fun v => by rw [hAtail_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
    (fun v => by rw [hAtail_eq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul])
    hZ_head_lo hz_tail_hi (by rw [hS1, one_mul]) σ
  rcases hmain with ⟨G, hAG, hGA, hbd⟩
  refine ⟨G, hAG, hGA, ?_⟩
  have hsimp :
      (n : ℝ) / ((n : ℝ) * 1) * (((1 : ℕ) : ℝ) / (n : ℝ)) +
      (1 / (1 : ℝ) ^ 2) * ((n : ℝ) * (∑ j : Fin (n * m), (1 / (m : ℝ)) ^ 2) /
        (∑ j : Fin (n * m), (1 / (m : ℝ))) ^ 2) =
      1 / (n : ℝ) + 1 / (m : ℝ) := by
    rw [hS1, hS2]
    field_simp [hn_pos.ne', hm_pos.ne']
    ring
  rw [hsimp] at hbd
  exact hbd

/-- **D05 Concrete Witnesses**:
1. **`2×2` Interpolation-Threshold Explosion**: `X = diag(1, 1/10)` has `varTrace = 101 σ² > 100 σ²`;
2. **`1×100` Isotropic Benign Interpolation**: `X = [1, ..., 1]` interpolates exactly with zero
   training loss and shrinks variance to `varTrace = σ² / 100`;
3. **Spiked Benign Overfitting (`n = 10, q = 1000, λ_head = 10⁶`)**: exact interpolation yields
   `varTrace ≤ (11 / 100) · σ²` regardless of the million-scale spike;
4. **Zipfian Chinchilla (`a = 1, b = 2, A = B = 1, C = 100`)**: exact optimum `N* = T* = 10`,
   loss `1/5`, strictly beating unbalanced fixed capacity `N = 1, T = 100` (`101/100`). -/
theorem generalizationScaling_d05_witnesses (σ y : ℝ) :
    -- 1. 2×2 explosion at δ = 1/10
    (let X2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 10 : ℝ)]
     let G2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (100 : ℝ)]
     (X2 * X2ᵀ) * G2 = 1 ∧ G2 * (X2 * X2ᵀ) = 1 ∧
     σ ^ 2 * Matrix.trace (G2 * X2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * X2ᵀ * G2) = 101 * σ ^ 2) ∧
    -- 2. 1×100 isotropic benign interpolation
    (let X1 : Matrix (Fin 1) (Fin 100) ℝ := fun _ _ => 1
     let G1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 / 100 : ℝ)]
     (X1 * X1ᵀ) * G1 = 1 ∧
     X1 *ᵥ minNormInterp X1 G1 ![y] = ![y] ∧
     σ ^ 2 * Matrix.trace (G1 * X1 * (1 : Matrix (Fin 100) (Fin 100) ℝ) * X1ᵀ * G1) = σ ^ 2 / 100) ∧
    -- 3. n = 10, k = 1, q = 1000 spiked benign overfitting (λ_head = 10⁶)
    (∃ (X : Matrix (Fin 10) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (SigmaM : Matrix (Fin 1 ⊕ Fin (10 * 100)) (Fin 1 ⊕ Fin (10 * 100)) ℝ)
       (G : Matrix (Fin 10) (Fin 10) ℝ),
      (X * Xᵀ) * G = 1 ∧ G * (X * Xᵀ) = 1 ∧
      σ ^ 2 * Matrix.trace (G * X * SigmaM * Xᵀ * G) ≤ (11 / 100 : ℝ) * σ ^ 2) ∧
    -- 4. Zipfian Chinchilla (a = 1, b = 2, A = B = 1, C = 100)
    ((1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (10 : ℝ) ^ (-(1 : ℝ)) = 1 / 5 ∧
     (1 / 5 : ℝ) < (1 : ℝ) * (1 : ℝ) ^ (-(1 : ℝ)) + (1 : ℝ) * (100 : ℝ) ^ (-(1 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hXG : (Matrix.diagonal ![1, (1 / 10 : ℝ)] * (Matrix.diagonal ![1, (1 / 10 : ℝ)])ᵀ) *
        Matrix.diagonal ![1, (100 : ℝ)] = 1 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have hGX : Matrix.diagonal ![1, (100 : ℝ)] *
        (Matrix.diagonal ![1, (1 / 10 : ℝ)] * (Matrix.diagonal ![1, (1 / 10 : ℝ)])ᵀ) = 1 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num
    have htr := (isotropic_varTrace_bounds _ _ hXG hGX σ).1
    rw [htr, Matrix.trace_diagonal, Fin.sum_univ_two]
    exact ⟨hXG, hGX, by norm_num; ring⟩
  · dsimp only
    let X1 : Matrix (Fin 1) (Fin 100) ℝ := fun _ _ => 1
    let G1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![(1 / 100 : ℝ)]
    have hXG : (X1 * X1ᵀ) * G1 = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [X1, G1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hGX : G1 * (X1 * X1ᵀ) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp [X1, G1, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply]
    have hfit := (minNormInterp_exact_and_optimal X1 G1 ![y] hXG).1
    have htr := (isotropic_varTrace_bounds X1 G1 hXG hGX σ).1
    rw [htr, Matrix.trace_diagonal, Fin.sum_univ_one]
    refine ⟨hXG, hfit, ?_⟩
    simp only [Matrix.cons_val_zero]; ring
  · rcases spiked_benign_overfitting_family (n := 10) (m := 100) (by norm_num) (by norm_num)
        (M := (10 ^ 6 : ℝ)) (by norm_num) σ with ⟨G, hAG, hGA, hbd⟩
    refine ⟨_, Matrix.diagonal (Sum.elim (fun _ => (10 ^ 6 : ℝ)) (fun _ => 1 / ((100 : ℕ) : ℝ))),
      G, hAG, hGA, ?_⟩
    have : σ ^ 2 * (1 / ((10 : ℕ) : ℝ) + 1 / ((100 : ℕ) : ℝ)) = (11 / 100 : ℝ) * σ ^ 2 := by
      norm_num; ring
    linarith
  · constructor <;> norm_num

end TheoryLab.NNSubRiemannian
