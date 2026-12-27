import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# O39 (`O-6` | Level-2 Frontier: SDE / Fokker-Planck & Continuous-vs-Discrete Stochastic Dynamics):
# Anisotropic Discrete-SGD Stationary Covariance, Continuous OU Fokker-Planck PDE & Detailed Balance,
# Non-Gibbs Effective Temperature & Linear Scaling Rule Breakdown

First module in the Level-2 SDE / Fokker-Planck frontier (`O-6`).
For an arbitrary symmetric positive-definite quadratic Hessian `H : Matrix (Fin n) (Fin n) ℝ`
and arbitrary noise covariance `Σ : Matrix (Fin n) (Fin n) ℝ`, we analyze the discrete noisy SGD
recursion `θ_{t+1} = (I - η H) θ_t + η ξ_t` (`Cov(ξ_t) = Σ`), whose covariance obeys the exact
discrete Lyapunov equation `C_{t+1} = (I - η H) C_t (I - η H) + η² Σ`, alongside its continuous-time
Ornstein–Uhlenbeck / Fokker–Planck limit `H C_OU + C_OU H = η Σ`.

1. **`discrete_sgd_lyapunov_exact_and_convergence`** (+ `exists_unique_discrete_sgd_stationary_cov`):
   - Exact closed-form stationary covariance in `H`'s orthonormal eigenbasis `(Q, lam)`:
     `C̃_∞(i, j) = η Σ̃_{ij} / (lam i + lam j - η * lam i * lam j)` (diagonal: `η σ_i² / (lam i * (2 - η * lam i))`).
   - Existence, symmetry, uniqueness (even among non-symmetric matrices), and PSD/SPD preservation
     (proved directly from the finite geometric sum `η² ∑_{k<T} A^k Σ (Aᵀ)^k → C_∞`).
   - Exact eigenbasis geometric convergence `|C̃_t(i, j) - C̃_∞(i, j)| = |(1 - η λ_i)(1 - η λ_j)|^t |C̃_0(i, j) - C̃_∞(i, j)| → 0`
     whenever `∀ i, 0 < lam i ∧ η * lam i < 2`.

2. **`continuous_ou_fokker_planck_and_detailed_balance`**:
   - Exact closed-form unique stationary covariance `C̃_OU(i, j) = η Σ̃_{ij} / (lam i + lam j)` for
     `H C_OU + C_OU H = η Σ`, PSD preservation, exact `η → 0⁺` scaling limit `η⁻¹ C_∞(η) → C_OU(1)`,
     and strict discrete excess factor `(lam i + lam j) / (lam i + lam j - η * lam i * lam j) > 1`.
   - True calculus verification via `HasDerivAt` that the Gaussian density `p(θ) = exp(-½ θᵀ P θ)`
     (`P = C⁻¹`) satisfies the stationary Fokker–Planck PDE `∇·(H θ p) + (η/2) ∑ Σ_{ij} ∂_i ∂_j p = 0`
     identically for all `θ ∈ ℝ^n` **iff** `H C + C H = η Σ`.
   - Exact Ao / Onsager non-equilibrium flux decomposition: `S := (η/2) Σ - H C` is always
     skew-symmetric, the probability flux `J(θ) = S P θ` is everywhere orthogonal to `∇(-½ θᵀ P θ) = -P θ`
     (tangent to constant-density ellipses), and `S = 0` (detailed balance / reversible equilibrium)
     **iff** `H * Σ = Σ * H` (Hessian and noise covariance commute!).

3. **`non_gibbs_effective_temperature_and_fisher_noise`**:
   - Isotropic noise `Σ = σSq • 1` yields true reversible Gibbs OU `C_OU = (η * σSq / 2) • H⁻¹` with
     constant mode temperature `λ_i C̃_OU(i, i) = η * σSq / 2` and zero flux.
   - General OU equipartition iff: `λ_i C̃_OU(i, i) = λ_j C̃_OU(j, j) ↔ Σ̃_{ii} = Σ̃_{jj}`.
   - Finite-step discrete SGD breaks equipartition **even for isotropic noise `Σ = σSq • 1` (`σSq > 0`)**:
     `λ_i C̃_∞(i, i) = λ_j C̃_∞(j, j) ↔ λ_i = λ_j`, and `λ_i < λ_j` implies strictly hotter sharp mode
     with exact ratio `(2 - η λ_i) / (2 - η λ_j) > 1`.
   - Hessian/Fisher-proportional noise `Σ = c • H` (`c > 0`) yields isotropic OU covariance
     `C_OU = (η c / 2) • 1` (loss temperature `(η c / 2) λ_i`, NOT Gibbs `H⁻¹`) and discrete amplification
     `C̃_∞(i, i) = η c / (2 - η λ_i)`.

4. **`linear_scaling_rule_and_finite_batch_breakdown`**:
   - Under `η(B) = κ B` and `Σ(B) = B⁻¹ • Σ` (`κ, B > 0`): continuous OU covariance is **100% invariant**
     in `B`, while discrete SGD diagonal variance `κ σ_i² / (λ_i (2 - κ B λ_i))` and expected excess
     loss `½ ∑ κ σ_i² / (2 - κ B λ_i)` are **strictly increasing in `B`**.
   - As `B → B_crit⁻ = (2 / (κ λ_i))⁻`, variance blows up to `+∞`, and for `B ≥ B_crit`, the stability
     factor satisfies `|1 - κ B λ_i| ≥ 1` (failure to contract).

5. **`anisotropic_sgd_diffusion_o39_witness`**:
   - `2×2` flat-vs-sharp (`lam = ![1, 10]`, `Σ = 1`, `η = 1/10`): Gibbs `diag(1/20, 1/200)` (`T₁ = T₂ = 1/20`)
     vs discrete `diag(1/19, 1/100)` (`T₂/T₁ = 19/10`, excess loss `29/380` vs `1/20`), and linear
     scaling breakdown at `κ = 1/100` (`B = 1 → 1/1900`, `B = 10 → 1/1000`, `B_crit = 20`).
   - `2×2` non-commuting noise (`H = diag(1, 2)`, `Σ = ![![2, 1], ![1, 2]]`, `η = 1`): solves exact OU
     Lyapunov & stationary Fokker–Planck PDE pointwise everywhere with nonzero skew current
     `S = ![![0, 1/6], ![-1/6, 0]] ≠ 0`.
-/

namespace TheoryLab.NNSubRiemannian.O39

open BigOperators Filter Topology Matrix

/-- Matrix symmetry predicate `Mᵀ = M`. -/
def IsSymmMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Mᵀ = M

/-- Positive semidefinite real symmetric matrix predicate. -/
def IsPSDMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Mᵀ = M ∧ ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (M *ᵥ v)

/-- Positive definite real symmetric matrix predicate. -/
def IsSPDMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Mᵀ = M ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (M *ᵥ v)

/-- One-step discrete quadratic-SGD covariance (Lyapunov) map `C ↦ (I - η H) C (I - η H) + η² Σ`. -/
def discreteLyapStep {n : ℕ} (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - η • H) * C * (1 - η • H) + η ^ 2 • SigmaM

/-- Multi-step discrete quadratic-SGD covariance sequence starting from `C₀`. -/
def discreteLyapSeq {n : ℕ} (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (C₀ : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => C₀
  | t + 1 => discreteLyapStep H SigmaM η (discreteLyapSeq H SigmaM η C₀ t)

/-- Stationary discrete Lyapunov fixed-point equation `(I - η H) C (I - η H) + η² Σ = C`. -/
def IsDiscreteLyapSol {n : ℕ} (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  discreteLyapStep H SigmaM η C = C

/-- Continuous-time Ornstein–Uhlenbeck Lyapunov equation `H C + C H = η Σ`. -/
def IsContLyapSol {n : ℕ} (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  H * C + C * H = η • SigmaM

/-- Exact discrete-SGD diagonal eigenmode variance `η σ² / (λ (2 - η λ))`. -/
noncomputable def discModeCov (η lam σSq : ℝ) : ℝ :=
  η * σSq / (lam * (2 - η * lam))

/-- Exact discrete-SGD eigenbasis entry `η Σ̃_{ij} / (λ_i + λ_j - η λ_i λ_j)`. -/
noncomputable def discPairCov (η lamI lamJ σIJ : ℝ) : ℝ :=
  η * σIJ / (lamI + lamJ - η * lamI * lamJ)

/-- Exact continuous-OU eigenbasis entry `η Σ̃_{ij} / (λ_i + λ_j)`. -/
noncomputable def contPairCov (η lamI lamJ σIJ : ℝ) : ℝ :=
  η * σIJ / (lamI + lamJ)

/-- Reconstructed discrete-SGD stationary covariance from an eigenbasis `(Q, lam)`. -/
noncomputable def discreteCovFromBasis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) * Qᵀ

/-- Reconstructed continuous-OU stationary covariance from an eigenbasis `(Q, lam)`. -/
noncomputable def contCovFromBasis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.of (fun i j => contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) * Qᵀ

/-- Unnormalized Gaussian density `exp(-½ θᵀ P θ)`. -/
noncomputable def gaussianDensity {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (θ : Fin n → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct θ (P *ᵥ θ))

/-- Stationary Fokker–Planck PDE operator divided by `p(θ)` for `dθ = -H θ dt + √η Σ^{1/2} dW_t`. -/
noncomputable def fpResidual {n : ℕ} (H SigmaM P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (θ : Fin n → ℝ) : ℝ :=
  H.trace - dotProduct θ ((P * H) *ᵥ θ) +
    (η / 2) * (-(SigmaM * P).trace + dotProduct θ ((P * SigmaM * P) *ᵥ θ))

/-- Ao / Onsager non-equilibrium current matrix `S = (η / 2) Σ - H C`. -/
noncomputable def fpSkewCurrent {n : ℕ} (H SigmaM C : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (η / 2) • SigmaM - H * C

/-- Stationary Fokker–Planck probability flux divided by `p(θ)`: `(-H + (η / 2) Σ P) θ`. -/
noncomputable def fpFlux {n : ℕ} (H SigmaM P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (θ : Fin n → ℝ) : Fin n → ℝ :=
  (-H + (η / 2) • (SigmaM * P)) *ᵥ θ

/-- Expected quadratic excess loss `𝔼[½ θᵀ H θ] = ½ tr(H C)`. -/
noncomputable def expectedExcessLoss {n : ℕ} (H C : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (H * C).trace

/-- Orthogonal eigenbasis data `Qᵀ Q = 1`, `Q Qᵀ = 1`, `H = Q diag(lam) Qᵀ`. -/
def IsOrthEigen {n : ℕ} (H Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ H = Q * Matrix.diagonal lam * Qᵀ

/-! ### Helper Algebra & Eigenbasis Conjugation Lemmas -/

private lemma disc_den_eq (η a b : ℝ) :
    1 - (1 - η * a) * (1 - η * b) = η * (a + b - η * a * b) := by
  ring

private lemma disc_den_pos {η a b : ℝ} (hη : 0 < η) (ha : 0 < a) (ha2 : η * a < 2)
    (hb : 0 < b) (hb2 : η * b < 2) :
    0 < a + b - η * a * b := by
  have h1 : |1 - η * a| < 1 := abs_lt.mpr ⟨by linarith, by nlinarith⟩
  have h2 : |1 - η * b| < 1 := abs_lt.mpr ⟨by linarith, by nlinarith⟩
  have hprod : |(1 - η * a) * (1 - η * b)| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - η * a), abs_nonneg (1 - η * b)]
  have hpos : 0 < 1 - (1 - η * a) * (1 - η * b) := by linarith [(abs_lt.mp hprod).2]
  rw [disc_den_eq] at hpos
  nlinarith

private lemma dotProduct_mulVec_adj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    dotProduct (A *ᵥ x) y = dotProduct x (Aᵀ *ᵥ y) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma conj_diagonal_mul_conj_diagonal {n : ℕ}
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.diagonal d * M * Matrix.diagonal d) =
      Matrix.of (fun i j => d i * d j * M i j) := by
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ring

private lemma conj_discreteLyapStep {n : ℕ} {H Q SigmaM C : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {η : ℝ} (hEig : IsOrthEigen H Q lam) :
    Qᵀ * discreteLyapStep H SigmaM η C * Q =
      Matrix.of (fun i j =>
        (1 - η * lam i) * (1 - η * lam j) * (Qᵀ * C * Q) i j +
          η ^ 2 * (Qᵀ * SigmaM * Q) i j) := by
  rcases hEig with ⟨hQTQ, hQQT, hH⟩
  have hA : Qᵀ * (1 - η • H) * Q = Matrix.diagonal (fun i => 1 - η * lam i) := by
    rw [hH]
    calc
      Qᵀ * (1 - η • (Q * Matrix.diagonal lam * Qᵀ)) * Q
          = Qᵀ * Q - η • (Qᵀ * Q * Matrix.diagonal lam * (Qᵀ * Q)) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
                Matrix.smul_mul, Matrix.mul_assoc]
      _ = 1 - η • Matrix.diagonal lam := by
              rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => 1 - η * lam i) := by
              ext i j; by_cases h : i = j <;> simp [h]
  have hstep : Qᵀ * ((1 - η • H) * C * (1 - η • H)) * Q =
      (Qᵀ * (1 - η • H) * Q) * (Qᵀ * C * Q) * (Qᵀ * (1 - η • H) * Q) := by
    have hmul : Q * Qᵀ = 1 := hQQT
    calc
      Qᵀ * ((1 - η • H) * C * (1 - η • H)) * Q
          = Qᵀ * (1 - η • H) * 1 * C * 1 * (1 - η • H) * Q := by
              simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Qᵀ * (1 - η • H) * (Q * Qᵀ) * C * (Q * Qᵀ) * (1 - η • H) * Q := by
              rw [hmul]
      _ = (Qᵀ * (1 - η • H) * Q) * (Qᵀ * C * Q) * (Qᵀ * (1 - η • H) * Q) := by
              simp only [Matrix.mul_assoc]
  unfold discreteLyapStep
  rw [Matrix.mul_add, Matrix.add_mul, hstep, hA, conj_diagonal_mul_conj_diagonal]
  ext i j
  simp

private lemma conj_contLyap {n : ℕ} {H Q C : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hEig : IsOrthEigen H Q lam) :
    Qᵀ * (H * C + C * H) * Q =
      Matrix.of (fun i j => (lam i + lam j) * (Qᵀ * C * Q) i j) := by
  rcases hEig with ⟨hQTQ, hQQT, hH⟩
  have hD : Qᵀ * H * Q = Matrix.diagonal lam := by
    rw [hH]
    calc
      Qᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q = (Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
  have h1 : Qᵀ * (H * C) * Q = Matrix.diagonal lam * (Qᵀ * C * Q) := by
    calc
      Qᵀ * (H * C) * Q = Qᵀ * H * (Q * Qᵀ) * C * Q := by
        rw [hQQT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Qᵀ * H * Q) * (Qᵀ * C * Q) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * (Qᵀ * C * Q) := by rw [hD]
  have h2 : Qᵀ * (C * H) * Q = (Qᵀ * C * Q) * Matrix.diagonal lam := by
    calc
      Qᵀ * (C * H) * Q = Qᵀ * C * (Q * Qᵀ) * H * Q := by
        rw [hQQT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Qᵀ * C * Q) * (Qᵀ * H * Q) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * C * Q) * Matrix.diagonal lam := by rw [hD]
  rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private lemma conj_inv {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQTQ : Qᵀ * Q = 1) (_hQQT : Q * Qᵀ = 1) :
    Qᵀ * (Q * M * Qᵀ) * Q = M := by
  calc
    Qᵀ * (Q * M * Qᵀ) * Q = (Qᵀ * Q) * M * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]

private lemma unconj_inj {n : ℕ} {Q A B : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) (h : Qᵀ * A * Q = Qᵀ * B * Q) : A = B := by
  calc
    A = (Q * Qᵀ) * A * (Q * Qᵀ) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᵀ * A * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Qᵀ * B * Q) * Qᵀ := by rw [h]
    _ = (Q * Qᵀ) * B * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
    _ = B := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]

private lemma conj_symm {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) :
    (Qᵀ * M * Q)ᵀ = Qᵀ * M * Q := by
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.mul_assoc]

private lemma isSymm_of_conj_symm {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) (h : (Qᵀ * M * Q)ᵀ = Qᵀ * M * Q) : Mᵀ = M := by
  have h1 : Qᵀ * Mᵀ * Q = Qᵀ * M * Q := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using h
  exact unconj_inj hQQT h1

private lemma isPSD_discreteLyapStep {n : ℕ} {H SigmaM C : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hH : Hᵀ = H) (hSigmaM : IsPSDMat SigmaM) (hC : IsPSDMat C) :
    IsPSDMat (discreteLyapStep H SigmaM η C) := by
  let A := 1 - η • H
  have hAT : Aᵀ = A := by simp [A, hH]
  refine ⟨?_, fun v => ?_⟩
  · unfold discreteLyapStep
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul, hSigmaM.1, hC.1,
      show (1 - η • H)ᵀ = 1 - η • H from hAT, Matrix.mul_assoc]
  · unfold discreteLyapStep
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : dotProduct v (((1 - η • H) * C * (1 - η • H)) *ᵥ v) =
        dotProduct (A *ᵥ v) (C *ᵥ (A *ᵥ v)) := by
      calc
        dotProduct v ((A * C * A) *ᵥ v)
            = dotProduct v (A *ᵥ (C *ᵥ (A *ᵥ v))) := by
                rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct (Aᵀ *ᵥ v) (C *ᵥ (A *ᵥ v)) := by
                rw [dotProduct_mulVec_adj, Matrix.transpose_transpose]
        _ = dotProduct (A *ᵥ v) (C *ᵥ (A *ᵥ v)) := by rw [hAT]
    rw [h1]
    exact add_nonneg (hC.2 (A *ᵥ v)) (mul_nonneg (sq_nonneg η) (hSigmaM.2 v))

private lemma isPSD_discreteLyapSeq_zero {n : ℕ} {H SigmaM : Matrix (Fin n) (Fin n) ℝ} {η : ℝ}
    (hH : Hᵀ = H) (hSigmaM : IsPSDMat SigmaM) :
    ∀ t : ℕ, IsPSDMat (discreteLyapSeq H SigmaM η 0 t)
  | 0 => ⟨by simp [discreteLyapSeq], fun v => by simp [discreteLyapSeq]⟩
  | t + 1 => isPSD_discreteLyapStep hH hSigmaM (isPSD_discreteLyapSeq_zero hH hSigmaM t)

private lemma isSPD_discreteCovFromBasis {n : ℕ} {H Q SigmaM : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} {η : ℝ} (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSPDMat SigmaM)
    (hη : 0 < η) (hpos : ∀ i, 0 < lam i) (hstab : ∀ i, η * lam i < 2) :
    IsSPDMat (discreteCovFromBasis Q lam SigmaM η) := by
  rcases hEig with ⟨hQTQ, hQQT, hH⟩
  let C := discreteCovFromBasis Q lam SigmaM η
  have hC_conj : Qᵀ * C * Q =
      Matrix.of (fun i j => discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) :=
    conj_inv hQTQ hQQT
  have hC_sym : Cᵀ = C := by
    refine isSymm_of_conj_symm hQQT ?_
    rw [hC_conj]; ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, discPairCov]
    have hSigmaM_sym : (Qᵀ * SigmaM * Q) j i = (Qᵀ * SigmaM * Q) i j := by
      have := congrFun (congrFun (conj_symm (Q := Q) hSigmaM.1) i) j
      simpa [Matrix.transpose_apply] using this
    rw [hSigmaM_sym]; ring
  have hC_step : IsDiscreteLyapSol H SigmaM η C := by
    refine unconj_inj hQQT ?_
    rw [conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩, hC_conj]
    ext i j
    simp only [Matrix.of_apply, discPairCov]
    have hd : lam i + lam j - η * lam i * lam j ≠ 0 :=
      (disc_den_pos hη (hpos i) (hstab i) (hpos j) (hstab j)).ne'
    field_simp [hd]
    ring
  have hH_sym : Hᵀ = H := by
    rw [hH]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  -- Compare `C` with `η² • Σ`: `C = A C A + η² Σ`, and `A C A` is PSD (limit of `discreteLyapSeq 0`)!
  have hSigmaM_psd : IsPSDMat SigmaM :=
    ⟨hSigmaM.1, fun v => if hv : v = 0 then by simp [hv] else (hSigmaM.2 v hv).le⟩
  have hC_psd : IsPSDMat C := by
    refine ⟨hC_sym, fun v => ?_⟩
    have hlim_seq : ∀ i j,
        Filter.Tendsto (fun t => discreteLyapSeq H SigmaM η 0 t i j) atTop (nhds (C i j)) := by
      have hconj_err : ∀ t i j,
          (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) i j =
            ((1 - η * lam i) * (1 - η * lam j)) ^ t * (Qᵀ * (0 - C) * Q) i j := by
        intro t
        induction t with
        | zero => intro i j; simp [discreteLyapSeq]
        | succ t ih =>
          intro i j
          have hsub : discreteLyapSeq H SigmaM η 0 (t + 1) - C =
              discreteLyapStep H SigmaM η (discreteLyapSeq H SigmaM η 0 t) - discreteLyapStep H SigmaM η C := by
            rw [discreteLyapSeq, hC_step]
          have hdiff : Qᵀ * (discreteLyapSeq H SigmaM η 0 (t + 1) - C) * Q =
              Matrix.of (fun a b =>
                (1 - η * lam a) * (1 - η * lam b) *
                  (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) a b) := by
            rw [hsub, Matrix.mul_sub, Matrix.sub_mul,
              conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩, conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩]
            ext a b
            simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_sub, Matrix.sub_mul]
            ring
          rw [hdiff, Matrix.of_apply, ih i j, pow_succ']
          ring
      intro i j
      have hre : ∀ t, discreteLyapSeq H SigmaM η 0 t i j =
          C i j + (Q * (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) * Qᵀ) i j := by
        intro t
        have h1 : Q * (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) * Qᵀ =
            discreteLyapSeq H SigmaM η 0 t - C := by
          calc
            Q * (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) * Qᵀ
                = (Q * Qᵀ) * (discreteLyapSeq H SigmaM η 0 t - C) * (Q * Qᵀ) := by
                    simp only [Matrix.mul_assoc]
            _ = discreteLyapSeq H SigmaM η 0 t - C := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
        rw [h1, Matrix.sub_apply]; ring
      simp_rw [hre]
      have hzero : Filter.Tendsto
          (fun t => (Q * (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) * Qᵀ) i j) atTop (nhds 0) := by
        have hsum : ∀ t, (Q * (Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q) * Qᵀ) i j =
            ∑ a : Fin n, ∑ b : Fin n,
              Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
                (Qᵀ * (0 - C) * Q) a b * Q j b := by
          intro t
          let M := Qᵀ * (discreteLyapSeq H SigmaM η 0 t - C) * Q
          calc
            (Q * M * Qᵀ) i j = ∑ b : Fin n, (∑ a : Fin n, Q i a * M a b) * Q j b := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
            _ = ∑ a : Fin n, ∑ b : Fin n, Q i a * M a b * Q j b := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            _ = ∑ a : Fin n, ∑ b : Fin n,
                  Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
                    (Qᵀ * (0 - C) * Q) a b * Q j b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [show M a b = ((1 - η * lam a) * (1 - η * lam b)) ^ t *
                (Qᵀ * (0 - C) * Q) a b from hconj_err t a b]
              ring
        simp_rw [hsum]
        have hpair : ∀ a b : Fin n,
            Filter.Tendsto (fun t =>
              Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
                (Qᵀ * (0 - C) * Q) a b * Q j b) atTop (nhds 0) := by
          intro a b
          have ha : |1 - η * lam a| < 1 := abs_lt.mpr ⟨by linarith [hstab a], by nlinarith [hpos a]⟩
          have hb : |1 - η * lam b| < 1 := abs_lt.mpr ⟨by linarith [hstab b], by nlinarith [hpos b]⟩
          have hab : |(1 - η * lam a) * (1 - η * lam b)| < 1 := by
            rw [abs_mul]; nlinarith [abs_nonneg (1 - η * lam a), abs_nonneg (1 - η * lam b)]
          have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hab
          simpa using ((hp.const_mul (Q i a)).mul_const ((Qᵀ * (0 - C) * Q) a b)).mul_const (Q j b)
        simpa using tendsto_finset_sum Finset.univ fun a _ =>
          tendsto_finset_sum Finset.univ fun b _ => hpair a b
      simpa using (tendsto_const_nhds (x := C i j)).add hzero
    have hquad_lim : Filter.Tendsto
        (fun t => dotProduct v (discreteLyapSeq H SigmaM η 0 t *ᵥ v)) atTop
        (nhds (dotProduct v (C *ᵥ v))) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum Finset.univ fun j _ => ?_
      exact ((hlim_seq i j).mul_const (v j)).const_mul (v i)
    exact ge_of_tendsto hquad_lim (Eventually.of_forall fun t => (isPSD_discreteLyapSeq_zero hH_sym hSigmaM_psd t).2 v)
  refine ⟨hC_sym, fun v hv => ?_⟩
  let A := 1 - η • H
  have hAT : Aᵀ = A := by simp [A, hH_sym]
  have heq : dotProduct v (C *ᵥ v) =
      dotProduct (A *ᵥ v) (C *ᵥ (A *ᵥ v)) + η ^ 2 * dotProduct v (SigmaM *ᵥ v) := by
    conv_lhs => rw [← hC_step]
    unfold discreteLyapStep
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc
      dotProduct v ((A * C * A) *ᵥ v)
          = dotProduct v (A *ᵥ (C *ᵥ (A *ᵥ v))) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct (Aᵀ *ᵥ v) (C *ᵥ (A *ᵥ v)) := by
              rw [dotProduct_mulVec_adj, Matrix.transpose_transpose]
      _ = dotProduct (A *ᵥ v) (C *ᵥ (A *ᵥ v)) := by rw [hAT]
  rw [heq]
  have h1 : 0 ≤ dotProduct (A *ᵥ v) (C *ᵥ (A *ᵥ v)) := hC_psd.2 (A *ᵥ v)
  have h2 : 0 < η ^ 2 * dotProduct v (SigmaM *ᵥ v) := mul_pos (sq_pos_of_ne_zero hη.ne') (hSigmaM.2 v hv)
  linarith

private lemma isOrthEigen_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : Hᵀ = H) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigen H Q lam := by
  have hHerm : H.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hH
  let Q : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hHerm.eigenvalues
  have hQTQ : Qᵀ * Q = 1 := by
    have h := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hQQT : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQTQ
  have hspec : H = Q * Matrix.diagonal lam * Qᵀ := by
    have hs := hHerm.spectral_theorem
    simpa [Q, lam, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose, Matrix.mul_assoc] using hs
  exact ⟨Q, lam, hQTQ, hQQT, hspec⟩

/-! ### Theorem 1: Exact Discrete-SGD Stationary Covariance & Geometric Convergence -/

/-- Exact discrete-SGD Lyapunov theorem in any finite dimension `n`:
for any Hessian `H` with orthogonal eigenbasis `(Q, lam)` satisfying `0 < lam i` and
`η * lam i < 2` (`0 < η`), and any symmetric noise covariance `Σ`:
(a) `C_∞ = discreteCovFromBasis Q lam Σ η` is symmetric and solves `(I - η H) C (I - η H) + η² Σ = C`;
(b) `C_∞` is the **unique** solution (even without assuming symmetry);
(c) diagonal eigenbasis entries equal `discModeCov η (lam i) (Σ̃ i i)`;
(d) exact multi-step eigenbasis error contraction & entrywise convergence `C_t → C_∞` from any `C₀`;
(e) PSD preservation (`IsPSDMat Σ → IsPSDMat C_∞`) and SPD preservation (`IsSPDMat Σ → IsSPDMat C_∞`). -/
theorem discrete_sgd_lyapunov_exact_and_convergence {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) (hstab : ∀ i, η * lam i < 2) :
    let Cinf := discreteCovFromBasis Q lam SigmaM η
    IsSymmMat Cinf ∧
    IsDiscreteLyapSol H SigmaM η Cinf ∧
    (∀ C, IsDiscreteLyapSol H SigmaM η C → C = Cinf) ∧
    (∀ i, (Qᵀ * Cinf * Q) i i = discModeCov η (lam i) ((Qᵀ * SigmaM * Q) i i)) ∧
    (∀ C₀ t i j,
      (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) i j =
        ((1 - η * lam i) * (1 - η * lam j)) ^ t * (Qᵀ * (C₀ - Cinf) * Q) i j) ∧
    (∀ C₀ i j, Filter.Tendsto (fun t => discreteLyapSeq H SigmaM η C₀ t i j) atTop (nhds (Cinf i j))) ∧
    (IsPSDMat SigmaM → IsPSDMat Cinf) ∧
    (IsSPDMat SigmaM → IsSPDMat Cinf) := by
  intro Cinf
  have ⟨hQTQ, hQQT, hH⟩ := hEig
  have hC_conj : Qᵀ * Cinf * Q =
      Matrix.of (fun i j => discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) :=
    conj_inv hQTQ hQQT
  have hsym : IsSymmMat Cinf := by
    refine isSymm_of_conj_symm hQQT ?_
    rw [hC_conj]; ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, discPairCov]
    have hSigmaM_sym : (Qᵀ * SigmaM * Q) j i = (Qᵀ * SigmaM * Q) i j := by
      have := congrFun (congrFun (conj_symm (Q := Q) hSigmaM) i) j
      simpa [Matrix.transpose_apply] using this
    rw [hSigmaM_sym]; ring
  have hsol : IsDiscreteLyapSol H SigmaM η Cinf := by
    refine unconj_inj hQQT ?_
    rw [conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩, hC_conj]
    ext i j
    simp only [Matrix.of_apply, discPairCov]
    have hd : lam i + lam j - η * lam i * lam j ≠ 0 :=
      (disc_den_pos hη (hpos i) (hstab i) (hpos j) (hstab j)).ne'
    field_simp [hd]
    ring
  have huniq : ∀ C, IsDiscreteLyapSol H SigmaM η C → C = Cinf := by
    intro C hC
    refine unconj_inj hQQT ?_
    rw [hC_conj]
    ext i j
    have hij := congrFun (congrFun (congrArg (fun M => Qᵀ * M * Q) hC) i) j
    dsimp only at hij
    rw [conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩, Matrix.of_apply] at hij
    simp only [Matrix.of_apply, discPairCov]
    have hd : lam i + lam j - η * lam i * lam j ≠ 0 :=
      (disc_den_pos hη (hpos i) (hstab i) (hpos j) (hstab j)).ne'
    have hlin : η * (lam i + lam j - η * lam i * lam j) * (Qᵀ * C * Q) i j =
        η ^ 2 * (Qᵀ * SigmaM * Q) i j := by linarith
    have hlin2 : (lam i + lam j - η * lam i * lam j) * (Qᵀ * C * Q) i j =
        η * (Qᵀ * SigmaM * Q) i j := by
      have : η * ((lam i + lam j - η * lam i * lam j) * (Qᵀ * C * Q) i j) =
          η * (η * (Qᵀ * SigmaM * Q) i j) := by linarith
      exact mul_left_cancel₀ hη.ne' this
    exact (eq_div_iff hd).mpr (by linarith)
  have hdiag : ∀ i, (Qᵀ * Cinf * Q) i i = discModeCov η (lam i) ((Qᵀ * SigmaM * Q) i i) := by
    intro i
    rw [hC_conj, Matrix.of_apply, discPairCov, discModeCov]
    congr 1; ring
  have herr : ∀ C₀ t i j,
      (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) i j =
        ((1 - η * lam i) * (1 - η * lam j)) ^ t * (Qᵀ * (C₀ - Cinf) * Q) i j := by
    intro C₀ t
    induction t with
    | zero => intro i j; simp [discreteLyapSeq]
    | succ t ih =>
      intro i j
      have hsub : discreteLyapSeq H SigmaM η C₀ (t + 1) - Cinf =
          discreteLyapStep H SigmaM η (discreteLyapSeq H SigmaM η C₀ t) - discreteLyapStep H SigmaM η Cinf := by
        rw [discreteLyapSeq, hsol]
      have hdiff : Qᵀ * (discreteLyapSeq H SigmaM η C₀ (t + 1) - Cinf) * Q =
          Matrix.of (fun a b =>
            (1 - η * lam a) * (1 - η * lam b) *
              (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) a b) := by
        rw [hsub, Matrix.mul_sub, Matrix.sub_mul,
          conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩, conj_discreteLyapStep ⟨hQTQ, hQQT, hH⟩]
        ext a b
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_sub, Matrix.sub_mul]
        ring
      rw [hdiff, Matrix.of_apply, ih i j, pow_succ']
      ring
  have hconv : ∀ C₀ i j,
      Filter.Tendsto (fun t => discreteLyapSeq H SigmaM η C₀ t i j) atTop (nhds (Cinf i j)) := by
    intro C₀ i j
    have hre : ∀ t, discreteLyapSeq H SigmaM η C₀ t i j =
        Cinf i j + (Q * (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) * Qᵀ) i j := by
      intro t
      have h1 : Q * (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) * Qᵀ =
          discreteLyapSeq H SigmaM η C₀ t - Cinf := by
        calc
          Q * (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) * Qᵀ
              = (Q * Qᵀ) * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * (Q * Qᵀ) := by
                  simp only [Matrix.mul_assoc]
          _ = discreteLyapSeq H SigmaM η C₀ t - Cinf := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      rw [h1, Matrix.sub_apply]; ring
    simp_rw [hre]
    have hzero : Filter.Tendsto
        (fun t => (Q * (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) * Qᵀ) i j) atTop (nhds 0) := by
      have hsum : ∀ t, (Q * (Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q) * Qᵀ) i j =
          ∑ a : Fin n, ∑ b : Fin n,
            Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
              (Qᵀ * (C₀ - Cinf) * Q) a b * Q j b := by
        intro t
        let M := Qᵀ * (discreteLyapSeq H SigmaM η C₀ t - Cinf) * Q
        calc
          (Q * M * Qᵀ) i j = ∑ b : Fin n, (∑ a : Fin n, Q i a * M a b) * Q j b := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
          _ = ∑ a : Fin n, ∑ b : Fin n, Q i a * M a b * Q j b := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          _ = ∑ a : Fin n, ∑ b : Fin n,
                Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
                  (Qᵀ * (C₀ - Cinf) * Q) a b * Q j b := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [show M a b = ((1 - η * lam a) * (1 - η * lam b)) ^ t *
              (Qᵀ * (C₀ - Cinf) * Q) a b from herr C₀ t a b]
            ring
      simp_rw [hsum]
      have hpair : ∀ a b : Fin n,
          Filter.Tendsto (fun t =>
            Q i a * ((1 - η * lam a) * (1 - η * lam b)) ^ t *
              (Qᵀ * (C₀ - Cinf) * Q) a b * Q j b) atTop (nhds 0) := by
        intro a b
        have ha : |1 - η * lam a| < 1 := abs_lt.mpr ⟨by linarith [hstab a], by nlinarith [hpos a]⟩
        have hb : |1 - η * lam b| < 1 := abs_lt.mpr ⟨by linarith [hstab b], by nlinarith [hpos b]⟩
        have hab : |(1 - η * lam a) * (1 - η * lam b)| < 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (1 - η * lam a), abs_nonneg (1 - η * lam b)]
        have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hab
        simpa using ((hp.const_mul (Q i a)).mul_const ((Qᵀ * (C₀ - Cinf) * Q) a b)).mul_const (Q j b)
      simpa using tendsto_finset_sum Finset.univ fun a _ =>
        tendsto_finset_sum Finset.univ fun b _ => hpair a b
    simpa using (tendsto_const_nhds (x := Cinf i j)).add hzero
  have hH_sym : Hᵀ = H := by
    rw [hH]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hpsd : IsPSDMat SigmaM → IsPSDMat Cinf := by
    intro hSigmaM_psd
    refine ⟨hsym, fun v => ?_⟩
    have hquad_lim : Filter.Tendsto
        (fun t => dotProduct v (discreteLyapSeq H SigmaM η 0 t *ᵥ v)) atTop
        (nhds (dotProduct v (Cinf *ᵥ v))) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum Finset.univ fun j _ => ?_
      exact ((hconv 0 i j).mul_const (v j)).const_mul (v i)
    exact ge_of_tendsto hquad_lim (Eventually.of_forall fun t =>
      (isPSD_discreteLyapSeq_zero hH_sym hSigmaM_psd t).2 v)
  have hspd : IsSPDMat SigmaM → IsSPDMat Cinf :=
    fun hSigmaM_spd => isSPD_discreteCovFromBasis ⟨hQTQ, hQQT, hH⟩ hSigmaM_spd hη hpos hstab
  exact ⟨hsym, hsol, huniq, hdiag, herr, hconv, hpsd, hspd⟩

/-- Basis-free existence and uniqueness of the discrete-SGD stationary covariance via Mathlib's
spectral theorem: holds for ANY symmetric SPD `H` satisfying `∀ v ≠ 0, vᵀ H v < (2 / η) ‖v‖²`. -/
theorem exists_unique_discrete_sgd_stationary_cov {n : ℕ}
    (H SigmaM : Matrix (Fin n) (Fin n) ℝ) (η : ℝ)
    (hH_spd : IsSPDMat H) (hH_upper : ∀ v : Fin n → ℝ, v ≠ 0 → η * dotProduct v (H *ᵥ v) < 2 * dotProduct v v)
    (hSigmaM : IsPSDMat SigmaM) (hη : 0 < η) :
    ∃! C : Matrix (Fin n) (Fin n) ℝ, IsDiscreteLyapSol H SigmaM η C ∧ IsPSDMat C := by
  rcases isOrthEigen_of_isSymm hH_spd.1 with ⟨Q, lam, hEig⟩
  have hvi_props : ∀ i,
      let vi : Fin n → ℝ := Q *ᵥ Pi.single i 1
      dotProduct vi vi = 1 ∧ vi ≠ 0 ∧ dotProduct vi (H *ᵥ vi) = lam i := by
    intro i
    let vi : Fin n → ℝ := Q *ᵥ Pi.single i 1
    have hnorm : dotProduct vi vi = 1 := by
      rw [dotProduct_mulVec_adj, Matrix.mulVec_mulVec, hEig.1, Matrix.one_mulVec]
      simp [dotProduct, Pi.single_apply]
    have hvi_ne : vi ≠ 0 := fun h0 => by simp [h0] at hnorm
    have hQvi : Qᵀ *ᵥ vi = Pi.single i 1 := by
      dsimp only [vi]; rw [Matrix.mulVec_mulVec, hEig.1, Matrix.one_mulVec]
    have hquad : dotProduct vi (H *ᵥ vi) = lam i := by
      calc
        dotProduct vi (H *ᵥ vi)
            = dotProduct vi ((Q * Matrix.diagonal lam * Qᵀ) *ᵥ vi) := by rw [hEig.2.2]
        _ = dotProduct vi ((Q * Matrix.diagonal lam) *ᵥ (Qᵀ *ᵥ vi)) := by
              rw [Matrix.mulVec_mulVec (Q * Matrix.diagonal lam) Qᵀ vi]
        _ = dotProduct vi (Q *ᵥ (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ vi))) := by
              rw [Matrix.mulVec_mulVec Q (Matrix.diagonal lam) (Qᵀ *ᵥ vi)]
        _ = dotProduct (Qᵀ *ᵥ vi) (Matrix.diagonal lam *ᵥ (Qᵀ *ᵥ vi)) := by
              rw [dotProduct_comm, dotProduct_mulVec_adj, dotProduct_comm]
        _ = dotProduct (Pi.single i (1 : ℝ)) (Matrix.diagonal lam *ᵥ Pi.single i 1) := by
              rw [hQvi]
        _ = lam i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    exact ⟨hnorm, hvi_ne, hquad⟩
  have hpos : ∀ i, 0 < lam i := fun i => by
    have ⟨_, hne, hq⟩ := hvi_props i
    rw [← hq]; exact hH_spd.2 _ hne
  have hstab : ∀ i, η * lam i < 2 := fun i => by
    have ⟨hnorm, hne, hq⟩ := hvi_props i
    have hu := hH_upper _ hne
    rw [hq, hnorm, mul_one] at hu; exact hu
  have hT := discrete_sgd_lyapunov_exact_and_convergence H Q SigmaM lam η hEig hSigmaM.1 hη hpos hstab
  refine ⟨discreteCovFromBasis Q lam SigmaM η, ⟨hT.2.1, hT.2.2.2.2.2.2.1 hSigmaM⟩, ?_⟩
  intro C hC
  exact hT.2.2.1 C hC.1

/-! ### Theorem 2: Continuous OU Lyapunov, Fokker–Planck PDE & Detailed Balance -/

/-- Exact calculus verification that the Gaussian density `p(θ) = exp(-½ θᵀ P θ)` satisfies the
stationary Fokker–Planck PDE `∑_i ∂_i((H θ)_i p) + (η/2) ∑_{i,j} Σ_{ij} ∂_j ∂_i p = fpResidual * p`. -/
theorem gaussian_fokker_planck_pde_identity {n : ℕ}
    (H SigmaM P : Matrix (Fin n) (Fin n) ℝ) (η : ℝ) (hP : IsSymmMat P) (θ : Fin n → ℝ) :
    let p := gaussianDensity P
    let e := fun (k : Fin n) (s : ℝ) => θ + s • (Pi.single k (1 : ℝ) : Fin n → ℝ)
    let d1 := fun (k : Fin n) (x : Fin n → ℝ) => -(P *ᵥ x) k * p x
    (∀ k, HasDerivAt (fun s => p (e k s)) (d1 k θ) 0) ∧
    (∀ i, HasDerivAt (fun s => (H *ᵥ e i s) i * p (e i s))
      ((H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) 0) ∧
    (∀ i j, HasDerivAt (fun s => d1 i (e j s))
      ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) 0) ∧
    (∑ i : Fin n, (H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) +
      (η / 2) * (∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ)) =
      fpResidual H SigmaM P η θ * p θ := by
  intro p e d1
  have hlin : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n),
      HasDerivAt (fun s => (M *ᵥ e k s) i) (M i k) 0 := by
    intro M i k
    have heq : (fun s => (M *ᵥ e k s) i) = fun s => (M *ᵥ θ) i + s * M i k := by
      funext s
      simp only [e, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ => (M *ᵥ θ) i + s * M i k) (0 + 1 * M i k) 0 :=
      (hasDerivAt_const (0 : ℝ) ((M *ᵥ θ) i)).add ((hasDerivAt_id (0 : ℝ)).mul_const (M i k))
    exact hd.congr_deriv (by ring)
  have hquad_deriv : ∀ k,
      HasDerivAt (fun s => -(1 / 2 : ℝ) * dotProduct (e k s) (P *ᵥ e k s)) (-(P *ᵥ θ) k) 0 := by
    intro k
    have heq : (fun s => -(1 / 2 : ℝ) * dotProduct (e k s) (P *ᵥ e k s)) =
        fun s => -(1 / 2 : ℝ) * (dotProduct θ (P *ᵥ θ) + 2 * (P *ᵥ θ) k * s + P k k * s ^ 2) := by
      funext s
      congr 1
      have hsym_dot : dotProduct (Pi.single k (1 : ℝ)) (P *ᵥ θ) = (P *ᵥ θ) k := by
        simp [dotProduct, Pi.single_apply]
      have hsym_dot2 : dotProduct θ (P *ᵥ Pi.single k (1 : ℝ)) = (P *ᵥ θ) k := by
        rw [dotProduct_comm, dotProduct_mulVec_adj, hP]
        simp [dotProduct, Pi.single_apply]
      have hkk : dotProduct (Pi.single k (1 : ℝ)) (P *ᵥ Pi.single k (1 : ℝ)) = P k k := by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      simp only [e, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym_dot, hsym_dot2, hkk]
      ring
    rw [heq]
    have hpoly : HasDerivAt
        (fun s => dotProduct θ (P *ᵥ θ) + 2 * (P *ᵥ θ) k * s + P k k * s ^ 2)
        (2 * (P *ᵥ θ) k) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * (P *ᵥ θ) k * s) (2 * (P *ᵥ θ) k) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * (P *ᵥ θ) k)
      have h2 : HasDerivAt (fun s : ℝ => P k k * s ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (P k k))
      simpa using ((hasDerivAt_const (0 : ℝ) (dotProduct θ (P *ᵥ θ))).add h1).add h2
    exact (hpoly.const_mul (-(1 / 2 : ℝ))).congr_deriv (by ring)
  have hd1 : ∀ k, HasDerivAt (fun s => p (e k s)) (d1 k θ) 0 := by
    intro k
    have hexp := (hquad_deriv k).exp
    have he0 : e k 0 = θ := by simp [e]
    have hval : p θ * (-(P *ᵥ θ) k) = d1 k θ := by dsimp only [d1]; ring
    rw [he0] at hexp
    exact hexp.congr_deriv hval
  have hterm1 : ∀ i, HasDerivAt (fun s => (H *ᵥ e i s) i * p (e i s))
      ((H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) 0 := by
    intro i
    have hprod := (hlin H i i).mul (hd1 i)
    have he0 : e i 0 = θ := by simp [e]
    rw [he0] at hprod
    exact hprod.congr_deriv (by dsimp only [d1]; ring)
  have hterm2 : ∀ i j, HasDerivAt (fun s => d1 i (e j s))
      ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) 0 := by
    intro i j
    have hprod : HasDerivAt (fun s => -(P *ᵥ e j s) i * p (e j s))
        (-P i j * p θ + -(P *ᵥ θ) i * d1 j θ) 0 := by
      have hp := (hlin P i j).neg.mul (hd1 j)
      have he0 : e j 0 = θ := by simp [e]
      simpa [he0] using hp
    exact hprod.congr_deriv (by dsimp only [d1]; ring)
  have hsum : (∑ i : Fin n, (H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ) +
      (η / 2) * (∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ)) =
      fpResidual H SigmaM P η θ * p θ := by
    have htrH : ∑ i : Fin n, H i i = H.trace := rfl
    have htrSP : ∑ i : Fin n, ∑ j : Fin n, SigmaM i j * P i j = (SigmaM * P).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : P j i = P i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hP i) j
      rw [this]
    have hqHP : ∑ i : Fin n, (H *ᵥ θ) i * (P *ᵥ θ) i = dotProduct θ ((P * H) *ᵥ θ) := by
      calc
        ∑ i : Fin n, (H *ᵥ θ) i * (P *ᵥ θ) i = dotProduct (P *ᵥ θ) (H *ᵥ θ) := by
          simp only [dotProduct]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = dotProduct θ ((Pᵀ * H) *ᵥ θ) := by
          rw [dotProduct_mulVec_adj, Matrix.mulVec_mulVec]
        _ = dotProduct θ ((P * H) *ᵥ θ) := by rw [hP]
    have hqPSP : ∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((P *ᵥ θ) i * (P *ᵥ θ) j) =
        dotProduct θ ((P * SigmaM * P) *ᵥ θ) := by
      calc
        ∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((P *ᵥ θ) i * (P *ᵥ θ) j)
            = dotProduct (P *ᵥ θ) (SigmaM *ᵥ (P *ᵥ θ)) := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = dotProduct θ ((Pᵀ * SigmaM * P) *ᵥ θ) := by
                rw [dotProduct_mulVec_adj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        _ = dotProduct θ ((P * SigmaM * P) *ᵥ θ) := by rw [hP]
    have hs1 : ∑ i : Fin n, (H i i - (H *ᵥ θ) i * (P *ᵥ θ) i) * p θ =
        (H.trace - dotProduct θ ((P * H) *ᵥ θ)) * p θ := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, htrH, hqHP]
    have hs2 : ∑ i : Fin n, ∑ j : Fin n, SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) =
        (-(SigmaM * P).trace + dotProduct θ ((P * SigmaM * P) *ᵥ θ)) * p θ := by
      have hfactor : ∀ i j : Fin n,
          SigmaM i j * ((-P i j + (P *ᵥ θ) i * (P *ᵥ θ) j) * p θ) =
            (-(SigmaM i j * P i j) + SigmaM i j * ((P *ᵥ θ) i * (P *ᵥ θ) j)) * p θ := fun i j => by ring
      simp_rw [hfactor, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        htrSP, hqPSP]
    rw [hs1, hs2]
    unfold fpResidual
    ring
  exact ⟨hd1, hterm1, hterm2, hsum⟩

/-- Continuous-time Ornstein–Uhlenbeck stationary covariance, `η → 0⁺` limit of discrete SGD,
strict discrete excess factor, exact Fokker–Planck PDE `iff`, and Ao/Onsager detailed balance `iff`. -/
theorem continuous_ou_fokker_planck_and_detailed_balance {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η : ℝ)
    (hEig : IsOrthEigen H Q lam) (hSigmaM : IsSymmMat SigmaM) (hη : 0 < η)
    (hpos : ∀ i, 0 < lam i) :
    let Cou := contCovFromBasis Q lam SigmaM η
    IsSymmMat Cou ∧
    IsContLyapSol H SigmaM η Cou ∧
    (∀ C, IsContLyapSol H SigmaM η C → C = Cou) ∧
    (∀ i j, Filter.Tendsto (fun step => step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (contCovFromBasis Q lam SigmaM 1 i j))) ∧
    (∀ i j, 0 < η * lam i → η * lam i < 2 → η * lam j < 2 →
      discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) =
        ((lam i + lam j) / (lam i + lam j - η * lam i * lam j)) *
          contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) ∧
      (0 < (Qᵀ * SigmaM * Q) i j →
        contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) <
          discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j))) ∧
    (∀ C P, IsSymmMat C → IsSymmMat P → P * C = 1 → C * P = 1 →
      ((∀ θ, fpResidual H SigmaM P η θ = 0) ↔ IsContLyapSol H SigmaM η C) ∧
      (IsContLyapSol H SigmaM η C →
        (fpSkewCurrent H SigmaM C η)ᵀ = -fpSkewCurrent H SigmaM C η ∧
        (∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0) ∧
        (fpSkewCurrent H SigmaM C η = 0 ↔ H * SigmaM = SigmaM * H))) := by
  intro Cou
  have ⟨hQTQ, hQQT, hH⟩ := hEig
  have hH_sym : Hᵀ = H := by
    rw [hH]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hCou_conj : Qᵀ * Cou * Q =
      Matrix.of (fun i j => contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) :=
    conj_inv hQTQ hQQT
  have hsym : IsSymmMat Cou := by
    refine isSymm_of_conj_symm hQQT ?_
    rw [hCou_conj]; ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, contPairCov]
    have hSigmaM_sym : (Qᵀ * SigmaM * Q) j i = (Qᵀ * SigmaM * Q) i j := by
      have := congrFun (congrFun (conj_symm (Q := Q) hSigmaM) i) j
      simpa [Matrix.transpose_apply] using this
    rw [hSigmaM_sym]; ring
  have hsol : IsContLyapSol H SigmaM η Cou := by
    refine unconj_inj hQQT ?_
    rw [conj_contLyap ⟨hQTQ, hQQT, hH⟩, hCou_conj]
    ext i j
    simp only [Matrix.of_apply, contPairCov, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]
    have hd : lam i + lam j ≠ 0 := (add_pos (hpos i) (hpos j)).ne'
    field_simp [hd]
  have huniq : ∀ C, IsContLyapSol H SigmaM η C → C = Cou := by
    intro C hC
    refine unconj_inj hQQT ?_
    rw [hCou_conj]
    ext i j
    have hij := congrFun (congrFun (congrArg (fun M => Qᵀ * M * Q) hC) i) j
    dsimp only at hij
    rw [conj_contLyap ⟨hQTQ, hQQT, hH⟩, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul] at hij
    simp only [Matrix.of_apply, contPairCov]
    have hd : lam i + lam j ≠ 0 := (add_pos (hpos i) (hpos j)).ne'
    exact (eq_div_iff hd).mpr (by linarith)
  have hlim : ∀ i j,
      Filter.Tendsto (fun step => step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (contCovFromBasis Q lam SigmaM 1 i j)) := by
    intro i j
    have hsum_disc : ∀ step : ℝ, 0 < step →
        step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j =
          ∑ a : Fin n, ∑ b : Fin n,
            Q i a * (((Qᵀ * SigmaM * Q) a b) / (lam a + lam b - step * lam a * lam b)) * Q j b := by
      intro step hs
      let D : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun a b => discPairCov step (lam a) (lam b) ((Qᵀ * SigmaM * Q) a b))
      calc
        step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j
            = step⁻¹ * (Q * D * Qᵀ) i j := rfl
        _ = step⁻¹ * ∑ b : Fin n, (∑ a : Fin n, Q i a * D a b) * Q j b := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ a : Fin n, ∑ b : Fin n, step⁻¹ * (Q i a * D a b * Q j b) := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        _ = ∑ a : Fin n, ∑ b : Fin n,
              Q i a * (((Qᵀ * SigmaM * Q) a b) / (lam a + lam b - step * lam a * lam b)) * Q j b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              dsimp only [D, discPairCov]
              rw [Matrix.of_apply,
                show step * (Qᵀ * SigmaM * Q) a b / (lam a + lam b - step * lam a * lam b) =
                  step * ((Qᵀ * SigmaM * Q) a b / (lam a + lam b - step * lam a * lam b)) by ring]
              field_simp [hs.ne']
    have hsum_cont : contCovFromBasis Q lam SigmaM 1 i j =
        ∑ a : Fin n, ∑ b : Fin n,
          Q i a * (((Qᵀ * SigmaM * Q) a b) / (lam a + lam b)) * Q j b := by
      let C1 : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of (fun a b => contPairCov 1 (lam a) (lam b) ((Qᵀ * SigmaM * Q) a b))
      calc
        contCovFromBasis Q lam SigmaM 1 i j = (Q * C1 * Qᵀ) i j := rfl
        _ = ∑ b : Fin n, (∑ a : Fin n, Q i a * C1 a b) * Q j b := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply]
        _ = ∑ a : Fin n, ∑ b : Fin n, Q i a * C1 a b * Q j b := by
              simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        _ = ∑ a : Fin n, ∑ b : Fin n,
              Q i a * (((Qᵀ * SigmaM * Q) a b) / (lam a + lam b)) * Q j b := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              dsimp only [C1, contPairCov]; rw [Matrix.of_apply, one_mul]
    rw [hsum_cont]
    have hev : (fun step => step⁻¹ * discreteCovFromBasis Q lam SigmaM step i j) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun step => ∑ a : Fin n, ∑ b : Fin n,
          Q i a * (((Qᵀ * SigmaM * Q) a b) / (lam a + lam b - step * lam a * lam b)) * Q j b :=
      eventually_nhdsWithin_of_forall fun step hs => hsum_disc step hs
    refine Filter.Tendsto.congr' hev.symm ?_
    refine tendsto_finset_sum Finset.univ fun a _ =>
      tendsto_finset_sum Finset.univ fun b _ => ?_
    have hden : Filter.Tendsto (fun step : ℝ => lam a + lam b - step * lam a * lam b)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (lam a + lam b)) := by
      have hc : Continuous (fun step : ℝ => lam a + lam b - step * lam a * lam b) := by fun_prop
      have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using ht
    have hne : lam a + lam b ≠ 0 := (add_pos (hpos a) (hpos b)).ne'
    exact ((tendsto_const_nhds.div hden hne).const_mul (Q i a)).mul_const (Q j b)
  have hexcess : ∀ i j, 0 < η * lam i → η * lam i < 2 → η * lam j < 2 →
      discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) =
        ((lam i + lam j) / (lam i + lam j - η * lam i * lam j)) *
          contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) ∧
      (0 < (Qᵀ * SigmaM * Q) i j →
        contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) <
          discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j)) := by
    intro i j _ hi2 hj2
    have hden_cont : 0 < lam i + lam j := add_pos (hpos i) (hpos j)
    have hden_disc : 0 < lam i + lam j - η * lam i * lam j :=
      disc_den_pos hη (hpos i) hi2 (hpos j) hj2
    have hfac_eq : discPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) =
        ((lam i + lam j) / (lam i + lam j - η * lam i * lam j)) *
          contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) := by
      unfold discPairCov contPairCov
      field_simp [hden_cont.ne', hden_disc.ne']
    refine ⟨hfac_eq, fun hs_pos => ?_⟩
    have hcont_pos : 0 < contPairCov η (lam i) (lam j) ((Qᵀ * SigmaM * Q) i j) :=
      div_pos (mul_pos hη hs_pos) hden_cont
    have hfac_gt : 1 < (lam i + lam j) / (lam i + lam j - η * lam i * lam j) := by
      rw [one_lt_div hden_disc]
      have : 0 < η * lam i * lam j := mul_pos (mul_pos hη (hpos i)) (hpos j)
      linarith
    rw [hfac_eq]; nlinarith
  have hfp_and_db : ∀ C P, IsSymmMat C → IsSymmMat P → P * C = 1 → C * P = 1 →
      ((∀ θ, fpResidual H SigmaM P η θ = 0) ↔ IsContLyapSol H SigmaM η C) ∧
      (IsContLyapSol H SigmaM η C →
        (fpSkewCurrent H SigmaM C η)ᵀ = -fpSkewCurrent H SigmaM C η ∧
        (∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0) ∧
        (fpSkewCurrent H SigmaM C η = 0 ↔ H * SigmaM = SigmaM * H)) := by
    intro C P hC_sym hP_sym hPC hCP
    have hCT : Cᵀ = C := hC_sym
    have hPT : Pᵀ = P := hP_sym
    have hST : SigmaMᵀ = SigmaM := hSigmaM
    have hM_sym : (η • (P * SigmaM * P) - P * H - H * P)ᵀ = η • (P * SigmaM * P) - P * H - H * P := by
      simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
        hPT, hST, hH_sym, Matrix.mul_assoc]
      abel
    have hres_eq : ∀ θ, fpResidual H SigmaM P η θ =
        (H.trace - (η / 2) * (SigmaM * P).trace) +
          (1 / 2 : ℝ) * dotProduct θ ((η • (P * SigmaM * P) - P * H - H * P) *ᵥ θ) := by
      intro θ
      unfold fpResidual
      have hHP : dotProduct θ ((H * P) *ᵥ θ) = dotProduct θ ((P * H) *ᵥ θ) := by
        calc
          dotProduct θ ((H * P) *ᵥ θ) = dotProduct ((H * P) *ᵥ θ) θ := dotProduct_comm _ _
          _ = dotProduct θ ((H * P)ᵀ *ᵥ θ) := dotProduct_mulVec_adj _ _ _
          _ = dotProduct θ ((P * H) *ᵥ θ) := by rw [Matrix.transpose_mul, hPT, hH_sym]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, hHP]
      ring
    have hiff : (∀ θ, fpResidual H SigmaM P η θ = 0) ↔ IsContLyapSol H SigmaM η C := by
      constructor
      · intro hall
        have h0 := hall 0
        rw [hres_eq 0] at h0
        have htr0 : H.trace - (η / 2) * (SigmaM * P).trace = 0 := by simpa using h0
        let M := η • (P * SigmaM * P) - P * H - H * P
        have hq0 : ∀ θ, dotProduct θ (M *ᵥ θ) = 0 := by
          intro θ
          have ht := hall θ
          rw [hres_eq θ, htr0, zero_add] at ht
          linarith
        have hM0 : M = 0 := by
          ext i j
          have hp := hq0 (Pi.single i 1 + Pi.single j 1)
          have hi := hq0 (Pi.single i 1)
          have hj := hq0 (Pi.single j 1)
          have hsym_ij : M j i = M i j := by
            simpa [Matrix.transpose_apply] using congrFun (congrFun hM_sym i) j
          simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hp
          have h_ij : dotProduct (Pi.single i (1 : ℝ)) (M *ᵥ Pi.single j 1) = M i j := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          have h_ji : dotProduct (Pi.single j (1 : ℝ)) (M *ᵥ Pi.single i 1) = M j i := by
            simp [dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hi, hj, h_ij, h_ji, hsym_ij] at hp
          change M i j = 0
          linarith
        have hCMC : C * M * C = 0 := by rw [hM0, Matrix.mul_zero, Matrix.zero_mul]
        have hcalc : C * M * C = η • SigmaM - H * C - C * H := by
          dsimp only [M]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
          calc
            η • (C * (P * SigmaM * P) * C) - C * (P * H) * C - C * (H * P) * C
                = η • ((C * P) * SigmaM * (P * C)) - (C * P) * H * C - C * H * (P * C) := by
                    simp only [Matrix.mul_assoc]
            _ = η • SigmaM - H * C - C * H := by
                    rw [hCP, hPC]; simp only [Matrix.one_mul, Matrix.mul_one]
        rw [hcalc] at hCMC
        unfold IsContLyapSol
        exact (sub_eq_zero.mp (by rw [← hCMC]; abel)).symm
      · intro hLyap θ
        rw [hres_eq θ]
        have htr : H.trace - (η / 2) * (SigmaM * P).trace = 0 := by
          have hmul : H + C * H * P = η • (SigmaM * P) := by
            have := congrArg (fun X => X * P) hLyap
            dsimp only at this
            simp only [Matrix.add_mul, Matrix.mul_assoc, hCP, Matrix.mul_one, Matrix.smul_mul] at this
            rwa [← Matrix.mul_assoc C H P] at this
          have htr_eq := congrArg Matrix.trace hmul
          rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at htr_eq
          have hcyc : (C * H * P).trace = H.trace := by
            rw [Matrix.trace_mul_comm (C * H) P, ← Matrix.mul_assoc, hPC, Matrix.one_mul]
          linarith
        have hM0 : η • (P * SigmaM * P) - P * H - H * P = 0 := by
          have := congrArg (fun X => P * X * P) hLyap
          dsimp only at this
          have hL : P * (H * C + C * H) * P = P * H + H * P := by
            simp only [Matrix.mul_add, Matrix.add_mul]
            calc
              P * (H * C) * P + P * (C * H) * P
                  = P * H * (C * P) + (P * C) * H * P := by simp only [Matrix.mul_assoc]
              _ = P * H + H * P := by rw [hCP, hPC, Matrix.mul_one, Matrix.one_mul]
          rw [hL, Matrix.mul_smul, Matrix.smul_mul] at this
          rw [← this]; abel
        rw [htr, hM0, Matrix.zero_mulVec, dotProduct_zero]; ring
    have hdb : IsContLyapSol H SigmaM η C →
        (fpSkewCurrent H SigmaM C η)ᵀ = -fpSkewCurrent H SigmaM C η ∧
        (∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0) ∧
        (fpSkewCurrent H SigmaM C η = 0 ↔ H * SigmaM = SigmaM * H) := by
      intro hLyap
      let S := fpSkewCurrent H SigmaM C η
      have hS_skew : Sᵀ = -S := by
        dsimp only [S, fpSkewCurrent]
        simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul,
          hST, hCT, hH_sym]
        have hsub : η • SigmaM = H * C + C * H := hLyap.symm
        ext i j
        have hij := congrFun (congrFun hsub i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply] at hij
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        linarith
      have horth : ∀ θ, dotProduct (P *ᵥ θ) (fpFlux H SigmaM P η θ) = 0 := by
        intro θ
        have hfl : fpFlux H SigmaM P η θ = S *ᵥ (P *ᵥ θ) := by
          unfold fpFlux S fpSkewCurrent
          rw [Matrix.mulVec_mulVec]
          congr 1
          simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, hCP, Matrix.mul_one]
          abel
        rw [hfl]
        have hanti : dotProduct (P *ᵥ θ) (S *ᵥ (P *ᵥ θ)) =
            -dotProduct (P *ᵥ θ) (S *ᵥ (P *ᵥ θ)) := by
          calc
            dotProduct (P *ᵥ θ) (S *ᵥ (P *ᵥ θ))
                = dotProduct (S *ᵥ (P *ᵥ θ)) (P *ᵥ θ) := dotProduct_comm _ _
            _ = dotProduct (P *ᵥ θ) (Sᵀ *ᵥ (P *ᵥ θ)) := dotProduct_mulVec_adj _ _ _
            _ = dotProduct (P *ᵥ θ) ((-S) *ᵥ (P *ᵥ θ)) := by rw [hS_skew]
            _ = -dotProduct (P *ᵥ θ) (S *ᵥ (P *ᵥ θ)) := by
                rw [Matrix.neg_mulVec, dotProduct_neg]
        linarith
      have hcomm : S = 0 ↔ H * SigmaM = SigmaM * H := by
        have hH_inv : ∃ Hinv : Matrix (Fin n) (Fin n) ℝ, Hinv * H = 1 ∧ H * Hinv = 1 := by
          let Hinv := Q * Matrix.diagonal (fun i => (lam i)⁻¹) * Qᵀ
          refine ⟨Hinv, ?_, ?_⟩
          · dsimp only [Hinv]; rw [hH]
            calc
              Q * Matrix.diagonal (fun i => (lam i)⁻¹) * Qᵀ * (Q * Matrix.diagonal lam * Qᵀ)
                  = Q * (Matrix.diagonal (fun i => (lam i)⁻¹) * (Qᵀ * Q) * Matrix.diagonal lam) * Qᵀ := by
                      simp only [Matrix.mul_assoc]
              _ = Q * (Matrix.diagonal (fun i => (lam i)⁻¹) * Matrix.diagonal lam) * Qᵀ := by
                      rw [hQTQ, Matrix.mul_one]
              _ = Q * 1 * Qᵀ := by
                      congr 2; ext i j
                      simp only [Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
                      by_cases hij : i = j
                      · subst hij; simp [(hpos i).ne']
                      · simp [hij]
              _ = 1 := by rw [Matrix.mul_one, hQQT]
          · dsimp only [Hinv]; rw [hH]
            calc
              Q * Matrix.diagonal lam * Qᵀ * (Q * Matrix.diagonal (fun i => (lam i)⁻¹) * Qᵀ)
                  = Q * (Matrix.diagonal lam * (Qᵀ * Q) * Matrix.diagonal (fun i => (lam i)⁻¹)) * Qᵀ := by
                      simp only [Matrix.mul_assoc]
              _ = Q * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Qᵀ := by
                      rw [hQTQ, Matrix.mul_one]
              _ = Q * 1 * Qᵀ := by
                      congr 2; ext i j
                      simp only [Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]
                      by_cases hij : i = j
                      · subst hij; simp [(hpos i).ne']
                      · simp [hij]
              _ = 1 := by rw [Matrix.mul_one, hQQT]
        rcases hH_inv with ⟨Hinv, hinvL, hinvR⟩
        constructor
        · intro hS0
          have hHC : H * C = (η / 2) • SigmaM := (sub_eq_zero.mp hS0).symm
          have hCH : C * H = (η / 2) • SigmaM := by
            have := congrArg Matrix.transpose hHC
            simpa only [Matrix.transpose_mul, Matrix.transpose_smul, hCT, hH_sym, hST] using this
          have h1 : H * (C * H) = H * ((η / 2) • SigmaM) := congrArg (H * ·) hCH
          have h2 : (H * C) * H = ((η / 2) • SigmaM) * H := congrArg (· * H) hHC
          rw [← Matrix.mul_assoc H C H, h2, Matrix.mul_smul, Matrix.smul_mul] at h1
          have : (η / 2) • (H * SigmaM) = (η / 2) • (SigmaM * H) := h1.symm
          exact smul_right_injective (Matrix (Fin n) (Fin n) ℝ) (by linarith : η / 2 ≠ 0) this
        · intro hHSigmaM
          let Ccand := (η / 2) • (Hinv * SigmaM)
          have hcand_sol : IsContLyapSol H SigmaM η Ccand := by
            unfold IsContLyapSol Ccand
            simp only [Matrix.mul_smul, Matrix.smul_mul]
            have h1 : H * (Hinv * SigmaM) = SigmaM := by rw [← Matrix.mul_assoc, hinvR, Matrix.one_mul]
            have h2 : Hinv * SigmaM * H = SigmaM := by
              rw [Matrix.mul_assoc, ← hHSigmaM, ← Matrix.mul_assoc, hinvL, Matrix.one_mul]
            rw [h1, h2, ← add_smul]
            congr 1; ring
          have hC_eq : C = Ccand := (huniq C hLyap).trans (huniq Ccand hcand_sol).symm
          rw [show S = (η / 2) • SigmaM - H * C from rfl, hC_eq]
          dsimp only [Ccand]
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, hinvR, Matrix.one_mul, sub_self]
      exact ⟨hS_skew, horth, hcomm⟩
    exact ⟨hiff, hdb⟩
  exact ⟨hsym, hsol, huniq, hlim, hexcess, hfp_and_db⟩

/-! ### Theorem 3: Non-Gibbs Effective Temperature & Fisher-Proportional Noise -/

/-- Exact separation between true reversible Gibbs OU (`Σ = σSq • 1`), general anisotropic OU,
Hessian/Fisher-proportional SGD noise (`Σ = c • H`), and finite-step discrete-SGD equipartition
breaking (which holds **even for isotropic noise** `Σ = σSq • 1`). -/
theorem non_gibbs_effective_temperature_and_fisher_noise {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (η σSq c : ℝ)
    (hEig : IsOrthEigen H Q lam) (hη : 0 < η) (hpos : ∀ i, 0 < lam i) :
    -- (a) Isotropic noise Σ = σSq • 1 gives true Gibbs OU with constant effective temp and zero flux
    (let Cgibbs := contCovFromBasis Q lam (σSq • 1) η
     (∀ i, lam i * (Qᵀ * Cgibbs * Q) i i = η * σSq / 2) ∧
     (∀ i j, i ≠ j → (Qᵀ * Cgibbs * Q) i j = 0) ∧
     fpSkewCurrent H (σSq • 1) Cgibbs η = 0) ∧
    -- (b) General OU equipartition iff constant diagonal noise variance
    (∀ i j,
      lam i * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) i i =
        lam j * (Qᵀ * contCovFromBasis Q lam SigmaM η * Q) j j ↔
      (Qᵀ * SigmaM * Q) i i = (Qᵀ * SigmaM * Q) j j) ∧
    -- (c) Discrete SGD with isotropic noise breaks equipartition iff λ_i ≠ λ_j
    (0 < σSq → ∀ i j, η * lam i < 2 → η * lam j < 2 →
      (lam i * discModeCov η (lam i) σSq = lam j * discModeCov η (lam j) σSq ↔
        lam i = lam j) ∧
      (lam i < lam j →
        lam i * discModeCov η (lam i) σSq < lam j * discModeCov η (lam j) σSq ∧
        (lam j * discModeCov η (lam j) σSq) / (lam i * discModeCov η (lam i) σSq) =
          (2 - η * lam i) / (2 - η * lam j))) ∧
    -- (d) Fisher/Hessian noise Σ = c • H gives isotropic OU (ηc/2) I and amplified discrete modes
    (contCovFromBasis Q lam (c • H) η = (η * c / 2) • 1 ∧
     (∀ i, lam i * (Qᵀ * contCovFromBasis Q lam (c • H) η * Q) i i = (η * c / 2) * lam i) ∧
     (∀ i, η * lam i < 2 →
       (Qᵀ * discreteCovFromBasis Q lam (c • H) η * Q) i i = η * c / (2 - η * lam i))) := by
  have ⟨hQTQ, hQQT, hH⟩ := hEig
  have hQ_iso : Qᵀ * (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) * Q = σSq • 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQTQ]
  have hQ_H : Qᵀ * (c • H) * Q = Matrix.diagonal (fun i => c * lam i) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, hH]
    calc
      c • (Qᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q)
          = c • ((Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q)) := by simp only [Matrix.mul_assoc]
      _ = c • Matrix.diagonal lam := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => c * lam i) := by ext i j; by_cases h : i = j <;> simp [h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) Isotropic Gibbs OU
    let Cgibbs := contCovFromBasis Q lam (σSq • 1) η
    have hconj : Qᵀ * Cgibbs * Q =
        Matrix.of (fun i j => contPairCov η (lam i) (lam j) ((σSq • 1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      dsimp only [Cgibbs, contCovFromBasis]; rw [conj_inv hQTQ hQQT, hQ_iso]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hconj, Matrix.of_apply, contPairCov]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      have hli : lam i ≠ 0 := (hpos i).ne'
      field_simp [hli]; ring
    · intro i j hij
      rw [hconj, Matrix.of_apply, contPairCov]
      simp [Matrix.one_apply_ne hij]
    · have hzero : fpSkewCurrent H (σSq • 1) Cgibbs η = 0 := by
        refine unconj_inj hQQT ?_
        have hD : Qᵀ * H * Q = Matrix.diagonal lam := by
          rw [hH]; calc
            Qᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q = (Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q) := by
              simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal lam := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
        have hHC : Qᵀ * (H * Cgibbs) * Q = Matrix.diagonal lam * (Qᵀ * Cgibbs * Q) := by
          calc
            Qᵀ * (H * Cgibbs) * Q = Qᵀ * H * (Q * Qᵀ) * Cgibbs * Q := by
              rw [hQQT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
            _ = (Qᵀ * H * Q) * (Qᵀ * Cgibbs * Q) := by simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal lam * (Qᵀ * Cgibbs * Q) := by rw [hD]
        unfold fpSkewCurrent
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hQ_iso, hHC, hconj]
        ext i j
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul,
          Matrix.of_apply, contPairCov, Matrix.zero_apply]
        by_cases hij : i = j
        · subst hij; simp only [Matrix.one_apply_eq, mul_one]
          have hli : lam i ≠ 0 := (hpos i).ne'
          have h2l : lam i + lam i ≠ 0 := (add_pos (hpos i) (hpos i)).ne'
          field_simp [hli, h2l]; ring
        · simp [Matrix.one_apply_ne hij]
      exact hzero
  · -- (b) General OU equipartition iff
    intro i j
    have hconj : Qᵀ * contCovFromBasis Q lam SigmaM η * Q =
        Matrix.of (fun a b => contPairCov η (lam a) (lam b) ((Qᵀ * SigmaM * Q) a b)) :=
      conj_inv hQTQ hQQT
    rw [hconj, Matrix.of_apply, Matrix.of_apply, contPairCov, contPairCov]
    have hli : lam i ≠ 0 := (hpos i).ne'
    have hlj : lam j ≠ 0 := (hpos j).ne'
    have hlhs : lam i * (η * (Qᵀ * SigmaM * Q) i i / (lam i + lam i)) = η / 2 * (Qᵀ * SigmaM * Q) i i := by
      field_simp [hli]; ring
    have hrhs : lam j * (η * (Qᵀ * SigmaM * Q) j j / (lam j + lam j)) = η / 2 * (Qᵀ * SigmaM * Q) j j := by
      field_simp [hlj]; ring
    rw [hlhs, hrhs]
    exact ⟨fun h => mul_left_cancel₀ (by linarith : η / 2 ≠ 0) h, fun h => by rw [h]⟩
  · -- (c) Discrete SGD non-Gibbs equipartition breaking under isotropic noise
    intro hσ i j hi2 hj2
    have hdi : 0 < 2 - η * lam i := by linarith
    have hdj : 0 < 2 - η * lam j := by linarith
    have hti : lam i * discModeCov η (lam i) σSq = η * σSq / (2 - η * lam i) := by
      unfold discModeCov; field_simp [(hpos i).ne', hdi.ne']
    have htj : lam j * discModeCov η (lam j) σSq = η * σSq / (2 - η * lam j) := by
      unfold discModeCov; field_simp [(hpos j).ne', hdj.ne']
    rw [hti, htj]
    have hnum_pos : 0 < η * σSq := mul_pos hη hσ
    constructor
    · constructor
      · intro heq
        have hcross : (η * σSq) * (2 - η * lam j) = (η * σSq) * (2 - η * lam i) := by
          exact (div_eq_div_iff hdi.ne' hdj.ne').mp heq
        have h2 : 2 - η * lam j = 2 - η * lam i := mul_left_cancel₀ hnum_pos.ne' hcross
        exact mul_left_cancel₀ hη.ne' (by linarith)
      · intro heq; rw [heq]
    · intro hlt
      constructor
      · exact div_lt_div_of_pos_left hnum_pos hdj (by nlinarith)
      · field_simp [hnum_pos.ne', hdi.ne', hdj.ne']
  · -- (d) Fisher/Hessian noise Σ = c • H
    have hcont_eq : contCovFromBasis Q lam (c • H) η = (η * c / 2) • 1 := by
      refine unconj_inj hQQT ?_
      rw [show Qᵀ * contCovFromBasis Q lam (c • H) η * Q =
        Matrix.of (fun i j => contPairCov η (lam i) (lam j) ((Qᵀ * (c • H) * Q) i j)) from
        conj_inv hQTQ hQQT, hQ_H, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQTQ]
      ext i j
      simp only [Matrix.of_apply, contPairCov, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
        have hli : lam i ≠ 0 := (hpos i).ne'
        have h2l : lam i + lam i ≠ 0 := (add_pos (hpos i) (hpos i)).ne'
        field_simp [hli, h2l]; ring
      · simp [hij, Matrix.one_apply_ne hij]
    refine ⟨hcont_eq, ?_, ?_⟩
    · intro i
      rw [hcont_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQTQ]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; ring
    · intro i hi2
      rw [show Qᵀ * discreteCovFromBasis Q lam (c • H) η * Q =
        Matrix.of (fun a b => discPairCov η (lam a) (lam b) ((Qᵀ * (c • H) * Q) a b)) from
        conj_inv hQTQ hQQT, hQ_H]
      simp only [Matrix.of_apply, discPairCov, Matrix.diagonal_apply, ↓reduceIte]
      have hli : lam i ≠ 0 := (hpos i).ne'
      have hdi : 0 < 2 - η * lam i := by linarith
      have hden : lam i + lam i - η * lam i * lam i = lam i * (2 - η * lam i) := by ring
      rw [hden]
      field_simp [hli, hdi.ne']

/-! ### Theorem 4: Linear Scaling Rule Exact Invariance vs Finite-Batch Breakdown -/

/-- Exact comparison of continuous OU invariance vs finite-step discrete-SGD breakdown under
the linear scaling rule `η(B) = κ * B`, `Σ(B) = B⁻¹ • Σ`. -/
theorem linear_scaling_rule_and_finite_batch_breakdown {n : ℕ}
    (H Q SigmaM : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (κ : ℝ)
    (hEig : IsOrthEigen H Q lam) (hκ : 0 < κ) (hpos : ∀ i, 0 < lam i) :
    -- (a) Continuous OU covariance is strictly invariant for ALL batch sizes B > 0
    (∀ B : ℝ, 0 < B →
      contCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) = contCovFromBasis Q lam SigmaM κ) ∧
    -- (b) Exact finite-batch discrete diagonal variance & expected excess loss formula
    (∀ B : ℝ, 0 < B → (∀ i, κ * B * lam i < 2) →
      (∀ i, (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) i i =
        κ * (Qᵀ * SigmaM * Q) i i / (lam i * (2 - κ * B * lam i))) ∧
      expectedExcessLoss H (discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, κ * (Qᵀ * SigmaM * Q) i i / (2 - κ * B * lam i)) ∧
    -- (c) Strict monotonicity in B for fixed η/B = κ
    (∀ i B₁ B₂, 0 < B₁ → B₁ < B₂ → κ * B₂ * lam i < 2 → 0 < (Qᵀ * SigmaM * Q) i i →
      discModeCov (κ * B₁) (lam i) (B₁⁻¹ * (Qᵀ * SigmaM * Q) i i) <
        discModeCov (κ * B₂) (lam i) (B₂⁻¹ * (Qᵀ * SigmaM * Q) i i)) ∧
    -- (d) Blowup to +∞ as B → B_crit⁻ = (2 / (κ λ_i))⁻ and instability for B ≥ B_crit
    (∀ i, 0 < (Qᵀ * SigmaM * Q) i i →
      Filter.Tendsto
        (fun B : ℝ => discModeCov (κ * B) (lam i) (B⁻¹ * (Qᵀ * SigmaM * Q) i i))
        (nhdsWithin (2 / (κ * lam i)) (Set.Iio (2 / (κ * lam i)))) atTop ∧
      (∀ B : ℝ, 2 / (κ * lam i) ≤ B → 1 ≤ |1 - κ * B * lam i|)) := by
  have ⟨hQTQ, hQQT, hH⟩ := hEig
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a) OU invariance in B
    intro B hB
    unfold contCovFromBasis
    congr 2; ext i j
    simp only [Matrix.of_apply, contPairCov, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul]
    field_simp [hB.ne']
  · -- (b) Exact finite-batch formula & excess loss
    intro B hB hstab
    have hconj : Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q =
        Matrix.of (fun i j =>
          discPairCov (κ * B) (lam i) (lam j) (B⁻¹ * (Qᵀ * SigmaM * Q) i j)) := by
      unfold discreteCovFromBasis
      rw [conj_inv hQTQ hQQT]
      ext i j; simp [Matrix.mul_smul]
    refine ⟨?_, ?_⟩
    · intro i
      rw [hconj, Matrix.of_apply, discPairCov]
      have hli : lam i ≠ 0 := (hpos i).ne'
      have hdi : 2 - κ * B * lam i ≠ 0 := by linarith [hstab i]
      have hden : lam i + lam i - κ * B * lam i * lam i = lam i * (2 - κ * B * lam i) := by ring
      rw [hden]
      field_simp [hB.ne', hli, hdi]
    · unfold expectedExcessLoss
      have htr : (H * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)).trace =
          (Qᵀ * (H * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) * Q).trace := by
        rw [Matrix.trace_mul_comm (Qᵀ * _), ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
      have hD : Qᵀ * H * Q = Matrix.diagonal lam := by
        rw [hH]; calc
          Qᵀ * (Q * Matrix.diagonal lam * Qᵀ) * Q = (Qᵀ * Q) * Matrix.diagonal lam * (Qᵀ * Q) := by
            simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam := by rw [hQTQ, Matrix.one_mul, Matrix.mul_one]
      have hprod : Qᵀ * (H * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) * Q =
          Matrix.diagonal lam * (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) := by
        calc
          Qᵀ * (H * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B)) * Q
              = Qᵀ * H * (Q * Qᵀ) * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q := by
                  rw [hQQT]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (Qᵀ * H * Q) * (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) := by
                  simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal lam * (Qᵀ * discreteCovFromBasis Q lam (B⁻¹ • SigmaM) (κ * B) * Q) := by
                  rw [hD]
      rw [htr, hprod, hconj]
      congr 1
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, Matrix.of_apply, discPairCov]
        have hli : lam i ≠ 0 := (hpos i).ne'
        have hdi : 2 - κ * B * lam i ≠ 0 := by linarith [hstab i]
        have hden : lam i + lam i - κ * B * lam i * lam i = lam i * (2 - κ * B * lam i) := by ring
        rw [hden]
        field_simp [hB.ne', hli, hdi]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact (h (Finset.mem_univ i)).elim
  · -- (c) Strict monotonicity in B
    intro i B₁ B₂ hB₁ hlt hstab₂ hσ
    have hB₂ : 0 < B₂ := hB₁.trans hlt
    have hkl : 0 < κ * lam i := mul_pos hκ (hpos i)
    have hd₂ : 0 < 2 - κ * B₂ * lam i := by linarith
    have hd₁ : 0 < 2 - κ * B₁ * lam i := by nlinarith
    have hd_lt : 2 - κ * B₂ * lam i < 2 - κ * B₁ * lam i := by nlinarith
    unfold discModeCov
    have heq₁ : κ * B₁ * (B₁⁻¹ * (Qᵀ * SigmaM * Q) i i) / (lam i * (2 - κ * B₁ * lam i)) =
        κ * (Qᵀ * SigmaM * Q) i i / (lam i * (2 - κ * B₁ * lam i)) := by field_simp [hB₁.ne']
    have heq₂ : κ * B₂ * (B₂⁻¹ * (Qᵀ * SigmaM * Q) i i) / (lam i * (2 - κ * B₂ * lam i)) =
        κ * (Qᵀ * SigmaM * Q) i i / (lam i * (2 - κ * B₂ * lam i)) := by field_simp [hB₂.ne']
    rw [heq₁, heq₂]
    exact div_lt_div_of_pos_left (mul_pos hκ hσ) (mul_pos (hpos i) hd₂) (by nlinarith [hpos i])
  · -- (d) Blowup at B_crit⁻ and instability for B ≥ B_crit
    intro i hσ
    let Bcrit := 2 / (κ * lam i)
    have hkl : 0 < κ * lam i := mul_pos hκ (hpos i)
    have hBcrit_pos : 0 < Bcrit := div_pos (by norm_num) hkl
    constructor
    · have hIoo : Set.Ioo (0 : ℝ) Bcrit ∈ nhdsWithin Bcrit (Set.Iio Bcrit) := by
        have heq_set : Set.Ioo (0 : ℝ) Bcrit = Set.Iio Bcrit ∩ Set.Ioi 0 := by
          ext x; simp [and_comm]
        rw [heq_set]
        exact inter_mem_nhdsWithin (Set.Iio Bcrit) (isOpen_Ioi.mem_nhds hBcrit_pos)
      have hev : (fun B : ℝ => discModeCov (κ * B) (lam i) (B⁻¹ * (Qᵀ * SigmaM * Q) i i)) =ᶠ[
          nhdsWithin Bcrit (Set.Iio Bcrit)]
          fun B : ℝ => (κ * (Qᵀ * SigmaM * Q) i i / lam i) * (2 - κ * B * lam i)⁻¹ := by
        filter_upwards [hIoo] with B hB
        unfold discModeCov
        have hBne : B ≠ 0 := hB.1.ne'
        have hd : 2 - κ * B * lam i ≠ 0 := by
          have : κ * B * lam i < 2 := by
            have := (lt_div_iff₀ hkl).mp hB.2
            linarith
          linarith
        field_simp [hBne, (hpos i).ne', hd]
      refine Filter.Tendsto.congr' hev.symm ?_
      have hden_lim : Filter.Tendsto (fun B : ℝ => 2 - κ * B * lam i)
          (nhdsWithin Bcrit (Set.Iio Bcrit)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous (fun B : ℝ => 2 - κ * B * lam i) := by fun_prop
          have hval : 2 - κ * Bcrit * lam i = 0 := by
            dsimp only [Bcrit]; field_simp [hκ.ne', (hpos i).ne']; ring
          have ht := (hc.continuousAt (x := Bcrit)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio Bcrit))
          simpa [hval] using ht
        · filter_upwards [self_mem_nhdsWithin] with B hB
          have : κ * B * lam i < 2 := by
            have := (lt_div_iff₀ hkl).mp hB
            linarith
          show 0 < 2 - κ * B * lam i; linarith
      have hinv_atTop : Filter.Tendsto (fun B : ℝ => (2 - κ * B * lam i)⁻¹)
          (nhdsWithin Bcrit (Set.Iio Bcrit)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hden_lim
      exact hinv_atTop.const_mul_atTop (div_pos (mul_pos hκ hσ) (hpos i))
    · intro B hge
      have h2le : 2 ≤ κ * B * lam i := by
        have := (div_le_iff₀ hkl).mp hge
        linarith
      exact (le_abs.mpr (Or.inr (by linarith)))

/-! ### Theorem 5: Concrete `2×2` Flat-vs-Sharp & Non-Commuting Fokker–Planck Witness -/

/-- Concrete `2×2` witnesses separating continuous Gibbs OU, finite-step non-Gibbs discrete SGD,
linear scaling rule breakdown, and non-equilibrium steady-state Fokker–Planck probability currents. -/
theorem anisotropic_sgd_diffusion_o39_witness :
    -- Witness 1: H = diag(1, 10), Σ = I₂, η = 1/10 (flat vs sharp separation)
    let lam : Fin 2 → ℝ := ![1, 10]
    let H1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let SigmaM1 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Cou1 := contCovFromBasis 1 lam SigmaM1 (1 / 10)
    let Cdisc1 := discreteCovFromBasis 1 lam SigmaM1 (1 / 10)
    (Cou1 0 0 = 1 / 20 ∧ Cou1 1 1 = 1 / 200 ∧
     lam 0 * Cou1 0 0 = 1 / 20 ∧ lam 1 * Cou1 1 1 = 1 / 20 ∧
     fpSkewCurrent H1 SigmaM1 Cou1 (1 / 10) = 0 ∧
     expectedExcessLoss H1 Cou1 = 1 / 20) ∧
    (Cdisc1 0 0 = 1 / 19 ∧ Cdisc1 1 1 = 1 / 100 ∧
     lam 0 * Cdisc1 0 0 = 1 / 19 ∧ lam 1 * Cdisc1 1 1 = 1 / 10 ∧
     (lam 1 * Cdisc1 1 1) / (lam 0 * Cdisc1 0 0) = 19 / 10 ∧
     expectedExcessLoss H1 Cdisc1 = 29 / 380 ∧
     expectedExcessLoss H1 Cdisc1 / expectedExcessLoss H1 Cou1 = 29 / 19) ∧
    -- Linear scaling rule breakdown at κ = 1/100 (B = 1 vs B = 10, B_crit = 20)
    (discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 1 / 1900 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) = 1 / 1000 ∧
     discModeCov ((1 / 100 : ℝ) * 10) 10 (10⁻¹ * 1) /
       discModeCov ((1 / 100 : ℝ) * 1) 10 (1⁻¹ * 1) = 19 / 10 ∧
     (2 : ℝ) / ((1 / 100 : ℝ) * 10) = 20) ∧
    -- Witness 2: Non-commuting noise H = diag(1, 2), Σ = [[2, 1], [1, 2]], η = 1 (NESS current)
    (let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let SigmaM2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
     let Cou2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 3], ![1 / 3, 1 / 2]]
     let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![9 / 7, -6 / 7], ![-6 / 7, 18 / 7]]
     H2 * SigmaM2 ≠ SigmaM2 * H2 ∧
     IsContLyapSol H2 SigmaM2 1 Cou2 ∧
     P2 * Cou2 = 1 ∧ Cou2 * P2 = 1 ∧
     (∀ θ : Fin 2 → ℝ, fpResidual H2 SigmaM2 P2 1 θ = 0) ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 = ![![0, 1 / 6], ![-1 / 6, 0]] ∧
     fpSkewCurrent H2 SigmaM2 Cou2 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Witness 1a: Gibbs OU
    have h00 : contCovFromBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 10] 1 (1 / 10) 0 0 = 1 / 20 := by
      simp [contCovFromBasis, contPairCov]; norm_num
    have h11 : contCovFromBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 10] 1 (1 / 10) 1 1 = 1 / 200 := by
      simp [contCovFromBasis, contPairCov]; norm_num
    refine ⟨h00, h11, ?_, ?_, ?_, ?_⟩
    · rw [h00]; norm_num
    · rw [h11]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [fpSkewCurrent, contCovFromBasis, contPairCov, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num
    · simp [expectedExcessLoss, contCovFromBasis, contPairCov, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  · -- Witness 1b: Discrete SGD non-Gibbs
    have h00 : discreteCovFromBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 10] 1 (1 / 10) 0 0 = 1 / 19 := by
      simp [discreteCovFromBasis, discPairCov]; norm_num
    have h11 : discreteCovFromBasis (1 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 10] 1 (1 / 10) 1 1 = 1 / 100 := by
      simp [discreteCovFromBasis, discPairCov]; norm_num
    refine ⟨h00, h11, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h00]; norm_num
    · rw [h11]; norm_num
    · rw [h00, h11]; norm_num
    · simp [expectedExcessLoss, discreteCovFromBasis, discPairCov, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · simp [expectedExcessLoss, discreteCovFromBasis, discPairCov, contCovFromBasis, contPairCov,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
  · -- Linear scaling breakdown
    unfold discModeCov
    norm_num
  · -- Witness 2: Non-commuting Fokker-Planck current
    let H2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let SigmaM2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
    let Cou2 : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / 3], ![1 / 3, 1 / 2]]
    let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![9 / 7, -6 / 7], ![-6 / 7, 18 / 7]]
    have hnc : H2 * SigmaM2 ≠ SigmaM2 * H2 := by
      intro h
      have h01 := congrFun (congrFun h 0) 1
      simp [H2, SigmaM2, Matrix.mul_apply, Fin.sum_univ_two] at h01
    have hlyap : IsContLyapSol H2 SigmaM2 1 Cou2 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H2, SigmaM2, Cou2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hPC : P2 * Cou2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P2, Cou2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hCP : Cou2 * P2 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P2, Cou2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hfp : ∀ θ : Fin 2 → ℝ, fpResidual H2 SigmaM2 P2 1 θ = 0 := by
      intro θ
      simp [fpResidual, H2, SigmaM2, P2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    have hskew : fpSkewCurrent H2 SigmaM2 Cou2 1 = ![![0, 1 / 6], ![-1 / 6, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [fpSkewCurrent, H2, SigmaM2, Cou2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hskew_ne : fpSkewCurrent H2 SigmaM2 Cou2 1 ≠ 0 := by
      rw [hskew]; intro h
      have h01 := congrFun (congrFun h 0) 1
      simp at h01
    exact ⟨hnc, hlyap, hPC, hCP, hfp, hskew, hskew_ne⟩

end TheoryLab.NNSubRiemannian.O39
