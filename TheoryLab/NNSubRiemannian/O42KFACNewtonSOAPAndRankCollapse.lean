import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# O42 (`O-7` | Level-2 Deepening toward `SOLID`: Second-Order, Natural Gradient, K-FAC & Spectral
# Preconditioning):
# Empirical K-FAC Kronecker-Expectation Error & Van Loan–Pitsianis Rearrangement,
# Affine-Invariant Newton Quadratic Convergence & Levenberg–Marquardt Damping,
# and `Shampoo`/`SOAP` Polar Equivalence vs. Axis-Aligned `Adam` Rank Collapse

Deepens the Level-2 Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning frontier
(`O-7`, directly closing the empirical Kronecker-expectation and finite-step curvature gaps left
open in `O38`):

1. **`kfac_kronecker_expectation_error_and_nkp`**:
   - **Exact independence vanishing**: for any product distribution `p(s₁, s₂) = pA(s₁) pG(s₂)`
     with `∑ pA = 1, ∑ pG = 1`, empirical Kronecker Fisher `F = E[a aᵀ ⊗ₖ g gᵀ]` equals factored
     K-FAC `K = E[a aᵀ] ⊗ₖ E[g gᵀ]` identically.
   - **Exact trace-covariance law**: for any weights `p` (with `∑ p = 1` for covariance reading),
     `tr(F - K) = ∑_s p_s ‖a_s‖² ‖g_s‖² - (∑_s p_s ‖a_s‖²)(∑_s p_s ‖g_s‖²) = Cov_p(‖a‖², ‖g‖²)`.
   - **Van Loan–Pitsianis Kronecker rearrangement isometry**:
     `R(M)((i₁, i₂), (j₁, j₂)) = M((i₁, j₁), (i₂, j₂))` satisfies
     `‖M - A ⊗ₖ B‖_F² = ‖R(M) - vec(A) vec(B)ᵀ‖_F²` identically for all `M, A, B`.
   - **Optimal scalar scaling `c* = ⟪F, K⟫_F / ‖K‖_F²` Pythagorean drop**:
     `‖F - c • K‖_F² = ‖F - c* • K‖_F² + (c - c*)² ‖K‖_F²` (unique minimizer `c = c*`).

2. **`newton_quadratic_convergence_and_damping_interpolator`**:
   - **Affine invariance of the Newton decrement**: under any invertible `J` (`J * Jinv = 1`),
     `gη = Jᵀ g`, `Hη⁻¹ = Jinv H⁻¹ Jinvᵀ` satisfies `gηᵀ Hη⁻¹ gη = gᵀ H⁻¹ g`, and for symmetric
     PSD `H`, `v* = -H⁻¹ g` globally minimizes `gᵀ v + ½ vᵀ H v` with value `-½ λ²`.
   - **Exact 1D Hessian-Lipschitz Taylor remainder** (zero integrals, MVT proof):
     if `∀ t, HasDerivAt f' (f'' t) t`, `|f'' t - f'' s| ≤ M |t - s|`, and `f' x* = 0`, then
     `|f' x - f'' x (x - x*)| ≤ (M / 2) (x - x*)²`.
   - **Arbitrary normed-space Newton quadratic & doubly-exponential convergence**:
     from `x_{k+1} = x_k - step_k`, `H_k step_k = g_k`, `‖H_k⁻¹ v‖ ≤ μ⁻¹ ‖v‖`, and
     `‖g_k - H_k(x_k - x*)‖ ≤ (M / 2) ‖x_k - x*‖²`, we derive
     `‖x_{k+1} - x*‖ ≤ (M / (2 μ)) ‖x_k - x*‖²` and `‖x_k - x*‖ ≤ (2 μ / M) q₀^{2^k}`
     (`q₀ = (M / (2 μ)) ‖x₀ - x*‖`), converging to `0` whenever `q₀ < 1`.
   - **Levenberg–Marquardt / K-FAC damping interpolator `(H + γ I)⁻¹ g`**:
     exact inverse, regularized quadratic optimality, quadratic-model contraction
     `‖x₁ - x*‖² ≤ (γ / (λ_min + γ))² ‖x₀ - x*‖²`, and strict step-norm monotonicity in `γ > 0`.

3. **`shampoo_soap_polar_equivalence_and_adam_rank_collapse`**:
   - **Exact Shampoo–Muon polar equivalence**: for ANY thin/full SVD `G = U diag(σ) Vᵀ`
     (`Uᵀ U = 1`, `Vᵀ V = 1`, `∀ i, 0 < σ i`), `L = G Gᵀ`, `R = Gᵀ G`,
     `Linv4 = U diag(σ^{-1/2}) Uᵀ`, `Rinv4 = V diag(σ^{-1/2}) Vᵀ`:
     `Linv4⁴ * L = U Uᵀ`, `Rinv4⁴ * R = V Vᵀ`, and `Linv4 * G * Rinv4 = U Vᵀ`!
   - **Exact SOAP eigenbasis invariance & diagonal recovery**:
     orthogonal rotation Frobenius invariance `‖Uᵀ G V‖_F² = ‖G‖_F²`, positive-scale invariance
     under `G ↦ c • G` (`c > 0`), and exact recovery `U sign(Uᵀ G V) Vᵀ = U Vᵀ` when
     `G = U diag(σ) Vᵀ` (`σ_i > 0`).
   - **Exact `45°`-rotated rank-collapse separation**: on `G = R(π/4) diag(10, 1) R(π/4)ᵀ =
     !![11/2, 9/2; 9/2, 11/2]`: `G` has `det = 10` & `rank = 2` (`κ = 10`), axis-aligned
     `signMat G = !![1, 1; 1, 1]` collapses to `det = 0` & **`rank = 1`** (annihilates `(-1, 1)`!),
     while **`Shampoo` AND `SOAP` both output exact `I₂` (`det = 1`, `rank = 2`, `κ = 1`)**!

4. **`kfac_newton_soap_o42_witness`**:
   - Zero-mean correlated `(a, g)` with `E[a] = 0, E[g] = 0`, `tr(F - K) = 9/4 > 0`, and
     `0 < frobSqP (F - K)`.
   - Nonlinear 1D Newton step on `f'(x) = x + x²/2` (`x₀ = 1/4 → x₁ = 1/40 ≤ 1/16`).
   - Damped quadratic `H = diag(10, 1), g = (1, 1)` (`γ = 4` vs `γ = 1` strict step-norm shrink).
   - `45°`-rotated `G = !![11/2, 9/2; 9/2, 11/2]` Shampoo/SOAP vs SignSGD separation witness.
-/

namespace TheoryLab.NNSubRiemannian.O42

open BigOperators Filter Topology Matrix
open scoped Kronecker

/-! ### Shared Helpers -/

/-- Squared Frobenius norm over arbitrary finite row/column index types. -/
def frobSqP {α β : Type*} [Fintype α] [Fintype β] (M : Matrix α β ℝ) : ℝ :=
  ∑ i : α, ∑ j : β, (M i j) ^ 2

/-- Frobenius inner product over arbitrary finite row/column index types. -/
def frobInnerP {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℝ) : ℝ :=
  ∑ i : α, ∑ j : β, A i j * B i j

/-- Rank-1 outer product `v vᵀ`. -/
def outer {m : ℕ} (v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => v i * v j

/-- Empirical Kronecker Fisher `∑_s p_s (a_s a_sᵀ ⊗ₖ g_s g_sᵀ)`. -/
def kfacEmp {S m n : ℕ} (p : Fin S → ℝ) (a : Fin S → Fin m → ℝ) (g : Fin S → Fin n → ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  ∑ s : Fin S, p s • (outer (a s) ⊗ₖ outer (g s))

/-- K-FAC factored approximation `(∑_s p_s a_s a_sᵀ) ⊗ₖ (∑_s p_s g_s g_sᵀ)`. -/
def kfacFact {S m n : ℕ} (p : Fin S → ℝ) (a : Fin S → Fin m → ℝ) (g : Fin S → Fin n → ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  (∑ s : Fin S, p s • outer (a s)) ⊗ₖ (∑ s : Fin S, p s • outer (g s))

/-- Van Loan–Pitsianis Kronecker rearrangement operator `R(M)((i₁, i₂), (j₁, j₂)) = M((i₁, j₁), (i₂, j₂))`. -/
def rearrange {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    Matrix (Fin m × Fin m) (Fin n × Fin n) ℝ :=
  fun p q => M (p.1, q.1) (p.2, q.2)

/-- Entrywise sign matrix (`+1`, `-1`, `0`), corresponding to `ε = 0` SignSGD / Adam normalization. -/
noncomputable def signMat {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j => if 0 < M i j then 1 else if M i j < 0 then -1 else 0

/-- Spectral damped inverse `(H + γ I)⁻¹ = Q diag((λ_i + γ)⁻¹) Qᵀ`. -/
noncomputable def dampedInv {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (γ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Qᵀ

/-! ### Theorem 1: Empirical K-FAC Kronecker-Expectation Error & Van Loan–Pitsianis Isometry -/

/-- Theorem 1 (`O42`): Exact independence vanishing of K-FAC error under product distributions,
exact trace-covariance law `tr(F - K) = Cov_p(‖a‖², ‖g‖²)`, Van Loan–Pitsianis rearrangement
Frobenius isometry, and optimal scalar-scaling Pythagorean drop. -/
theorem kfac_kronecker_expectation_error_and_nkp :
    -- (a) Exact independence vanishing for product distributions
    (∀ {S₁ S₂ m n : ℕ} (pA : Fin S₁ → ℝ) (pG : Fin S₂ → ℝ)
      (a : Fin S₁ → Fin m → ℝ) (g : Fin S₂ → Fin n → ℝ),
      ∑ s₁ : Fin S₁, pA s₁ = 1 → ∑ s₂ : Fin S₂, pG s₂ = 1 →
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • (outer (a s₁) ⊗ₖ outer (g s₂))) =
        (∑ s₁ : Fin S₁, pA s₁ • outer (a s₁)) ⊗ₖ (∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (a s₁)) =
        ∑ s₁ : Fin S₁, pA s₁ • outer (a s₁) ∧
      (∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, (pA s₁ * pG s₂) • outer (g s₂)) =
        ∑ s₂ : Fin S₂, pG s₂ • outer (g s₂)) ∧
    -- (b) Exact trace-covariance law tr(F - K) = Cov_p(‖a‖², ‖g‖²)
    (∀ {S m n : ℕ} (p : Fin S → ℝ) (a : Fin S → Fin m → ℝ) (g : Fin S → Fin n → ℝ),
      (kfacEmp p a g - kfacFact p a g).trace =
        (∑ s : Fin S, p s * (dotProduct (a s) (a s) * dotProduct (g s) (g s))) -
        (∑ s : Fin S, p s * dotProduct (a s) (a s)) *
          (∑ s : Fin S, p s * dotProduct (g s) (g s))) ∧
    -- (c) Van Loan–Pitsianis rearrangement Frobenius isometry
    (∀ {m n : ℕ} (M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
      (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
      frobSqP (M - A ⊗ₖ B) =
        frobSqP (rearrange M - Matrix.of fun (p : Fin m × Fin m) (q : Fin n × Fin n) => A p.1 p.2 * B q.1 q.2)) ∧
    -- (d) Optimal scalar scaling Pythagorean drop
    (∀ {α β : Type*} [Fintype α] [Fintype β] (F K : Matrix α β ℝ),
      0 < frobSqP K →
      let cStar := frobInnerP F K / frobSqP K
      ∀ c : ℝ,
        frobSqP (F - c • K) = frobSqP (F - cStar • K) + (c - cStar) ^ 2 * frobSqP K ∧
        frobSqP (F - cStar • K) ≤ frobSqP (F - c • K)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Independence vanishing
  · intro S₁ S₂ m n pA pG a g hsumA hsumG
    refine ⟨?_, ?_, ?_⟩
    · ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      calc ∑ s₁ : Fin S₁, ∑ s₂ : Fin S₂, pA s₁ * pG s₂ * (outer (a s₁) i₁ i₂ * outer (g s₂) j₁ j₂)
          = ∑ s₁ : Fin S₁, (pA s₁ * outer (a s₁) i₁ i₂) *
              (∑ s₂ : Fin S₂, pG s₂ * outer (g s₂) j₁ j₂) :=
            Finset.sum_congr rfl fun s₁ _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ _ => by ring
        _ = (∑ s₁ : Fin S₁, pA s₁ * outer (a s₁) i₁ i₂) *
              (∑ s₂ : Fin S₂, pG s₂ * outer (g s₂) j₁ j₂) := by rw [← Finset.sum_mul]
    · ext i₁ i₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s₁ _ => ?_
      calc ∑ s₂ : Fin S₂, pA s₁ * pG s₂ * outer (a s₁) i₁ i₂
          = (∑ s₂ : Fin S₂, pG s₂) * (pA s₁ * outer (a s₁) i₁ i₂) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s₂ _ => by ring
        _ = pA s₁ * outer (a s₁) i₁ i₂ := by rw [hsumG, one_mul]
    · ext j₁ j₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s₂ _ => ?_
      calc ∑ s₁ : Fin S₁, pA s₁ * pG s₂ * outer (g s₂) j₁ j₂
          = (∑ s₁ : Fin S₁, pA s₁) * (pG s₂ * outer (g s₂) j₁ j₂) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s₁ _ => by ring
        _ = pG s₂ * outer (g s₂) j₁ j₂ := by rw [hsumA, one_mul]
  -- (b) Trace covariance law
  · intro S m n p a g
    have htr_outer : ∀ {k : ℕ} (v : Fin k → ℝ), (outer v).trace = dotProduct v v := by
      intro k v; simp [Matrix.trace, outer, dotProduct]
    have htr_kron : ∀ (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
        (A ⊗ₖ B).trace = A.trace * B.trace := by
      intro A B
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
    have htr_sum : ∀ {k : ℕ} (f : Fin S → Matrix (Fin k) (Fin k) ℝ),
        (∑ s : Fin S, f s).trace = ∑ s : Fin S, (f s).trace := by
      intro k f; simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]; exact Finset.sum_comm
    rw [Matrix.trace_sub]
    unfold kfacEmp kfacFact
    rw [show (∑ s : Fin S, p s • (outer (a s) ⊗ₖ outer (g s))).trace =
          ∑ s : Fin S, p s * (dotProduct (a s) (a s) * dotProduct (g s) (g s)) by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact (htr_kron (outer (a s)) (outer (g s))).trans (by rw [htr_outer, htr_outer])]
    rw [htr_kron]
    have hA : (∑ s : Fin S, p s • outer (a s)).trace = ∑ s : Fin S, p s * dotProduct (a s) (a s) := by
      rw [htr_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, htr_outer]
    have hG : (∑ s : Fin S, p s • outer (g s)).trace = ∑ s : Fin S, p s * dotProduct (g s) (g s) := by
      rw [htr_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul, htr_outer]
    rw [hA, hG]
  -- (c) Van Loan–Pitsianis rearrangement isometry
  · intro m n M A B
    unfold frobSqP rearrange
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Fintype.sum_prod_type]
    calc ∑ i₁ : Fin m, ∑ j₁ : Fin n, ∑ i₂ : Fin m, ∑ j₂ : Fin n,
          (M (i₁, j₁) (i₂, j₂) - A i₁ i₂ * B j₁ j₂) ^ 2
        = ∑ i₁ : Fin m, ∑ i₂ : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
            (M (i₁, j₁) (i₂, j₂) - A i₁ i₂ * B j₁ j₂) ^ 2 :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
  -- (d) Optimal scalar scaling Pythagorean drop
  · intro α β _ _ F K hKpos
    dsimp only
    set cStar : ℝ := frobInnerP F K / frobSqP K
    intro c
    have hpyth : frobSqP (F - c • K) =
        frobSqP (F - cStar • K) + (c - cStar) ^ 2 * frobSqP K := by
      have horth : frobInnerP (F - cStar • K) K = 0 := by
        unfold frobInnerP
        calc ∑ i : α, ∑ j : β, (F i j - cStar * K i j) * K i j
            = ∑ i : α, ∑ j : β, (F i j * K i j - cStar * K i j ^ 2) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = frobInnerP F K - cStar * frobSqP K := by
              unfold frobInnerP frobSqP
              simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 0 := by dsimp [cStar]; field_simp [hKpos.ne']; ring
      unfold frobSqP
      have hexp : ∑ i : α, ∑ j : β, (F i j - c * K i j) ^ 2 =
          ∑ i : α, ∑ j : β, ((F i j - cStar * K i j) ^ 2 -
            2 * (c - cStar) * ((F i j - cStar * K i j) * K i j) +
            (c - cStar) ^ 2 * K i j ^ 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      calc ∑ i : α, ∑ j : β, (F - c • K) i j ^ 2
          = ∑ i : α, ∑ j : β, (F i j - c * K i j) ^ 2 := rfl
        _ = _ := hexp
        _ = frobSqP (F - cStar • K) - 2 * (c - cStar) * frobInnerP (F - cStar • K) K +
              (c - cStar) ^ 2 * frobSqP K := by
            unfold frobSqP frobInnerP
            simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            rfl
        _ = frobSqP (F - cStar • K) + (c - cStar) ^ 2 * frobSqP K := by rw [horth]; ring
    exact ⟨hpyth, by rw [hpyth]; nlinarith [sq_nonneg (c - cStar)]⟩

/-! ### Theorem 2: Newton Quadratic Convergence & Levenberg–Marquardt Damping -/

/-- Exact 1D Hessian-Lipschitz Newton Taylor remainder (MVT proof, zero integrals). -/
lemma newton_taylor_remainder_1d {f' f'' : ℝ → ℝ} {M xStar : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hlip : ∀ t s : ℝ, |f'' t - f'' s| ≤ M * |t - s|)
    (hroot : f' xStar = 0) :
    ∀ x : ℝ, |f' x - f'' x * (x - xStar)| ≤ (M / 2) * (x - xStar) ^ 2 := by
  intro x
  have hM_nn : 0 ≤ M := by
    have := hlip 1 0; norm_num at this; exact le_trans (abs_nonneg _) this
  have hcore : ∀ (a b : ℝ), a ≤ b → f' a = 0 →
      |f' b - f'' b * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
    intro a b hab hfa
    let φ₁ : ℝ → ℝ := fun t => f' t + f'' b * (b - t) + (M / 2) * (b - t) ^ 2
    let φ₂ : ℝ → ℝ := fun t => f' t + f'' b * (b - t) - (M / 2) * (b - t) ^ 2
    have hφ₁ : ∀ t : ℝ, HasDerivAt φ₁ (f'' t - f'' b - M * (b - t)) t := fun t => by
      have h1 : HasDerivAt (fun u => f'' b * (b - u)) (-(f'' b)) t := by
        simpa using ((hasDerivAt_id t).const_sub b).const_mul (f'' b)
      have h2 : HasDerivAt (fun u => (M / 2) * (b - u) ^ 2) (-M * (b - t)) t := by
        have hb := ((hasDerivAt_id t).const_sub b).pow 2
        convert hb.const_mul (M / 2) using 1; dsimp only [id]; ring
      convert ((hderiv t).add h1).add h2 using 1; ring
    have hφ₂ : ∀ t : ℝ, HasDerivAt φ₂ (f'' t - f'' b + M * (b - t)) t := fun t => by
      have h1 : HasDerivAt (fun u => f'' b * (b - u)) (-(f'' b)) t := by
        simpa using ((hasDerivAt_id t).const_sub b).const_mul (f'' b)
      have h2 : HasDerivAt (fun u => (M / 2) * (b - u) ^ 2) (-M * (b - t)) t := by
        have hb := ((hasDerivAt_id t).const_sub b).pow 2
        convert hb.const_mul (M / 2) using 1; dsimp only [id]; ring
      convert ((hderiv t).add h1).sub h2 using 1; ring
    have hanti : AntitoneOn φ₁ (Set.Icc a b) :=
      antitoneOn_of_deriv_nonpos (convex_Icc a b)
        (continuous_iff_continuousAt.mpr fun t => (hφ₁ t).continuousAt).continuousOn
        (fun t _ => (hφ₁ t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          rw [(hφ₁ t).deriv]
          have hb := (abs_le.mp (hlip t b)).2
          rw [abs_of_nonpos (by linarith [htI.2])] at hb
          linarith)
    have hmono : MonotoneOn φ₂ (Set.Icc a b) :=
      monotoneOn_of_deriv_nonneg (convex_Icc a b)
        (continuous_iff_continuousAt.mpr fun t => (hφ₂ t).continuousAt).continuousOn
        (fun t _ => (hφ₂ t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
          rw [(hφ₂ t).deriv]
          have hb := (abs_le.mp (hlip t b)).1
          rw [abs_of_nonpos (by linarith [htI.2])] at hb
          linarith)
    have h1 := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    have h2 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    dsimp [φ₁, φ₂] at h1 h2
    rw [hfa] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  rcases le_total xStar x with hle | hge
  · exact hcore xStar x hle hroot
  · have hneg_d : ∀ t : ℝ, HasDerivAt (fun u => -f' (-u)) (f'' (-t)) t := fun t => by
      have hc := (hderiv (-t)).comp t (hasDerivAt_id t).neg
      convert hc.neg using 1; ring
    have hneg_lip : ∀ t s : ℝ, |f'' (-t) - f'' (-s)| ≤ M * |t - s| := fun t s => by
      have := hlip (-t) (-s)
      have heq : |-t - -s| = |t - s| := by rw [← abs_neg]; congr 1; ring
      rwa [heq] at this
    have hneg_core : ∀ (a b : ℝ), a ≤ b → (-f' (-a)) = 0 →
        |(-f' (-b)) - f'' (-b) * (b - a)| ≤ (M / 2) * (b - a) ^ 2 := by
      intro a b hab hfa
      let ψ₁ : ℝ → ℝ := fun t => -f' (-t) + f'' (-b) * (b - t) + (M / 2) * (b - t) ^ 2
      let ψ₂ : ℝ → ℝ := fun t => -f' (-t) + f'' (-b) * (b - t) - (M / 2) * (b - t) ^ 2
      have hψ₁ : ∀ t : ℝ, HasDerivAt ψ₁ (f'' (-t) - f'' (-b) - M * (b - t)) t := fun t => by
        have h1 : HasDerivAt (fun u => f'' (-b) * (b - u)) (-(f'' (-b))) t := by
          simpa using ((hasDerivAt_id t).const_sub b).const_mul (f'' (-b))
        have h2 : HasDerivAt (fun u => (M / 2) * (b - u) ^ 2) (-M * (b - t)) t := by
          have hb := ((hasDerivAt_id t).const_sub b).pow 2
          convert hb.const_mul (M / 2) using 1; dsimp only [id]; ring
        convert ((hneg_d t).add h1).add h2 using 1; ring
      have hψ₂ : ∀ t : ℝ, HasDerivAt ψ₂ (f'' (-t) - f'' (-b) + M * (b - t)) t := fun t => by
        have h1 : HasDerivAt (fun u => f'' (-b) * (b - u)) (-(f'' (-b))) t := by
          simpa using ((hasDerivAt_id t).const_sub b).const_mul (f'' (-b))
        have h2 : HasDerivAt (fun u => (M / 2) * (b - u) ^ 2) (-M * (b - t)) t := by
          have hb := ((hasDerivAt_id t).const_sub b).pow 2
          convert hb.const_mul (M / 2) using 1; dsimp only [id]; ring
        convert ((hneg_d t).add h1).sub h2 using 1; ring
      have hanti : AntitoneOn ψ₁ (Set.Icc a b) :=
        antitoneOn_of_deriv_nonpos (convex_Icc a b)
          (continuous_iff_continuousAt.mpr fun t => (hψ₁ t).continuousAt).continuousOn
          (fun t _ => (hψ₁ t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
            rw [(hψ₁ t).deriv]
            have hb := (abs_le.mp (hneg_lip t b)).2
            rw [abs_of_nonpos (by linarith [htI.2])] at hb
            linarith)
      have hmono : MonotoneOn ψ₂ (Set.Icc a b) :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (continuous_iff_continuousAt.mpr fun t => (hψ₂ t).continuousAt).continuousOn
          (fun t _ => (hψ₂ t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using ht)
            rw [(hψ₂ t).deriv]
            have hb := (abs_le.mp (hneg_lip t b)).1
            rw [abs_of_nonpos (by linarith [htI.2])] at hb
            linarith)
      have h1 := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      have h2 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      dsimp [ψ₁, ψ₂] at h1 h2
      rw [hfa] at h1 h2
      rw [abs_le]
      constructor <;> linarith
    have hc := hneg_core (-xStar) (-x) (by linarith) (by simp [hroot])
    simp only [neg_neg] at hc
    have habs_eq : |-f' x - f'' x * (-x + xStar)| = |f' x - f'' x * (x - xStar)| := by
      rw [← abs_neg]; congr 1; ring
    have hsq_eq : (-x + xStar) ^ 2 = (x - xStar) ^ 2 := by ring
    rwa [habs_eq, hsq_eq] at hc

/-- Theorem 2 (`O42`): Affine-invariant Newton decrement & exact quadratic optimality,
1D Hessian-Lipschitz remainder + arbitrary normed-space Newton quadratic & doubly-exponential
convergence, and Levenberg–Marquardt / K-FAC damping `(H + γ I)⁻¹ g` interpolator. -/
theorem newton_quadratic_convergence_and_damping_interpolator :
    -- (a) Affine-invariant Newton decrement & quadratic optimality
    (∀ {n : ℕ} (J Jinv H Hinv : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ),
      J * Jinv = 1 → Hᵀ = H → H * Hinv = 1 →
      (∀ w : Fin n → ℝ, 0 ≤ dotProduct w (H *ᵥ w)) →
      let gη := Jᵀ *ᵥ g
      let Hηinv := Jinv * Hinv * Jinvᵀ
      dotProduct gη (Hηinv *ᵥ gη) = dotProduct g (Hinv *ᵥ g) ∧
      Real.sqrt (dotProduct gη (Hηinv *ᵥ gη)) = Real.sqrt (dotProduct g (Hinv *ᵥ g)) ∧
      (∀ v : Fin n → ℝ,
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v) =
          -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) +
          (1 / 2 : ℝ) * dotProduct (v + Hinv *ᵥ g) (H *ᵥ (v + Hinv *ᵥ g)) ∧
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) ≤
          dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v)) ∧
      dotProduct g (-(Hinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Hinv *ᵥ g)) (H *ᵥ (-(Hinv *ᵥ g))) =
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g)) ∧
    -- (b) Normed-space Hessian-Lipschitz Newton quadratic & doubly-exponential convergence
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (x g step : ℕ → E) (H Hinv : ℕ → E →ₗ[ℝ] E) (xStar : E) {μ M : ℝ},
      0 < μ → 0 < M →
      (∀ k : ℕ, x (k + 1) = x k - step k) →
      (∀ k : ℕ, step k = Hinv k (g k)) →
      (∀ k : ℕ, ∀ v : E, Hinv k (H k v) = v) →
      (∀ k : ℕ, ∀ v : E, ‖Hinv k v‖ ≤ μ⁻¹ * ‖v‖) →
      (∀ k : ℕ, ‖g k - H k (x k - xStar)‖ ≤ (M / 2) * ‖x k - xStar‖ ^ 2) →
      let q := (M / (2 * μ)) * ‖x 0 - xStar‖
      (∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (M / (2 * μ)) * ‖x k - xStar‖ ^ 2) ∧
      (∀ k : ℕ, ‖x k - xStar‖ ≤ (2 * μ / M) * q ^ (2 ^ k)) ∧
      (q < 1 → Tendsto (fun k => ‖x k - xStar‖) atTop (𝓝 0))) ∧
    -- (c) Levenberg–Marquardt / K-FAC damping interpolator (H + γ I)⁻¹ g
    (∀ {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) (γ : ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → (∀ i : Fin n, 0 < lam i) → 0 < γ →
      let H := Q * Matrix.diagonal lam * Qᵀ
      let Dinv := dampedInv Q lam γ
      (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Dinv = 1 ∧
      Dinv * (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 ∧
      (∀ (g v : Fin n → ℝ),
        dotProduct g (-(Dinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) ≤
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v ((H + γ • 1) *ᵥ v)) ∧
      (∀ (lamMin : ℝ), 0 < lamMin → (∀ i : Fin n, lamMin ≤ lam i) → ∀ (dx : Fin n → ℝ),
        let dx1 := dx - Dinv *ᵥ (H *ᵥ dx)
        dotProduct dx1 dx1 ≤ (γ / (lamMin + γ)) ^ 2 * dotProduct dx dx) ∧
      (∀ (γ₂ : ℝ), γ < γ₂ → ∀ (g : Fin n → ℝ), g ≠ 0 →
        dotProduct (dampedInv Q lam γ₂ *ᵥ g) (dampedInv Q lam γ₂ *ᵥ g) <
        dotProduct (Dinv *ᵥ g) (Dinv *ᵥ g))) := by
  refine ⟨?_, ?_, ?_⟩
  -- (a) Affine-invariant Newton decrement & quadratic optimality
  · intro n J Jinv H Hinv g hJJinv hHsym hHHinv hHpsd gη Hηinv
    have hdec : dotProduct gη (Hηinv *ᵥ gη) = dotProduct g (Hinv *ᵥ g) := by
      dsimp [gη, Hηinv]
      have h1 : Jinvᵀ *ᵥ (Jᵀ *ᵥ g) = g := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hJJinv, Matrix.transpose_one, Matrix.one_mulVec]
      calc dotProduct (Jᵀ *ᵥ g) ((Jinv * Hinv * Jinvᵀ) *ᵥ (Jᵀ *ᵥ g))
          = dotProduct (Jᵀ *ᵥ g) (Jinv *ᵥ (Hinv *ᵥ (Jinvᵀ *ᵥ (Jᵀ *ᵥ g)))) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Jᵀ *ᵥ g) (Jinv *ᵥ (Hinv *ᵥ g)) := by rw [h1]
        _ = dotProduct ((Jᵀ *ᵥ g) ᵥ* Jinv) (Hinv *ᵥ g) := by rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (Jinvᵀ *ᵥ (Jᵀ *ᵥ g)) (Hinv *ᵥ g) := by
              rw [show (Jᵀ *ᵥ g) ᵥ* Jinv = Jinvᵀ *ᵥ (Jᵀ *ᵥ g) by
                rw [Matrix.mulVec_transpose]]
        _ = dotProduct g (Hinv *ᵥ g) := by rw [h1]
    have hquad : ∀ v : Fin n → ℝ,
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v (H *ᵥ v) =
          -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) +
          (1 / 2 : ℝ) * dotProduct (v + Hinv *ᵥ g) (H *ᵥ (v + Hinv *ᵥ g)) := by
      intro v
      have hsym_dot : ∀ x y : Fin n → ℝ, dotProduct x (H *ᵥ y) = dotProduct y (H *ᵥ x) := by
        intro x y
        calc dotProduct x (H *ᵥ y)
            = dotProduct (x ᵥ* H) y := Matrix.dotProduct_mulVec x H y
          _ = dotProduct (Hᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
          _ = dotProduct (H *ᵥ x) y := by rw [hHsym]
          _ = dotProduct y (H *ᵥ x) := dotProduct_comm _ _
      have hH_inv_g : H *ᵥ (Hinv *ᵥ g) = g := by
        rw [Matrix.mulVec_mulVec, hHHinv, Matrix.one_mulVec]
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hH_inv_g, hsym_dot (Hinv *ᵥ g) v, dotProduct_comm (Hinv *ᵥ g) g,
        dotProduct_comm v (H *ᵥ (Hinv *ᵥ g)), hH_inv_g, dotProduct_comm v g]
      ring
    have hmin_at : dotProduct g (-(Hinv *ᵥ g)) +
        (1 / 2 : ℝ) * dotProduct (-(Hinv *ᵥ g)) (H *ᵥ (-(Hinv *ᵥ g))) =
        -(1 / 2 : ℝ) * dotProduct g (Hinv *ᵥ g) := by
      rw [hquad (-(Hinv *ᵥ g))]; simp
    exact ⟨hdec, congr_arg Real.sqrt hdec,
      fun v => ⟨hquad v, by linarith [hHpsd (v + Hinv *ᵥ g), hquad v]⟩, hmin_at⟩
  -- (b) Normed-space Newton quadratic & doubly-exponential convergence
  · intro E _ _ x g step H Hinv xStar μ M hμ hM hupd hstep hleft hbound htaylor q
    have hquad_step : ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ (M / (2 * μ)) * ‖x k - xStar‖ ^ 2 := by
      intro k
      have hdiff : x (k + 1) - xStar = Hinv k (H k (x k - xStar) - g k) := by
        rw [hupd k, hstep k, map_sub, hleft k]
        abel
      rw [hdiff]
      calc ‖Hinv k (H k (x k - xStar) - g k)‖
          ≤ μ⁻¹ * ‖H k (x k - xStar) - g k‖ := hbound k _
        _ = μ⁻¹ * ‖g k - H k (x k - xStar)‖ := by rw [norm_sub_rev]
        _ ≤ μ⁻¹ * ((M / 2) * ‖x k - xStar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (htaylor k) (inv_nonneg.mpr hμ.le)
        _ = (M / (2 * μ)) * ‖x k - xStar‖ ^ 2 := by field_simp [hμ.ne']
    have hdoub : ∀ k : ℕ, ‖x k - xStar‖ ≤ (2 * μ / M) * q ^ (2 ^ k) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, pow_one]
        dsimp [q]; field_simp [hμ.ne', hM.ne']; exact le_rfl
      | succ n ih =>
        have hstep_le : ‖x (n + 1) - xStar‖ ≤ (M / (2 * μ)) * ((2 * μ / M) * q ^ (2 ^ n)) ^ 2 :=
          le_trans (hquad_step n) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) ih 2) (by positivity))
        have halg : (M / (2 * μ)) * ((2 * μ / M) * q ^ (2 ^ n)) ^ 2 =
            (2 * μ / M) * q ^ (2 ^ (n + 1)) := by
          rw [mul_pow, ← pow_mul, show 2 ^ n * 2 = 2 ^ (n + 1) by rw [pow_succ]]
          field_simp [hμ.ne', hM.ne']
        linarith
    have htend : q < 1 → Tendsto (fun k => ‖x k - xStar‖) atTop (𝓝 0) := by
      intro hq1
      have hq_nn : 0 ≤ q := by dsimp [q]; positivity
      have hpow_le : ∀ k : ℕ, q ^ (2 ^ k) ≤ q ^ k := fun k =>
        pow_le_pow_of_le_one hq_nn hq1.le (Nat.le_of_lt (Nat.lt_two_pow_self))
      have hup : Tendsto (fun k : ℕ => (2 * μ / M) * q ^ k) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq1).const_mul (2 * μ / M)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun k => norm_nonneg _)
        (Eventually.of_forall fun k => le_trans (hdoub k)
          (mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)))
    exact ⟨hquad_step, hdoub, htend⟩
  -- (c) Levenberg–Marquardt / K-FAC damping interpolator
  · intro n Q lam γ hQtQ hQQt hlam hγ H Dinv
    have hdiag_eq : H + γ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        Q * Matrix.diagonal (fun i => lam i + γ) * Qᵀ := by
      dsimp [H]
      have h1 : γ • (1 : Matrix (Fin n) (Fin n) ℝ) = Q * Matrix.diagonal (fun _ => γ) * Qᵀ := by
        rw [show Matrix.diagonal (fun _ : Fin n => γ) = γ • (1 : Matrix (Fin n) (Fin n) ℝ) by
          ext i j; by_cases h : i = j <;> simp [h]]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQt]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.diagonal_add]
    have hne : ∀ i : Fin n, lam i + γ ≠ 0 := fun i => by linarith [hlam i]
    have hmul_r : (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) * Dinv = 1 := by
      rw [hdiag_eq]; dsimp only [Dinv, dampedInv]
      calc Q * Matrix.diagonal (fun i => lam i + γ) * Qᵀ *
            (Q * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Qᵀ)
          = Q * Matrix.diagonal (fun i => lam i + γ) * (Qᵀ * Q) *
              Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun i => lam i + γ) *
              Matrix.diagonal (fun i => (lam i + γ)⁻¹)) * Qᵀ := by
              rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; by_cases h : i = j
              · subst h; simp [mul_inv_cancel₀ (hne i)]
              · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        _ = 1 := by rw [Matrix.mul_one, hQQt]
    have hmul_l : Dinv * (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 := by
      rw [hdiag_eq]; dsimp only [Dinv, dampedInv]
      calc Q * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Qᵀ *
            (Q * Matrix.diagonal (fun i => lam i + γ) * Qᵀ)
          = Q * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * (Qᵀ * Q) *
              Matrix.diagonal (fun i => lam i + γ) * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = Q * (Matrix.diagonal (fun i => (lam i + γ)⁻¹) *
              Matrix.diagonal (fun i => lam i + γ)) * Qᵀ := by
              rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * 1 * Qᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; by_cases h : i = j
              · subst h; simp [inv_mul_cancel₀ (hne i)]
              · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        _ = 1 := by rw [Matrix.mul_one, hQQt]
    have hQdot_pres : ∀ x : Fin n → ℝ, dotProduct (Qᵀ *ᵥ x) (Qᵀ *ᵥ x) = dotProduct x x := by
      intro x
      calc dotProduct (Qᵀ *ᵥ x) (Qᵀ *ᵥ x)
          = dotProduct (x ᵥ* Q) (Qᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct x (Q *ᵥ (Qᵀ *ᵥ x)) := by rw [← Matrix.dotProduct_mulVec]
        _ = dotProduct x x := by rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    have hopt : ∀ g v : Fin n → ℝ,
        dotProduct g (-(Dinv *ᵥ g)) + (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) ≤
        dotProduct g v + (1 / 2 : ℝ) * dotProduct v ((H + γ • 1) *ᵥ v) := by
      intro g v
      have hsym : (H + γ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = H + γ • 1 := by
        rw [hdiag_eq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc]
      have hpsd : ∀ w : Fin n → ℝ, 0 ≤ dotProduct w ((H + γ • 1) *ᵥ w) := by
        intro w
        rw [hdiag_eq]
        have heq : dotProduct w ((Q * Matrix.diagonal (fun i => lam i + γ) * Qᵀ) *ᵥ w) =
            ∑ i : Fin n, (lam i + γ) * (Qᵀ *ᵥ w) i ^ 2 := by
          calc dotProduct w ((Q * Matrix.diagonal (fun i => lam i + γ) * Qᵀ) *ᵥ w)
              = dotProduct w (Q *ᵥ (Matrix.diagonal (fun i => lam i + γ) *ᵥ (Qᵀ *ᵥ w))) := by
                  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = dotProduct (w ᵥ* Q) (Matrix.diagonal (fun i => lam i + γ) *ᵥ (Qᵀ *ᵥ w)) := by
                  rw [Matrix.dotProduct_mulVec]
            _ = dotProduct (Qᵀ *ᵥ w) (Matrix.diagonal (fun i => lam i + γ) *ᵥ (Qᵀ *ᵥ w)) := by
                  rw [Matrix.mulVec_transpose]
            _ = ∑ i : Fin n, (lam i + γ) * (Qᵀ *ᵥ w) i ^ 2 := by
                  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [heq]
        exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [hlam i]) (sq_nonneg _)
      have hsym_dot : ∀ x y : Fin n → ℝ,
          dotProduct x ((H + γ • 1) *ᵥ y) = dotProduct y ((H + γ • 1) *ᵥ x) := by
        intro x y
        calc dotProduct x ((H + γ • 1) *ᵥ y)
            = dotProduct (x ᵥ* (H + γ • 1)) y := Matrix.dotProduct_mulVec _ _ _
          _ = dotProduct ((H + γ • 1)ᵀ *ᵥ x) y := by rw [Matrix.mulVec_transpose]
          _ = dotProduct y ((H + γ • 1) *ᵥ x) := by rw [hsym, dotProduct_comm]
      have hinv_g : (H + γ • 1) *ᵥ (Dinv *ᵥ g) = g := by
        rw [Matrix.mulVec_mulVec, hmul_r, Matrix.one_mulVec]
      have hsq : dotProduct g v + (1 / 2 : ℝ) * dotProduct v ((H + γ • 1) *ᵥ v) =
          -(1 / 2 : ℝ) * dotProduct g (Dinv *ᵥ g) +
          (1 / 2 : ℝ) * dotProduct (v + Dinv *ᵥ g) ((H + γ • 1) *ᵥ (v + Dinv *ᵥ g)) := by
        rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
          hinv_g, hsym_dot (Dinv *ᵥ g) v, dotProduct_comm (Dinv *ᵥ g) g,
          dotProduct_comm v ((H + γ • 1) *ᵥ (Dinv *ᵥ g)), hinv_g, dotProduct_comm v g]
        ring
      have hsq0 : dotProduct g (-(Dinv *ᵥ g)) +
          (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) =
          -(1 / 2 : ℝ) * dotProduct g (Dinv *ᵥ g) := by
        have h0 : dotProduct g (-(Dinv *ᵥ g)) +
            (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g))) =
            -(1 / 2 : ℝ) * dotProduct g (Dinv *ᵥ g) +
            (1 / 2 : ℝ) * dotProduct (-(Dinv *ᵥ g) + Dinv *ᵥ g)
              ((H + γ • 1) *ᵥ (-(Dinv *ᵥ g) + Dinv *ᵥ g)) := by
          rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
            hinv_g, hsym_dot (Dinv *ᵥ g) (-(Dinv *ᵥ g)), dotProduct_comm (Dinv *ᵥ g) g,
            dotProduct_comm (-(Dinv *ᵥ g)) ((H + γ • 1) *ᵥ (Dinv *ᵥ g)), hinv_g,
            dotProduct_comm (-(Dinv *ᵥ g)) g]
          ring
        rw [h0]; simp
      linarith [hpsd (v + Dinv *ᵥ g)]
    have hcontract : ∀ lamMin : ℝ, 0 < lamMin → (∀ i : Fin n, lamMin ≤ lam i) → ∀ dx : Fin n → ℝ,
        dotProduct (dx - Dinv *ᵥ (H *ᵥ dx)) (dx - Dinv *ᵥ (H *ᵥ dx)) ≤
        (γ / (lamMin + γ)) ^ 2 * dotProduct dx dx := by
      intro lamMin hlm hge dx
      set z : Fin n → ℝ := Qᵀ *ᵥ dx
      have hdx1 : Qᵀ *ᵥ (dx - Dinv *ᵥ (H *ᵥ dx)) = fun i => (γ / (lam i + γ)) * z i := by
        rw [Matrix.mulVec_sub]
        have hstep : Qᵀ *ᵥ (Dinv *ᵥ (H *ᵥ dx)) = fun i => (lam i / (lam i + γ)) * z i := by
          have hmat : Qᵀ * Dinv * H =
              Matrix.diagonal (fun i => (lam i + γ)⁻¹ * lam i) * Qᵀ := by
            dsimp only [Dinv, dampedInv, H]
            calc Qᵀ * (Q * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Qᵀ) *
                  (Q * Matrix.diagonal lam * Qᵀ)
                = (Qᵀ * Q) * Matrix.diagonal (fun i => (lam i + γ)⁻¹) * (Qᵀ * Q) *
                    Matrix.diagonal lam * Qᵀ := by simp only [Matrix.mul_assoc]
              _ = Matrix.diagonal (fun i => (lam i + γ)⁻¹) * Matrix.diagonal lam * Qᵀ := by
                    rw [hQtQ, Matrix.one_mul, Matrix.mul_one]
              _ = Matrix.diagonal (fun i => (lam i + γ)⁻¹ * lam i) * Qᵀ := by
                    rw [Matrix.diagonal_mul_diagonal]
          calc Qᵀ *ᵥ (Dinv *ᵥ (H *ᵥ dx))
              = (Qᵀ * Dinv * H) *ᵥ dx := by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun i => (lam i + γ)⁻¹ * lam i) * Qᵀ) *ᵥ dx := by rw [hmat]
            _ = Matrix.diagonal (fun i => (lam i + γ)⁻¹ * lam i) *ᵥ z := by
                  dsimp [z]; rw [Matrix.mulVec_mulVec]
            _ = fun i => (lam i / (lam i + γ)) * z i := by
                  funext i; simp [Matrix.mulVec_diagonal, div_eq_inv_mul]
        rw [hstep]
        funext i
        have hi := hne i
        simp only [Pi.sub_apply, z]
        field_simp [hi]
        ring
      rw [← hQdot_pres (dx - Dinv *ᵥ (H *ᵥ dx)), hdx1, ← hQdot_pres dx]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hfrac : γ / (lam i + γ) ≤ γ / (lamMin + γ) :=
        div_le_div_of_nonneg_left hγ.le (by linarith) (by linarith [hge i])
      have hfrac_nn : 0 ≤ γ / (lam i + γ) := div_nonneg hγ.le (by linarith [hlam i])
      have hsq : (γ / (lam i + γ)) ^ 2 ≤ (γ / (lamMin + γ)) ^ 2 :=
        pow_le_pow_left₀ hfrac_nn hfrac 2
      have := mul_le_mul_of_nonneg_right hsq (sq_nonneg (z i))
      nlinarith
    have hmono : ∀ γ₂ : ℝ, γ < γ₂ → ∀ g : Fin n → ℝ, g ≠ 0 →
        dotProduct (dampedInv Q lam γ₂ *ᵥ g) (dampedInv Q lam γ₂ *ᵥ g) <
        dotProduct (Dinv *ᵥ g) (Dinv *ᵥ g) := by
      intro γ₂ hγ2 g hg
      set z : Fin n → ℝ := Qᵀ *ᵥ g
      have hz_ne : ∃ i : Fin n, z i ≠ 0 := by
        by_contra h
        push_neg at h
        have hz0 : z = 0 := funext h
        apply hg
        calc g = (Q * Qᵀ) *ᵥ g := by rw [hQQt, Matrix.one_mulVec]
          _ = Q *ᵥ z := by dsimp [z]; rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [hz0, Matrix.mulVec_zero]
      have hnorm_d : ∀ δ : ℝ,
          dotProduct (dampedInv Q lam δ *ᵥ g) (dampedInv Q lam δ *ᵥ g) =
          ∑ i : Fin n, (lam i + δ)⁻¹ ^ 2 * z i ^ 2 := by
        intro δ
        rw [← hQdot_pres (dampedInv Q lam δ *ᵥ g)]
        have hq : Qᵀ *ᵥ (dampedInv Q lam δ *ᵥ g) = fun i => (lam i + δ)⁻¹ * z i := by
          dsimp [dampedInv, z]
          rw [Matrix.mulVec_mulVec,
            show Qᵀ * (Q * Matrix.diagonal (fun i => (lam i + δ)⁻¹) * Qᵀ) =
              Matrix.diagonal (fun i => (lam i + δ)⁻¹) * Qᵀ by
              simp only [← Matrix.mul_assoc, hQtQ, Matrix.one_mul],
            ← Matrix.mulVec_mulVec]
          funext i; simp [Matrix.mulVec_diagonal]
        rw [hq]; simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnorm_d γ₂, hnorm_d γ]
      refine Finset.sum_lt_sum ?_ ?_
      · intro i _
        have h1 : (lam i + γ₂)⁻¹ ≤ (lam i + γ)⁻¹ :=
          inv_anti₀ (by linarith [hlam i]) (by linarith)
        have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (by linarith [hlam i])) h1 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      · obtain ⟨i₀, hi₀⟩ := hz_ne
        refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
        have h1 : (lam i₀ + γ₂)⁻¹ < (lam i₀ + γ)⁻¹ :=
          inv_strictAnti₀ (by linarith [hlam i₀]) (by linarith)
        have hsq : (lam i₀ + γ₂)⁻¹ ^ 2 < (lam i₀ + γ)⁻¹ ^ 2 :=
          pow_lt_pow_left₀ h1 (inv_nonneg.mpr (by linarith [hlam i₀])) (by norm_num)
        exact mul_lt_mul_of_pos_right hsq (sq_pos_of_ne_zero hi₀)
    exact ⟨hmul_r, hmul_l, hopt, hcontract, hmono⟩

/-! ### Theorem 3: `Shampoo`/`SOAP` Polar Equivalence vs. Axis-Aligned `Adam` Rank Collapse -/

/-- Exact `45°`-rotated rank-2 gradient `R(π/4) diag(10, 1) R(π/4)ᵀ = !![11/2, 9/2; 9/2, 11/2]`. -/
noncomputable def gradRot45 : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 2, 9 / 2; 9 / 2, 11 / 2]

/-- The `45°` rotation matrix `(1 / √2) • !![1, -1; 1, 1]`. -/
noncomputable def rot45 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![1, -1; 1, 1]

/-- Theorem 3 (`O42`): Exact Shampoo–Muon polar equivalence `L^{-1/4} G R^{-1/4} = U Vᵀ`,
exact SOAP eigenbasis Frobenius & scale invariance + diagonal-in-eigenbasis recovery of `U Vᵀ`,
and exact `45°`-rotated separation showing axis-aligned `signMat` rank collapse (`2 → 1`, `κ = ∞`)
vs. `Shampoo`/`SOAP` exact `I₂` equalization (`rank = 2`, `κ = 1`). -/
theorem shampoo_soap_polar_equivalence_and_adam_rank_collapse :
    -- (a) Exact Shampoo–Muon polar equivalence for arbitrary thin/full SVD (m, n, r)
    (∀ {m n r : ℕ} (U : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
      (σ : Fin r → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin r, 0 < σ i) →
      let G := U * Matrix.diagonal σ * Vᵀ
      let L := G * Gᵀ
      let R := Gᵀ * G
      let Linv4 := U * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Uᵀ
      let Rinv4 := V * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Vᵀ
      (Linv4 * Linv4) * (Linv4 * Linv4) * L = U * Uᵀ ∧
      (Rinv4 * Rinv4) * (Rinv4 * Rinv4) * R = V * Vᵀ ∧
      Linv4 * G * Rinv4 = U * Vᵀ) ∧
    -- (b) SOAP eigenbasis Frobenius invariance, positive-scale invariance & diagonal Muon recovery
    (∀ {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
      (G : Matrix (Fin m) (Fin n) ℝ),
      Uᵀ * U = 1 → U * Uᵀ = 1 → Vᵀ * V = 1 → V * Vᵀ = 1 →
      frobSqP (Uᵀ * G * V) = frobSqP G ∧
      (∀ c : ℝ, 0 < c → U * signMat (Uᵀ * (c • G) * V) * Vᵀ = U * signMat (Uᵀ * G * V) * Vᵀ)) ∧
    (∀ {d : ℕ} (U V : Matrix (Fin d) (Fin d) ℝ) (σ : Fin d → ℝ),
      Uᵀ * U = 1 → Vᵀ * V = 1 → (∀ i : Fin d, 0 < σ i) →
      U * signMat (Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V) * Vᵀ = U * Vᵀ) ∧
    -- (c) Exact 45°-rotated separation: signMat collapses rank 2 → 1 vs Shampoo/SOAP = I₂
    (rot45ᵀ * rot45 = 1 ∧ rot45 * rot45ᵀ = 1 ∧
      gradRot45 = rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ ∧
      gradRot45.det = 10 ∧ gradRot45.rank = 2 ∧
      signMat gradRot45 = !![1, 1; 1, 1] ∧
      (signMat gradRot45).det = 0 ∧ (signMat gradRot45).rank = 1 ∧
      signMat gradRot45 *ᵥ ![-1, (1 : ℝ)] = 0 ∧
      let Linv4 := rot45 * Matrix.diagonal (fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹) * rot45ᵀ
      Linv4 * gradRot45 * Linv4 = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- (a) Shampoo–Muon polar equivalence
  · intro m n r U V σ hUtU hVtV hσ G L R Linv4 Rinv4
    have hL_eq : L = U * Matrix.diagonal (fun i => σ i ^ 2) * Uᵀ := by
      dsimp only [L, G]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc U * Matrix.diagonal σ * Vᵀ * (V * (Matrix.diagonal σ * Uᵀ))
          = U * Matrix.diagonal σ * (Vᵀ * V) * Matrix.diagonal σ * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal σ * Matrix.diagonal σ) * Uᵀ := by
              rw [hVtV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => σ i ^ 2) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun i => σ i * σ i) = Matrix.diagonal (fun i => σ i ^ 2) :=
                congr_arg Matrix.diagonal (funext fun i => by ring)
              rw [hd]
    have hR_eq : R = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by
      dsimp only [R, G]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.diagonal_transpose]
      calc V * (Matrix.diagonal σ * Uᵀ) * (U * Matrix.diagonal σ * Vᵀ)
          = V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ := by
              rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun i => σ i * σ i) = Matrix.diagonal (fun i => σ i ^ 2) :=
                congr_arg Matrix.diagonal (funext fun i => by ring)
              rw [hd]
    have hfourth : ∀ {k : ℕ} (W : Matrix (Fin k) (Fin r) ℝ), Wᵀ * W = 1 →
        let Winv4 := W * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Wᵀ
        (Winv4 * Winv4) * (Winv4 * Winv4) * (W * Matrix.diagonal (fun i => σ i ^ 2) * Wᵀ) = W * Wᵀ := by
      intro k W hWtW Winv4
      have hsq : Winv4 * Winv4 = W * Matrix.diagonal (fun i => (σ i)⁻¹) * Wᵀ := by
        dsimp only [Winv4]
        calc W * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Wᵀ *
              (W * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Wᵀ)
            = W * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * (Wᵀ * W) *
                Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Wᵀ := by simp only [Matrix.mul_assoc]
          _ = W * (Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) *
                Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)) * Wᵀ := by
                rw [hWtW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = W * Matrix.diagonal (fun i => (σ i)⁻¹) * Wᵀ := by
                rw [Matrix.diagonal_mul_diagonal]
                have hd : Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹ * (Real.sqrt (σ i))⁻¹) =
                    Matrix.diagonal (fun i => (σ i)⁻¹) :=
                  congr_arg Matrix.diagonal (funext fun i => by
                    rw [← mul_inv, Real.mul_self_sqrt (hσ i).le])
                rw [hd]
      rw [hsq]
      calc W * Matrix.diagonal (fun i => (σ i)⁻¹) * Wᵀ *
            (W * Matrix.diagonal (fun i => (σ i)⁻¹) * Wᵀ) *
            (W * Matrix.diagonal (fun i => σ i ^ 2) * Wᵀ)
          = W * Matrix.diagonal (fun i => (σ i)⁻¹) * (Wᵀ * W) *
              Matrix.diagonal (fun i => (σ i)⁻¹) * (Wᵀ * W) *
              Matrix.diagonal (fun i => σ i ^ 2) * Wᵀ := by simp only [Matrix.mul_assoc]
        _ = W * (Matrix.diagonal (fun i => (σ i)⁻¹) *
              Matrix.diagonal (fun i => (σ i)⁻¹) *
              Matrix.diagonal (fun i => σ i ^ 2)) * Wᵀ := by
              rw [hWtW, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W * (1 : Matrix (Fin r) (Fin r) ℝ) * Wᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun i => (σ i)⁻¹ * (σ i)⁻¹ * σ i ^ 2) =
                  (1 : Matrix (Fin r) (Fin r) ℝ) := by
                ext i j; by_cases h : i = j
                · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
                  field_simp [(hσ i).ne']
                · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
              rw [hd]
        _ = W * Wᵀ := by rw [Matrix.mul_one]
    have hpolar : Linv4 * G * Rinv4 = U * Vᵀ := by
      dsimp only [Linv4, G, Rinv4]
      calc U * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Uᵀ *
            (U * Matrix.diagonal σ * Vᵀ) *
            (V * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Vᵀ)
          = U * Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * (Uᵀ * U) *
              Matrix.diagonal σ * (Vᵀ * V) *
              Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹) *
              Matrix.diagonal σ *
              Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹)) * Vᵀ := by
              rw [hUtU, hVtV, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (1 : Matrix (Fin r) (Fin r) ℝ) * Vᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun i => (Real.sqrt (σ i))⁻¹ * σ i * (Real.sqrt (σ i))⁻¹) =
                  (1 : Matrix (Fin r) (Fin r) ℝ) := by
                ext i j; by_cases h : i = j
                · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
                  have hs : 0 < Real.sqrt (σ i) := Real.sqrt_pos.mpr (hσ i)
                  have hsq : Real.sqrt (σ i) * Real.sqrt (σ i) = σ i := Real.mul_self_sqrt (hσ i).le
                  field_simp [hs.ne']; linarith
                · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
              rw [hd]
        _ = U * Vᵀ := by rw [Matrix.mul_one]
    exact ⟨hL_eq ▸ hfourth U hUtU, hR_eq ▸ hfourth V hVtV, hpolar⟩
  -- (b1) SOAP Frobenius invariance & positive-scale invariance
  · intro m n U V G hUtU hUUt hVtV hVVt
    have hfrob : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ), frobSqP M = (M * Mᵀ).trace := by
      intro a b M
      simp only [frobSqP, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨?_, ?_⟩
    · rw [hfrob, hfrob]
      calc (Uᵀ * G * V * (Uᵀ * G * V)ᵀ).trace
          = (Uᵀ * G * (V * Vᵀ) * Gᵀ * U).trace := by
              rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
              simp only [Matrix.mul_assoc]
        _ = ((Uᵀ * (G * Gᵀ)) * U).trace := by
              rw [hVVt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (U * (Uᵀ * (G * Gᵀ))).trace := Matrix.trace_mul_comm _ _
        _ = (G * Gᵀ).trace := by rw [← Matrix.mul_assoc, hUUt, Matrix.one_mul]
    · intro c hc
      have hsign_scale : ∀ M : Matrix (Fin m) (Fin n) ℝ, signMat (c • M) = signMat M := by
        intro M; ext i j
        simp only [signMat, Matrix.smul_apply, smul_eq_mul]
        by_cases hpos : 0 < M i j
        · rw [if_pos (mul_pos hc hpos), if_pos hpos]
        · rw [if_neg (fun h => hpos (pos_of_mul_pos_right h hc.le)), if_neg hpos]
          by_cases hneg : M i j < 0
          · rw [if_pos (mul_neg_of_pos_of_neg hc hneg), if_pos hneg]
          · rw [if_neg (fun h => hneg (by nlinarith)), if_neg hneg]
      rw [Matrix.mul_smul, Matrix.smul_mul, hsign_scale]
  -- (b2) Diagonal-in-eigenbasis SOAP recovers U Vᵀ
  · intro d U V σ hUtU hVtV hσ
    have hmid : Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V = Matrix.diagonal σ := by
      calc Uᵀ * (U * Matrix.diagonal σ * Vᵀ) * V
          = (Uᵀ * U) * Matrix.diagonal σ * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal σ := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
    have hsign_d : signMat (Matrix.diagonal σ) = 1 := by
      ext i j; by_cases h : i = j
      · subst h; simp [signMat, hσ i]
      · simp [signMat, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [hmid, hsign_d, Matrix.mul_one]
  -- (c) 45°-rotated separation
  · have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hhalf : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
      field_simp [h2_pos.ne']; linarith
    have hRtR : rot45ᵀ * rot45 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot45, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hhalf]
    have hRRt : rot45 * rot45ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot45, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hhalf]
    have hG_spec : gradRot45 = rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gradRot45, rot45, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;>
        nlinarith [hhalf]
    have hG_det : gradRot45.det = 10 := by
      simp [gradRot45, Matrix.det_fin_two]; norm_num
    have hG_rank : gradRot45.rank = 2 := by
      have hunit : IsUnit gradRot45.det := by rw [hG_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)
      have hsurj : Function.Surjective gradRot45.mulVecLin := by
        intro y; refine ⟨gradRot45⁻¹ *ᵥ y, ?_⟩
        change gradRot45 *ᵥ (gradRot45⁻¹ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
      unfold Matrix.rank
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    have hsign_eq : signMat gradRot45 = !![1, 1; 1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [signMat, gradRot45] <;> norm_num
    have hsign_det : (signMat gradRot45).det = 0 := by
      rw [hsign_eq]; simp [Matrix.det_fin_two]
    have hsign_rank : (signMat gradRot45).rank = 1 := by
      rw [hsign_eq]
      let A1 : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ => (1 : ℝ)
      let B1 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => (1 : ℝ)
      have hfac : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) = A1 * B1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A1, B1, Matrix.mul_apply]
      have hle : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
        rw [hfac]
        exact le_trans (Matrix.rank_mul_le_left A1 B1)
          (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width A1)
      have hge : 1 ≤ (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).rank := by
        unfold Matrix.rank
        have hne : LinearMap.range (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin ≠ ⊥ := by
          intro hbot
          have hmem : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin ![1, 0] ∈
              LinearMap.range (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin := ⟨![1, 0], rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have h0 := congr_fun hmem 0
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
        exact Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
      omega
    have hkill : signMat gradRot45 *ᵥ ![-1, (1 : ℝ)] = 0 := by
      rw [hsign_eq]; funext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hshampoo : (rot45 * Matrix.diagonal (fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹) * rot45ᵀ) *
        gradRot45 *
        (rot45 * Matrix.diagonal (fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹) * rot45ᵀ) = 1 := by
      set d : Fin 2 → ℝ := fun i => (Real.sqrt (![(10 : ℝ), 1] i))⁻¹
      rw [hG_spec]
      calc rot45 * Matrix.diagonal d * rot45ᵀ *
            (rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ) *
            (rot45 * Matrix.diagonal d * rot45ᵀ)
          = rot45 * Matrix.diagonal d * (rot45ᵀ * rot45) *
              Matrix.diagonal ![(10 : ℝ), 1] * (rot45ᵀ * rot45) *
              Matrix.diagonal d * rot45ᵀ := by simp only [Matrix.mul_assoc]
        _ = rot45 * (Matrix.diagonal d * Matrix.diagonal ![(10 : ℝ), 1] *
              Matrix.diagonal d) * rot45ᵀ := by
              rw [hRtR, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = rot45 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * rot45ᵀ := by
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              have hd : Matrix.diagonal (fun i => d i * ![(10 : ℝ), 1] i * d i) =
                  (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
                ext i j; fin_cases i <;> fin_cases j <;> simp [d]
                · have hs : Real.sqrt (10 : ℝ) * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
                  have hp : 0 < Real.sqrt (10 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
                  field_simp [hp.ne']; linarith
              rw [hd]
        _ = 1 := by rw [Matrix.mul_one, hRRt]
    have hsoap : rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1 := by
      rw [hG_spec]
      have hmid : rot45ᵀ * (rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ) * rot45 =
          Matrix.diagonal ![(10 : ℝ), 1] := by
        calc rot45ᵀ * (rot45 * Matrix.diagonal ![(10 : ℝ), 1] * rot45ᵀ) * rot45
            = (rot45ᵀ * rot45) * Matrix.diagonal ![(10 : ℝ), 1] * (rot45ᵀ * rot45) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal ![(10 : ℝ), 1] := by rw [hRtR, Matrix.one_mul, Matrix.mul_one]
      rw [hmid, show signMat (Matrix.diagonal ![(10 : ℝ), 1]) = 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [signMat] <;> norm_num,
        Matrix.mul_one, hRRt]
    have hIrank : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
      unfold Matrix.rank
      rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = LinearMap.id by ext v i; simp,
        LinearMap.range_id, finrank_top, Module.finrank_fin_fun]
    exact ⟨hRtR, hRRt, hG_spec, hG_det, hG_rank, hsign_eq, hsign_det, hsign_rank,
      hkill, hshampoo, hsoap, Matrix.det_one, hIrank⟩

/-! ### Theorem 4: Concrete Finite-Dimensional Witnesses -/

/-- Theorem 4 (`O42`): Concrete witnesses for zero-mean correlated K-FAC error (`9/4 > 0`),
nonlinear 1D Newton step (`1/4 → 1/40 ≤ 1/16`), damped quadratic monotonicity (`γ = 4` vs `1`),
and `45°`-rotated `Shampoo`/`SOAP` vs. `SignSGD` rank collapse. -/
theorem kfac_newton_soap_o42_witness :
    -- 1. Zero-mean correlated K-FAC witness: E[a] = 0, E[g] = 0, tr(F - K) = 9/4 > 0, ‖F - K‖_F² > 0
    (let p : Fin 4 → ℝ := fun _ => 1 / 4
     let a : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     let g : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
     (∑ s : Fin 4, p s = 1) ∧
     (∑ s : Fin 4, p s • a s = 0) ∧
     (∑ s : Fin 4, p s • g s = 0) ∧
     (kfacEmp p a g - kfacFact p a g).trace = 9 / 4 ∧
     0 < frobSqP (kfacEmp p a g - kfacFact p a g)) ∧
    -- 2. Nonlinear 1D Newton step on f'(x) = x + x²/2 at x₀ = 1/4
    ((let f' : ℝ → ℝ := fun x => x + x ^ 2 / 2
      let f'' : ℝ → ℝ := fun x => 1 + x
      let x1 : ℝ := (1 / 4 : ℝ) - f' (1 / 4) / f'' (1 / 4)
      (∀ t : ℝ, HasDerivAt f' (f'' t) t) ∧
      x1 = 1 / 40 ∧ |x1| ≤ 1 * (1 / 4 : ℝ) ^ 2)) ∧
    -- 3. Damped quadratic H = diag(10, 1), g = (1, 1): γ = 4 strictly shrinks step norm vs γ = 1
    (let Hinv1 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 1
     let Hinv4 := dampedInv (1 : Matrix (Fin 2) (Fin 2) ℝ) ![(10 : ℝ), 1] 4
     dotProduct (Hinv4 *ᵥ ![1, 1]) (Hinv4 *ᵥ ![1, 1]) <
     dotProduct (Hinv1 *ᵥ ![1, 1]) (Hinv1 *ᵥ ![1, 1])) ∧
    -- 4. 45°-rotated separation witness
    (gradRot45.rank = 2 ∧ (signMat gradRot45).rank = 1 ∧
      rot45 * signMat (rot45ᵀ * gradRot45 * rot45) * rot45ᵀ = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- 1. K-FAC correlated witness
  · dsimp only
    let p : Fin 4 → ℝ := fun _ => 1 / 4
    let a : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
    let g : Fin 4 → Fin 2 → ℝ := ![![2, 0], ![-2, 0], ![0, 1], ![0, -1]]
    refine ⟨by simp [p, Fin.sum_univ_four],
      by funext k; fin_cases k <;> simp [p, a, Fin.sum_univ_four],
      by funext k; fin_cases k <;> simp [p, g, Fin.sum_univ_four], ?_, ?_⟩
    · rw [kfac_kronecker_expectation_error_and_nkp.{0, 0}.2.1 p a g]
      simp [p, a, g, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    · have h00 : (kfacEmp p a g - kfacFact p a g) (0, 0) (0, 0) = 4 := by
        simp [kfacEmp, kfacFact, outer, p, a, g, Matrix.kroneckerMap_apply, Fin.sum_univ_four]
        norm_num
      unfold frobSqP
      have hge : ((kfacEmp p a g - kfacFact p a g) (0, 0) (0, 0)) ^ 2 ≤
          ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((kfacEmp p a g - kfacFact p a g) i j) ^ 2 := by
        calc ((kfacEmp p a g - kfacFact p a g) (0, 0) (0, 0)) ^ 2
            ≤ ∑ j : Fin 2 × Fin 2, ((kfacEmp p a g - kfacFact p a g) (0, 0) j) ^ 2 :=
              Finset.single_le_sum (f := fun j => ((kfacEmp p a g - kfacFact p a g) (0, 0) j) ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ (0, 0))
          _ ≤ ∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2, ((kfacEmp p a g - kfacFact p a g) i j) ^ 2 :=
              Finset.single_le_sum (f := fun i =>
                ∑ j : Fin 2 × Fin 2, ((kfacEmp p a g - kfacFact p a g) i j) ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ (0, 0))
      rw [h00] at hge
      linarith
  -- 2. Nonlinear 1D Newton witness
  · dsimp only
    refine ⟨fun t => ?_, by norm_num, by norm_num⟩
    have h1 := (hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 2)
    convert h1 using 1; dsimp only [id]; ring
  -- 3. Damped quadratic strict step-norm shrink
  · dsimp only [dampedInv]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mulVec_diagonal,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  -- 4. 45°-rotated separation witness
  · have h := shampoo_soap_polar_equivalence_and_adam_rank_collapse.2.2.2
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1⟩

end TheoryLab.NNSubRiemannian.O42
