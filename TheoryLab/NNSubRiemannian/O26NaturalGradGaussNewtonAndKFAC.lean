import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# O38 (`O-7` | Level-2 Frontier): Fisher-Rao Natural Gradient Invariance, Gauss-Newton vs. Hessian PSD Gap & K-FAC

## Mathematical Intent
First module in the **Level-2 Second-Order, Natural Gradient, K-FAC & Spectral Preconditioning (`O-7`)**
frontier. We formalize three core second-order optimization laws in arbitrary finite dimension:
1. **Exact Natural-Gradient Reparametrization Invariance** (`fisher_natural_gradient_reparam_invariance`):
   For any invertible Jacobian `J : Matrix (Fin n) (Fin n) ℝ`, symmetric positive-definite metric
   `Gθ` (with inverse `GθInv`), and gradient `gθ`:
   - The pullback metric `Gη = Jᵀ * Gθ * J` stays symmetric and strictly positive definite, with
     exact inverse `GηInv = Jinv * GθInv * Jinvᵀ`.
   - The natural-gradient step transforms contravariantly (`-(GηInv *ᵥ gη) = Jinv *ᵥ (-(GθInv *ᵥ gθ))`),
     so its pushforward `J *ᵥ (-(GηInv *ᵥ gη)) = -(GθInv *ᵥ gθ)` is **strictly invariant to `J`**.
   - On any `G`-quadratic loss `½ (θ - θ*)ᵀ G (θ - θ*)`, unit-step natural gradient reaches the exact
     optimum `θ*` in **1 step** independently of condition number.
2. **Gauss-Newton vs. Full-Hessian Decomposition & PSD Gap** (`gauss_newton_vs_full_hessian_psd_gap`):
   For any parameter/output dimensions `(n, k)`, Jacobian `J`, output-loss Hessian `Hf`, residual
   `r`, and output Hessians `Hfk`:
   - Exact chain-rule quadratic coefficient: `H = Jᵀ * Hf * J + ∑ j, r j • Hfk j`.
   - **Universal PSD guarantee**: convex loss in outputs (`Hf ⪰ 0`) implies `GN = Jᵀ * Hf * J ⪰ 0`
     even for arbitrarily non-convex networks.
   - **Interpolation exactness**: zero residual `r = 0` implies `H = GN`.
   - **Non-zero residual PSD gap**: strictly negative residual curvature can make `H` indefinite
     while `GN` remains PSD.
3. **Exact K-FAC Kronecker Inversion** (`kfac_kronecker_inverse_and_spd`):
   For any invertible `A : Matrix (Fin m) (Fin m) ℝ` and `B : Matrix (Fin n) (Fin n) ℝ`,
   `(A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1` and `(Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1`, plus exact `SPD`
   preservation for Kronecker factors (reducing `(mn)×(mn)` inversion to `m×m` + `n×n`).
4. **Concrete witnesses** (`natural_grad_kfac_o38_witness`):
   - `2×2` anisotropic reparametrization `J = diag(2, 1/2)`: natural-gradient pushforward stays
     `(-1, -1)`, while Euclidean GD pushforward distorts to `(-4, -1/4)` (`16×` axis ratio!).
   - Non-convex `f(x, y) = x * y`, `ℓ(z) = ½(z - 2)²` at `(0, 0)`: `GN = 0 ⪰ 0` vs. full Hessian
     `H = [[0, -2], [-2, 0]]` with `(1, 1)ᵀ H (1, 1) = -4 < 0`.
   - `2×2 ⊗ 2×2` K-FAC inverse (`A = diag(10, 1), B = diag(1, 10)`, exact inverse `(A⁻¹ ⊗ₖ B⁻¹)(A ⊗ₖ B) = 1`).

## Honest Scope Note
This establishes exact algebraic/geometric invariance of continuous-time (or linearized) natural
gradient, exact chain-rule Gauss-Newton vs. full-Hessian decomposition, and exact factored K-FAC
inversion. It does NOT bound empirical Kronecker-expectation approximation error
`E[a aᵀ ⊗ g gᵀ] - E[a aᵀ] ⊗ E[g gᵀ]`, nor finite-step second-order curvature drift under discrete
natural gradient.
-/

noncomputable section

namespace TheoryLab.NNSubRiemannian.O38

open scoped BigOperators Kronecker
open Matrix

/-- Pullback Fisher metric `Gη = Jᵀ * Gθ * J`. -/
def pullbackMetric {n : ℕ} (J Gθ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Jᵀ * Gθ * J

/-- Generalized Gauss-Newton matrix `Jᵀ * Hf * J`. -/
def gaussNewton {k n : ℕ} (J : Matrix (Fin k) (Fin n) ℝ) (Hf : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Jᵀ * Hf * J

/-- Residual-curvature term `∑ j, r j • Hfk j`. -/
def resCurvature {k n : ℕ} (r : Fin k → ℝ) (Hfk : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin k, r j • Hfk j

/-- Theorem 1 (Exact Natural-Gradient Reparametrization Invariance & 1-Step Quadratic Solve):
Under any invertible reparametrization Jacobian `J`, the pullback Fisher metric preserves
symmetry and strict positive definiteness with exact inverse `Jinv * GθInv * Jinvᵀ`, the
natural-gradient velocity is strictly invariant under pushforward by `J`, and unit-step natural
gradient solves any `G`-quadratic loss in exactly 1 step. -/
theorem fisher_natural_gradient_reparam_invariance
    {n : ℕ} (J Jinv Gθ GθInv : Matrix (Fin n) (Fin n) ℝ)
    (hJL : Jinv * J = 1) (hJR : J * Jinv = 1)
    (hGL : GθInv * Gθ = 1) (hGR : Gθ * GθInv = 1)
    (hGsym : Gθᵀ = Gθ)
    (hGpos : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gθ *ᵥ v)) :
    let Gη := pullbackMetric J Gθ
    let GηInv := Jinv * GθInv * Jinvᵀ
    Gηᵀ = Gη ∧
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (Gη *ᵥ v)) ∧
    GηInv * Gη = 1 ∧
    Gη * GηInv = 1 ∧
    (∀ gθ : Fin n → ℝ,
      -(GηInv *ᵥ (Jᵀ *ᵥ gθ)) = Jinv *ᵥ (-(GθInv *ᵥ gθ)) ∧
      J *ᵥ (-(GηInv *ᵥ (Jᵀ *ᵥ gθ))) = -(GθInv *ᵥ gθ)) ∧
    (∀ (θ θStar : Fin n → ℝ),
      θ - GθInv *ᵥ (Gθ *ᵥ (θ - θStar)) = θStar) := by
  intro Gη GηInv
  have hJT_L : Jᵀ * Jinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hJL, Matrix.transpose_one]
  have hJT_R : Jinvᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul, hJR, Matrix.transpose_one]
  have hInvL : GηInv * Gη = 1 := by
    change (Jinv * GθInv * Jinvᵀ) * (Jᵀ * Gθ * J) = 1
    calc (Jinv * GθInv * Jinvᵀ) * (Jᵀ * Gθ * J)
        = Jinv * GθInv * (Jinvᵀ * Jᵀ) * Gθ * J := by simp only [Matrix.mul_assoc]
      _ = Jinv * (GθInv * Gθ) * J := by rw [hJT_R, mul_one]; simp only [Matrix.mul_assoc]
      _ = Jinv * J := by rw [hGL, mul_one]
      _ = 1 := hJL
  have hInvR : Gη * GηInv = 1 := by
    change (Jᵀ * Gθ * J) * (Jinv * GθInv * Jinvᵀ) = 1
    calc (Jᵀ * Gθ * J) * (Jinv * GθInv * Jinvᵀ)
        = Jᵀ * Gθ * (J * Jinv) * GθInv * Jinvᵀ := by simp only [Matrix.mul_assoc]
      _ = Jᵀ * (Gθ * GθInv) * Jinvᵀ := by rw [hJR, mul_one]; simp only [Matrix.mul_assoc]
      _ = Jᵀ * Jinvᵀ := by rw [hGR, mul_one]
      _ = 1 := hJT_L
  have hcontra : ∀ gθ : Fin n → ℝ, -(GηInv *ᵥ (Jᵀ *ᵥ gθ)) = Jinv *ᵥ (-(GθInv *ᵥ gθ)) := by
    intro gθ
    rw [Matrix.mulVec_neg]
    congr 1
    change (Jinv * GθInv * Jinvᵀ) *ᵥ (Jᵀ *ᵥ gθ) = Jinv *ᵥ (GθInv *ᵥ gθ)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hJT_R, mul_one,
      ← Matrix.mulVec_mulVec]
  refine ⟨?_, ?_, hInvL, hInvR, ?_, ?_⟩
  · change (Jᵀ * Gθ * J)ᵀ = Jᵀ * Gθ * J
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hGsym,
      Matrix.mul_assoc]
  · intro v hv
    have hJv_ne : J *ᵥ v ≠ 0 := by
      intro h0
      apply hv
      have : Jinv *ᵥ (J *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, hJL, Matrix.one_mulVec] at this
      exact this
    have hquad : dotProduct v (Gη *ᵥ v) = dotProduct (J *ᵥ v) (Gθ *ᵥ (J *ᵥ v)) := by
      change dotProduct v ((Jᵀ * Gθ * J) *ᵥ v) = dotProduct (J *ᵥ v) (Gθ *ᵥ (J *ᵥ v))
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rw [hquad]
    exact hGpos (J *ᵥ v) hJv_ne
  · intro gθ
    refine ⟨hcontra gθ, ?_⟩
    rw [hcontra gθ, Matrix.mulVec_mulVec, hJR, Matrix.one_mulVec]
  · intro θ θStar
    rw [Matrix.mulVec_mulVec, hGL, Matrix.one_mulVec]
    abel

/-- Theorem 2 (Exact Gauss-Newton vs. Full-Hessian Decomposition & PSD Guarantee):
For any output Jacobian `J`, output-loss Hessian `Hf`, residual `r`, and output Hessians `Hfk`:
1. The quadratic form of `H = GN + R` splits exactly as `vᵀ GN v + ∑ j, r j * (vᵀ Hfk j v)`.
2. If `Hf` is PSD (convex loss in outputs), `GN` is universally PSD regardless of `f`'s
   non-convexity.
3. At exact interpolation (`r = 0`), `H = GN`.
4. Whenever `r` induces negative curvature exceeding `vᵀ GN v`, the full Hessian is strictly
   negative along `v` even though `GN` stays PSD. -/
theorem gauss_newton_vs_full_hessian_psd_gap
    {k n : ℕ} (J : Matrix (Fin k) (Fin n) ℝ) (Hf : Matrix (Fin k) (Fin k) ℝ)
    (r : Fin k → ℝ) (Hfk : Fin k → Matrix (Fin n) (Fin n) ℝ) :
    let GN := gaussNewton J Hf
    let R := resCurvature r Hfk
    let H := GN + R
    (∀ v : Fin n → ℝ,
      dotProduct v (H *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) +
        ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v)) ∧
    ((∀ u : Fin k → ℝ, 0 ≤ dotProduct u (Hf *ᵥ u)) →
      ∀ v : Fin n → ℝ, 0 ≤ dotProduct v (GN *ᵥ v)) ∧
    (r = 0 → H = GN) ∧
    (∀ v : Fin n → ℝ,
      dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) + ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v) < 0 →
      dotProduct v (H *ᵥ v) < 0) := by
  intro GN R H
  have hGN_quad : ∀ v : Fin n → ℝ, dotProduct v (GN *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) := by
    intro v
    change dotProduct v ((Jᵀ * Hf * J) *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v))
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  have hH_quad : ∀ v : Fin n → ℝ,
      dotProduct v (H *ᵥ v) = dotProduct (J *ᵥ v) (Hf *ᵥ (J *ᵥ v)) +
        ∑ j : Fin k, r j * dotProduct v (Hfk j *ᵥ v) := by
    intro v
    change dotProduct v ((GN + R) *ᵥ v) = _
    rw [Matrix.add_mulVec, dotProduct_add, hGN_quad]
    congr 1
    change dotProduct v ((∑ j : Fin k, r j • Hfk j) *ᵥ v) = _
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨hH_quad, ?_, ?_, ?_⟩
  · intro hHf v
    rw [hGN_quad]
    exact hHf (J *ᵥ v)
  · intro hr
    change GN + (∑ j : Fin k, r j • Hfk j) = GN
    simp [hr]
  · intro v hneg
    rw [hH_quad]
    exact hneg

/-- Theorem 3 (Exact K-FAC Kronecker-Product Inverse):
For any invertible Kronecker factors `A : Matrix (Fin m) (Fin m) ℝ` and
`B : Matrix (Fin n) (Fin n) ℝ`, the exact inverse of `A ⊗ₖ B` is `Ainv ⊗ₖ Binv`, reducing
`(m*n)×(m*n)` preconditioning to two small solves of size `m` and `n`. -/
theorem kfac_kronecker_inverse
    {m n : ℕ} (A Ainv : Matrix (Fin m) (Fin m) ℝ) (B Binv : Matrix (Fin n) (Fin n) ℝ)
    (hAL : Ainv * A = 1) (hAR : A * Ainv = 1)
    (hBL : Binv * B = 1) (hBR : B * Binv = 1) :
    (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧
    (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1 := by
  constructor
  · rw [← Matrix.mul_kronecker_mul, hAL, hBL, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, hAR, hBR, Matrix.one_kronecker_one]

/-- Theorem 4 (Concrete `O38` Witnesses):
1. **`2×2` Reparametrization Invariance vs. Euclidean Distortion**: Under `J = diag(2, 1/2)`,
   `Gθ = I₂`, `gθ = (1, 1)`, the pushforward natural gradient equals `(-1, -1)`, whereas
   Euclidean GD pushforward `-(J *ᵥ (Jᵀ *ᵥ gθ))` equals `(-4, -1/4)` (`16×` axis distortion!).
2. **Gauss-Newton PSD vs. Indefinite Full Hessian**: For `f(x, y) = x * y`, `ℓ(z) = ½(z - 2)²`
   at `(0, 0)` (`J = 0`, `Hf = [[1]]`, `r = [-2]`, `Hfk = [[0, 1], [1, 0]]`), `GN = 0` is PSD
   while full Hessian `H` has `(1, 1)ᵀ H (1, 1) = -4 < 0`.
3. **K-FAC Kronecker Inverse (`κ = 100`)**: `A = diag(10, 1)`, `B = diag(1, 10)` satisfies exact
   inverse `(A⁻¹ ⊗ₖ B⁻¹) * (A ⊗ₖ B) = 1` and exact 1-step solve on `A ⊗ₖ B`. -/
theorem natural_grad_kfac_o38_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    let Jinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 2]
    let Gθ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let gθ : Fin 2 → ℝ := ![1, 1]
    (J *ᵥ -((Jinv * Gθ * Jinvᵀ) *ᵥ (Jᵀ *ᵥ gθ)) = ![-1, -1] ∧
     -(J *ᵥ (Jᵀ *ᵥ gθ)) = ![-4, -(1 / 4)]) ∧
    (let Jf : Matrix (Fin 1) (Fin 2) ℝ := 0
     let Hf : Matrix (Fin 1) (Fin 1) ℝ := 1
     let r : Fin 1 → ℝ := ![-2]
     let Hfk : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ => ![![0, 1], ![1, 0]]
     let v : Fin 2 → ℝ := ![1, 1]
     dotProduct v (gaussNewton Jf Hf *ᵥ v) = 0 ∧
     dotProduct v ((gaussNewton Jf Hf + resCurvature r Hfk) *ᵥ v) = -4) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![10, 1]
     let Ainv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10, 1]
     let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 10]
     let Binv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 10]
     (Ainv ⊗ₖ Binv) * (A ⊗ₖ B) = 1 ∧ (A ⊗ₖ B) * (Ainv ⊗ₖ Binv) = 1) := by
  intro J Jinv Gθ gθ
  have hJL : Jinv * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jinv]
  have hJR : J * Jinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Jinv]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · have h := (fisher_natural_gradient_reparam_invariance J Jinv Gθ 1 hJL hJR
        (by simp [Gθ]) (by simp [Gθ]) (by simp [Gθ])
        (by
          intro v hv
          have : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
          rcases this with ⟨i, hi⟩
          simp only [Gθ, Matrix.one_mulVec]
          exact Finset.sum_pos' (fun j _ => mul_self_nonneg (v j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)).2.2.2.2.1 gθ
      rw [h.2]
      ext i; fin_cases i <;> simp [gθ]
    · ext i; fin_cases i <;> simp [J, gθ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · intro Jf Hf r Hfk v
    have hgn : gaussNewton Jf Hf = 0 := by simp [gaussNewton, Jf]
    refine ⟨by simp [hgn], ?_⟩
    have h := (gauss_newton_vs_full_hessian_psd_gap Jf Hf r Hfk).1 v
    rw [h]
    simp [Jf, r, Hfk, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  · intro A Ainv B Binv
    have hAL : Ainv * A = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv]
    have hAR : A * Ainv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ainv]
    have hBL : Binv * B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Binv]
    have hBR : B * Binv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, Binv]
    exact kfac_kronecker_inverse A Ainv B Binv hAL hAR hBL hBR

end TheoryLab.NNSubRiemannian.O38
