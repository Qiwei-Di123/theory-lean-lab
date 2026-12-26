import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Block
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium

/-!
# M06 (Cross-Pillar `M × D` | Fills `M-5` In-Context Learning & Compositional Hierarchy):
# Linear/Softmax Attention as Implicit In-Context GD & Exponential Compositional Depth Separation

1. **Stacked Linear Attention = Exact `k`-Step Preconditioned In-Context GD
   (`hasDerivAt_iclEmpiricalLoss_line`, `stacked_linear_attention_eq_k_step_precond_gd`,
   `softmax_attn_deriv_zero_eq_centered_icl_gd`)**:
   - On prompt tokens `z_i = (x_i, y_i)` (`i : Fin n`) and query `z_q = (x_q, 0)` in `Fin d ⊕ Unit`,
     define causal residual linear attention `linAttnStep Q K` with structured block matrices
     `W_Q = fromBlocks Q 0 0 0`, `W_K = fromBlocks K 0 0 0`, `W_V = fromBlocks 0 0 0 (-1)`
     (von Oswald et al. 2023).
   - Prove exact equality for ALL depths `k : ℕ`, ALL `n, d : ℕ`, and arbitrary `Q, K`:
     `k` stacked layers apply `k` exact steps of preconditioned GD on `iclEmpiricalLoss` with
     preconditioner `P = Qᵀ * K`, preserving all feature coordinates identically and outputting
     `-((iclPrecondGD (Qᵀ * K) x y)^[k] 0 ⬝ᵥ x_q)` at the query label slot.
   - Prove exact `HasDerivAt` gradient verification for `iclGrad` and the small-logit (`β → 0`)
     equivalence between softmax attention and centered 1-step linear in-context GD.

2. **Optimal Preconditioning Matrix Under Anisotropic Task Covariance
   (`icl_optimal_preconditioner_general`, `icl_anisotropic_gaussian_preconditioner`,
   `exists_kurtosis3_design_ensemble`)**:
   - General SPD risk minimization (Ahn et al. 2023 / Mahankali et al. 2024): for any symmetric PD
     `Σ, M` and cross-moment `C`, `iclRisk Σ Σ_w M C P = tr(Σ (P M Pᵀ - P C - Cᵀ Pᵀ + Σ_w))` is
     uniquely globally minimized at `P* = Cᵀ M⁻¹` via exact Pythagorean completion of the square.
   - Closed-form anisotropic Gaussian preconditioner for `Σ = diag λ`, `Σ_w = diag τ`, noise `σ²`:
     `p*_j(n) = n τ_j / ((n + 1) λ_j τ_j + ∑_k λ_k τ_k + σ²)`, converging to the exact Newton
     whitening matrix `Σ⁻¹` as `n → ∞` (plus explicit 3-point discrete kurtosis-3 Gauss-Hermite
     distribution proving non-vacuity of the Gaussian fourth-moment structure).

3. **Hierarchical / Compositional Depth Separation (`walshChi_orthonormal`,
   `linear_orthogonal_to_compositional_parity`, `kernel_rank_lower_bound_walsh`,
   `two_layer_relu_exact_parity`)**:
   - On the hypercube `{-1, +1}^d` (`Fin d → Bool`), Walsh-Fourier parity monomials
     `χ_S(x) = ∏_{i ∈ S} x_i` are strictly orthonormal under the uniform ensemble.
   - Any compositional parity `χ_S` (`S.card ≥ 2`) is strictly orthogonal to every affine function
     `c + wᵀ x` (exact MSE `1 + c² + ‖w‖² ≥ 1`).
   - Using `E07.real_symm_spectral` and Bessel's inequality, ANY fixed `r`-dimensional linear/kernel
     feature map `φ : {-1, +1}^d → ℝ^r` satisfies `∑_{S ∈ ℐ} E[(χ_S - W_S · φ)²] ≥ |ℐ| - r`,
     forcing exponential rank `r ≥ 2^{d-1}` to achieve average MSE `≤ 1/2` across all `2^d`
     parities (and `r ≥ (1 - ε) |ℐ|` for any family `ℐ`).
   - Contrast: a standard 2-layer ReLU MLP of width `|S| ≤ d` (`reluParityNet S`) represents EVERY
     parity `χ_S` with **exact zero error** on all `2^d` inputs!

4. **Concrete Witnesses (`iclAndHierarchy_m06_witnesses`)**:
   - Non-diagonal `2 × 2` 2-step linear attention = 2-step preconditioned GD witness (`w₂ = ![3/4, 7/4]`, output `-(5/2)`);
   - Anisotropic `Σ = diag(100, 1)` risk separation (`R_∞(Σ⁻¹) = 0` vs `∀ η, 980100/1000001 ≤ R_∞(η I)`);
   - `d = 6` exponential depth separation (`64` targets: any `r ≤ 31`-feature kernel suffers avg
     MSE `> 1/2`, while a depth-2 ReLU MLP of width `≤ 6` achieves exact `0` error everywhere).
-/

open scoped BigOperators Matrix
open Real Filter

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Stacked Linear Attention as Exact `k`-Step Preconditioned In-Context GD -/

/-- Embedded prompt token coordinate type: `d` feature dimensions plus `1` label slot. -/
abbrev TokDim (d : ℕ) := Fin d ⊕ Unit

/-- Embed `n` context pairs `(x_i, y_i)` and a query `(x_q, y_q)` into `(Fin n ⊕ Unit) → TokDim d → ℝ`. -/
def embedPrompt {d n : ℕ}
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) (yq : ℝ) :
    (Fin n ⊕ Unit) → TokDim d → ℝ
  | Sum.inl i, Sum.inl k => x i k
  | Sum.inl i, Sum.inr () => y i
  | Sum.inr (), Sum.inl k => xq k
  | Sum.inr (), Sum.inr () => yq

/-- Structured query projection `W_Q = [[Q, 0], [0, 0]]`. -/
def attnWQ {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (TokDim d) (TokDim d) ℝ :=
  Matrix.fromBlocks Q 0 0 0

/-- Structured key projection `W_K = [[K, 0], [0, 0]]`. -/
def attnWK {d : ℕ} (K : Matrix (Fin d) (Fin d) ℝ) : Matrix (TokDim d) (TokDim d) ℝ :=
  Matrix.fromBlocks K 0 0 0

/-- Structured value projection `W_V = [[0, 0], [0, -1]]` (von Oswald et al. 2023). -/
def attnWV (d : ℕ) : Matrix (TokDim d) (TokDim d) ℝ :=
  Matrix.fromBlocks 0 0 0 (-1 : Matrix Unit Unit ℝ)

/-- One causal residual linear-attention layer attending over the `n` context tokens. -/
noncomputable def linAttnStep {d n : ℕ}
    (Q K : Matrix (Fin d) (Fin d) ℝ)
    (Z : (Fin n ⊕ Unit) → TokDim d → ℝ) :
    (Fin n ⊕ Unit) → TokDim d → ℝ :=
  fun t c =>
    Z t c + (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((attnWV d *ᵥ Z (Sum.inl i)) c) *
        ((attnWK K *ᵥ Z (Sum.inl i)) ⬝ᵥ (attnWQ Q *ᵥ Z t))

/-- In-context empirical MSE loss `(1 / (2n)) ∑_i (wᵀ x_i - y_i)²`. -/
noncomputable def iclEmpiricalLoss {d n : ℕ}
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (w : Fin d → ℝ) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (w ⬝ᵥ x i - y i) ^ 2

/-- Gradient of `iclEmpiricalLoss` at `w`: `(1 / n) ∑_i (wᵀ x_i - y_i) x_i`. -/
noncomputable def iclGrad {d n : ℕ}
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, (w ⬝ᵥ x i - y i) * x i j

/-- One step of `P`-preconditioned gradient descent on `iclEmpiricalLoss`. -/
noncomputable def iclPrecondGD {d n : ℕ}
    (P : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  w - P *ᵥ iclGrad x y w

/-- Verification via `HasDerivAt` that `iclGrad` is the exact gradient of `iclEmpiricalLoss`. -/
lemma hasDerivAt_iclEmpiricalLoss_line {d n : ℕ}
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (w v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => iclEmpiricalLoss x y (fun j => w j + t * v j))
      (iclGrad x y w ⬝ᵥ v) 0 := by
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => ((fun j => w j + t * v j) ⬝ᵥ x i - y i) ^ 2)
        (2 * (w ⬝ᵥ x i - y i) * (v ⬝ᵥ x i)) 0 := by
    intro i
    have hdot : HasDerivAt (fun t : ℝ => (fun j => w j + t * v j) ⬝ᵥ x i - y i) (v ⬝ᵥ x i) 0 := by
      have heq : (fun t : ℝ => (fun j => w j + t * v j) ⬝ᵥ x i - y i) =
          fun t => (w ⬝ᵥ x i - y i) + t * (v ⬝ᵥ x i) := by
        ext t; simp only [dotProduct, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring
      rw [heq]
      have hd := (hasDerivAt_const (0 : ℝ) (w ⬝ᵥ x i - y i)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (v ⬝ᵥ x i))
      exact hd.congr_deriv (by ring)
    have hsq := hdot.pow 2
    simpa [show ((fun j => w j + (0 : ℝ) * v j) ⬝ᵥ x i - y i) = w ⬝ᵥ x i - y i by simp,
      mul_assoc] using hsq
  have hsum : HasDerivAt (fun t : ℝ => ∑ i : Fin n, ((fun j => w j + t * v j) ⬝ᵥ x i - y i) ^ 2)
      (∑ i : Fin n, 2 * (w ⬝ᵥ x i - y i) * (v ⬝ᵥ x i)) 0 :=
    HasDerivAt.fun_sum fun i _ => hterm i
  have hscaled := hsum.const_mul (2 * (n : ℝ))⁻¹
  have hval : (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, 2 * (w ⬝ᵥ x i - y i) * (v ⬝ᵥ x i) =
      iclGrad x y w ⬝ᵥ v := by
    by_cases hn : (n : ℝ) = 0
    · have hn0 : n = 0 := Nat.cast_eq_zero.mp hn
      subst hn0; simp [iclGrad, dotProduct]
    · simp only [iclGrad, dotProduct]
      rw [Finset.mul_sum]
      calc ∑ i : Fin n, (2 * (n : ℝ))⁻¹ * (2 * (w ⬝ᵥ x i - y i) * ∑ j : Fin d, v j * x i j)
          = ∑ i : Fin n, ∑ j : Fin d, (n : ℝ)⁻¹ * ((w ⬝ᵥ x i - y i) * x i j) * v j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              field_simp [hn]
        _ = ∑ j : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * ((w ⬝ᵥ x i - y i) * x i j) * v j :=
              Finset.sum_comm
        _ = ∑ j : Fin d, (n : ℝ)⁻¹ * (∑ i : Fin n, (w ⬝ᵥ x i - y i) * x i j) * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
  rw [hval] at hscaled
  exact hscaled

private lemma attnWV_mulVec_inl {d : ℕ} (z : TokDim d → ℝ) (k : Fin d) :
    (attnWV d *ᵥ z) (Sum.inl k) = 0 := by
  simp [attnWV, Matrix.mulVec, dotProduct, Matrix.fromBlocks]

private lemma attnWV_mulVec_inr {d : ℕ} (z : TokDim d → ℝ) :
    (attnWV d *ᵥ z) (Sum.inr ()) = -z (Sum.inr ()) := by
  simp [attnWV, Matrix.mulVec, dotProduct, Matrix.fromBlocks]

private lemma attnWK_attnWQ_dot {d : ℕ} (Q K : Matrix (Fin d) (Fin d) ℝ)
    (z₁ z₂ : TokDim d → ℝ) :
    (attnWK K *ᵥ z₁) ⬝ᵥ (attnWQ Q *ᵥ z₂) =
      ((Qᵀ * K) *ᵥ (fun k => z₁ (Sum.inl k))) ⬝ᵥ (fun k => z₂ (Sum.inl k)) := by
  have h1 : ∀ k : Fin d, (attnWK K *ᵥ z₁) (Sum.inl k) = (K *ᵥ (fun j => z₁ (Sum.inl j))) k := by
    intro k; simp [attnWK, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have h1r : (attnWK K *ᵥ z₁) (Sum.inr ()) = 0 := by
    simp [attnWK, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have h2 : ∀ k : Fin d, (attnWQ Q *ᵥ z₂) (Sum.inl k) = (Q *ᵥ (fun j => z₂ (Sum.inl j))) k := by
    intro k; simp [attnWQ, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  have h2r : (attnWQ Q *ᵥ z₂) (Sum.inr ()) = 0 := by
    simp [attnWQ, Matrix.mulVec, dotProduct, Matrix.fromBlocks]
  calc (attnWK K *ᵥ z₁) ⬝ᵥ (attnWQ Q *ᵥ z₂)
      = (K *ᵥ (fun j => z₁ (Sum.inl j))) ⬝ᵥ (Q *ᵥ (fun j => z₂ (Sum.inl j))) := by
          simp [dotProduct, Fintype.sum_sum_type, h1, h1r, h2, h2r]
    _ = ((K *ᵥ (fun j => z₁ (Sum.inl j))) ᵥ* Q) ⬝ᵥ (fun j => z₂ (Sum.inl j)) :=
          Matrix.dotProduct_mulVec _ _ _
    _ = (Qᵀ *ᵥ (K *ᵥ (fun j => z₁ (Sum.inl j)))) ⬝ᵥ (fun j => z₂ (Sum.inl j)) := by
          have hv : (K *ᵥ (fun j => z₁ (Sum.inl j))) ᵥ* Q =
              Qᵀ *ᵥ (K *ᵥ (fun j => z₁ (Sum.inl j))) := by
            ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
          rw [hv]
    _ = ((Qᵀ * K) *ᵥ (fun j => z₁ (Sum.inl j))) ⬝ᵥ (fun j => z₂ (Sum.inl j)) := by
          rw [Matrix.mulVec_mulVec]

/-- **M06 Theorem 1 (`M-5` Exact `k`-Layer Linear Attention = `k`-Step Preconditioned GD)**:
For arbitrary `d, n, k : ℕ` and arbitrary matrices `Q, K : Matrix (Fin d) (Fin d) ℝ` with
`P = Qᵀ * K`, applying `linAttnStep Q K` `k` times to `embedPrompt x y xq 0`:
1. Preserves all feature coordinates `x_i` and `x_q` identically;
2. Tracks the exact GD residuals `y_i - w_kᵀ x_i` on every context token;
3. Outputs exact negative prediction `-(w_kᵀ x_q)` at the query label coordinate,
where `w_k = (iclPrecondGD (Qᵀ * K) x y)^[k] 0`. -/
theorem stacked_linear_attention_eq_k_step_precond_gd {d n : ℕ}
    (Q K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) (k : ℕ) :
    let w_k := (iclPrecondGD (Qᵀ * K) x y)^[k] 0
    (linAttnStep Q K)^[k] (embedPrompt x y xq 0) =
      embedPrompt x (fun i => y i - w_k ⬝ᵥ x i) xq (-(w_k ⬝ᵥ xq)) := by
  intro w_k
  induction k with
  | zero =>
      ext t c
      cases t <;> cases c <;> simp [embedPrompt, w_k]
  | succ k ih =>
      dsimp only [w_k] at ih ⊢
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      set P : Matrix (Fin d) (Fin d) ℝ := Qᵀ * K
      set w : Fin d → ℝ := (iclPrecondGD P x y)^[k] 0
      set Z : (Fin n ⊕ Unit) → TokDim d → ℝ :=
        embedPrompt x (fun i => y i - w ⬝ᵥ x i) xq (-(w ⬝ᵥ xq))
      have hdot_step : ∀ u : Fin d → ℝ,
          (iclPrecondGD P x y w) ⬝ᵥ u =
            w ⬝ᵥ u + (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ u) := by
        intro u
        have hgrad_dot : (P *ᵥ iclGrad x y w) ⬝ᵥ u =
            -((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ u)) := by
          simp only [dotProduct, Matrix.mulVec, iclGrad]
          calc ∑ a : Fin d, (∑ b : Fin d, P a b *
                  ((n : ℝ)⁻¹ * ∑ i : Fin n, (w ⬝ᵥ x i - y i) * x i b)) * u a
              = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n,
                  (n : ℝ)⁻¹ * (w ⬝ᵥ x i - y i) * (P a b * x i b * u a) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ = ∑ i : Fin n, ∑ a : Fin d, ∑ b : Fin d,
                  (n : ℝ)⁻¹ * (w ⬝ᵥ x i - y i) * (P a b * x i b * u a) := by
                  calc ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin n,
                          (n : ℝ)⁻¹ * (w ⬝ᵥ x i - y i) * (P a b * x i b * u a)
                      = ∑ a : Fin d, ∑ i : Fin n, ∑ b : Fin d,
                          (n : ℝ)⁻¹ * (w ⬝ᵥ x i - y i) * (P a b * x i b * u a) :=
                          Finset.sum_congr rfl fun a _ => Finset.sum_comm
                    _ = _ := Finset.sum_comm
            _ = -((n : ℝ)⁻¹ * ∑ i : Fin n,
                  (y i - w ⬝ᵥ x i) * ∑ a : Fin d, (∑ b : Fin d, P a b * x i b) * u a) := by
                  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum]
                  have : ∑ a : Fin d, ∑ b : Fin d,
                      (n : ℝ)⁻¹ * (w ⬝ᵥ x i - y i) * (P a b * x i b * u a) =
                    ∑ a : Fin d, -((n : ℝ)⁻¹ * ((y i - w ⬝ᵥ x i) *
                      ((∑ b : Fin d, P a b * x i b) * u a))) := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun b _ => by ring
                  rw [this, Finset.sum_neg_distrib, ← Finset.mul_sum]
        dsimp only [iclPrecondGD]
        rw [sub_dotProduct, hgrad_dot]; ring
      ext t c
      cases c with
      | inl j =>
          cases t <;> simp [linAttnStep, attnWV_mulVec_inl, Z, embedPrompt]
      | inr u =>
          cases u
          cases t with
          | inl m =>
              simp only [linAttnStep, attnWV_mulVec_inr, attnWK_attnWQ_dot, Z, embedPrompt]
              rw [hdot_step (x m)]
              have hneg : ∑ i : Fin n, -(y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ x m) =
                  -∑ i : Fin n, (y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ x m) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hneg]; ring
          | inr u' =>
              cases u'
              simp only [linAttnStep, attnWV_mulVec_inr, attnWK_attnWQ_dot, Z, embedPrompt]
              rw [hdot_step xq]
              have hneg : ∑ i : Fin n, -(y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ xq) =
                  -∑ i : Fin n, (y i - w ⬝ᵥ x i) * ((P *ᵥ x i) ⬝ᵥ xq) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hneg]; ring

/-- Single-layer softmax attention prediction at inverse temperature `β`. -/
noncomputable def softmaxAttnOut {d n : ℕ} (β : ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) : ℝ :=
  (∑ i : Fin n, Real.exp (β * (x i ⬝ᵥ xq)) * y i) /
    (∑ i : Fin n, Real.exp (β * (x i ⬝ᵥ xq)))

/-- **M06 Theorem 1b (`M-5` Small-Logit Softmax Attention = Centered 1-Step Linear ICL GD)**:
For `n ≥ 1`, `softmaxAttnOut 0 = ȳ`, and its derivative with respect to inverse temperature `β`
at `β = 0` equals exact centered covariance linear attention `(1/n) ∑ (y_i - ȳ)(x_i - x̄)ᵀ x_q`,
recovering exact uncentered 1-step linear GD when `∑ x_i = 0` or `∑ y_i = 0`. -/
theorem softmax_attn_deriv_zero_eq_centered_icl_gd {d n : ℕ} (hn : 0 < n)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (xq : Fin d → ℝ) :
    let yBar : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, y i
    let xBar : Fin d → ℝ := fun j => (n : ℝ)⁻¹ * ∑ i : Fin n, x i j
    softmaxAttnOut 0 x y xq = yBar ∧
    HasDerivAt (fun β : ℝ => softmaxAttnOut β x y xq)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (y i - yBar) * ((fun j => x i j - xBar j) ⬝ᵥ xq)) 0 := by
  intro yBar xBar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine ⟨?_, ?_⟩
  · simp [softmaxAttnOut, yBar, Finset.sum_const, nsmul_eq_mul, div_eq_inv_mul]
  · have hnum : HasDerivAt (fun β : ℝ => ∑ i : Fin n, Real.exp (β * (x i ⬝ᵥ xq)) * y i)
        (∑ i : Fin n, (x i ⬝ᵥ xq) * y i) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun β : ℝ => β * (x i ⬝ᵥ xq)) (x i ⬝ᵥ xq) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (x i ⬝ᵥ xq)
      simpa [mul_assoc] using (hlin.exp).mul_const (y i)
    have hden : HasDerivAt (fun β : ℝ => ∑ i : Fin n, Real.exp (β * (x i ⬝ᵥ xq)))
        (∑ i : Fin n, x i ⬝ᵥ xq) 0 := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun β : ℝ => β * (x i ⬝ᵥ xq)) (x i ⬝ᵥ xq) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (x i ⬝ᵥ xq)
      simpa using hlin.exp
    have hden0 : (∑ i : Fin n, Real.exp ((0 : ℝ) * (x i ⬝ᵥ xq))) = (n : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hdiv := hnum.div hden (by rw [hden0]; exact hn_ne)
    have hval : ((∑ i : Fin n, (x i ⬝ᵥ xq) * y i) *
        (∑ i : Fin n, Real.exp ((0 : ℝ) * (x i ⬝ᵥ xq))) -
        (∑ i : Fin n, Real.exp ((0 : ℝ) * (x i ⬝ᵥ xq)) * y i) *
        (∑ i : Fin n, x i ⬝ᵥ xq)) /
        (∑ i : Fin n, Real.exp ((0 : ℝ) * (x i ⬝ᵥ xq))) ^ 2 =
        (n : ℝ)⁻¹ * ∑ i : Fin n, (y i - yBar) * ((fun j => x i j - xBar j) ⬝ᵥ xq) := by
      simp only [zero_mul, Real.exp_zero, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      set Sy : ℝ := ∑ i : Fin n, y i
      set Ss : ℝ := ∑ i : Fin n, x i ⬝ᵥ xq
      have hsBar : xBar ⬝ᵥ xq = (n : ℝ)⁻¹ * Ss := by
        dsimp only [xBar, Ss, dotProduct]
        rw [Finset.mul_sum]
        calc ∑ j : Fin d, ((n : ℝ)⁻¹ * ∑ i : Fin n, x i j) * xq j
            = ∑ j : Fin d, ∑ i : Fin n, (n : ℝ)⁻¹ * (x i j * xq j) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ i : Fin n, ∑ j : Fin d, (n : ℝ)⁻¹ * (x i j * xq j) := Finset.sum_comm
          _ = ∑ i : Fin n, (n : ℝ)⁻¹ * ∑ j : Fin d, x i j * xq j := by
                refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      have hsub : ∀ i : Fin n, (fun j => x i j - xBar j) ⬝ᵥ xq = x i ⬝ᵥ xq - xBar ⬝ᵥ xq := by
        intro i; simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
      have hcent : ∑ i : Fin n, (y i - yBar) * (x i ⬝ᵥ xq - xBar ⬝ᵥ xq) =
          (∑ i : Fin n, (x i ⬝ᵥ xq) * y i) - (n : ℝ)⁻¹ * Sy * Ss := by
        have h1 : ∀ i : Fin n, (y i - yBar) * (x i ⬝ᵥ xq - xBar ⬝ᵥ xq) =
            (x i ⬝ᵥ xq) * y i - yBar * (x i ⬝ᵥ xq) - (xBar ⬝ᵥ xq) * y i +
            yBar * (xBar ⬝ᵥ xq) := fun i => by ring
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [yBar]; rw [hsBar]; dsimp only [Sy, Ss]
        field_simp [hn_ne]; ring
      simp_rw [hsub]
      rw [hcent]
      dsimp only [Sy, Ss]
      field_simp [hn_ne]
    rw [hval] at hdiv
    exact hdiv

/-! ### 2. Optimal Preconditioning Matrix Under Anisotropic Task Covariance -/

/-- Expected query excess risk `tr(Σ (P M Pᵀ - P C - Cᵀ Pᵀ + Σ_w))` for 1-step preconditioned
linear attention `w_1 = P g` with `M = 𝔼[g gᵀ]`, `C = 𝔼[g wᵀ]`, `Σ = 𝔼[x_q x_qᵀ]`. -/
def iclRisk {d : ℕ} (SigmaM SigmaW M C P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (SigmaM * (P * M * Pᵀ - P * C - Cᵀ * Pᵀ + SigmaW)).trace

private lemma trace_pd_conj_nonneg_and_eq_zero {d : ℕ}
    {SigmaM M : Matrix (Fin d) (Fin d) ℝ}
    (hSigSym : SigmaMᵀ = SigmaM) (hSigPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (SigmaM *ᵥ v))
    (hMPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ (SigmaM * (A * M * Aᵀ)).trace ∧
    ((SigmaM * (A * M * Aᵀ)).trace = 0 ↔ A = 0) := by
  rcases real_symm_spectral hSigSym with ⟨U, σ, hU1, hU2, hspec⟩
  have hσ_pos : ∀ i : Fin d, 0 < σ i := by
    intro i
    let v : Fin d → ℝ := fun k => U k i
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h := congr_fun (congr_fun hU2 i) i
      simpa [v, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using h
    have hv_ne : v ≠ 0 := by
      intro h0; rw [h0, dotProduct_zero] at hv_norm; norm_num at hv_norm
    have hquad : v ⬝ᵥ (SigmaM *ᵥ v) = σ i := by
      have hUTv : Uᵀ *ᵥ v = Pi.single i (1 : ℝ) := by
        ext j
        have h := congr_fun (congr_fun hU2 j) i
        simpa [v, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
          Matrix.one_apply, Pi.single_apply, eq_comm] using h
      calc v ⬝ᵥ (SigmaM *ᵥ v)
          = v ⬝ᵥ ((U * Matrix.diagonal σ * Uᵀ) *ᵥ v) := by rw [hspec]
        _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal σ *ᵥ (Uᵀ *ᵥ v))) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Uᵀ *ᵥ v) ⬝ᵥ (Matrix.diagonal σ *ᵥ (Uᵀ *ᵥ v)) := by
              have hv : v ᵥ* U = Uᵀ *ᵥ v := by
                ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
                  mul_comm]
              rw [Matrix.dotProduct_mulVec, hv]
        _ = σ i := by
              rw [hUTv]
              simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [← hquad]; exact hSigPD v hv_ne
  let B : Matrix (Fin d) (Fin d) ℝ := Uᵀ * A
  have htr_eq : (SigmaM * (A * M * Aᵀ)).trace =
      ∑ i : Fin d, σ i * (B i ⬝ᵥ (M *ᵥ B i)) := by
    have hstep1 : (SigmaM * (A * M * Aᵀ)).trace =
        (Matrix.diagonal σ * (B * M * Bᵀ)).trace := by
      rw [hspec]
      calc (U * Matrix.diagonal σ * Uᵀ * (A * M * Aᵀ)).trace
          = (Matrix.diagonal σ * Uᵀ * (A * M * Aᵀ) * U).trace := by
              rw [show U * Matrix.diagonal σ * Uᵀ * (A * M * Aᵀ) =
                    U * (Matrix.diagonal σ * Uᵀ * (A * M * Aᵀ)) by simp [Matrix.mul_assoc],
                  Matrix.trace_mul_comm]
        _ = (Matrix.diagonal σ * (B * M * Bᵀ)).trace := by
              dsimp only [B]
              simp [Matrix.mul_assoc, Matrix.transpose_mul]
    rw [hstep1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, dotProduct, Matrix.mulVec, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    calc ∑ k : Fin d, (∑ j : Fin d, B i j * M j k) * B i k
        = ∑ k : Fin d, ∑ j : Fin d, B i j * M j k * B i k := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ j : Fin d, ∑ k : Fin d, B i j * (M j k * B i k) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin d, B i j * ∑ k : Fin d, M j k * B i k := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have hterm_nn : ∀ i : Fin d, 0 ≤ σ i * (B i ⬝ᵥ (M *ᵥ B i)) := by
    intro i
    apply mul_nonneg (hσ_pos i).le
    by_cases h0 : B i = 0
    · simp [h0]
    · exact (hMPD (B i) h0).le
  rw [htr_eq]
  refine ⟨Finset.sum_nonneg fun i _ => hterm_nn i, ?_⟩
  constructor
  · intro hsum0
    have hall0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), σ i * (B i ⬝ᵥ (M *ᵥ B i)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp hsum0
    have hB0 : B = 0 := by
      ext i j
      have hi := hall0 i (Finset.mem_univ i)
      have hq0 : B i ⬝ᵥ (M *ᵥ B i) = 0 := (mul_eq_zero.mp hi).resolve_left (hσ_pos i).ne'
      have hBi0 : B i = 0 := by
        by_contra hne
        exact (hMPD (B i) hne).ne' hq0
      exact congr_fun hBi0 j
    calc A = 1 * A := (Matrix.one_mul A).symm
      _ = (U * Uᵀ) * A := by rw [hU1]
      _ = U * B := by simp [B, Matrix.mul_assoc]
      _ = 0 := by rw [hB0, Matrix.mul_zero]
  · intro hA0
    have hBi0 : ∀ i : Fin d, B i = 0 := fun i => by
      have : B = 0 := by simp [B, hA0]
      rw [this]; rfl
    simp [hBi0]

/-- **M06 Theorem 2 (`M-5` Exact Optimal In-Context Preconditioner `P* = Cᵀ M⁻¹`)**:
For ANY symmetric positive-definite `Σ, M` with inverse `M_inv` (`M * M_inv = M_inv * M = 1`)
and any cross-moment `C`, `iclRisk` splits via an exact Pythagorean identity around `P* = Cᵀ * M_inv`,
making `P*` the unique global minimizer (note `Σ` cancels out completely from `P*`!). -/
theorem icl_optimal_preconditioner_general {d : ℕ}
    {SigmaM SigmaW M M_inv C : Matrix (Fin d) (Fin d) ℝ}
    (hSigSym : SigmaMᵀ = SigmaM) (hSigPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (SigmaM *ᵥ v))
    (hMSym : Mᵀ = M) (hMPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v))
    (hMMi : M * M_inv = 1) (hMiM : M_inv * M = 1) :
    let Pstar : Matrix (Fin d) (Fin d) ℝ := Cᵀ * M_inv
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P =
        iclRisk SigmaM SigmaW M C Pstar +
          (SigmaM * ((P - Pstar) * M * (P - Pstar)ᵀ)).trace) ∧
    (iclRisk SigmaM SigmaW M C Pstar = (SigmaM * (SigmaW - Cᵀ * M_inv * C)).trace) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ, iclRisk SigmaM SigmaW M C Pstar ≤ iclRisk SigmaM SigmaW M C P) ∧
    (∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C Pstar ↔ P = Pstar) := by
  intro Pstar
  have hMinvSym : M_invᵀ = M_inv := by
    have h1 : M_invᵀ * M = 1 := by
      have := congr_arg Matrix.transpose hMMi
      simpa [Matrix.transpose_mul, hMSym] using this
    calc M_invᵀ = M_invᵀ * (M * M_inv) := by rw [hMMi, Matrix.mul_one]
      _ = (M_invᵀ * M) * M_inv := by simp [Matrix.mul_assoc]
      _ = M_inv := by rw [h1, Matrix.one_mul]
  have hPM : Pstar * M = Cᵀ := by
    dsimp only [Pstar]; rw [Matrix.mul_assoc, hMiM, Matrix.mul_one]
  have hMPT : M * Pstarᵀ = C := by
    dsimp only [Pstar]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvSym, ← Matrix.mul_assoc, hMMi,
      Matrix.one_mul]
  have hRstar : iclRisk SigmaM SigmaW M C Pstar = (SigmaM * (SigmaW - Cᵀ * M_inv * C)).trace := by
    unfold iclRisk
    congr 1; congr 1
    calc Pstar * M * Pstarᵀ - Pstar * C - Cᵀ * Pstarᵀ + SigmaW
        = Cᵀ * Pstarᵀ - Pstar * C - Cᵀ * Pstarᵀ + SigmaW := by rw [hPM]
      _ = SigmaW - Pstar * C := by abel
      _ = SigmaW - Cᵀ * M_inv * C := by dsimp only [Pstar]
  have hpyth : ∀ P : Matrix (Fin d) (Fin d) ℝ,
      iclRisk SigmaM SigmaW M C P =
        iclRisk SigmaM SigmaW M C Pstar +
          (SigmaM * ((P - Pstar) * M * (P - Pstar)ᵀ)).trace := by
    intro P
    unfold iclRisk
    rw [← Matrix.trace_add, ← Matrix.mul_add]
    congr 1; congr 1
    have hexp : (P - Pstar) * M * (P - Pstar)ᵀ =
        P * M * Pᵀ - P * M * Pstarᵀ - Pstar * M * Pᵀ + Pstar * M * Pstarᵀ := by
      simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hCPeq : Cᵀ * Pstarᵀ = Pstar * C := by
      dsimp only [Pstar]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hMinvSym, Matrix.mul_assoc]
    rw [hexp, hPM, Matrix.mul_assoc P M Pstarᵀ, hMPT, hCPeq]
    abel
  refine ⟨hpyth, hRstar, ?_, ?_⟩
  · intro P
    rw [hpyth P]
    linarith [(trace_pd_conj_nonneg_and_eq_zero hSigSym hSigPD hMPD (P - Pstar)).1]
  · intro P
    rw [hpyth P]
    constructor
    · intro h
      have h0 : (SigmaM * ((P - Pstar) * M * (P - Pstar)ᵀ)).trace = 0 := by linarith
      exact sub_eq_zero.mp
        ((trace_pd_conj_nonneg_and_eq_zero hSigSym hSigPD hMPD (P - Pstar)).2.mp h0)
    · intro h; subst h; simp

/-- **M06 Theorem 2b (`M-5` Closed-Form Anisotropic Gaussian Preconditioner & Newton Limit)**:
For diagonal input covariance `Σ = diag λ` (`λ_j > 0`), task covariance `Σ_w = diag τ` (`τ_j > 0`),
label noise `σ² ≥ 0`, and context length `n ≥ 1`, with Gaussian gradient moments
`C = Σ Σ_w` and `M = ((n+1)/n) Σ Σ_w Σ + ((tr(Σ Σ_w) + σ²)/n) Σ`:
1. The unique optimal preconditioner is `P*(n) = diag(n τ_j / ((n+1) λ_j τ_j + ∑_k λ_k τ_k + σ²))`;
2. As `n → ∞`, `P*(n) → Σ⁻¹` (exact Newton / whitening preconditioning!). -/
theorem icl_anisotropic_gaussian_preconditioner {d : ℕ}
    (lam tau : Fin d → ℝ) (σSq : ℝ)
    (hlam : ∀ j, 0 < lam j) (htau : ∀ j, 0 < tau j) (hσ : 0 ≤ σSq) :
    let SigmaM : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal lam
    let SigmaW : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal tau
    let trSW : ℝ := ∑ k : Fin d, lam k * tau k
    let pStar : ℕ → Fin d → ℝ := fun n j =>
      (n : ℝ) * tau j / (((n : ℝ) + 1) * lam j * tau j + trSW + σSq)
    (∀ n : ℕ, 0 < n →
      let M : Matrix (Fin d) (Fin d) ℝ :=
        (((n : ℝ) + 1) / (n : ℝ)) • (SigmaM * SigmaW * SigmaM) +
          ((trSW + σSq) / (n : ℝ)) • SigmaM
      let C : Matrix (Fin d) (Fin d) ℝ := SigmaM * SigmaW
      ∀ P : Matrix (Fin d) (Fin d) ℝ,
        iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ≤ iclRisk SigmaM SigmaW M C P ∧
        (iclRisk SigmaM SigmaW M C P = iclRisk SigmaM SigmaW M C (Matrix.diagonal (pStar n)) ↔
          P = Matrix.diagonal (pStar n))) ∧
    (∀ j : Fin d, Tendsto (fun n : ℕ => pStar n j) atTop (nhds (lam j)⁻¹)) := by
  intro SigmaM SigmaW trSW pStar
  have htr_nn : 0 ≤ trSW := Finset.sum_nonneg fun k _ => mul_nonneg (hlam k).le (htau k).le
  refine ⟨?_, ?_⟩
  · intro n hn M C
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let mDiag : Fin d → ℝ := fun j =>
      (((n : ℝ) + 1) / (n : ℝ)) * (lam j * tau j * lam j) +
        ((trSW + σSq) / (n : ℝ)) * lam j
    have hm_pos : ∀ j, 0 < mDiag j := by
      intro j
      have h1 : 0 < (((n : ℝ) + 1) / (n : ℝ)) * (lam j * tau j * lam j) := by
        have := hlam j; have := htau j; positivity
      have h2 : 0 ≤ ((trSW + σSq) / (n : ℝ)) * lam j := by
        have := hlam j; positivity
      linarith
    have hM_eq : M = Matrix.diagonal mDiag := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [M, SigmaM, SigmaW, mDiag, Matrix.diagonal_mul_diagonal]
      · simp [M, SigmaM, SigmaW, hij, Matrix.diagonal_mul_diagonal]
    have hSigSym : SigmaMᵀ = SigmaM := Matrix.diagonal_transpose lam
    have hSigPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (SigmaM *ᵥ v) := by
      intro v hv
      have hne : ∃ j, v j ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv (funext hall)
      rcases hne with ⟨j₀, hj₀⟩
      have hterm : ∀ j, 0 ≤ v j * (lam j * v j) := fun j => by nlinarith [hlam j, sq_nonneg (v j)]
      have hpos : 0 < v j₀ * (lam j₀ * v j₀) := by nlinarith [hlam j₀, sq_pos_of_ne_zero hj₀]
      calc 0 < v j₀ * (lam j₀ * v j₀) := hpos
        _ ≤ ∑ j : Fin d, v j * (lam j * v j) :=
            Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j₀)
        _ = v ⬝ᵥ (SigmaM *ᵥ v) := by simp [SigmaM, dotProduct, Matrix.mulVec_diagonal]
    have hMSym : Mᵀ = M := by rw [hM_eq]; exact Matrix.diagonal_transpose mDiag
    have hMPD : ∀ v : Fin d → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (M *ᵥ v) := by
      intro v hv
      have hne : ∃ j, v j ≠ 0 := by
        by_contra hall; push_neg at hall; exact hv (funext hall)
      rcases hne with ⟨j₀, hj₀⟩
      have hterm : ∀ j, 0 ≤ v j * (mDiag j * v j) := fun j => by
        nlinarith [hm_pos j, sq_nonneg (v j)]
      have hpos : 0 < v j₀ * (mDiag j₀ * v j₀) := by
        nlinarith [hm_pos j₀, sq_pos_of_ne_zero hj₀]
      calc 0 < v j₀ * (mDiag j₀ * v j₀) := hpos
        _ ≤ ∑ j : Fin d, v j * (mDiag j * v j) :=
            Finset.single_le_sum (fun j _ => hterm j) (Finset.mem_univ j₀)
        _ = v ⬝ᵥ (M *ᵥ v) := by rw [hM_eq]; simp [dotProduct, Matrix.mulVec_diagonal]
    let M_inv : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun j => (mDiag j)⁻¹)
    have hMMi : M * M_inv = 1 := by
      rw [hM_eq]; dsimp only [M_inv]; rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with j
      exact mul_inv_cancel₀ (hm_pos j).ne'
    have hMiM : M_inv * M = 1 := by
      rw [hM_eq]; dsimp only [M_inv]; rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with j
      exact inv_mul_cancel₀ (hm_pos j).ne'
    have hPeq : Cᵀ * M_inv = Matrix.diagonal (pStar n) := by
      have hC_eq : C = Matrix.diagonal (fun j => lam j * tau j) := by
        dsimp only [C, SigmaM, SigmaW]; exact Matrix.diagonal_mul_diagonal lam tau
      rw [hC_eq, Matrix.diagonal_transpose]; dsimp only [M_inv]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext j
      dsimp only [pStar, mDiag]
      have hden : ((n : ℝ) + 1) * lam j * tau j + trSW + σSq ≠ 0 := by
        have h1 : 0 < ((n : ℝ) + 1) * lam j * tau j :=
          mul_pos (mul_pos (by linarith) (hlam j)) (htau j)
        linarith
      have hmne : (((n : ℝ) + 1) / (n : ℝ)) * (lam j * tau j * lam j) +
          ((trSW + σSq) / (n : ℝ)) * lam j ≠ 0 := (hm_pos j).ne'
      field_simp [hn_pos.ne', (hlam j).ne', hden, hmne]
      ring
    have hopt := icl_optimal_preconditioner_general (SigmaW := SigmaW) (C := C)
      hSigSym hSigPD hMSym hMPD hMMi hMiM
    intro P
    refine ⟨?_, ?_⟩
    · simpa [hPeq] using hopt.2.2.1 P
    · simpa [hPeq] using hopt.2.2.2 P
  · intro j
    have hinv_tend : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum_eq : ∀ᶠ n : ℕ in atTop,
        pStar n j = tau j / ((1 + (n : ℝ)⁻¹) * (lam j * tau j) + (trSW + σSq) * (n : ℝ)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hden1 : ((n : ℝ) + 1) * lam j * tau j + trSW + σSq ≠ 0 := by
        have h1 : 0 < ((n : ℝ) + 1) * lam j * tau j :=
          mul_pos (mul_pos (by linarith) (hlam j)) (htau j)
        linarith
      have hden2 : (1 + (n : ℝ)⁻¹) * (lam j * tau j) + (trSW + σSq) * (n : ℝ)⁻¹ ≠ 0 := by
        have h1 : 0 < (1 + (n : ℝ)⁻¹) * (lam j * tau j) :=
          mul_pos (by linarith [inv_pos.mpr hn_pos]) (mul_pos (hlam j) (htau j))
        have h2 : 0 ≤ (trSW + σSq) * (n : ℝ)⁻¹ :=
          mul_nonneg (by linarith) (inv_nonneg.mpr hn_pos.le)
        linarith
      dsimp only [pStar]
      field_simp [hn_pos.ne', hden1, hden2]
      ring
    have hden_tend : Tendsto
        (fun n : ℕ => (1 + (n : ℝ)⁻¹) * (lam j * tau j) + (trSW + σSq) * (n : ℝ)⁻¹)
        atTop (nhds (lam j * tau j)) := by
      have h1 : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) * (lam j * tau j))
          atTop (nhds ((1 + 0) * (lam j * tau j))) :=
        (tendsto_const_nhds.add hinv_tend).mul tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => (trSW + σSq) * (n : ℝ)⁻¹) atTop (nhds ((trSW + σSq) * 0)) :=
        tendsto_const_nhds.mul hinv_tend
      simpa using h1.add h2
    have hqt : Tendsto (fun n : ℕ =>
        tau j / ((1 + (n : ℝ)⁻¹) * (lam j * tau j) + (trSW + σSq) * (n : ℝ)⁻¹))
        atTop (nhds (tau j / (lam j * tau j))) :=
      tendsto_const_nhds.div hden_tend (mul_pos (hlam j) (htau j)).ne'
    have hlim_eq : tau j / (lam j * tau j) = (lam j)⁻¹ := by
      field_simp [(hlam j).ne', (htau j).ne']
    rw [hlim_eq] at hqt
    exact hqt.congr' (hnum_eq.mono fun _ h => h.symm)

/-- Non-vacuity witness for Gaussian fourth moments: the 3-point discrete Gauss-Hermite law
`{-√3, 0, +√3}` with weights `(1/6, 2/3, 1/6)` matches exact `N(0, 1)` moments through order 4. -/
lemma exists_kurtosis3_design_ensemble :
    ∃ (wt z : Fin 3 → ℝ),
      (∀ i, 0 < wt i) ∧
      (∑ i, wt i = 1) ∧
      (∑ i, wt i * z i = 0) ∧
      (∑ i, wt i * z i ^ 2 = 1) ∧
      (∑ i, wt i * z i ^ 3 = 0) ∧
      (∑ i, wt i * z i ^ 4 = 3) := by
  refine ⟨![1 / 6, 2 / 3, 1 / 6], ![-Real.sqrt 3, 0, Real.sqrt 3], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]
  · simp [Fin.sum_univ_three, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  · simp [Fin.sum_univ_three]; ring
  · simp [Fin.sum_univ_three]
    have h4 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        _ = 9 := by norm_num
    rw [show (-Real.sqrt 3) ^ 4 = Real.sqrt 3 ^ 4 by ring, h4]
    norm_num

/-! ### 3. Hierarchical / Compositional Depth Separation (`M-5`) -/

/-- Sign map `Bool → {-1, +1} ⊆ ℝ`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Walsh-Fourier parity character `χ_S(x) = ∏_{i ∈ S} x_i` on `{-1, +1}^d`. -/
def walshChi {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∏ i ∈ S, boolSign (x i)

/-- Uniform expectation on the Boolean hypercube `{-1, +1}^d`. -/
noncomputable def cubeMean {d : ℕ} (f : (Fin d → Bool) → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ d * ∑ x : Fin d → Bool, f x

private lemma boolSign_sq (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private lemma walshChi_mul_eq_symmDiff {d : ℕ} (S T : Finset (Fin d)) (x : Fin d → Bool) :
    walshChi S x * walshChi T x = walshChi ((S \ T) ∪ (T \ S)) x := by
  unfold walshChi
  have hdisj : Disjoint (S \ T) (T \ S) := disjoint_sdiff_sdiff
  rw [Finset.prod_union hdisj]
  have hS : ∏ i ∈ S, boolSign (x i) =
      (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT : ∏ i ∈ T, boolSign (x i) =
      (∏ i ∈ T \ S, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) := by
    rw [← Finset.prod_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S),
      Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hS, hT]
  have hsq : (∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => boolSign_sq (x i)
  calc (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)) *
        ((∏ i ∈ T \ S, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i)))
      = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) *
        ((∏ i ∈ S ∩ T, boolSign (x i)) * (∏ i ∈ S ∩ T, boolSign (x i))) := by ring
    _ = (∏ i ∈ S \ T, boolSign (x i)) * (∏ i ∈ T \ S, boolSign (x i)) := by rw [hsq, mul_one]

private lemma sum_walshChi_nonempty {d : ℕ} {U : Finset (Fin d)} (hU : U.Nonempty) :
    ∑ x : Fin d → Bool, walshChi U x = 0 := by
  rcases hU with ⟨i₀, hi₀⟩
  let flip : (Fin d → Bool) → (Fin d → Bool) := fun x => Function.update x i₀ (!x i₀)
  have hinv : ∀ x, flip (flip x) = x := by
    intro x; ext j
    by_cases h : j = i₀
    · subst h; simp [flip]
    · simp [flip, h]
  have hneg : ∀ x, walshChi U (flip x) = -walshChi U x := by
    intro x
    unfold walshChi
    rw [← Finset.mul_prod_erase U _ hi₀, ← Finset.mul_prod_erase U _ hi₀]
    have hrest : ∏ i ∈ U.erase i₀, boolSign (flip x i) = ∏ i ∈ U.erase i₀, boolSign (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [flip, hne]
    have h0 : boolSign (flip x i₀) = -boolSign (x i₀) := by
      cases hx : x i₀ <;> simp [flip, boolSign, hx]
    rw [hrest, h0]; ring
  have hsum_eq : ∑ x : Fin d → Bool, walshChi U (flip x) = ∑ x : Fin d → Bool, walshChi U x := by
    refine Fintype.sum_equiv (Equiv.ofBijective flip ?_) _ _ (fun _ => rfl)
    exact Function.Involutive.bijective hinv
  have hsum_neg : ∑ x : Fin d → Bool, walshChi U (flip x) = -∑ x : Fin d → Bool, walshChi U x := by
    simp_rw [hneg, Finset.sum_neg_distrib]
  linarith

/-- **Walsh-Fourier Exact Orthonormality on `{-1, +1}^d`**: `E_x[χ_S(x) χ_T(x)] = δ_{S,T}`. -/
theorem walshChi_orthonormal {d : ℕ} (S T : Finset (Fin d)) :
    cubeMean (fun x => walshChi S x * walshChi T x) = if S = T then 1 else 0 := by
  unfold cubeMean
  simp_rw [walshChi_mul_eq_symmDiff]
  by_cases hST : S = T
  · subst hST
    rw [if_pos rfl]
    simp only [Finset.sdiff_self, Finset.union_empty, walshChi, Finset.prod_empty,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_pow, inv_mul_cancel₀ (by positivity)]
  · rw [if_neg hST]
    have hne : ((S \ T) ∪ (T \ S)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
        Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hST (Finset.Subset.antisymm hempty.1 hempty.2)
    rw [sum_walshChi_nonempty hne, mul_zero]

/-- **M06 Theorem 3 (`M-5` Linear Orthogonality to Compositional Parity)**:
For ANY parity target `χ_S` with `|S| ≥ 2` and ANY affine predictor `h(x) = c + wᵀ x`,
the exact uniform MSE on `{-1, +1}^d` equals `1 + c² + ∑ w_i² ≥ 1`! -/
theorem linear_orthogonal_to_compositional_parity {d : ℕ} {S : Finset (Fin d)}
    (hS : 2 ≤ S.card) (c : ℝ) (w : Fin d → ℝ) :
    cubeMean (fun x => (walshChi S x - (c + ∑ i : Fin d, w i * boolSign (x i))) ^ 2) =
      1 + c ^ 2 + ∑ i : Fin d, (w i) ^ 2 := by
  have hS_ne_empty : S ≠ ∅ := by intro h; subst h; simp at hS
  have hS_ne_single : ∀ i : Fin d, S ≠ {i} := by
    intro i h; subst h; simp at hS
  have hmean_lin : ∀ (f g : (Fin d → Bool) → ℝ),
      cubeMean (fun x => f x + g x) = cubeMean f + cubeMean g := by
    intro f g; simp [cubeMean, Finset.sum_add_distrib, mul_add]
  have hmean_sub : ∀ (f g : (Fin d → Bool) → ℝ),
      cubeMean (fun x => f x - g x) = cubeMean f - cubeMean g := by
    intro f g; simp [cubeMean, Finset.sum_sub_distrib, mul_sub]
  have hmean_const : ∀ a : ℝ, cubeMean (fun _ : Fin d → Bool => a) = a := by
    intro a
    simp only [cubeMean, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hmean_mul : ∀ (a : ℝ) (f : (Fin d → Bool) → ℝ),
      cubeMean (fun x => a * f x) = a * cubeMean f := by
    intro a f; simp [cubeMean, ← Finset.mul_sum]; ring
  have hsingle : ∀ i : Fin d, walshChi {i} = fun x => boolSign (x i) := by
    intro i; ext x; simp [walshChi]
  have hsum_mean : ∀ (s : Finset (Fin d)) (f : Fin d → (Fin d → Bool) → ℝ),
      cubeMean (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, cubeMean (f k) := by
    intro s f
    simp only [cubeMean, Finset.mul_sum]
    exact Finset.sum_comm
  -- Orthogonality of χ_S against 1 and every x_i
  have hS_sq : cubeMean (fun x => walshChi S x * walshChi S x) = 1 := by
    simpa using walshChi_orthonormal S S
  have hS_1 : cubeMean (fun x => walshChi S x) = 0 := by
    have := walshChi_orthonormal S ∅
    simpa [walshChi, hS_ne_empty] using this
  have hS_xi : ∀ i : Fin d, cubeMean (fun x => walshChi S x * boolSign (x i)) = 0 := by
    intro i
    have := walshChi_orthonormal S {i}
    simpa [hsingle i, hS_ne_single i] using this
  have h1_xi : ∀ i : Fin d, cubeMean (fun x => boolSign (x i)) = 0 := by
    intro i
    have := walshChi_orthonormal {i} ∅
    simpa [hsingle i, walshChi] using this
  have hxi_xj : ∀ i j : Fin d,
      cubeMean (fun x => boolSign (x i) * boolSign (x j)) = if i = j then 1 else 0 := by
    intro i j
    have := walshChi_orthonormal {i} {j}
    simpa [hsingle i, hsingle j, Finset.singleton_inj] using this
  have hexp : ∀ x : Fin d → Bool,
      (walshChi S x - (c + ∑ i : Fin d, w i * boolSign (x i))) ^ 2 =
        walshChi S x * walshChi S x -
        2 * (c * walshChi S x) -
        2 * (∑ i : Fin d, w i * (walshChi S x * boolSign (x i))) +
        c ^ 2 +
        2 * (c * ∑ i : Fin d, w i * boolSign (x i)) +
        ∑ i : Fin d, ∑ j : Fin d, (w i * w j) * (boolSign (x i) * boolSign (x j)) := by
    intro x
    have hsq : (∑ i : Fin d, w i * boolSign (x i)) ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (w i * w j) * (boolSign (x i) * boolSign (x j)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hmid : walshChi S x * ∑ i : Fin d, w i * boolSign (x i) =
        ∑ i : Fin d, w i * (walshChi S x * boolSign (x i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    calc (walshChi S x - (c + ∑ i : Fin d, w i * boolSign (x i))) ^ 2
        = walshChi S x * walshChi S x - 2 * (c * walshChi S x) -
          2 * (walshChi S x * ∑ i : Fin d, w i * boolSign (x i)) + c ^ 2 +
          2 * (c * ∑ i : Fin d, w i * boolSign (x i)) +
          (∑ i : Fin d, w i * boolSign (x i)) ^ 2 := by ring
      _ = _ := by rw [hmid, hsq]
  have ht3 : cubeMean (fun x => ∑ i : Fin d, w i * (walshChi S x * boolSign (x i))) = 0 := by
    rw [hsum_mean]
    exact Finset.sum_eq_zero fun i _ => by rw [hmean_mul, hS_xi i, mul_zero]
  have ht5 : cubeMean (fun x => ∑ i : Fin d, w i * boolSign (x i)) = 0 := by
    rw [hsum_mean]
    exact Finset.sum_eq_zero fun i _ => by rw [hmean_mul, h1_xi i, mul_zero]
  have ht6 : cubeMean (fun x => ∑ i : Fin d, ∑ j : Fin d,
      (w i * w j) * (boolSign (x i) * boolSign (x j))) = ∑ i : Fin d, (w i) ^ 2 := by
    rw [hsum_mean]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_mean]
    simp_rw [hmean_mul, hxi_xj i]
    simp [sq]
  simp_rw [hexp]
  rw [hmean_lin, hmean_lin, hmean_lin, hmean_sub, hmean_sub,
    hS_sq, hmean_mul, hmean_mul, hS_1, hmean_mul, ht3, hmean_const, hmean_mul, hmean_mul, ht5, ht6]
  ring

/-- **M06 Theorem 4 (`M-5` Universal Kernel / Random-Feature Rank Lower Bound)**:
For ANY subset family `ℐ : Finset (Finset (Fin d))`, ANY fixed `r`-dimensional feature map
`φ : (Fin d → Bool) → Fin r → ℝ` (arbitrary kernel / random features / frozen NTK!), and ANY
readout weights `W : Finset (Fin d) → Fin r → ℝ`, exact Bessel/spectral projection proves:
`∑_{S ∈ ℐ} E_x[(χ_S(x) - W_S · φ(x))²] ≥ |ℐ| - r`.
In particular, attaining average MSE `≤ 1/2` over all `2^d` parities forces **`r ≥ 2^{d-1}`**! -/
theorem kernel_rank_lower_bound_walsh {d r : ℕ}
    (ℐ : Finset (Finset (Fin d)))
    (φ : (Fin d → Bool) → Fin r → ℝ)
    (W : Finset (Fin d) → Fin r → ℝ) :
    (ℐ.card : ℝ) - (r : ℝ) ≤
      ∑ S ∈ ℐ, cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2) := by
  let G : Matrix (Fin r) (Fin r) ℝ :=
    fun j k => cubeMean (fun x => φ x j * φ x k)
  have hGsym : Gᵀ = G := by
    ext j k; simp [G, mul_comm]
  rcases real_symm_spectral hGsym with ⟨U, μ, hU1, hU2, hspec⟩
  let ψ : Fin r → (Fin d → Bool) → ℝ := fun a x => ∑ j : Fin r, U j a * φ x j
  have hψ_inner : ∀ a b : Fin r,
      cubeMean (fun x => ψ a x * ψ b x) = if a = b then μ a else 0 := by
    intro a b
    have h1 : cubeMean (fun x => ψ a x * ψ b x) =
        ∑ j : Fin r, ∑ k : Fin r, U j a * G j k * U k b := by
      simp only [ψ, G, cubeMean]
      rw [Finset.mul_sum]
      calc ∑ x : Fin d → Bool, (2 : ℝ)⁻¹ ^ d *
              ((∑ j : Fin r, U j a * φ x j) * (∑ k : Fin r, U k b * φ x k))
          = ∑ x : Fin d → Bool, ∑ j : Fin r, ∑ k : Fin r,
              U j a * ((2 : ℝ)⁻¹ ^ d * (φ x j * φ x k)) * U k b := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ j : Fin r, ∑ k : Fin r, ∑ x : Fin d → Bool,
              U j a * ((2 : ℝ)⁻¹ ^ d * (φ x j * φ x k)) * U k b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ j : Fin r, ∑ k : Fin r,
              U j a * ((2 : ℝ)⁻¹ ^ d * ∑ x : Fin d → Bool, φ x j * φ x k) * U k b := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    rw [h1]
    have hmat : (Uᵀ * G * U) a b = ∑ j : Fin r, ∑ k : Fin r, U j a * G j k * U k b := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [← hmat, hspec]
    have hdiag : Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U = Matrix.diagonal μ := by
      calc Uᵀ * (U * Matrix.diagonal μ * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal μ * (Uᵀ * U) := by simp [Matrix.mul_assoc]
        _ = Matrix.diagonal μ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
    rw [hdiag, Matrix.diagonal_apply]
  have hμ_nn : ∀ a : Fin r, 0 ≤ μ a := by
    intro a
    have h := hψ_inner a a
    rw [if_pos rfl] at h; rw [← h]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => mul_self_nonneg (ψ a x))
  have hψ_zero : ∀ a : Fin r, μ a = 0 → ∀ x : Fin d → Bool, ψ a x = 0 := by
    intro a ha x
    have h := hψ_inner a a
    rw [if_pos rfl, ha] at h
    unfold cubeMean at h
    have hsum0 : ∑ y : Fin d → Bool, ψ a y * ψ a y = 0 :=
      (mul_eq_zero.mp h).resolve_left (by positivity)
    have hpt := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (ψ a y)).mp
      hsum0 x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hpt
  let u : Fin r → (Fin d → Bool) → ℝ := fun a x =>
    if μ a = 0 then 0 else (Real.sqrt (μ a))⁻¹ * ψ a x
  have hu_inner : ∀ a b : Fin r,
      cubeMean (fun x => u a x * u b x) =
        if a = b then (if μ a = 0 then 0 else 1) else 0 := by
    intro a b
    by_cases ha : μ a = 0
    · by_cases hab : a = b
      · subst hab; simp [u, ha, cubeMean]
      · simp [u, ha, hab, cubeMean]
    · by_cases hb : μ b = 0
      · by_cases hab : a = b
        · subst hab; exact absurd hb ha
        · simp [u, hb, hab, cubeMean]
      · simp only [u, ha, hb, ↓reduceIte]
        have hfac : cubeMean (fun x => ((Real.sqrt (μ a))⁻¹ * ψ a x) *
              ((Real.sqrt (μ b))⁻¹ * ψ b x)) =
            (Real.sqrt (μ a))⁻¹ * (Real.sqrt (μ b))⁻¹ * cubeMean (fun x => ψ a x * ψ b x) := by
          simp only [cubeMean, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hfac, hψ_inner a b]
        by_cases hab : a = b
        · subst hab
          rw [if_pos rfl, if_pos rfl]
          have hpos : 0 < μ a := lt_of_le_of_ne (hμ_nn a) (Ne.symm ha)
          have hsq : Real.sqrt (μ a) * Real.sqrt (μ a) = μ a := Real.mul_self_sqrt hpos.le
          have hsne : Real.sqrt (μ a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          field_simp [hsne, ha]; linarith
        · simp [hab]
  -- Express each readout `W S ⬝ᵥ φ x` in the orthonormal system `u`
  let c : Finset (Fin d) → Fin r → ℝ := fun S a =>
    if μ a = 0 then 0 else Real.sqrt (μ a) * (∑ j : Fin r, W S j * U j a)
  have hrep : ∀ S x, W S ⬝ᵥ φ x = ∑ a : Fin r, c S a * u a x := by
    intro S x
    have hphi : ∀ j : Fin r, φ x j = ∑ a : Fin r, U j a * ψ a x := by
      intro j
      calc φ x j = ∑ k : Fin r, (U * Uᵀ) j k * φ x k := by
              rw [hU1]; simp [Matrix.one_apply]
        _ = ∑ a : Fin r, U j a * ∑ k : Fin r, U k a * φ x k := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
    calc W S ⬝ᵥ φ x = ∑ j : Fin r, W S j * ∑ a : Fin r, U j a * ψ a x := by
            simp only [dotProduct, ← hphi]
      _ = ∑ a : Fin r, (∑ j : Fin r, W S j * U j a) * ψ a x := by
            calc ∑ j : Fin r, W S j * ∑ a : Fin r, U j a * ψ a x
                = ∑ j : Fin r, ∑ a : Fin r, W S j * U j a * ψ a x := by
                    refine Finset.sum_congr rfl fun j _ => by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
              _ = ∑ a : Fin r, ∑ j : Fin r, W S j * U j a * ψ a x := Finset.sum_comm
              _ = _ := by refine Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]
      _ = ∑ a : Fin r, c S a * u a x := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : μ a = 0
            · simp [c, u, ha, hψ_zero a ha x]
            · simp only [c, u, ha, ↓reduceIte]
              have hsne : Real.sqrt (μ a) ≠ 0 :=
                (Real.sqrt_pos.mpr (lt_of_le_of_ne (hμ_nn a) (Ne.symm ha))).ne'
              field_simp [hsne]
  -- Projection bound for each target S
  let ip : Finset (Fin d) → Fin r → ℝ := fun S a => cubeMean (fun x => walshChi S x * u a x)
  have hproj_S : ∀ S : Finset (Fin d),
      1 - ∑ a : Fin r, (ip S a) ^ 2 ≤ cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2) := by
    intro S
    have hmean_err :
        cubeMean (fun x => (walshChi S x - ∑ a : Fin r, c S a * u a x) ^ 2) =
          1 - ∑ a : Fin r, (ip S a) ^ 2 +
            ∑ a : Fin r, (if μ a = 0 then (0 : ℝ) else (c S a - ip S a) ^ 2) := by
      have hexp : ∀ x, (walshChi S x - ∑ a : Fin r, c S a * u a x) ^ 2 =
          walshChi S x * walshChi S x -
          2 * ∑ a : Fin r, c S a * (walshChi S x * u a x) +
          ∑ a : Fin r, ∑ b : Fin r, (c S a * c S b) * (u a x * u b x) := by
        intro x
        have hsq : (∑ a : Fin r, c S a * u a x) ^ 2 =
            ∑ a : Fin r, ∑ b : Fin r, (c S a * c S b) * (u a x * u b x) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        calc (walshChi S x - ∑ a : Fin r, c S a * u a x) ^ 2
            = walshChi S x * walshChi S x -
              2 * (walshChi S x * ∑ a : Fin r, c S a * u a x) +
              (∑ a : Fin r, c S a * u a x) ^ 2 := by ring
          _ = _ := by
              rw [hsq, Finset.mul_sum]
              congr 2; congr 1
              refine Finset.sum_congr rfl fun a _ => by ring
      have h1 : cubeMean (fun x => walshChi S x * walshChi S x) = 1 := by
        simpa using walshChi_orthonormal S S
      have hlin : cubeMean (fun x => walshChi S x * walshChi S x -
          2 * ∑ a : Fin r, c S a * (walshChi S x * u a x) +
          ∑ a : Fin r, ∑ b : Fin r, (c S a * c S b) * (u a x * u b x)) =
        cubeMean (fun x => walshChi S x * walshChi S x) -
          2 * ∑ a : Fin r, c S a * ip S a +
          ∑ a : Fin r, ∑ b : Fin r, (c S a * c S b) * cubeMean (fun x => u a x * u b x) := by
        simp only [cubeMean, ip, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
        congr 1
        · congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ x, (2 : ℝ)⁻¹ ^ d * (2 * ∑ a, c S a * (walshChi S x * u a x))
              = ∑ x, ∑ a, 2 * (c S a * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * u a x))) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => by ring
            _ = ∑ a, ∑ x, 2 * (c S a * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * u a x))) :=
                  Finset.sum_comm
            _ = ∑ a, 2 * (c S a * ((2 : ℝ)⁻¹ ^ d * ∑ x, walshChi S x * u a x)) := by
                  refine Finset.sum_congr rfl fun a _ => by
                    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        · rw [Finset.mul_sum]
          calc ∑ x, (2 : ℝ)⁻¹ ^ d * ∑ a, ∑ b, (c S a * c S b) * (u a x * u b x)
              = ∑ x, ∑ a, ∑ b, (c S a * c S b) * ((2 : ℝ)⁻¹ ^ d * (u a x * u b x)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            _ = ∑ a, ∑ b, ∑ x, (c S a * c S b) * ((2 : ℝ)⁻¹ ^ d * (u a x * u b x)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
            _ = ∑ a, ∑ b, (c S a * c S b) * ((2 : ℝ)⁻¹ ^ d * ∑ x, u a x * u b x) := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                    rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hexp]
      rw [hlin, h1]
      simp_rw [hu_inner]
      simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hcomb : ∀ a : Fin r,
          (if μ a = 0 then (0 : ℝ) else c S a * c S a) - 2 * (c S a * ip S a) =
            -(ip S a) ^ 2 + (if μ a = 0 then (0 : ℝ) else (c S a - ip S a) ^ 2) := by
        intro a
        by_cases ha : μ a = 0
        · have hip0 : ip S a = 0 := by simp [ip, u, ha, cubeMean]
          simp [ha, hip0]
        · simp [ha]; ring
      calc 1 - 2 * ∑ a : Fin r, c S a * ip S a +
              ∑ a : Fin r, (if μ a = 0 then 0 else c S a * c S a)
          = 1 + ∑ a : Fin r, ((if μ a = 0 then 0 else c S a * c S a) - 2 * (c S a * ip S a)) := by
              rw [Finset.sum_sub_distrib, Finset.mul_sum]; ring
        _ = 1 + ∑ a : Fin r, (-(ip S a) ^ 2 +
              (if μ a = 0 then 0 else (c S a - ip S a) ^ 2)) := by
              congr 1; refine Finset.sum_congr rfl fun a _ => hcomb a
        _ = 1 - ∑ a : Fin r, (ip S a) ^ 2 +
              ∑ a : Fin r, (if μ a = 0 then 0 else (c S a - ip S a) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
    have hnn : 0 ≤ ∑ a : Fin r, (if μ a = 0 then (0 : ℝ) else (c S a - ip S a) ^ 2) :=
      Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
    simp_rw [hrep S]
    linarith [hmean_err]
  -- Bessel's inequality for each orthonormal vector `u a` against `{χ_S : S ∈ ℐ}`
  have hbessel : ∀ a : Fin r, ∑ S ∈ ℐ, (ip S a) ^ 2 ≤ 1 := by
    intro a
    have hnn : 0 ≤ cubeMean (fun x => (u a x - ∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    have hexp : ∀ x, (u a x - ∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2 =
        u a x * u a x - 2 * ∑ S ∈ ℐ, ip S a * (walshChi S x * u a x) +
        ∑ S ∈ ℐ, ∑ T ∈ ℐ, (ip S a * ip T a) * (walshChi S x * walshChi T x) := by
      intro x
      have hsq : (∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2 =
          ∑ S ∈ ℐ, ∑ T ∈ ℐ, (ip S a * ip T a) * (walshChi S x * walshChi T x) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun S _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
      have hmid : u a x * ∑ S ∈ ℐ, ip S a * walshChi S x =
          ∑ S ∈ ℐ, ip S a * (walshChi S x * u a x) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      calc (u a x - ∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2
          = u a x * u a x - 2 * (u a x * ∑ S ∈ ℐ, ip S a * walshChi S x) +
            (∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2 := by ring
        _ = _ := by rw [hmid, hsq]
    have heq : cubeMean (fun x => (u a x - ∑ S ∈ ℐ, ip S a * walshChi S x) ^ 2) =
        (if μ a = 0 then 0 else 1) - ∑ S ∈ ℐ, (ip S a) ^ 2 := by
      simp_rw [hexp]
      have hlin : cubeMean (fun x =>
          u a x * u a x - 2 * ∑ S ∈ ℐ, ip S a * (walshChi S x * u a x) +
          ∑ S ∈ ℐ, ∑ T ∈ ℐ, (ip S a * ip T a) * (walshChi S x * walshChi T x)) =
        cubeMean (fun x => u a x * u a x) -
          2 * ∑ S ∈ ℐ, ip S a * ip S a +
          ∑ S ∈ ℐ, ∑ T ∈ ℐ, (ip S a * ip T a) *
            cubeMean (fun x => walshChi S x * walshChi T x) := by
        simp only [cubeMean, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
        congr 1
        · congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ x, (2 : ℝ)⁻¹ ^ d * (2 * ∑ S ∈ ℐ, ip S a * (walshChi S x * u a x))
              = ∑ x, ∑ S ∈ ℐ, 2 * (ip S a * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * u a x))) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S _ => by ring
            _ = ∑ S ∈ ℐ, ∑ x, 2 * (ip S a * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * u a x))) :=
                  Finset.sum_comm
            _ = ∑ S ∈ ℐ, 2 * (ip S a * ip S a) := by
                  refine Finset.sum_congr rfl fun S _ => ?_
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
                  rfl
        · rw [Finset.mul_sum]
          calc ∑ x, (2 : ℝ)⁻¹ ^ d * ∑ S ∈ ℐ, ∑ T ∈ ℐ,
                  (ip S a * ip T a) * (walshChi S x * walshChi T x)
              = ∑ x, ∑ S ∈ ℐ, ∑ T ∈ ℐ,
                  (ip S a * ip T a) * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * walshChi T x)) := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun S _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ => by ring
            _ = ∑ S ∈ ℐ, ∑ T ∈ ℐ, ∑ x,
                  (ip S a * ip T a) * ((2 : ℝ)⁻¹ ^ d * (walshChi S x * walshChi T x)) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
            _ = ∑ S ∈ ℐ, ∑ T ∈ ℐ,
                  (ip S a * ip T a) * ((2 : ℝ)⁻¹ ^ d * ∑ x, walshChi S x * walshChi T x) := by
                  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => by
                    rw [Finset.mul_sum, Finset.mul_sum]
      rw [hlin, hu_inner a a, if_pos rfl]
      have hwal : ∑ S ∈ ℐ, ∑ T ∈ ℐ,
          (ip S a * ip T a) * cubeMean (fun x => walshChi S x * walshChi T x) =
          ∑ S ∈ ℐ, ip S a * ip S a := by
        refine Finset.sum_congr rfl fun S hS => ?_
        simp_rw [walshChi_orthonormal S]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hS, ↓reduceIte]
      rw [hwal]
      simp_rw [sq]; ring
    have hu_le : (if μ a = 0 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    linarith
  have htrace : ∑ S ∈ ℐ, ∑ a : Fin r, (ip S a) ^ 2 ≤ (r : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ a : Fin r, ∑ S ∈ ℐ, (ip S a) ^ 2
        ≤ ∑ _a : Fin r, (1 : ℝ) := Finset.sum_le_sum fun a _ => hbessel a
      _ = (r : ℝ) := by simp
  calc (ℐ.card : ℝ) - (r : ℝ)
      ≤ (ℐ.card : ℝ) - ∑ S ∈ ℐ, ∑ a : Fin r, (ip S a) ^ 2 := by linarith
    _ = ∑ S ∈ ℐ, (1 - ∑ a : Fin r, (ip S a) ^ 2) := by simp [Finset.sum_sub_distrib]
    _ ≤ ∑ S ∈ ℐ, cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2) :=
          Finset.sum_le_sum fun S _ => hproj_S S

/-- Exact Hamming count of `-1` coordinates in `S`: a linear/affine function of `x ∈ {-1, +1}^d`. -/
noncomputable def negCountReal {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  ∑ i ∈ S, (1 - boolSign (x i)) / 2

/-- Standard 2-layer ReLU MLP of width `|S| ≤ d` representing the compositional parity `χ_S(x)`. -/
noncomputable def reluParityNet {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) : ℝ :=
  1 - 2 * max 0 (negCountReal S x) +
    ∑ j ∈ Finset.Ico 1 S.card, 4 * (-1 : ℝ) ^ (j + 1) * max 0 (negCountReal S x - (j : ℝ))

private lemma negCountReal_eq_nat {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    let m : ℕ := (S.filter (fun i => x i = false)).card
    negCountReal S x = (m : ℝ) ∧ walshChi S x = (-1 : ℝ) ^ m := by
  intro m
  induction S using Finset.cons_induction with
  | empty => simp [negCountReal, walshChi, m]
  | cons a s ha ih =>
      rcases ih with ⟨hcnt, hchi⟩
      have hnot : a ∉ s.filter (fun i => x i = false) := fun hm => ha (Finset.mem_filter.mp hm).1
      by_cases hx : x a = false
      · have hfilt : ((Finset.cons a s ha).filter (fun i => x i = false)).card =
            (s.filter (fun i => x i = false)).card + 1 := by
          simp [Finset.cons_eq_insert, Finset.filter_insert, hx, Finset.card_insert_of_notMem hnot]
        have hbs : boolSign (x a) = -1 := by simp [boolSign, hx]
        refine ⟨?_, ?_⟩
        · dsimp only [m]; rw [hfilt]; push_cast
          simp only [negCountReal, Finset.sum_cons, hbs]
          have : negCountReal s x = ((s.filter (fun i => x i = false)).card : ℝ) := hcnt
          unfold negCountReal at this; linarith
        · dsimp only [m]; rw [hfilt]
          simp only [walshChi, Finset.prod_cons, hbs]
          have : walshChi s x = (-1 : ℝ) ^ (s.filter (fun i => x i = false)).card := hchi
          unfold walshChi at this
          rw [this, pow_succ]; ring
      · have hxt : x a = true := by cases hxa : x a <;> simp_all
        have hfilt : ((Finset.cons a s ha).filter (fun i => x i = false)).card =
            (s.filter (fun i => x i = false)).card := by
          simp [Finset.cons_eq_insert, Finset.filter_insert, hx]
        have hbs : boolSign (x a) = 1 := by simp [boolSign, hxt]
        refine ⟨?_, ?_⟩
        · dsimp only [m]; rw [hfilt]
          simp only [negCountReal, Finset.sum_cons, hbs]
          have : negCountReal s x = ((s.filter (fun i => x i = false)).card : ℝ) := hcnt
          unfold negCountReal at this; linarith
        · dsimp only [m]; rw [hfilt]
          simp only [walshChi, Finset.prod_cons, hbs, one_mul]
          exact hchi

private lemma reluParityPoly_eq_negOnePow (k m : ℕ) (hm : m ≤ k) :
    1 - 2 * max 0 (m : ℝ) +
      ∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) * max 0 ((m : ℝ) - (j : ℝ)) =
    (-1 : ℝ) ^ m := by
  induction m with
  | zero =>
      simp only [Nat.cast_zero, max_self, mul_zero, sub_zero, zero_sub, pow_zero]
      have h0 : ∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) * max 0 (-(j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg j)), mul_zero]
      rw [h0, add_zero]
  | succ m ih =>
      have hm_le : m ≤ k := Nat.le_of_succ_le hm
      have hstep_diff :
          (-2 : ℝ) + ∑ j ∈ Finset.Ico 1 k,
            4 * (-1 : ℝ) ^ (j + 1) *
              (max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) - max 0 ((m : ℝ) - (j : ℝ))) =
          -2 * (-1 : ℝ) ^ m := by
        have hterm : ∀ j ∈ Finset.Ico 1 k,
            max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) - max 0 ((m : ℝ) - (j : ℝ)) =
              if j ≤ m then 1 else 0 := by
          intro j _
          by_cases hjm : j ≤ m
          · rw [if_pos hjm]
            have h1 : (0 : ℝ) ≤ (m : ℝ) - (j : ℝ) := by
              linarith [(Nat.cast_le (α := ℝ)).mpr hjm]
            rw [max_eq_right (by push_cast; linarith), max_eq_right h1]; push_cast; ring
          · rw [if_neg hjm]
            have hjgt : m + 1 ≤ j := Nat.lt_of_not_ge hjm
            have h1 : ((m + 1 : ℕ) : ℝ) - (j : ℝ) ≤ 0 := by
              have hle : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := (Nat.cast_le (α := ℝ)).mpr hjgt
              linarith
            have h2 : (m : ℝ) - (j : ℝ) ≤ 0 := by push_cast at h1; linarith
            rw [max_eq_left h1, max_eq_left h2, sub_self]
        calc (-2 : ℝ) + ∑ j ∈ Finset.Ico 1 k,
                4 * (-1 : ℝ) ^ (j + 1) *
                  (max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) - max 0 ((m : ℝ) - (j : ℝ)))
            = (-2 : ℝ) + ∑ j ∈ Finset.Ico 1 (m + 1), 4 * (-1 : ℝ) ^ (j + 1) := by
                congr 1
                have hconv : ∑ j ∈ Finset.Ico 1 k,
                    4 * (-1 : ℝ) ^ (j + 1) *
                      (max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) - max 0 ((m : ℝ) - (j : ℝ))) =
                  ∑ j ∈ Finset.Ico 1 k, (if j ≤ m then 4 * (-1 : ℝ) ^ (j + 1) else 0) := by
                  refine Finset.sum_congr rfl fun j hj => by
                    rw [hterm j hj, mul_ite, mul_one, mul_zero]
                rw [hconv, ← Finset.sum_filter]
                congr 1; ext j
                simp only [Finset.mem_filter, Finset.mem_Ico]
                omega
          _ = -2 * (-1 : ℝ) ^ m := by
                clear ih hm_le hterm
                induction m with
                | zero => simp
                | succ t iht =>
                    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ t + 1)]
                    have hval : 4 * (-1 : ℝ) ^ (t + 1 + 1) = 4 * (-1 : ℝ) ^ t := by
                      rw [show t + 1 + 1 = t + 2 by omega, pow_add]; norm_num
                    rw [← add_assoc, iht (by omega), hval, pow_succ]; ring
      have hsub := ih hm_le
      have hmax_m : max 0 (m : ℝ) = (m : ℝ) := max_eq_right (Nat.cast_nonneg m)
      have hmax_m1 : max 0 ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by
        push_cast; exact max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hdiff_eq :
          (1 - 2 * max 0 ((m + 1 : ℕ) : ℝ) +
            ∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) *
              max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ))) -
          (1 - 2 * max 0 (m : ℝ) +
            ∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) *
              max 0 ((m : ℝ) - (j : ℝ))) =
          (-2 : ℝ) + ∑ j ∈ Finset.Ico 1 k,
            4 * (-1 : ℝ) ^ (j + 1) *
              (max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) - max 0 ((m : ℝ) - (j : ℝ))) := by
        rw [hmax_m, hmax_m1]
        calc _ = (-2 : ℝ) + (∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) *
                  max 0 (((m + 1 : ℕ) : ℝ) - (j : ℝ)) -
                ∑ j ∈ Finset.Ico 1 k, 4 * (-1 : ℝ) ^ (j + 1) *
                  max 0 ((m : ℝ) - (j : ℝ))) := by ring
          _ = _ := by
              rw [← Finset.sum_sub_distrib]
              congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hstep_diff] at hdiff_eq
      rw [pow_succ]; linarith

/-- **M06 Theorem 5 (`M-5` Exact Width-`|S|` Depth-2 ReLU Representation of Parity)**:
Every compositional parity `χ_S` (`S ⊆ Fin d`) is represented with **EXACT zero error** on all
`2^d` hypercube points by a standard 2-layer ReLU MLP using only `|S| ≤ d` hidden neurons! -/
theorem two_layer_relu_exact_parity {d : ℕ} (S : Finset (Fin d)) (x : Fin d → Bool) :
    reluParityNet S x = walshChi S x := by
  rcases negCountReal_eq_nat S x with ⟨hcnt, hchi⟩
  have hle : (S.filter (fun i => x i = false)).card ≤ S.card := Finset.card_filter_le _ _
  unfold reluParityNet
  rw [hcnt, hchi]
  exact reluParityPoly_eq_negOnePow S.card _ hle

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **M06 Concrete Witnesses**:
1. **Non-diagonal `2 × 2` 2-step linear attention = 2-step preconditioned GD** (`Q = [[1,1],[0,1]]`,
   `K = [[1,0],[1,1]]`, so `P = Qᵀ K = [[1,0],[2,1]]` is non-symmetric and non-diagonal!);
2. **Anisotropic covariance `Σ = diag(100, 1)`, `Σ_w = I₂` (`n → ∞`)**: optimal preconditioned
   attention `P* = Σ⁻¹` achieves exact **`0`** risk, whereas ANY unpreconditioned scalar GD
   `P = η I₂` suffers risk **`≥ 980100 / 1000001 > 98 / 100`**;
3. **Exponential depth separation at `d = 6` (`2⁶ = 64` parity targets)**: ANY fixed linear/kernel
   feature map of dimension `r ≤ 31` suffers average MSE **`> 1/2`** across the 64 targets,
   while the depth-2 ReLU MLP uses at most **`6`** neurons and achieves exact **`0`** error on
   every single input of every single target! -/
theorem iclAndHierarchy_m06_witnesses :
    -- 1. Non-diagonal 2-step stacked linear attention = 2-step preconditioned GD
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let K : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
     let x : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
     let y : Fin 2 → ℝ := ![1, 1]
     let xq : Fin 2 → ℝ := ![1, 1]
     let w₂ := (iclPrecondGD (Qᵀ * K) x y)^[2] 0
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(w₂ ⬝ᵥ xq) ∧
     w₂ = ![3 / 4, 7 / 4] ∧
     ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) = -(5 / 2)) ∧
    -- 2. Anisotropic Σ = diag(100, 1), Σ_w = I₂ (n → ∞): R(Σ⁻¹) = 0 vs R(η I) ≥ 980100/1000001
    (let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![100, 1]
     let SigmaW : Matrix (Fin 2) (Fin 2) ℝ := 1
     let M_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW * SigmaM
     let C_inf : Matrix (Fin 2) (Fin 2) ℝ := SigmaM * SigmaW
     iclRisk SigmaM SigmaW M_inf C_inf (Matrix.diagonal ![1 / 100, 1]) = 0 ∧
     ∀ η : ℝ, (980100 / 1000001 : ℝ) ≤
       iclRisk SigmaM SigmaW M_inf C_inf (η • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
    -- 3. d = 6 exponential depth separation (64 parity targets: r ≤ 31 → avg MSE > 1/2 vs width ≤ 6 exact)
    ((∀ (r : ℕ), r ≤ 31 →
        ∀ (φ : (Fin 6 → Bool) → Fin r → ℝ) (W : Finset (Fin 6) → Fin r → ℝ),
          (1 / 2 : ℝ) < (64 : ℝ)⁻¹ *
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin 6))),
              cubeMean (fun x => (walshChi S x - W S ⬝ᵥ φ x) ^ 2)) ∧
     (∀ S : Finset (Fin 6),
        S.card ≤ 6 ∧ ∀ x : Fin 6 → Bool, reluParityNet S x = walshChi S x)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Witness 1: exact 2-step calculation
    intro Q K x y xq w₂
    have h1 := stacked_linear_attention_eq_k_step_precond_gd Q K x y xq 2
    have hout : ((linAttnStep Q K)^[2] (embedPrompt x y xq 0)) (Sum.inr ()) (Sum.inr ()) =
        -(w₂ ⬝ᵥ xq) := by
      have := congr_fun (congr_fun h1 (Sum.inr ())) (Sum.inr ())
      simpa [embedPrompt, w₂] using this
    have hw2 : w₂ = ![3 / 4, 7 / 4] := by
      have hP : Qᵀ * K = ![![1, 0], ![2, 1]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Q, K, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] <;> norm_num
      have hw1 : iclPrecondGD (Qᵀ * K) x y 0 = ![1 / 2, 3 / 2] := by
        rw [hP]; ext i; fin_cases i <;>
          simp [iclPrecondGD, iclGrad, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
          norm_num
      have hstep : w₂ = iclPrecondGD (Qᵀ * K) x y ![1 / 2, 3 / 2] := by
        dsimp only [w₂]
        rw [Function.iterate_succ_apply', Function.iterate_one, hw1]
      rw [hstep, hP]
      ext i; fin_cases i <;>
        simp [iclPrecondGD, iclGrad, x, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    refine ⟨hout, hw2, ?_⟩
    rw [hout, hw2]
    simp [xq, dotProduct, Fin.sum_univ_two]; norm_num
  · -- Witness 2: anisotropic risk separation
    intro SigmaM SigmaW M_inf C_inf
    refine ⟨?_, ?_⟩
    · simp [iclRisk, SigmaM, SigmaW, M_inf, C_inf, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]
    · intro η
      have hval : iclRisk SigmaM SigmaW M_inf C_inf (η • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
          100 * (100 * η - 1) ^ 2 + (η - 1) ^ 2 := by
        simp [iclRisk, SigmaM, SigmaW, M_inf, C_inf, Matrix.trace, Matrix.diag,
          Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply, Fin.sum_univ_two]
        ring
      rw [hval]
      nlinarith [sq_nonneg (1000001 * η - 10001)]
  · -- Witness 3: d = 6 exponential depth separation
    refine ⟨?_, ?_⟩
    · intro r hr φ W
      have hlb := kernel_rank_lower_bound_walsh (Finset.univ : Finset (Finset (Fin 6))) φ W
      have hcard : (Finset.univ : Finset (Finset (Fin 6))).card = 64 := by
        simp [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [hcard] at hlb
      push_cast at hlb
      have hr' : (r : ℝ) ≤ 31 := by exact_mod_cast hr
      linarith
    · intro S
      exact ⟨by simpa using Finset.card_le_univ S, two_layer_relu_exact_parity S⟩

end TheoryLab.NNSubRiemannian
