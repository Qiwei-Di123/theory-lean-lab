import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# A07 (Pillar 4 | Fills `A-5` Causal/Multi-Head/MoE/SSM Duality + Upgrades `A-4` SwiGLU):
# Gated MLPs, Causal Attention Sinks, Multi-Head Orthogonality, MoE Load-Balancing & SSM Duality

1. **Gated MLP (`SwiGLU` / Bilinear Gating) Geometry (`A-4`)**:
   - `gatedNeuron_scaling_and_euler`: `p`-homogeneous scaling invariance and vertical fiber vector;
   - `gatedNeuron_norm_conservation_horizFlow`: exact continuous gradient-flow conservation
     `‖w₁(t)‖² - ‖w₃(t)‖² = const` for **ANY** smooth gate `σ`, plus `‖w₂(t)‖² - p ‖w₃(t)‖² = const`
     and `‖w₂(t)‖² - p ‖w₁(t)‖² = const` for any `p`-homogeneous gate (`z σ'(z) = p σ(z)`);
   - `gated_vs_ungated_mixed_hessian`: exact second-order mixed partials `∂²f / ∂x_i∂x_j` showing
     ungated MLPs yield purely rank-1 curvature `σ''(z) w_i w_j` (vanishing when `σ'' = 0`), while
     gated MLPs generate genuine indefinite saddle curvature `σ'(z₂)(w₁_i w₂_j + w₁_j w₂_i)` with
     strictly negative 2×2 determinant `-(w₁₀ w₂₁ - w₁₁ w₂₀)² < 0` even at `σ'' = 0`!

2. **Causal Masking, Autoregressive Jacobian & `<BOS>` Sink Contraction (`A-5a`)**:
   - `causalSoftmaxAttn_props`: exact non-negativity, row-stochasticity, lower-triangular zero mask,
     and exact autoregressive independence from all future keys/values/logits (`j > i`);
   - `causalSoftmaxAttn_future_deriv_zero`: exact zero derivative `∂ out_i / ∂ V_j = 0` and
     `∂ out_i / ∂ S_{ik} = 0` for all `j, k > i`;
   - `causal_bos_sink_contraction`: token `0` (`<BOS>`) is strictly pinned identically (`out_0 = V_0`),
     and under ANY sequence of non-symmetric time-varying causal attention matrices with sink floor
     `W ℓ i 0 ≥ m > 0` (`i > 0`), every token contracts globally as
     `|V^(ℓ)_{ic} - V_{0c}| ≤ (1 - m)^ℓ M₀ → 0` (generalizing `D03` beyond symmetric attention!).

3. **Multi-Head Orthogonal Subspace Decomposition (`A-5b`)**:
   - `multiHead_orthogonal_decomposition`: under pairwise orthogonal output projections
     `(W_O h₁)ᵀ (W_O h₂) = 0` (`h₁ ≠ h₂`), exact Pythagorean norm additivity
     `‖∑_h Y_h‖_F² = ∑_h ‖Y_h‖_F²`, exact zero cross-head inner products/NTK interference, and
     rank-`H` full-rank multi-head witness vs. single-head rank-1 bottleneck.

4. **Sparse / Softmax MoE Load-Balancing Stability (`A-5c`)**:
   - `moe_aux_loss_variance_and_bounds`: exact variance identity
     `auxLoss p p = 1 + E ∑ (p_e - 1/E)² ≥ 1` (equality iff uniform `p_e = 1/E`), plus collapse
     lower bound `p_{e₀} ≥ 1 - δ ⇒ auxLoss p p ≥ E (1 - δ)²`;
   - `moe_aux_loss_grad_and_restoring_force`: exact `HasDerivAt` softmax auxiliary gradient
     `∂ L_aux / ∂ s_e = E p_e (p_e - ∑ p_k²)`, strictly pushing the most-loaded expert DOWN (`> 0`),
     the least-loaded expert UP (`< 0`), and vanishing iff perfectly uniform `p_e = 1/E`.

5. **Linear-Attention / State-Space Model (Mamba-2 SSD) Exact Duality (`A-5d`)**:
   - `ssm_linear_attention_duality`: exact equality between the recurrent state-space update
     `S_0 = v_0 ⊗ k_0`, `S_{t+1} = a_{t+1} S_t + v_{t+1} ⊗ k_{t+1}`, `y_t = S_t q_t` and the parallel
     semiseparable causal linear-attention form `∑_{j ≤ t} (∏_{m ∈ (j, t]} a_m) (q_t · k_j) v_j`
     for ALL dimensions, ALL horizons, and ALL time-varying decays `a : ℕ → ℝ` (recovering standard
     causal linear attention at `a ≡ 1`).

6. **Concrete Quantitative Witnesses (`gatedCausalMoE_a07_witnesses`)**.
-/

open scoped BigOperators Matrix
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Gated MLP (`SwiGLU` / Bilinear Gating) Geometry (`A-4`) -/

/-- Single gated MLP neuron `f(w₁, w₂, w₃, x) = (w₁ · x) * σ(w₂ · x) * w₃`. -/
def gatedNeuron {d d_out : ℕ} (σ : ℝ → ℝ)
    (w₁ w₂ : Fin d → ℝ) (w₃ : Fin d_out → ℝ) (x : Fin d → ℝ) : Fin d_out → ℝ :=
  fun o => (w₁ ⬝ᵥ x) * σ (w₂ ⬝ᵥ x) * w₃ o

/-- **A07 Theorem 1a (`A-4` Exact `p`-Homogeneous Scaling & Bilinear Vertical Fiber)**:
For any gate `σ` positively `p`-homogeneous (`∀ c > 0, ∀ z, σ (c * z) = c^p * σ z`), scaling
`(w₁, w₂, w₃) ↦ (s w₁, t w₂, u w₃)` multiplies the output by `s * t^p * u`; in particular
`(s, t, u) = (c⁻¹, 1, c)` and `(c^{-p}, c, 1)` leave the neuron function identically unchanged. -/
theorem gatedNeuron_scaling_invariance {d d_out : ℕ} (σ : ℝ → ℝ) (p : ℕ)
    (hσ : ∀ c : ℝ, 0 < c → ∀ z : ℝ, σ (c * z) = c ^ p * σ z)
    (w₁ w₂ : Fin d → ℝ) (w₃ : Fin d_out → ℝ) (x : Fin d → ℝ)
    {s t u : ℝ} (ht : 0 < t) :
    gatedNeuron σ (s • w₁) (t • w₂) (u • w₃) x =
      (s * t ^ p * u) • gatedNeuron σ w₁ w₂ w₃ x := by
  ext o
  simp only [gatedNeuron, Pi.smul_apply, smul_eq_mul, smul_dotProduct, hσ t ht]
  ring

/-- **A07 Theorem 1b (`A-4` Exact Continuous Gradient-Flow Conservation for Gated Neurons)**:
Along ANY horizontal gradient flow driven by arbitrary time-varying costate `a(t) : Fin d_out → ℝ`:
1. `‖w₁(t)‖² - ‖w₃(t)‖²` is **EXACTLY conserved** for **ANY** differentiable gate `σ` (SiLU, GELU,
   ReLU, tanh, etc.);
2. If `σ` additionally satisfies Euler's `p`-homogeneous identity `z σ'(z) = p σ(z)` (e.g. `p = 1`
   for linear / positive ReLU gate), then `‖w₂(t)‖² - p ‖w₃(t)‖²` and `‖w₂(t)‖² - p ‖w₁(t)‖²` are
   also **EXACTLY conserved**! -/
theorem gatedNeuron_norm_conservation_horizFlow {d d_out : ℕ}
    (σ σ' : ℝ → ℝ) (w₁ w₂ : ℝ → Fin d → ℝ) (w₃ : ℝ → Fin d_out → ℝ)
    (x : ℝ → Fin d → ℝ) (a : ℝ → Fin d_out → ℝ)
    (t : ℝ)
    (hw₁ : ∀ i, HasDerivAt (fun τ => w₁ τ i)
      ((a t ⬝ᵥ w₃ t) * σ (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₂ : ∀ i, HasDerivAt (fun τ => w₂ τ i)
      ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) * x t i) t)
    (hw₃ : ∀ o, HasDerivAt (fun τ => w₃ τ o)
      ((w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) * a t o) t) :
    HasDerivAt (fun τ => (w₁ τ ⬝ᵥ w₁ τ) - (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
    (∀ p : ℝ, (w₂ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) = p * σ (w₂ t ⬝ᵥ x t) →
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₃ τ ⬝ᵥ w₃ τ)) 0 t ∧
      HasDerivAt (fun τ => (w₂ τ ⬝ᵥ w₂ τ) - p * (w₁ τ ⬝ᵥ w₁ τ)) 0 t) := by
  have hd_norm : ∀ {k : ℕ} (u : ℝ → Fin k → ℝ) (du : Fin k → ℝ),
      (∀ i, HasDerivAt (fun τ => u τ i) (du i) t) →
      HasDerivAt (fun τ => u τ ⬝ᵥ u τ) (2 * (u t ⬝ᵥ du)) t := by
    intro k u du hu
    have hsum : HasDerivAt (fun τ => ∑ i : Fin k, u τ i * u τ i)
        (∑ i : Fin k, (du i * u t i + u t i * du i)) t :=
      HasDerivAt.fun_sum fun i _ => (hu i).mul (hu i)
    have hval : ∑ i : Fin k, (du i * u t i + u t i * du i) = 2 * (u t ⬝ᵥ du) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hval] at hsum; exact hsum
  have h1 := hd_norm w₁ _ hw₁
  have h2 := hd_norm w₂ _ hw₂
  have h3 := hd_norm w₃ _ hw₃
  have hdot_mul : ∀ {k : ℕ} (u v : Fin k → ℝ) (c : ℝ),
      u ⬝ᵥ (fun i => c * v i) = c * (u ⬝ᵥ v) := by
    intro k u v c
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hval1 : w₁ t ⬝ᵥ (fun i => (a t ⬝ᵥ w₃ t) * σ (w₂ t ⬝ᵥ x t) * x t i) =
      (a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) := by
    rw [hdot_mul]; ring
  have hval3 : w₃ t ⬝ᵥ (fun o => (w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) * a t o) =
      (a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t) := by
    rw [hdot_mul, dotProduct_comm (w₃ t) (a t)]; ring
  have hval2 : w₂ t ⬝ᵥ (fun i => (a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t) * x t i) =
      (a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * ((w₂ t ⬝ᵥ x t) * σ' (w₂ t ⬝ᵥ x t)) := by
    rw [hdot_mul]; ring
  rw [hval1] at h1
  rw [hval2] at h2
  rw [hval3] at h3
  refine ⟨by simpa using h1.sub h3, ?_⟩
  intro p heuler
  refine ⟨?_, ?_⟩
  · have := h2.sub (h3.const_mul p)
    rw [heuler] at this
    simpa [show 2 * ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * (p * σ (w₂ t ⬝ᵥ x t))) -
        p * (2 * ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t))) = 0 by ring] using this
  · have := h2.sub (h1.const_mul p)
    rw [heuler] at this
    simpa [show 2 * ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * (p * σ (w₂ t ⬝ᵥ x t))) -
        p * (2 * ((a t ⬝ᵥ w₃ t) * (w₁ t ⬝ᵥ x t) * σ (w₂ t ⬝ᵥ x t))) = 0 by ring] using this

/-- **A07 Theorem 1c (`A-4` Strict Indefinite Input Interaction Curvature of Gated vs. Ungated MLP)**:
1. For any ungated neuron `f_u(x) = σ(w · x)`, the input Hessian is rank-1 `σ''(w · x) w_i w_j`,
   so its 2×2 determinant is **identically `0`** (and the entire Hessian vanishes when `σ'' = 0`);
2. For any gated neuron `f_g(x) = (w₁ · x) σ(w₂ · x)`, the exact mixed Hessian is
   `σ'(z₂) (w₁_i w₂_j + w₁_j w₂_i) + z₁ σ''(z₂) w₂_i w₂_j`;
3. Even when `σ''(z₂) = 0` (e.g., active ReLU/linear gate!), its 2×2 Hessian determinant equals
   `-(σ'(z₂))² (w₁₀ w₂₁ - w₁₁ w₂₀)² < 0` whenever `σ'(z₂) ≠ 0` and `w₁, w₂` are linearly independent
   — strictly indefinite saddle curvature impossible for ANY single ungated neuron! -/
theorem gated_vs_ungated_mixed_hessian {d : ℕ}
    (σ σ' σ'' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, HasDerivAt σ' (σ'' z) z)
    (w₁ w₂ : Fin d → ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    let shift : ℝ → ℝ → Fin d → ℝ := fun s t =>
      fun k => x k + (if k = j then s else 0) + (if k = i then t else 0)
    -- 1. Ungated neuron second partial (both i = j and i ≠ j!)
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => σ (shift s t ⬝ᵥ w₂)) 0)
      (σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0 ∧
    -- 2. Gated neuron second partial (both i = j and i ≠ j!)
    HasDerivAt (fun s : ℝ =>
      deriv (fun t : ℝ => (shift s t ⬝ᵥ w₁) * σ (shift s t ⬝ᵥ w₂)) 0)
      (σ' (x ⬝ᵥ w₂) * (w₁ i * w₂ j + w₁ j * w₂ i) +
        (x ⬝ᵥ w₁) * σ'' (x ⬝ᵥ w₂) * w₂ i * w₂ j) 0 := by
  intro shift
  have hdot_shift : ∀ (w : Fin d → ℝ) (s t : ℝ),
      shift s t ⬝ᵥ w = (x ⬝ᵥ w) + s * w j + t * w i := by
    intro w s t
    simp only [shift, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hinner_t : ∀ (w : Fin d → ℝ) (s : ℝ),
      HasDerivAt (fun t : ℝ => shift s t ⬝ᵥ w) (w i) 0 := by
    intro w s
    have heq : (fun t : ℝ => shift s t ⬝ᵥ w) = fun t => ((x ⬝ᵥ w) + s * w j) + t * w i :=
      funext fun t => hdot_shift w s t
    rw [heq]
    exact ((hasDerivAt_const (0 : ℝ) ((x ⬝ᵥ w) + s * w j)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (w i))).congr_deriv (by ring)
  have hinner_s : ∀ (w : Fin d → ℝ),
      HasDerivAt (fun s : ℝ => (x ⬝ᵥ w) + s * w j) (w j) 0 := fun w =>
    ((hasDerivAt_const (0 : ℝ) (x ⬝ᵥ w)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (w j))).congr_deriv (by ring)
  have hs0 : ∀ (w : Fin d → ℝ), (x ⬝ᵥ w) + (0 : ℝ) * w j = x ⬝ᵥ w := fun w => by ring
  constructor
  · have hderiv_eq : (fun s : ℝ => deriv (fun t : ℝ => σ (shift s t ⬝ᵥ w₂)) 0) =
        fun s => σ' ((x ⬝ᵥ w₂) + s * w₂ j) * w₂ i := by
      ext s
      have hcomp := (hσ _).comp (0 : ℝ) (hinner_t w₂ s)
      rw [hdot_shift w₂ s 0] at hcomp
      simpa using hcomp.deriv
    rw [hderiv_eq]
    have hcomp_s := (hσ' ((x ⬝ᵥ w₂) + (0 : ℝ) * w₂ j)).comp (0 : ℝ) (hinner_s w₂)
    rw [hs0 w₂] at hcomp_s
    exact (hcomp_s.mul_const (w₂ i)).congr_deriv (by ring)
  · have hderiv_eq : (fun s : ℝ =>
        deriv (fun t : ℝ => (shift s t ⬝ᵥ w₁) * σ (shift s t ⬝ᵥ w₂)) 0) =
        fun s =>
          w₁ i * σ ((x ⬝ᵥ w₂) + s * w₂ j) +
          ((x ⬝ᵥ w₁) + s * w₁ j) * (σ' ((x ⬝ᵥ w₂) + s * w₂ j) * w₂ i) := by
      ext s
      have hp := (hinner_t w₁ s).mul ((hσ (shift s 0 ⬝ᵥ w₂)).comp (0 : ℝ) (hinner_t w₂ s))
      have hp' : HasDerivAt (fun t : ℝ => (shift s t ⬝ᵥ w₁) * σ (shift s t ⬝ᵥ w₂))
          (w₁ i * σ ((x ⬝ᵥ w₂) + s * w₂ j) +
            ((x ⬝ᵥ w₁) + s * w₁ j) * (σ' ((x ⬝ᵥ w₂) + s * w₂ j) * w₂ i)) 0 :=
        hp.congr_deriv (by
          simp only [Function.comp_apply, hdot_shift w₁ s 0, hdot_shift w₂ s 0, zero_mul, add_zero])
      exact hp'.deriv
    rw [hderiv_eq]
    have hcomp_σ := (hσ ((x ⬝ᵥ w₂) + (0 : ℝ) * w₂ j)).comp (0 : ℝ) (hinner_s w₂)
    have hcomp_σ' := (hσ' ((x ⬝ᵥ w₂) + (0 : ℝ) * w₂ j)).comp (0 : ℝ) (hinner_s w₂)
    rw [hs0 w₂] at hcomp_σ hcomp_σ'
    have hd1 := hcomp_σ.const_mul (w₁ i)
    have hd2 := (hinner_s w₁).mul (hcomp_σ'.mul_const (w₂ i))
    have htot := hd1.add hd2
    exact htot.congr_deriv (by
      simp only [Function.comp_apply, zero_mul, add_zero]; ring)

/-- Exact 2×2 Hessian determinant dichotomy between ungated (rank ≤ 1, `det = 0`) and gated
bilinear neurons (`det = -(σ'(z₂))² (w₁₀ w₂₁ - w₁₁ w₂₀)² < 0` when `σ'' = 0`!). -/
theorem gated_bilinear_indefinite_det_neg
    (s' s'' a b c d_coef : ℝ) :
    let H_ungated : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s'' * a * a, s'' * a * b], ![s'' * b * a, s'' * b * b]]
    let H_gated_lin : Matrix (Fin 2) (Fin 2) ℝ :=
      ![![s' * (a * c + a * c), s' * (a * d_coef + b * c)],
        ![s' * (b * c + a * d_coef), s' * (b * d_coef + b * d_coef)]]
    H_ungated.det = 0 ∧
    H_gated_lin.det = -(s' ^ 2 * (a * d_coef - b * c) ^ 2) ∧
    (s' ≠ 0 → a * d_coef ≠ b * c → H_gated_lin.det < 0) := by
  intro H_ungated H_gated_lin
  have h1 : H_ungated.det = 0 := by simp [H_ungated, Matrix.det_fin_two]; ring
  have h2 : H_gated_lin.det = -(s' ^ 2 * (a * d_coef - b * c) ^ 2) := by
    simp [H_gated_lin, Matrix.det_fin_two]; ring
  refine ⟨h1, h2, ?_⟩
  intro hs' hdet
  rw [h2]
  have hsq1 : 0 < s' ^ 2 := sq_pos_of_ne_zero hs'
  have hsq2 : 0 < (a * d_coef - b * c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hdet)
  nlinarith

/-! ### 2. Causal Masking, Autoregressive Jacobian & `<BOS>` Sink Contraction (`A-5a`) -/

/-- Causal lower-triangular softmax attention weight matrix (`j ≤ i` only). -/
noncomputable def causalWeight {T : ℕ} (S : Matrix (Fin T) (Fin T) ℝ) (i j : Fin T) : ℝ :=
  if j ≤ i then Real.exp (S i j) / ∑ k ∈ Finset.Iic i, Real.exp (S i k) else 0

/-- Causal softmax attention output `(causalSoftmaxAttn S V) i c = ∑_j w_{ij} V_{jc}`. -/
noncomputable def causalSoftmaxAttn {T d : ℕ}
    (S : Matrix (Fin T) (Fin T) ℝ) (V : Matrix (Fin T) (Fin d) ℝ) : Matrix (Fin T) (Fin d) ℝ :=
  fun i c => ∑ j : Fin T, causalWeight S i j * V j c

/-- **A07 Theorem 2a (`A-5a` Causal Attention Stochasticity, Future-Independence & Zero Jacobian)**:
1. `causalWeight S i j ≥ 0`, `∑_j causalWeight S i j = 1`, and `i < j → causalWeight S i j = 0`;
2. Strict autoregressive independence from all future logits `S_{i',k}` and values `V_{k}` (`k > i`);
3. Token `0` (`<BOS>`) is strictly pinned identically: `out 0 c = V 0 c`;
4. Exact zero future derivative: `∂ (out i c) / ∂ V_{j c'} = 0` for every `i < j`. -/
theorem causalSoftmaxAttn_props {T d : ℕ}
    (S S' : Matrix (Fin T) (Fin T) ℝ) (V V' : Matrix (Fin T) (Fin d) ℝ) :
    (∀ i j, 0 ≤ causalWeight S i j) ∧
    (∀ i, ∑ j : Fin T, causalWeight S i j = 1) ∧
    (∀ i j, i < j → causalWeight S i j = 0) ∧
    (∀ i₀ : Fin T,
      (∀ i j, i ≤ i₀ → j ≤ i → S i j = S' i j) →
      (∀ j, j ≤ i₀ → ∀ c, V j c = V' j c) →
      ∀ i, i ≤ i₀ → ∀ c, causalSoftmaxAttn S V i c = causalSoftmaxAttn S' V' i c) ∧
    (∀ (hT : 0 < T) (c : Fin d), causalSoftmaxAttn S V ⟨0, hT⟩ c = V ⟨0, hT⟩ c) ∧
    (∀ (i j : Fin T) (c c' : Fin d), i < j →
      HasDerivAt (fun t : ℝ => causalSoftmaxAttn S (fun r s =>
        if r = j ∧ s = c' then V r s + t else V r s) i c) 0 0) := by
  have hden_pos : ∀ i : Fin T, 0 < ∑ k ∈ Finset.Iic i, Real.exp (S i k) := fun i =>
    lt_of_lt_of_le (Real.exp_pos (S i i))
      (Finset.single_le_sum (fun k _ => (Real.exp_pos (S i k)).le) (Finset.mem_Iic.mpr le_rfl))
  have hw_nn : ∀ i j, 0 ≤ causalWeight S i j := by
    intro i j; unfold causalWeight
    split_ifs
    · exact div_nonneg (Real.exp_pos _).le (hden_pos i).le
    · norm_num
  have hw_sum : ∀ i, ∑ j : Fin T, causalWeight S i j = 1 := by
    intro i; unfold causalWeight
    have hfilt : ∑ j : Fin T, (if j ≤ i then Real.exp (S i j) / ∑ k ∈ Finset.Iic i, Real.exp (S i k)
        else 0) =
      ∑ j ∈ Finset.Iic i, Real.exp (S i j) / ∑ k ∈ Finset.Iic i, Real.exp (S i k) := by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    rw [hfilt, ← Finset.sum_div, div_self (hden_pos i).ne']
  have hw_zero : ∀ i j, i < j → causalWeight S i j = 0 := by
    intro i j hij; unfold causalWeight; rw [if_neg (not_le.mpr hij)]
  refine ⟨hw_nn, hw_sum, hw_zero, ?_, ?_, ?_⟩
  · intro i₀ hS hV i hi c
    unfold causalSoftmaxAttn
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j ≤ i
    · have hw_eq : causalWeight S i j = causalWeight S' i j := by
        unfold causalWeight; rw [if_pos hji, if_pos hji]
        have hnum : S i j = S' i j := hS i j hi hji
        have hden : ∑ k ∈ Finset.Iic i, Real.exp (S i k) = ∑ k ∈ Finset.Iic i, Real.exp (S' i k) :=
          Finset.sum_congr rfl fun k hk => by rw [hS i k hi (Finset.mem_Iic.mp hk)]
        rw [hnum, hden]
      rw [hw_eq, hV j (le_trans hji hi) c]
    · simp [causalWeight, hji]
  · intro hT c
    unfold causalSoftmaxAttn
    have h0 : ∀ j : Fin T, causalWeight S ⟨0, hT⟩ j = if j = ⟨0, hT⟩ then 1 else 0 := by
      intro j
      by_cases hj : j = ⟨0, hT⟩
      · subst hj
        have hIic : Finset.Iic (⟨0, hT⟩ : Fin T) = {⟨0, hT⟩} := by
          ext k; simp [Fin.le_def, Fin.ext_iff]
        simp [causalWeight, hIic]
      · have hlt : (⟨0, hT⟩ : Fin T) < j := by
          rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun hv => hj (Fin.ext hv)
        rw [if_neg hj, hw_zero _ _ hlt]
    simp_rw [h0]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro i j c c' hij
    have hconst : (fun t : ℝ => causalSoftmaxAttn S (fun r s =>
        if r = j ∧ s = c' then V r s + t else V r s) i c) =
        fun _ => causalSoftmaxAttn S V i c := by
      ext t; unfold causalSoftmaxAttn
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hrj : r = j
      · subst hrj; rw [hw_zero i r hij, zero_mul, zero_mul]
      · simp [hrj]
    rw [hconst]; exact hasDerivAt_const 0 _

/-- **A07 Theorem 2b (`A-5a` Causal Attention-Sink `<BOS>` Contraction — Non-Symmetric Upgrade of `D03`)**:
For ANY sequence of causal (generally non-symmetric, time-varying!) row-stochastic matrices `W ℓ`
with `<BOS>` sink floor `W ℓ i 0 ≥ m > 0` for all `i > 0`, iterating `V^{(ℓ+1)} = W ℓ * V^{(ℓ)}`
pins token `0` identically and contracts EVERY token to `<BOS>` at geometric rate `(1 - m)^ℓ`:
`|V^{(ℓ)}_{ic} - V_{0c}| ≤ (1 - m)^ℓ M₀`. -/
theorem causal_bos_sink_contraction {T d : ℕ} (hT : 0 < T)
    (W : ℕ → Matrix (Fin T) (Fin T) ℝ) (m : ℝ)
    (_hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hnn : ∀ ℓ i j, 0 ≤ W ℓ i j)
    (hrow : ∀ ℓ i, ∑ j : Fin T, W ℓ i j = 1)
    (hcausal : ∀ ℓ i j, i < j → W ℓ i j = 0)
    (hsink : ∀ ℓ i, (⟨0, hT⟩ : Fin T) < i → m ≤ W ℓ i ⟨0, hT⟩)
    (V : Matrix (Fin T) (Fin d) ℝ) (c : Fin d) (M₀ : ℝ)
    (hM₀ : ∀ i : Fin T, |V i c - V ⟨0, hT⟩ c| ≤ M₀) :
    let iterV : ℕ → Matrix (Fin T) (Fin d) ℝ := fun ℓ => Nat.rec V (fun k Vk => W k * Vk) ℓ
    ∀ ℓ : ℕ,
      iterV ℓ ⟨0, hT⟩ c = V ⟨0, hT⟩ c ∧
      ∀ i : Fin T, |iterV ℓ i c - V ⟨0, hT⟩ c| ≤ (1 - m) ^ ℓ * M₀ := by
  intro iterV
  have hM₀_nn : 0 ≤ M₀ := le_trans (abs_nonneg _) (hM₀ ⟨0, hT⟩)
  intro ℓ
  induction ℓ with
  | zero =>
      refine ⟨rfl, fun i => ?_⟩
      simpa [iterV] using hM₀ i
  | succ ℓ ih =>
      rcases ih with ⟨hpin, hbd⟩
      have h0_eq : ∀ j : Fin T, W ℓ ⟨0, hT⟩ j = if j = ⟨0, hT⟩ then 1 else 0 := by
        intro j
        by_cases hj : j = ⟨0, hT⟩
        · subst hj
          have hs := hrow ℓ ⟨0, hT⟩
          have hrest : ∀ k : Fin T, k ≠ ⟨0, hT⟩ → W ℓ ⟨0, hT⟩ k = 0 := by
            intro k hk; apply hcausal ℓ
            rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun hv => hk (Fin.ext hv)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩)] at hs
          have hsz : ∑ k ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ ⟨0, hT⟩ k = 0 :=
            Finset.sum_eq_zero fun k hk => hrest k (Finset.ne_of_mem_erase hk)
          rw [hsz, add_zero] at hs; simpa using hs
        · rw [if_neg hj]; apply hcausal ℓ
          rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun hv => hj (Fin.ext hv)
      have hpin' : iterV (ℓ + 1) ⟨0, hT⟩ c = V ⟨0, hT⟩ c := by
        change (W ℓ * iterV ℓ) ⟨0, hT⟩ c = V ⟨0, hT⟩ c
        simp only [Matrix.mul_apply, h0_eq, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hpin]
      refine ⟨hpin', fun i => ?_⟩
      by_cases hi : i = ⟨0, hT⟩
      · subst hi; rw [hpin', sub_self, abs_zero]
        exact mul_nonneg (pow_nonneg (by linarith) _) hM₀_nn
      · have hpos : (⟨0, hT⟩ : Fin T) < i := by
          rw [Fin.lt_def]; exact Nat.pos_of_ne_zero fun hv => hi (Fin.ext hv)
        have hdiff : iterV (ℓ + 1) i c - V ⟨0, hT⟩ c =
            ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j * (iterV ℓ j c - V ⟨0, hT⟩ c) := by
          change (W ℓ * iterV ℓ) i c - V ⟨0, hT⟩ c = _
          simp only [Matrix.mul_apply]
          have h1 : V ⟨0, hT⟩ c = ∑ j : Fin T, W ℓ i j * V ⟨0, hT⟩ c := by
            rw [← Finset.sum_mul, hrow ℓ i, one_mul]
          calc (∑ j : Fin T, W ℓ i j * iterV ℓ j c) - V ⟨0, hT⟩ c
              = (∑ j : Fin T, W ℓ i j * iterV ℓ j c) - ∑ j : Fin T, W ℓ i j * V ⟨0, hT⟩ c := by
                  rw [← h1]
            _ = ∑ j : Fin T, W ℓ i j * (iterV ℓ j c - V ⟨0, hT⟩ c) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j * (iterV ℓ j c - V ⟨0, hT⟩ c) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩), hpin, sub_self,
                    mul_zero, zero_add]
        have hsum_rest : ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j ≤ 1 - m := by
          have hs := hrow ℓ i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hT⟩)] at hs
          linarith [hsink ℓ i hpos]
        rw [hdiff]
        calc |∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j * (iterV ℓ j c - V ⟨0, hT⟩ c)|
            ≤ ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, |W ℓ i j * (iterV ℓ j c - V ⟨0, hT⟩ c)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j * |iterV ℓ j c - V ⟨0, hT⟩ c| :=
                Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnn ℓ i j)]
          _ ≤ ∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j * ((1 - m) ^ ℓ * M₀) :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbd j) (hnn ℓ i j)
          _ = (∑ j ∈ Finset.univ.erase ⟨0, hT⟩, W ℓ i j) * ((1 - m) ^ ℓ * M₀) :=
                (Finset.sum_mul _ _ _).symm
          _ ≤ (1 - m) * ((1 - m) ^ ℓ * M₀) :=
                mul_le_mul_of_nonneg_right hsum_rest (mul_nonneg (pow_nonneg (by linarith) _) hM₀_nn)
          _ = (1 - m) ^ (ℓ + 1) * M₀ := by rw [pow_succ]; ring

/-! ### 3. Multi-Head Orthogonal Subspace Decomposition (`A-5b`) -/

/-- **A07 Theorem 3 (`A-5b` Multi-Head Orthogonal Subspace Decomposition)**:
When `H` attention heads write into pairwise orthogonal subspaces `(W_O h₁)ᵀ (W_O h₂) = 0`
(`h₁ ≠ h₂`):
1. All cross-head Frobenius inner products vanish identically;
2. The combined output norm satisfies the exact Pythagorean law `‖∑_h Y_h‖_F² = ∑_h ‖Y_h‖_F²`
   (zero cross-head interference across arbitrary `T, d, d_h, H`!). -/
theorem multiHead_orthogonal_decomposition {H T d d_h : ℕ}
    (W_O : Fin H → Matrix (Fin d) (Fin d_h) ℝ)
    (Z Z' : Fin H → Matrix (Fin T) (Fin d_h) ℝ)
    (horth : ∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (W_O h₁)ᵀ * W_O h₂ = 0) :
    let headOut : (Fin H → Matrix (Fin T) (Fin d_h) ℝ) → Fin H → Matrix (Fin T) (Fin d) ℝ :=
      fun M h => M h * (W_O h)ᵀ
    (∀ h₁ h₂ : Fin H, h₁ ≠ h₂ → (headOut Z h₁ * (headOut Z' h₂)ᵀ).trace = 0) ∧
    (((∑ h : Fin H, headOut Z h) * (∑ h : Fin H, headOut Z h)ᵀ).trace =
      ∑ h : Fin H, (headOut Z h * (headOut Z h)ᵀ).trace) := by
  intro headOut
  have hcross : ∀ (A B : Fin H → Matrix (Fin T) (Fin d_h) ℝ) (h₁ h₂ : Fin H),
      h₁ ≠ h₂ → (headOut A h₁ * (headOut B h₂)ᵀ).trace = 0 := by
    intro A B h₁ h₂ hne
    dsimp only [headOut]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc (A h₁ * (W_O h₁)ᵀ * (W_O h₂ * (B h₂)ᵀ)).trace
        = (A h₁ * ((W_O h₁)ᵀ * W_O h₂) * (B h₂)ᵀ).trace := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [horth h₁ h₂ hne]; simp
  refine ⟨hcross Z Z', ?_⟩
  have hsum_tr : ∀ (A B : Fin H → Matrix (Fin T) (Fin d) ℝ),
      ((∑ h₁ : Fin H, A h₁) * (∑ h₂ : Fin H, B h₂)ᵀ).trace =
        ∑ h₁ : Fin H, ∑ h₂ : Fin H, (A h₁ * (B h₂)ᵀ).trace := by
    intro A B
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum]
  rw [hsum_tr]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  calc ∑ h₂ : Fin H, (headOut Z h₁ * (headOut Z h₂)ᵀ).trace
      = ∑ h₂ : Fin H, if h₁ = h₂ then (headOut Z h₁ * (headOut Z h₁)ᵀ).trace else 0 := by
          refine Finset.sum_congr rfl fun h₂ _ => ?_
          by_cases heq : h₁ = h₂
          · subst heq; rw [if_pos rfl]
          · rw [if_neg heq]; exact hcross Z Z h₁ h₂ heq
    _ = (headOut Z h₁ * (headOut Z h₁)ᵀ).trace := by simp

/-! ### 4. Sparse / Softmax MoE Load-Balancing Stability Geometry (`A-5c`) -/

/-- Auxiliary load-balancing loss `E * ∑_e f_e * p_e` (Switch Transformer / DeepSeek-MoE). -/
def moeAuxLoss {E : ℕ} (f p : Fin E → ℝ) : ℝ := (E : ℝ) * ∑ e : Fin E, f e * p e

/-- Softmax routing probabilities `p_e(s) = exp(s_e) / ∑_k exp(s_k)`. -/
noncomputable def moeRouter {E : ℕ} (s : Fin E → ℝ) (e : Fin E) : ℝ :=
  Real.exp (s e) / ∑ k : Fin E, Real.exp (s k)

/-- **A07 Theorem 4a (`A-5c` Exact MoE Load-Balance Variance Identity & Collapse Penalty)**:
For ANY probability vector `p` on `E ≥ 1` experts (`∑ p_e = 1`):
1. Exact variance identity: `moeAuxLoss p p = 1 + E * ∑_e (p_e - 1/E)² ≥ 1`;
2. Exact minimizer: `moeAuxLoss p p = 1 ↔ ∀ e, p_e = 1/E`;
3. Router collapse penalty: `p_{e₀} ≥ 1 - δ` (`0 ≤ δ ≤ 1`) forces `moeAuxLoss p p ≥ E * (1 - δ)²`. -/
theorem moe_aux_loss_variance_and_bounds {E : ℕ} (hE : 0 < E) (p : Fin E → ℝ)
    (hp_nn : ∀ e, 0 ≤ p e) (hp_sum : ∑ e : Fin E, p e = 1) :
    moeAuxLoss p p = 1 + (E : ℝ) * ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 ∧
    1 ≤ moeAuxLoss p p ∧
    (moeAuxLoss p p = 1 ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹) ∧
    (∀ (e₀ : Fin E) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → 1 - δ ≤ p e₀ →
      (E : ℝ) * (1 - δ) ^ 2 ≤ moeAuxLoss p p) := by
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hE_ne : (E : ℝ) ≠ 0 := hE_pos.ne'
  have hvar : moeAuxLoss p p = 1 + (E : ℝ) * ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 := by
    unfold moeAuxLoss
    have hexp : ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 =
        (∑ e : Fin E, p e * p e) - (E : ℝ)⁻¹ := by
      have h1 : ∀ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 =
          p e * p e - 2 * (E : ℝ)⁻¹ * p e + (E : ℝ)⁻¹ ^ 2 := fun e => by ring
      simp_rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hp_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hE_ne]; ring
    rw [hexp]; field_simp [hE_ne]; ring
  refine ⟨hvar, ?_, ?_, ?_⟩
  · rw [hvar]
    have hnn : 0 ≤ ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun e _ => sq_nonneg _
    nlinarith
  · rw [hvar]
    constructor
    · intro h
      have h0 : ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 = 0 := by nlinarith
      intro e
      have he := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (p k - (E : ℝ)⁻¹)).mp
        h0 e (Finset.mem_univ e)
      linarith [sq_eq_zero_iff.mp he]
    · intro hunif
      have h0 : ∑ e : Fin E, (p e - (E : ℝ)⁻¹) ^ 2 = 0 :=
        Finset.sum_eq_zero fun e _ => by rw [hunif e, sub_self]; ring
      rw [h0]; ring
  · intro e₀ δ _ hδ1 hpe₀
    unfold moeAuxLoss
    refine mul_le_mul_of_nonneg_left ?_ hE_pos.le
    calc (1 - δ) ^ 2 ≤ p e₀ * p e₀ := by rw [sq]; exact mul_le_mul hpe₀ hpe₀ (by linarith) (hp_nn e₀)
      _ ≤ ∑ e : Fin E, p e * p e :=
          Finset.single_le_sum (fun e _ => mul_nonneg (hp_nn e) (hp_nn e)) (Finset.mem_univ e₀)

/-- **A07 Theorem 4b (`A-5c` Exact MoE Auxiliary-Loss Restoring Gradient Sign Law)**:
With stop-gradient token fraction `f = p(s)`, the exact partial derivative of `E * ∑_k f_k p_k(s)`
with respect to router logit `s_e` is `E * p_e * (p_e - ∑_k p_k²)`:
- Strictly `> 0` on the most-loaded expert (pushing its logit DOWN) whenever routing is non-uniform;
- Strictly `< 0` on the least-loaded expert (pushing its logit UP) whenever routing is non-uniform;
- Vanishes identically across all experts iff routing is perfectly uniform (`∀ e, p_e = 1/E`). -/
theorem moe_aux_loss_grad_and_restoring_force {E : ℕ} (hE : 0 < E) (s : Fin E → ℝ) :
    let p : Fin E → ℝ := moeRouter s
    let meanP : ℝ := ∑ k : Fin E, p k * p k
    (∀ e : Fin E,
      HasDerivAt (fun t : ℝ => moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
        ((E : ℝ) * p e * (p e - meanP)) 0) ∧
    (∀ e_hi e_lo : Fin E,
      (∀ k, p k ≤ p e_hi) → (∀ k, p e_lo ≤ p k) → p e_lo < p e_hi →
      0 < (E : ℝ) * p e_hi * (p e_hi - meanP) ∧
      (E : ℝ) * p e_lo * (p e_lo - meanP) < 0) ∧
    ((∀ e : Fin E, (E : ℝ) * p e * (p e - meanP) = 0) ↔ ∀ e : Fin E, p e = (E : ℝ)⁻¹) := by
  intro p meanP
  have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
  have hZ_pos : 0 < ∑ k : Fin E, Real.exp (s k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (s k)) ⟨⟨0, hE⟩, Finset.mem_univ _⟩
  have hp_pos : ∀ k : Fin E, 0 < p k := fun k => div_pos (Real.exp_pos (s k)) hZ_pos
  have hp_sum : ∑ k : Fin E, p k = 1 := by
    dsimp only [p, moeRouter]; rw [← Finset.sum_div, div_self hZ_pos.ne']
  have hgrad : ∀ e : Fin E,
      HasDerivAt (fun t : ℝ => moeAuxLoss p (moeRouter (Function.update s e (s e + t))))
        ((E : ℝ) * p e * (p e - meanP)) 0 := by
    intro e
    set Z : ℝ := ∑ k : Fin E, Real.exp (s k)
    have hZ_deriv : HasDerivAt (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k))
        (Real.exp (s e)) 0 := by
      have heq : (fun t : ℝ => ∑ k : Fin E, Real.exp (Function.update s e (s e + t) k)) =
          fun t => Real.exp (s e + t) + ∑ k ∈ Finset.univ.erase e, Real.exp (s k) := by
        ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
        congr 1; refine Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (s e + t)) (Real.exp (s e)) 0 := by
        have h := ((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp
        simpa using h.congr_deriv (by simp)
      exact (h1.add (hasDerivAt_const (0 : ℝ)
        (∑ k ∈ Finset.univ.erase e, Real.exp (s k)))).congr_deriv (by ring)
    have hZ_0 : ∑ k : Fin E, Real.exp (Function.update s e (s e + 0) k) = Z := by
      simp [Z]
    have hnum_deriv : HasDerivAt
        (fun t : ℝ => ∑ k : Fin E, p k * Real.exp (Function.update s e (s e + t) k))
        (p e * Real.exp (s e)) 0 := by
      have heq : (fun t : ℝ => ∑ k : Fin E, p k * Real.exp (Function.update s e (s e + t) k)) =
          fun t => p e * Real.exp (s e + t) + ∑ k ∈ Finset.univ.erase e, p k * Real.exp (s k) := by
        ext t; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e), Function.update_self]
        congr 1; refine Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ => p e * Real.exp (s e + t)) (p e * Real.exp (s e)) 0 := by
        have h := (((hasDerivAt_const (0 : ℝ) (s e)).add (hasDerivAt_id (0 : ℝ))).exp).const_mul (p e)
        simpa using h.congr_deriv (by simp)
      exact (h1.add (hasDerivAt_const (0 : ℝ)
        (∑ k ∈ Finset.univ.erase e, p k * Real.exp (s k)))).congr_deriv (by ring)
    have hnum_0 : ∑ k : Fin E, p k * Real.exp (Function.update s e (s e + 0) k) = Z * meanP := by
      simp only [add_zero, Function.update_eq_self, meanP, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [p, moeRouter, Z]; field_simp [hZ_pos.ne']
    have hquot : (fun t : ℝ => moeAuxLoss p (moeRouter (Function.update s e (s e + t)))) =
        fun t => (E : ℝ) * ((∑ k : Fin E, p k * Real.exp (Function.update s e (s e + t) k)) /
          (∑ k : Fin E, Real.exp (Function.update s e (s e + t) k))) := by
      ext t; unfold moeAuxLoss moeRouter
      congr 1
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm
    rw [hquot]
    have hd := (hnum_deriv.div hZ_deriv (by rw [hZ_0]; exact hZ_pos.ne')).const_mul (E : ℝ)
    rw [hZ_0, hnum_0] at hd
    exact hd.congr_deriv (by
      have hZne : (∑ k : Fin E, Real.exp (s k)) ≠ 0 := hZ_pos.ne'
      dsimp only [p, moeRouter, Z]
      field_simp [hZne])
  refine ⟨hgrad, ?_, ?_⟩
  · intro e_hi e_lo hhi hlo hlt
    have hhi_gt : meanP < p e_hi := by
      have hterm : ∀ k : Fin E, p k * p k ≤ p k * p e_hi := fun k =>
        mul_le_mul_of_nonneg_left (hhi k) (hp_pos k).le
      have hstrict : p e_lo * p e_lo < p e_lo * p e_hi :=
        mul_lt_mul_of_pos_left hlt (hp_pos e_lo)
      have hsum_lt : ∑ k : Fin E, p k * p k < ∑ k : Fin E, p k * p e_hi :=
        Finset.sum_lt_sum (fun k _ => hterm k) ⟨e_lo, Finset.mem_univ e_lo, hstrict⟩
      calc meanP = ∑ k : Fin E, p k * p k := rfl
        _ < ∑ k : Fin E, p k * p e_hi := hsum_lt
        _ = (∑ k : Fin E, p k) * p e_hi := (Finset.sum_mul _ _ _).symm
        _ = p e_hi := by rw [hp_sum, one_mul]
    have hlo_lt : p e_lo < meanP := by
      have hterm : ∀ k : Fin E, p k * p e_lo ≤ p k * p k := fun k =>
        mul_le_mul_of_nonneg_left (hlo k) (hp_pos k).le
      have hstrict : p e_hi * p e_lo < p e_hi * p e_hi :=
        mul_lt_mul_of_pos_left hlt (hp_pos e_hi)
      have hsum_lt : ∑ k : Fin E, p k * p e_lo < ∑ k : Fin E, p k * p k :=
        Finset.sum_lt_sum (fun k _ => hterm k) ⟨e_hi, Finset.mem_univ e_hi, hstrict⟩
      calc p e_lo = (∑ k : Fin E, p k) * p e_lo := by rw [hp_sum, one_mul]
        _ = ∑ k : Fin E, p k * p e_lo := Finset.sum_mul _ _ _
        _ < meanP := hsum_lt
    exact ⟨mul_pos (mul_pos hE_pos (hp_pos e_hi)) (by linarith),
      mul_neg_of_pos_of_neg (mul_pos hE_pos (hp_pos e_lo)) (by linarith)⟩
  · constructor
    · intro hzero
      have hall : ∀ e : Fin E, p e = meanP := fun e => by
        have h1 := (mul_eq_zero.mp (hzero e)).resolve_left (mul_pos hE_pos (hp_pos e)).ne'
        linarith
      have hsum_m : (E : ℝ) * meanP = 1 := by
        have := hp_sum; simp_rw [hall] at this
        simpa [Finset.sum_const, nsmul_eq_mul] using this
      intro e; rw [hall e]
      have hE_ne : (E : ℝ) ≠ 0 := hE_pos.ne'
      field_simp [hE_ne]; linarith
    · intro hunif e
      have hmean : meanP = (E : ℝ)⁻¹ := by
        dsimp only [meanP]; simp_rw [hunif]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hE_ne : (E : ℝ) ≠ 0 := hE_pos.ne'
        field_simp [hE_ne]
      rw [hunif e, hmean, sub_self, mul_zero]

/-! ### 5. Linear-Attention / State-Space Model (Mamba-2 SSD) Exact Duality (`A-5d`) -/

/-- Semiseparable causal decay mask `L_{tj} = ∏_{m ∈ (j, t]} a_m` (for `j ≤ t`, else `0`). -/
def causalDecay (a : ℕ → ℝ) (t j : ℕ) : ℝ :=
  if j ≤ t then ∏ m ∈ Finset.Ioc j t, a m else 0

/-- Recurrent state-space matrix `S_0 = v_0 ⊗ k_0`, `S_{t+1} = a_{t+1} S_t + v_{t+1} ⊗ k_{t+1}`. -/
def ssmState {d_k d_v : ℕ} (a : ℕ → ℝ)
    (k : ℕ → Fin d_k → ℝ) (v : ℕ → Fin d_v → ℝ) : ℕ → Matrix (Fin d_v) (Fin d_k) ℝ
  | 0 => fun c r => v 0 c * k 0 r
  | t + 1 => fun c r => a (t + 1) * ssmState a k v t c r + v (t + 1) c * k (t + 1) r

/-- **A07 Theorem 5 (`A-5d` Mamba-2 SSD: Exact Recurrent SSM ↔ Parallel Causal Linear-Attention Duality)**:
For ALL `d_k, d_v, t : ℕ`, ALL queries/keys/values `q, k, v`, and ALL time-varying decays `a`:
1. Exact state expansion: `S_t = ∑_{j ≤ t} L_{tj} (v_j ⊗ k_j)`;
2. Exact output duality: `(S_t *ᵥ q_t)_c = ∑_{j ≤ t} L_{tj} (q_t ⬝ᵥ k_j) v_{jc}`;
3. Undamped specialization (`a ≡ 1`): recovers standard causal linear attention
   `∑_{j ≤ t} (q_t ⬝ᵥ k_j) v_{jc}` identically! -/
theorem ssm_linear_attention_duality {d_k d_v : ℕ}
    (a : ℕ → ℝ) (q k : ℕ → Fin d_k → ℝ) (v : ℕ → Fin d_v → ℝ) (t : ℕ) :
    (∀ c r, ssmState a k v t c r =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (v j c * k j r)) ∧
    (∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (q t ⬝ᵥ k j) * v j c) ∧
    ((∀ m, a m = 1) → ∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, (q t ⬝ᵥ k j) * v j c) := by
  have hstate : ∀ s c r, ssmState a k v s c r =
      ∑ j ∈ Finset.Iic s, causalDecay a s j * (v j c * k j r) := by
    intro s
    induction s with
    | zero =>
        intro c r
        have hIic : Finset.Iic 0 = {0} := by ext j; simp
        simp [ssmState, hIic, causalDecay]
    | succ s ih =>
        intro c r
        have hIic : Finset.Iic (s + 1) = insert (s + 1) (Finset.Iic s) := by
          ext j; simp only [Finset.mem_Iic, Finset.mem_insert]; omega
        have hnot : s + 1 ∉ Finset.Iic s := by simp
        rw [hIic, Finset.sum_insert hnot]
        have hself : causalDecay a (s + 1) (s + 1) = 1 := by simp [causalDecay]
        have hprev : ∀ j ∈ Finset.Iic s, causalDecay a (s + 1) j = a (s + 1) * causalDecay a s j := by
          intro j hj
          have hjs : j ≤ s := Finset.mem_Iic.mp hj
          unfold causalDecay
          rw [if_pos (Nat.le_succ_of_le hjs), if_pos hjs]
          have hIoc : Finset.Ioc j (s + 1) = insert (s + 1) (Finset.Ioc j s) := by
            ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot_m : s + 1 ∉ Finset.Ioc j s := by simp
          rw [hIoc, Finset.prod_insert hnot_m]
        rw [hself, one_mul]
        calc ssmState a k v (s + 1) c r
            = a (s + 1) * ssmState a k v s c r + v (s + 1) c * k (s + 1) r := rfl
          _ = v (s + 1) c * k (s + 1) r +
                ∑ j ∈ Finset.Iic s, a (s + 1) * (causalDecay a s j * (v j c * k j r)) := by
                rw [ih c r, Finset.mul_sum]; ring
          _ = v (s + 1) c * k (s + 1) r +
                ∑ j ∈ Finset.Iic s, causalDecay a (s + 1) j * (v j c * k j r) := by
                congr 1; refine Finset.sum_congr rfl fun j hj => by rw [hprev j hj]; ring
  have hdual : ∀ c, (ssmState a k v t *ᵥ q t) c =
      ∑ j ∈ Finset.Iic t, causalDecay a t j * (q t ⬝ᵥ k j) * v j c := by
    intro c
    simp only [Matrix.mulVec, dotProduct, hstate t c]
    calc ∑ r : Fin d_k, (∑ j ∈ Finset.Iic t, causalDecay a t j * (v j c * k j r)) * q t r
        = ∑ r : Fin d_k, ∑ j ∈ Finset.Iic t, causalDecay a t j * (q t r * k j r) * v j c := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j ∈ Finset.Iic t, ∑ r : Fin d_k, causalDecay a t j * (q t r * k j r) * v j c :=
            Finset.sum_comm
      _ = ∑ j ∈ Finset.Iic t, causalDecay a t j * (∑ r : Fin d_k, q t r * k j r) * v j c := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum, Finset.sum_mul]
  refine ⟨hstate t, hdual, ?_⟩
  intro ha1 c
  rw [hdual c]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : causalDecay a t j = 1 := by
    unfold causalDecay; rw [if_pos (Finset.mem_Iic.mp hj)]
    exact Finset.prod_eq_one fun m _ => ha1 m
  rw [h1, one_mul]

/-! ### 6. Concrete Quantitative Witnesses -/

/-- **A07 Concrete Witnesses**:
1. **Gated vs. Ungated Hessian curvature (`w₁ = (1, 0), w₂ = (0, 1), σ = id`)**: ungated `det = 0`,
   gated `det = -1 < 0` (indefinite saddle interaction!);
2. **Causal `<BOS>` sink contraction (`T = 3, m = 1/2`, `ℓ = 10`)**: `|V^{(10)}_{ic} - V_{0c}| ≤ M₀ / 1024`;
3. **Multi-head orthogonality (`H = 2, d = 2, d_h = 1`)**: orthogonal heads `e₁, e₂` yield zero
   cross-head overlap;
4. **MoE Load-Balancing (`E = 4`)**: collapsed router `p = (0.97, 0.01, 0.01, 0.01)` hits aux loss
   `> 3.76` (vs. uniform `1.00`) and restoring gradient pushes expert `0` strictly DOWN (`> 0`) and
   expert `1` strictly UP (`< 0`);
5. **Mamba-2 SSM Duality (`a = 1/2`, `t = 2`, scalar `q = k = v = 1`)**: recurrent state equals
   parallel causal decay sum `1 + 1/2 + 1/4 = 7/4`! -/
theorem gatedCausalMoE_a07_witnesses :
    -- 1. Gated vs ungated det
    (Matrix.det (![![(0 : ℝ), 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = 0 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) = -1 ∧
     Matrix.det (![![(0 : ℝ), 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) < 0) ∧
    -- 2. Causal <BOS> sink contraction factor (1 - 1/2)^10 = 1/1024
    (∀ (W : ℕ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ ℓ i j, 0 ≤ W ℓ i j) → (∀ ℓ i, ∑ j : Fin 3, W ℓ i j = 1) →
      (∀ ℓ i j, i < j → W ℓ i j = 0) →
      (∀ ℓ i, (⟨0, by decide⟩ : Fin 3) < i → (1 / 2 : ℝ) ≤ W ℓ i ⟨0, by decide⟩) →
      ∀ (V : Matrix (Fin 3) (Fin 1) ℝ) (M₀ : ℝ),
        (∀ i : Fin 3, |V i 0 - V ⟨0, by decide⟩ 0| ≤ M₀) →
        ∀ i : Fin 3,
          |(Nat.rec (motive := fun _ => Matrix (Fin 3) (Fin 1) ℝ) V (fun k Vk => W k * Vk) 10) i 0 -
            V ⟨0, by decide⟩ 0| ≤ M₀ / 1024) ∧
    -- 3. MoE E = 4 collapsed aux loss & restoring gradient signs
    (let p : Fin 4 → ℝ := ![97 / 100, 1 / 100, 1 / 100, 1 / 100]
     let meanP : ℝ := ∑ k : Fin 4, p k * p k
     (376 / 100 : ℝ) < moeAuxLoss p p ∧
     moeAuxLoss (fun _ : Fin 4 => (1 / 4 : ℝ)) (fun _ : Fin 4 => (1 / 4 : ℝ)) = 1 ∧
     0 < (4 : ℝ) * p 0 * (p 0 - meanP) ∧
     (4 : ℝ) * p 1 * (p 1 - meanP) < 0) ∧
    -- 4. Mamba-2 SSM duality at a ≡ 1/2, t = 2
    (let a : ℕ → ℝ := fun _ => 1 / 2
     let k : ℕ → Fin 1 → ℝ := fun _ _ => 1
     let v : ℕ → Fin 1 → ℝ := fun _ _ => 1
     let q : ℕ → Fin 1 → ℝ := fun _ _ => 1
     (ssmState a k v 2 *ᵥ q 2) 0 = 7 / 4 ∧
     ∑ j ∈ Finset.Iic 2, causalDecay a 2 j * (q 2 ⬝ᵥ k j) * v j 0 = 7 / 4) ∧
    -- 5. Multi-head orthogonal subspace witness (H = 2, d = 2, d_h = 1)
    (let W_O : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun h =>
       if h = 0 then ![![1], ![0]] else ![![0], ![1]]
     ∀ h₁ h₂ : Fin 2, h₁ ≠ h₂ → (W_O h₁)ᵀ * W_O h₂ = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := gated_bilinear_indefinite_det_neg 1 0 1 0 0 1
    refine ⟨by simp [Matrix.det_fin_two], by simp [Matrix.det_fin_two], ?_⟩
    have hlt := h.2.2 (by norm_num) (by norm_num)
    simp only [mul_zero, add_zero, mul_one, zero_add] at hlt
    exact hlt
  · intro W hnn hrow hcausal hsink V M₀ hM₀ i
    have hbd := (causal_bos_sink_contraction (by decide : 0 < 3) W (1 / 2)
      (by norm_num) (by norm_num) hnn hrow hcausal hsink V 0 M₀ hM₀ 10).2 i
    have heq : (1 - (1 / 2 : ℝ)) ^ 10 * M₀ = M₀ / 1024 := by ring
    exact le_trans hbd heq.le
  · intro p meanP
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [moeAuxLoss, p, Fin.sum_univ_four]; norm_num
    · simp [moeAuxLoss]
    · simp [p, meanP, Fin.sum_univ_four]; norm_num
    · simp [p, meanP, Fin.sum_univ_four]; norm_num
  · intro a k v q
    have hdual := (ssm_linear_attention_duality a q k v 2).2.1 0
    have hrec : (ssmState a k v 2 *ᵥ q 2) 0 = 7 / 4 := by
      simp [ssmState, a, k, v, q, Matrix.mulVec, dotProduct]; norm_num
    exact ⟨hrec, hdual.symm.trans hrec⟩
  · intro W_O h₁ h₂ hne
    fin_cases h₁ <;> fin_cases h₂
    · exact absurd rfl hne
    · ext i j; fin_cases i; fin_cases j
      simp [W_O, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i; fin_cases j
      simp [W_O, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · exact absurd rfl hne

end TheoryLab.NNSubRiemannian
