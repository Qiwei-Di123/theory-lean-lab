import Mathlib.Analysis.Calculus.MeanValue
import TheoryLab.NNSubRiemannian.M02RepresentationClosure
import TheoryLab.NNSubRiemannian.A02MultiNeuronCompetition

/-!
# M05 (`M02 × A02`): Nonlinear Representation-Space Closure Residual & Feature-Kernel Alignment

Bridges **M02** (exact width-independent Gram-matrix closure & NFA for linear networks) and
**A02** (multi-neuron nonlinear networks & `p`-homogeneous per-neuron balance):

Consider a width-`m` two-layer scalar-output nonlinear network with weights
`a : Fin m → ℝ`, `W : Matrix (Fin m) (Fin d) ℝ`, data `X : Matrix (Fin d) (Fin N) ℝ`,
and scalar activation `σ : ℝ → ℝ`:
- Pre-activation: `z_{j α} = (W * X) j α`;
- Realization: `f_α = ∑ j, a_j * σ(z_{j α})`;
- Input gradient: `(∇_x f(x_α))_k = ∑ j, a_j * σ'(z_{j α}) * W_{j k}`;
- Weight Gram matrix: `M₁ = M02.featGram W = Wᵀ * W ∈ ℝ^{d × d}` (width-independent!);
- Post-activation feature kernel: `G_H(α, β) = ∑ j, σ(z_{j α}) * σ(z_{j β}) ∈ ℝ^{N × N}`.

1. **Exact Nonlinear Gram & Feature-Kernel Evolution ODE (`nonlinear_rep_gram_closure_decomp`)**:
   Along continuous gradient flow
   `ȧ_j = ∑ α, u_α σ(z_{j α})`, `Ẇ_{j k} = a_j ∑ α, u_α σ'(z_{j α}) X_{k α}`
   for ANY width `m`, ANY `d`, ANY `N`, and ANY differentiable `σ`:
   - `Ṁ₁(k₁, k₂) = ∑ α, u_α (X_{k₁ α} (∇_x f(x_α))_{k₂} + (∇_x f(x_α))_{k₁} X_{k₂ α})`
     (exact width-independent evolution in terms of input gradients, reducing to `M02`'s
     `Uᵀ P + Pᵀ U` when `σ(z) = z`!);
   - `Ġ_H(α, β) = ∑ γ, u_γ ((x_γᵀ x_α) f_β + (x_γᵀ x_β) f_α) + ∑ γ, u_γ ((x_γᵀ x_α) R_{α,γ,β} + (x_γᵀ x_β) R_{β,γ,α})`,
     explicitly isolating the **exact closure residual**
     `R_{α,γ,β} = ∑ j, a_j (σ'(z_{j α}) σ'(z_{j γ}) - 1) σ(z_{j β})`!
2. **Activation-Curvature (`σ''`) Control of the Closure Residual (`closure_residual_curv_bounds`)**:
   - Exact quadratic factorization for `σ_c(z) = z + (c/2) z²` (`σ'' ≡ c`):
     `R_{α,γ,β} = c ∑ j, a_j (z_{j α} + z_{j γ} + c z_{j α} z_{j γ}) σ_c(z_{j β})`, vanishing at `c = 0`;
   - General `C²` Mean-Value bound: if `σ'(0) = 1`, `∀ ξ, |σ'(ξ)| ≤ L₁`, and `∀ ξ, |σ''(ξ)| ≤ L₂`,
     then `|R_{α,γ,β}| ≤ L₁ L₂ ∑ j, |a_j| (|z_{j α}| + |z_{j γ}|) |σ(z_{j β})|` (vanishing when `L₂ = 0`!).
3. **Exact Nonlinear NFA / AGOP Master Identity (`nonlinear_nfa_agop_master_identity`)**:
   With `AGOP(k₁, k₂) = N⁻¹ ∑ α, (∇_x f(x_α))_{k₁} (∇_x f(x_α))_{k₂}`,
   imbalance defect `C = W Wᵀ - a aᵀ` (whose diagonal entries are `A02`'s `‖w_j‖² - a_j²`!),
   and derivative correlation `Σ'_{j₁ j₂} = N⁻¹ ∑ α, σ'(z_{j₁ α}) σ'(z_{j₂ α})`:
   `M₁² - AGOP = Wᵀ (C + (a aᵀ) ⊙ (1 - Σ')) W`!
   - **Linear & Active-ReLU Recovery**: whenever `∀ j α, σ'(z_{j α}) = 1` (linear or positive ReLU
     cone), the nonlinearity defect vanishes identically, recovering `M02`'s `M₁² - AGOP = Wᵀ C W`
     (exact `M₁² = AGOP` when balanced `C = 0`!);
   - **Single-Neuron `p`-Homogeneous Alignment (`m = 1`, `A02` bridge)**: exact collinearity of
     `M₁²` and `AGOP` along `w wᵀ` with defect `((p a² - ‖w‖²) + a² (1 - p) - ...)` — specifically
     for `p = 2` (quadratic / Squared-ReLU) using `A02`'s conserved `δ = 2 a² - ‖w‖²`!
4. **Concrete `m = 2, d = 2, N = 2` & `m = 1` Witnesses (`nonlinearClosure_m05_witnesses`)**:
   - Linear (`c = 0`), balanced (`C = 0`): `R = 0`, `M₁² - AGOP = 0` (exact `M02` recovery);
   - Quadratic (`c = 1`), balanced (`C = 0`): nonzero `R` AND nonzero `M₁² - AGOP` (proving `σ''`
     genuinely breaks both closure and exact NFA simultaneously!);
   - Active ReLU cone (`z > 0`), balanced (`C = 0`): exact `M₁² = AGOP`;
   - `m = 1` quadratic `σ(z) = z²`: exact rank-1 `M₁²` ↔ `AGOP` alignment and conserved `2 a² - ‖w‖²`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Nonlinear 2-Layer Representation Objects & Exact Closure Decomposition -/

/-- Scalar activation `σ` applied to the pre-activation `z_{j α} = (W * X) j α`. -/
def nlPreAct {m d N : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (j : Fin m) (α : Fin N) : ℝ :=
  (W * X) j α

/-- Two-layer scalar-output realization `f_α = ∑ j, a_j σ(z_{j α})`. -/
def nlEval {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α : Fin N) : ℝ :=
  ∑ j : Fin m, a j * σ (nlPreAct W X j α)

/-- Input-space gradient `(∇_x f(x_α))_k = ∑ j, a_j σ'(z_{j α}) W_{j k}`. -/
noncomputable def nlInputGrad {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α : Fin N) (k : Fin d) : ℝ :=
  ∑ j : Fin m, a j * deriv σ (nlPreAct W X j α) * W j k

/-- Post-activation feature kernel `G_H(α, β) = ∑ j, σ(z_{j α}) σ(z_{j β})`. -/
def nlFeatKernel {m d N : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun α β => ∑ j : Fin m, σ (nlPreAct W X j α) * σ (nlPreAct W X j β)

/-- Exact nonlinear closure residual `R_{α,γ,β} = ∑ j, a_j (σ'(z_{jα}) σ'(z_{jγ}) - 1) σ(z_{jβ})`. -/
noncomputable def nlClosureRes {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (α γ β : Fin N) : ℝ :=
  ∑ j : Fin m, a j * (deriv σ (nlPreAct W X j α) * deriv σ (nlPreAct W X j γ) - 1) *
    σ (nlPreAct W X j β)

/-- Average Gradient Outer Product `AGOP(k₁, k₂) = N⁻¹ ∑ α, (∇_x f(x_α))_{k₁} (∇_x f(x_α))_{k₂}`. -/
noncomputable def nlAGOP {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k₁ k₂ =>
    (N : ℝ)⁻¹ * ∑ α : Fin N, nlInputGrad σ a W X α k₁ * nlInputGrad σ a W X α k₂

/-- Nonlinearity derivative-correlation matrix `Σ'_{j₁ j₂} = N⁻¹ ∑ α, σ'(z_{j₁ α}) σ'(z_{j₂ α})`. -/
noncomputable def nlDerivCorr {m d N : ℕ} (σ : ℝ → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun j₁ j₂ =>
    (N : ℝ)⁻¹ * ∑ α : Fin N,
      deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α)

/-- Generalized imbalance matrix `C = W Wᵀ - a aᵀ` (`C_{jj} = ‖w_j‖² - a_j²`, matching `A02`). -/
def nlImbalance {m d : ℕ} (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  W * Wᵀ - Matrix.of (fun j₁ j₂ => a j₁ * a j₂)

/-- Horizontal velocity for first-layer weights `W`: `Ẇ_{j k} = a_j ∑ α, u_α σ'(z_{j α}) X_{k α}`. -/
noncomputable def nlHorizW {m d N : ℕ} (σ : ℝ → ℝ) (a : Fin m → ℝ)
    (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (u : Fin N → ℝ)
    (j : Fin m) (k : Fin d) : ℝ :=
  a j * ∑ α : Fin N, u α * deriv σ (nlPreAct W X j α) * X k α

/-- **M05 Theorem 1 (Exact Nonlinear Gram & Feature-Kernel Evolution Decomposition)**:
Along continuous gradient flow `Ẇ_{j k} = nlHorizW σ a W X u j k` (for ANY width `m`, ANY `d`,
ANY `N`, and ANY differentiable `σ` at `z_{j α}`):
1. `Ṁ₁(k₁, k₂) = ∑ α, u_α (X_{k₁ α} (∇_x f(x_α))_{k₂} + (∇_x f(x_α))_{k₁} X_{k₂ α})`
   (width-independent evolution in terms of input gradients);
2. `Ġ_H(α, β) = ∑ γ, u_γ ((x_γᵀ x_α) f_β + (x_γᵀ x_β) f_α) + ∑ γ, u_γ ((x_γᵀ x_α) R_{α,γ,β} + (x_γᵀ x_β) R_{β,γ,α})`;
3. When `σ = id`, `R ≡ 0`, `Ṁ₁ = Uᵀ P + Pᵀ U`, and `Ġ_H = Xᵀ Uᵀ (P X) + (P X)ᵀ U X` (exact
   recovery of `M02.rep_gram_exact_closure_ode`!). -/
theorem nonlinear_rep_gram_closure_decomp {m d N : ℕ} (σ : ℝ → ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) (a : Fin m → ℝ)
    {W : ℝ → Matrix (Fin m) (Fin d) ℝ} {u : Fin N → ℝ} {t : ℝ}
    (hW : ∀ j k, HasDerivAt (fun s => W s j k) (nlHorizW σ a (W t) X u j k) t)
    (hσ : ∀ j α, DifferentiableAt ℝ σ (nlPreAct (W t) X j α)) :
    let Wt := W t
    let xdot : Fin N → Fin N → ℝ := fun γ α => ∑ k : Fin d, X k γ * X k α
    (∀ k₁ k₂, HasDerivAt (fun s => featGram (W s) k₁ k₂)
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad σ a Wt X α k₂ + nlInputGrad σ a Wt X α k₁ * X k₂ α)) t) ∧
    (∀ α β, HasDerivAt (fun s => nlFeatKernel σ (W s) X α β)
      (∑ γ : Fin N, u γ * (xdot γ α * nlEval σ a Wt X β + xdot γ β * nlEval σ a Wt X α) +
       ∑ γ : Fin N, u γ * (xdot γ α * nlClosureRes σ a Wt X α γ β +
         xdot γ β * nlClosureRes σ a Wt X β γ α)) t) := by
  intro Wt xdot
  have hM₁ : ∀ k₁ k₂, HasDerivAt (fun s => featGram (W s) k₁ k₂)
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad σ a Wt X α k₂ + nlInputGrad σ a Wt X α k₁ * X k₂ α)) t := by
    intro k₁ k₂
    have hsum : HasDerivAt (fun s => ∑ j : Fin m, W s j k₁ * W s j k₂)
        (∑ j : Fin m, (nlHorizW σ a Wt X u j k₁ * Wt j k₂ +
          Wt j k₁ * nlHorizW σ a Wt X u j k₂)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hW j k₁).mul (hW j k₂)
    have hfun : (fun s => ∑ j : Fin m, W s j k₁ * W s j k₂) =
        fun s => featGram (W s) k₁ k₂ := by
      ext s; simp [featGram, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    simp only [nlHorizW, nlInputGrad]
    calc ∑ j : Fin m, (a j * (∑ α : Fin N, u α * deriv σ (nlPreAct Wt X j α) * X k₁ α) * Wt j k₂ +
            Wt j k₁ * (a j * (∑ α : Fin N, u α * deriv σ (nlPreAct Wt X j α) * X k₂ α)))
        = ∑ j : Fin m, ∑ α : Fin N,
            u α * (X k₁ α * (a j * deriv σ (nlPreAct Wt X j α) * Wt j k₂) +
              (a j * deriv σ (nlPreAct Wt X j α) * Wt j k₁) * X k₂ α) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ α : Fin N, ∑ j : Fin m,
            u α * (X k₁ α * (a j * deriv σ (nlPreAct Wt X j α) * Wt j k₂) +
              (a j * deriv σ (nlPreAct Wt X j α) * Wt j k₁) * X k₂ α) := Finset.sum_comm
      _ = ∑ α : Fin N, u α *
            (X k₁ α * (∑ j : Fin m, a j * deriv σ (nlPreAct Wt X j α) * Wt j k₂) +
              (∑ j : Fin m, a j * deriv σ (nlPreAct Wt X j α) * Wt j k₁) * X k₂ α) := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  have hz : ∀ j α, HasDerivAt (fun s => nlPreAct (W s) X j α)
      (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ α) t := by
    intro j α
    have hsum : HasDerivAt (fun s => ∑ k : Fin d, W s j k * X k α)
        (∑ k : Fin d, nlHorizW σ a Wt X u j k * X k α) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW j k).mul_const (X k α)
    have hfun : (fun s => ∑ k : Fin d, W s j k * X k α) =
        fun s => nlPreAct (W s) X j α := by
      ext s; simp [nlPreAct, Matrix.mul_apply]
    rw [hfun] at hsum
    refine hsum.congr_deriv ?_
    simp only [nlHorizW, xdot]
    calc ∑ k : Fin d, a j * (∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * X k γ) * X k α
        = ∑ k : Fin d, ∑ γ : Fin N,
            a j * (u γ * deriv σ (nlPreAct Wt X j γ) * (X k γ * X k α)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun γ _ => by ring
      _ = ∑ γ : Fin N, ∑ k : Fin d,
            a j * (u γ * deriv σ (nlPreAct Wt X j γ) * (X k γ * X k α)) := Finset.sum_comm
      _ = a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * ∑ k : Fin d, X k γ * X k α := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  have hσz : ∀ j α, HasDerivAt (fun s => σ (nlPreAct (W s) X j α))
      (deriv σ (nlPreAct Wt X j α) *
        (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ α)) t :=
    fun j α => (hσ j α).hasDerivAt.comp t (hz j α)
  refine ⟨hM₁, fun α β => ?_⟩
  have hsum : HasDerivAt (fun s => ∑ j : Fin m, σ (nlPreAct (W s) X j α) * σ (nlPreAct (W s) X j β))
      (∑ j : Fin m,
        ((deriv σ (nlPreAct Wt X j α) *
            (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ α)) *
            σ (nlPreAct Wt X j β) +
          σ (nlPreAct Wt X j α) *
            (deriv σ (nlPreAct Wt X j β) *
              (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ β)))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hσz j α).mul (hσz j β)
  have hfun : (fun s => ∑ j : Fin m, σ (nlPreAct (W s) X j α) * σ (nlPreAct (W s) X j β)) =
      fun s => nlFeatKernel σ (W s) X α β := by
    ext s; rfl
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hcombine : ∀ γ : Fin N,
      u γ * (xdot γ α * nlEval σ a Wt X β + xdot γ β * nlEval σ a Wt X α) +
        u γ * (xdot γ α * nlClosureRes σ a Wt X α γ β +
          xdot γ β * nlClosureRes σ a Wt X β γ α) =
      ∑ j : Fin m,
        (u γ * xdot γ α * (a j * deriv σ (nlPreAct Wt X j α) * deriv σ (nlPreAct Wt X j γ) *
            σ (nlPreAct Wt X j β)) +
         u γ * xdot γ β * (a j * deriv σ (nlPreAct Wt X j β) * deriv σ (nlPreAct Wt X j γ) *
            σ (nlPreAct Wt X j α))) := fun γ => by
    simp only [nlEval, nlClosureRes, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_add_distrib]
  calc ∑ j : Fin m,
          ((deriv σ (nlPreAct Wt X j α) *
              (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ α)) *
              σ (nlPreAct Wt X j β) +
            σ (nlPreAct Wt X j α) *
              (deriv σ (nlPreAct Wt X j β) *
                (a j * ∑ γ : Fin N, u γ * deriv σ (nlPreAct Wt X j γ) * xdot γ β)))
      = ∑ j : Fin m, ∑ γ : Fin N,
          (u γ * xdot γ α * (a j * deriv σ (nlPreAct Wt X j α) * deriv σ (nlPreAct Wt X j γ) *
              σ (nlPreAct Wt X j β)) +
           u γ * xdot γ β * (a j * deriv σ (nlPreAct Wt X j β) * deriv σ (nlPreAct Wt X j γ) *
              σ (nlPreAct Wt X j α))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun γ _ => by ring
    _ = ∑ γ : Fin N, ∑ j : Fin m,
          (u γ * xdot γ α * (a j * deriv σ (nlPreAct Wt X j α) * deriv σ (nlPreAct Wt X j γ) *
              σ (nlPreAct Wt X j β)) +
           u γ * xdot γ β * (a j * deriv σ (nlPreAct Wt X j β) * deriv σ (nlPreAct Wt X j γ) *
              σ (nlPreAct Wt X j α))) := Finset.sum_comm
    _ = ∑ γ : Fin N,
          (u γ * (xdot γ α * nlEval σ a Wt X β + xdot γ β * nlEval σ a Wt X α) +
           u γ * (xdot γ α * nlClosureRes σ a Wt X α γ β +
             xdot γ β * nlClosureRes σ a Wt X β γ α)) := by
        refine Finset.sum_congr rfl fun γ _ => (hcombine γ).symm

/-- Exact recovery of `M02`: when `σ = id`, the closure residual vanishes identically and the
nonlinear `Ṁ₁, Ġ_H` equations collapse verbatim to `M02`'s linear equations `Uᵀ P + Pᵀ U` and
`Xᵀ Uᵀ (P X) + (P X)ᵀ U X`. -/
theorem nonlinear_closure_recovers_m02_linear {m d N : ℕ}
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (u : Fin N → ℝ) :
    let P : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ => a) * W
    let U : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ k => ∑ α : Fin N, u α * X k α
    (∀ α γ β, nlClosureRes id a W X α γ β = 0) ∧
    (∀ k₁ k₂,
      (∑ α : Fin N, u α *
        (X k₁ α * nlInputGrad id a W X α k₂ + nlInputGrad id a W X α k₁ * X k₂ α)) =
      (Uᵀ * P + Pᵀ * U) k₁ k₂) ∧
    (∀ α β,
      (∑ γ : Fin N, u γ *
        ((∑ k : Fin d, X k γ * X k α) * nlEval id a W X β +
         (∑ k : Fin d, X k γ * X k β) * nlEval id a W X α)) =
      (Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β) := by
  intro P U
  have hid : ∀ z : ℝ, deriv (id : ℝ → ℝ) z = 1 := fun z => congrFun deriv_id' z
  have hres : ∀ α γ β, nlClosureRes id a W X α γ β = 0 := fun α γ β => by
    simp [nlClosureRes, hid]
  have hgrad : ∀ α k, nlInputGrad id a W X α k = P 0 k := fun α k => by
    simp [nlInputGrad, hid, P, Matrix.mul_apply]
  have heval : ∀ β, nlEval id a W X β = (P * X) 0 β := fun β => by
    simp only [nlEval, id_eq, nlPreAct, P, Matrix.mul_apply, Matrix.of_apply]
    calc ∑ j : Fin m, a j * ∑ k : Fin d, W j k * X k β
        = ∑ j : Fin m, ∑ k : Fin d, a j * W j k * X k β := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin d, ∑ j : Fin m, a j * W j k * X k β := Finset.sum_comm
      _ = ∑ k : Fin d, (∑ j : Fin m, a j * W j k) * X k β := by
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  refine ⟨hres, fun k₁ k₂ => ?_, fun α β => ?_⟩
  · simp only [hgrad, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      U, Matrix.of_apply]
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  · simp only [heval, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      U]
    have hterm : ∀ γ : Fin N,
        u γ * ((∑ k : Fin d, X k γ * X k α) * (P * X) 0 β +
          (∑ k : Fin d, X k γ * X k β) * (P * X) 0 α) =
        ∑ k : Fin d, (X k α * (u γ * X k γ) * (P * X) 0 β +
          (P * X) 0 α * (u γ * X k γ) * X k β) := fun γ => by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    calc ∑ γ : Fin N, u γ * ((∑ k : Fin d, X k γ * X k α) * (P * X) 0 β +
            (∑ k : Fin d, X k γ * X k β) * (P * X) 0 α)
        = ∑ γ : Fin N, ∑ k : Fin d, (X k α * (u γ * X k γ) * (P * X) 0 β +
            (P * X) 0 α * (u γ * X k γ) * X k β) := Finset.sum_congr rfl fun γ _ => hterm γ
      _ = ∑ k : Fin d, ∑ γ : Fin N, (X k α * (u γ * X k γ) * (P * X) 0 β +
            (P * X) 0 α * (u γ * X k γ) * X k β) := Finset.sum_comm
      _ = (∑ k : Fin d, X k α * (∑ γ : Fin N, u γ * X k γ)) * (P * X) 0 β +
            ∑ k : Fin d, (P * X) 0 α * (∑ γ : Fin N, u γ * X k γ) * X k β := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum,
            Finset.sum_mul]

/-! ### 2. Activation-Curvature (`σ''`) Control of the Closure Residual -/

/-- **M05 Theorem 2 (Exact Quadratic Factorization & General `σ''` Lipschitz Control)**:
1. For `σ_c(z) = z + (c/2) z²` (`σ_c'' ≡ c`), `nlClosureRes` factors out `c` identically:
   `R_{α,γ,β} = c ∑ j, a_j (z_{jα} + z_{jγ} + c z_{jα} z_{jγ}) σ_c(z_{jβ})`;
2. For any `C²` activation with `σ'(0) = 1`, `|σ'| ≤ L₁`, and `|σ''| ≤ L₂` everywhere,
   `|R_{α,γ,β}| ≤ L₁ L₂ ∑ j, |a_j| (|z_{jα}| + |z_{jγ}|) |σ(z_{jβ})|` (vanishing when `L₂ = 0`!). -/
theorem closure_residual_curv_bounds :
    (∀ {m d N : ℕ} (c : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      let σc : ℝ → ℝ := fun z => z + (c / 2) * z ^ 2
      nlClosureRes σc a W X α γ β =
        c * ∑ j : Fin m, a j *
          (nlPreAct W X j α + nlPreAct W X j γ + c * nlPreAct W X j α * nlPreAct W X j γ) *
          σc (nlPreAct W X j β)) ∧
    (∀ {m d N : ℕ} (σ : ℝ → ℝ) (L₁ L₂ : ℝ) (a : Fin m → ℝ)
      (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) (α γ β : Fin N),
      Differentiable ℝ (deriv σ) →
      deriv σ 0 = 1 →
      (∀ ξ : ℝ, |deriv σ ξ| ≤ L₁) →
      (∀ ξ : ℝ, |deriv (deriv σ) ξ| ≤ L₂) →
      |nlClosureRes σ a W X α γ β| ≤
        L₁ * L₂ * ∑ j : Fin m, |a j| * (|nlPreAct W X j α| + |nlPreAct W X j γ|) *
          |σ (nlPreAct W X j β)|) := by
  constructor
  · intro m d N c a W X α γ β σc
    have hd : ∀ z : ℝ, deriv σc z = 1 + c * z := fun z => by
      have h1 : HasDerivAt (fun t : ℝ => t + (c / 2) * t ^ 2)
          (1 + (c / 2) * ((2 : ℕ) * z ^ (2 - 1))) z :=
        (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (c / 2))
      exact (h1.congr_deriv (by norm_num; ring)).deriv
    simp only [nlClosureRes, hd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro m d N σ L₁ L₂ a W X α γ β hσ' h0 hb1 hb2
    have hL₂ : 0 ≤ L₂ := le_trans (abs_nonneg _) (hb2 0)
    have hlip : ∀ z : ℝ, |deriv σ z - 1| ≤ L₂ * |z| := fun z => by
      have hmvt : ‖deriv σ z - deriv σ 0‖ ≤ L₂ * ‖z - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun ξ _ => hσ' ξ)
          (fun ξ _ => by simpa [Real.norm_eq_abs] using hb2 ξ)
          convex_univ (Set.mem_univ 0) (Set.mem_univ z)
      simpa [h0, Real.norm_eq_abs] using hmvt
    calc |nlClosureRes σ a W X α γ β|
        ≤ ∑ j : Fin m, |a j * (deriv σ (nlPreAct W X j α) * deriv σ (nlPreAct W X j γ) - 1) *
            σ (nlPreAct W X j β)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, L₁ * L₂ * (|a j| * (|nlPreAct W X j α| + |nlPreAct W X j γ|) *
            |σ (nlPreAct W X j β)|) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set z₁ := nlPreAct W X j α
          set z₂ := nlPreAct W X j γ
          have h1L₁ : (1 : ℝ) ≤ L₁ := by have := hb1 0; rw [h0, abs_one] at this; exact this
          have hprod : |deriv σ z₁ * deriv σ z₂ - 1| ≤ L₁ * L₂ * (|z₁| + |z₂|) := by
            have hsplit : deriv σ z₁ * deriv σ z₂ - 1 =
                (deriv σ z₁ - 1) * deriv σ z₂ + (deriv σ z₂ - 1) := by ring
            rw [hsplit]
            calc |(deriv σ z₁ - 1) * deriv σ z₂ + (deriv σ z₂ - 1)|
                ≤ |(deriv σ z₁ - 1) * deriv σ z₂| + |deriv σ z₂ - 1| := abs_add_le _ _
              _ = |deriv σ z₁ - 1| * |deriv σ z₂| + |deriv σ z₂ - 1| := by rw [abs_mul]
              _ ≤ (L₂ * |z₁|) * L₁ + L₂ * |z₂| := by
                    nlinarith [hlip z₁, hlip z₂, hb1 z₂, abs_nonneg (deriv σ z₁ - 1),
                      abs_nonneg (deriv σ z₂)]
              _ ≤ (L₂ * |z₁|) * L₁ + L₁ * (L₂ * |z₂|) := by
                    nlinarith [mul_nonneg hL₂ (abs_nonneg z₂)]
              _ = L₁ * L₂ * (|z₁| + |z₂|) := by ring
          rw [abs_mul, abs_mul]
          have hnn : 0 ≤ |a j| * |σ (nlPreAct W X j β)| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith
      _ = L₁ * L₂ * ∑ j : Fin m, |a j| * (|nlPreAct W X j α| + |nlPreAct W X j γ|) *
            |σ (nlPreAct W X j β)| := (Finset.mul_sum _ _ _).symm

/-! ### 3. Exact Nonlinear NFA / AGOP Master Identity & `p`-Homogeneous Alignment -/

/-- **M05 Theorem 3a (Exact Nonlinear NFA / AGOP Master Identity)**:
For ANY activation `σ`, ANY width `m`, ANY `d`, ANY `N ≥ 1`, and ANY weights `(a, W)`:
$$M_1^2 - \mathrm{AGOP} \;=\; W^\top \Big(C + (a a^\top) \odot (1 - \Sigma')\Big) W,$$
where `C = W Wᵀ - a aᵀ` (diagonal `‖w_j‖² - a_j²` from `A02`) and
`Σ'_{j₁ j₂} = N⁻¹ ∑ α, σ'(z_{j₁ α}) σ'(z_{j₂ α})`. -/
theorem nonlinear_nfa_agop_master_identity {m d N : ℕ} (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    featGram W * featGram W - nlAGOP σ a W X =
      Wᵀ * (nlImbalance a W +
        Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂))) * W := by
  ext k₁ k₂
  have hL1 : (featGram W * featGram W) k₁ k₂ =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, W j₁ k₁ * (W * Wᵀ) j₁ j₂ * W j₂ k₂ := by
    simp only [featGram, Matrix.mul_apply, Matrix.transpose_apply]
    calc ∑ r : Fin d, (∑ j₁ : Fin m, W j₁ k₁ * W j₁ r) * (∑ j₂ : Fin m, W j₂ r * W j₂ k₂)
        = ∑ r : Fin d, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            W j₁ k₁ * (W j₁ r * W j₂ r) * W j₂ k₂ := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ j₁ : Fin m, ∑ r : Fin d, ∑ j₂ : Fin m,
            W j₁ k₁ * (W j₁ r * W j₂ r) * W j₂ k₂ := Finset.sum_comm
      _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ r : Fin d,
            W j₁ k₁ * (W j₁ r * W j₂ r) * W j₂ k₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m, W j₁ k₁ * (∑ r : Fin d, W j₁ r * W j₂ r) * W j₂ k₂ := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
  have hL2 : nlAGOP σ a W X k₁ k₂ =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        W j₁ k₁ * (a j₁ * a j₂ * nlDerivCorr σ W X j₁ j₂) * W j₂ k₂ := by
    simp only [nlAGOP, nlInputGrad, nlDerivCorr, Matrix.of_apply]
    calc (N : ℝ)⁻¹ * ∑ α : Fin N,
            (∑ j₁ : Fin m, a j₁ * deriv σ (nlPreAct W X j₁ α) * W j₁ k₁) *
            (∑ j₂ : Fin m, a j₂ * deriv σ (nlPreAct W X j₂ α) * W j₂ k₂)
        = (N : ℝ)⁻¹ * ∑ α : Fin N, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            W j₁ k₁ * (a j₁ * a j₂ *
              (deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α))) * W j₂ k₂ := by
          congr 1; refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₂ _ => by ring
      _ = (N : ℝ)⁻¹ * ∑ j₁ : Fin m, ∑ α : Fin N, ∑ j₂ : Fin m,
            W j₁ k₁ * (a j₁ * a j₂ *
              (deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α))) * W j₂ k₂ := by
          rw [Finset.sum_comm]
      _ = (N : ℝ)⁻¹ * ∑ j₁ : Fin m, ∑ j₂ : Fin m, ∑ α : Fin N,
            W j₁ k₁ * (a j₁ * a j₂ *
              (deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α))) * W j₂ k₂ := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            W j₁ k₁ * (a j₁ * a j₂ *
              ((N : ℝ)⁻¹ * ∑ α : Fin N,
                deriv σ (nlPreAct W X j₁ α) * deriv σ (nlPreAct W X j₂ α))) * W j₂ k₂ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
  have hR : (Wᵀ * (nlImbalance a W +
        Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂))) * W) k₁ k₂ =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m,
        W j₁ k₁ * ((W * Wᵀ) j₁ j₂ - a j₁ * a j₂ * nlDerivCorr σ W X j₁ j₂) * W j₂ k₂ := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, nlImbalance,
      Matrix.sub_apply, Matrix.of_apply]
    calc ∑ j₂ : Fin m, (∑ j₁ : Fin m, W j₁ k₁ *
            ((W * Wᵀ) j₁ j₂ - a j₁ * a j₂ + a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂))) * W j₂ k₂
        = ∑ j₂ : Fin m, ∑ j₁ : Fin m,
            W j₁ k₁ * ((W * Wᵀ) j₁ j₂ - a j₁ * a j₂ * nlDerivCorr σ W X j₁ j₂) * W j₂ k₂ := by
          refine Finset.sum_congr rfl fun j₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j₁ _ => by ring
      _ = ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            W j₁ k₁ * ((W * Wᵀ) j₁ j₂ - a j₁ * a j₂ * nlDerivCorr σ W X j₁ j₂) * W j₂ k₂ :=
          Finset.sum_comm
  rw [Matrix.sub_apply, hL1, hL2, hR, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j₂ _ => by ring

/-- **M05 Theorem 3b (Exact NFA Recovery on Linear Networks & Active Positive ReLU Cones)**:
Whenever `N ≥ 1` and `σ'(z_{j α}) = 1` for all `(j, α)` (covering both `σ = id` and any ReLU
network strictly inside the active orthant `z_{j α} > 0`), the nonlinearity defect vanishes
identically, giving `M₁² - AGOP = Wᵀ C W` — and exact NFA `M₁² = AGOP` when `C = 0`! -/
theorem nonlinear_nfa_exact_of_unit_deriv {m d N : ℕ} (hN : 0 < N) (σ : ℝ → ℝ)
    (a : Fin m → ℝ) (W : Matrix (Fin m) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ)
    (hunit : ∀ j α, deriv σ (nlPreAct W X j α) = 1) :
    featGram W * featGram W - nlAGOP σ a W X = Wᵀ * nlImbalance a W * W ∧
    (nlImbalance a W = 0 → featGram W * featGram W = nlAGOP σ a W X) := by
  have hcorr : ∀ j₁ j₂, nlDerivCorr σ W X j₁ j₂ = 1 := fun j₁ j₂ => by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [nlDerivCorr, hunit, Finset.sum_const, nsmul_eq_mul, hN0]
  have hzero : Matrix.of (fun j₁ j₂ => a j₁ * a j₂ * (1 - nlDerivCorr σ W X j₁ j₂)) = 0 := by
    ext j₁ j₂; simp [hcorr]
  have hmain := nonlinear_nfa_agop_master_identity σ a W X
  rw [hzero, add_zero] at hmain
  exact ⟨hmain, fun hC => sub_eq_zero.mp (by rw [hmain, hC, Matrix.mul_zero, Matrix.zero_mul])⟩

/-- **M05 Theorem 3c (Single-Neuron `p`-Homogeneous Alignment, `A02` Bridge)**:
For a single neuron (`m = 1`) with `p`-homogeneous balance defect `δ = p * a₀² - ‖w₀‖²` (conserved
by `A02.homogeneous_neuron_balance_const_open`!), both `M₁²` and `AGOP` are exact scalar multiples
of `w₀ w₀ᵀ`, and `M₁² - AGOP = (a₀² * (p - Σ'_{00}) - δ) • (w₀ w₀ᵀ)`. -/
theorem single_neuron_phomog_nfa_alignment {d N : ℕ} (σ : ℝ → ℝ) (p : ℝ)
    (a : Fin 1 → ℝ) (W : Matrix (Fin 1) (Fin d) ℝ) (X : Matrix (Fin d) (Fin N) ℝ) :
    let δ : ℝ := p * a 0 ^ 2 - ∑ k : Fin d, W 0 k ^ 2
    let rank1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k₁ k₂ => W 0 k₁ * W 0 k₂
    featGram W * featGram W = (p * a 0 ^ 2 - δ) • rank1 ∧
    nlAGOP σ a W X = (a 0 ^ 2 * nlDerivCorr σ W X 0 0) • rank1 ∧
    featGram W * featGram W - nlAGOP σ a W X =
      (a 0 ^ 2 * (p - nlDerivCorr σ W X 0 0) - δ) • rank1 := by
  intro δ rank1
  have hM : featGram W * featGram W = (p * a 0 ^ 2 - δ) • rank1 := by
    ext k₁ k₂
    have hnorm : p * a 0 ^ 2 - δ = ∑ r : Fin d, W 0 r * W 0 r := by
      dsimp only [δ]; simp only [sq]; ring
    rw [hnorm]
    simp only [featGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      rank1, Matrix.of_apply, Fin.sum_univ_one]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hA : nlAGOP σ a W X = (a 0 ^ 2 * nlDerivCorr σ W X 0 0) • rank1 := by
    ext k₁ k₂
    simp only [nlAGOP, nlInputGrad, nlDerivCorr, Matrix.smul_apply, smul_eq_mul, rank1,
      Matrix.of_apply, Fin.sum_univ_one]
    calc (N : ℝ)⁻¹ * ∑ α : Fin N,
            (a 0 * deriv σ (nlPreAct W X 0 α) * W 0 k₁) *
            (a 0 * deriv σ (nlPreAct W X 0 α) * W 0 k₂)
        = (N : ℝ)⁻¹ * ∑ α : Fin N,
            a 0 ^ 2 * (deriv σ (nlPreAct W X 0 α) * deriv σ (nlPreAct W X 0 α)) *
              (W 0 k₁ * W 0 k₂) := by
          congr 1; refine Finset.sum_congr rfl fun α _ => by ring
      _ = a 0 ^ 2 * ((N : ℝ)⁻¹ * ∑ α : Fin N,
            deriv σ (nlPreAct W X 0 α) * deriv σ (nlPreAct W X 0 α)) * (W 0 k₁ * W 0 k₂) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ => by ring
  refine ⟨hM, hA, ?_⟩
  rw [hM, hA, ← sub_smul]
  congr 1; ring

/-! ### 4. Concrete Witnesses (`m = 2, d = 2, N = 2` & `m = 1` Quadratic) -/

/-- **M05 Concrete Witnesses**:
1. Balanced width-2 `W = I₂, a = (1, 0)` (Wait: `C = 0` for `W = diag(1, 0), a = (1, 0)` and
   `W = I₂` with `a`? Use rank-1 balanced `W = [[1, 0], [0, 0]], a = (1, 0)` and `X = I₂`!):
   - Linear (`σ = id`): `R ≡ 0` and exact NFA `M₁² = AGOP`;
   - Quadratic (`σ₁(z) = z + z²/2`, `c = 1`): nonzero closure residual `R(0,0,0) = 9/2 ≠ 0` AND
     nonzero NFA defect `(M₁² - AGOP) 0 0 = -3/2 ≠ 0`!
2. Active ReLU (`σ(z) = max z 0`, `m = 1`, `W = [[3, 4]], a = [5], X = [[1, 2], [1, 1]]`):
   all pre-activations are strictly positive (`7, 10`), `C = 0`, exact `M₁² = AGOP`!
3. Single-neuron `p = 2` quadratic `σ(z) = z²` (`W = [[1, 1]], a = [1]`):
   `2 a² - ‖w‖² = 0` (exact `p = 2` balance!), `X = [[1, 2], [0, 0]]`, exact `M₁² = 2 rank1`,
   `AGOP = 10 rank1`, `M₁² - AGOP = -8 rank1`! -/
theorem nonlinearClosure_m05_witnesses :
    (let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
     let a : Fin 2 → ℝ := ![1, 0]
     let X : Matrix (Fin 2) (Fin 2) ℝ := 1
     let σ₁ : ℝ → ℝ := fun z => z + (1 / 2) * z ^ 2
     nlImbalance a W = 0 ∧
     nlClosureRes id a W X 0 0 0 = 0 ∧
     featGram W * featGram W = nlAGOP id a W X ∧
     nlClosureRes σ₁ a W X 0 0 0 = 9 / 2 ∧
     (featGram W * featGram W - nlAGOP σ₁ a W X) 0 0 = -3 / 2) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![3, 4]]
     let a : Fin 1 → ℝ := ![5]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1, 1]]
     let relu : ℝ → ℝ := fun z => max z 0
     nlImbalance a W = 0 ∧
     featGram W * featGram W = nlAGOP relu a W X) ∧
    (let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 1]]
     let a : Fin 1 → ℝ := ![1]
     let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
     let sqAct : ℝ → ℝ := fun z => z ^ 2
     (2 * a 0 ^ 2 - ∑ k : Fin 2, W 0 k ^ 2 = 0) ∧
     (featGram W * featGram W) 0 0 = 2 ∧
     nlAGOP sqAct a W X 0 0 = 10 ∧
     (featGram W * featGram W - nlAGOP sqAct a W X) 0 0 = -8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro W a X σ₁
    have hC : nlImbalance a W = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (unfold nlImbalance
         rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
           Matrix.transpose_apply, Matrix.transpose_apply]
         simp [W, a])
    have hlin := nonlinear_nfa_exact_of_unit_deriv (by norm_num : 0 < 2) id a W X
      (fun _ _ => congrFun deriv_id' _)
    have hres_id : nlClosureRes id a W X 0 0 0 = 0 := by simp [nlClosureRes]
    have hq_fac := closure_residual_curv_bounds.1 (1 : ℝ) a W X 0 0 0
    have hres_q : nlClosureRes σ₁ a W X 0 0 0 = 9 / 2 := by
      have h' : nlClosureRes σ₁ a W X 0 0 0 = _ := hq_fac
      rw [h']
      simp [nlPreAct, W, a, X, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hhd : ∀ z : ℝ, deriv σ₁ z = 1 + z := fun z => by
      have h1 : HasDerivAt (fun t : ℝ => t + (1 / 2) * t ^ 2)
          (1 + (1 / 2) * ((2 : ℕ) * z ^ (2 - 1))) z :=
        (hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul (1 / 2))
      exact (h1.congr_deriv (by norm_num; ring)).deriv
    have hdef : (featGram W * featGram W - nlAGOP σ₁ a W X) 0 0 = -3 / 2 := by
      simp [featGram, nlAGOP, nlInputGrad, nlPreAct, hhd, W, a, X, Matrix.mul_apply,
        Fin.sum_univ_two]
      norm_num
    exact ⟨hC, hres_id, hlin.2 hC, hres_q, hdef⟩
  · intro W a X relu
    have hC : nlImbalance a W = 0 := by
      ext i j; fin_cases i; fin_cases j
      unfold nlImbalance
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply,
        Matrix.transpose_apply, Matrix.transpose_apply]
      simp [W, a]
      norm_num
    have hunit : ∀ j : Fin 1, ∀ α : Fin 2, deriv relu (nlPreAct W X j α) = 1 := fun j α => by
      have hpos : 0 < nlPreAct W X j α := by
        fin_cases j; fin_cases α <;>
          (simp [nlPreAct, W, X, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
      have hev : relu =ᶠ[nhds (nlPreAct W X j α)] id := by
        filter_upwards [isOpen_Ioi.mem_nhds hpos] with z hz
        change max z 0 = z
        exact max_eq_left (le_of_lt hz)
      rw [hev.deriv_eq, deriv_id']
    exact ⟨hC, (nonlinear_nfa_exact_of_unit_deriv (by norm_num : 0 < 2) relu a W X hunit).2 hC⟩
  · intro W a X sqAct
    have hbal : 2 * a 0 ^ 2 - ∑ k : Fin 2, W 0 k ^ 2 = 0 := by
      simp [a, W, Fin.sum_univ_two]; norm_num
    have hhd : ∀ z : ℝ, deriv sqAct z = 2 * z := fun z => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) ((2 : ℕ) * z ^ (2 - 1)) z := hasDerivAt_pow 2 z
      exact (h1.congr_deriv (by norm_num)).deriv
    have hal := single_neuron_phomog_nfa_alignment sqAct 2 a W X
    have hM00 : (featGram W * featGram W) 0 0 = 2 := by
      have h := congrArg (fun M => M 0 0) hal.1
      simp [a, W] at h
      norm_num at h
      exact h
    have hA00 : nlAGOP sqAct a W X 0 0 = 10 := by
      have h := congrArg (fun M => M 0 0) hal.2.1
      simp [nlDerivCorr, nlPreAct, hhd, a, W, X, Matrix.mul_apply, Fin.sum_univ_two] at h
      norm_num at h
      exact h
    refine ⟨hbal, hM00, hA00, ?_⟩
    rw [Matrix.sub_apply, hM00, hA00]
    norm_num

end TheoryLab.NNSubRiemannian
