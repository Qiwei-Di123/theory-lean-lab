import Mathlib

/-!
# A50 (`A-15` | NEW Level-2 Frontier: Hamiltonian/Symplectic Neural Nets, Continuous Adjoint ODEs & RealNVP Flows)

Opens brand-new Level-2 frontier **`A-15`**: physics-informed / symplectic / Hamiltonian neural
networks, structure-preserving integration vs. explicit Euler instability, Neural-ODE continuous
adjoint sensitivity (and exact discrete backpropagation equivalence), and exact invertible
normalizing flows (**228th Lean file**):

1. **Hamiltonian Conservation, Symplectic Tangent Flow, Liouville & `N`-Body Noether Laws
   (`hamiltonian_conservation_and_liouville`)**:
   - Canonical symplectic matrix `sympJ d = fromBlocks 0 1 (-1) 0` on `Fin d ⊕ Fin d` with
     `Jᵀ = -J`, `J² = -1`, `Jᵀ J = 1`, and `det J = 1` (3-shear factorization, zero permutation signs!).
   - Exact energy conservation `d/dt H(γ(t)) = 0` and interval constancy `H(γ(t)) = H(γ(t₀))` for
     every differentiable `2d`-D Hamiltonian `H` along its flow `γ' = J ∇H(γ)`.
   - Exact invariance of the canonical symplectic 2-form `ω(u(t), v(t)) = u(t) ⬝ᵥ J v(t)` along the
     linearized variational ODE `u' = J H(t) u`, and matrix invariance `Φ(t)ᵀ J Φ(t) = J` for
     symmetric Hessians `H(t)ᵀ = H(t)`.
   - Exact Liouville divergence-free condition `div(X_H) = trace(J * Hess H) = 0`, bridged directly
     to `ContDiffAt ℝ 2 H z` via Schwarz/Clairaut symmetry `IsSymmSndFDerivAt`.
   - Exact `N`-body (arbitrary `N, D`, masses `m_i > 0`, symmetric pairwise potential
     `V(q) = ½ ∑_{i, j} φ_{ij}(‖q_i - q_j‖²)`) conservation of energy `H`, total linear momentum
     `P_α = ∑_i p_{iα}`, and ALL components of total angular momentum
     `L_{αβ} = ∑_i (q_{iα} p_{iβ} - q_{iβ} p_{iα})`!

2. **Störmer–Verlet / Leapfrog Symplecticity & Shadow Hamiltonian vs. Explicit Euler Blowup
   (`leapfrog_symplectic_vs_euler_blowup`)**:
   - Arbitrary-`d` kick-drift-kick Störmer–Verlet map `leapfrogStep h F`: exact Fréchet derivative
     `DF = kickJac (h/2) A₁ * driftJac h * kickJac (h/2) A₀`, exact volume preservation
     `det DF = 1`, exact symplecticity `DFᵀ J DF = J` (for symmetric force Jacobians `A₀, A₁`),
     `t`-step symplectic & volume closure, and exact momentum-flip time reversibility!
   - Also characterizes the kick-step symplecticity obstruction: `kickJac τ A` is symplectic
     **iff** `τ = 0 ∨ Aᵀ = A` (showing why HNN potential gradients `F = -∇V` are needed, not
     arbitrary neural vector fields!).
   - General-frequency `ω > 0` harmonic oscillator: exact leapfrog shadow Hamiltonian
     `H_h(q, p) = ½(p² + ω²(1 - h² ω²/4) q²)` preserved identically for ALL `t : ℕ`, uniform
     two-sided energy envelope `(1 - h² ω²/4) H₀ ≤ H_t ≤ H₀ / (1 - h² ω²/4)` for ALL `|h| ω < 2`,
     unbounded linear secular drift at the sharp boundary `h ω = 2`, exponential blowup along the
     dominant eigenvector for ALL `|h| ω > 2`, AND **explicit Euler** exact exponential energy
     blowup `H_t = (1 + h² ω²)^t H₀ → +∞` with `det = 1 + h² ω² > 1` for ALL `h ≠ 0`!

3. **Neural-ODE Continuous Adjoint, Discrete Backprop & RealNVP Exact Likelihood
   (`continuous_adjoint_and_realnvp_flows`)**:
   - Forward sensitivity `δx' = J_x δx + J_θ δθ` (`δx(0) = 0`) paired with backward adjoint
     `a' = -J_xᵀ a` (`a(T) = gL`): exact pointwise identity
     `d/dt ⟨a(t), δx(t)⟩ = +⟨a(t), J_θ(t) δθ⟩` (**sign audit note**: catches and corrects the
     minus-sign typo in the informal queue summary — backward time `s = T - t` gives the minus
     sign matching Chen et al. `dL/dθ = -∫_T^0 aᵀ ∂_θ f dt = +∫_0^T aᵀ ∂_θ f dt`!), integrated FTC
     sensitivity formula, AND exact `K`-step residual Euler backpropagation equivalence!
   - Exact RealNVP affine coupling layer `realNVP s t` (arbitrary `d₁, d₂`, zero invertibility
     required on `s, t`): closed-form two-sided inverse `realNVPInv`, exact block-triangular
     `HasFDerivAt` Jacobian with `det J = ∏ exp(s_j(x_A)) > 0`, `log |det J| = ∑ s_j(x_A)`,
     composition with arbitrary coordinate permutations `Equiv.Perm` (`|det P_σ| = 1`), exact
     change-of-variables log-likelihood formula, and NICE (`s ≡ 0`) exact volume preservation!

4. **Concrete Witnesses (`symplectic_realnvp_a50_witness`)**:
   - Harmonic oscillator `ω = 1, h = 1`: leapfrog invariant `p² + (3/4) q²` (`H_t ∈ [3/8, 2/3]`)
     vs. explicit Euler exact `2^t / 2` blowup (`512` at `t = 10`!).
   - 2-step Neural-ODE residual Euler adjoint exactness (`5/4 = 5/4`).
   - 4D RealNVP round-trip, `det J = exp(-1)`, `log |det J| = -1`, and NICE `det J = 1`.
   - Exact 2-body 2D circular orbit witnessing simultaneous conservation of `H = 2`, `P = 0`,
     and nonzero angular momentum `L_{01} = 2`!
-/

namespace TheoryLab.NNSubRiemannian.A50

open scoped BigOperators Matrix
open Filter Topology

/-! ### Helper linear-algebra and calculus primitives -/

/-- Matrix transpose adjoint identity for `dotProduct`. -/
lemma dotProduct_mulVec_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : κ → ℝ) (M : Matrix κ ι ℝ) (v : ι → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct (Mᵀ *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- Continuous linear map `v ↦ ∑ i, g i * v i` on `ι → ℝ`. -/
noncomputable def dotCLM {ι : Type*} [Fintype ι] (g : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

@[simp]
lemma dotCLM_apply {ι : Type*} [Fintype ι] (g v : ι → ℝ) :
    dotCLM g v = dotProduct g v := by
  simp [dotCLM, dotProduct]

/-- Continuous linear map associated to a matrix `M : Matrix κ ι ℝ` acting on `ι → ℝ`. -/
noncomputable def matCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun k => dotCLM (fun i => M k i)

@[simp]
lemma matCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (v : ι → ℝ) :
    matCLM M v = M *ᵥ v := by
  ext k
  simp [matCLM, Matrix.mulVec]

/-- Standard coordinate basis vector on `ι → ℝ`. -/
def basisVec {ι : Type*} [DecidableEq ι] (i : ι) : ι → ℝ := Pi.single i 1

/-- Partial derivative along coordinate `i` on `ι → ℝ`. -/
noncomputable def partDeriv {ι : Type*} [DecidableEq ι]
    (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

private lemma hasDerivAt_update_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (basisVec i) t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst h
    simpa [basisVec] using hasDerivAt_id t
  · simpa [basisVec, h] using hasDerivAt_const t (x j)

private lemma partDeriv_eq_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (i : ι) (hf : DifferentiableAt ℝ f x) :
    partDeriv i f x = fderiv ℝ f x (basisVec i) := by
  have hu : Function.update x i (x i) = x := Function.update_eq_self i x
  have hc : HasDerivAt (fun t : ℝ => f (Function.update x i t))
      (fderiv ℝ f x (basisVec i)) (x i) := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [hu]; exact hf.hasFDerivAt
    exact hfd.comp_hasDerivAt (x i) (hasDerivAt_update_coord x i (x i))
  exact hc.deriv

private lemma line_eventually {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x₀ : ι → ℝ} (i : ι) {P : (ι → ℝ) → Prop} (hP : ∀ᶠ y in nhds x₀, P y) :
    ∀ᶠ t in nhds (x₀ i), P (Function.update x₀ i t) := by
  have hc : Continuous (fun t : ℝ => Function.update x₀ i t) :=
    continuous_pi fun j => by
      by_cases h : j = i
      · subst h; simpa using continuous_id
      · simpa [h] using continuous_const
  have ht : Tendsto (fun t : ℝ => Function.update x₀ i t) (nhds (x₀ i)) (nhds x₀) := by
    simpa [Function.update_eq_self] using hc.tendsto (x₀ i)
  exact ht.eventually hP

private lemma partDeriv2_eq_sndFDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} (i j : ι) (hf : ContDiffAt ℝ 2 f x₀) :
    partDeriv i (partDeriv j f) x₀ =
      fderiv ℝ (fderiv ℝ f) x₀ (basisVec i) (basisVec j) := by
  have hdiff_ev : ∀ᶠ y in nhds x₀, DifferentiableAt ℝ f y :=
    (hf.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : partDeriv j f =ᶠ[nhds x₀]
      fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec j)) (fderiv ℝ f y) :=
    hdiff_ev.mono fun y hy => partDeriv_eq_fderiv j hy
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x₀ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp := (ContinuousLinearMap.apply ℝ ℝ (basisVec j)).hasFDerivAt.comp x₀
    hfd_diff.hasFDerivAt
  have hline_ev : (fun t => partDeriv j f (Function.update x₀ i t)) =ᶠ[nhds (x₀ i)]
      fun t => (ContinuousLinearMap.apply ℝ ℝ (basisVec j)) (fderiv ℝ f (Function.update x₀ i t)) :=
    line_eventually i hev
  change deriv (fun t => partDeriv j f (Function.update x₀ i t)) (x₀ i) = _
  rw [hline_ev.deriv_eq]
  have hpd := partDeriv_eq_fderiv (f := fun y =>
    (ContinuousLinearMap.apply ℝ ℝ (basisVec j)) (fderiv ℝ f y)) i hcomp.differentiableAt
  change partDeriv i (fun y => (ContinuousLinearMap.apply ℝ ℝ (basisVec j)) (fderiv ℝ f y)) x₀ = _
  rw [hpd]
  have hfdeq := congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (basisVec i)) hcomp.fderiv
  simpa [Function.comp_def] using hfdeq

/-- Schwarz / Clairaut symmetry of mixed second partial derivatives for `C²` functions on `ι → ℝ`. -/
lemma partDeriv2_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} (i j : ι) (hf : ContDiffAt ℝ 2 f x₀) :
    partDeriv i (partDeriv j f) x₀ = partDeriv j (partDeriv i f) x₀ := by
  rw [partDeriv2_eq_sndFDeriv i j hf, partDeriv2_eq_sndFDeriv j i hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- Matrix Hessian `(i, j) ↦ ∂_j (∂_i f)(x₀)`. -/
noncomputable def hessMat {ι : Type*} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (x₀ : ι → ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => partDeriv j (partDeriv i f) x₀

lemma hessMat_transpose_eq_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x₀ : ι → ℝ} (hf : ContDiffAt ℝ 2 f x₀) :
    (hessMat f x₀)ᵀ = hessMat f x₀ := by
  ext i j
  simp [hessMat, partDeriv2_comm i j hf]

/-- A real curve with zero derivative on an open preconnected set `s` is constant on `s`. -/
lemma eq_const_of_hasDerivAt_zero_on {γ : ℝ → ℝ} {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hγ : ∀ t ∈ s, HasDerivAt γ 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    γ t = γ t₀ :=
  hs_open.is_const_of_deriv_eq_zero hs_conn
    (fun u hu => (hγ u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hγ u hu).deriv) ht ht₀

/-- Matrix-entry derivative helper for a product of differentiable matrix curves. -/
lemma hasDerivAt_matrix_mul {ι κ μ : Type*} [Fintype κ]
    {A B : ℝ → Matrix ι κ ℝ} {C D : ℝ → Matrix κ μ ℝ} {t : ℝ}
    (hA : ∀ i k, HasDerivAt (fun s => A s i k) (B t i k) t)
    (hC : ∀ k j, HasDerivAt (fun s => C s k j) (D t k j) t) (i : ι) (j : μ) :
    HasDerivAt (fun s => (A s * C s) i j) ((B t * C t + A t * D t) i j) t := by
  have hsum : HasDerivAt (fun s => ∑ k : κ, A s i k * C s k j)
      (∑ k : κ, (B t i k * C t k j + A t i k * D t k j)) t :=
    HasDerivAt.fun_sum fun k _ => (hA i k).mul (hC k j)
  refine hsum.congr_deriv ?_
  simp [Matrix.mul_apply, Finset.sum_add_distrib]

/-- Entrywise derivative of `M(t) *ᵥ v(t)`. -/
lemma hasDerivAt_mulVec {ι κ : Type*} [Fintype κ]
    {M M' : ℝ → Matrix ι κ ℝ} {v v' : ℝ → κ → ℝ} {t : ℝ}
    (hM : ∀ i k, HasDerivAt (fun s => M s i k) (M' t i k) t)
    (hv : ∀ k, HasDerivAt (fun s => v s k) (v' t k) t) (i : ι) :
    HasDerivAt (fun s => (M s *ᵥ v s) i) ((M' t *ᵥ v t + M t *ᵥ v' t) i) t := by
  have hsum : HasDerivAt (fun s => ∑ k : κ, M s i k * v s k)
      (∑ k : κ, (M' t i k * v t k + M t i k * v' t k)) t :=
    HasDerivAt.fun_sum fun k _ => (hM i k).mul (hv k)
  refine hsum.congr_deriv ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

/-- Derivative of `dotProduct (u t) (v t)`. -/
lemma hasDerivAt_dotProduct {ι : Type*} [Fintype ι]
    {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (u' i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (v' i) t) :
    HasDerivAt (fun s => dotProduct (u s) (v s))
      (dotProduct u' (v t) + dotProduct (u t) v') t := by
  have hsum : HasDerivAt (fun s => ∑ i : ι, u s i * v s i)
      (∑ i : ι, (u' i * v t i + u t i * v' i)) t :=
    HasDerivAt.fun_sum fun i _ => (hu i).mul (hv i)
  refine hsum.congr_deriv ?_
  simp [dotProduct, Finset.sum_add_distrib]

/-! ### Section 1: Hamiltonian Conservation, Symplectic Flow, Liouville & `N`-Body Noether Laws -/

/-- Canonical `2d × 2d` symplectic matrix `J = [[0, I_d], [-I_d, 0]]` on `Fin d ⊕ Fin d`. -/
def sympJ (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

/-- Canonical symplectic 2-form `ω(u, v) = uᵀ J v`. -/
def sympForm (d : ℕ) (u v : Fin d ⊕ Fin d → ℝ) : ℝ :=
  dotProduct u (sympJ d *ᵥ v)

/-- Symplectic matrix predicate `Mᵀ J M = J`. -/
def IsSymplectic (d : ℕ) (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) : Prop :=
  Mᵀ * sympJ d * M = sympJ d

/-- Canonical Hamiltonian vector field `X_H(z) = J *ᵥ gH(z) = (∂_p H, -∂_q H)`. -/
def hamField (d : ℕ) (gH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (z : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  sympJ d *ᵥ gH z

lemma sympJ_transpose (d : ℕ) : (sympJ d)ᵀ = -sympJ d := by
  ext i j; cases i <;> cases j <;> simp [sympJ, Matrix.one_apply, eq_comm]

lemma sympJ_mul_self (d : ℕ) : sympJ d * sympJ d = -1 := by
  ext i j; cases i <;> cases j <;> simp [sympJ, Matrix.fromBlocks_multiply, Matrix.one_apply]

lemma sympJ_transpose_mul_self (d : ℕ) : (sympJ d)ᵀ * sympJ d = 1 := by
  rw [sympJ_transpose, Matrix.neg_mul, sympJ_mul_self, neg_neg]

lemma sympJ_det (d : ℕ) : (sympJ d).det = 1 := by
  let U : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 1 0 1
  let L : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ := Matrix.fromBlocks 1 0 (-1) 1
  have hfac : U * L * U = sympJ d := by
    simp [U, L, sympJ, Matrix.fromBlocks_multiply]
  have hU : U.det = 1 := by simp [U, Matrix.det_fromBlocks_zero₂₁]
  have hL : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₁₂]
  rw [← hfac, Matrix.det_mul, Matrix.det_mul, hU, hL, mul_one, mul_one]

lemma isSymplectic_one (d : ℕ) : IsSymplectic d 1 := by
  simp [IsSymplectic]

lemma isSymplectic_mul {d : ℕ} {M₁ M₂ : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (h₁ : IsSymplectic d M₁) (h₂ : IsSymplectic d M₂) : IsSymplectic d (M₁ * M₂) := by
  unfold IsSymplectic at *
  calc (M₁ * M₂)ᵀ * sympJ d * (M₁ * M₂)
      = M₂ᵀ * (M₁ᵀ * sympJ d * M₁) * M₂ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = M₂ᵀ * sympJ d * M₂ := by rw [h₁]
    _ = sympJ d := h₂

lemma isSymplectic_pow {d : ℕ} {M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hM : IsSymplectic d M) (t : ℕ) : IsSymplectic d (M ^ t) := by
  induction t with
  | zero => simpa using isSymplectic_one d
  | succ k ih => rw [pow_succ]; exact isSymplectic_mul ih hM

/-- Divergence-free condition `trace (J * H) = 0` for ANY symmetric matrix `H`. -/
lemma trace_sympJ_mul_eq_zero {d : ℕ} {H : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ}
    (hH : Hᵀ = H) : Matrix.trace (sympJ d * H) = 0 := by
  have h : Matrix.trace (sympJ d * H) = -Matrix.trace (sympJ d * H) := by
    calc Matrix.trace (sympJ d * H)
        = Matrix.trace ((sympJ d * H)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Hᵀ * (sympJ d)ᵀ) := by rw [Matrix.transpose_mul]
      _ = Matrix.trace (H * (-sympJ d)) := by rw [hH, sympJ_transpose]
      _ = -Matrix.trace (H * sympJ d) := by rw [Matrix.mul_neg, Matrix.trace_neg]
      _ = -Matrix.trace (sympJ d * H) := by rw [Matrix.trace_mul_comm]
  linarith

/-- `N`-body total energy `½ ∑_i ‖p_i‖² / m_i + ½ ∑_{i, j} φ_{ij}(‖q_i - q_j‖²)`. -/
noncomputable def nBodyEnergy {N D : ℕ} (m : Fin N → ℝ)
    (φ : Fin N → Fin N → ℝ → ℝ)
    (q p : Fin N → Fin D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i : Fin N, (∑ α : Fin D, (p i α) ^ 2) / m i) +
  (1 / 2 : ℝ) * (∑ i : Fin N, ∑ j : Fin N, φ i j (∑ α : Fin D, (q i α - q j α) ^ 2))

/-- `N`-body total linear momentum component `P_α = ∑_i p_{iα}`. -/
def nBodyLinMom {N D : ℕ} (p : Fin N → Fin D → ℝ) (α : Fin D) : ℝ :=
  ∑ i : Fin N, p i α

/-- `N`-body total angular momentum component `L_{αβ} = ∑_i (q_{iα} p_{iβ} - q_{iβ} p_{iα})`. -/
def nBodyAngMom {N D : ℕ} (q p : Fin N → Fin D → ℝ) (α β : Fin D) : ℝ :=
  ∑ i : Fin N, (q i α * p i β - q i β * p i α)

/-- Pairwise central force `F_i = -∂_{q_i} V = -2 ∑_j φ'_{ij}(‖q_i - q_j‖²) (q_i - q_j)`. -/
def nBodyForce {N D : ℕ} (φ' : Fin N → Fin N → ℝ → ℝ)
    (q : Fin N → Fin D → ℝ) (i : Fin N) (α : Fin D) : ℝ :=
  -2 * ∑ j : Fin N, φ' i j (∑ β : Fin D, (q i β - q j β) ^ 2) * (q i α - q j α)

/-- **Theorem 1 (`hamiltonian_conservation_and_liouville`)**:
1. Exact energy conservation `d/dt H(γ(t)) = 0` and interval constancy `H(γ(t)) = H(γ(t₀))`
   for any differentiable Hamiltonian `H` along its canonical flow `γ' = J ∇H(γ)`.
2. Exact invariance of the canonical symplectic 2-form `ω(u(t), v(t))` along the linearized
   variational ODE `u' = J H(t) u`, and matrix symplecticity `Φ(t)ᵀ J Φ(t) = J` for `Φ(t₀) = 1`.
3. Exact Liouville divergence-free law `trace(J * Hess H) = 0` and coordinate divergence
   `∑_k ∂_k (J ∇H)_k = 0` for any `C²` Hamiltonian `H`.
4. Exact `N`-body conservation of energy `H`, total linear momentum `P_α`, and all angular momentum
   components `L_{αβ}` under any symmetric differentiable pairwise potential `φ_{ij}(‖q_i - q_j‖²)`. -/
theorem hamiltonian_conservation_and_liouville
    {d : ℕ} (H : (Fin d ⊕ Fin d → ℝ) → ℝ) (gH : (Fin d ⊕ Fin d → ℝ) → (Fin d ⊕ Fin d → ℝ))
    (γ : ℝ → Fin d ⊕ Fin d → ℝ) (s : Set ℝ)
    (hs_open : IsOpen s) (hs_conn : IsPreconnected s)
    (hH_diff : ∀ t ∈ s, HasFDerivAt H (dotCLM (gH (γ t))) (γ t))
    (hγ_ode : ∀ t ∈ s, HasDerivAt γ (hamField d gH (γ t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    -- (1) Exact energy conservation along the Hamiltonian flow
    (∀ τ ∈ s, HasDerivAt (fun r => H (γ r)) 0 τ) ∧
    H (γ t) = H (γ t₀) ∧
    -- (2) Exact symplectic 2-form & fundamental-matrix invariance
    (∀ (Hmat : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
       (u v : ℝ → Fin d ⊕ Fin d → ℝ)
       (Φ : ℝ → Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ),
      (∀ τ ∈ s, (Hmat τ)ᵀ = Hmat τ) →
      (∀ τ ∈ s, ∀ i, HasDerivAt (fun r => u r i) (((sympJ d * Hmat τ) *ᵥ u τ) i) τ) →
      (∀ τ ∈ s, ∀ i, HasDerivAt (fun r => v r i) (((sympJ d * Hmat τ) *ᵥ v τ) i) τ) →
      (∀ τ ∈ s, ∀ i j, HasDerivAt (fun r => Φ r i j) ((sympJ d * Hmat τ * Φ τ) i j) τ) →
      Φ t₀ = 1 →
      (∀ τ ∈ s, HasDerivAt (fun r => sympForm d (u r) (v r)) 0 τ) ∧
      sympForm d (u t) (v t) = sympForm d (u t₀) (v t₀) ∧
      IsSymplectic d (Φ t)) ∧
    -- (3) Liouville divergence-free theorem for any C² Hamiltonian
    (∀ (z : Fin d ⊕ Fin d → ℝ), ContDiffAt ℝ 2 H z →
      Matrix.trace (sympJ d * hessMat H z) = 0 ∧
      (∑ i : Fin d, partDeriv (Sum.inl i) (fun w => partDeriv (Sum.inr i) H w) z +
       ∑ i : Fin d, partDeriv (Sum.inr i) (fun w => -partDeriv (Sum.inl i) H w) z) = 0) ∧
    -- (4) Exact N-body energy, linear momentum & angular momentum Noether conservation
    (∀ {N D : ℕ} (m : Fin N → ℝ) (φ φ' : Fin N → Fin N → ℝ → ℝ)
       (q p : ℝ → Fin N → Fin D → ℝ),
      (∀ i, 0 < m i) →
      (∀ i j r, φ i j r = φ j i r) →
      (∀ i j r, φ' i j r = φ' j i r) →
      (∀ i j r, HasDerivAt (φ i j) (φ' i j r) r) →
      (∀ τ ∈ s, ∀ i α, HasDerivAt (fun r => q r i α) (p τ i α / m i) τ) →
      (∀ τ ∈ s, ∀ i α, HasDerivAt (fun r => p r i α) (nBodyForce φ' (q τ) i α) τ) →
      (∀ τ ∈ s, HasDerivAt (fun r => nBodyEnergy m φ (q r) (p r)) 0 τ) ∧
      nBodyEnergy m φ (q t) (p t) = nBodyEnergy m φ (q t₀) (p t₀) ∧
      (∀ α, nBodyLinMom (p t) α = nBodyLinMom (p t₀) α) ∧
      (∀ α β, nBodyAngMom (q t) (p t) α β = nBodyAngMom (q t₀) (p t₀) α β)) := by
  have hE_deriv : ∀ τ ∈ s, HasDerivAt (fun r => H (γ r)) 0 τ := fun τ hτ => by
    have hc := (hH_diff τ hτ).comp_hasDerivAt τ (hγ_ode τ hτ)
    refine hc.congr_deriv ?_
    change dotCLM (gH (γ τ)) (sympJ d *ᵥ gH (γ τ)) = 0
    have hskew : dotProduct (gH (γ τ)) (sympJ d *ᵥ gH (γ τ)) =
        -dotProduct (gH (γ τ)) (sympJ d *ᵥ gH (γ τ)) := by
      calc dotProduct (gH (γ τ)) (sympJ d *ᵥ gH (γ τ))
          = dotProduct ((sympJ d)ᵀ *ᵥ gH (γ τ)) (gH (γ τ)) := dotProduct_mulVec_eq _ _ _
        _ = dotProduct (-(sympJ d *ᵥ gH (γ τ))) (gH (γ τ)) := by
              rw [sympJ_transpose, Matrix.neg_mulVec]
        _ = -dotProduct (sympJ d *ᵥ gH (γ τ)) (gH (γ τ)) := neg_dotProduct _ _
        _ = -dotProduct (gH (γ τ)) (sympJ d *ᵥ gH (γ τ)) := by rw [dotProduct_comm]
    rw [dotCLM_apply]
    linarith
  refine ⟨hE_deriv, eq_const_of_hasDerivAt_zero_on hs_open hs_conn hE_deriv ht₀ ht, ?_, ?_, ?_⟩
  · -- Part 2: symplectic 2-form & fundamental matrix
    intro Hmat u v Φ hHsym hu hv hΦ hΦ0
    have hω : ∀ τ ∈ s, HasDerivAt (fun r => sympForm d (u r) (v r)) 0 τ := fun τ hτ => by
      have hJv : ∀ i, HasDerivAt (fun r => (sympJ d *ᵥ v r) i)
          ((sympJ d *ᵥ ((sympJ d * Hmat τ) *ᵥ v τ)) i) τ := fun i => by
        have h := hasDerivAt_mulVec (M := fun _ => sympJ d) (M' := fun _ => 0)
          (v := v) (v' := fun r => (sympJ d * Hmat r) *ᵥ v r)
          (fun a b => hasDerivAt_const τ (sympJ d a b)) (hv τ hτ) i
        simpa [Matrix.zero_mulVec] using h
      have hd := hasDerivAt_dotProduct (hu τ hτ) hJv
      refine hd.congr_deriv ?_
      have h1 : dotProduct ((sympJ d * Hmat τ) *ᵥ u τ) (sympJ d *ᵥ v τ) =
          dotProduct (u τ) (Hmat τ *ᵥ v τ) := by
        calc dotProduct ((sympJ d * Hmat τ) *ᵥ u τ) (sympJ d *ᵥ v τ)
            = dotProduct (u τ) ((sympJ d * Hmat τ)ᵀ *ᵥ (sympJ d *ᵥ v τ)) := by
                rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]
          _ = dotProduct (u τ) ((Hmat τ * ((sympJ d)ᵀ * sympJ d)) *ᵥ v τ) := by
                rw [Matrix.transpose_mul, hHsym τ hτ, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct (u τ) (Hmat τ *ᵥ v τ) := by
                rw [sympJ_transpose_mul_self, Matrix.mul_one]
      have h2 : dotProduct (u τ) (sympJ d *ᵥ ((sympJ d * Hmat τ) *ᵥ v τ)) =
          -dotProduct (u τ) (Hmat τ *ᵥ v τ) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, sympJ_mul_self,
          Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mulVec, dotProduct_neg]
      linarith
    have hΦsym : ∀ τ ∈ s, ∀ i j,
        HasDerivAt (fun r => ((Φ r)ᵀ * sympJ d * Φ r) i j) 0 τ := fun τ hτ i j => by
      have hΦT : ∀ a b, HasDerivAt (fun r => (Φ r)ᵀ a b) ((sympJ d * Hmat τ * Φ τ)ᵀ a b) τ :=
        fun a b => hΦ τ hτ b a
      have hJΦ : ∀ a b, HasDerivAt (fun r => (sympJ d * Φ r) a b)
          ((sympJ d * (sympJ d * Hmat τ * Φ τ)) a b) τ := fun a b => by
        have h := hasDerivAt_matrix_mul (A := fun _ => sympJ d) (B := fun _ => 0)
          (C := Φ) (D := fun r => sympJ d * Hmat r * Φ r)
          (fun p q => hasDerivAt_const τ (sympJ d p q)) (hΦ τ hτ) a b
        simpa [Matrix.zero_mul] using h
      have hprod := hasDerivAt_matrix_mul (A := fun r => (Φ r)ᵀ)
        (B := fun r => (sympJ d * Hmat r * Φ r)ᵀ)
        (C := fun r => sympJ d * Φ r) (D := fun r => sympJ d * (sympJ d * Hmat r * Φ r))
        hΦT hJΦ i j
      have heq_fn : (fun r => ((Φ r)ᵀ * sympJ d * Φ r) i j) =
          (fun r => ((Φ r)ᵀ * (sympJ d * Φ r)) i j) := by
        funext r; rw [Matrix.mul_assoc]
      rw [heq_fn]
      refine hprod.congr_deriv ?_
      have hzero : (sympJ d * Hmat τ * Φ τ)ᵀ * (sympJ d * Φ τ) +
          (Φ τ)ᵀ * (sympJ d * (sympJ d * Hmat τ * Φ τ)) = 0 := by
        have ht1 : (sympJ d * Hmat τ * Φ τ)ᵀ * (sympJ d * Φ τ) =
            (Φ τ)ᵀ * (Hmat τ * Φ τ) := by
          calc (sympJ d * Hmat τ * Φ τ)ᵀ * (sympJ d * Φ τ)
              = (Φ τ)ᵀ * Hmat τ * (sympJ d)ᵀ * sympJ d * Φ τ := by
                  simp only [Matrix.transpose_mul, hHsym τ hτ, Matrix.mul_assoc]
            _ = (Φ τ)ᵀ * Hmat τ * ((sympJ d)ᵀ * sympJ d) * Φ τ := by
                  simp only [Matrix.mul_assoc]
            _ = (Φ τ)ᵀ * (Hmat τ * Φ τ) := by
                  rw [sympJ_transpose_mul_self, Matrix.mul_one, Matrix.mul_assoc]
        have ht2 : (Φ τ)ᵀ * (sympJ d * (sympJ d * Hmat τ * Φ τ)) =
            -((Φ τ)ᵀ * (Hmat τ * Φ τ)) := by
          rw [← Matrix.mul_assoc (sympJ d) (sympJ d * Hmat τ),
            ← Matrix.mul_assoc (sympJ d) (sympJ d) (Hmat τ),
            sympJ_mul_self, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg]
        rw [ht1, ht2, add_neg_cancel]
      exact congrFun (congrFun hzero i) j
    have hΦ_const : IsSymplectic d (Φ t) := by
      ext i j
      have h := eq_const_of_hasDerivAt_zero_on hs_open hs_conn
        (fun τ hτ => hΦsym τ hτ i j) ht₀ ht
      simpa [hΦ0] using h
    exact ⟨hω, eq_const_of_hasDerivAt_zero_on hs_open hs_conn hω ht₀ ht, hΦ_const⟩
  · -- Part 3: Liouville divergence-free theorem
    intro z hC2
    have htr := trace_sympJ_mul_eq_zero (hessMat_transpose_eq_self hC2)
    refine ⟨htr, ?_⟩
    have hneg : ∀ i : Fin d,
        partDeriv (Sum.inr i) (fun w => -partDeriv (Sum.inl i) H w) z =
        -partDeriv (Sum.inr i) (partDeriv (Sum.inl i) H) z := fun i => by
      change deriv (fun r : ℝ => -(partDeriv (Sum.inl i) H (Function.update z (Sum.inr i) r)))
        (z (Sum.inr i)) = _
      exact deriv.neg
    calc ∑ i : Fin d, partDeriv (Sum.inl i) (partDeriv (Sum.inr i) H) z +
            ∑ i : Fin d, partDeriv (Sum.inr i) (fun w => -partDeriv (Sum.inl i) H w) z
        = ∑ i : Fin d, (partDeriv (Sum.inl i) (partDeriv (Sum.inr i) H) z +
            -partDeriv (Sum.inr i) (partDeriv (Sum.inl i) H) z) := by
            simp_rw [hneg, Finset.sum_add_distrib]
      _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            rw [partDeriv2_comm (Sum.inl i) (Sum.inr i) hC2, add_neg_cancel]
  · -- Part 4: Exact N-body conservation laws
    intro N D m φ φ' q p _hm hφsym hφ'sym hφd hqd hpd
    have _ := hφsym
    have hE_nb : ∀ τ ∈ s, HasDerivAt (fun r => nBodyEnergy m φ (q r) (p r)) 0 τ := fun τ hτ => by
      have hkin : HasDerivAt
          (fun r => (1 / 2 : ℝ) * ∑ i : Fin N, (∑ α : Fin D, (p r i α) ^ 2) / m i)
          ((1 / 2 : ℝ) * ∑ i : Fin N,
            (∑ α : Fin D, 2 * p τ i α * nBodyForce φ' (q τ) i α) / m i) τ := by
        refine (HasDerivAt.fun_sum fun i _ => ?_).const_mul (1 / 2 : ℝ)
        refine (HasDerivAt.fun_sum fun α _ => ?_).div_const (m i)
        simpa [pow_one, mul_assoc] using (hpd τ hτ i α).pow 2
      have hpot : HasDerivAt
          (fun r => (1 / 2 : ℝ) *
            ∑ i : Fin N, ∑ j : Fin N, φ i j (∑ α : Fin D, (q r i α - q r j α) ^ 2))
          ((1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, 2 * (q τ i α - q τ j α) *
              (p τ i α / m i - p τ j α / m j)) τ := by
        refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_).const_mul (1 / 2 : ℝ)
        have hdist : HasDerivAt (fun r => ∑ α : Fin D, (q r i α - q r j α) ^ 2)
            (∑ α : Fin D, 2 * (q τ i α - q τ j α) * (p τ i α / m i - p τ j α / m j)) τ :=
          HasDerivAt.fun_sum fun α _ => by
            simpa [pow_one, mul_assoc] using ((hqd τ hτ i α).sub (hqd τ hτ j α)).pow 2
        exact (hφd i j _).comp τ hdist
      refine (hkin.add hpot).congr_deriv ?_
      have hkin_simp : (1 / 2 : ℝ) * ∑ i : Fin N,
            (∑ α : Fin D, 2 * p τ i α * nBodyForce φ' (q τ) i α) / m i =
          -2 * ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, (p τ i α / m i) * (q τ i α - q τ j α) := by
        have hstep1 : ∀ i : Fin N,
            (∑ α : Fin D, 2 * p τ i α * nBodyForce φ' (q τ) i α) / m i =
            -4 * ∑ j : Fin N, φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
              ∑ α : Fin D, (p τ i α / m i) * (q τ i α - q τ j α) := fun i => by
          rw [Finset.sum_div]
          calc ∑ α : Fin D, 2 * p τ i α * nBodyForce φ' (q τ) i α / m i
              = ∑ α : Fin D, ∑ j : Fin N,
                  (-4) * (φ' i j (∑ β : Fin D, (q τ i β - q τ j β) ^ 2) *
                    ((p τ i α / m i) * (q τ i α - q τ j α))) := by
                  refine Finset.sum_congr rfl fun α _ => ?_
                  simp only [nBodyForce, Finset.mul_sum, Finset.sum_div]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
            _ = ∑ j : Fin N, ∑ α : Fin D,
                  (-4) * (φ' i j (∑ β : Fin D, (q τ i β - q τ j β) ^ 2) *
                    ((p τ i α / m i) * (q τ i α - q τ j α))) := Finset.sum_comm
            _ = -4 * ∑ j : Fin N, φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
                  ∑ α : Fin D, (p τ i α / m i) * (q τ i α - q τ j α) := by
                  simp only [Finset.mul_sum]
        simp_rw [hstep1, ← Finset.mul_sum]
        ring
      have hpot_simp : (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, 2 * (q τ i α - q τ j α) * (p τ i α / m i - p τ j α / m j) =
          2 * ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, (p τ i α / m i) * (q τ i α - q τ j α) := by
        let A : Fin N → Fin N → ℝ := fun i j =>
          φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
          ∑ α : Fin D, (p τ i α / m i) * (q τ i α - q τ j α)
        have hswap : ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, (-(p τ j α / m j)) * (q τ i α - q τ j α) =
            ∑ i : Fin N, ∑ j : Fin N, A i j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          dsimp [A]
          have hdist_sym : ∑ α : Fin D, (q τ i α - q τ j α) ^ 2 =
              ∑ α : Fin D, (q τ j α - q τ i α) ^ 2 :=
            Finset.sum_congr rfl fun α _ => by ring
          rw [hφ'sym i j, hdist_sym]
          congr 1
          refine Finset.sum_congr rfl fun α _ => by ring
        have hsplit : ∑ i : Fin N, ∑ j : Fin N,
            φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
            ∑ α : Fin D, 2 * (q τ i α - q τ j α) * (p τ i α / m i - p τ j α / m j) =
            2 * ((∑ i : Fin N, ∑ j : Fin N, A i j) +
              ∑ i : Fin N, ∑ j : Fin N,
                φ' i j (∑ α : Fin D, (q τ i α - q τ j α) ^ 2) *
                ∑ α : Fin D, (-(p τ j α / m j)) * (q τ i α - q τ j α)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp [A]
          rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm 2, mul_assoc,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hsplit, hswap]
        dsimp [A]
        ring
      rw [hkin_simp, hpot_simp]
      ring
    have hP_nb : ∀ α, ∀ τ ∈ s, HasDerivAt (fun r => nBodyLinMom (p r) α) 0 τ := fun α τ hτ => by
      have hd : HasDerivAt (fun r => ∑ i : Fin N, p r i α)
          (∑ i : Fin N, nBodyForce φ' (q τ) i α) τ :=
        HasDerivAt.fun_sum fun i _ => hpd τ hτ i α
      refine hd.congr_deriv ?_
      let F : Fin N → Fin N → ℝ := fun i j =>
        φ' i j (∑ β : Fin D, (q τ i β - q τ j β) ^ 2) * (q τ i α - q τ j α)
      have hskew : ∑ i : Fin N, ∑ j : Fin N, F i j = -(∑ i : Fin N, ∑ j : Fin N, F i j) := by
        calc ∑ i : Fin N, ∑ j : Fin N, F i j
            = ∑ j : Fin N, ∑ i : Fin N, F i j := Finset.sum_comm
          _ = ∑ j : Fin N, ∑ i : Fin N, (-F j i) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              dsimp [F]
              have hd_sym : ∑ β : Fin D, (q τ i β - q τ j β) ^ 2 =
                  ∑ β : Fin D, (q τ j β - q τ i β) ^ 2 :=
                Finset.sum_congr rfl fun β _ => by ring
              rw [hφ'sym i j, hd_sym]; ring
          _ = -(∑ i : Fin N, ∑ j : Fin N, F i j) := by
              simp only [Finset.sum_neg_distrib]
      have hsum0 : ∑ i : Fin N, ∑ j : Fin N, F i j = 0 := by linarith
      calc ∑ i : Fin N, nBodyForce φ' (q τ) i α
          = -2 * ∑ i : Fin N, ∑ j : Fin N, F i j := by
              simp only [nBodyForce, Finset.mul_sum]; rfl
        _ = 0 := by rw [hsum0, mul_zero]
    have hL_nb : ∀ α β, ∀ τ ∈ s, HasDerivAt (fun r => nBodyAngMom (q r) (p r) α β) 0 τ :=
      fun α β τ hτ => by
        have hd : HasDerivAt (fun r => ∑ i : Fin N, (q r i α * p r i β - q r i β * p r i α))
            (∑ i : Fin N, ((p τ i α / m i) * p τ i β + q τ i α * nBodyForce φ' (q τ) i β -
              ((p τ i β / m i) * p τ i α + q τ i β * nBodyForce φ' (q τ) i α))) τ :=
          HasDerivAt.fun_sum fun i _ =>
            ((hqd τ hτ i α).mul (hpd τ hτ i β)).sub ((hqd τ hτ i β).mul (hpd τ hτ i α))
        refine hd.congr_deriv ?_
        let T : Fin N → Fin N → ℝ := fun i j =>
          φ' i j (∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2) *
            (q τ i α * q τ j β - q τ i β * q τ j α)
        have hskew : ∑ i : Fin N, ∑ j : Fin N, T i j = -(∑ i : Fin N, ∑ j : Fin N, T i j) := by
          calc ∑ i : Fin N, ∑ j : Fin N, T i j
              = ∑ j : Fin N, ∑ i : Fin N, T i j := Finset.sum_comm
            _ = ∑ j : Fin N, ∑ i : Fin N, (-T j i) := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
                dsimp [T]
                have hd_sym : ∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2 =
                    ∑ γ : Fin D, (q τ j γ - q τ i γ) ^ 2 :=
                  Finset.sum_congr rfl fun γ _ => by ring
                rw [hφ'sym i j, hd_sym]; ring
            _ = -(∑ i : Fin N, ∑ j : Fin N, T i j) := by
                simp only [Finset.sum_neg_distrib]
        have hT0 : ∑ i : Fin N, ∑ j : Fin N, T i j = 0 := by linarith
        have hrewrite : ∑ i : Fin N,
              ((p τ i α / m i) * p τ i β + q τ i α * nBodyForce φ' (q τ) i β -
                ((p τ i β / m i) * p τ i α + q τ i β * nBodyForce φ' (q τ) i α)) =
            2 * ∑ i : Fin N, ∑ j : Fin N, T i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hkin0 : (p τ i α / m i) * p τ i β = (p τ i β / m i) * p τ i α := by ring
          simp only [nBodyForce, Finset.mul_sum, ← Finset.sum_sub_distrib, T]
          have : (p τ i α / m i) * p τ i β +
              ∑ j : Fin N, q τ i α * (-2 * (φ' i j (∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2) *
                (q τ i β - q τ j β))) -
              ((p τ i β / m i) * p τ i α +
              ∑ j : Fin N, q τ i β * (-2 * (φ' i j (∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2) *
                (q τ i α - q τ j α)))) =
              ∑ j : Fin N, (q τ i α * (-2 * (φ' i j (∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2) *
                (q τ i β - q τ j β))) -
              q τ i β * (-2 * (φ' i j (∑ γ : Fin D, (q τ i γ - q τ j γ) ^ 2) *
                (q τ i α - q τ j α)))) := by
            rw [Finset.sum_sub_distrib]; linarith
          rw [this]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrewrite, hT0, mul_zero]
    exact ⟨hE_nb, eq_const_of_hasDerivAt_zero_on hs_open hs_conn hE_nb ht₀ ht,
      fun α => eq_const_of_hasDerivAt_zero_on hs_open hs_conn (hP_nb α) ht₀ ht,
      fun α β => eq_const_of_hasDerivAt_zero_on hs_open hs_conn (hL_nb α β) ht₀ ht⟩

/-! ### Section 2: Störmer–Verlet / Leapfrog Symplecticity vs. Explicit Euler Blowup -/

/-- Kick step `(q, p) ↦ (q, p + τ F(q))`. -/
noncomputable def kickStep {d : ℕ} (τ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i) + τ * F (fun j => z (Sum.inl j)) i)

/-- Drift step `(q, p) ↦ (q + τ p, p)`. -/
noncomputable def driftStep {d : ℕ} (τ : ℝ) (z : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun i => z (Sum.inl i) + τ * z (Sum.inr i)) (fun i => z (Sum.inr i))

/-- Momentum reversal `(q, p) ↦ (q, -p)`. -/
def flipP {d : ℕ} (z : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  Sum.elim (fun i => z (Sum.inl i)) (fun i => -z (Sum.inr i))

/-- Kick-drift-kick Störmer–Verlet / Leapfrog step of size `h`. -/
noncomputable def leapfrogStep {d : ℕ} (h : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin d ⊕ Fin d → ℝ) : Fin d ⊕ Fin d → ℝ :=
  kickStep (h / 2) F (driftStep h (kickStep (h / 2) F z))

/-- Kick Jacobian `[[I, 0], [τ A, I]]`. -/
def kickJac {d : ℕ} (τ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 (τ • A) 1

/-- Drift Jacobian `[[I, τ I], [0, I]]`. -/
def driftJac (d : ℕ) (τ : ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 (τ • 1) 0 1

lemma kickJac_det {d : ℕ} (τ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (kickJac τ A).det = 1 := by
  simp [kickJac]

lemma driftJac_det (d : ℕ) (τ : ℝ) : (driftJac d τ).det = 1 := by
  simp [driftJac]

/-- Kick Jacobian is symplectic **iff** `τ = 0` or `A` is symmetric (`F = -∇V` necessity!). -/
lemma kickJac_isSymplectic_iff {d : ℕ} (τ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    IsSymplectic d (kickJac τ A) ↔ τ = 0 ∨ Aᵀ = A := by
  have hprod : (kickJac τ A)ᵀ * sympJ d * kickJac τ A =
      Matrix.fromBlocks (τ • (A - Aᵀ)) 1 (-1) 0 := by
    simp [kickJac, sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_smul, sub_eq_add_neg, smul_add, add_comm]
  unfold IsSymplectic
  rw [hprod, sympJ]
  constructor
  · intro h
    have h11 : τ • (A - Aᵀ) = 0 := by
      ext i j
      exact congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    rcases smul_eq_zero.mp h11 with hτ | hA
    · exact Or.inl hτ
    · exact Or.inr (sub_eq_zero.mp hA).symm
  · rintro (rfl | hA)
    · simp
    · simp [hA]

lemma driftJac_isSymplectic (d : ℕ) (τ : ℝ) : IsSymplectic d (driftJac d τ) := by
  unfold IsSymplectic
  simp [driftJac, sympJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

/-- Exact Fréchet derivative of `kickStep`. -/
lemma hasFDerivAt_kickStep {d : ℕ} (τ : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (A : Matrix (Fin d) (Fin d) ℝ) (z : Fin d ⊕ Fin d → ℝ)
    (hF : HasFDerivAt F (matCLM A) (fun j => z (Sum.inl j))) :
    HasFDerivAt (kickStep τ F) (matCLM (kickJac τ A)) z := by
  have hprojL : HasFDerivAt (fun w : Fin d ⊕ Fin d → ℝ => fun j : Fin d => w (Sum.inl j))
      (ContinuousLinearMap.pi fun j =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ⊕ Fin d => ℝ) (Sum.inl j)) z :=
    hasFDerivAt_pi.mpr fun j => hasFDerivAt_apply (Sum.inl j) z
  have hFc := hF.comp z hprojL
  refine hasFDerivAt_pi.mpr fun idx => ?_
  cases idx with
  | inl i =>
      refine (hasFDerivAt_apply (Sum.inl i) z).congr_fderiv ?_
      ext v
      simp [kickJac, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]
  | inr i =>
      have hFi : HasFDerivAt (fun w => F (fun j => w (Sum.inl j)) i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp
            ((matCLM A).comp (ContinuousLinearMap.pi fun j =>
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ⊕ Fin d => ℝ) (Sum.inl j)))) z :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).hasFDerivAt.comp z hFc
      refine ((hasFDerivAt_apply (Sum.inr i) z).add (hFi.const_mul τ)).congr_fderiv ?_
      ext v
      simp [matCLM, kickJac, dotProduct, Matrix.one_apply,
        Fintype.sum_sum_type, Finset.mul_sum, add_comm, mul_assoc]

/-- Exact Fréchet derivative of `driftStep`. -/
lemma hasFDerivAt_driftStep (d : ℕ) (τ : ℝ) (z : Fin d ⊕ Fin d → ℝ) :
    HasFDerivAt (driftStep τ) (matCLM (driftJac d τ)) z := by
  refine hasFDerivAt_pi.mpr fun idx => ?_
  cases idx with
  | inl i =>
      refine ((hasFDerivAt_apply (Sum.inl i) z).add
        ((hasFDerivAt_apply (Sum.inr i) z).const_mul τ)).congr_fderiv ?_
      ext v
      simp [driftJac, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]
  | inr i =>
      refine (hasFDerivAt_apply (Sum.inr i) z).congr_fderiv ?_
      ext v
      simp [driftJac, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]

/-- Exact harmonic oscillator Hamiltonian `½ (p² + ω² q²)`. -/
noncomputable def harmH (ω : ℝ) (z : ℝ × ℝ) : ℝ := (1 / 2 : ℝ) * (z.2 ^ 2 + ω ^ 2 * z.1 ^ 2)

/-- Exact leapfrog shadow / modified Hamiltonian `½ (p² + ω² (1 - h² ω² / 4) q²)`. -/
noncomputable def shadowHarmH (ω h : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z.2 ^ 2 + ω ^ 2 * (1 - h ^ 2 * ω ^ 2 / 4) * z.1 ^ 2)

/-- 1-step Störmer–Verlet / leapfrog map on the harmonic oscillator `q'' = -ω² q`. -/
noncomputable def leapfrogHarm (ω h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  let pHalf := z.2 - (h / 2) * ω ^ 2 * z.1
  let qNext := z.1 + h * pHalf
  let pNext := pHalf - (h / 2) * ω ^ 2 * qNext
  (qNext, pNext)

/-- 1-step explicit Euler map on the harmonic oscillator `q' = p, p' = -ω² q`. -/
noncomputable def eulerHarm (ω h : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + h * z.2, z.2 - h * ω ^ 2 * z.1)

/-- 2×2 matrix of explicit Euler on the harmonic oscillator. -/
def eulerHarmMat (ω h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, h], ![-h * ω ^ 2, 1]]

private lemma matCLM_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix γ β ℝ) (N : Matrix β α ℝ) :
    (matCLM M).comp (matCLM N) = matCLM (M * N) := by
  ext v i
  simp [Matrix.mulVec_mulVec]

/-- **Theorem 2 (`leapfrog_symplectic_vs_euler_blowup`)**:
1. Arbitrary-`d` kick-drift-kick Störmer–Verlet map `leapfrogStep h F`: exact Fréchet derivative
   `DF = kickJac (h/2) A₁ * driftJac d h * kickJac (h/2) A₀`, exact `det DF = 1`, exact
   symplecticity `DFᵀ J DF = J` (whenever `A₀, A₁` are symmetric, i.e., `F = -∇V`), `t`-step
   symplectic & volume closure, and exact momentum-flip time reversibility.
2. Harmonic oscillator (`ω > 0`) leapfrog shadow Hamiltonian `shadowHarmH ω h` preserved identically
   for ALL `t : ℕ` and ALL `h : ℝ`; uniform two-sided energy bound for ALL `|h| * ω < 2`;
   unbounded secular growth at `h * ω = 2`; exponential eigenvector blowup for ALL `|h| * ω > 2`.
3. Explicit Euler on the harmonic oscillator: `det = 1 + h² ω² > 1`, exact exponential energy blowup
   `H_t = (1 + h² ω²)^t H₀ → +∞` for ALL `h ≠ 0` and `(q₀, p₀) ≠ (0, 0)`. -/
theorem leapfrog_symplectic_vs_euler_blowup
    {d : ℕ} (h : ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (z : Fin d ⊕ Fin d → ℝ)
    (A₀ A₁ : Matrix (Fin d) (Fin d) ℝ)
    (hF₀ : HasFDerivAt F (matCLM A₀) (fun j => z (Sum.inl j)))
    (hF₁ : HasFDerivAt F (matCLM A₁)
      (fun j => driftStep h (kickStep (h / 2) F z) (Sum.inl j)))
    (hA₀ : A₀ᵀ = A₀) (hA₁ : A₁ᵀ = A₁) :
    let DF := kickJac (h / 2) A₁ * driftJac d h * kickJac (h / 2) A₀
    HasFDerivAt (leapfrogStep h F) (matCLM DF) z ∧
    IsSymplectic d DF ∧
    DF.det = 1 ∧
    (∀ t : ℕ, IsSymplectic d (DF ^ t) ∧ (DF ^ t).det = 1) ∧
    leapfrogStep (-h) F (leapfrogStep h F z) = z ∧
    flipP (leapfrogStep h F (flipP (leapfrogStep h F z))) = z ∧
    -- Harmonic oscillator comparison (arbitrary frequency ω > 0)
    (∀ (ω h' : ℝ) (z₀ : ℝ × ℝ), 0 < ω →
      (∀ t : ℕ, shadowHarmH ω h' ((leapfrogHarm ω h')^[t] z₀) = shadowHarmH ω h' z₀) ∧
      (|h'| * ω < 2 → ∀ t : ℕ,
        (1 - h' ^ 2 * ω ^ 2 / 4) * harmH ω z₀ ≤ harmH ω ((leapfrogHarm ω h')^[t] z₀) ∧
        harmH ω ((leapfrogHarm ω h')^[t] z₀) ≤ harmH ω z₀ / (1 - h' ^ 2 * ω ^ 2 / 4)) ∧
      (h' * ω = 2 → ∀ t : ℕ,
        ((leapfrogHarm ω h')^[t + 1] (1, ω)).1 = (-1 : ℝ) ^ t * (2 * (t : ℝ) + 1) ∧
        ((leapfrogHarm ω h')^[t + 1] (1, ω)).2 = (-1 : ℝ) ^ (t + 1) * ω) ∧
      (2 < |h'| * ω → ∃ v : ℝ × ℝ, 0 < harmH ω v ∧
        Tendsto (fun t : ℕ => harmH ω ((leapfrogHarm ω h')^[t] v)) atTop atTop) ∧
      (eulerHarmMat ω h').det = 1 + h' ^ 2 * ω ^ 2 ∧
      (∀ t : ℕ, harmH ω ((eulerHarm ω h')^[t] z₀) = (1 + h' ^ 2 * ω ^ 2) ^ t * harmH ω z₀) ∧
      (h' ≠ 0 → 0 < harmH ω z₀ →
        Tendsto (fun t : ℕ => harmH ω ((eulerHarm ω h')^[t] z₀)) atTop atTop)) := by
  have hdf : HasFDerivAt (leapfrogStep h F)
      (matCLM (kickJac (h / 2) A₁ * driftJac d h * kickJac (h / 2) A₀)) z := by
    have hk₀ := hasFDerivAt_kickStep (h / 2) F A₀ z hF₀
    have hd := hasFDerivAt_driftStep d h (kickStep (h / 2) F z)
    have hdk : HasFDerivAt (fun w => driftStep h (kickStep (h / 2) F w))
        (matCLM (driftJac d h * kickJac (h / 2) A₀)) z := by
      rw [← matCLM_comp]
      exact hd.comp z hk₀
    have hk₁ := hasFDerivAt_kickStep (h / 2) F A₁
      (driftStep h (kickStep (h / 2) F z)) hF₁
    have hall := hk₁.comp z hdk
    rw [matCLM_comp, ← Matrix.mul_assoc] at hall
    exact hall
  have hsymp : IsSymplectic d (kickJac (h / 2) A₁ * driftJac d h * kickJac (h / 2) A₀) :=
    isSymplectic_mul
      (isSymplectic_mul ((kickJac_isSymplectic_iff (h / 2) A₁).2 (Or.inr hA₁))
        (driftJac_isSymplectic d h))
      ((kickJac_isSymplectic_iff (h / 2) A₀).2 (Or.inr hA₀))
  have hdet : (kickJac (h / 2) A₁ * driftJac d h * kickJac (h / 2) A₀).det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, kickJac_det, driftJac_det, kickJac_det, mul_one, mul_one]
  let q₀ : Fin d → ℝ := fun j => z (Sum.inl j)
  let p₀ : Fin d → ℝ := fun j => z (Sum.inr j)
  let pH : Fin d → ℝ := fun j => p₀ j + h / 2 * F q₀ j
  let q₁ : Fin d → ℝ := fun j => q₀ j + h * pH j
  have hstep1 : leapfrogStep h F z = Sum.elim q₁ (fun j => pH j + h / 2 * F q₁ j) := rfl
  have hinv_h : leapfrogStep (-h) F (leapfrogStep h F z) = z := by
    have hk1 : kickStep (-h / 2) F (leapfrogStep h F z) = Sum.elim q₁ pH := by
      rw [hstep1]; ext idx; cases idx with
      | inl i => rfl
      | inr i =>
          simp only [kickStep, Sum.elim_inl, Sum.elim_inr]
          change pH i + h / 2 * F q₁ i + -h / 2 * F q₁ i = pH i
          ring
    have hd1 : driftStep (-h) (kickStep (-h / 2) F (leapfrogStep h F z)) =
        Sum.elim q₀ pH := by
      rw [hk1]; ext idx; cases idx with
      | inl i =>
          simp only [driftStep, Sum.elim_inl, Sum.elim_inr]
          change q₀ i + h * pH i + -h * pH i = q₀ i
          ring
      | inr i => rfl
    change kickStep (-h / 2) F (driftStep (-h) (kickStep (-h / 2) F (leapfrogStep h F z))) = z
    rw [hd1]
    ext idx; cases idx with
    | inl i => rfl
    | inr i =>
        simp only [kickStep, Sum.elim_inl, Sum.elim_inr]
        change p₀ i + h / 2 * F q₀ i + -h / 2 * F q₀ i = p₀ i
        ring
  have hrev : flipP (leapfrogStep h F (flipP (leapfrogStep h F z))) = z := by
    have hflip : flipP (leapfrogStep h F z) =
        Sum.elim q₁ (fun j => -(pH j + h / 2 * F q₁ j)) := by
      rw [hstep1]; ext idx; cases idx <;> rfl
    have hk1 : kickStep (h / 2) F (flipP (leapfrogStep h F z)) =
        Sum.elim q₁ (fun j => -pH j) := by
      rw [hflip]; ext idx; cases idx with
      | inl i => rfl
      | inr i =>
          simp only [kickStep, Sum.elim_inl, Sum.elim_inr]
          change -(pH i + h / 2 * F q₁ i) + h / 2 * F q₁ i = -pH i
          ring
    have hd1 : driftStep h (kickStep (h / 2) F (flipP (leapfrogStep h F z))) =
        Sum.elim q₀ (fun j => -pH j) := by
      rw [hk1]; ext idx; cases idx with
      | inl i =>
          simp only [driftStep, Sum.elim_inl, Sum.elim_inr]
          change q₀ i + h * pH i + h * (-pH i) = q₀ i
          ring
      | inr i => rfl
    change flipP (kickStep (h / 2) F
      (driftStep h (kickStep (h / 2) F (flipP (leapfrogStep h F z))))) = z
    rw [hd1]
    ext idx; cases idx with
    | inl i => rfl
    | inr i =>
        simp only [kickStep, flipP, Sum.elim_inl, Sum.elim_inr]
        change -(-(p₀ i + h / 2 * F q₀ i) + h / 2 * F q₀ i) = p₀ i
        ring
  refine ⟨hdf, hsymp, hdet, fun t => ⟨isSymplectic_pow hsymp t, by rw [Matrix.det_pow, hdet, one_pow]⟩,
    hinv_h, hrev, ?_⟩
  intro ω h' z₀ hω
  have hshadow_step : ∀ w : ℝ × ℝ, shadowHarmH ω h' (leapfrogHarm ω h' w) = shadowHarmH ω h' w := by
    intro ⟨q, p⟩; simp only [shadowHarmH, leapfrogHarm]; ring
  have hshadow_iter : ∀ t : ℕ, shadowHarmH ω h' ((leapfrogHarm ω h')^[t] z₀) = shadowHarmH ω h' z₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', hshadow_step, ih]
  have hstable : |h'| * ω < 2 → ∀ t : ℕ,
      (1 - h' ^ 2 * ω ^ 2 / 4) * harmH ω z₀ ≤ harmH ω ((leapfrogHarm ω h')^[t] z₀) ∧
      harmH ω ((leapfrogHarm ω h')^[t] z₀) ≤ harmH ω z₀ / (1 - h' ^ 2 * ω ^ 2 / 4) := by
    intro hlt t
    have hnn : 0 ≤ |h'| * ω := mul_nonneg (abs_nonneg h') hω.le
    have hsq : h' ^ 2 * ω ^ 2 < 4 := by
      have h1 : (|h'| * ω) ^ 2 < 4 := by nlinarith
      rw [mul_pow, sq_abs] at h1; exact h1
    set c : ℝ := 1 - h' ^ 2 * ω ^ 2 / 4
    have hc_pos : 0 < c := by change 0 < 1 - h' ^ 2 * ω ^ 2 / 4; linarith
    have hlow : ∀ w : ℝ × ℝ, c * harmH ω w ≤ shadowHarmH ω h' w := fun ⟨q, p⟩ => by
      simp only [harmH, shadowHarmH, c]
      nlinarith [mul_nonneg (sq_nonneg (h' * ω)) (sq_nonneg p)]
    have hhigh : ∀ w : ℝ × ℝ, shadowHarmH ω h' w ≤ harmH ω w := fun ⟨q, p⟩ => by
      simp only [harmH, shadowHarmH]
      nlinarith [mul_nonneg (sq_nonneg (h' * ω)) (sq_nonneg (ω * q))]
    have hinv := hshadow_iter t
    constructor
    · calc c * harmH ω z₀ ≤ shadowHarmH ω h' z₀ := hlow z₀
        _ = shadowHarmH ω h' ((leapfrogHarm ω h')^[t] z₀) := hinv.symm
        _ ≤ harmH ω ((leapfrogHarm ω h')^[t] z₀) := hhigh _
    · rw [le_div_iff₀ hc_pos]
      calc harmH ω ((leapfrogHarm ω h')^[t] z₀) * c
          = c * harmH ω ((leapfrogHarm ω h')^[t] z₀) := mul_comm _ _
        _ ≤ shadowHarmH ω h' ((leapfrogHarm ω h')^[t] z₀) := hlow _
        _ = shadowHarmH ω h' z₀ := hinv
        _ ≤ harmH ω z₀ := hhigh z₀
  have hcrit : h' * ω = 2 → ∀ t : ℕ,
      ((leapfrogHarm ω h')^[t + 1] (1, ω)).1 = (-1 : ℝ) ^ t * (2 * (t : ℝ) + 1) ∧
      ((leapfrogHarm ω h')^[t + 1] (1, ω)).2 = (-1 : ℝ) ^ (t + 1) * ω := by
    intro h2 t
    have hh' : h' = 2 / ω := by field_simp [hω.ne']; linarith
    induction t with
    | zero =>
        rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one]
        simp only [leapfrogHarm, hh', pow_zero, pow_one, Nat.cast_zero]
        constructor <;> (field_simp [hω.ne']; ring)
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        set wk := (leapfrogHarm ω h')^[k + 1] (1, ω)
        have hstep : leapfrogHarm ω h' wk = (-wk.1 + 2 * wk.2 / ω, -wk.2) := by
          simp only [leapfrogHarm, hh']
          exact Prod.ext (by field_simp [hω.ne']; ring) (by field_simp [hω.ne']; ring)
        rw [hstep, ih.1, ih.2]
        constructor
        · push_cast; rw [pow_succ]; field_simp [hω.ne']; ring
        · rw [pow_succ]; ring
  have hblow : 2 < |h'| * ω → ∃ v : ℝ × ℝ, 0 < harmH ω v ∧
      Tendsto (fun t : ℕ => harmH ω ((leapfrogHarm ω h')^[t] v)) atTop atTop := by
    intro hgt
    set s : ℝ := |h'| * ω with hs_def
    have hs2 : 2 < s := hgt
    have hdisc_pos : 0 < s ^ 2 - 4 := by nlinarith
    set rad : ℝ := Real.sqrt (s ^ 2 - 4)
    have hrad_pos : 0 < rad := Real.sqrt_pos.mpr hdisc_pos
    have hrad_sq : rad ^ 2 = s ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
    set μ : ℝ := (2 - s ^ 2 - s * rad) / 2 with hμ_def
    have hμ_lt : μ < -1 := by rw [hμ_def]; nlinarith
    have hμ_sq_gt : 1 < μ ^ 2 := by nlinarith
    have hh'_ne : h' ≠ 0 := by intro he; rw [hs_def, he, abs_zero, zero_mul] at hs2; linarith
    -- Exact division-free eigenvector valid for both positive and negative h'
    set v0 : ℝ × ℝ := (h', -(s * rad) / 2) with hv0_def
    have hv0_step : leapfrogHarm ω h' v0 = (μ * v0.1, μ * v0.2) := by
      have hsq : h' ^ 2 * ω ^ 2 = s ^ 2 := by rw [hs_def, mul_pow, sq_abs]
      have hq' : v0.1 + h' * (v0.2 - (h' / 2) * ω ^ 2 * v0.1) = μ * v0.1 := by
        rw [hv0_def, hμ_def]
        linear_combination -(h' / 2) * hsq
      have hp' : v0.2 - (h' / 2) * ω ^ 2 * v0.1 -
          (h' / 2) * ω ^ 2 * (v0.1 + h' * (v0.2 - (h' / 2) * ω ^ 2 * v0.1)) = μ * v0.2 := by
        rw [hq', hv0_def, hμ_def]
        linear_combination -((1 + (2 - s ^ 2 - s * rad) / 2) / 2) * hsq - (s ^ 2 / 4) * hrad_sq
      exact Prod.ext hq' hp'
    have hiter : ∀ t : ℕ, (leapfrogHarm ω h')^[t] v0 = (μ ^ t * v0.1, μ ^ t * v0.2) := by
      intro t
      induction t with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih]
          have hlin : ∀ c : ℝ, leapfrogHarm ω h' (c * v0.1, c * v0.2) =
              (c * (leapfrogHarm ω h' v0).1, c * (leapfrogHarm ω h' v0).2) := fun c =>
            Prod.ext (by simp only [leapfrogHarm]; ring) (by simp only [leapfrogHarm]; ring)
          rw [hlin, hv0_step]
          exact Prod.ext (by rw [pow_succ]; ring) (by rw [pow_succ]; ring)
    have hHv0 : 0 < harmH ω v0 := by
      simp only [harmH]
      have hqpos : 0 < ω ^ 2 * v0.1 ^ 2 := mul_pos (sq_pos_of_pos hω) (sq_pos_of_ne_zero hh'_ne)
      nlinarith [sq_nonneg v0.2]
    refine ⟨v0, hHv0, ?_⟩
    have hpow : ∀ t : ℕ, harmH ω ((leapfrogHarm ω h')^[t] v0) = (μ ^ 2) ^ t * harmH ω v0 := fun t => by
      rw [hiter t]; simp only [harmH]; ring
    simp_rw [hpow]
    exact (tendsto_pow_atTop_atTop_of_one_lt hμ_sq_gt).atTop_mul_const hHv0
  have heuler_det : (eulerHarmMat ω h').det = 1 + h' ^ 2 * ω ^ 2 := by
    simp [eulerHarmMat, Matrix.det_fin_two]; ring
  have heuler_step : ∀ w : ℝ × ℝ, harmH ω (eulerHarm ω h' w) = (1 + h' ^ 2 * ω ^ 2) * harmH ω w := by
    intro ⟨q, p⟩; simp only [harmH, eulerHarm]; ring
  have heuler_iter : ∀ t : ℕ, harmH ω ((eulerHarm ω h')^[t] z₀) =
      (1 + h' ^ 2 * ω ^ 2) ^ t * harmH ω z₀ := by
    intro t
    induction t with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', heuler_step, ih, pow_succ]; ring
  have heuler_top : h' ≠ 0 → 0 < harmH ω z₀ →
      Tendsto (fun t : ℕ => harmH ω ((eulerHarm ω h')^[t] z₀)) atTop atTop := fun hh' hH0 => by
    have hgt : 1 < 1 + h' ^ 2 * ω ^ 2 := by nlinarith [mul_pos (sq_pos_of_ne_zero hh') (sq_pos_of_pos hω)]
    simp_rw [heuler_iter]
    exact (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const hH0
  exact ⟨hshadow_iter, hstable, hcrit, hblow, heuler_det, heuler_iter, heuler_top⟩

/-! ### Section 3: Neural-ODE Continuous Adjoint, Discrete Backprop & RealNVP Flows -/

/-- RealNVP affine coupling layer `(x_A, x_B) ↦ (x_A, x_B ⊙ exp(s(x_A)) + t(x_A))`. -/
noncomputable def realNVP {d₁ d₂ : ℕ} (s t : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (x : Fin d₁ ⊕ Fin d₂ → ℝ) : Fin d₁ ⊕ Fin d₂ → ℝ :=
  Sum.elim (fun i => x (Sum.inl i))
    (fun j => x (Sum.inr j) * Real.exp (s (fun i => x (Sum.inl i)) j) +
      t (fun i => x (Sum.inl i)) j)

/-- Closed-form inverse of RealNVP `(y_A, y_B) ↦ (y_A, (y_B - t(y_A)) ⊙ exp(-s(y_A)))`. -/
noncomputable def realNVPInv {d₁ d₂ : ℕ} (s t : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (y : Fin d₁ ⊕ Fin d₂ → ℝ) : Fin d₁ ⊕ Fin d₂ → ℝ :=
  Sum.elim (fun i => y (Sum.inl i))
    (fun j => (y (Sum.inr j) - t (fun i => y (Sum.inl i)) j) *
      Real.exp (-s (fun i => y (Sum.inl i)) j))

/-- Block-lower-triangular Jacobian of RealNVP at `(x_A, x_B)`. -/
noncomputable def realNVPJac {d₁ d₂ : ℕ} (s : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x : Fin d₁ ⊕ Fin d₂ → ℝ) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  let xA := fun i => x (Sum.inl i)
  let C : Matrix (Fin d₂) (Fin d₁) ℝ :=
    Matrix.of fun j i => x (Sum.inr j) * Real.exp (s xA j) * Js j i + Jt j i
  Matrix.fromBlocks 1 0 C (Matrix.diagonal fun j => Real.exp (s xA j))

/-- Coordinate permutation matrix `P_σ` (used between alternating RealNVP coupling layers). -/
def permMat {ι : Type*} [DecidableEq ι] (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ).submatrix σ id

lemma abs_det_permMat {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    |(permMat σ).det| = 1 := by
  have hd : (permMat σ).det = (Equiv.Perm.sign σ : ℝ) := by
    simp [permMat, Matrix.det_permute]
  rw [hd]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma log_abs_det_permMat {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    Real.log |(permMat σ).det| = 0 := by
  rw [abs_det_permMat, Real.log_one]

lemma realNVPJac_det {d₁ d₂ : ℕ} (s : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x : Fin d₁ ⊕ Fin d₂ → ℝ) :
    (realNVPJac s Js Jt x).det = ∏ j : Fin d₂, Real.exp (s (fun i => x (Sum.inl i)) j) := by
  simp [realNVPJac, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal]

lemma realNVPJac_det_pos {d₁ d₂ : ℕ} (s : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x : Fin d₁ ⊕ Fin d₂ → ℝ) :
    0 < (realNVPJac s Js Jt x).det := by
  rw [realNVPJac_det]
  exact Finset.prod_pos fun j _ => Real.exp_pos _

lemma log_abs_det_realNVPJac {d₁ d₂ : ℕ} (s : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
    (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x : Fin d₁ ⊕ Fin d₂ → ℝ) :
    Real.log |(realNVPJac s Js Jt x).det| = ∑ j : Fin d₂, s (fun i => x (Sum.inl i)) j := by
  rw [abs_of_pos (realNVPJac_det_pos s Js Jt x), realNVPJac_det, ← Real.exp_sum, Real.log_exp]

/-- Exact discrete residual-Euler forward sensitivity recursion `δx_{k+1} = (I + h Jx_k) δx_k + h Jθ_k δθ`. -/
def resFwd {d p : ℕ} (h : ℝ) (Jx : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (Jθ : ℕ → Matrix (Fin d) (Fin p) ℝ) (δθ : Fin p → ℝ) : ℕ → Fin d → ℝ
  | 0 => 0
  | k + 1 => (1 + h • Jx k) *ᵥ resFwd h Jx Jθ δθ k + h • (Jθ k *ᵥ δθ)

/-- Exact discrete residual-Euler backward adjoint (backpropagation) `a_k = (I + h Jx_k)ᵀ a_{k+1}`
with terminal condition `a_k = gL` for `k ≥ K`. -/
def resAdj {d : ℕ} (h : ℝ) (Jx : ℕ → Matrix (Fin d) (Fin d) ℝ)
    (gL : Fin d → ℝ) (K k : ℕ) : Fin d → ℝ :=
  if _hk : k < K then
    (1 + h • Jx k)ᵀ *ᵥ resAdj h Jx gL K (k + 1)
  else gL
termination_by K - k

/-- **Theorem 3 (`continuous_adjoint_and_realnvp_flows`)**:
1. **Neural-ODE continuous adjoint sensitivity identity** (sign-audited!): along `δx' = J_x δx + J_θ δθ`
   (`δx(0) = 0`) and `a' = -J_xᵀ a` (`a(T) = gL`), prove the exact forward-time derivative
   `d/dt ⟨a(t), δx(t)⟩ = +⟨a(t), J_θ(t) δθ⟩` (note: backward time `s = T - t` carries `-`, matching
   Chen et al. `dL/dθ = -∫_T^0 aᵀ ∂_θ f dt = +∫_0^T aᵀ ∂_θ f dt`!), plus the exact FTC integrated
   sensitivity formula `gL ⬝ᵥ δx(T) = (∫_0^T J_θ(t)ᵀ a(t) dt) ⬝ᵥ δθ`.
2. **Exact `K`-step discrete residual-Euler backpropagation equivalence**: for ALL `K, h, Jx, Jθ, gL, δθ`,
   `gL ⬝ᵥ δx_K = (∑_{k<K} h Jθ_kᵀ a_{k+1}) ⬝ᵥ δθ` (where `a` is the exact backward pass).
3. **RealNVP affine coupling layer**: closed-form two-sided inverse (zero invertibility needed on
   `s, t`), exact block-lower-triangular `HasFDerivAt` Jacobian, `det J = ∏ exp(s_j(x_A)) > 0`,
   `log |det J| = ∑ s_j(x_A)`, NICE (`s ≡ 0`) exact volume preservation `det = 1, log |det| = 0`,
   and multi-layer composition with coordinate permutations `Equiv.Perm` giving the exact
   change-of-variables log-density identity `log p_X(x) = log p_Z(z) + ∑_k ∑_j s_k(x_{k,A})_j`! -/
theorem continuous_adjoint_and_realnvp_flows
    {d p : ℕ} (T : ℝ)
    (Jx : ℝ → Matrix (Fin d) (Fin d) ℝ) (Jθ : ℝ → Matrix (Fin d) (Fin p) ℝ)
    (δx a : ℝ → Fin d → ℝ) (gL : Fin d → ℝ) (δθ : Fin p → ℝ)
    (hδx0 : δx 0 = 0) (haT : a T = gL)
    (hδx : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun r => δx r i) ((Jx t *ᵥ δx t + Jθ t *ᵥ δθ) i) t)
    (ha : ∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ i,
      HasDerivAt (fun r => a r i) ((-(Jx t)ᵀ *ᵥ a t) i) t)
    (hint : IntervalIntegrable (fun t => dotProduct (a t) (Jθ t *ᵥ δθ))
      MeasureTheory.volume 0 T) :
    -- (1) Continuous Neural-ODE adjoint identity (exact sign + forward, - backward!)
    (∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r => dotProduct (a r) (δx r)) (dotProduct (a t) (Jθ t *ᵥ δθ)) t) ∧
    dotProduct gL (δx T) = ∫ t in (0 : ℝ)..T, dotProduct (a t) (Jθ t *ᵥ δθ) ∧
    dotProduct gL (δx T) = -∫ t in T..(0 : ℝ), dotProduct (a t) (Jθ t *ᵥ δθ) ∧
    -- (2) Exact K-step residual-Euler backpropagation equivalence
    (∀ (K : ℕ) (h : ℝ) (JxD : ℕ → Matrix (Fin d) (Fin d) ℝ)
       (JθD : ℕ → Matrix (Fin d) (Fin p) ℝ),
      dotProduct gL (resFwd h JxD JθD δθ K) =
      dotProduct (∑ k ∈ Finset.range K, h • ((JθD k)ᵀ *ᵥ resAdj h JxD gL K (k + 1))) δθ) ∧
    -- (3) RealNVP exact bijection, Jacobian, log-density & NICE volume preservation
    (∀ {d₁ d₂ : ℕ} (s t : (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
       (Js Jt : Matrix (Fin d₂) (Fin d₁) ℝ) (x y : Fin d₁ ⊕ Fin d₂ → ℝ),
      realNVPInv s t (realNVP s t x) = x ∧
      realNVP s t (realNVPInv s t y) = y ∧
      (HasFDerivAt s (matCLM Js) (fun i => x (Sum.inl i)) →
       HasFDerivAt t (matCLM Jt) (fun i => x (Sum.inl i)) →
       HasFDerivAt (realNVP s t) (matCLM (realNVPJac s Js Jt x)) x ∧
       (realNVPJac s Js Jt x).det = ∏ j : Fin d₂, Real.exp (s (fun i => x (Sum.inl i)) j) ∧
       0 < (realNVPJac s Js Jt x).det ∧
       Real.log |(realNVPJac s Js Jt x).det| = ∑ j : Fin d₂, s (fun i => x (Sum.inl i)) j) ∧
      (realNVPJac (fun _ : Fin d₁ → ℝ => (0 : Fin d₂ → ℝ)) 0 Jt x).det = 1 ∧
      Real.log |(realNVPJac (fun _ : Fin d₁ → ℝ => (0 : Fin d₂ → ℝ)) 0 Jt x).det| = 0) ∧
    -- (4) Multi-layer RealNVP + permutation composition exact log-density change of variables
    (∀ {d₁ d₂ : ℕ} (L : ℕ)
       (sLayers : Fin L → (Fin d₁ → ℝ) → (Fin d₂ → ℝ))
       (JsLayers JtLayers : Fin L → Matrix (Fin d₂) (Fin d₁) ℝ)
       (σLayers : Fin L → Equiv.Perm (Fin d₁ ⊕ Fin d₂))
       (xs : Fin L → Fin d₁ ⊕ Fin d₂ → ℝ)
       (pZ : ℝ), 0 < pZ →
      let Jtot := (List.finRange L).foldl
        (fun acc k => permMat (σLayers k) * realNVPJac (sLayers k) (JsLayers k) (JtLayers k) (xs k) * acc) 1
      Real.log (pZ * |Jtot.det|) =
      Real.log pZ + ∑ k : Fin L, ∑ j : Fin d₂, sLayers k (fun i => xs k (Sum.inl i)) j) := by
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun r => dotProduct (a r) (δx r)) (dotProduct (a t) (Jθ t *ᵥ δθ)) t := fun t ht => by
    have hd := hasDerivAt_dotProduct (ha t ht) (hδx t ht)
    refine hd.congr_deriv ?_
    have hc : dotProduct (-(Jx t)ᵀ *ᵥ a t) (δx t) = -dotProduct (a t) (Jx t *ᵥ δx t) := by
      rw [Matrix.neg_mulVec, neg_dotProduct, ← dotProduct_mulVec_eq]
    rw [hc, dotProduct_add]
    ring
  have hftc : dotProduct gL (δx T) = ∫ t in (0 : ℝ)..T, dotProduct (a t) (Jθ t *ᵥ δθ) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hpt hint
    simpa [haT, hδx0] using h.symm
  have hftc_rev : dotProduct gL (δx T) = -∫ t in T..(0 : ℝ), dotProduct (a t) (Jθ t *ᵥ δθ) := by
    rw [intervalIntegral.integral_symm, neg_neg, hftc]
  have hdisc : ∀ (K : ℕ) (h : ℝ) (JxD : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (JθD : ℕ → Matrix (Fin d) (Fin p) ℝ),
      dotProduct gL (resFwd h JxD JθD δθ K) =
      dotProduct (∑ k ∈ Finset.range K, h • ((JθD k)ᵀ *ᵥ resAdj h JxD gL K (k + 1))) δθ := by
    intro K h JxD JθD
    have htel : ∀ m : ℕ, m ≤ K →
        dotProduct (resAdj h JxD gL K m) (resFwd h JxD JθD δθ m) =
        ∑ k ∈ Finset.range m, dotProduct (h • ((JθD k)ᵀ *ᵥ resAdj h JxD gL K (k + 1))) δθ := by
      intro m
      induction m with
      | zero => intro _; simp [resFwd]
      | succ k ih =>
          intro hk
          have hk_lt : k < K := Nat.lt_of_succ_le hk
          have hadj_step : resAdj h JxD gL K k =
              (1 + h • JxD k)ᵀ *ᵥ resAdj h JxD gL K (k + 1) := by
            rw [resAdj, dif_pos hk_lt]
          rw [Finset.sum_range_succ, ← ih hk_lt.le, resFwd, dotProduct_add,
            dotProduct_mulVec_eq, ← hadj_step, dotProduct_smul, smul_dotProduct,
            dotProduct_mulVec_eq]
    have hfin := htel K le_rfl
    have haK : resAdj h JxD gL K K = gL := by rw [resAdj, dif_neg (lt_irrefl K)]
    rw [haK] at hfin
    rw [hfin, sum_dotProduct]
  refine ⟨hpt, hftc, hftc_rev, hdisc, ?_, ?_⟩
  · -- Part 3: RealNVP
    intro d₁ d₂ s t Js Jt x y
    have hinv1 : realNVPInv s t (realNVP s t x) = x := by
      ext idx
      cases idx with
      | inl i => simp [realNVPInv, realNVP]
      | inr j =>
          simp only [realNVPInv, realNVP, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right]
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hinv2 : realNVP s t (realNVPInv s t y) = y := by
      ext idx
      cases idx with
      | inl i => simp [realNVPInv, realNVP]
      | inr j =>
          simp only [realNVPInv, realNVP, Sum.elim_inl, Sum.elim_inr]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, sub_add_cancel]
    have hjac : HasFDerivAt s (matCLM Js) (fun i => x (Sum.inl i)) →
        HasFDerivAt t (matCLM Jt) (fun i => x (Sum.inl i)) →
        HasFDerivAt (realNVP s t) (matCLM (realNVPJac s Js Jt x)) x ∧
        (realNVPJac s Js Jt x).det = ∏ j : Fin d₂, Real.exp (s (fun i => x (Sum.inl i)) j) ∧
        0 < (realNVPJac s Js Jt x).det ∧
        Real.log |(realNVPJac s Js Jt x).det| = ∑ j : Fin d₂, s (fun i => x (Sum.inl i)) j := by
      intro hs ht
      have hprojL : HasFDerivAt (fun w : Fin d₁ ⊕ Fin d₂ → ℝ => fun i : Fin d₁ => w (Sum.inl i))
          (ContinuousLinearMap.pi fun i =>
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₁ ⊕ Fin d₂ => ℝ) (Sum.inl i)) x :=
        hasFDerivAt_pi.mpr fun i => hasFDerivAt_apply (Sum.inl i) x
      have hsc := hs.comp x hprojL
      have htc := ht.comp x hprojL
      have hfd : HasFDerivAt (realNVP s t) (matCLM (realNVPJac s Js Jt x)) x := by
        refine hasFDerivAt_pi.mpr fun idx => ?_
        cases idx with
        | inl i =>
            refine (hasFDerivAt_apply (Sum.inl i) x).congr_fderiv ?_
            ext v
            simp [realNVPJac, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]
        | inr j =>
            have hsj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₂ => ℝ) j).hasFDerivAt.comp x hsc
            have htj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d₂ => ℝ) j).hasFDerivAt.comp x htc
            have hexp := hsj.exp
            have hmul := (hasFDerivAt_apply (Sum.inr j) x).mul hexp
            refine (hmul.add htj).congr_fderiv ?_
            ext v
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
              ContinuousLinearMap.pi_apply, Function.comp_apply, matCLM_apply, Matrix.mulVec,
              dotProduct, realNVPJac, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              Matrix.of_apply, Matrix.diagonal_apply, Fintype.sum_sum_type, ite_mul, zero_mul,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul,
              Finset.mul_sum, Finset.sum_add_distrib, add_mul, dotCLM_apply]
            have hsum_eq : ∑ i : Fin d₁,
                x (Sum.inr j) * (Real.exp (s (fun k => x (Sum.inl k)) j) * (Js j i * v (Sum.inl i))) =
                ∑ i : Fin d₁,
                x (Sum.inr j) * Real.exp (s (fun k => x (Sum.inl k)) j) * Js j i * v (Sum.inl i) :=
              Finset.sum_congr rfl fun i _ => by ring
            rw [hsum_eq]
            ring
      exact ⟨hfd, realNVPJac_det s Js Jt x, realNVPJac_det_pos s Js Jt x,
        log_abs_det_realNVPJac s Js Jt x⟩
    refine ⟨hinv1, hinv2, hjac, ?_, ?_⟩
    · simp [realNVPJac_det]
    · rw [log_abs_det_realNVPJac]; simp
  · -- Part 4: Multi-layer composition with permutations
    intro d₁ d₂ L sLayers JsLayers JtLayers σLayers xs pZ hpZ
    let stepLog : Fin L → ℝ := fun k => ∑ j : Fin d₂, sLayers k (fun i => xs k (Sum.inl i)) j
    have hfold : ∀ (ls : List (Fin L)) (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ),
        0 < |M.det| →
        |(ls.foldl (fun acc k => permMat (σLayers k) *
            realNVPJac (sLayers k) (JsLayers k) (JtLayers k) (xs k) * acc) M).det| =
        |M.det| * (ls.map (fun k => Real.exp (stepLog k))).prod := by
      intro ls
      induction ls with
      | nil => intro M _; simp
      | cons k ks ih =>
          intro M hM
          simp only [List.foldl_cons, List.map_cons, List.prod_cons]
          have hstep_det : |(permMat (σLayers k) *
              realNVPJac (sLayers k) (JsLayers k) (JtLayers k) (xs k) * M).det| =
              |M.det| * Real.exp (stepLog k) := by
            rw [Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul, abs_det_permMat, one_mul,
              abs_of_pos (realNVPJac_det_pos _ _ _ _), realNVPJac_det, ← Real.exp_sum]
            ring
          have hstep_pos : 0 < |(permMat (σLayers k) *
              realNVPJac (sLayers k) (JsLayers k) (JtLayers k) (xs k) * M).det| := by
            rw [hstep_det]; exact mul_pos hM (Real.exp_pos _)
          rw [ih _ hstep_pos, hstep_det]
          ring
    have hdet_eq := hfold (List.finRange L) 1 (by simp)
    simp only [Matrix.det_one, abs_one, one_mul] at hdet_eq
    have hprod_exp : ((List.finRange L).map (fun k => Real.exp (stepLog k))).prod =
        Real.exp (∑ k : Fin L, stepLog k) := by
      have : ∀ (ls : List (Fin L)),
          (ls.map (fun k => Real.exp (stepLog k))).prod = Real.exp (ls.map stepLog).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons a as ih => simp [Real.exp_add, ih]
      rw [this, ← Fin.sum_univ_def]
    dsimp only
    rw [hdet_eq, hprod_exp, Real.log_mul hpZ.ne' (Real.exp_pos _).ne', Real.log_exp]

/-! ### Section 4: Concrete Witnesses -/

/-- **Theorem 4 (`symplectic_realnvp_a50_witness`)**:
1. Harmonic oscillator `ω = 1, h = 1` from `(1, 0)`: leapfrog shadow invariant `= 3/8` and
   `H_t ∈ [3/8, 2/3]` for ALL `t : ℕ`, vs. explicit Euler exact doubling `2^t / 2` reaching
   `512 > 2/3` at `t = 10`.
2. 2-step Neural-ODE residual Euler adjoint exactness (`5/4 = 5/4`) with non-commuting matrices.
3. 4D RealNVP (`d₁ = d₂ = 2`): exact round-trip, `det J = exp(-1)`, `log |det J| = -1`, and NICE
   `det J = 1`.
4. Exact 2-body 2D circular orbit witnessing simultaneous conservation of `H = 2`, `P = 0`, and
   nonzero angular momentum `L_{01} = 2`! -/
theorem symplectic_realnvp_a50_witness :
    -- (1) Harmonic oscillator leapfrog vs explicit Euler at ω = 1, h = 1
    ((∀ t : ℕ, shadowHarmH 1 1 ((leapfrogHarm 1 1)^[t] (1, 0)) = 3 / 8 ∧
      (3 / 8 : ℝ) ≤ harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ∧
      harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ≤ 2 / 3) ∧
     (∀ t : ℕ, harmH 1 ((eulerHarm 1 1)^[t] (1, 0)) = (2 : ℝ) ^ t / 2) ∧
     harmH 1 ((eulerHarm 1 1)^[10] (1, 0)) = 512) ∧
    -- (2) 2-step residual Euler adjoint exactness (5/4 = 5/4)
    (let JxD : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
       fun k => if k = 0 then ![![0, 1], ![-1, 0]] else ![![1, 0], ![0, 2]]
     let JθD : ℕ → Matrix (Fin 2) (Fin 1) ℝ :=
       fun k => if k = 0 then ![![1], ![0]] else ![![0], ![1]]
     let gL : Fin 2 → ℝ := ![1, 1]
     let δθ : Fin 1 → ℝ := ![1]
     dotProduct gL (resFwd (1 / 2) JxD JθD δθ 2) = 5 / 4 ∧
     dotProduct (∑ k ∈ Finset.range 2, (1 / 2 : ℝ) • ((JθD k)ᵀ *ᵥ resAdj (1 / 2) JxD gL 2 (k + 1))) δθ = 5 / 4) ∧
    -- (3) 4D RealNVP round-trip, det = exp(-1), log|det| = -1, and NICE det = 1
    (let s : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 0, -u 1]
     let t : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun u => ![u 0 + 1, u 1 ^ 2]
     let x : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim ![1, 2] ![3, 4]
     realNVPInv s t (realNVP s t x) = x ∧
     (realNVPJac s ![![1, 0], ![0, -1]] ![![1, 0], ![0, 4]] x).det = Real.exp (-1) ∧
     Real.log |(realNVPJac s ![![1, 0], ![0, -1]] ![![1, 0], ![0, 4]] x).det| = -1 ∧
     (realNVPJac (fun _ : Fin 2 → ℝ => (0 : Fin 2 → ℝ)) 0 0 x).det = 1) ∧
    -- (4) 2-body 2D circular orbit: H = 2, P = 0, L_{01} = 2 for ALL τ ∈ ℝ!
    (let m : Fin 2 → ℝ := fun _ => 1
     let φ : Fin 2 → Fin 2 → ℝ → ℝ := fun i j r => if i = j then 0 else r / 4
     let φ' : Fin 2 → Fin 2 → ℝ → ℝ := fun i j _ => if i = j then 0 else 1 / 4
     let q : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i =>
       if i = 0 then ![Real.cos τ, Real.sin τ] else ![-Real.cos τ, -Real.sin τ]
     let p : ℝ → Fin 2 → Fin 2 → ℝ := fun τ i =>
       if i = 0 then ![-Real.sin τ, Real.cos τ] else ![Real.sin τ, -Real.cos τ]
     ∀ τ : ℝ,
       (∀ i α, HasDerivAt (fun r => q r i α) (p τ i α / m i) τ) ∧
       (∀ i α, HasDerivAt (fun r => p r i α) (nBodyForce φ' (q τ) i α) τ) ∧
       nBodyEnergy m φ (q τ) (p τ) = 2 ∧
       (∀ α, nBodyLinMom (p τ) α = 0) ∧
       nBodyAngMom (q τ) (p τ) 0 1 = 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Harmonic oscillator
    have hsh : ∀ t : ℕ, shadowHarmH 1 1 ((leapfrogHarm 1 1)^[t] (1, 0)) = 3 / 8 := by
      have hstep : ∀ w : ℝ × ℝ, shadowHarmH 1 1 (leapfrogHarm 1 1 w) = shadowHarmH 1 1 w := by
        intro ⟨q, p⟩; simp only [shadowHarmH, leapfrogHarm]; ring
      intro t
      induction t with
      | zero => norm_num [shadowHarmH]
      | succ k ih => rw [Function.iterate_succ_apply', hstep, ih]
    have hlf : ∀ t : ℕ, shadowHarmH 1 1 ((leapfrogHarm 1 1)^[t] (1, 0)) = 3 / 8 ∧
        (3 / 8 : ℝ) ≤ harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ∧
        harmH 1 ((leapfrogHarm 1 1)^[t] (1, 0)) ≤ 2 / 3 := fun t => by
      have hs := hsh t
      set w := (leapfrogHarm 1 1)^[t] (1, 0)
      have h1 : (3 / 8 : ℝ) ≤ harmH 1 w := by
        rw [← hs]; simp only [shadowHarmH, harmH]; nlinarith [sq_nonneg w.1]
      have h2 : harmH 1 w ≤ 2 / 3 := by
        have hlo : (3 / 4 : ℝ) * harmH 1 w ≤ shadowHarmH 1 1 w := by
          simp only [shadowHarmH, harmH]; nlinarith [sq_nonneg w.2, sq_nonneg w.1]
        linarith
      exact ⟨hs, h1, h2⟩
    have heu : ∀ t : ℕ, harmH 1 ((eulerHarm 1 1)^[t] (1, 0)) = (2 : ℝ) ^ t / 2 := by
      have hstep : ∀ w : ℝ × ℝ, harmH 1 (eulerHarm 1 1 w) = 2 * harmH 1 w := by
        intro ⟨q, p⟩; simp only [harmH, eulerHarm]; ring
      intro t
      induction t with
      | zero => norm_num [harmH]
      | succ k ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ]; ring
    exact ⟨hlf, heu, by rw [heu 10]; norm_num⟩
  · -- (2) 2-step residual Euler adjoint
    intro JxD JθD gL δθ
    constructor
    · simp [resFwd, JxD, JθD, gL, δθ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; norm_num
    · have ha2 : resAdj (1 / 2) JxD gL 2 2 = gL := by rw [resAdj, dif_neg (by omega)]
      have ha1 : resAdj (1 / 2) JxD gL 2 1 = (1 + (1 / 2 : ℝ) • JxD 1)ᵀ *ᵥ gL := by
        rw [resAdj, dif_pos (by omega), ha2]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [ha1, ha2]
      simp [JxD, JθD, gL, δθ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply]
      norm_num
  · -- (3) 4D RealNVP
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext idx
      cases idx with
      | inl i => fin_cases i <;> simp [realNVPInv, realNVP]
      | inr j =>
          fin_cases j <;> simp only [realNVPInv, realNVP, Sum.elim_inl, Sum.elim_inr,
            add_sub_cancel_right]
          · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          · rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · rw [realNVPJac_det]; simp [Fin.prod_univ_two, ← Real.exp_add]; norm_num
    · rw [log_abs_det_realNVPJac]; simp [Fin.sum_univ_two]; norm_num
    · rw [realNVPJac_det]; simp
  · -- (4) 2-body 2D circular orbit
    intro m φ φ' q p τ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i α
      fin_cases i <;> fin_cases α
      · simpa [q, p, m] using Real.hasDerivAt_cos τ
      · simpa [q, p, m] using Real.hasDerivAt_sin τ
      · simpa [q, p, m] using (Real.hasDerivAt_cos τ).neg
      · simpa [q, p, m] using (Real.hasDerivAt_sin τ).neg
    · intro i α
      fin_cases i <;> fin_cases α
      · refine (Real.hasDerivAt_sin τ).neg.congr_deriv ?_
        norm_num [nBodyForce, φ', q, Fin.sum_univ_two]; ring
      · refine (Real.hasDerivAt_cos τ).congr_deriv ?_
        norm_num [nBodyForce, φ', q, Fin.sum_univ_two]; ring
      · refine (Real.hasDerivAt_sin τ).congr_deriv ?_
        norm_num [nBodyForce, φ', q, Fin.sum_univ_two]; ring
      · refine (Real.hasDerivAt_cos τ).neg.congr_deriv ?_
        norm_num [nBodyForce, φ', q, Fin.sum_univ_two]; ring
    · have hsc : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
      norm_num [nBodyEnergy, m, φ, q, p, Fin.sum_univ_two]
      nlinarith [hsc]
    · intro α
      fin_cases α <;> norm_num [nBodyLinMom, p, Fin.sum_univ_two]
    · have hsc : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
      norm_num [nBodyAngMom, q, p, Fin.sum_univ_two]
      nlinarith [hsc]

end TheoryLab.NNSubRiemannian.A50
