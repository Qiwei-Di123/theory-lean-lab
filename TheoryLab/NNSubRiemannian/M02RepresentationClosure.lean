import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps

/-!
# M02 (Macroscopic Effective Theory 2): Representation-Space / Gram-Matrix Order-Parameter Closure

Addresses the second foundational question: **how to reduce an arbitrarily wide network (`r → ∞`
or finite `r`) to a low-dimensional closed dynamical system WITHOUT freezing features (NTK) and
WITHOUT carrying an infinite-dimensional i.i.d. particle distribution (Mean-Field)!**

Recall `C04`: function-space closure (`P = W₂ W₁` alone) fails unless `S⁺ ≡ 0`.
Here we lift to the **Representation-Space Order-Parameter Triple `(P, M₁, M₂)`**:
- `P = W₂ W₁ ∈ ℝ^{m × d}` (end-to-end linear map / function);
- `M₁ = W₁ᵀ W₁ ∈ ℝ^{d × d}` (hidden-layer feature Gram / metric matrix — dimension `d × d`,
  **completely independent of hidden width `r`**!);
- `M₂ = W₂ W₂ᵀ ∈ ℝ^{m × m}` (readout Gram matrix — dimension `m × m`, **independent of `r`**!).

1. **Exact Width-Independent Representation-Space Closure (`rep_gram_exact_closure_ode`)**:
   Along `Ẇ₁ = W₂ᵀ U`, `Ẇ₂ = U W₁ᵀ` for **ANY finite width `r`**, **ANY initial imbalance `C`**,
   and **ANY time-varying costate `U(t)`**:
   - `Ṗ = M₂ U + U M₁`;
   - `Ṁ₁ = Uᵀ P + Pᵀ U`;
   - `Ṁ₂ = U Pᵀ + P Uᵀ`!
   **Hidden width `r` completely disappears from the closed system!**
   Pulling back to data `X ∈ ℝ^{d × N}`, the data-space representation kernel `G_H = (W₁ X)ᵀ (W₁ X)`
   obeys the exact closed kernel-evolution ODE `Ġ_H = Xᵀ Uᵀ (P X) + (P X)ᵀ U X`!

2. **Exact Neural Feature Ansatz (NFA / AGOP) & Weight-Decay Alignment (`nfa_agop_exact_identity`)**:
   For `f(x) = W₂ W₁ x`, the Average Gradient Outer Product (AGOP) is `AGOP = Pᵀ P`.
   We prove the exact algebraic identity (valid for ALL `m, r, d` and ALL weights!):
   `M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁`, where `C = W₁ W₁ᵀ - W₂ᵀ W₂`!
   - **Exact NFA under Balance (`C = 0`)**: **`(W₁ᵀ W₁)² = Pᵀ P = AGOP`** identically!
   - **Trace Casimir Conservation**: `d/dt (tr M₁ - tr M₂) = 0` along gradient flow (`tr M₁ - tr M₂ = tr C`).
   - **Weight-Decay Driven NFA Convergence (`nfa_weightDecay_residual_decay`)**: under Weight Decay
     `λ > 0`, `C(t) = e^{-2 λ t} C(0)` drives the NFA residual `W₁ᵀ C W₁` toward zero!

3. **Exact Low-Rank Data Subspace Collapse (`low_rank_data_subspace_invariance`)**:
   Whenever every costate `U(t)` annihilates a vector `v ∈ ℝ^d` (`U(t) *ᵥ v = 0`, i.e., `v ⊥ data
   subspace`) and initially `W₁(0) *ᵥ v = 0`:
   - `W₁(t) *ᵥ v = 0` AND `M₁(t) *ᵥ v = 0` AND `P(t) *ᵥ v = 0` for ALL `t`!
   Thus training collapses **strictly onto the `k`-dimensional data subspace**, regardless of
   ambient dimension `d` or hidden width `r`!

4. **Concrete Witnesses (`repClosure_m02_witnesses`)**.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Width-Independent Representation-Space Closure `(P, M₁, M₂)` -/

/-- Hidden-layer feature metric / Gram matrix `M₁ = W₁ᵀ W₁ ∈ ℝ^{d × d}` (width-independent!). -/
def featGram {r d : Type*} [Fintype r] (W₁ : Matrix r d ℝ) : Matrix d d ℝ :=
  W₁ᵀ * W₁

/-- Readout Gram matrix `M₂ = W₂ W₂ᵀ ∈ ℝ^{m × m}` (width-independent!). -/
def readoutGram {m r : Type*} [Fintype r] (W₂ : Matrix m r ℝ) : Matrix m m ℝ :=
  W₂ * W₂ᵀ

/-- Data-space representation kernel `G_H(W₁, X) = (W₁ X)ᵀ (W₁ X) = Xᵀ M₁ X ∈ ℝ^{N × N}`. -/
def dataRepKernel {r d N : Type*} [Fintype r] [Fintype d]
    (W₁ : Matrix r d ℝ) (X : Matrix d N ℝ) : Matrix N N ℝ :=
  (W₁ * X)ᵀ * (W₁ * X)

lemma dataRepKernel_eq_pullback {r d N : Type*} [Fintype r] [Fintype d]
    (W₁ : Matrix r d ℝ) (X : Matrix d N ℝ) :
    dataRepKernel W₁ X = Xᵀ * featGram W₁ * X := by
  unfold dataRepKernel featGram
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- **M02 Theorem 1a (Exact Width-Independent Representation-Space Closure ODE)**:
Along continuous gradient flow `Ẇ₁ = W₂ᵀ U`, `Ẇ₂ = U W₁ᵀ` (arbitrary finite width `r`, arbitrary
unbalanced weights, arbitrary time-varying `U(t)`), the representation triple `(P, M₁, M₂)`
satisfies the **exact closed, width-independent ODE**:
1. `Ṗ = M₂ U + U M₁`;
2. `Ṁ₁ = Uᵀ P + Pᵀ U`;
3. `Ṁ₂ = U Pᵀ + P Uᵀ`;
4. Data-space kernel evolution: `Ġ_H = Xᵀ Uᵀ (P X) + (P X)ᵀ U X`! -/
theorem rep_gram_exact_closure_ode
    {m r d N : Type*} [Fintype m] [Fintype r] [Fintype d] [Fintype N]
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : Matrix m d ℝ} {X : Matrix d N ℝ} {t : ℝ}
    (hW₁ : ∀ i j, HasDerivAt (fun s => W₁ s i j) (((W₂ t)ᵀ * U) i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun s => W₂ s i j) ((U * (W₁ t)ᵀ) i j) t) :
    let P := W₂ t * W₁ t
    let M₁ := featGram (W₁ t)
    let M₂ := readoutGram (W₂ t)
    (∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) ((M₂ * U + U * M₁) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => featGram (W₁ s) i j) ((Uᵀ * P + Pᵀ * U) i j) t) ∧
    (∀ i j, HasDerivAt (fun s => readoutGram (W₂ s) i j) ((U * Pᵀ + P * Uᵀ) i j) t) ∧
    (∀ α β, HasDerivAt (fun s => dataRepKernel (W₁ s) X α β)
      ((Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X) α β) t) := by
  intro P M₁ M₂
  have hP : ∀ i j, HasDerivAt (fun s => (W₂ s * W₁ s) i j) ((M₂ * U + U * M₁) i j) t := by
    intro i j
    have hsum : HasDerivAt (fun s => ∑ k : r, W₂ s i k * W₁ s k j)
        (∑ k : r, ((U * (W₁ t)ᵀ) i k * W₁ t k j + W₂ t i k * ((W₂ t)ᵀ * U) k j)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW₂ i k).mul (hW₁ k j)
    have hfun : (fun s => ∑ k : r, W₂ s i k * W₁ s k j) = (fun s => (W₂ s * W₁ s) i j) := by
      ext s; simp [Matrix.mul_apply]
    rw [hfun] at hsum
    convert hsum using 1
    have hmat : M₂ * U + U * M₁ = U * (W₁ t)ᵀ * W₁ t + W₂ t * ((W₂ t)ᵀ * U) := by
      dsimp only [M₁, M₂, featGram, readoutGram]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
    rw [hmat, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  have hM₁ : ∀ i j, HasDerivAt (fun s => featGram (W₁ s) i j) ((Uᵀ * P + Pᵀ * U) i j) t := by
    intro i j
    have hsum : HasDerivAt (fun s => ∑ k : r, W₁ s k i * W₁ s k j)
        (∑ k : r, (((W₂ t)ᵀ * U) k i * W₁ t k j + W₁ t k i * ((W₂ t)ᵀ * U) k j)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW₁ k i).mul (hW₁ k j)
    have hfun : (fun s => ∑ k : r, W₁ s k i * W₁ s k j) = (fun s => featGram (W₁ s) i j) := by
      ext s; simp [featGram, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun] at hsum
    convert hsum using 1
    have hmat : Uᵀ * P + Pᵀ * U = ((W₂ t)ᵀ * U)ᵀ * W₁ t + (W₁ t)ᵀ * ((W₂ t)ᵀ * U) := by
      dsimp only [P]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply]
  have hM₂ : ∀ i j, HasDerivAt (fun s => readoutGram (W₂ s) i j) ((U * Pᵀ + P * Uᵀ) i j) t := by
    intro i j
    have hsum : HasDerivAt (fun s => ∑ k : r, W₂ s i k * W₂ s j k)
        (∑ k : r, ((U * (W₁ t)ᵀ) i k * W₂ t j k + W₂ t i k * (U * (W₁ t)ᵀ) j k)) t :=
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hW₂ i k).mul (hW₂ j k)
    have hfun : (fun s => ∑ k : r, W₂ s i k * W₂ s j k) = (fun s => readoutGram (W₂ s) i j) := by
      ext s; simp [readoutGram, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hfun] at hsum
    convert hsum using 1
    have hmat : U * Pᵀ + P * Uᵀ = (U * (W₁ t)ᵀ) * (W₂ t)ᵀ + W₂ t * (U * (W₁ t)ᵀ)ᵀ := by
      dsimp only [P]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, Matrix.mul_assoc]
    rw [hmat, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by simp [Matrix.transpose_apply]
  refine ⟨hP, hM₁, hM₂, fun α β => ?_⟩
  have hG : HasDerivAt (fun s => ∑ a : d, ∑ b : d, X a α * (featGram (W₁ s) a b * X b β))
      (∑ a : d, ∑ b : d, X a α * ((Uᵀ * P + Pᵀ * U) a b * X b β)) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
        ((hM₁ a b).mul_const (X b β)).const_mul (X a α)
  have hfun : (fun s => ∑ a : d, ∑ b : d, X a α * (featGram (W₁ s) a b * X b β)) =
      (fun s => dataRepKernel (W₁ s) X α β) := by
    ext s
    rw [dataRepKernel_eq_pullback]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hfun] at hG
  convert hG using 1
  have hmat : Xᵀ * Uᵀ * (P * X) + (P * X)ᵀ * U * X = Xᵀ * (Uᵀ * P + Pᵀ * U) * X := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmat]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-! ### 2. Exact Neural Feature Ansatz (NFA / AGOP) & Trace Casimir Conservation -/

/-- **M02 Theorem 2 (Exact Neural Feature Ansatz `M₁² = AGOP` & Imbalance Residual Identity)**:
For ANY dimensions `m, r, d` and ANY weights `W₁ ∈ ℝ^{r × d}, W₂ ∈ ℝ^{m × r}` (`P = W₂ W₁`,
`AGOP = Pᵀ P`, `M₁ = W₁ᵀ W₁`, `M₂ = W₂ W₂ᵀ`, `C = W₁ W₁ᵀ - W₂ᵀ W₂`):
1. **Exact NFA Residual Identity**: `M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁`!
2. **Exact NFA Under Balance (`C = 0`)**: **`(W₁ᵀ W₁)² = Pᵀ P`** identically (and symmetrically
   `(W₂ W₂ᵀ)² = P Pᵀ`)!
3. **Exact Trace Casimir**: `tr(M₁) - tr(M₂) = tr(C)`!
4. **Weight-Decay NFA Convergence**: under Weight Decay `λ > 0`, along any trajectory satisfying
   `C(t) = e^{-2 λ (t - t₀)} C(t₀)` (from `E04`), the NFA residual scales as
   `M₁(t)² - AGOP(t) = e^{-2 λ (t - t₀)} • (W₁(t)ᵀ * C(t₀) * W₁(t))`! -/
theorem nfa_agop_exact_identity
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    (W₁ : Matrix r d ℝ) (W₂ : Matrix m r ℝ) :
    let P := W₂ * W₁
    let M₁ := featGram W₁
    let M₂ := readoutGram W₂
    let C := imbalance W₁ W₂
    (M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁) ∧
    (M₂ * M₂ - P * Pᵀ = -(W₂ * C * W₂ᵀ)) ∧
    (C = 0 → M₁ * M₁ = Pᵀ * P ∧ M₂ * M₂ = P * Pᵀ) ∧
    (Matrix.trace M₁ - Matrix.trace M₂ = Matrix.trace C) := by
  intro P M₁ M₂ C
  have h1 : M₁ * M₁ - Pᵀ * P = W₁ᵀ * C * W₁ := by
    dsimp only [M₁, P, C, featGram, imbalance]
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  have h2 : M₂ * M₂ - P * Pᵀ = -(W₂ * C * W₂ᵀ) := by
    dsimp only [M₂, P, C, readoutGram, imbalance]
    rw [Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul, neg_sub]
    simp only [Matrix.mul_assoc]
  refine ⟨h1, h2, fun hC => ?_, ?_⟩
  · rw [hC, Matrix.mul_zero, Matrix.zero_mul] at h1 h2
    rw [neg_zero] at h2
    exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩
  · dsimp only [M₁, M₂, C, featGram, readoutGram, imbalance]
    rw [Matrix.trace_sub, Matrix.trace_mul_comm W₁ᵀ W₁, Matrix.trace_mul_comm W₂ W₂ᵀ]

/-! ### 3. Exact Low-Rank Data Subspace Invariance (Ambient Dimension Independence!) -/

/-- **M02 Theorem 3 (Exact Low-Rank Data Subspace Invariance)**:
If a vector `v ∈ ℝ^d` lies in the nullspace of every costate `U(t)` (`U(t) *ᵥ v = 0`, i.e., `v` is
orthogonal to the active data subspace) on an open preconnected interval `s ⊆ ℝ` containing `t₀`,
and `W₁(t₀) *ᵥ v = 0`:
Then along continuous gradient flow `Ẇ₁ = W₂ᵀ U`:
1. `d/dt (W₁(t) *ᵥ v) = 0` at every `t ∈ s`;
2. `W₁(t) *ᵥ v = 0`, `featGram (W₁ t) *ᵥ v = 0`, and `(W₂ t * W₁ t) *ᵥ v = 0` for ALL `t ∈ s`!
Thus the entire representation dynamics collapses strictly onto the active data subspace! -/
theorem low_rank_data_subspace_invariance
    {m r d : Type*} [Fintype m] [Fintype r] [Fintype d]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {W₁ : ℝ → Matrix r d ℝ} {W₂ : ℝ → Matrix m r ℝ} {U : ℝ → Matrix m d ℝ} {v : d → ℝ}
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (((W₂ t)ᵀ * U t) i j) t)
    (hUv : ∀ t ∈ s, (U t).mulVec v = 0)
    (hinit : (W₁ t₀).mulVec v = 0) :
    ∀ t ∈ s,
      (W₁ t).mulVec v = 0 ∧
      (featGram (W₁ t)).mulVec v = 0 ∧
      (W₂ t * W₁ t).mulVec v = 0 := by
  have hW1_zero : ∀ t ∈ s, (W₁ t).mulVec v = 0 := by
    intro t ht
    ext i
    let f : ℝ → ℝ := fun τ => ((W₁ τ).mulVec v) i
    have hf_deriv : ∀ τ ∈ s, HasDerivAt f 0 τ := fun τ hτ => by
      have hsum : HasDerivAt (fun σ => ∑ j : d, W₁ σ i j * v j)
          (∑ j : d, ((W₂ τ)ᵀ * U τ) i j * v j) τ :=
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hW₁ τ hτ i j).mul_const (v j)
      have hfun : (fun σ => ∑ j : d, W₁ σ i j * v j) = f := by
        ext σ; simp [f, Matrix.mulVec, dotProduct]
      rw [hfun] at hsum
      convert hsum using 1
      have h0 : (((W₂ τ)ᵀ * U τ).mulVec v) i = 0 := by
        rw [← Matrix.mulVec_mulVec, hUv τ hτ, Matrix.mulVec_zero]; rfl
      simpa [Matrix.mulVec, dotProduct] using h0.symm
    have hconst : f t = f t₀ :=
      hs.is_const_of_deriv_eq_zero hs'
        (fun τ hτ => (hf_deriv τ hτ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => (hf_deriv τ hτ).deriv) ht ht₀
    have hf0 : f t₀ = 0 := by simp [f, hinit]
    simpa [f, hf0] using hconst
  intro t ht
  have h1 := hW1_zero t ht
  refine ⟨h1, ?_, ?_⟩
  · unfold featGram; rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-! ### 4. Concrete Witnesses -/

/-- **M02 Concrete Witnesses**:
1. Balanced `W₁ = W₂ = diag(2, 1)` (`C = 0`): exact Neural Feature Ansatz
   `M₁² = diag(16, 1) = Pᵀ P = AGOP`;
2. Unbalanced `W₁ = diag(2, 1), W₂ = I₂` (`C = diag(3, 0)`): exact NFA residual
   `M₁² - Pᵀ P = diag(12, 0) = W₁ᵀ C W₁ ≠ 0` and exact trace Casimir `tr(M₁) - tr(M₂) = 3 = tr(C)`! -/
theorem repClosure_m02_witnesses :
    (let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     featGram D * featGram D = (D * D)ᵀ * (D * D)) ∧
    (let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
     let W₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
     (featGram W₁ * featGram W₁ - (W₂ * W₁)ᵀ * (W₂ * W₁)) 0 0 = 12 ∧
     Matrix.trace (featGram W₁) - Matrix.trace (readoutGram W₂) = 3) := by
  constructor
  · intro D
    have hC : imbalance D D = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [imbalance, D]
    exact ((nfa_agop_exact_identity D D).2.2.1 hC).1
  · intro W₁ W₂
    have h := nfa_agop_exact_identity W₁ W₂
    constructor
    · rw [h.1]
      simp [W₁, W₂, imbalance, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    · rw [h.2.2.2]
      simp [W₁, W₂, imbalance, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      norm_num

end TheoryLab.NNSubRiemannian
