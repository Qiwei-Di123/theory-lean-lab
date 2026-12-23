import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# C01: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Balance Conservation & Imbalance Invariance

Formalizes Conjecture **C01** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. Defines the realization map `realize W₁ W₂ = W₂ * W₁`, its differential `dRealize`,
   the Frobenius inner product `frobInner`, the horizontal (gradient-flow) vector field
   `horizStep1 W₂ U = W₂ᵀ * U`, `horizStep2 W₁ U = U * W₁ᵀ`, and the imbalance matrix
   `imbalance W₁ W₂ = W₁ * W₁ᵀ - W₂ᵀ * W₂`.
2. Proves that `horizStep` is the exact Frobenius adjoint `DΦ(W₁, W₂)* U` (`realize_adjoint`),
   and that `dRealize` is the actual entrywise derivative of `realize` (`hasDerivAt_realize_entry`).
3. Proves the exact algebraic identity `dC/dt = 0` over any commutative ring `R` and arbitrary
   finite dimensions `(d_in, r, d_out)` with no rank or squareness assumptions
   (`imbalance_tangent_deriv_eq_zero`).
4. Proves the analytic pointwise derivative `HasDerivAt (fun s => imbalance (W₁ s) (W₂ s) i j) 0 t`
   for arbitrary time-varying costates `U` (`hasDerivAt_imbalance_entry_eq_zero`), global
   conservation on any open preconnected interval `s ⊆ ℝ` (`imbalance_const_of_horizFlow_open`)
   and on all of `ℝ` (`imbalance_const_of_horizFlow`), plus preservation of balancedness
   `C = c • 1` (`balanced_preserved_of_horizFlow`).
-/

open scoped Matrix

namespace TheoryLab.NNSubRiemannian

/-- Realization map for 2-layer linear matrix factorization: `Φ(W₁, W₂) = W₂ W₁`. -/
def realize {d_in r d_out R : Type*} [Fintype r] [Mul R] [AddCommMonoid R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) : Matrix d_out d_in R :=
  W₂ * W₁

/-- Directional differential of `Φ`: `DΦ(W₁, W₂)[δW₁, δW₂] = W₂ δW₁ + δW₂ W₁`. -/
def dRealize {d_in r d_out R : Type*} [Fintype r] [Mul R] [AddCommMonoid R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (δW₁ : Matrix r d_in R) (δW₂ : Matrix d_out r R) : Matrix d_out d_in R :=
  W₂ * δW₁ + δW₂ * W₁

/-- Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ B)`. -/
def frobInner {m n R : Type*} [Fintype m] [Fintype n] [CommRing R]
    (A B : Matrix m n R) : R :=
  Matrix.trace (Aᵀ * B)

/-- First component of the horizontal (gradient-flow) vector field `DΦ(W₁, W₂)* U`: `W₂ᵀ U`. -/
def horizStep1 {d_in r d_out R : Type*} [Fintype d_out] [Mul R] [AddCommMonoid R]
    (W₂ : Matrix d_out r R) (U : Matrix d_out d_in R) : Matrix r d_in R :=
  W₂ᵀ * U

/-- Second component of the horizontal (gradient-flow) vector field `DΦ(W₁, W₂)* U`: `U W₁ᵀ`. -/
def horizStep2 {d_in r d_out R : Type*} [Fintype d_in] [Mul R] [AddCommMonoid R]
    (W₁ : Matrix r d_in R) (U : Matrix d_out d_in R) : Matrix d_out r R :=
  U * W₁ᵀ

/-- Imbalance matrix `C(W₁, W₂) = W₁ W₁ᵀ - W₂ᵀ W₂`. -/
def imbalance {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) : Matrix r r R :=
  W₁ * W₁ᵀ - W₂ᵀ * W₂

/-- The imbalance matrix `C = W₁ W₁ᵀ - W₂ᵀ W₂` is always symmetric. -/
theorem imbalance_transpose
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) :
    (imbalance W₁ W₂)ᵀ = imbalance W₁ W₂ := by
  simp only [imbalance, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- `(W₂ᵀ U, U W₁ᵀ)` is the exact Frobenius adjoint of `DΦ(W₁, W₂)[δW₁, δW₂] = W₂ δW₁ + δW₂ W₁`. -/
theorem realize_adjoint
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R)
    (δW₁ : Matrix r d_in R) (δW₂ : Matrix d_out r R) :
    frobInner U (dRealize W₁ W₂ δW₁ δW₂) =
      frobInner (horizStep1 W₂ U) δW₁ + frobInner (horizStep2 W₁ U) δW₂ := by
  unfold frobInner dRealize horizStep1 horizStep2
  rw [Matrix.mul_add, Matrix.trace_add]
  congr 1
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Exact algebraic cancellation for the tangent derivative of the imbalance matrix `C`
along any horizontal direction `(W₂ᵀ U, U W₁ᵀ)`, over any commutative ring `R` and
arbitrary finite dimensions `(d_in, r, d_out)`. -/
theorem imbalance_tangent_deriv_eq_zero
    {d_in r d_out R : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U : Matrix d_out d_in R) :
    (horizStep1 W₂ U * W₁ᵀ + W₁ * (horizStep1 W₂ U)ᵀ) -
      ((horizStep2 W₁ U)ᵀ * W₂ + W₂ᵀ * horizStep2 W₁ U) = 0 := by
  unfold horizStep1 horizStep2
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [add_comm (W₁ * (Uᵀ * W₂)), sub_self]

/-- Entrywise verification that `dRealize` is the exact time derivative of `realize`. -/
theorem hasDerivAt_realize_entry
    {d_in r d_out : Type*}
    [Fintype r]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (W₁' : Matrix r d_in ℝ) (W₂' : Matrix d_out r ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (W₁' i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (W₂' i j) t)
    (i : d_out) (j : d_in) :
    HasDerivAt (fun τ => realize (W₁ τ) (W₂ τ) i j)
      (dRealize (W₁ t) (W₂ t) W₁' W₂' i j) t := by
  have hterm : ∀ k ∈ (Finset.univ : Finset r),
      HasDerivAt (fun τ => W₂ τ i k * W₁ τ k j)
        (W₂' i k * W₁ t k j + W₂ t i k * W₁' k j) t :=
    fun k _ => (hW₂ i k).mul (hW₁ k j)
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  simp only [dRealize, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact add_comm _ _

/-- Along any curve satisfying the horizontal ODE `(Ẇ₁, Ẇ₂) = (W₂ᵀ U, U W₁ᵀ)` at time `t`,
every entry of the imbalance matrix `C = W₁ W₁ᵀ - W₂ᵀ W₂` has zero derivative at `t`.
No regularity assumption on the costate `U` is required. -/
theorem hasDerivAt_imbalance_entry_eq_zero
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j) t)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j) t)
    (i j : r) :
    HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) 0 t := by
  let dW₁ : Matrix r d_in ℝ := horizStep1 (W₂ t) U
  let dW₂ : Matrix d_out r ℝ := horizStep2 (W₁ t) U
  have h1 : HasDerivAt (fun τ => (W₁ τ * (W₁ τ)ᵀ) i j)
      ((dW₁ * (W₁ t)ᵀ + W₁ t * dW₁ᵀ) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_in)) fun k _ =>
      (hW₁ i k).mul (hW₁ j k)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    rfl
  have h2 : HasDerivAt (fun τ => ((W₂ τ)ᵀ * W₂ τ) i j)
      ((dW₂ᵀ * W₂ t + (W₂ t)ᵀ * dW₂) i j) t := by
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_out)) fun k _ =>
      (hW₂ k i).mul (hW₂ k j)
    refine hsum.congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
    rfl
  have hsub := h1.sub h2
  refine hsub.congr_deriv ?_
  have hzero := congrArg (fun M : Matrix r r ℝ => M i j)
    (imbalance_tangent_deriv_eq_zero (W₁ t) (W₂ t) U)
  simpa only [dW₁, dW₂, Matrix.sub_apply, Matrix.zero_apply] using hzero

/-- Conservation of the imbalance matrix `C` along any horizontal flow defined on an open
preconnected time interval `s ⊆ ℝ` (allows finite maximal existence intervals). -/
theorem imbalance_const_of_horizFlow_open
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t ∈ s, ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    imbalance (W₁ t₁) (W₂ t₁) = imbalance (W₁ t₂) (W₂ t₂) := by
  ext i j
  have hd : ∀ t ∈ s, HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) 0 t :=
    fun t ht => hasDerivAt_imbalance_entry_eq_zero W₁ W₂ (U t) t (hW₁ t ht) (hW₂ t ht) i j
  obtain ⟨c, hc⟩ := hs.exists_is_const_of_deriv_eq_zero hs'
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
  exact (hc t₁ ht₁).trans (hc t₂ ht₂).symm

/-- Global conservation of the imbalance matrix `C` along any horizontal flow on all of `ℝ`. -/
theorem imbalance_const_of_horizFlow
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    (t₁ t₂ : ℝ) :
    imbalance (W₁ t₁) (W₂ t₁) = imbalance (W₁ t₂) (W₂ t₂) := by
  ext i j
  have hd : ∀ t : ℝ, HasDerivAt (fun τ => imbalance (W₁ τ) (W₂ τ) i j) 0 t :=
    fun t => hasDerivAt_imbalance_entry_eq_zero W₁ W₂ (U t) t (hW₁ t) (hW₂ t) i j
  exact is_const_of_deriv_eq_zero
    (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t₁ t₂

/-- Balancedness (`C = c • I_r`, including exact balance `c = 0`) is preserved for all time
along any horizontal gradient flow. -/
theorem balanced_preserved_of_horizFlow
    {d_in r d_out : Type*}
    [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U : ℝ → Matrix d_out d_in ℝ) (c : ℝ)
    (hW₁ : ∀ t i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) (U t) i j) t)
    (hW₂ : ∀ t i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) (U t) i j) t)
    (h0 : imbalance (W₁ 0) (W₂ 0) = c • (1 : Matrix r r ℝ))
    (t : ℝ) :
    imbalance (W₁ t) (W₂ t) = c • (1 : Matrix r r ℝ) := by
  rw [imbalance_const_of_horizFlow W₁ W₂ U hW₁ hW₂ t 0, h0]

end TheoryLab.NNSubRiemannian
