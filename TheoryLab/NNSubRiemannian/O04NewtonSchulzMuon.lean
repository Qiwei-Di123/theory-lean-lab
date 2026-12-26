import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence
import TheoryLab.NNSubRiemannian.E08MuonGeometry
import TheoryLab.NNSubRiemannian.O02NonEuclideanFinsler

/-!
# O04 (Pillar 3.4): Newton-Schulz Polynomial Polar Orthogonalization (Real-World Muon Geometry)

Formalizes Conjecture **O04** from `topics/01_nn_subriemannian/CONJECTURES.md`, bridging
`E07`/`E08`/`O02`'s exact polar-factor Muon theory to the actual odd-polynomial Newton-Schulz
iterations used in modern LLM training (Keller Jordan's Muon / NanoGPT / Kimi):

1. **Universal Rectangular Odd-Polynomial Equivariance & Polar Preservation**:
   - `nsScalar a b c s = a * s + b * s^3 + c * s^5` and
     `nsMatPoly a b c X = a • X + b • (X * (Xᵀ * X)) + c • (X * ((Xᵀ * X) * (Xᵀ * X)))`,
     with `k`-fold iterate `nsIter`.
   - `nsMatPoly_orthogonal_equivariance`: `nsMatPoly a b c (U * X * Vᵀ) = U * nsMatPoly a b c X * Vᵀ`
     for all `Uᵀ * U = 1`, `Vᵀ * V = 1` (arbitrary rectangular `m × n`).
   - `nsIter_rectangular_svd_action`: exact singular-value decoupling
     `nsIter a b c k (Q * diag σ * Vᵀ) = Q * diag (nsScalar^[k] ∘ σ) * Vᵀ` for column-orthonormal `Q`.
   - `nsIter_polar_metrics`: for any square `IsPolarDecomp G P S` (`S = U diag σ Uᵀ`, `σ_i > 0`),
     every iterate preserves the exact polar factor `P` and eigenframe `U`, yielding exact formulas
     for the Muon inner product `frobInner G X_k = ∑ σ_i φ^[k](σ_i)`, spectral-norm bound
     `SpecLe X_k B`, Frobenius polar error `frobInner (X_k - P) (X_k - P) = ∑ (φ^[k](σ_i) - 1)^2`,
     and exact `O02` steepest-descent optimality gap
     `frobInner G P - frobInner G X_k = ∑ σ_i (1 - φ^[k](σ_i))`.
2. **Cubic Newton-Schulz (`a = 3/2, b = -1/2, c = 0`)**:
   - Exact factorization `1 - φ₃(s) = (1 - s)^2 * (s + 2) / 2`.
   - Single-step contraction from all of `(0, √3)` into `(0, 1]`, monotone ascent on `(0, 1]`,
     global convergence `φ₃^[k](s) → 1` for all `s ∈ (0, √3)`, and exact quadratic (doubly
     exponential) bound `0 ≤ 1 - φ₃^[k](s) ≤ (2/3) * ((3/2) * (1 - s))^(2^k)` for `s ∈ (1/3, 1]`.
   - Exact breakdown beyond `√3`: `φ₃(√3) = 0`, `φ₃(2) = -1` (fixed sign flip), and
     super-exponential blowup `|φ₃^[k](s)| ≥ 3^k * |s| → +∞` for `|s| ≥ 3`.
3. **Maximally-Flat Quintic Newton-Schulz (`a = 15/8, b = -5/4, c = 3/8`)**:
   - Exact factorization `1 - φ₅(s) = (1 - s)^3 * (3 s^2 + 9 s + 8) / 8`, invariance of `[0, 1]`,
     and exact cubic (triply exponential) bound `0 ≤ 1 - φ₅^[k](s) ≤ (1/2) * (2 * (1 - s))^(3^k)`
     for `s ∈ [1/2, 1]`.
4. **Keller Jordan's Real-World Muon Quintic (`a = 3.4445, b = -4.7750, c = 2.0315`)**:
   - Exact trapping-interval invariance: `s ∈ [17/25, 6/5] ⇒ ∀ k, φ_J^[k](s) ∈ [17/25, 6/5]`.
   - Non-convergence to `1` (`φ_J(1) = 701/1000 ≠ 1`) and repelling interior fixed point
     `∃ r* ∈ (86/100, 88/100), φ_J(r*) = r* ∧ deriv φ_J r* < -3/2`.
   - Exact `O02` approximate-Muon descent guarantee
     `(17/25) * frobInner G P ≤ frobInner G X_k ≤ (6/5) * frobInner G P` and `E08`-style
     scaled spectral-norm envelope `SpecLe (W k) (6/(5*lam) + (1 - η*lam)^k * (s₀ - 6/(5*lam)))`.
5. **5-Step Small-Singular-Value Acceleration Witness (`s₀ = 1/100`)**:
   - `φ₃^[5](1/100) < 1/10`, `φ₅^[5](1/100) < 1/4`, yet `φ_J^[k](1/100) ∈ [17/25, 6/5]` for
     ALL `k ≥ 4` (in particular `k = 5`).
-/

open scoped BigOperators Matrix
open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Odd Matrix Polynomial Equivariance & Rectangular SVD / Polar Action -/

/-- Scalar odd degree-5 Newton-Schulz polynomial `φ(s) = a s + b s³ + c s⁵`. -/
def nsScalar (a b c s : ℝ) : ℝ :=
  a * s + b * s ^ 3 + c * s ^ 5

/-- Matrix odd degree-5 Newton-Schulz step `a X + b X (Xᵀ X) + c X ((Xᵀ X)(Xᵀ X))`. -/
def nsMatPoly {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  let G := Xᵀ * X
  a • X + b • (X * G) + c • (X * (G * G))

/-- `k`-fold iterate of the matrix Newton-Schulz map. -/
def nsIter {m n : Type*} [Fintype m] [Fintype n]
    (a b c : ℝ) (k : ℕ) (X : Matrix m n ℝ) : Matrix m n ℝ :=
  (nsMatPoly a b c)^[k] X

/-- Exact derivative of the scalar Newton-Schulz polynomial. -/
lemma hasDerivAt_nsScalar (a b c s : ℝ) :
    HasDerivAt (nsScalar a b c) (a + 3 * b * s ^ 2 + 5 * c * s ^ 4) s := by
  unfold nsScalar
  have h1 : HasDerivAt (fun t : ℝ => a * t) (a * 1) s := (hasDerivAt_id s).const_mul a
  have h3 : HasDerivAt (fun t : ℝ => b * t ^ 3) (b * ((3 : ℕ) * s ^ (3 - 1))) s :=
    (hasDerivAt_pow 3 s).const_mul b
  have h5 : HasDerivAt (fun t : ℝ => c * t ^ 5) (c * ((5 : ℕ) * s ^ (5 - 1))) s :=
    (hasDerivAt_pow 5 s).const_mul c
  refine ((h1.add h3).add h5).congr_deriv ?_
  norm_num
  ring

lemma deriv_nsScalar (a b c s : ℝ) :
    deriv (nsScalar a b c) s = a + 3 * b * s ^ 2 + 5 * c * s ^ 4 :=
  (hasDerivAt_nsScalar a b c s).deriv

lemma continuous_nsScalar (a b c : ℝ) : Continuous (nsScalar a b c) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_nsScalar a b c s).continuousAt

/-- **O04 Theorem 1a (Orthogonal Left/Right Equivariance for Arbitrary Rectangular `m × n`)**:
For any column-orthonormal `U : Matrix m m ℝ` (`Uᵀ U = 1`) and `V : Matrix n n ℝ` (`Vᵀ V = 1`),
`nsMatPoly a b c (U * X * Vᵀ) = U * nsMatPoly a b c X * Vᵀ`. -/
theorem nsMatPoly_orthogonal_equivariance {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (a b c : ℝ) (X : Matrix m n ℝ) (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    nsMatPoly a b c (U * X * Vᵀ) = U * nsMatPoly a b c X * Vᵀ := by
  have hG : (U * X * Vᵀ)ᵀ * (U * X * Vᵀ) = V * (Xᵀ * X) * Vᵀ := by
    calc (U * X * Vᵀ)ᵀ * (U * X * Vᵀ)
        = (V * (Xᵀ * Uᵀ)) * (U * (X * Vᵀ)) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = V * (Xᵀ * ((Uᵀ * U) * X) * Vᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = V * (Xᵀ * X) * Vᵀ := by
            rw [hU, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hXG : (U * X * Vᵀ) * (V * (Xᵀ * X) * Vᵀ) = U * (X * (Xᵀ * X)) * Vᵀ := by
    calc (U * X * Vᵀ) * (V * (Xᵀ * X) * Vᵀ)
        = U * X * ((Vᵀ * V) * (Xᵀ * X)) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (X * (Xᵀ * X)) * Vᵀ := by rw [hV, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hG2 : (V * (Xᵀ * X) * Vᵀ) * (V * (Xᵀ * X) * Vᵀ) = V * ((Xᵀ * X) * (Xᵀ * X)) * Vᵀ := by
    calc (V * (Xᵀ * X) * Vᵀ) * (V * (Xᵀ * X) * Vᵀ)
        = V * (Xᵀ * X) * ((Vᵀ * V) * (Xᵀ * X)) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * ((Xᵀ * X) * (Xᵀ * X)) * Vᵀ := by rw [hV, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hXG2 : (U * X * Vᵀ) * (V * ((Xᵀ * X) * (Xᵀ * X)) * Vᵀ) =
      U * (X * ((Xᵀ * X) * (Xᵀ * X))) * Vᵀ := by
    calc (U * X * Vᵀ) * (V * ((Xᵀ * X) * (Xᵀ * X)) * Vᵀ)
        = U * X * ((Vᵀ * V) * ((Xᵀ * X) * (Xᵀ * X))) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (X * ((Xᵀ * X) * (Xᵀ * X))) * Vᵀ := by
            rw [hV, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  change a • (U * X * Vᵀ) + b • ((U * X * Vᵀ) * ((U * X * Vᵀ)ᵀ * (U * X * Vᵀ))) +
      c • ((U * X * Vᵀ) * (((U * X * Vᵀ)ᵀ * (U * X * Vᵀ)) * ((U * X * Vᵀ)ᵀ * (U * X * Vᵀ)))) =
    U * (a • X + b • (X * (Xᵀ * X)) + c • (X * ((Xᵀ * X) * (Xᵀ * X)))) * Vᵀ
  rw [hG, hXG, hG2, hXG2]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Helper: one step of `nsMatPoly` acts scalarly on the singular values of `Q * diag σ * Vᵀ`. -/
lemma nsMatPoly_rectangular_svd_step {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (Q : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ)
    (hQ : Qᵀ * Q = 1) (hV : Vᵀ * V = 1) :
    nsMatPoly a b c (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => nsScalar a b c (σ i)) * Vᵀ := by
  set D : Matrix n n ℝ := Matrix.diagonal σ
  set X : Matrix m n ℝ := Q * D * Vᵀ
  have hG : Xᵀ * X = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by
    calc Xᵀ * X
        = (V * (D * Qᵀ)) * (Q * (D * Vᵀ)) := by
            simp only [X, D, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = V * (D * ((Qᵀ * Q) * D)) * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (D * D) * Vᵀ := by rw [hQ, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ := by
            congr 2
            simp only [D, Matrix.diagonal_mul_diagonal, sq]
  have hXG : X * (Xᵀ * X) = Q * Matrix.diagonal (fun i => σ i ^ 3) * Vᵀ := by
    rw [hG]
    calc (Q * D * Vᵀ) * (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ)
        = Q * (D * ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 2))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (D * Matrix.diagonal (fun i => σ i ^ 2)) * Vᵀ := by
            rw [hV, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun i => σ i ^ 3) * Vᵀ := by
            congr 2
            simp only [D, Matrix.diagonal_mul_diagonal]
            congr 1; funext i; ring
  have hG2 : (Xᵀ * X) * (Xᵀ * X) = V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ := by
    rw [hG]
    calc (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ) *
            (V * Matrix.diagonal (fun i => σ i ^ 2) * Vᵀ)
        = V * (Matrix.diagonal (fun i => σ i ^ 2) *
            ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 2))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun i => σ i ^ 2) *
            Matrix.diagonal (fun i => σ i ^ 2)) * Vᵀ := by
            rw [hV, Matrix.one_mul]
      _ = V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            congr 1; funext i; ring
  have hXG2 : X * ((Xᵀ * X) * (Xᵀ * X)) = Q * Matrix.diagonal (fun i => σ i ^ 5) * Vᵀ := by
    rw [hG2]
    calc (Q * D * Vᵀ) * (V * Matrix.diagonal (fun i => σ i ^ 4) * Vᵀ)
        = Q * (D * ((Vᵀ * V) * Matrix.diagonal (fun i => σ i ^ 4))) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = Q * (D * Matrix.diagonal (fun i => σ i ^ 4)) * Vᵀ := by
            rw [hV, Matrix.one_mul]
      _ = Q * Matrix.diagonal (fun i => σ i ^ 5) * Vᵀ := by
            congr 2
            simp only [D, Matrix.diagonal_mul_diagonal]
            congr 1; funext i; ring
  have hdiag : a • D + b • Matrix.diagonal (fun i => σ i ^ 3) +
      c • Matrix.diagonal (fun i => σ i ^ 5) =
      Matrix.diagonal (fun i => nsScalar a b c (σ i)) := by
    ext i j
    simp only [D, nsScalar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  change a • X + b • (X * (Xᵀ * X)) + c • (X * ((Xᵀ * X) * (Xᵀ * X))) =
    Q * Matrix.diagonal (fun i => nsScalar a b c (σ i)) * Vᵀ
  rw [hXG, hXG2, ← hdiag]
  simp only [X, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **O04 Theorem 1b (Exact `k`-Step Rectangular Singular-Value Decoupling)**:
On any `m × n` matrix `Q * diag σ * Vᵀ` with `Qᵀ Q = 1` and `Vᵀ V = 1`, `k` Newton-Schulz steps
apply `(nsScalar a b c)^[k]` independently to every singular value while keeping `Q` and `V` fixed. -/
theorem nsIter_rectangular_svd_action {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (a b c : ℝ) (k : ℕ) (Q : Matrix m n ℝ) (V : Matrix n n ℝ) (σ : n → ℝ)
    (hQ : Qᵀ * Q = 1) (hV : Vᵀ * V = 1) :
    nsIter a b c k (Q * Matrix.diagonal σ * Vᵀ) =
      Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Vᵀ := by
  unfold nsIter
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, nsMatPoly_rectangular_svd_step a b c Q V _ hQ hV]
    simp only [Function.iterate_succ_apply']

/-- Spectral-norm bound for a factorized matrix `Q * diag d * Vᵀ` with orthonormal `Q, V`. -/
lemma specLe_of_svd_factor {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} {V : Matrix n n ℝ} {d : n → ℝ} {B : ℝ}
    (hQ : Qᵀ * Q = 1) (hV : V * Vᵀ = 1)
    (hB : 0 ≤ B) (hd : ∀ i : n, |d i| ≤ B) :
    SpecLe (Q * Matrix.diagonal d * Vᵀ) B := by
  refine ⟨hB, fun v => ?_⟩
  set w : n → ℝ := Vᵀ.mulVec v
  have hQ_iso : ∀ x : n → ℝ, dotProduct (Q.mulVec x) (Q.mulVec x) = dotProduct x x := fun x => by
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have hVT_iso : dotProduct w w = dotProduct v v := by
    rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hV,
      Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ_iso]
  have hdiag : dotProduct ((Matrix.diagonal d).mulVec w) ((Matrix.diagonal d).mulVec w) =
      ∑ i : n, d i ^ 2 * w i ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    congr 1; funext i; ring
  rw [hdiag, ← hVT_iso]
  have hsum : ∑ i : n, d i ^ 2 * w i ^ 2 ≤ ∑ i : n, B ^ 2 * w i ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : d i ^ 2 ≤ B ^ 2 := by
      have hab := hd i
      nlinarith [abs_nonneg (d i), sq_abs (d i)]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg (w i))
  simpa only [Finset.mul_sum, dotProduct, sq] using hsum

/-- **O04 Theorem 1c (Square Polar Frame Preservation & Exact Muon Metrics / Optimality Gap)**:
For any square matrix `G` with polar decomposition `IsPolarDecomp G P S` (`G = P * S`, `S` SPD),
there exist an orthogonal eigenframe `U` and strictly positive singular values `σ : n → ℝ` such
that for ALL `(a, b, c)` and ALL iteration counts `k : ℕ`:
1. `X_k := nsIter a b c k G = P * U * diag (φ^[k] ∘ σ) * Uᵀ` (exact polar & eigenframe lock);
2. `frobInner G X_k = ∑ i, σ i * φ^[k] (σ i)`;
3. `frobInner G P - frobInner G X_k = ∑ i, σ i * (1 - φ^[k] (σ i))` (`O02` steepest-descent gap);
4. `frobInner (X_k - P) (X_k - P) = ∑ i, (φ^[k] (σ i) - 1) ^ 2` (exact Frobenius polar error);
5. `0 ≤ B ∧ (∀ i, |φ^[k] (σ i)| ≤ B) → SpecLe X_k B`. -/
theorem nsIter_polar_metrics {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S) :
    ∃ (U : Matrix n n ℝ) (σ : n → ℝ),
      U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ (∀ i, 0 < σ i) ∧
      S = U * Matrix.diagonal σ * Uᵀ ∧
      ∀ (a b c : ℝ) (k : ℕ),
        let Xk := nsIter a b c k G
        Xk = P * U * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Uᵀ ∧
        frobInner G Xk = ∑ i : n, σ i * (nsScalar a b c)^[k] (σ i) ∧
        frobInner G P - frobInner G Xk =
          ∑ i : n, σ i * (1 - (nsScalar a b c)^[k] (σ i)) ∧
        frobInner (Xk - P) (Xk - P) =
          ∑ i : n, ((nsScalar a b c)^[k] (σ i) - 1) ^ 2 ∧
        (∀ B : ℝ, 0 ≤ B → (∀ i, |(nsScalar a b c)^[k] (σ i)| ≤ B) → SpecLe Xk B) := by
  rcases hpol with ⟨hP1, hP2, hS, hG⟩
  rcases real_symm_spectral hS.1 with ⟨U, σ, hU1, hU2, hspec⟩
  have hσ_pos : ∀ i : n, 0 < σ i := fun i => by
    let e : n → ℝ := fun j => U j i
    have he_norm : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix n n ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have he_ne : e ≠ 0 := by intro h; rw [h, dotProduct_zero] at he_norm; norm_num at he_norm
    have hmul : S.mulVec e = σ i • e := by
      have hSU : S * U = U * Matrix.diagonal σ := by
        calc S * U = (U * Matrix.diagonal σ * Uᵀ) * U := by rw [hspec]
          _ = U * Matrix.diagonal σ * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal σ := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix n n ℝ => M j i) hSU
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
    have hpos := hS.2 e he_ne
    rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one] at hpos
    exact hpos
  refine ⟨U, σ, hU1, hU2, hσ_pos, hspec, fun a b c k => ?_⟩
  set Q : Matrix n n ℝ := P * U
  have hQTQ : Qᵀ * Q = 1 := by
    calc (P * U)ᵀ * (P * U)
        = Uᵀ * ((Pᵀ * P) * U) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hP2, Matrix.one_mul]
      _ = 1 := hU2
  have hG_svd : G = Q * Matrix.diagonal σ * Uᵀ := by
    rw [hG, hspec]; simp only [Q, Matrix.mul_assoc]
  have hXk : nsIter a b c k G =
      Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) * Uᵀ := by
    rw [hG_svd]
    exact nsIter_rectangular_svd_action a b c k Q U σ hQTQ hU2
  have hinner_svd : ∀ d₁ d₂ : n → ℝ,
      frobInner (Q * Matrix.diagonal d₁ * Uᵀ) (Q * Matrix.diagonal d₂ * Uᵀ) =
        ∑ i : n, d₁ i * d₂ i := fun d₁ d₂ => by
    unfold frobInner
    calc Matrix.trace ((Q * Matrix.diagonal d₁ * Uᵀ)ᵀ * (Q * Matrix.diagonal d₂ * Uᵀ))
        = Matrix.trace (U * (Matrix.diagonal d₁ * ((Qᵀ * Q) * Matrix.diagonal d₂)) * Uᵀ) := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.trace (U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᵀ) := by
            rw [hQTQ, Matrix.one_mul]
      _ = Matrix.trace ((Uᵀ * U) * (Matrix.diagonal d₁ * Matrix.diagonal d₂)) := by
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace (Matrix.diagonal (fun i => d₁ i * d₂ i)) := by
            rw [hU2, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      _ = ∑ i : n, d₁ i * d₂ i := Matrix.trace_diagonal _
  have hP_svd : P = Q * Matrix.diagonal (fun _ : n => (1 : ℝ)) * Uᵀ := by
    simp only [Q, Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_assoc, hU1]
  have hGX : frobInner G (nsIter a b c k G) = ∑ i : n, σ i * (nsScalar a b c)^[k] (σ i) := by
    rw [hXk, hG_svd, hinner_svd]
  have hGP : frobInner G P = ∑ i : n, σ i := by
    rw [hG_svd, hP_svd, hinner_svd]
    simp only [mul_one]
  have hgap : frobInner G P - frobInner G (nsIter a b c k G) =
      ∑ i : n, σ i * (1 - (nsScalar a b c)^[k] (σ i)) := by
    rw [hGP, hGX, ← Finset.sum_sub_distrib]
    congr 1; funext i; ring
  have herr : frobInner (nsIter a b c k G - P) (nsIter a b c k G - P) =
      ∑ i : n, ((nsScalar a b c)^[k] (σ i) - 1) ^ 2 := by
    have hdiff : nsIter a b c k G - P =
        Q * Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i) - 1) * Uᵀ := by
      rw [hXk, hP_svd]
      have hdd : Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i)) -
          Matrix.diagonal (fun _ : n => (1 : ℝ)) =
          Matrix.diagonal (fun i => (nsScalar a b c)^[k] (σ i) - 1) := by
        ext i j; simp only [Matrix.sub_apply, Matrix.diagonal_apply]; split_ifs <;> ring
      rw [← hdd]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, hinner_svd]
    congr 1; funext i; ring
  exact ⟨hXk, hGX, hgap, herr, fun B hB hbd => by
    rw [hXk]; exact specLe_of_svd_factor hQTQ hU1 hB hbd⟩

/-! ### 2. Cubic Newton-Schulz (`a = 3/2, b = -1/2, c = 0`): Quadratic Convergence & Threshold -/

/-- Classical cubic Newton-Schulz scalar map `φ₃(s) = (3/2) s - (1/2) s³`. -/
noncomputable def nsCubic (s : ℝ) : ℝ := nsScalar (3 / 2) (-1 / 2) 0 s

lemma nsCubic_eq (s : ℝ) : nsCubic s = s * (3 - s ^ 2) / 2 := by
  unfold nsCubic nsScalar; ring

/-- Exact error factorization for cubic Newton-Schulz. -/
lemma nsCubic_one_sub (s : ℝ) : 1 - nsCubic s = (1 - s) ^ 2 * (s + 2) / 2 := by
  rw [nsCubic_eq]; ring

/-- Single-step cubic NS maps all of `(0, √3)` strictly into `(0, 1]`. -/
lemma nsCubic_maps_sqrt3_into_unit {s : ℝ} (hpos : 0 < s) (hlt : s < Real.sqrt 3) :
    0 < nsCubic s ∧ nsCubic s ≤ 1 := by
  have hsq : s ^ 2 < 3 := by
    have h := sq_lt_sq' (by linarith [Real.sqrt_nonneg 3]) hlt
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at h
  constructor
  · rw [nsCubic_eq]; nlinarith
  · have h := nsCubic_one_sub s; nlinarith [sq_nonneg (1 - s)]

/-- **O04 Theorem 2 (Cubic Newton-Schulz Global Convergence, Quadratic Rate & Breakdown Threshold)**:
1. Exact error factorization `1 - φ₃(s) = (1 - s)²(s + 2)/2`;
2. Monotone invariance on `(0, 1]` and global convergence `φ₃^[k](s) → 1` for ALL `s ∈ (0, √3)`;
3. Exact doubly-exponential quadratic convergence bound on `(1/3, 1]`:
   `0 ≤ 1 - φ₃^[k](s) ≤ (2/3) * ((3/2) * (1 - s))^(2^k)`;
4. Exact breakdown beyond `√3`: `φ₃(√3) = 0`, `φ₃(2) = -1 ∧ φ₃(-1) = -1`, and
   `∀ s, 3 ≤ |s| → ∀ k, 3^k * |s| ≤ |φ₃^[k](s)|` (super-exponential divergence!). -/
theorem nsCubic_convergence_and_threshold :
    (∀ s : ℝ, 1 - nsCubic s = (1 - s) ^ 2 * (s + 2) / 2) ∧
    (∀ s : ℝ, 0 < s → s ≤ 1 →
      s ≤ nsCubic s ∧ nsCubic s ≤ 1) ∧
    (∀ s : ℝ, 0 < s → s < Real.sqrt 3 →
      Tendsto (fun k => nsCubic^[k] s) atTop (nhds 1)) ∧
    (∀ s : ℝ, 1 / 3 < s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsCubic^[k] s ∧
      1 - nsCubic^[k] s ≤ (2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k)) ∧
    (nsCubic (Real.sqrt 3) = 0 ∧
      nsCubic 2 = -1 ∧ nsCubic (-1) = -1 ∧
      ∀ s : ℝ, 3 ≤ |s| → ∀ k : ℕ, 3 ^ k * |s| ≤ |nsCubic^[k] s|) := by
  have hstep_unit : ∀ s : ℝ, 0 < s → s ≤ 1 → s ≤ nsCubic s ∧ nsCubic s ≤ 1 := fun s h0 h1 => by
    constructor
    · rw [nsCubic_eq]; nlinarith [sq_nonneg (1 - s)]
    · have := nsCubic_one_sub s; nlinarith [sq_nonneg (1 - s)]
  have hmem_unit : ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k : ℕ, s ≤ nsCubic^[k] s ∧ nsCubic^[k] s ≤ 1 := by
    intro s h0 h1 k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hst := hstep_unit (nsCubic^[k] s) (lt_of_lt_of_le h0 ih.1) ih.2
      exact ⟨le_trans ih.1 hst.1, hst.2⟩
  have htend_unit : ∀ s : ℝ, 0 < s → s ≤ 1 →
      Tendsto (fun k => nsCubic^[k] s) atTop (nhds 1) := by
    intro s h0 h1
    let b : ℕ → ℝ := fun k => nsCubic^[k] s
    have hmono : Monotone b := monotone_nat_of_le_succ fun k => by
      have hk := hmem_unit s h0 h1 k
      simpa only [b, Function.iterate_succ_apply'] using
        (hstep_unit (b k) (lt_of_lt_of_le h0 hk.1) hk.2).1
    have hbdd : BddAbove (Set.range b) := ⟨1, by rintro _ ⟨k, rfl⟩; exact (hmem_unit s h0 h1 k).2⟩
    set L : ℝ := ⨆ k, b k
    have hlim : Tendsto b atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
    have hlim_shift : Tendsto (fun k => b (k + 1)) atTop (nhds L) :=
      (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hlim_step : Tendsto (fun k => b (k + 1)) atTop (nhds (nsCubic L)) := by
      have heq : (fun k => b (k + 1)) = fun k => nsCubic (b k) := by
        funext k; simp only [b, Function.iterate_succ_apply']
      rw [heq]
      exact (continuous_nsScalar (3 / 2) (-1 / 2) 0).continuousAt.tendsto.comp hlim
    have hfix : nsCubic L = L := tendsto_nhds_unique hlim_step hlim_shift
    have hL_ge : s ≤ L := le_ciSup hbdd 0
    have hL_le : L ≤ 1 := ciSup_le fun k => (hmem_unit s h0 h1 k).2
    have hL_eq : L = 1 := by
      rw [nsCubic_eq] at hfix
      nlinarith [sq_nonneg (1 - L)]
    simpa only [hL_eq] using hlim
  have htend_sqrt3 : ∀ s : ℝ, 0 < s → s < Real.sqrt 3 →
      Tendsto (fun k => nsCubic^[k] s) atTop (nhds 1) := by
    intro s h0 hlt
    have h1 := nsCubic_maps_sqrt3_into_unit h0 hlt
    have hshift := htend_unit (nsCubic s) h1.1 h1.2
    have heq : (fun k => nsCubic^[k + 1] s) = fun k => nsCubic^[k] (nsCubic s) := by
      funext k; rw [Function.iterate_succ_apply]
    exact (tendsto_add_atTop_iff_nat 1).mp (by rwa [heq])
  have hquad : ∀ s : ℝ, 1 / 3 < s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsCubic^[k] s ∧
      1 - nsCubic^[k] s ≤ (2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k) := by
    intro s hlo hhi k
    induction k with
    | zero => simp; constructor <;> linarith
    | succ k ih =>
      have hk := hmem_unit s (by linarith) hhi k
      rw [Function.iterate_succ_apply']
      have hfac := nsCubic_one_sub (nsCubic^[k] s)
      constructor
      · linarith [hfac, mul_nonneg (sq_nonneg (1 - nsCubic^[k] s)) (by linarith [hk.1] : 0 ≤ nsCubic^[k] s + 2)]
      · have hle1 : 1 - nsCubic^[k + 1] s ≤ (3 / 2) * (1 - nsCubic^[k] s) ^ 2 := by
          rw [Function.iterate_succ_apply', hfac]
          nlinarith [sq_nonneg (1 - nsCubic^[k] s), hk.2]
        rw [Function.iterate_succ_apply'] at hle1
        have hsq_ih : (1 - nsCubic^[k] s) ^ 2 ≤
            ((2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k)) ^ 2 := by
          nlinarith [ih.1, ih.2]
        have hpow : (((3 / 2) * (1 - s)) ^ (2 ^ k)) ^ 2 =
            ((3 / 2) * (1 - s)) ^ (2 ^ (k + 1)) := by
          rw [← pow_mul, pow_succ]
        calc 1 - nsCubic (nsCubic^[k] s)
            ≤ (3 / 2) * (1 - nsCubic^[k] s) ^ 2 := hle1
          _ ≤ (3 / 2) * ((2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ k)) ^ 2 := by linarith
          _ = (2 / 3) * (((3 / 2) * (1 - s)) ^ (2 ^ k)) ^ 2 := by ring
          _ = (2 / 3) * ((3 / 2) * (1 - s)) ^ (2 ^ (k + 1)) := by rw [hpow]
  have hsqrt3_zero : nsCubic (Real.sqrt 3) = 0 := by
    rw [nsCubic_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have htwo : nsCubic 2 = -1 := by rw [nsCubic_eq]; norm_num
  have hneg1 : nsCubic (-1) = -1 := by rw [nsCubic_eq]; norm_num
  have hdiv : ∀ s : ℝ, 3 ≤ |s| → ∀ k : ℕ, 3 ^ k * |s| ≤ |nsCubic^[k] s| := by
    intro s hs k
    have hstep_div : ∀ x : ℝ, 3 ≤ |x| → 3 * |x| ≤ |nsCubic x| := fun x hx => by
      have hsq : 9 ≤ x ^ 2 := by
        have h : (3 : ℝ) ^ 2 ≤ |x| ^ 2 := by nlinarith
        rw [sq_abs] at h
        linarith
      rw [nsCubic_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_neg (by linarith : 3 - x ^ 2 < 0)]
      nlinarith [abs_nonneg x]
    induction k with
    | zero => simp
    | succ k ih =>
      have hge3 : 3 ≤ |nsCubic^[k] s| := by
        have h1 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
        nlinarith
      rw [Function.iterate_succ_apply']
      calc 3 ^ (k + 1) * |s| = 3 * (3 ^ k * |s|) := by rw [pow_succ]; ring
        _ ≤ 3 * |nsCubic^[k] s| := by linarith
        _ ≤ |nsCubic (nsCubic^[k] s)| := hstep_div _ hge3
  exact ⟨nsCubic_one_sub, hstep_unit, htend_sqrt3, hquad, hsqrt3_zero, htwo, hneg1, hdiv⟩

/-! ### 3. Maximally-Flat Quintic Newton-Schulz (`a = 15/8, b = -5/4, c = 3/8`): Cubic Convergence -/

/-- Maximally-flat quintic Newton-Schulz scalar map `φ₅(s) = s(15 - 10 s² + 3 s⁴)/8`. -/
noncomputable def nsFlat5 (s : ℝ) : ℝ := nsScalar (15 / 8) (-5 / 4) (3 / 8) s

lemma nsFlat5_eq (s : ℝ) : nsFlat5 s = s * (15 - 10 * s ^ 2 + 3 * s ^ 4) / 8 := by
  unfold nsFlat5 nsScalar; ring

lemma nsFlat5_one_sub (s : ℝ) :
    1 - nsFlat5 s = (1 - s) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / 8 := by
  rw [nsFlat5_eq]; ring

/-- **O04 Theorem 3 (Maximally-Flat Quintic Newton-Schulz Exact Cubic Convergence)**:
1. Exact factorization `1 - φ₅(s) = (1 - s)³ (3 s² + 9 s + 8) / 8`;
2. `[0, 1]` monotone invariance (`s ≤ φ₅(s) ≤ 1`);
3. Exact triply-exponential cubic convergence on `[1/2, 1]`:
   `0 ≤ 1 - φ₅^[k](s) ≤ (1/2) * (2 * (1 - s))^(3^k)`. -/
theorem nsFlat5_cubic_convergence :
    (∀ s : ℝ, 1 - nsFlat5 s = (1 - s) ^ 3 * (3 * s ^ 2 + 9 * s + 8) / 8) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ nsFlat5 s ∧ nsFlat5 s ≤ 1) ∧
    (∀ s : ℝ, 1 / 2 ≤ s → s ≤ 1 → ∀ k : ℕ,
      0 ≤ 1 - nsFlat5^[k] s ∧
      1 - nsFlat5^[k] s ≤ (1 / 2) * (2 * (1 - s)) ^ (3 ^ k)) := by
  have hstep : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → s ≤ nsFlat5 s ∧ nsFlat5 s ≤ 1 := fun s h0 h1 => by
    constructor
    · rw [nsFlat5_eq]
      have hfac : 15 - 10 * s ^ 2 + 3 * s ^ 4 - 8 = (1 - s ^ 2) * (7 - 3 * s ^ 2) := by ring
      have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
      have h7s : 0 ≤ 7 - 3 * s ^ 2 := by nlinarith
      have hge8 : 8 ≤ 15 - 10 * s ^ 2 + 3 * s ^ 4 := by
        linarith [mul_nonneg h1s h7s]
      nlinarith
    · have hfac := nsFlat5_one_sub s
      have h3 : 0 ≤ (1 - s) ^ 3 := pow_nonneg (by linarith) 3
      have hq : 0 ≤ 3 * s ^ 2 + 9 * s + 8 := by nlinarith
      linarith [div_nonneg (mul_nonneg h3 hq) (by norm_num : (0 : ℝ) ≤ 8)]
  have hmem : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ k : ℕ, s ≤ nsFlat5^[k] s ∧ nsFlat5^[k] s ≤ 1 := by
    intro s h0 h1 k
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hst := hstep (nsFlat5^[k] s) (le_trans h0 ih.1) ih.2
      exact ⟨le_trans ih.1 hst.1, hst.2⟩
  refine ⟨nsFlat5_one_sub, hstep, fun s hlo hhi k => ?_⟩
  induction k with
  | zero => simp; linarith
  | succ k ih =>
    have hk := hmem s (by linarith) hhi k
    rw [Function.iterate_succ_apply']
    have hfac := nsFlat5_one_sub (nsFlat5^[k] s)
    have he_nn : 0 ≤ 1 - nsFlat5^[k] s := ih.1
    have hq_nn : 0 ≤ 3 * (nsFlat5^[k] s) ^ 2 + 9 * nsFlat5^[k] s + 8 := by nlinarith [hk.1]
    have hq_le : 3 * (nsFlat5^[k] s) ^ 2 + 9 * nsFlat5^[k] s + 8 ≤ 20 := by
      nlinarith [hk.1, hk.2]
    constructor
    · linarith [div_nonneg (mul_nonneg (pow_nonneg he_nn 3) hq_nn) (by norm_num : (0 : ℝ) ≤ 8)]
    · have hle : 1 - nsFlat5 (nsFlat5^[k] s) ≤ (5 / 2) * (1 - nsFlat5^[k] s) ^ 3 := by
        rw [hfac]; nlinarith [pow_nonneg he_nn 3]
      have hcube : (1 - nsFlat5^[k] s) ^ 3 ≤
          ((1 / 2) * (2 * (1 - s)) ^ (3 ^ k)) ^ 3 :=
        pow_le_pow_left₀ he_nn ih.2 3
      have hpow : ((2 * (1 - s)) ^ (3 ^ k)) ^ 3 = (2 * (1 - s)) ^ (3 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      calc 1 - nsFlat5 (nsFlat5^[k] s)
          ≤ (5 / 2) * (1 - nsFlat5^[k] s) ^ 3 := hle
        _ ≤ (5 / 2) * ((1 / 2) * (2 * (1 - s)) ^ (3 ^ k)) ^ 3 := by linarith
        _ = (5 / 16) * ((2 * (1 - s)) ^ (3 ^ k)) ^ 3 := by ring
        _ ≤ (1 / 2) * ((2 * (1 - s)) ^ (3 ^ k)) ^ 3 := by
            have hnn : 0 ≤ ((2 * (1 - s)) ^ (3 ^ k)) ^ 3 :=
              pow_nonneg (pow_nonneg (by linarith) _) 3
            linarith
        _ = (1 / 2) * (2 * (1 - s)) ^ (3 ^ (k + 1)) := by rw [hpow]

/-! ### 4. Keller Jordan's Real-World Muon Quintic (`3.4445, -4.7750, 2.0315`) -/

/-- Keller Jordan's Muon Newton-Schulz quintic polynomial
`φ_J(s) = 3.4445 s - 4.7750 s³ + 2.0315 s⁵`. -/
noncomputable def nsJordan (s : ℝ) : ℝ :=
  nsScalar (6889 / 2000) (-191 / 40) (4063 / 2000) s

lemma deriv_nsJordan (s : ℝ) :
    deriv nsJordan s = 6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 :=
  deriv_nsScalar _ _ _ s

lemma hasDerivAt_nsJordan (s : ℝ) :
    HasDerivAt nsJordan
      (6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4) s :=
  hasDerivAt_nsScalar _ _ _ s

/-- `nsJordan` is strictly increasing on `[0, 11/20]` (`[0, 0.55]`). -/
lemma nsJordan_monotoneOn_0_55 : MonotoneOn nsJordan (Set.Icc 0 (11 / 20)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_nsScalar _ _ _).continuousOn
    (fun s _ => (hasDerivAt_nsJordan s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [deriv_nsJordan]
  have hs_lo : 0 ≤ s := (interior_subset hs).1
  have hs_hi : s ≤ 11 / 20 := (interior_subset hs).2
  have hx_hi : s ^ 2 ≤ ((11 : ℝ) / 20) ^ 2 := by nlinarith
  have hfac : 6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 =
      (5 * (4063 / 2000)) * (s ^ 2 - (11 / 20) ^ 2) ^ 2 +
      ((10 * (4063 / 2000)) * (11 / 20) ^ 2 + 3 * (-191 / 40)) * (s ^ 2 - (11 / 20) ^ 2) +
      (6889 / 2000 + 3 * (-191 / 40) * (11 / 20) ^ 2 + 5 * (4063 / 2000) * (11 / 20) ^ 4) := by ring
  rw [hfac]
  have h0 : 0 ≤ (5 * (4063 / 2000 : ℝ)) * (s ^ 2 - (11 / 20) ^ 2) ^ 2 := by positivity
  have h1 : 0 ≤ ((10 * (4063 / 2000 : ℝ)) * (11 / 20) ^ 2 + 3 * (-191 / 40)) *
      (s ^ 2 - (11 / 20) ^ 2) := by
    have hc : (10 * (4063 / 2000 : ℝ)) * (11 / 20) ^ 2 + 3 * (-191 / 40) ≤ 0 := by norm_num
    nlinarith
  have h2 : (0 : ℝ) ≤ 6889 / 2000 + 3 * (-191 / 40) * (11 / 20) ^ 2 +
      5 * (4063 / 2000) * (11 / 20) ^ 4 := by norm_num
  linarith

/-- `nsJordan` is decreasing on `[17/25, 21/20]` (`[0.68, 1.05]`). -/
lemma nsJordan_antitoneOn_68_105 : AntitoneOn nsJordan (Set.Icc (17 / 25) (21 / 20)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (continuous_nsScalar _ _ _).continuousOn
    (fun s _ => (hasDerivAt_nsJordan s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [deriv_nsJordan]
  have hs_lo : (17 : ℝ) / 25 ≤ s := (interior_subset hs).1
  have hs_hi : s ≤ (21 : ℝ) / 20 := (interior_subset hs).2
  have hx_lo : ((17 : ℝ) / 25) ^ 2 ≤ s ^ 2 := by nlinarith
  have hx_hi : s ^ 2 ≤ ((21 : ℝ) / 20) ^ 2 := by nlinarith
  -- Convex quadratic in x = s² is negative at both endpoints (17/25)² and (21/20)²
  nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) (sub_nonneg.mpr hx_hi)]

/-- `nsJordan` is increasing on `[1051/1000, 6/5]` (`[1.051, 1.20]`). -/
lemma nsJordan_monotoneOn_1051_120 : MonotoneOn nsJordan (Set.Icc (1051 / 1000) (6 / 5)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (continuous_nsScalar _ _ _).continuousOn
    (fun s _ => (hasDerivAt_nsJordan s).differentiableAt.differentiableWithinAt)
    (fun s hs => ?_)
  rw [deriv_nsJordan]
  have hs_lo : (1051 : ℝ) / 1000 ≤ s := (interior_subset hs).1
  have hx_lo : ((1051 : ℝ) / 1000) ^ 2 ≤ s ^ 2 := by nlinarith
  have hfac : 6889 / 2000 + 3 * (-191 / 40) * s ^ 2 + 5 * (4063 / 2000) * s ^ 4 =
      (5 * (4063 / 2000)) * (s ^ 2 - (1051 / 1000) ^ 2) ^ 2 +
      ((10 * (4063 / 2000)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40)) *
        (s ^ 2 - (1051 / 1000) ^ 2) +
      (6889 / 2000 + 3 * (-191 / 40) * (1051 / 1000) ^ 2 +
        5 * (4063 / 2000) * (1051 / 1000) ^ 4) := by ring
  rw [hfac]
  have h0 : 0 ≤ (5 * (4063 / 2000 : ℝ)) * (s ^ 2 - (1051 / 1000) ^ 2) ^ 2 := by positivity
  have h1 : 0 ≤ ((10 * (4063 / 2000 : ℝ)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40)) *
      (s ^ 2 - (1051 / 1000) ^ 2) := by
    have hc : 0 ≤ (10 * (4063 / 2000 : ℝ)) * (1051 / 1000) ^ 2 + 3 * (-191 / 40) := by norm_num
    nlinarith
  have h2 : (0 : ℝ) ≤ 6889 / 2000 + 3 * (-191 / 40) * (1051 / 1000) ^ 2 +
      5 * (4063 / 2000) * (1051 / 1000) ^ 4 := by norm_num
  linarith

/-- **O04 Theorem 4a (Exact Spectral Trapping Interval for Jordan's Real-World Muon Quintic)**:
For ALL `s ∈ [17/25, 6/5]` (`[0.68, 1.20]`), `nsJordan s ∈ [17/25, 6/5]`, and therefore by
induction EVERY iterate `nsJordan^[k] s` stays trapped inside `[17/25, 6/5]` forever! -/
theorem nsJordan_maps_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) :
    17 / 25 ≤ nsJordan s ∧ nsJordan s ≤ 6 / 5 := by
  by_cases h1 : s ≤ 21 / 20
  · have hlow := nsJordan_antitoneOn_68_105 ⟨hlo, h1⟩ ⟨by norm_num, le_rfl⟩ h1
    have hupp := nsJordan_antitoneOn_68_105 ⟨le_rfl, by norm_num⟩ ⟨hlo, h1⟩ hlo
    have hv_lo : (17 : ℝ) / 25 ≤ nsJordan (21 / 20) := by unfold nsJordan nsScalar; norm_num
    have hv_hi : nsJordan (17 / 25) ≤ (6 : ℝ) / 5 := by unfold nsJordan nsScalar; norm_num
    exact ⟨le_trans hv_lo hlow, le_trans hupp hv_hi⟩
  · push_neg at h1
    by_cases h2 : s ≤ 1051 / 1000
    · -- Tiny 0.001 window around the minimum s ≈ 1.050136: bound derivative directly on [1.05, 1.051]
      have hmin_bound : ∀ t ∈ Set.Icc ((21 : ℝ) / 20) (1051 / 1000),
          -(3 / 1000) ≤ deriv nsJordan t ∧ deriv nsJordan t ≤ 1 := fun t ht => by
        rw [deriv_nsJordan]
        have hx_lo : ((21 : ℝ) / 20) ^ 2 ≤ t ^ 2 := by nlinarith [ht.1]
        have hx_hi : t ^ 2 ≤ ((1051 : ℝ) / 1000) ^ 2 := by nlinarith [ht.1, ht.2]
        constructor
        · have hfac : 6889 / 2000 + 3 * (-191 / 40) * t ^ 2 + 5 * (4063 / 2000) * t ^ 4 =
              (5 * (4063 / 2000)) * (t ^ 2 - (21 / 20) ^ 2) ^ 2 +
              ((10 * (4063 / 2000)) * (21 / 20) ^ 2 + 3 * (-191 / 40)) *
                (t ^ 2 - (21 / 20) ^ 2) +
              (6889 / 2000 + 3 * (-191 / 40) * (21 / 20) ^ 2 +
                5 * (4063 / 2000) * (21 / 20) ^ 4) := by ring
          rw [hfac]
          have h0 : 0 ≤ (5 * (4063 / 2000 : ℝ)) * (t ^ 2 - (21 / 20) ^ 2) ^ 2 := by positivity
          have h1' : 0 ≤ ((10 * (4063 / 2000 : ℝ)) * (21 / 20) ^ 2 + 3 * (-191 / 40)) *
              (t ^ 2 - (21 / 20) ^ 2) := by
            have hc : 0 ≤ (10 * (4063 / 2000 : ℝ)) * (21 / 20) ^ 2 + 3 * (-191 / 40) := by norm_num
            nlinarith
          have h2' : -(3 / 1000 : ℝ) ≤ 6889 / 2000 + 3 * (-191 / 40) * (21 / 20) ^ 2 +
              5 * (4063 / 2000) * (21 / 20) ^ 4 := by norm_num
          linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) (sub_nonneg.mpr hx_hi)]
      have hlow_mvt : -(3 / 1000) * (s - 21 / 20) ≤ nsJordan s - nsJordan (21 / 20) := by
        have hmono : MonotoneOn (fun t => nsJordan t + (3 / 1000) * t)
            (Set.Icc (21 / 20) (1051 / 1000)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            ((continuous_nsScalar _ _ _).add (continuous_const.mul continuous_id)).continuousOn
            (fun t _ => ((hasDerivAt_nsJordan t).add
              ((hasDerivAt_id t).const_mul (3 / 1000))).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          have hdt : deriv (fun u => nsJordan u + (3 / 1000) * u) t =
              6889 / 2000 + 3 * (-191 / 40) * t ^ 2 + 5 * (4063 / 2000) * t ^ 4 + 3 / 1000 * 1 :=
            ((hasDerivAt_nsJordan t).add ((hasDerivAt_id t).const_mul (3 / 1000))).deriv
          rw [hdt]
          have hbd := (hmin_bound t (interior_subset ht)).1
          rw [deriv_nsJordan] at hbd
          linarith
        have h := hmono ⟨le_rfl, by norm_num⟩ ⟨h1.le, h2⟩ h1.le
        dsimp only at h
        linarith
      have hupp_mvt : nsJordan s - nsJordan (21 / 20) ≤ 1 * (s - 21 / 20) := by
        have hanti : AntitoneOn (fun t => nsJordan t - t)
            (Set.Icc (21 / 20) (1051 / 1000)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
            ((continuous_nsScalar _ _ _).sub continuous_id).continuousOn
            (fun t _ => ((hasDerivAt_nsJordan t).sub
              (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
            (fun t ht => ?_)
          have hdt : deriv (fun u => nsJordan u - u) t =
              6889 / 2000 + 3 * (-191 / 40) * t ^ 2 + 5 * (4063 / 2000) * t ^ 4 - 1 :=
            ((hasDerivAt_nsJordan t).sub (hasDerivAt_id t)).deriv
          rw [hdt]
          have hbd := (hmin_bound t (interior_subset ht)).2
          rw [deriv_nsJordan] at hbd
          linarith
        have h := hanti ⟨le_rfl, by norm_num⟩ ⟨h1.le, h2⟩ h1.le
        dsimp only at h
        linarith
      have hv_lo : (17 : ℝ) / 25 + 1 / 1000 ≤ nsJordan (21 / 20) := by
        unfold nsJordan nsScalar; norm_num
      have hv_hi : nsJordan (21 / 20) ≤ (6 : ℝ) / 5 - 1 / 10 := by
        unfold nsJordan nsScalar; norm_num
      constructor <;> linarith
    · push_neg at h2
      have hlow := nsJordan_monotoneOn_1051_120 ⟨le_rfl, by norm_num⟩ ⟨h2.le, hhi⟩ h2.le
      have hupp := nsJordan_monotoneOn_1051_120 ⟨h2.le, hhi⟩ ⟨by norm_num, le_rfl⟩ hhi
      have hv_lo : (17 : ℝ) / 25 ≤ nsJordan (1051 / 1000) := by unfold nsJordan nsScalar; norm_num
      have hv_hi : nsJordan (6 / 5) ≤ (6 : ℝ) / 5 := by unfold nsJordan nsScalar; norm_num
      exact ⟨le_trans hv_lo hlow, le_trans hupp hv_hi⟩

theorem nsJordan_iter_mem_trap {s : ℝ} (hlo : 17 / 25 ≤ s) (hhi : s ≤ 6 / 5) (k : ℕ) :
    17 / 25 ≤ nsJordan^[k] s ∧ nsJordan^[k] s ≤ 6 / 5 := by
  induction k with
  | zero => exact ⟨hlo, hhi⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact nsJordan_maps_trap ih.1 ih.2

/-- **O04 Theorem 4b (Non-Convergence to `1` & Repelling Interior Fixed Point)**:
Jordan's Muon quintic intentionally sacrifices exact fixed-point convergence at `s = 1`
(`φ_J(1) = 701/1000 ≠ 1`), and its unique interior fixed point `r* ∈ (0.86, 0.88)` is strictly
repelling (`deriv φ_J r* < -3/2`). -/
theorem nsJordan_repelling_fixed_point :
    nsJordan 1 = 701 / 1000 ∧ nsJordan 1 ≠ 1 ∧
    ∃ r : ℝ, 86 / 100 < r ∧ r < 88 / 100 ∧
      nsJordan r = r ∧ deriv nsJordan r < -3 / 2 := by
  have hone : nsJordan 1 = 701 / 1000 := by unfold nsJordan nsScalar; norm_num
  have hne1 : nsJordan 1 ≠ 1 := by rw [hone]; norm_num
  let f : ℝ → ℝ := fun s => nsJordan s - s
  have hf_cont : ContinuousOn f (Set.Icc (86 / 100) (88 / 100)) :=
    ((continuous_nsScalar _ _ _).sub continuous_id).continuousOn
  have hf_lo : 0 < f (86 / 100) := by dsimp only [f]; unfold nsJordan nsScalar; norm_num
  have hf_hi : f (88 / 100) < 0 := by dsimp only [f]; unfold nsJordan nsScalar; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f (88 / 100)) (f (86 / 100)) := ⟨hf_hi.le, hf_lo.le⟩
  rcases intermediate_value_Icc' (by norm_num : (86 : ℝ) / 100 ≤ 88 / 100) hf_cont h0_mem with
    ⟨r, hr, hfr⟩
  have hne_lo : r ≠ 86 / 100 := by intro h; subst h; linarith
  have hne_hi : r ≠ 88 / 100 := by intro h; subst h; linarith
  have hr_lo : (86 : ℝ) / 100 < r := lt_of_le_of_ne hr.1 hne_lo.symm
  have hr_hi : r < (88 : ℝ) / 100 := lt_of_le_of_ne hr.2 hne_hi
  have hderiv : deriv nsJordan r < -3 / 2 := by
    rw [deriv_nsJordan]
    have hx_lo : ((86 : ℝ) / 100) ^ 2 ≤ r ^ 2 := by nlinarith
    have hx_hi : r ^ 2 ≤ ((88 : ℝ) / 100) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx_lo) (sub_nonneg.mpr hx_hi)]
  exact ⟨hone, hne1, r, hr_lo, hr_hi, sub_eq_zero.mp hfr, hderiv⟩

/-- **O04 Theorem 4c (Scaled `E08` Spectral-Norm Envelope for Approximate Muon)**:
If every approximate polar step `P_k` satisfies `SpecLe (P_k) B`, then under
`W_{k+1} = (1 - η λ) W_k + η P_k` (`0 < η, 0 < λ, η λ ≤ 1`),
`‖W_k‖_op ≤ B/λ + (1 - η λ)^k (‖W_0‖_op - B/λ)` (generalizing `E08.specLe_muon_envelope`,
giving `6 / (5 λ)` for Jordan's Muon quintic!). -/
theorem specLe_approx_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ B η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) B)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (B / lam + (1 - η * lam) ^ k * (s₀ - B / lam)) := by
  intro k
  induction k with
  | zero => simpa using hW₀
  | succ k ih =>
    rw [hstep k]
    have h1 : SpecLe ((1 - η * lam) • W k)
        ((1 - η * lam) * (B / lam + (1 - η * lam) ^ k * (s₀ - B / lam))) := by
      have h := specLe_smul (1 - η * lam) ih
      rwa [abs_of_nonneg (by linarith)] at h
    have h2 : SpecLe (η • P k) (η * B) := by
      have h := specLe_smul η (hP k)
      rwa [abs_of_pos hη] at h
    have hsum := specLe_add h1 h2
    have heq : (1 - η * lam) * (B / lam + (1 - η * lam) ^ k * (s₀ - B / lam)) + η * B =
        B / lam + (1 - η * lam) ^ (k + 1) * (s₀ - B / lam) := by
      field_simp [hlam.ne']
      ring
    rwa [heq] at hsum

/-- **O04 Theorem 4d (`O02` + `E08` Jordan Muon Guarantee)**:
For any square gradient `G` with `IsPolarDecomp G P S` whose singular values lie in `[17/25, 6/5]`
and any iteration count `k : ℕ`, the Jordan Newton-Schulz iterate `X_k` satisfies:
1. Uniform spectral-norm envelope `SpecLe X_k (6/5)`;
2. Guaranteed Muon steepest-descent progress `(17/25) * frobInner G P ≤ frobInner G X_k ≤ (6/5) * frobInner G P`;
3. Bounded polar Frobenius error `frobInner (X_k - P) (X_k - P) ≤ (Fintype.card n : ℝ) * (8/25)^2`. -/
theorem nsJordan_muon_descent_guarantee {n : Type*} [Fintype n] [DecidableEq n]
    {G P S : Matrix n n ℝ} (hpol : IsPolarDecomp G P S)
    {U : Matrix n n ℝ} {σ : n → ℝ}
    (hspec : S = U * Matrix.diagonal σ * Uᵀ) (hU2 : Uᵀ * U = 1)
    (hσ : ∀ i : n, 17 / 25 ≤ σ i ∧ σ i ≤ 6 / 5) (k : ℕ) :
    let Xk := nsIter (6889 / 2000) (-191 / 40) (4063 / 2000) k G
    SpecLe Xk (6 / 5) ∧
    (17 / 25) * frobInner G P ≤ frobInner G Xk ∧
    frobInner G Xk ≤ (6 / 5) * frobInner G P ∧
    frobInner (Xk - P) (Xk - P) ≤ (Fintype.card n : ℝ) * (8 / 25) ^ 2 := by
  intro Xk
  rcases nsIter_polar_metrics hpol with ⟨U', σ', _, hU'2, hσ'_pos, hspec', hmet⟩
  -- Transfer spectrum inclusion [17/25, 6/5] from (U, σ) to (U', σ') via quadratic form of S
  have hσ'_trap : ∀ i : n, 17 / 25 ≤ σ' i ∧ σ' i ≤ 6 / 5 := fun i => by
    let e : n → ℝ := fun j => U' j i
    have he_norm : dotProduct e e = 1 := by
      have h := congrArg (fun M : Matrix n n ℝ => M i i) hU'2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, e] using h
    have hSe : dotProduct e (S.mulVec e) = σ' i := by
      have hSU' : S * U' = U' * Matrix.diagonal σ' := by
        calc S * U' = (U' * Matrix.diagonal σ' * U'ᵀ) * U' := by rw [hspec']
          _ = U' * Matrix.diagonal σ' * (U'ᵀ * U') := by simp only [Matrix.mul_assoc]
          _ = U' * Matrix.diagonal σ' := by rw [hU'2, Matrix.mul_one]
      have hmul : S.mulVec e = σ' i • e := by
        ext j
        have h := congrArg (fun M : Matrix n n ℝ => M j i) hSU'
        simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, e, mul_comm] using h
      rw [hmul, dotProduct_smul, he_norm, smul_eq_mul, mul_one]
    set w : n → ℝ := Uᵀ.mulVec e
    have hU1 : U * Uᵀ = 1 := Matrix.mul_eq_one_comm.mp hU2
    have hw_norm : dotProduct w w = 1 := by
      rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hU1,
        Matrix.one_mulVec, he_norm]
    have hSw : dotProduct e (S.mulVec e) = ∑ j : n, σ j * w j ^ 2 := by
      rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_mulVec_transpose]
      simp only [w, dotProduct, Matrix.mulVec_diagonal]
      congr 1; funext j; ring
    have hw_sum : ∑ j : n, w j ^ 2 = 1 := by
      simpa only [dotProduct, sq] using hw_norm
    constructor
    · calc (17 : ℝ) / 25 = (17 / 25) * ∑ j : n, w j ^ 2 := by rw [hw_sum, mul_one]
        _ = ∑ j : n, (17 / 25) * w j ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ j : n, σ j * w j ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hσ j).1 (sq_nonneg _)
        _ = σ' i := by rw [← hSw, hSe]
    · calc σ' i = ∑ j : n, σ j * w j ^ 2 := by rw [← hSe, hSw]
        _ ≤ ∑ j : n, (6 / 5) * w j ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hσ j).2 (sq_nonneg _)
        _ = (6 / 5) * ∑ j : n, w j ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = 6 / 5 := by rw [hw_sum, mul_one]
  have hmk := hmet (6889 / 2000) (-191 / 40) (4063 / 2000) k
  have hiter_trap : ∀ i : n, 17 / 25 ≤ nsJordan^[k] (σ' i) ∧ nsJordan^[k] (σ' i) ≤ 6 / 5 :=
    fun i => nsJordan_iter_mem_trap (hσ'_trap i).1 (hσ'_trap i).2 k
  have hspec_bd : SpecLe Xk (6 / 5) :=
    hmk.2.2.2.2 (6 / 5) (by norm_num) fun i => by
      have hi := hiter_trap i
      change |nsJordan^[k] (σ' i)| ≤ 6 / 5
      rw [abs_of_nonneg (by linarith [hi.1])]
      exact hi.2
  have hGP : frobInner G P = ∑ i : n, σ' i := by
    rw [(frobInner_le_trace_of_isPolarDecomp_specLe hpol).2.1, hspec',
      Matrix.trace_mul_cycle, hU'2, Matrix.one_mul, Matrix.trace_diagonal]
  have hlow : (17 / 25) * frobInner G P ≤ frobInner G Xk := by
    rw [hGP, hmk.2.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hiter_trap i
    have hpos := hσ'_pos i
    change (17 / 25) * σ' i ≤ σ' i * nsJordan^[k] (σ' i)
    nlinarith
  have hupp : frobInner G Xk ≤ (6 / 5) * frobInner G P := by
    rw [hGP, hmk.2.1, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hiter_trap i
    have hpos := hσ'_pos i
    change σ' i * nsJordan^[k] (σ' i) ≤ (6 / 5) * σ' i
    nlinarith
  have herr : frobInner (Xk - P) (Xk - P) ≤ (Fintype.card n : ℝ) * (8 / 25) ^ 2 := by
    rw [hmk.2.2.2.1]
    calc ∑ i : n, (nsJordan^[k] (σ' i) - 1) ^ 2
        ≤ ∑ _i : n, (8 / 25 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
            have hi := hiter_trap i
            nlinarith
      _ = (Fintype.card n : ℝ) * (8 / 25) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hspec_bd, hlow, hupp, herr⟩

/-! ### 5. 5-Step Small-Singular-Value Acceleration Witness (`s₀ = 1/100`) -/

/-- **O04 Theorem 5 (Why Real-World Muon Uses Jordan's Non-Monotone Quintic)**:
Starting from a small singular value `s₀ = 1/100`:
- After 5 steps, cubic Newton-Schulz is still `< 1/10` (`≈ 0.0758`);
- After 5 steps, maximally-flat quintic Newton-Schulz is still `< 1/4` (`≈ 0.2285`);
- Yet Jordan's Muon quintic enters the `[17/25, 6/5]` (`[0.68, 1.20]`) spectral trap by step 4
  and remains trapped inside `[17/25, 6/5]` for ALL `k ≥ 4` (in particular `k = 5`, `≈ 0.6989`)! -/
theorem ns_five_step_acceleration_witness :
    nsCubic^[5] (1 / 100) < 1 / 10 ∧
    nsFlat5^[5] (1 / 100) < 1 / 4 ∧
    (∀ k : ℕ, 4 ≤ k → 17 / 25 ≤ nsJordan^[k] (1 / 100) ∧ nsJordan^[k] (1 / 100) ≤ 6 / 5) := by
  have hcub_unit : ∀ k : ℕ, 0 < nsCubic^[k] (1 / 100) ∧ nsCubic^[k] (1 / 100) ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hst := nsCubic_convergence_and_threshold.2.1 _ ih.1 ih.2
      exact ⟨lt_of_lt_of_le ih.1 hst.1, hst.2⟩
  have hcub_mem : ∀ k : ℕ, nsCubic^[k] (1 / 100) ≤ (3 / 2) ^ k * (1 / 100) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk := hcub_unit k
      rw [Function.iterate_succ_apply']
      have hsq_step : nsCubic (nsCubic^[k] (1 / 100)) ≤ (3 / 2) * nsCubic^[k] (1 / 100) := by
        rw [nsCubic_eq]; nlinarith [sq_nonneg (nsCubic^[k] (1 / 100)), hk.1]
      calc nsCubic (nsCubic^[k] (1 / 100))
          ≤ (3 / 2) * nsCubic^[k] (1 / 100) := hsq_step
        _ ≤ (3 / 2) * ((3 / 2) ^ k * (1 / 100)) := by linarith
        _ = (3 / 2) ^ (k + 1) * (1 / 100) := by rw [pow_succ]; ring
  have hcub5 : nsCubic^[5] (1 / 100) < 1 / 10 := by
    have h := hcub_mem 5
    norm_num at h ⊢
    linarith
  have hflat_unit : ∀ k : ℕ, 0 ≤ nsFlat5^[k] (1 / 100) ∧ nsFlat5^[k] (1 / 100) ≤ 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hst := nsFlat5_cubic_convergence.2.1 _ ih.1 ih.2
      exact ⟨le_trans ih.1 hst.1, hst.2⟩
  have hflat_bd : ∀ k : ℕ, nsFlat5^[k] (1 / 100) ≤ (15 / 8) ^ k * (1 / 100) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk := hflat_unit k
      rw [Function.iterate_succ_apply']
      have hstep : nsFlat5 (nsFlat5^[k] (1 / 100)) ≤ (15 / 8) * nsFlat5^[k] (1 / 100) := by
        rw [nsFlat5_eq]
        have hsq_le : (nsFlat5^[k] (1 / 100)) ^ 2 ≤ 1 := by nlinarith [hk.1, hk.2]
        have hpoly : 15 - 10 * (nsFlat5^[k] (1 / 100)) ^ 2 +
            3 * (nsFlat5^[k] (1 / 100)) ^ 4 ≤ 15 := by
          nlinarith [sq_nonneg (nsFlat5^[k] (1 / 100)), hsq_le]
        nlinarith [hk.1]
      calc nsFlat5 (nsFlat5^[k] (1 / 100))
          ≤ (15 / 8) * nsFlat5^[k] (1 / 100) := hstep
        _ ≤ (15 / 8) * ((15 / 8) ^ k * (1 / 100)) := by linarith
        _ = (15 / 8) ^ (k + 1) * (1 / 100) := by rw [pow_succ]; ring
  have hflat5 : nsFlat5^[5] (1 / 100) < 1 / 4 := by
    have h := hflat_bd 5
    norm_num at h ⊢
    linarith
  have hj1_lo : (3 : ℝ) / 100 ≤ nsJordan (1 / 100) := by unfold nsJordan nsScalar; norm_num
  have hj1_hi : nsJordan (1 / 100) ≤ 4 / 100 := by unfold nsJordan nsScalar; norm_num
  have hj2_lo : (1 : ℝ) / 10 ≤ nsJordan^[2] (1 / 100) := by
    change 1 / 10 ≤ nsJordan (nsJordan (1 / 100))
    have hm := nsJordan_monotoneOn_0_55 ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hj1_lo
    have hv : (1 : ℝ) / 10 ≤ nsJordan (3 / 100) := by unfold nsJordan nsScalar; norm_num
    exact le_trans hv hm
  have hj2_hi : nsJordan^[2] (1 / 100) ≤ 14 / 100 := by
    change nsJordan (nsJordan (1 / 100)) ≤ 14 / 100
    have hm := nsJordan_monotoneOn_0_55 ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hj1_hi
    have hv : nsJordan (4 / 100) ≤ 14 / 100 := by unfold nsJordan nsScalar; norm_num
    exact le_trans hm hv
  have hj3_lo : (33 : ℝ) / 100 ≤ nsJordan^[3] (1 / 100) := by
    change 33 / 100 ≤ nsJordan (nsJordan^[2] (1 / 100))
    have hm := nsJordan_monotoneOn_0_55 ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hj2_lo
    have hv : (33 : ℝ) / 100 ≤ nsJordan (1 / 10) := by unfold nsJordan nsScalar; norm_num
    exact le_trans hv hm
  have hj3_hi : nsJordan^[3] (1 / 100) ≤ 47 / 100 := by
    change nsJordan (nsJordan^[2] (1 / 100)) ≤ 47 / 100
    have hm := nsJordan_monotoneOn_0_55 ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hj2_hi
    have hv : nsJordan (14 / 100) ≤ 47 / 100 := by unfold nsJordan nsScalar; norm_num
    exact le_trans hm hv
  have hj4_lo : (17 : ℝ) / 25 ≤ nsJordan^[4] (1 / 100) := by
    change 17 / 25 ≤ nsJordan (nsJordan^[3] (1 / 100))
    have hm := nsJordan_monotoneOn_0_55 ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hj3_lo
    have hv : (17 : ℝ) / 25 ≤ nsJordan (33 / 100) := by unfold nsJordan nsScalar; norm_num
    exact le_trans hv hm
  have hj4_hi : nsJordan^[4] (1 / 100) ≤ 6 / 5 := by
    change nsJordan (nsJordan^[3] (1 / 100)) ≤ 6 / 5
    have hm := nsJordan_monotoneOn_0_55 ⟨by linarith, by linarith⟩
      ⟨by norm_num, by norm_num⟩ hj3_hi
    have hv : nsJordan (47 / 100) ≤ 6 / 5 := by unfold nsJordan nsScalar; norm_num
    exact le_trans hm hv
  have hj_all : ∀ k : ℕ, 4 ≤ k →
      17 / 25 ≤ nsJordan^[k] (1 / 100) ∧ nsJordan^[k] (1 / 100) ≤ 6 / 5 := by
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact nsJordan_iter_mem_trap hj4_lo hj4_hi j
  exact ⟨hcub5, hflat5, hj_all⟩

end TheoryLab.NNSubRiemannian
