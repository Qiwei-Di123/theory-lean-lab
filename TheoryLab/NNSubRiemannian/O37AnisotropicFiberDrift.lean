import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.O27AnisotropicSGDDiffusion
import TheoryLab.Support.ProductAzuma

/-!
# O37 (P0 Flagship #2, Stage 1): Anisotropic Label-Noise Fiber Drift & Holonomy Activation

Formalizes Stage 1 of Flagship Conjecture **O37** from `topics/01_nn_subriemannian/CONJECTURES.md`
(reusing `SubmersionBase`, `C04`, `C05`, and `O27` [`O39`]):

For a realization `Φ : E → EuclideanSpace ℝ (Fin N)`, tangent NTK matrix `K_z` (`K_{ij} = K_z^{(2)}(e_i, e_j)`),
symmetric noise covariance `Σ`, and continuous-time Lyapunov solution `K_z Q_z + Q_z K_z = Σ`,
this module exports individually named, reusable mathematical primitives:

1. `lyap_sol_unique_of_spd` & `lyap_sol_symm_of_spd`:
   For any symmetric positive-definite `K` (`O39.IsSPDMat K`), the continuous Lyapunov equation
   `K Q + Q K = Σ` has at most one solution (proved via `K`'s orthonormal eigenbasis & `O39`),
   and when `Σ` is symmetric, every solution `Q` is automatically symmetric (`Qᵀ = Q`).
2. `lyap_commutator_eq_zero_iff`:
   `[K, Q] = 0 ↔ [K, Σ] = 0` for SPD `K` and `K Q + Q K = Σ` (exact non-commutativity bridge!).
3. `anisotropic_fiber_drift_decomp` (+ `anisotropic_fiber_drift_decomp_ntk`):
   Exact decomposition of the effective vertical fiber drift:
   `-∑_{i,j} (K Q)_{ij} S_z(e_i, e_j) = -(1/2) ∑_{i,j} Σ_{ij} S_z⁺(e_i, e_j) - (1/2) ∑_{i,j} [K, Q]_{ij} S_z⁻(e_i, e_j)`.
   In particular, anisotropic non-commuting covariance `[K, Σ] ≠ 0` directly activates the skew
   holonomy tensor `S_z⁻`!
4. `vertProj_gradient_trace_ntkMatrix`:
   `P_{V_z} ∇ tr(K_z) = 2 ∑_i S_z⁺(e_i, e_i)` for any `C²` map `Φ` at `z`.
5. `isotropic_fiber_drift_eq_neg_quarter_trace_grad`:
   For isotropic covariance `Σ = σ² I` and SPD `K = ntkMatrix Φ z` (under surjectivity of `DΦ(z)`),
   `Q = (σ² / 2) K⁻¹`, `[K, Q] = 0`, and the drift reduces exactly to
   `-(σ² / 4) • P_{V_z} ∇ tr(K_z)`.
6. `anisotropic_skew_activation_witness`:
   Concrete 2-output nonlinear gated network `Φ(x, y, z) = (2x + xz + yz, y)` on `ℝ³ → ℝ²`
   at `θ₀ = 0` with strictly PD anisotropic covariance `Σ = ![![8, 5], ![5, 4]]` vs equal-trace
   isotropic `Σ_iso = 6 I₂`: proves `K = diag(4, 1)` SPD, `Q = ![![1, 1], ![1, 2]]`,
   `[K, Q] = ![![0, 3], ![-3, 0]] ≠ 0`, `S⁻(e₀, e₁) = (1/2) e₂ ≠ 0`, skew drift `-(3/2) e₂ ≠ 0`,
   symmetric drift `-(21/2) e₂`, total anisotropic drift `-12 e₂`, `P_V ∇tr(K) = 4 e₂`, and
   isotropic drift `-6 e₂` (`-12 ≠ -6` and `-12 ≠ -21/2`).

Stage 2 (finite-step normalized momentum SGD confinement & high-probability tracking bound)
will deepen this same file.
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

open scoped ENNReal

namespace TheoryLab.NNSubRiemannian.O37

/-- Standard orthonormal basis vector `e_i` in `EuclideanSpace ℝ (Fin N)`. -/
def basisVec {N : ℕ} (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Pi.single i (1 : ℝ))

/-- Tangent NTK matrix `K_θ(i, j) = K_θ^{(2)}(e_i, e_j)` in the standard basis of `ℝ^N`. -/
noncomputable def ntkMatrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ntk2 Φ θ (basisVec i) (basisVec j)

/-- Effective vertical fiber drift `-∑_{i,j} (K Q)_{ij} S_θ(e_i, e_j)`. -/
noncomputable def anisoDrift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K Q : Matrix (Fin N) (Fin N) ℝ) : E :=
  -(∑ i : Fin N, ∑ j : Fin N,
      (K * Q) i j • vertCoupling Φ θ (basisVec i) (basisVec j))

/-- Symmetric coupling component `-(1/2) ∑_{i,j} Σ_{ij} S_θ⁺(e_i, e_j)`. -/
noncomputable def symmDrift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (SigmaM : Matrix (Fin N) (Fin N) ℝ) : E :=
  -(2⁻¹ : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
      SigmaM i j • vertCouplingPlus Φ θ (basisVec i) (basisVec j)

/-- Skew holonomy drift component `-(1/2) ∑_{i,j} [K, Q]_{ij} S_θ⁻(e_i, e_j)`. -/
noncomputable def skewDrift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K Q : Matrix (Fin N) (Fin N) ℝ) : E :=
  -(2⁻¹ : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
      (K * Q - Q * K) i j • vertCouplingMinus Φ θ (basisVec i) (basisVec j)

/-! ### Part 1: Lyapunov Uniqueness, Symmetry & Commutator Characterization -/

/-- Every real symmetric matrix `K` admits an orthonormal eigenbasis `(U, lam)` satisfying
`O39.IsOrthEigen K U lam`, and if `K` is SPD then every eigenvalue is strictly positive. -/
lemma isOrthEigen_pos_of_spd {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) :
    ∃ (U : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ),
      O39.IsOrthEigen K U lam ∧ ∀ i : Fin N, 0 < lam i := by
  have hHerm : K.IsHermitian := by
    change K.conjTranspose = K
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.1
  let U : Matrix (Fin N) (Fin N) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lam : Fin N → ℝ := hHerm.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hHerm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hHerm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hspec : K = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change K = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def,
      RCLike.ofReal_real_eq_id, Matrix.mul_assoc] using hs
  have hpos : ∀ i : Fin N, 0 < lam i := by
    intro i
    let vi : Fin N → ℝ := fun j => U j i
    have hvi_ne : vi ≠ 0 := by
      intro h0
      have hdiag := congrFun (congrFun hUTU i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
      have hsum0 : ∑ k : Fin N, U k i * U k i = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hk : U k i = 0 := congrFun h0 k
          simp [hk]
      linarith
    have hquad_pos := hK.2 vi hvi_ne
    have hcol : Uᵀ *ᵥ vi = Pi.single i (1 : ℝ) := by
      ext j
      have := congrFun (congrFun hUTU j) i
      simpa [vi, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    have hKvi : dotProduct vi (K *ᵥ vi) = lam i := by
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
      have hdiag : Matrix.diagonal lam *ᵥ (Pi.single i (1 : ℝ) : Fin N → ℝ) =
          lam i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
        ext j; by_cases hij : j = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hij]
      rw [hdiag, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have hUcol : dotProduct vi (U *ᵥ Pi.single i (1 : ℝ)) = 1 := by
        have hdot : dotProduct vi (U *ᵥ Pi.single i (1 : ℝ)) =
            dotProduct (Uᵀ *ᵥ vi) (Pi.single i (1 : ℝ)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        rw [hdot, hcol]
        simp [dotProduct, Pi.single_apply]
      rw [hUcol, mul_one]
    linarith
  exact ⟨U, lam, ⟨hUTU, hUUT, hspec⟩, hpos⟩

/-- **Lemma 1 (`lyap_sol_unique_of_spd`)**: For any SPD matrix `K`, the continuous Lyapunov
equation `K Q + Q K = Σ` has at most one solution (even among non-symmetric matrices). -/
theorem lyap_sol_unique_of_spd {N : ℕ} {K SigmaM Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K)
    (h₁ : K * Q₁ + Q₁ * K = SigmaM)
    (h₂ : K * Q₂ + Q₂ * K = SigmaM) :
    Q₁ = Q₂ := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, ⟨hUTU, hUUT, hspec⟩, hpos⟩
  have hdiff : K * (Q₁ - Q₂) + (Q₁ - Q₂) * K = 0 := by
    calc K * (Q₁ - Q₂) + (Q₁ - Q₂) * K
        = (K * Q₁ + Q₁ * K) - (K * Q₂ + Q₂ * K) := by noncomm_ring
      _ = 0 := by rw [h₁, h₂, sub_self]
  set D : Matrix (Fin N) (Fin N) ℝ := Uᵀ * (Q₁ - Q₂) * U
  have hdiag_eq : Matrix.diagonal lam * D + D * Matrix.diagonal lam = 0 := by
    have hconj : Uᵀ * (K * (Q₁ - Q₂) + (Q₁ - Q₂) * K) * U = 0 := by rw [hdiff]; simp
    have h1 : Uᵀ * K * (Q₁ - Q₂) * U = Matrix.diagonal lam * D := by
      rw [hspec]
      calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * (Q₁ - Q₂) * U
          = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * (Q₁ - Q₂) * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam * D := by rw [hUTU, Matrix.one_mul]
    have h2 : Uᵀ * ((Q₁ - Q₂) * K) * U = D * Matrix.diagonal lam := by
      rw [hspec]
      calc Uᵀ * ((Q₁ - Q₂) * (U * Matrix.diagonal lam * Uᵀ)) * U
          = (Uᵀ * (Q₁ - Q₂) * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = D * Matrix.diagonal lam := by rw [hUTU, Matrix.mul_one]
    have hadd : Uᵀ * (K * (Q₁ - Q₂) + (Q₁ - Q₂) * K) * U =
        Uᵀ * K * (Q₁ - Q₂) * U + Uᵀ * ((Q₁ - Q₂) * K) * U := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    rwa [hadd, h1, h2] at hconj
  have hD0 : D = 0 := by
    ext i j
    have hij := congrFun (congrFun hdiag_eq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply] at hij
    have hlam : lam i + lam j ≠ 0 := (add_pos (hpos i) (hpos j)).ne'
    have hmul : (lam i + lam j) * D i j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hlam
  have hsub0 : Q₁ - Q₂ = 0 := by
    calc Q₁ - Q₂ = (U * Uᵀ) * (Q₁ - Q₂) * (U * Uᵀ) := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]
      _ = U * D * Uᵀ := by simp only [D, Matrix.mul_assoc]
      _ = 0 := by rw [hD0]; simp
  exact sub_eq_zero.mp hsub0

/-- **Lemma 2 (`lyap_sol_symm_of_spd`)**: For SPD `K` and symmetric `Σ`, any solution `Q` of
`K Q + Q K = Σ` is automatically symmetric (`Qᵀ = Q`). -/
theorem lyap_sol_symm_of_spd {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q := by
  have hQt : K * Qᵀ + Qᵀ * K = SigmaM := by
    have htr := congrArg Matrix.transpose hQ
    simp only [Matrix.transpose_add, Matrix.transpose_mul, hK.1] at htr
    rw [show SigmaMᵀ = SigmaM from hSigmaM] at htr
    rwa [add_comm] at htr
  exact lyap_sol_unique_of_spd hK hQt hQ

/-- **Lemma 3 (`lyap_commutator_eq_zero_iff`)**: For SPD `K` and `K Q + Q K = Σ`,
the commutator `[K, Q]` vanishes iff `[K, Σ]` vanishes. -/
theorem lyap_commutator_eq_zero_iff {N : ℕ} {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hQ : K * Q + Q * K = SigmaM) :
    K * Q - Q * K = 0 ↔ K * SigmaM - SigmaM * K = 0 := by
  constructor
  · intro hcomm
    have hKQ : K * Q = Q * K := sub_eq_zero.mp hcomm
    calc K * SigmaM - SigmaM * K
        = K * (K * Q + Q * K) - (K * Q + Q * K) * K := by rw [hQ]
      _ = K * (K * Q) + K * (Q * K) - ((K * Q) * K + (Q * K) * K) := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = K * (Q * K) + K * (Q * K) - ((Q * K) * K + (Q * K) * K) := by rw [hKQ]
      _ = 0 := by rw [← Matrix.mul_assoc K Q K, hKQ, Matrix.mul_assoc]; noncomm_ring
  · intro hcomm
    have hlyap : K * (K * Q - Q * K) + (K * Q - Q * K) * K = 0 := by
      calc K * (K * Q - Q * K) + (K * Q - Q * K) * K
          = K * (K * Q + Q * K) - (K * Q + Q * K) * K := by noncomm_ring
        _ = K * SigmaM - SigmaM * K := by rw [hQ]
        _ = 0 := hcomm
    exact lyap_sol_unique_of_spd hK hlyap (by simp)

/-! ### Part 2: Exact Lyapunov-to-Holonomy Drift Decomposition -/

/-- **Theorem 1 (Flagship O37 Stage 1.1 — `anisotropic_fiber_drift_decomp`)**:
For any SPD matrix `K`, symmetric noise covariance `Σ`, and Lyapunov solution `K Q + Q K = Σ`:
1. `Q` is automatically symmetric (`Qᵀ = Q`);
2. The effective vertical fiber drift splits exactly into the symmetric coupling driven by `Σ`
   and the skew holonomy coupling driven by the commutator `[K, Q]`:
   `-∑_{i,j} (K Q)_{ij} S_z(e_i, e_j) = -(1/2) ∑_{i,j} Σ_{ij} S_z⁺(e_i, e_j) - (1/2) ∑_{i,j} [K, Q]_{ij} S_z⁻(e_i, e_j)`. -/
theorem anisotropic_fiber_drift_decomp
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E)
    {K SigmaM Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hSigmaM : O39.IsSymmMat SigmaM)
    (hQ : K * Q + Q * K = SigmaM) :
    O39.IsSymmMat Q ∧
    anisoDrift Φ z K Q = symmDrift Φ z SigmaM + skewDrift Φ z K Q := by
  have hQsym : O39.IsSymmMat Q := lyap_sol_symm_of_spd hK hSigmaM hQ
  refine ⟨hQsym, ?_⟩
  let S : Fin N → Fin N → E := fun i j => vertCoupling Φ z (basisVec i) (basisVec j)
  let Sp : Fin N → Fin N → E := fun i j => vertCouplingPlus Φ z (basisVec i) (basisVec j)
  let Sm : Fin N → Fin N → E := fun i j => vertCouplingMinus Φ z (basisVec i) (basisVec j)
  have hsplit_S : ∀ i j, S i j = Sp i j + Sm i j := by
    intro i j
    dsimp only [S, Sp, Sm, vertCouplingPlus, vertCouplingMinus]
    rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ, smul_smul]
    norm_num
  have hSp_sym : ∀ i j, Sp j i = Sp i j := by
    intro i j; dsimp only [Sp, vertCouplingPlus]; rw [add_comm]
  have hSm_anti : ∀ i j, Sm j i = -Sm i j := by
    intro i j; dsimp only [Sm, vertCouplingMinus]
    rw [show vertCoupling Φ z (basisVec j) (basisVec i) - vertCoupling Φ z (basisVec i) (basisVec j) =
      -(vertCoupling Φ z (basisVec i) (basisVec j) - vertCoupling Φ z (basisVec j) (basisVec i))
      by abel, smul_neg]
  have hKQ_tr : (K * Q)ᵀ = Q * K := by
    rw [Matrix.transpose_mul, hQsym, hK.1]
  have hsplit_KQ : ∀ i j, (K * Q) i j =
      (2⁻¹ : ℝ) * SigmaM i j + (2⁻¹ : ℝ) * (K * Q - Q * K) i j := by
    intro i j
    have hsum := congrFun (congrFun hQ i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hsum ⊢
    linarith
  have hcross1 : ∑ i : Fin N, ∑ j : Fin N, SigmaM i j • Sm i j = 0 := by
    have hneg : ∑ i : Fin N, ∑ j : Fin N, SigmaM i j • Sm i j =
        -(∑ i : Fin N, ∑ j : Fin N, SigmaM i j • Sm i j) := by
      calc ∑ i, ∑ j, SigmaM i j • Sm i j
          = ∑ j, ∑ i, SigmaM i j • Sm i j := Finset.sum_comm
        _ = ∑ i, ∑ j, SigmaM j i • Sm j i := rfl
        _ = ∑ i, ∑ j, -(SigmaM i j • Sm i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hsym : SigmaM j i = SigmaM i j := by
              have := congrFun (congrFun hSigmaM i) j
              simpa [Matrix.transpose_apply] using this
            rw [hsym, hSm_anti i j, smul_neg]
        _ = -(∑ i, ∑ j, SigmaM i j • Sm i j) := by simp [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • (∑ i : Fin N, ∑ j : Fin N, SigmaM i j • Sm i j) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hcross2 : ∑ i : Fin N, ∑ j : Fin N, (K * Q - Q * K) i j • Sp i j = 0 := by
    have hanti : ∀ i j, (K * Q - Q * K) j i = -(K * Q - Q * K) i j := by
      intro i j
      have htr : (K * Q - Q * K)ᵀ = -(K * Q - Q * K) := by
        rw [Matrix.transpose_sub, hKQ_tr, Matrix.transpose_mul, hK.1, hQsym]; abel
      have := congrFun (congrFun htr i) j
      simpa [Matrix.transpose_apply] using this
    have hneg : ∑ i : Fin N, ∑ j : Fin N, (K * Q - Q * K) i j • Sp i j =
        -(∑ i : Fin N, ∑ j : Fin N, (K * Q - Q * K) i j • Sp i j) := by
      calc ∑ i, ∑ j, (K * Q - Q * K) i j • Sp i j
          = ∑ j, ∑ i, (K * Q - Q * K) i j • Sp i j := Finset.sum_comm
        _ = ∑ i, ∑ j, (K * Q - Q * K) j i • Sp j i := rfl
        _ = ∑ i, ∑ j, -((K * Q - Q * K) i j • Sp i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hanti i j, hSp_sym i j, neg_smul]
        _ = -(∑ i, ∑ j, (K * Q - Q * K) i j • Sp i j) := by simp [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • (∑ i : Fin N, ∑ j : Fin N, (K * Q - Q * K) i j • Sp i j) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  unfold anisoDrift symmDrift skewDrift
  change -(∑ i, ∑ j, (K * Q) i j • S i j) =
    (-(2⁻¹ : ℝ) • ∑ i, ∑ j, SigmaM i j • Sp i j) +
    (-(2⁻¹ : ℝ) • ∑ i, ∑ j, (K * Q - Q * K) i j • Sm i j)
  have hexp : ∑ i : Fin N, ∑ j : Fin N, (K * Q) i j • S i j =
      (2⁻¹ : ℝ) • (∑ i, ∑ j, SigmaM i j • Sp i j + ∑ i, ∑ j, SigmaM i j • Sm i j +
        ∑ i, ∑ j, (K * Q - Q * K) i j • Sp i j + ∑ i, ∑ j, (K * Q - Q * K) i j • Sm i j) := by
    have hterm : ∀ i j, (K * Q) i j • S i j =
        (2⁻¹ : ℝ) • (SigmaM i j • Sp i j + SigmaM i j • Sm i j +
          (K * Q - Q * K) i j • Sp i j + (K * Q - Q * K) i j • Sm i j) := by
      intro i j
      rw [hsplit_KQ i j, hsplit_S i j]
      simp only [add_smul, smul_add, smul_smul]
      abel
    simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [hexp, hcross1, hcross2, add_zero, add_zero, smul_add, neg_add, neg_smul, neg_smul]

/-! ### Part 3: Tangent NTK Matrix Properties & Isotropic Trace-Gradient Recovery -/

lemma ntkMatrix_symm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E) :
    O39.IsSymmMat (ntkMatrix Φ θ) := by
  ext i j
  simp only [Matrix.transpose_apply, ntkMatrix, Matrix.of_apply]
  exact ntk2_symm Φ θ (basisVec j) (basisVec i)

lemma horizField_sum_basis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    (hΦ : DifferentiableAt ℝ Φ θ) (v : Fin N → ℝ) :
    horizField Φ (WithLp.toLp 2 v) θ = ∑ i : Fin N, v i • horizField Φ (basisVec i) θ := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_horizField_eq_inner_fderiv _ hΦ w, sum_inner]
  have hv : WithLp.toLp 2 v = ∑ i : Fin N, v i • basisVec i := by
    ext j
    simp [basisVec, Pi.single_apply]
  rw [hv, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    inner_horizField_eq_inner_fderiv _ hΦ w]

lemma ntkMatrix_spd_of_surjective
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {θ : E}
    (hΦ : DifferentiableAt ℝ Φ θ)
    (hsurj : Function.Surjective (fderiv ℝ Φ θ)) :
    O39.IsSPDMat (ntkMatrix Φ θ) := by
  refine ⟨ntkMatrix_symm Φ θ, fun v hv => ?_⟩
  let u : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 v
  have hquad : dotProduct v (ntkMatrix Φ θ *ᵥ v) = ‖horizField Φ u θ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, horizField_sum_basis hΦ v, sum_inner]
    simp only [dotProduct, Matrix.mulVec, ntkMatrix, Matrix.of_apply, ntk2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  rw [hquad]
  have hne : horizField Φ u θ ≠ 0 := by
    intro h0
    rcases hsurj u with ⟨w, hw⟩
    have hinner := inner_horizField_eq_inner_fderiv u hΦ w
    rw [h0, inner_zero_left, hw, real_inner_self_eq_norm_sq] at hinner
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hinner.symm)
    exact hv (funext fun i => congrArg (fun x : EuclideanSpace ℝ (Fin N) => x i) hu0)
  positivity

/-- **Theorem 2 (`vertProj_gradient_trace_ntkMatrix`)**:
At any `C²` point `z`, `P_{V_z} ∇ tr(K_z) = 2 ∑_i S_z⁺(e_i, e_i)`. -/
theorem vertProj_gradient_trace_ntkMatrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) :
    vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z) =
      (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i) := by
  have htr_eq : (fun x => Matrix.trace (ntkMatrix Φ x)) =
      fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i) := by
    funext x; simp [Matrix.trace, Matrix.diag, ntkMatrix]
  rw [htr_eq]
  have hdiff_i : ∀ i : Fin N, DifferentiableAt ℝ (fun x => ntk2 Φ x (basisVec i) (basisVec i)) z :=
    fun i => differentiableAt_ntk2 hΦ (basisVec i) (basisVec i)
  have htr_diff : DifferentiableAt ℝ (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z :=
    DifferentiableAt.fun_sum fun i _ => hdiff_i i
  have hrhs_mem : (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i) ∈
      vertSpace Φ z :=
    (vertSpace Φ z).smul_mem 2
      ((vertSpace Φ z).sum_mem fun i _ => vertCouplingPlus_mem_vertSpace Φ z (basisVec i) (basisVec i))
  have hlhs_mem : vertProj Φ z
      (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) ∈
      vertSpace Φ z :=
    vertProj_mem_vertSpace Φ z _
  have hdiff_mem : vertProj Φ z
      (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) -
      (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i) ∈
      vertSpace Φ z :=
    (vertSpace Φ z).sub_mem hlhs_mem hrhs_mem
  have hself : inner ℝ
      (vertProj Φ z (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) -
        (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i))
      (vertProj Φ z (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) -
        (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i)) = 0 := by
    set v := vertProj Φ z (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) -
      (2 : ℝ) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i)
    rw [inner_sub_right, inner_vertProj_of_mem Φ z hdiff_mem]
    have hgrad : inner ℝ v (gradient (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z) =
        fderiv ℝ (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z v := by
      rw [real_inner_comm]
      have hf := hasGradientAt_iff_hasFDerivAt.mp htr_diff.hasGradientAt
      have := congrArg (fun L : E →L[ℝ] ℝ => L v) hf.fderiv
      simpa only [InnerProductSpace.toDual_apply_apply] using this.symm
    have hsum_fd : fderiv ℝ (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) z v =
        ∑ i : Fin N, fderiv ℝ (fun x => ntk2 Φ x (basisVec i) (basisVec i)) z v := by
      have htot := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hdiff_i i).hasFDerivAt)
      have hfun : (fun x => ∑ i : Fin N, ntk2 Φ x (basisVec i) (basisVec i)) =
          ∑ i : Fin N, fun x => ntk2 Φ x (basisVec i) (basisVec i) := by funext x; simp
      rw [hfun]
      have h := congrArg (fun L : E →L[ℝ] ℝ => L v) htot.fderiv
      simpa [Finset.sum_apply] using h
    rw [hgrad, hsum_fd, inner_smul_right, inner_sum, Finset.mul_sum]
    have hterm : ∑ i : Fin N, fderiv ℝ (fun x => ntk2 Φ x (basisVec i) (basisVec i)) z v =
        ∑ i : Fin N, 2 * inner ℝ v (vertCouplingPlus Φ z (basisVec i) (basisVec i)) :=
      Finset.sum_congr rfl fun i _ =>
        fderiv_ntk2_apply_eq_two_inner_vertCouplingPlus hΦ (basisVec i) (basisVec i) hdiff_mem
    rw [hterm, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

/-- **Theorem 3 (Flagship O37 Stage 1.1 Isotropic Specialization)**:
At a `C²` submersion point `z` with `K = ntkMatrix Φ z`, for isotropic label noise `Σ = σSq • 1`,
any Lyapunov solution `K Q + Q K = σSq • 1` satisfies:
1. `Q = (σSq / 2) • K⁻¹` and `[K, Q] = 0`;
2. `anisoDrift Φ z K Q = -(σSq / 4) • P_{V_z} ∇ tr(K_z)`. -/
theorem isotropic_fiber_drift_eq_neg_quarter_trace_grad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (z : E) (σSq : ℝ)
    (hΦ : ContDiffAt ℝ 2 Φ z)
    (hsurj : Function.Surjective (fderiv ℝ Φ z))
    {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : ntkMatrix Φ z * Q + Q * ntkMatrix Φ z = σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) :
    let K := ntkMatrix Φ z
    Q = (σSq / 2) • K⁻¹ ∧
    K * Q - Q * K = 0 ∧
    anisoDrift Φ z K Q =
      -(σSq / 4) • vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z) := by
  intro K
  have hK : O39.IsSPDMat K := ntkMatrix_spd_of_surjective (hΦ.differentiableAt (by norm_num)) hsurj
  have hKdet : IsUnit K.det := by
    rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, ⟨hUTU, hUUT, hspec⟩, hpos⟩
    have hdet : K.det = ∏ i : Fin N, lam i := by
      rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
      have hUdet : U.det * Uᵀ.det = 1 := by
        rw [← Matrix.det_mul, hUUT, Matrix.det_one]
      calc U.det * (∏ i, lam i) * Uᵀ.det
          = (U.det * Uᵀ.det) * ∏ i, lam i := by ring
        _ = ∏ i, lam i := by rw [hUdet, one_mul]
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')
  have hKKinv : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKdet
  have hKinvK : K⁻¹ * K = 1 := Matrix.nonsing_inv_mul K hKdet
  have hQ_eq : Q = (σSq / 2) • K⁻¹ := by
    refine lyap_sol_unique_of_spd hK hQ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hKKinv, hKinvK, ← add_smul]
    congr 1; ring
  have hcomm : K * Q - Q * K = 0 := by
    rw [hQ_eq, Matrix.mul_smul, Matrix.smul_mul, hKKinv, hKinvK, sub_self]
  have hSigma_sym : O39.IsSymmMat (σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    simp [O39.IsSymmMat]
  have hdecomp := (anisotropic_fiber_drift_decomp Φ z hK hSigma_sym hQ).2
  have hskew0 : skewDrift Φ z K Q = 0 := by
    unfold skewDrift; rw [hcomm]; simp
  have hsymm : symmDrift Φ z (σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      -(σSq / 2) • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i) := by
    unfold symmDrift
    have hsum : ∑ i : Fin N, ∑ j : Fin N,
        (σSq • (1 : Matrix (Fin N) (Fin N) ℝ)) i j •
          vertCouplingPlus Φ z (basisVec i) (basisVec j) =
        σSq • ∑ i : Fin N, vertCouplingPlus Φ z (basisVec i) (basisVec i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply, smul_eq_mul]
    rw [hsum, smul_smul]
    congr 1; ring
  have hdrift : anisoDrift Φ z K Q =
      -(σSq / 4) • vertProj Φ z (gradient (fun x => Matrix.trace (ntkMatrix Φ x)) z) := by
    rw [hdecomp, hskew0, add_zero, hsymm, vertProj_gradient_trace_ntkMatrix hΦ, smul_smul]
    congr 1; ring
  exact ⟨hQ_eq, hcomm, hdrift⟩

/-! ### Part 4: Required Concrete Nonzero-Skew Witness -/

/-- Explicit 2-output nonlinear gated network `Φ(x, y, z) = (2x + xz + yz, y)` on `ℝ³ → ℝ²`. -/
def gatedWitnessPhi (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i =>
    match i with
    | 0 => 2 * θ 0 + θ 0 * θ 2 + θ 1 * θ 2
    | 1 => θ 1

set_option maxHeartbeats 800000 in
/-- **Theorem 4 (Required Concrete Nonzero-Skew Witness for Flagship O37)**:
On `Φ(x, y, z) = (2x + xz + yz, y)` at the zero-loss point `θ₀ = 0`, comparing strictly PD
anisotropic covariance `Σ = ![![8, 5], ![5, 4]]` against equal-trace isotropic
`Σ_iso = 6 I₂` (`tr Σ = tr Σ_iso = 12`):
1. `Φ` is globally `C²` and `DΦ(0)` is surjective;
2. `K = ntkMatrix Φ 0 = diag(4, 1)` is SPD;
3. `Σ` is SPD and `Q = ![![1, 1], ![1, 2]]` solves `K Q + Q K = Σ`;
4. `[K, Q] = ![![0, 3], ![-3, 0]] ≠ 0` and `S⁻(e₀, e₁) = (1/2) e₂ ≠ 0`;
5. `skewDrift = -(3/2) e₂ ≠ 0`, `symmDrift = -(21/2) e₂`, `anisoDrift = -12 e₂`;
6. `P_V ∇tr(K) = 4 e₂` and isotropic drift `= -6 e₂`;
7. Strictly distinct drifts: `anisoDrift(Σ) ≠ anisoDrift(Σ_iso)` AND `anisoDrift(Σ) ≠ symmDrift(Σ)`. -/
theorem anisotropic_skew_activation_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := basisVec 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := basisVec 1
    let b₂ : EuclideanSpace ℝ (Fin 3) := basisVec 2
    let θ₀ : EuclideanSpace ℝ (Fin 3) := 0
    let K := ntkMatrix gatedWitnessPhi θ₀
    let SigmaM : Matrix (Fin 2) (Fin 2) ℝ := ![![8, 5], ![5, 4]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 2]]
    let SigmaIso : Matrix (Fin 2) (Fin 2) ℝ := (6 : ℝ) • 1
    let Qiso : Matrix (Fin 2) (Fin 2) ℝ := ![![3 / 4, 0], ![0, 3]]
    ContDiff ℝ 2 gatedWitnessPhi ∧
    Function.Surjective (fderiv ℝ gatedWitnessPhi θ₀) ∧
    O39.IsSPDMat K ∧
    K = ![![4, 0], ![0, 1]] ∧
    O39.IsSPDMat SigmaM ∧
    K * Q + Q * K = SigmaM ∧
    K * Q - Q * K = ![![0, 3], ![-3, 0]] ∧
    vertCouplingMinus gatedWitnessPhi θ₀ e₀ e₁ = (2⁻¹ : ℝ) • b₂ ∧
    skewDrift gatedWitnessPhi θ₀ K Q = (-(3 / 2 : ℝ)) • b₂ ∧
    symmDrift gatedWitnessPhi θ₀ SigmaM = (-(21 / 2 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q = (-(12 : ℝ)) • b₂ ∧
    vertProj gatedWitnessPhi θ₀ (gradient (fun x => Matrix.trace (ntkMatrix gatedWitnessPhi x)) θ₀) =
      (4 : ℝ) • b₂ ∧
    K * Qiso + Qiso * K = SigmaIso ∧
    anisoDrift gatedWitnessPhi θ₀ K Qiso = (-(6 : ℝ)) • b₂ ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ anisoDrift gatedWitnessPhi θ₀ K Qiso ∧
    anisoDrift gatedWitnessPhi θ₀ K Q ≠ symmDrift gatedWitnessPhi θ₀ SigmaM := by
  intro e₀ e₁ b₂ θ₀ K SigmaM Q SigmaIso Qiso
  let b₀ : EuclideanSpace ℝ (Fin 3) := basisVec 0
  let b₁ : EuclideanSpace ℝ (Fin 3) := basisVec 1
  have he00 : e₀ 0 = 1 := by simp [e₀, basisVec]
  have he01 : e₀ 1 = 0 := by simp [e₀, basisVec]
  have he10 : e₁ 0 = 0 := by simp [e₁, basisVec]
  have he11 : e₁ 1 = 1 := by simp [e₁, basisVec]
  have hb00 : b₀ 0 = 1 := by simp [b₀, basisVec]
  have hb01 : b₀ 1 = 0 := by simp [b₀, basisVec]
  have hb02 : b₀ 2 = 0 := by simp [b₀, basisVec]
  have hb10 : b₁ 0 = 0 := by simp [b₁, basisVec]
  have hb11 : b₁ 1 = 1 := by simp [b₁, basisVec]
  have hb12 : b₁ 2 = 0 := by simp [b₁, basisVec]
  have hb20 : b₂ 0 = 0 := by simp [b₂, basisVec]
  have hb21 : b₂ 1 = 0 := by simp [b₂, basisVec]
  have hb22 : b₂ 2 = 1 := by simp [b₂, basisVec]
  let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x => x 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hΦ_eq : gatedWitnessPhi = fun x =>
      ((2 : ℝ) * p0 x + p0 x * p2 x + p1 x * p2 x) • e₀ + (p1 x) • e₁ := by
    funext x; ext i; fin_cases i <;> simp [gatedWitnessPhi, he00, he01, he10, he11, p0, p1, p2]
  have hC2 : ContDiff ℝ 2 gatedWitnessPhi := by
    rw [hΦ_eq]
    exact ((((contDiff_const.mul p0.contDiff).add (p0.contDiff.mul p2.contDiff)).add
      (p1.contDiff.mul p2.contDiff)).smul contDiff_const).add (p1.contDiff.smul contDiff_const)
  have hdiff : ∀ x, DifferentiableAt ℝ gatedWitnessPhi x :=
    fun x => hC2.differentiable (by norm_num) x
  -- Explicit horizontal fields everywhere
  have hX0 : ∀ x, horizField gatedWitnessPhi e₀ x =
      (2 + p2 x) • b₀ + (p2 x) • b₁ + (p0 x + p1 x) • b₂ := by
    intro x
    have hscal : scalarFun gatedWitnessPhi e₀ = fun z =>
        2 * p0 z + p0 z * p2 z + p1 z * p2 z := by
      funext z
      simp only [scalarFun, gatedWitnessPhi, p0, p1, p2,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        he00, he01]
      ring
    have hfd : HasFDerivAt (fun z => 2 * p0 z + p0 z * p2 z + p1 z * p2 z)
        ((2 : ℝ) • p0 + (p0 x • p2 + p2 x • p0) + (p1 x • p2 + p2 x • p1)) x :=
      (((p0.hasFDerivAt (x := x)).const_mul 2).add ((p0.hasFDerivAt (x := x)).mul (p2.hasFDerivAt (x := x)))).add
        ((p1.hasFDerivAt (x := x)).mul (p2.hasFDerivAt (x := x)))
    apply ext_inner_right ℝ; intro w
    rw [inner_horizField_eq_inner_fderiv e₀ (hdiff x) w, ← fderiv_scalarFun_apply e₀ (hdiff x) w,
      hscal, hfd.fderiv]
    simp only [p0, p1, p2, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, PiLp.inner_apply, PiLp.add_apply,
      PiLp.smul_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22]
    ring
  have hX1 : ∀ x, horizField gatedWitnessPhi e₁ x = b₁ := by
    intro x
    have hscal : scalarFun gatedWitnessPhi e₁ = fun z => p1 z := by
      funext z
      simp only [scalarFun, gatedWitnessPhi, p1,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
        LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        he10, he11]
      ring
    apply ext_inner_right ℝ; intro w
    rw [inner_horizField_eq_inner_fderiv e₁ (hdiff x) w, ← fderiv_scalarFun_apply e₁ (hdiff x) w,
      hscal, (p1.hasFDerivAt (x := x)).fderiv]
    simp only [p1, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      hb10, hb11, hb12]
    ring
  have hX0_0 : horizField gatedWitnessPhi e₀ θ₀ = (2 : ℝ) • b₀ := by
    rw [hX0 θ₀]; simp [θ₀, p0, p1, p2]
  have hX1_0 : horizField gatedWitnessPhi e₁ θ₀ = b₁ := hX1 θ₀
  -- Surjectivity of DΦ(0)
  have hsurj : Function.Surjective (fderiv ℝ gatedWitnessPhi θ₀) := by
    intro y
    refine ⟨(y 0 / 2) • b₀ + y 1 • b₁, ?_⟩
    ext i; fin_cases i
    · have := inner_horizField_eq_inner_fderiv e₀ (hdiff θ₀) ((y 0 / 2) • b₀ + y 1 • b₁)
      rw [hX0_0] at this
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three,
        he00, he01, hb00, hb01, hb02, hb10, hb11, hb12] at this
      change (fderiv ℝ gatedWitnessPhi θ₀ ((y 0 / 2) • b₀ + y 1 • b₁)) 0 = y 0
      linarith
    · have := inner_horizField_eq_inner_fderiv e₁ (hdiff θ₀) ((y 0 / 2) • b₀ + y 1 • b₁)
      rw [hX1_0] at this
      simp only [PiLp.inner_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three,
        he10, he11, hb00, hb01, hb02, hb10, hb11, hb12] at this
      change (fderiv ℝ gatedWitnessPhi θ₀ ((y 0 / 2) • b₀ + y 1 • b₁)) 1 = y 1
      linarith
  -- K = diag(4, 1) and SPD
  have hK_eq : K = ![![4, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
    simp only [K, ntkMatrix, Matrix.of_apply, ntk2, show basisVec 0 = e₀ from rfl,
      show basisVec 1 = e₁ from rfl, hX0_0, hX1_0,
      PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_three, hb00, hb01, hb02, hb10, hb11, hb12,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one] <;> norm_num
  have hK_spd : O39.IsSPDMat K := ntkMatrix_spd_of_surjective (hdiff θ₀) hsurj
  -- Vertical projection P_V w = w_2 • b₂
  have hb2_mem : b₂ ∈ vertSpace gatedWitnessPhi θ₀ := by
    change fderiv ℝ gatedWitnessPhi θ₀ b₂ = 0
    ext i; fin_cases i
    · have := inner_horizField_eq_inner_fderiv e₀ (hdiff θ₀) b₂
      rw [hX0_0] at this
      simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, Fin.sum_univ_three,
        he00, he01, hb00, hb01, hb02, hb20, hb21, hb22] at this
      change (fderiv ℝ gatedWitnessPhi θ₀ b₂) 0 = 0
      linarith
    · have := inner_horizField_eq_inner_fderiv e₁ (hdiff θ₀) b₂
      rw [hX1_0] at this
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fin.sum_univ_three,
        he10, he11, hb10, hb11, hb12, hb20, hb21, hb22] at this
      change (fderiv ℝ gatedWitnessPhi θ₀ b₂) 1 = 0
      linarith
  have hPV : ∀ w : EuclideanSpace ℝ (Fin 3), vertProj gatedWitnessPhi θ₀ w = w 2 • b₂ := by
    intro w
    have horth : w - w 2 • b₂ ∈ (vertSpace gatedWitnessPhi θ₀)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro v hv
      have hv0 : inner ℝ (horizField gatedWitnessPhi e₀ θ₀) v = 0 := by
        rw [inner_horizField_eq_inner_fderiv e₀ (hdiff θ₀) v, show fderiv ℝ gatedWitnessPhi θ₀ v = 0 from hv,
          inner_zero_right]
      have hv1 : inner ℝ (horizField gatedWitnessPhi e₁ θ₀) v = 0 := by
        rw [inner_horizField_eq_inner_fderiv e₁ (hdiff θ₀) v, show fderiv ℝ gatedWitnessPhi θ₀ v = 0 from hv,
          inner_zero_right]
      rw [hX0_0] at hv0; rw [hX1_0] at hv1
      simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        hb00, hb01, hb02, hb10, hb11, hb12] at hv0 hv1
      simp only [PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.inner_apply, conj_trivial, Fin.sum_univ_three, hb20, hb21, hb22]
      have hv_0 : v 0 = 0 := by linarith
      have hv_1 : v 1 = 0 := by linarith
      rw [hv_0, hv_1]; ring
    unfold vertProj
    have h1 := (Submodule.starProjection_eq_self_iff).mpr ((vertSpace gatedWitnessPhi θ₀).smul_mem (w 2) hb2_mem)
    have h2 := (Submodule.starProjection_apply_eq_zero_iff (vertSpace gatedWitnessPhi θ₀)).mpr horth
    calc (vertSpace gatedWitnessPhi θ₀).starProjection w
        = (vertSpace gatedWitnessPhi θ₀).starProjection (w 2 • b₂ + (w - w 2 • b₂)) := by
            congr 1; abel
      _ = w 2 • b₂ := by rw [map_add, h1, h2, add_zero]
  -- Explicit derivatives DX₀(0) and DX₁(0)
  have hDX0 : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (horizField gatedWitnessPhi e₀) θ₀ w =
        w 2 • b₀ + w 2 • b₁ + (w 0 + w 1) • b₂ := by
    intro w
    rw [show horizField gatedWitnessPhi e₀ = fun x =>
        (2 + p2 x) • b₀ + (p2 x) • b₁ + (p0 x + p1 x) • b₂ from funext hX0]
    have ha := ((hasFDerivAt_const (2 : ℝ) θ₀).add (p2.hasFDerivAt (x := θ₀))).smul_const b₀
    have hb := (p2.hasFDerivAt (x := θ₀)).smul_const b₁
    have hc := ((p0.hasFDerivAt (x := θ₀)).add (p1.hasFDerivAt (x := θ₀))).smul_const b₂
    have htot : HasFDerivAt (fun x => (2 + p2 x) • b₀ + p2 x • b₁ + (p0 x + p1 x) • b₂) _ θ₀ :=
      (ha.add hb).add hc
    rw [htot.fderiv]
    simp only [p0, p1, p2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, zero_add]
  have hDX1 : ∀ w : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (horizField gatedWitnessPhi e₁) θ₀ w = 0 := by
    intro w
    rw [show horizField gatedWitnessPhi e₁ = fun _ => b₁ from funext hX1]
    simp
  -- Coupling tensors S, S⁺, S⁻ at θ₀ = 0
  have hS00 : vertCoupling gatedWitnessPhi θ₀ e₀ e₀ = (2 : ℝ) • b₂ := by
    unfold vertCoupling rawCoupling; rw [hX0_0, hDX0, hPV]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb00, hb01, hb02, hb22]
    congr 1; norm_num
  have hS01 : vertCoupling gatedWitnessPhi θ₀ e₀ e₁ = b₂ := by
    unfold vertCoupling rawCoupling; rw [hX1_0, hDX0, hPV]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb00, hb01, hb02, hb10, hb11, hb12,
      hb20, hb21, hb22]
    simp
  have hS10 : vertCoupling gatedWitnessPhi θ₀ e₁ e₀ = 0 := by
    unfold vertCoupling rawCoupling; rw [hDX1, hPV]; simp
  have hS11 : vertCoupling gatedWitnessPhi θ₀ e₁ e₁ = 0 := by
    unfold vertCoupling rawCoupling; rw [hDX1, hPV]; simp
  have hSp00 : vertCouplingPlus gatedWitnessPhi θ₀ e₀ e₀ = (2 : ℝ) • b₂ := by
    unfold vertCouplingPlus; rw [hS00, ← two_smul ℝ, smul_smul]; norm_num
  have hSp01 : vertCouplingPlus gatedWitnessPhi θ₀ e₀ e₁ = (2⁻¹ : ℝ) • b₂ := by
    unfold vertCouplingPlus; rw [hS01, hS10, add_zero]
  have hSp10 : vertCouplingPlus gatedWitnessPhi θ₀ e₁ e₀ = (2⁻¹ : ℝ) • b₂ := by
    unfold vertCouplingPlus; rw [hS01, hS10, zero_add]
  have hSp11 : vertCouplingPlus gatedWitnessPhi θ₀ e₁ e₁ = 0 := by
    unfold vertCouplingPlus; rw [hS11]; simp
  have hSm00 : vertCouplingMinus gatedWitnessPhi θ₀ e₀ e₀ = 0 := by
    unfold vertCouplingMinus; simp
  have hSm01 : vertCouplingMinus gatedWitnessPhi θ₀ e₀ e₁ = (2⁻¹ : ℝ) • b₂ := by
    unfold vertCouplingMinus; rw [hS01, hS10, sub_zero]
  have hSm10 : vertCouplingMinus gatedWitnessPhi θ₀ e₁ e₀ = (-(2⁻¹ : ℝ)) • b₂ := by
    unfold vertCouplingMinus; rw [hS01, hS10, zero_sub, smul_neg, neg_smul]
  have hSm11 : vertCouplingMinus gatedWitnessPhi θ₀ e₁ e₁ = 0 := by
    unfold vertCouplingMinus; simp
  -- Matrix checks
  have hSigma_spd : O39.IsSPDMat SigmaM := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [SigmaM], fun v hv => ?_⟩
    have hq : dotProduct v (SigmaM *ᵥ v) = 8 * (v 0) ^ 2 + 10 * v 0 * v 1 + 4 * (v 1) ^ 2 := by
      simp [SigmaM, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    have hsq : 8 * (v 0) ^ 2 + 10 * v 0 * v 1 + 4 * (v 1) ^ 2 =
        8 * (v 0 + (5 / 8 : ℝ) * v 1) ^ 2 + (7 / 8 : ℝ) * (v 1) ^ 2 := by ring
    rw [hq, hsq]
    by_contra hle
    push_neg at hle
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 + (5 / 8 : ℝ) * v 1), sq_nonneg (v 1)]
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0 + (5 / 8 : ℝ) * v 1), h1]
    exact hv (funext fun i => by fin_cases i; exact h0; exact h1)
  have hlyap : K * Q + Q * K = SigmaM := by
    rw [hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q, SigmaM, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hcomm : K * Q - Q * K = ![![0, 3], ![-3, 0]] := by
    rw [hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hlyap_iso : K * Qiso + Qiso * K = SigmaIso := by
    rw [hK_eq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Qiso, SigmaIso, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  -- Drift evaluations
  have hskew_val : skewDrift gatedWitnessPhi θ₀ K Q = (-(3 / 2 : ℝ)) • b₂ := by
    unfold skewDrift
    rw [hcomm, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [show basisVec 0 = e₀ from rfl, show basisVec 1 = e₁ from rfl,
      hSm00, hSm01, hSm10, hSm11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      zero_smul, smul_zero, zero_add, add_zero, smul_smul]
    rw [← add_smul, smul_smul]
    congr 1; norm_num
  have hsymm_val : symmDrift gatedWitnessPhi θ₀ SigmaM = (-(21 / 2 : ℝ)) • b₂ := by
    unfold symmDrift
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [SigmaM, show basisVec 0 = e₀ from rfl, show basisVec 1 = e₁ from rfl,
      hSp00, hSp01, hSp10, hSp11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      smul_zero, add_zero, smul_smul]
    rw [← add_smul, ← add_smul, smul_smul]
    congr 1; norm_num
  have hSigma_sym : O39.IsSymmMat SigmaM := hSigma_spd.1
  have haniso_val : anisoDrift gatedWitnessPhi θ₀ K Q = (-(12 : ℝ)) • b₂ := by
    rw [(anisotropic_fiber_drift_decomp gatedWitnessPhi θ₀ hK_spd hSigma_sym hlyap).2,
      hsymm_val, hskew_val, ← add_smul]
    congr 1; norm_num
  have htr_grad : vertProj gatedWitnessPhi θ₀
      (gradient (fun x => Matrix.trace (ntkMatrix gatedWitnessPhi x)) θ₀) = (4 : ℝ) • b₂ := by
    rw [vertProj_gradient_trace_ntkMatrix hC2.contDiffAt, Fin.sum_univ_two]
    simp only [show basisVec 0 = e₀ from rfl, show basisVec 1 = e₁ from rfl,
      hSp00, hSp11, add_zero, smul_smul]
    norm_num
  have hiso_val : anisoDrift gatedWitnessPhi θ₀ K Qiso = (-(6 : ℝ)) • b₂ := by
    rw [(isotropic_fiber_drift_eq_neg_quarter_trace_grad gatedWitnessPhi θ₀ 6
      hC2.contDiffAt hsurj hlyap_iso).2.2, htr_grad, smul_smul]
    congr 1; norm_num
  have hne1 : anisoDrift gatedWitnessPhi θ₀ K Q ≠ anisoDrift gatedWitnessPhi θ₀ K Qiso := by
    rw [haniso_val, hiso_val]
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp only [PiLp.smul_apply, smul_eq_mul, hb22, mul_one] at this
    norm_num at this
  have hne2 : anisoDrift gatedWitnessPhi θ₀ K Q ≠ symmDrift gatedWitnessPhi θ₀ SigmaM := by
    rw [haniso_val, hsymm_val]
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp only [PiLp.smul_apply, smul_eq_mul, hb22, mul_one] at this
    norm_num at this
  exact ⟨hC2, hsurj, hK_spd, hK_eq, hSigma_spd, hlyap, hcomm, hSm01, hskew_val, hsymm_val,
    haniso_val, htr_grad, hlyap_iso, hiso_val, hne1, hne2⟩

/-! ### Part 5 (Stage 2): Momentum Shadow Coordinate, Lyapunov Inverse & Projection Geometry -/

/-- Exact filtered (shadow) parameter `θ̃ = θ - (η β / (1 - β)) • m` for normalized momentum SGD. -/
noncomputable def shadowParam
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ m : E) (η β : ℝ) : E :=
  θ - (η * β / (1 - β)) • m

/-- **Exact shadow-parameter recurrence**: under `m' = β m + (1 - β) g` and `θ' = θ - η m'`,
the shadow coordinate evolves by `θ̃' = θ̃ - η g` identically for ALL `η, β ≠ 1`. -/
theorem shadowParam_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (θ m g : E) (η β : ℝ) (hβ : β ≠ 1) :
    let m' := β • m + (1 - β) • g
    let θ' := θ - η • m'
    shadowParam θ' m' η β = shadowParam θ m η β - η • g := by
  intro m' θ'
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  unfold shadowParam
  dsimp only [θ', m']
  have hc1 : η + η * β / (1 - β) = η / (1 - β) := by field_simp; ring
  have hc2 : (η / (1 - β)) * β = η * β / (1 - β) := by ring
  have hc3 : (η / (1 - β)) * (1 - β) = η := div_mul_cancel₀ η h1β
  calc (θ - η • (β • m + (1 - β) • g)) - (η * β / (1 - β)) • (β • m + (1 - β) • g)
      = θ - (η + η * β / (1 - β)) • (β • m + (1 - β) • g) := by
          rw [add_smul]; abel
    _ = θ - (η / (1 - β)) • (β • m + (1 - β) • g) := by rw [hc1]
    _ = θ - ((η * β / (1 - β)) • m + η • g) := by
          rw [smul_add, smul_smul, smul_smul, hc2, hc3]
    _ = (θ - (η * β / (1 - β)) • m) - η • g := by abel

/-- One-step deterministic momentum norm bound `‖β m + (1 - β) g‖ ≤ G`. -/
lemma momentum_step_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m g : E} {β G : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : ‖m‖ ≤ G) (hg : ‖g‖ ≤ G) :
    ‖β • m + (1 - β) • g‖ ≤ G := by
  calc ‖β • m + (1 - β) • g‖
      ≤ ‖β • m‖ + ‖(1 - β) • g‖ := norm_add_le _ _
    _ = β * ‖m‖ + (1 - β) * ‖g‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ0, Real.norm_of_nonneg (by linarith)]
    _ ≤ β * G + (1 - β) * G := add_le_add
        (mul_le_mul_of_nonneg_left hm hβ0) (mul_le_mul_of_nonneg_left hg (by linarith))
    _ = G := by ring

/-- Exact distance bound `‖θ - shadowParam θ m η β‖ ≤ (η β / (1 - β)) G`. -/
lemma norm_sub_shadowParam_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ m : E} {η β G : ℝ} (hη : 0 ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hm : ‖m‖ ≤ G) :
    ‖θ - shadowParam θ m η β‖ ≤ (η * β / (1 - β)) * G := by
  unfold shadowParam
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg hη hβ0) (by linarith))]
  exact mul_le_mul_of_nonneg_left hm (div_nonneg (mul_nonneg hη hβ0) (by linarith))

/-- Action of a matrix on `EuclideanSpace ℝ (Fin N)`. -/
def matVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (A *ᵥ v.ofLp)

/-- Outer product `u vᵀ` as a real `N × N` matrix. -/
def vecOuter {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Squared Frobenius norm `∑_{i,j} A_{ij}²`. -/
def frobNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2

/-- Frobenius norm `√(∑_{i,j} A_{ij}²)`. -/
noncomputable def frobNorm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Real.sqrt (frobNormSq A)

lemma frobNormSq_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma frobNorm_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (frobNorm A) ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg A)

lemma frobNormSq_eq_trace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNormSq A = Matrix.trace (Aᵀ * A) := by
  simp only [frobNormSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma frobNormSq_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNormSq Aᵀ = frobNormSq A := by
  simp only [frobNormSq, Matrix.transpose_apply]
  exact Finset.sum_comm

lemma frobNorm_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm; rw [frobNormSq_transpose]

lemma frobNorm_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm frobNormSq
  have h : ∑ i : Fin N, ∑ j : Fin N, ((c • A) i j) ^ 2 =
      c ^ 2 * ∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma frobNorm_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : frobNorm (-A) = frobNorm A := by
  unfold frobNorm frobNormSq; simp

lemma frobNorm_entry_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    |A i j| ≤ frobNorm A := by
  have h1 : (A i j) ^ 2 ≤ frobNormSq A := by
    unfold frobNormSq
    calc (A i j) ^ 2 ≤ ∑ j' : Fin N, (A i j') ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ ∑ i' : Fin N, ∑ j' : Fin N, (A i' j') ^ 2 :=
          Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h1

lemma frobNorm_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hcs : ∑ i : Fin N, ∑ j : Fin N, A i j * B i j ≤ frobNorm A * frobNorm B := by
      have hflat := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
        (fun p => A p.1 p.2) (fun p => B p.1 p.2)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at hflat
      have hab : (∑ i : Fin N, ∑ j : Fin N, A i j * B i j) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
        rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hflat
      have hprod_nn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
      by_contra hlt; push_neg at hlt; nlinarith [hab, hprod_nn]
    have hexp : frobNormSq (A + B) = frobNormSq A + frobNormSq B +
        2 * ∑ i : Fin N, ∑ j : Fin N, A i j * B i j := by
      simp only [frobNormSq, Matrix.add_apply, Finset.mul_sum]
      calc ∑ i, ∑ j, (A i j + B i j) ^ 2
          = ∑ i, ∑ j, ((A i j) ^ 2 + (B i j) ^ 2 + 2 * (A i j * B i j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = _ := by simp only [Finset.sum_add_distrib]
    nlinarith [frobNorm_sq A, frobNorm_sq B]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), hsq⟩

lemma frobNorm_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]; exact (frobNorm_add_le A (-B)).trans (by rw [frobNorm_neg])

lemma frobNorm_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
    simp only [frobNormSq, Matrix.mul_apply]
    calc ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, A i k * B k j) ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (∑ k : Fin N, (A i k) ^ 2) * (∑ k : Fin N, (B k j) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
      _ = (∑ i : Fin N, ∑ k : Fin N, (A i k) ^ 2) * (∑ j : Fin N, ∑ k : Fin N, (B k j) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin N, ∑ k : Fin N, (A i k) ^ 2) * (∑ k : Fin N, ∑ j : Fin N, (B k j) ^ 2) := by
          congr 1; exact Finset.sum_comm
  unfold frobNorm
  rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt hsq

lemma frobNormSq_orth_conj {N : ℕ} {U A : Matrix (Fin N) (Fin N) ℝ}
    (_hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1) :
    frobNormSq (Uᵀ * A * U) = frobNormSq A := by
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace]
  calc Matrix.trace ((Uᵀ * A * U)ᵀ * (Uᵀ * A * U))
      = Matrix.trace (Uᵀ * Aᵀ * (U * Uᵀ) * A * U) := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Matrix.trace ((Uᵀ * Aᵀ * A) * U) := by rw [hUUT, Matrix.mul_one]
    _ = Matrix.trace (U * (Uᵀ * Aᵀ * A)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U * Uᵀ) * (Aᵀ * A)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Aᵀ * A) := by rw [hUUT, Matrix.one_mul]

lemma frobNorm_vecOuter_eq {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    frobNorm (vecOuter u v) = ‖u‖ * ‖v‖ := by
  have hsq : frobNormSq (vecOuter u v) = (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [frobNormSq, vecOuter, Matrix.of_apply, mul_pow, Real.norm_eq_abs, sq_abs,
      ← Finset.mul_sum, ← Finset.sum_mul]
  unfold frobNorm
  rw [hsq, Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

lemma frobNorm_sum_entries_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, |A i j| ≤ (N : ℝ) * frobNorm A := by
  have hflat := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N))
    (fun _ => (1 : ℝ)) (fun p => |A p.1 p.2|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hflat
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hflat
  have hsq : (∑ i : Fin N, ∑ j : Fin N, |A i j|) ^ 2 ≤ ((N : ℝ) * frobNorm A) ^ 2 := by
    rw [mul_pow, frobNorm_sq]
    simpa [frobNormSq, Nat.cast_mul, sq] using hflat
  have hnn1 : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, |A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnn2 : 0 ≤ (N : ℝ) * frobNorm A := mul_nonneg (Nat.cast_nonneg N) (frobNorm_nonneg A)
  nlinarith

lemma norm_matVec_le_frobNorm_mul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖matVec A v‖ ≤ frobNorm A * ‖v‖ := by
  have hsq : ‖matVec A v‖ ^ 2 ≤ (frobNorm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobNorm_sq, EuclideanSpace.norm_sq_eq]
    simp only [matVec, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs, frobNormSq]
    calc ∑ i : Fin N, (∑ j : Fin N, A i j * v j) ^ 2
        ≤ ∑ i : Fin N, (∑ j : Fin N, (A i j) ^ 2) * (∑ j : Fin N, (v j) ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => v j)
      _ = (∑ i : Fin N, ∑ j : Fin N, (A i j) ^ 2) * (∑ j : Fin N, (v j) ^ 2) := by
          rw [← Finset.sum_mul]
  nlinarith [norm_nonneg (matVec A v), mul_nonneg (frobNorm_nonneg A) (norm_nonneg v)]

lemma matVec_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matVec (A * B) v = matVec A (matVec B v) := by
  ext i; simp [matVec, Matrix.mulVec_mulVec]

lemma matVec_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matVec (A + B) v = matVec A v + matVec B v := by
  ext i; simp [matVec, Matrix.add_mulVec]

lemma matVec_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matVec (A - B) v = matVec A v - matVec B v := by
  ext i; simp [matVec, Matrix.sub_mulVec]

lemma matVec_one {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    matVec (1 : Matrix (Fin N) (Fin N) ℝ) v = v := by
  ext i; simp [matVec]

lemma matVec_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matVec (c • A) v = c • matVec A v := by
  ext i; simp [matVec, Matrix.smul_mulVec]

lemma matVec_map_add {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    matVec A (u + v) = matVec A u + matVec A v := by
  ext i; simp [matVec, Matrix.mulVec_add]

lemma matVec_map_sub {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (u v : EuclideanSpace ℝ (Fin N)) :
    matVec A (u - v) = matVec A u - matVec A v := by
  ext i; simp [matVec, Matrix.mulVec_sub]

lemma matVec_map_smul {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    matVec A (c • v) = c • matVec A v := by
  ext i; simp [matVec, Matrix.mulVec_smul]

lemma matVec_vecOuter {N : ℕ} (u v w : EuclideanSpace ℝ (Fin N)) :
    matVec (vecOuter u v) w = inner ℝ v w • u := by
  ext i
  simp only [matVec, Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Explicit continuous-Lyapunov inverse `Q = ℒ_K⁻¹(Y)` solving `K Q + Q K = Y` for SPD `K`. -/
noncomputable def lyapInv {N : ℕ} (K Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  letI := Classical.propDecidable (O39.IsSPDMat K)
  if hK : O39.IsSPDMat K then
    let U := (isOrthEigen_pos_of_spd hK).choose
    let lam := (isOrthEigen_pos_of_spd hK).choose_spec.choose
    U * (Matrix.of fun i j => (Uᵀ * Y * U) i j / (lam i + lam j)) * Uᵀ
  else 0

theorem lyapInv_solves {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    K * lyapInv K Y + lyapInv K Y * K = Y := by
  unfold lyapInv
  simp only [dif_pos hK]
  set U := (isOrthEigen_pos_of_spd hK).choose
  set lam := (isOrthEigen_pos_of_spd hK).choose_spec.choose
  have hspec_all := (isOrthEigen_pos_of_spd hK).choose_spec.choose_spec
  rcases hspec_all with ⟨⟨hUTU, hUUT, hspec⟩, hpos⟩
  set D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (Uᵀ * Y * U) i j / (lam i + lam j)
  have h1 : K * (U * D * Uᵀ) = U * (Matrix.diagonal lam * D) * Uᵀ := by
    rw [hspec]
    calc (U * Matrix.diagonal lam * Uᵀ) * (U * D * Uᵀ)
        = U * Matrix.diagonal lam * (Uᵀ * U) * D * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * D) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h2 : (U * D * Uᵀ) * K = U * (D * Matrix.diagonal lam) * Uᵀ := by
    rw [hspec]
    calc (U * D * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
        = U * D * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Matrix.diagonal lam) * Uᵀ := by rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  have hmid : Matrix.diagonal lam * D + D * Matrix.diagonal lam = Uᵀ * Y * U := by
    ext i j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, D, Matrix.of_apply]
    have hne : lam i + lam j ≠ 0 := (add_pos (hpos i) (hpos j)).ne'
    field_simp
  rw [hmid]
  calc U * (Uᵀ * Y * U) * Uᵀ
      = (U * Uᵀ) * Y * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = Y := by rw [hUUT, Matrix.one_mul, Matrix.mul_one]

lemma lyapInv_eq_of_solve {N : ℕ} {K Y Q : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSPDMat K) (hQ : K * Q + Q * K = Y) :
    Q = lyapInv K Y :=
  lyap_sol_unique_of_spd hK hQ (lyapInv_solves hK)

lemma lyapInv_add {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K)
    (Y₁ Y₂ : Matrix (Fin N) (Fin N) ℝ) :
    lyapInv K (Y₁ + Y₂) = lyapInv K Y₁ + lyapInv K Y₂ := by
  symm; refine lyapInv_eq_of_solve hK ?_
  calc K * (lyapInv K Y₁ + lyapInv K Y₂) + (lyapInv K Y₁ + lyapInv K Y₂) * K
      = (K * lyapInv K Y₁ + lyapInv K Y₁ * K) + (K * lyapInv K Y₂ + lyapInv K Y₂ * K) := by
          noncomm_ring
    _ = Y₁ + Y₂ := by rw [lyapInv_solves hK, lyapInv_solves hK]

lemma lyapInv_sub {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K)
    (Y₁ Y₂ : Matrix (Fin N) (Fin N) ℝ) :
    lyapInv K (Y₁ - Y₂) = lyapInv K Y₁ - lyapInv K Y₂ := by
  symm; refine lyapInv_eq_of_solve hK ?_
  calc K * (lyapInv K Y₁ - lyapInv K Y₂) + (lyapInv K Y₁ - lyapInv K Y₂) * K
      = (K * lyapInv K Y₁ + lyapInv K Y₁ * K) - (K * lyapInv K Y₂ + lyapInv K Y₂ * K) := by
          noncomm_ring
    _ = Y₁ - Y₂ := by rw [lyapInv_solves hK, lyapInv_solves hK]

lemma lyapInv_smul {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K)
    (c : ℝ) (Y : Matrix (Fin N) (Fin N) ℝ) :
    lyapInv K (c • Y) = c • lyapInv K Y := by
  symm; refine lyapInv_eq_of_solve hK ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, lyapInv_solves hK]

/-- Lower bound on every eigenvalue of `K` from quadratic-form coercivity `κ ‖v‖² ≤ vᵀ K v`. -/
lemma eigen_ge_of_quad_ge {N : ℕ} {K U : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ} {κ : ℝ}
    (hE : O39.IsOrthEigen K U lam)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) (i : Fin N) :
    κ ≤ lam i := by
  rcases hE with ⟨hUTU, _, hspec⟩
  let vi : Fin N → ℝ := fun j => U j i
  have hcol : Uᵀ *ᵥ vi = Pi.single i (1 : ℝ) := by
    ext j
    have := congrFun (congrFun hUTU j) i
    simpa [vi, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hdot : dotProduct vi vi = 1 := by
    have := congrFun (congrFun hUTU i) i
    simpa [vi, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using this
  have hKvi : dotProduct vi (K *ᵥ vi) = lam i := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
    have hdiag : Matrix.diagonal lam *ᵥ (Pi.single i (1 : ℝ) : Fin N → ℝ) =
        lam i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
      ext j; by_cases hij : j = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hij]
    rw [hdiag, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hUcol : dotProduct vi (U *ᵥ Pi.single i (1 : ℝ)) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcol]
      simp [dotProduct, Pi.single_apply]
    rw [hUcol, mul_one]
  have h := hκ vi
  rw [hdot, hKvi, mul_one] at h; exact h

/-- Upper bound on every eigenvalue of `K` from `vᵀ K v ≤ L ‖v‖²`. -/
lemma eigen_le_of_quad_le {N : ℕ} {K U : Matrix (Fin N) (Fin N) ℝ} {lam : Fin N → ℝ} {L : ℝ}
    (hE : O39.IsOrthEigen K U lam)
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v) (i : Fin N) :
    lam i ≤ L := by
  rcases hE with ⟨hUTU, _, hspec⟩
  let vi : Fin N → ℝ := fun j => U j i
  have hcol : Uᵀ *ᵥ vi = Pi.single i (1 : ℝ) := by
    ext j
    have := congrFun (congrFun hUTU j) i
    simpa [vi, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hdot : dotProduct vi vi = 1 := by
    have := congrFun (congrFun hUTU i) i
    simpa [vi, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using this
  have hKvi : dotProduct vi (K *ᵥ vi) = lam i := by
    rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol]
    have hdiag : Matrix.diagonal lam *ᵥ (Pi.single i (1 : ℝ) : Fin N → ℝ) =
        lam i • (Pi.single i (1 : ℝ) : Fin N → ℝ) := by
      ext j; by_cases hij : j = i <;> simp [Matrix.mulVec_diagonal, Pi.single_apply, hij]
    rw [hdiag, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    have hUcol : dotProduct vi (U *ᵥ Pi.single i (1 : ℝ)) = 1 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcol]
      simp [dotProduct, Pi.single_apply]
    rw [hUcol, mul_one]
  have h := hL vi
  rw [hdot, hKvi, mul_one] at h; exact h

/-- Frobenius-norm bound `‖ℒ_K⁻¹(Y)‖_F ≤ (2 κ)⁻¹ ‖Y‖_F`. -/
theorem lyapInv_frobNorm_le {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm (lyapInv K Y) ≤ (2 * κ)⁻¹ * frobNorm Y := by
  unfold lyapInv
  simp only [dif_pos hK]
  set U := (isOrthEigen_pos_of_spd hK).choose
  set lam := (isOrthEigen_pos_of_spd hK).choose_spec.choose
  have hspec_all := (isOrthEigen_pos_of_spd hK).choose_spec.choose_spec
  rcases hspec_all with ⟨hE, _⟩
  have hUTU := hE.1
  have hUUT := hE.2.1
  set D : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (Uᵀ * Y * U) i j / (lam i + lam j)
  have hconj_eq : Uᵀ * (U * D * Uᵀ) * U = D := by
    calc Uᵀ * (U * D * Uᵀ) * U = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by rw [hUTU, Matrix.one_mul, Matrix.mul_one]
  have hfsq : frobNormSq (U * D * Uᵀ) ≤ ((2 * κ)⁻¹) ^ 2 * frobNormSq Y := by
    rw [← frobNormSq_orth_conj hUTU hUUT (A := U * D * Uᵀ), hconj_eq,
      ← frobNormSq_orth_conj hUTU hUUT (A := Y)]
    simp only [frobNormSq, D, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hi := eigen_ge_of_quad_ge hE hκ i
    have hj := eigen_ge_of_quad_ge hE hκ j
    have hden : 2 * κ ≤ lam i + lam j := by linarith
    have hdiv : ((Uᵀ * Y * U) i j / (lam i + lam j)) ^ 2 =
        ((lam i + lam j)⁻¹) ^ 2 * ((Uᵀ * Y * U) i j) ^ 2 := by
      rw [div_eq_mul_inv, mul_pow, mul_comm]
    rw [hdiv]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hinv : (lam i + lam j)⁻¹ ≤ (2 * κ)⁻¹ := inv_anti₀ (by positivity) hden
    nlinarith [inv_nonneg.mpr (show 0 ≤ lam i + lam j by linarith)]
  unfold frobNorm
  rw [← Real.sqrt_sq (show 0 ≤ (2 * κ)⁻¹ by positivity), ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt hfsq

/-- Resolvent Lipschitz bound `‖ℒ_{K₁}⁻¹(Y) - ℒ_{K₂}⁻¹(Y)‖_F ≤ (2 κ²)⁻¹ ‖K₁ - K₂‖_F ‖Y‖_F`. -/
theorem lyapInv_sub_frobNorm_le {N : ℕ} {K₁ K₂ Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK₁ : O39.IsSPDMat K₁) (hK₂ : O39.IsSPDMat K₂) (hκ_pos : 0 < κ)
    (hκ₁ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₁ *ᵥ v))
    (hκ₂ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K₂ *ᵥ v)) :
    frobNorm (lyapInv K₁ Y - lyapInv K₂ Y) ≤
      (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y := by
  set Q₁ := lyapInv K₁ Y
  set Q₂ := lyapInv K₂ Y
  have hdiff_eq : K₁ * (Q₁ - Q₂) + (Q₁ - Q₂) * K₁ = (K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁) := by
    have h1 : K₁ * Q₁ + Q₁ * K₁ = Y := lyapInv_solves hK₁
    have h2 : K₂ * Q₂ + Q₂ * K₂ = Y := lyapInv_solves hK₂
    calc K₁ * (Q₁ - Q₂) + (Q₁ - Q₂) * K₁
        = (K₁ * Q₁ + Q₁ * K₁) - (K₁ * Q₂ + Q₂ * K₁) := by noncomm_ring
      _ = (K₂ * Q₂ + Q₂ * K₂) - (K₁ * Q₂ + Q₂ * K₁) := by rw [h1, h2]
      _ = (K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁) := by noncomm_ring
  have hQdiff : Q₁ - Q₂ = lyapInv K₁ ((K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁)) :=
    lyapInv_eq_of_solve hK₁ hdiff_eq
  rw [hQdiff]
  have h1 := lyapInv_frobNorm_le hK₁ hκ_pos hκ₁ (Y := (K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁))
  have h2 : frobNorm ((K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁)) ≤ 2 * frobNorm (K₁ - K₂) * frobNorm Q₂ := by
    calc frobNorm ((K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁))
        ≤ frobNorm ((K₂ - K₁) * Q₂) + frobNorm (Q₂ * (K₂ - K₁)) := frobNorm_add_le _ _
      _ ≤ frobNorm (K₂ - K₁) * frobNorm Q₂ + frobNorm Q₂ * frobNorm (K₂ - K₁) :=
          add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)
      _ = 2 * frobNorm (K₁ - K₂) * frobNorm Q₂ := by
          rw [show K₂ - K₁ = -(K₁ - K₂) by abel, frobNorm_neg]; ring
  have h3 : frobNorm Q₂ ≤ (2 * κ)⁻¹ * frobNorm Y := lyapInv_frobNorm_le hK₂ hκ_pos hκ₂
  calc frobNorm (lyapInv K₁ ((K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁)))
      ≤ (2 * κ)⁻¹ * frobNorm ((K₂ - K₁) * Q₂ + Q₂ * (K₂ - K₁)) := h1
    _ ≤ (2 * κ)⁻¹ * (2 * frobNorm (K₁ - K₂) * frobNorm Q₂) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ (2 * κ)⁻¹ * (2 * frobNorm (K₁ - K₂) * ((2 * κ)⁻¹ * frobNorm Y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by norm_num) (frobNorm_nonneg _)))
          (by positivity)
    _ = (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y := by field_simp

/-- Operator-norm bounds on `K⁻¹` and `I - η K` for SPD `K` with eigenvalues in `[κ, L]`. -/
lemma inv_spd_isUnit {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    IsUnit K.det := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, ⟨_, hUUT, hspec⟩, hpos⟩
  have hdet : K.det = ∏ i : Fin N, lam i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have hUdet : U.det * Uᵀ.det = 1 := by rw [← Matrix.det_mul, hUUT, Matrix.det_one]
    calc U.det * (∏ i, lam i) * Uᵀ.det = (U.det * Uᵀ.det) * ∏ i, lam i := by ring
      _ = ∏ i, lam i := by rw [hUdet, one_mul]
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hpos i).ne')

lemma frobNorm_spd_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {L : ℝ}
    (hK : O39.IsSPDMat K) (hL_nn : 0 ≤ L)
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v) :
    frobNorm K ≤ Real.sqrt N * L := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
  have hfsq : frobNormSq K ≤ (N : ℝ) * L ^ 2 := by
    rw [← frobNormSq_orth_conj hE.1 hE.2.1 (A := K)]
    have hconj : Uᵀ * K * U = Matrix.diagonal lam := by
      rw [hE.2.2]
      calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hE.1, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
    simp only [frobNormSq, Matrix.diagonal]
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then lam i else 0) ^ 2
        = ∑ i : Fin N, (lam i) ^ 2 := by simp
      _ ≤ ∑ _ : Fin N, L ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := eigen_le_of_quad_le hE hL i
          have h0 := (hpos i).le
          nlinarith
      _ = (N : ℝ) * L ^ 2 := by simp
  unfold frobNorm
  rw [← Real.sqrt_sq hL_nn, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt hfsq

lemma frobNorm_inv_spd_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm K⁻¹ ≤ Real.sqrt N / κ := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
  have hKinv : K⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    have hmul : K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
      rw [hE.2.2]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
              rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
              congr 2; ext i j
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with h
              · exact mul_inv_cancel₀ (hpos i).ne'
              · rfl
        _ = 1 := by rw [Matrix.mul_one, hE.2.1]
    have hleft := Matrix.nonsing_inv_mul K (inv_spd_isUnit hK)
    calc K⁻¹ = K⁻¹ * (K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)) := by
            rw [hmul, Matrix.mul_one]
      _ = (K⁻¹ * K) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by rw [hleft, Matrix.one_mul]
  have hfsq : frobNormSq K⁻¹ ≤ (N : ℝ) / κ ^ 2 := by
    rw [← frobNormSq_orth_conj hE.1 hE.2.1 (A := K⁻¹), hKinv]
    have hconj : Uᵀ * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) * U =
        Matrix.diagonal (fun i => (lam i)⁻¹) := by
      calc Uᵀ * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) * U
          = (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * (Uᵀ * U) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (lam i)⁻¹) := by rw [hE.1, Matrix.one_mul, Matrix.mul_one]
    rw [hconj]
    simp only [frobNormSq, Matrix.diagonal]
    calc ∑ i : Fin N, ∑ j : Fin N, (if i = j then (lam i)⁻¹ else 0) ^ 2
        = ∑ i : Fin N, ((lam i)⁻¹) ^ 2 := by simp
      _ ≤ ∑ _ : Fin N, (κ⁻¹) ^ 2 := Finset.sum_le_sum fun i _ => by
          have hi := eigen_ge_of_quad_ge hE hκ i
          have hinv := inv_anti₀ hκ_pos hi
          nlinarith [inv_nonneg.mpr (hpos i).le]
      _ = (N : ℝ) / κ ^ 2 := by simp [div_eq_mul_inv, inv_pow]
  unfold frobNorm
  rw [← Real.sqrt_sq hκ_pos.le, ← Real.sqrt_div (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt hfsq

/-- Exact Euclidean contraction `‖(I - η K) v‖ ≤ (1 - η κ) ‖v‖` for symmetric `K` with spectrum
in `[κ, L]` and `0 ≤ η ≤ 1 / L` (no commutativity required across varying `K_m`!). -/
theorem norm_matVec_one_sub_eta_K_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ L η : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ) (hη0 : 0 ≤ η) (hηL : η * L ≤ 1)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v))
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖matVec (1 - η • K) v‖ ≤ (1 - η * κ) * ‖v‖ := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, _⟩
  have h1sub : 1 - η • K = U * Matrix.diagonal (fun i => 1 - η * lam i) * Uᵀ := by
    rw [hE.2.2]
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) = U * Matrix.diagonal (fun _ => (1 : ℝ)) * Uᵀ := by
      simp [hE.2.1]
    rw [h1, show η • (U * Matrix.diagonal lam * Uᵀ) = U * (η • Matrix.diagonal lam) * Uᵀ by
      rw [Matrix.mul_smul, Matrix.smul_mul], ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  set w : Fin N → ℝ := Uᵀ *ᵥ v.ofLp
  have hnorm_w : dotProduct w w = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : dotProduct w w = dotProduct v.ofLp v.ofLp := by
      calc dotProduct (Uᵀ *ᵥ v.ofLp) (Uᵀ *ᵥ v.ofLp)
          = dotProduct v.ofLp (U *ᵥ (Uᵀ *ᵥ v.ofLp)) := by
              rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, dotProduct_comm]
        _ = dotProduct v.ofLp v.ofLp := by rw [Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec]
    rw [hdot]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hnorm_out : ‖matVec (1 - η • K) v‖ ^ 2 = ∑ i : Fin N, (1 - η * lam i) ^ 2 * (w i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    set z : Fin N → ℝ := Matrix.diagonal (fun i => 1 - η * lam i) *ᵥ w
    have hUz : (1 - η • K) *ᵥ v.ofLp = U *ᵥ z := by
      rw [h1sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdot : dotProduct ((1 - η • K) *ᵥ v.ofLp) ((1 - η • K) *ᵥ v.ofLp) = dotProduct z z := by
      rw [hUz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hE.1,
        Matrix.one_mulVec]
    calc ∑ i : Fin N, ‖(matVec (1 - η • K) v) i‖ ^ 2
        = dotProduct ((1 - η • K) *ᵥ v.ofLp) ((1 - η • K) *ᵥ v.ofLp) := by
            simp [matVec, dotProduct, Real.norm_eq_abs, sq]
      _ = dotProduct z z := hdot
      _ = ∑ i : Fin N, (1 - η * lam i) ^ 2 * (w i) ^ 2 := by
            simp [dotProduct, z, Matrix.mulVec_diagonal]; refine Finset.sum_congr rfl fun i _ => by ring
  by_cases hN : 0 < N
  · have h1κ_nn : 0 ≤ 1 - η * κ := by
      let i0 : Fin N := ⟨0, hN⟩
      have := eigen_ge_of_quad_ge hE hκ i0
      have := eigen_le_of_quad_le hE hL i0
      nlinarith
    have hsq : ‖matVec (1 - η • K) v‖ ^ 2 ≤ ((1 - η * κ) * ‖v‖) ^ 2 := by
      rw [hnorm_out, mul_pow, ← hnorm_w, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi_lo := eigen_ge_of_quad_ge hE hκ i
      have hi_hi := eigen_le_of_quad_le hE hL i
      have h0 : 0 ≤ 1 - η * lam i := by nlinarith
      have hle : 1 - η * lam i ≤ 1 - η * κ := by nlinarith
      have hsq_le : (1 - η * lam i) ^ 2 ≤ (1 - η * κ) ^ 2 := pow_le_pow_left₀ h0 hle 2
      simpa [sq] using mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (w i))
    exact le_of_sq_le_sq hsq (mul_nonneg h1κ_nn (norm_nonneg v))
  · push_neg at hN
    haveI : IsEmpty (Fin N) := ⟨fun i => by have := i.2; omega⟩
    have hv0 : v = 0 := Subsingleton.elim _ _
    have hK0 : matVec (1 - η • K) v = 0 := Subsingleton.elim _ _
    rw [hK0, hv0, norm_zero, mul_zero]

/-- Explicit formula for vertical projection `P_V v = v - X_{K⁻¹ DΦ v}` when `K = ntkMatrix Φ p`
is SPD. -/
theorem vertProj_formula_of_spd
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {p : E}
    (hΦ : DifferentiableAt ℝ Φ p) (hK : O39.IsSPDMat (ntkMatrix Φ p)) (v : E) :
    vertProj Φ p v = v - horizField Φ (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v)) p := by
  set K := ntkMatrix Φ p
  set a := matVec K⁻¹ (fderiv ℝ Φ p v)
  set w := horizField Φ a p
  have hKdet : IsUnit K.det := inv_spd_isUnit hK
  have hfderiv_w : fderiv ℝ Φ p w = fderiv ℝ Φ p v := by
    ext i
    have h1 := inner_horizField_eq_inner_fderiv (basisVec i) hΦ w
    have h2 : inner ℝ (horizField Φ (basisVec i) p) w = (K *ᵥ a.ofLp) i := by
      rw [show w = horizField Φ a p from rfl, horizField_sum_basis hΦ a.ofLp, inner_sum]
      simp only [Matrix.mulVec, dotProduct, K, ntkMatrix, Matrix.of_apply, ntk2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, mul_comm]
    have h3 : (K *ᵥ a.ofLp) i = (fderiv ℝ Φ p v) i := by
      have : K *ᵥ (K⁻¹ *ᵥ (fderiv ℝ Φ p v).ofLp) = (fderiv ℝ Φ p v).ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hKdet, Matrix.one_mulVec]
      exact congrFun this i
    have h4 : inner ℝ (basisVec i) (fderiv ℝ Φ p w) = (fderiv ℝ Φ p w) i := by
      simp [basisVec, PiLp.inner_apply, Pi.single_apply]
    linarith
  have hv_sub_mem : v - w ∈ vertSpace Φ p := by
    change fderiv ℝ Φ p (v - w) = 0
    rw [map_sub, hfderiv_w, sub_self]
  have hw_orth : w ∈ (vertSpace Φ p)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, inner_horizField_eq_inner_fderiv a hΦ u,
      show fderiv ℝ Φ p u = 0 from hu, inner_zero_right]
  unfold vertProj
  calc (vertSpace Φ p).starProjection v
      = (vertSpace Φ p).starProjection ((v - w) + w) := by congr 1; abel
    _ = v - w := by
        rw [map_add, (Submodule.starProjection_eq_self_iff).mpr hv_sub_mem,
          (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ p)).mpr hw_orth, add_zero]

/-- Smoothness of `p ↦ (ntkMatrix Φ p)⁻¹` via Cramer's rule `(det K)⁻¹ • adjugate K`. -/
lemma contDiffAt_ntkMatrix_inv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hK : O39.IsSPDMat (ntkMatrix Φ z)) (i j : Fin N) :
    ContDiffAt ℝ 1 (fun p => (ntkMatrix Φ p)⁻¹ i j) z := by
  have hentry : ∀ a b : Fin N, ContDiffAt ℝ 1 (fun p => ntkMatrix Φ p a b) z := by
    intro a b
    have hX : ∀ c : Fin N, ContDiffAt ℝ 1 (fun p => horizField Φ (basisVec c) p) z := by
      intro c
      have hscal : ContDiffAt ℝ 2 (scalarFun Φ (basisVec c)) z := by
        have := (innerSL ℝ (basisVec c)).contDiff.contDiffAt.comp z hΦ
        simpa [scalarFun] using this
      have hcd : ContDiffAt ℝ 1 (fun p =>
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalarFun Φ (basisVec c)) p)) z :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z
          (hscal.fderiv_right (by norm_num))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hΦ.eventually (by norm_num)] with p hp
      have hdp : DifferentiableAt ℝ Φ p := hp.differentiableAt (by norm_num)
      apply ext_inner_right ℝ; intro w
      rw [InnerProductSpace.toDual_symm_apply, inner_horizField_eq_inner_fderiv _ hdp w,
        fderiv_scalarFun_apply _ hdp w]
    have := (hX a).inner ℝ (hX b)
    simpa [ntkMatrix, ntk2] using this
  have hdet_cd : ContDiffAt ℝ 1 (fun p => (ntkMatrix Φ p).det) z := by
    have : (fun p => (ntkMatrix Φ p).det) = fun p =>
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin N, ntkMatrix Φ p (σ k) k := by
      funext p; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [this]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    have hprod : ∀ t : Finset (Fin N), ContDiffAt ℝ 1 (fun p => ∏ k ∈ t, ntkMatrix Φ p (σ k) k) z := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using contDiffAt_const
      | cons a u ha ih =>
        have hcons : (fun p => ∏ k ∈ Finset.cons a u ha, ntkMatrix Φ p (σ k) k) =
            fun p => ntkMatrix Φ p (σ a) a * ∏ k ∈ u, ntkMatrix Φ p (σ k) k := by
          funext p; exact Finset.prod_cons ha
        rw [hcons]; exact (hentry (σ a) a).mul ih
    exact hprod Finset.univ
  have hadj_cd : ContDiffAt ℝ 1 (fun p => (ntkMatrix Φ p).adjugate i j) z := by
    have : (fun p => (ntkMatrix Φ p).adjugate i j) = fun p =>
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin N, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k := by
      funext p; rw [Matrix.adjugate_apply, Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [this]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    have hprod : ∀ t : Finset (Fin N), ContDiffAt ℝ 1
        (fun p => ∏ k ∈ t, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k) z := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using contDiffAt_const
      | cons a u ha ih =>
        have hfac : ContDiffAt ℝ 1 (fun p => (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ a) a) z := by
          by_cases hσ : σ a = j
          · simp only [hσ, Function.update_self]; exact contDiffAt_const
          · simp only [Function.update_of_ne hσ]; exact hentry (σ a) a
        have hcons : (fun p => ∏ k ∈ Finset.cons a u ha, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k) =
            fun p => (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ a) a *
              ∏ k ∈ u, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k := by
          funext p; exact Finset.prod_cons ha
        rw [hcons]; exact hfac.mul ih
    exact hprod Finset.univ
  have hdet_ne : (ntkMatrix Φ z).det ≠ 0 := (inv_spd_isUnit hK).ne_zero
  have heq : (fun p => (ntkMatrix Φ p)⁻¹ i j) =
      fun p => ((ntkMatrix Φ p).det)⁻¹ * (ntkMatrix Φ p).adjugate i j := by
    funext p
    simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact (hdet_cd.inv hdet_ne).mul hadj_cd

/-- **Exact First and Second Derivatives of Nearest-Point Projection onto Zero-Loss Fiber `Γ`**:
At any `C²` submersion point `z ∈ Γ` (`Φ z = y`), for any local `C²` nearest-point projection `Π`
satisfying `Π z = z`, `Φ(Π θ) = y`, and `Π θ - θ ⊥ V_{Π θ}` near `z`:
1. `DΠ(z) = P_{V_z}`;
2. **`D²Π(z)[w, u] = 0` for ALL horizontal vectors `u, w ∈ H_z = V_zᗮ`**! -/
theorem fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {projP : E → E} {y : EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hsurj : Function.Surjective (fderiv ℝ Φ z))
    (hprojP : ContDiffAt ℝ 2 projP z) (hprojPz : projP z = z)
    (hfiber : ∀ᶠ θ in nhds z, Φ (projP θ) = y)
    (horth : ∀ᶠ θ in nhds z, ∀ v ∈ vertSpace Φ (projP θ), inner ℝ (projP θ - θ) v = 0) :
    (∀ u : E, fderiv ℝ projP z u = vertProj Φ z u) ∧
    (∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ projP) z w u = 0) := by
  have hΦ_diff : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hprojP_diff : DifferentiableAt ℝ projP z := hprojP.differentiableAt (by norm_num)
  have hK : O39.IsSPDMat (ntkMatrix Φ z) := ntkMatrix_spd_of_surjective hΦ_diff hsurj
  have hΦ_ev_diff : ∀ᶠ θ in nhds z, DifferentiableAt ℝ Φ θ := by
    have := hΦ.eventually (by norm_num)
    exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
  have hprojP_ev_diff : ∀ᶠ θ in nhds z, DifferentiableAt ℝ projP θ := by
    have := hprojP.eventually (by norm_num)
    exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
  have hK_ev_spd : ∀ᶠ p in nhds z, O39.IsSPDMat (ntkMatrix Φ p) := by
    have hcont_det : ContinuousAt (fun p => (ntkMatrix Φ p).det) z := by
      have : ∀ a b, ContinuousAt (fun p => ntkMatrix Φ p a b) z := by
        intro a b
        have hX : ∀ c, ContinuousAt (fun p => horizField Φ (basisVec c) p) z := by
          intro c
          have hscal : ContDiffAt ℝ 2 (scalarFun Φ (basisVec c)) z := by
            simpa [scalarFun] using (innerSL ℝ (basisVec c)).contDiff.contDiffAt.comp z hΦ
          have hcd : ContDiffAt ℝ 1 (fun p =>
              (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalarFun Φ (basisVec c)) p)) z :=
            (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z
              (hscal.fderiv_right (by norm_num))
          have heq : (fun p => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalarFun Φ (basisVec c)) p)) =ᶠ[nhds z]
              (fun p => horizField Φ (basisVec c) p) :=
            hΦ_ev_diff.mono fun p hp => by
              apply ext_inner_right ℝ; intro w
              rw [InnerProductSpace.toDual_symm_apply, inner_horizField_eq_inner_fderiv _ hp w,
                fderiv_scalarFun_apply _ hp w]
          exact hcd.continuousAt.congr heq
        exact (hX a).inner (hX b)
      have hdet : (fun p => (ntkMatrix Φ p).det) = fun p =>
          ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin N, ntkMatrix Φ p (σ k) k := by
        funext p; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      exact tendsto_finset_sum _ fun σ _ =>
        continuousAt_const.mul (tendsto_finset_prod _ fun k _ => this (σ k) k)
    have hdet_ne : (ntkMatrix Φ z).det ≠ 0 := (inv_spd_isUnit hK).ne_zero
    filter_upwards [hΦ_ev_diff, hcont_det.eventually_ne hdet_ne] with p hp hdp
    refine ⟨ntkMatrix_symm Φ p, fun v hv => ?_⟩
    have hnn : 0 ≤ dotProduct v (ntkMatrix Φ p *ᵥ v) := by
      let u := WithLp.toLp 2 v
      have hquad : dotProduct v (ntkMatrix Φ p *ᵥ v) = ‖horizField Φ u p‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, horizField_sum_basis hp v, sum_inner]
        simp only [dotProduct, Matrix.mulVec, ntkMatrix, Matrix.of_apply, ntk2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
      rw [hquad]; exact sq_nonneg _
    have hne : horizField Φ (WithLp.toLp 2 v) p ≠ 0 := by
      intro h0
      have hKv0 : ntkMatrix Φ p *ᵥ v = 0 := by
        funext i; change (ntkMatrix Φ p *ᵥ v) i = 0
        have := inner_horizField_eq_inner_fderiv (basisVec i) hp (horizField Φ (WithLp.toLp 2 v) p)
        simp only [Matrix.mulVec, dotProduct, ntkMatrix, Matrix.of_apply, ntk2]
        have hsum : ∑ j, inner ℝ (horizField Φ (basisVec i) p) (horizField Φ (basisVec j) p) * v j =
            inner ℝ (horizField Φ (basisVec i) p) (horizField Φ (WithLp.toLp 2 v) p) := by
          rw [horizField_sum_basis hp v, inner_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
        rw [hsum, h0, inner_zero_right]
      have : v = 0 := by
        have hlin := Matrix.nonsing_inv_mul (ntkMatrix Φ p) (isUnit_iff_ne_zero.mpr hdp)
        calc v = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
          _ = ((ntkMatrix Φ p)⁻¹ * ntkMatrix Φ p) *ᵥ v := by rw [hlin]
          _ = (ntkMatrix Φ p)⁻¹ *ᵥ (ntkMatrix Φ p *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hKv0, Matrix.mulVec_zero]
      exact hv this
    have hquad : dotProduct v (ntkMatrix Φ p *ᵥ v) = ‖horizField Φ (WithLp.toLp 2 v) p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, horizField_sum_basis hp v, sum_inner]
      simp only [dotProduct, Matrix.mulVec, ntkMatrix, Matrix.of_apply, ntk2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hquad]; positivity
  -- Helper: smooth vertical-vector extension `vExt v₀ p = P_{V_p} v₀` is C¹ near z
  have hvExt_cd : ∀ v₀ : E, ContDiffAt ℝ 1 (fun p => vertProj Φ p v₀) z := by
    intro v₀
    have hX_cd : ∀ c : Fin N, ContDiffAt ℝ 1 (fun p => horizField Φ (basisVec c) p) z := by
      intro c
      have hscal : ContDiffAt ℝ 2 (scalarFun Φ (basisVec c)) z := by
        simpa [scalarFun] using (innerSL ℝ (basisVec c)).contDiff.contDiffAt.comp z hΦ
      have hcd : ContDiffAt ℝ 1 (fun p =>
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalarFun Φ (basisVec c)) p)) z :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z
          (hscal.fderiv_right (by norm_num))
      refine hcd.congr_of_eventuallyEq (hΦ_ev_diff.mono fun p hp => ?_)
      symm
      apply ext_inner_right ℝ; intro w
      rw [InnerProductSpace.toDual_symm_apply, inner_horizField_eq_inner_fderiv _ hp w,
        fderiv_scalarFun_apply _ hp w]
    have hJp_cd : ∀ j : Fin N, ContDiffAt ℝ 1 (fun p => (fderiv ℝ Φ p v₀) j) z := by
      intro j
      have hfd : ContDiffAt ℝ 1 (fun p => fderiv ℝ Φ p v₀) z :=
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) v₀).contDiff.contDiffAt.comp z
          (hΦ.fderiv_right (by norm_num))
      exact (EuclideanSpace.proj j).contDiff.contDiffAt.comp z hfd
    have ha_cd : ∀ i : Fin N, ContDiffAt ℝ 1
        (fun p => (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v₀)) i) z := by
      intro i
      change ContDiffAt ℝ 1 (fun p => ∑ j : Fin N, (ntkMatrix Φ p)⁻¹ i j * (fderiv ℝ Φ p v₀) j) z
      exact ContDiffAt.sum fun j _ =>
        (contDiffAt_ntkMatrix_inv hΦ hK i j).mul (hJp_cd j)
    have hsum_cd : ContDiffAt ℝ 1 (fun p =>
        v₀ - ∑ i : Fin N, (matVec (ntkMatrix Φ p)⁻¹ (fderiv ℝ Φ p v₀)) i •
          horizField Φ (basisVec i) p) z :=
      contDiffAt_const.sub (ContDiffAt.sum fun i _ => (ha_cd i).smul (hX_cd i))
    refine hsum_cd.congr_of_eventuallyEq ?_
    filter_upwards [hΦ_ev_diff, hK_ev_spd] with p hp hKp
    rw [vertProj_formula_of_spd hp hKp v₀, horizField_sum_basis hp]
  -- Part 1: fderiv ℝ Π z u = vertProj Φ z u
  have h1 : ∀ u : E, fderiv ℝ projP z u = vertProj Φ z u := by
    have hmem : ∀ u : E, fderiv ℝ projP z u ∈ vertSpace Φ z := by
      intro u
      change fderiv ℝ Φ z (fderiv ℝ projP z u) = 0
      have hc : HasFDerivAt (fun θ => Φ (projP θ)) ((fderiv ℝ Φ z).comp (fderiv ℝ projP z)) z := by
        have hΦp : HasFDerivAt Φ (fderiv ℝ Φ z) (projP z) := by rw [hprojPz]; exact hΦ_diff.hasFDerivAt
        exact hΦp.comp z hprojP_diff.hasFDerivAt
      have hc0 : HasFDerivAt (fun θ => Φ (projP θ)) 0 z :=
        (hasFDerivAt_const (𝕜 := ℝ) y z).congr_of_eventuallyEq hfiber
      have := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L u) (hc.unique hc0)
      simpa using this
    intro u
    have hperp : ∀ v₀ ∈ vertSpace Φ z, inner ℝ (fderiv ℝ projP z u - u) v₀ = 0 := by
      intro v₀ hv₀
      let v : E → E := fun θ => vertProj Φ (projP θ) v₀
      have hv_diff : DifferentiableAt ℝ v z := by
        have := (hvExt_cd v₀).differentiableAt (by norm_num)
        rw [← hprojPz] at this
        exact this.comp z hprojP_diff
      have hvz : v z = v₀ := by
        dsimp only [v]; rw [hprojPz]
        exact (Submodule.starProjection_eq_self_iff).mpr hv₀
      have hzero_ev : (fun θ => inner ℝ (projP θ - θ) (v θ)) =ᶠ[nhds z] fun _ => (0 : ℝ) :=
        horth.mono fun θ hθ => hθ (v θ) (vertProj_mem_vertSpace Φ (projP θ) v₀)
      have hfd1 := (hprojP_diff.hasFDerivAt.sub (hasFDerivAt_id z)).inner ℝ hv_diff.hasFDerivAt
      have hfd0 : HasFDerivAt (fun θ => inner ℝ (projP θ - θ) (v θ)) 0 z :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hzero_ev
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simp only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, Pi.sub_apply, id_eq,
        ContinuousLinearMap.zero_apply, hprojPz, sub_self, inner_zero_left, zero_add, hvz] at heq
      exact heq
    have hdiff_mem : fderiv ℝ projP z u - vertProj Φ z u ∈ vertSpace Φ z :=
      (vertSpace Φ z).sub_mem (hmem u) (vertProj_mem_vertSpace Φ z u)
    have hself : inner ℝ (fderiv ℝ projP z u - vertProj Φ z u) (fderiv ℝ projP z u - vertProj Φ z u) = 0 := by
      have hp1 := hperp _ hdiff_mem
      have hp2 : inner ℝ (vertProj Φ z u - u) (fderiv ℝ projP z u - vertProj Φ z u) = 0 := by
        have hmem_orth := Submodule.sub_starProjection_mem_orthogonal (K := vertSpace Φ z) u
        have h0 := hmem_orth (fderiv ℝ projP z u - vertProj Φ z u) hdiff_mem
        rw [show vertProj Φ z u - u = -(u - (vertSpace Φ z).starProjection u) by
          change (vertSpace Φ z).starProjection u - u = _; abel, real_inner_comm, inner_neg_right, h0, neg_zero]
      calc inner ℝ (fderiv ℝ projP z u - vertProj Φ z u) (fderiv ℝ projP z u - vertProj Φ z u)
          = inner ℝ (fderiv ℝ projP z u - u) (fderiv ℝ projP z u - vertProj Φ z u) -
            inner ℝ (vertProj Φ z u - u) (fderiv ℝ projP z u - vertProj Φ z u) := by
              rw [← inner_sub_left]; congr 1; abel
        _ = 0 := by rw [hp1, hp2, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  -- Part 2: D²Π(z)[w, u] = 0 for u, w ∈ H_z = V_zᗮ
  have h2 : ∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ projP) z w u = 0 := by
    intro u w hu hw
    have hDu0 : fderiv ℝ projP z u = 0 := by
      rw [h1 u]; exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr hu
    have hDw0 : fderiv ℝ projP z w = 0 := by
      rw [h1 w]; exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr hw
    have hd2projP_diff : DifferentiableAt ℝ (fderiv ℝ projP) z :=
      (hprojP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hdΦ_diff : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
      (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    -- Step 2a: D²Π(z)[w, u] ∈ vertSpace Φ z
    have hmem : fderiv ℝ (fderiv ℝ projP) z w u ∈ vertSpace Φ z := by
      change fderiv ℝ Φ z (fderiv ℝ (fderiv ℝ projP) z w u) = 0
      have hfd_comp : (fun θ => fderiv ℝ Φ (projP θ) (fderiv ℝ projP θ u)) =ᶠ[nhds z]
          fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
        have hfib_nhds : ∀ᶠ θ in nhds z, (fun x => Φ (projP x)) =ᶠ[nhds θ] fun _ => y :=
          eventually_eventually_nhds.mpr hfiber
        have hmap_nhds : Filter.Tendsto projP (nhds z) (nhds z) := by
          simpa [hprojPz] using hprojP_diff.continuousAt.tendsto
        filter_upwards [hfib_nhds, hprojP_ev_diff, hmap_nhds.eventually hΦ_ev_diff] with θ hθfib hθprojP hθΦ
        have hc : HasFDerivAt (fun x => Φ (projP x)) ((fderiv ℝ Φ (projP θ)).comp (fderiv ℝ projP θ)) θ :=
          hθΦ.hasFDerivAt.comp θ hθprojP.hasFDerivAt
        have hc0 : HasFDerivAt (fun x => Φ (projP x)) 0 θ :=
          (hasFDerivAt_const (𝕜 := ℝ) y θ).congr_of_eventuallyEq hθfib
        have := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L u) (hc.unique hc0)
        simpa using this
      have hL_fd : HasFDerivAt (fun θ => fderiv ℝ Φ (projP θ))
          ((fderiv ℝ (fderiv ℝ Φ) z).comp (fderiv ℝ projP z)) z := by
        have hd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) z) (projP z) := by
          rw [hprojPz]; exact hdΦ_diff.hasFDerivAt
        exact hd.comp z hprojP_diff.hasFDerivAt
      have ha_fd : HasFDerivAt (fun θ => fderiv ℝ projP θ u)
          ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ (fderiv ℝ projP) z)) z :=
        (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2projP_diff.hasFDerivAt
      have hprod := hL_fd.clm_apply ha_fd
      have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin N)) z).congr_of_eventuallyEq hfd_comp
      have heq := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L w) (hprod.unique h0)
      simpa [hprojPz, hDu0, hDw0] using heq
    -- Step 2b: inner ℝ (D²Π(z)[w, u]) v₀ = 0 for all v₀ ∈ vertSpace Φ z
    set v₀ := fderiv ℝ (fderiv ℝ projP) z w u
    let v : E → E := fun θ => vertProj Φ (projP θ) v₀
    have hv_cd : ContDiffAt ℝ 1 v z := by
      have := hvExt_cd v₀
      rw [← hprojPz] at this
      exact this.comp z (hprojP.of_le (by norm_num))
    have hmap_nhds : Filter.Tendsto projP (nhds z) (nhds z) := by
      simpa [hprojPz] using hprojP_diff.continuousAt.tendsto
    have hv_ev_diff : ∀ᶠ θ in nhds z, DifferentiableAt ℝ v θ := by
      have := hv_cd.eventually (by norm_num)
      exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
    have hDvu0 : fderiv ℝ v z u = 0 := by
      have hve := (hvExt_cd v₀).differentiableAt (by norm_num)
      rw [← hprojPz] at hve
      have hc := hve.hasFDerivAt.comp z hprojP_diff.hasFDerivAt
      have := congrArg (fun L : E →L[ℝ] E => L u) hc.fderiv
      simpa [hDu0] using this
    have hDvw0 : fderiv ℝ v z w = 0 := by
      have hve := (hvExt_cd v₀).differentiableAt (by norm_num)
      rw [← hprojPz] at hve
      have hc := hve.hasFDerivAt.comp z hprojP_diff.hasFDerivAt
      have := congrArg (fun L : E →L[ℝ] E => L w) hc.fderiv
      simpa [hDw0] using this
    have hzero_ev : (fun θ => inner ℝ (projP θ - θ) (v θ)) =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      horth.mono fun θ hθ => hθ (v θ) (vertProj_mem_vertSpace Φ (projP θ) v₀)
    have hsum_ev : (fun θ => inner ℝ (fderiv ℝ projP θ u - u) (v θ) +
        inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      have hzn := eventually_eventually_nhds.mpr hzero_ev
      filter_upwards [hzn, hprojP_ev_diff, hv_ev_diff] with θ hθz hθprojP hθv
      have hfd1 := (hθprojP.hasFDerivAt.sub (hasFDerivAt_id θ)).inner ℝ hθv.hasFDerivAt
      have hfd0 : HasFDerivAt (fun x => inner ℝ (projP x - x) (v x)) 0 θ :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) θ).congr_of_eventuallyEq hθz
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simpa only [ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply,
        Pi.sub_apply, id_eq, add_comm] using heq
    -- Second term `inner (Π θ - θ) (Dv θ u)` has Fréchet derivative 0 at z via `IsLittleO`!
    have hg_fd : HasFDerivAt (fun θ => inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) (0 : E →L[ℝ] ℝ) z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hcont_dv : Filter.Tendsto (fun h => fderiv ℝ v (z + h) u) (nhds 0) (nhds 0) := by
        have hc_dv : ContinuousAt (fun θ => fderiv ℝ v θ u) z :=
          ((ContinuousLinearMap.apply ℝ E u).continuous.continuousAt (x := fderiv ℝ v z)).comp
            (hv_cd.fderiv_right (m := 0) (by norm_num)).continuousAt
        have hadd : ContinuousAt (fun h : E => z + h) 0 :=
          (continuous_const.add continuous_id).continuousAt
        have hc_comp : ContinuousAt (fun h : E => fderiv ℝ v (z + h) u) 0 :=
          ContinuousAt.comp (show ContinuousAt (fun θ => fderiv ℝ v θ u) (z + 0) by simpa using hc_dv) hadd
        simpa [hDvu0] using hc_comp.tendsto
      have hlin : (fun h => ‖projP (z + h) - (z + h)‖) =O[nhds 0] fun h => ‖h‖ := by
        have hd := (hprojP_diff.hasFDerivAt.sub (hasFDerivAt_id z))
        have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).isBigO
        have hclm : (fun h => (fderiv ℝ projP z - ContinuousLinearMap.id ℝ E) h) =O[nhds 0] fun h => h :=
          Asymptotics.IsBigO.of_bound ‖fderiv ℝ projP z - ContinuousLinearMap.id ℝ E‖
            (Filter.Eventually.of_forall fun h => ContinuousLinearMap.le_opNorm _ _)
        refine ((hlo.add hclm).congr' ?_ ?_).norm_left.norm_right
        · exact Filter.Eventually.of_forall fun h => by simp [hprojPz]
        · exact Filter.Eventually.of_forall fun _ => rfl
      have hlo_dv : (fun h => ‖fderiv ℝ v (z + h) u‖) =o[nhds 0] fun _ => (1 : ℝ) :=
        (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using hcont_dv.norm)
      have hmul : (fun h => ‖projP (z + h) - (z + h)‖ * ‖fderiv ℝ v (z + h) u‖) =o[nhds 0]
          fun h => ‖h‖ := by simpa only [mul_one] using hlin.mul_isLittleO hlo_dv
      have hnorm_id : (fun h : E => ‖h‖) =O[nhds 0] fun h : E => h :=
        Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => by rw [one_mul, norm_norm])
      refine (Asymptotics.IsBigO.trans_isLittleO
        (g := fun h => ‖projP (z + h) - (z + h)‖ * ‖fderiv ℝ v (z + h) u‖)
        (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => by
          simp only [hprojPz, sub_self, inner_zero_left, sub_zero,
            ContinuousLinearMap.zero_apply, one_mul]
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact abs_real_inner_le_norm (projP (z + h) - (z + h)) (fderiv ℝ v (z + h) u)))
        (hmul.trans_isBigO hnorm_id))
    have hf_fd :=
      (((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2projP_diff.hasFDerivAt).sub
        (hasFDerivAt_const (𝕜 := ℝ) u z)).inner ℝ (hv_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h0_fd : HasFDerivAt (fun θ => inner ℝ (fderiv ℝ projP θ u - u) (v θ) +
        inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) 0 z :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).congr_of_eventuallyEq hsum_ev
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L w) ((hf_fd.add hg_fd).unique h0_fd)
    have hvz : v z = v₀ := by
      dsimp only [v]; rw [hprojPz]; exact (Submodule.starProjection_eq_self_iff).mpr hmem
    have hself : inner ℝ v₀ v₀ = 0 := by
      simpa [hvz, hDu0, hDvw0, v₀, real_inner_comm] using heq
    exact inner_self_eq_zero.mp hself
  exact ⟨h1, h2⟩

/-! ### Part 6 (Stage 2): Two-Timescale Stochastic Fiber-Tracking Specifications & Step Bounds -/

/-- Geometric, smoothness, and reduced-flow regularity data on the `ρ`-tube around `z([0, T])`
(every bound follows directly from `C⁵` regularity and uniform `λ_min(K_z) ≥ κ > 0` on a compact
neighborhood of `z([0, T])`). -/
structure FiberTrackSpec {P N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (y : EuclideanSpace ℝ (Fin N))
    (z : ℝ → EuclideanSpace ℝ (Fin P))
    (SigmaM : Matrix (Fin N) (Fin N) ℝ)
    (T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ) : Prop where
  hT : 0 < T
  hρ : 0 < ρ
  hκ : 0 < κ
  hM₁ : 0 ≤ M₁
  hM₂ : 0 ≤ M₂
  hM₃ : 0 ≤ M₃
  hLprojP₁ : 0 ≤ LprojP₁
  hLprojP₂ : 0 ≤ LprojP₂
  hLprojP₃ : 0 ≤ LprojP₃
  hz_zero : ∀ t ∈ Set.Icc 0 T, Φ (z t) = y
  hz_ode : ∀ t ∈ Set.Icc 0 T,
    HasDerivAt z (anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)) t
  hΦ_meas : Measurable Φ
  hdΦ_meas : Measurable (fderiv ℝ Φ)
  hprojP_meas : Measurable projP
  hdprojP_meas : Measurable (fderiv ℝ projP)
  hΦ_C2 : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → ContDiffAt ℝ 2 Φ x
  hΦ_surj : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → Φ x = y →
    Function.Surjective (fderiv ℝ Φ x)
  hK_eig : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → Φ x = y →
    ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (ntkMatrix Φ x *ᵥ v)
  hprojP_C2 : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → ContDiffAt ℝ 2 projP x
  hprojP_id : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → Φ x = y → projP x = x
  hprojP_fiber : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → Φ (projP x) = y
  hprojP_orth : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) →
    ∀ v ∈ vertSpace Φ (projP x), inner ℝ (projP x - x) v = 0
  hprojP_inTube : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) →
    ∃ t ∈ Set.Icc 0 T, ‖projP x - z t‖ < ρ
  hΦ_d1 : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → ‖fderiv ℝ Φ x‖ ≤ M₁
  hΦ_d2 : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) → ‖fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂‖ ≤ M₂ * ‖x₁ - x₂‖
  hΦ_tay2 : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖Φ x₁ - Φ x₂ - fderiv ℝ Φ x₂ (x₁ - x₂)‖ ≤ M₂ * ‖x₁ - x₂‖ ^ 2
  hX_d1 : ∀ x (a : EuclideanSpace ℝ (Fin N)), (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) →
    ‖fderiv ℝ (horizField Φ a) x‖ ≤ M₂ * ‖a‖
  hX_lip : ∀ x₁ x₂ (a : EuclideanSpace ℝ (Fin N)), (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖horizField Φ a x₁ - horizField Φ a x₂‖ ≤ M₂ * ‖a‖ * ‖x₁ - x₂‖
  hX_d2 : ∀ x₁ x₂ (a : EuclideanSpace ℝ (Fin N)), (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖fderiv ℝ (horizField Φ a) x₁ - fderiv ℝ (horizField Φ a) x₂‖ ≤ M₃ * ‖a‖ * ‖x₁ - x₂‖
  hX_tay2 : ∀ x₁ x₂ (a : EuclideanSpace ℝ (Fin N)), (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖horizField Φ a x₁ - horizField Φ a x₂ - fderiv ℝ (horizField Φ a) x₂ (x₁ - x₂)‖ ≤
      M₃ * ‖a‖ * ‖x₁ - x₂‖ ^ 2
  hprojP_lip : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) → ‖projP x₁ - projP x₂‖ ≤ LprojP₁ * ‖x₁ - x₂‖
  hprojP_d1 : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → ‖fderiv ℝ projP x‖ ≤ LprojP₁
  hprojP_d2_norm : ∀ x, (∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) → ‖fderiv ℝ (fderiv ℝ projP) x‖ ≤ LprojP₂
  hprojP_d2 : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) → ‖fderiv ℝ projP x₁ - fderiv ℝ projP x₂‖ ≤ LprojP₂ * ‖x₁ - x₂‖
  hprojP_d2_lip : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖fderiv ℝ (fderiv ℝ projP) x₁ - fderiv ℝ (fderiv ℝ projP) x₂‖ ≤ LprojP₃ * ‖x₁ - x₂‖
  hprojP_d1_tay2 : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖fderiv ℝ projP x₁ - fderiv ℝ projP x₂ - fderiv ℝ (fderiv ℝ projP) x₂ (x₁ - x₂)‖ ≤ LprojP₃ * ‖x₁ - x₂‖ ^ 2
  hprojP_tay3 : ∀ x₁ x₂, (∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) →
    (∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) →
    ‖projP x₁ - projP x₂ - fderiv ℝ projP x₂ (x₁ - x₂) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) x₂ (x₁ - x₂) (x₁ - x₂)‖ ≤ LprojP₃ * ‖x₁ - x₂‖ ^ 3

/-- Bounded i.i.d. mini-batch shock distribution `(B, ξ)` on any probability space `(Ω₀, ν)`
with `𝔼[B] = I_N`, `𝔼[ξ] = 0`, and `𝔼[ξ ξᵀ] = Σ`. -/
structure ShockSpec {Ω₀ : Type*} [MeasurableSpace Ω₀] (ν : MeasureTheory.Measure Ω₀) {N : ℕ}
    (SigmaM : Matrix (Fin N) (Fin N) ℝ) (CB Cξ : ℝ) where
  hprob : MeasureTheory.IsProbabilityMeasure ν
  B : Ω₀ → Matrix (Fin N) (Fin N) ℝ
  ξ : Ω₀ → EuclideanSpace ℝ (Fin N)
  hB_meas : ∀ i j, Measurable (fun ω => B ω i j)
  hξ_meas : Measurable ξ
  hCB_nn : 0 ≤ CB
  hCξ_nn : 0 ≤ Cξ
  hB_bound : ∀ ω, frobNorm (B ω) ≤ CB
  hξ_bound : ∀ ω, ‖ξ ω‖ ≤ Cξ
  hB_mean : ∀ i j, ∫ ω, B ω i j ∂ν = (1 : Matrix (Fin N) (Fin N) ℝ) i j
  hξ_mean : ∀ i, ∫ ω, (ξ ω) i ∂ν = 0
  hξ_cov : ∀ i j, ∫ ω, (ξ ω) i * (ξ ω) j ∂ν = SigmaM i j

/-- Exact Jacobian adjoint `J_θᵀ a = DΦ(θ)* a` (equals `horizField Φ a θ` wherever `Φ` is
differentiable, and depends measurably on `fderiv ℝ Φ θ` globally). -/
noncomputable def gradAdj {P N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (a : EuclideanSpace ℝ (Fin N)) (θ : EuclideanSpace ℝ (Fin P)) :
    EuclideanSpace ℝ (Fin P) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm
    ((innerSL ℝ a).comp (fderiv ℝ Φ θ))

lemma gradAdj_eq_horizField {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {θ : EuclideanSpace ℝ (Fin P)} (hΦ : DifferentiableAt ℝ Φ θ)
    (a : EuclideanSpace ℝ (Fin N)) :
    gradAdj Φ a θ = horizField Φ a θ := by
  apply ext_inner_right ℝ; intro w
  rw [gradAdj, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, inner_horizField_eq_inner_fderiv a hΦ w]

/-- One step of normalized momentum SGD:
`g = J(θ)ᵀ (B (Φ θ - y) - ξ)`, `m' = β m + (1 - β) g`, `θ' = θ - η m'`. -/
noncomputable def momStep {P N : ℕ} {Ω₀ : Type*}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (B : Ω₀ → Matrix (Fin N) (Fin N) ℝ)
    (ξ : Ω₀ → EuclideanSpace ℝ (Fin N))
    (η β : ℝ)
    (s : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P)) (ω₀ : Ω₀) :
    EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P) :=
  let g := gradAdj Φ (matVec (B ω₀) (Φ s.1 - y) - ξ ω₀) s.1
  let m' := β • s.2 + (1 - β) • g
  (s.1 - η • m', m')

/-- Recursive `n`-step normalized momentum SGD trajectory on `Fin n → Ω₀` (zero `Fin.cast`). -/
noncomputable def momTraj {P N : ℕ} {Ω₀ : Type*}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (B : Ω₀ → Matrix (Fin N) (Fin N) ℝ)
    (ξ : Ω₀ → EuclideanSpace ℝ (Fin N))
    (η β : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin P)) :
    ∀ n : ℕ, (Fin n → Ω₀) → EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin P)
  | 0, _ => (θ₀, m₀)
  | n + 1, ω =>
    momStep Φ y B ξ η β (momTraj Φ y B ξ η β θ₀ m₀ n (Fin.init ω)) (ω (Fin.last n))

lemma momTraj_snoc {P N : ℕ} {Ω₀ : Type*}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (B : Ω₀ → Matrix (Fin N) (Fin N) ℝ)
    (ξ : Ω₀ → EuclideanSpace ℝ (Fin N))
    (η β : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin P))
    (n : ℕ) (p : Fin n → Ω₀) (ω₀ : Ω₀) :
    momTraj Φ y B ξ η β θ₀ m₀ (n + 1) (Fin.snoc p ω₀) =
      momStep Φ y B ξ η β (momTraj Φ y B ξ η β θ₀ m₀ n p) ω₀ := by
  simp [momTraj, Fin.init_snoc, Fin.snoc_last]

lemma norm_horizField_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x : E} {M₁ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hM₁ : ‖fderiv ℝ Φ x‖ ≤ M₁) (a : EuclideanSpace ℝ (Fin N)) :
    ‖horizField Φ a x‖ ≤ M₁ * ‖a‖ := by
  by_cases h0 : horizField Φ a x = 0
  · rw [h0, norm_zero]
    exact mul_nonneg (le_trans (norm_nonneg _) hM₁) (norm_nonneg _)
  · have hpos : 0 < ‖horizField Φ a x‖ := norm_pos_iff.mpr h0
    have hsq : ‖horizField Φ a x‖ ^ 2 ≤ (M₁ * ‖a‖) * ‖horizField Φ a x‖ := by
      calc ‖horizField Φ a x‖ ^ 2
          = inner ℝ (horizField Φ a x) (horizField Φ a x) := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ a (fderiv ℝ Φ x (horizField Φ a x)) := inner_horizField_eq_inner_fderiv a hΦ _
        _ ≤ ‖a‖ * ‖fderiv ℝ Φ x (horizField Φ a x)‖ := real_inner_le_norm _ _
        _ ≤ ‖a‖ * (‖fderiv ℝ Φ x‖ * ‖horizField Φ a x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖a‖ * (M₁ * ‖horizField Φ a x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₁ hpos.le) (norm_nonneg _)
        _ = (M₁ * ‖a‖) * ‖horizField Φ a x‖ := by ring
    nlinarith

lemma norm_horizField_sub_le_of_fderiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x₁ x₂ : E} {M₂ : ℝ}
    (hΦ₁ : DifferentiableAt ℝ Φ x₁) (hΦ₂ : DifferentiableAt ℝ Φ x₂)
    (hM₂ : ‖fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂‖ ≤ M₂ * ‖x₁ - x₂‖)
    (a : EuclideanSpace ℝ (Fin N)) :
    ‖horizField Φ a x₁ - horizField Φ a x₂‖ ≤ M₂ * ‖a‖ * ‖x₁ - x₂‖ := by
  set d := horizField Φ a x₁ - horizField Φ a x₂
  by_cases h0 : d = 0
  · rw [h0, norm_zero]
    have hnn : 0 ≤ M₂ * ‖x₁ - x₂‖ := le_trans (norm_nonneg _) hM₂
    nlinarith [norm_nonneg a]
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr h0
    have hsq : ‖d‖ ^ 2 ≤ (M₂ * ‖a‖ * ‖x₁ - x₂‖) * ‖d‖ := by
      calc ‖d‖ ^ 2 = inner ℝ d d := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ (horizField Φ a x₁) d - inner ℝ (horizField Φ a x₂) d := inner_sub_left _ _ _
        _ = inner ℝ a (fderiv ℝ Φ x₁ d) - inner ℝ a (fderiv ℝ Φ x₂ d) := by
            rw [inner_horizField_eq_inner_fderiv a hΦ₁ d, inner_horizField_eq_inner_fderiv a hΦ₂ d]
        _ = inner ℝ a ((fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂) d) := by
            rw [← inner_sub_right, ContinuousLinearMap.sub_apply]
        _ ≤ ‖a‖ * ‖(fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂) d‖ := real_inner_le_norm _ _
        _ ≤ ‖a‖ * (‖fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂‖ * ‖d‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖a‖ * ((M₂ * ‖x₁ - x₂‖) * ‖d‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₂ hpos.le) (norm_nonneg _)
        _ = (M₂ * ‖a‖ * ‖x₁ - x₂‖) * ‖d‖ := by ring
    nlinarith

lemma fderiv_horizField_sum_basis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (a : EuclideanSpace ℝ (Fin N)) (v : E) :
    fderiv ℝ (horizField Φ a) z v =
      ∑ i : Fin N, a i • fderiv ℝ (horizField Φ (basisVec i)) z v := by
  have hev_diff : ∀ᶠ p in nhds z, DifferentiableAt ℝ Φ p :=
    (hΦ.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hev_eq : horizField Φ a =ᶠ[nhds z]
      fun p => ∑ i : Fin N, a i • horizField Φ (basisVec i) p :=
    hev_diff.mono fun p hp => horizField_sum_basis hp a.ofLp
  have hdiff_i : ∀ i : Fin N, DifferentiableAt ℝ (horizField Φ (basisVec i)) z := by
    intro i
    have hscal : ContDiffAt ℝ 2 (scalarFun Φ (basisVec i)) z := by
      simpa [scalarFun] using (innerSL ℝ (basisVec i)).contDiff.contDiffAt.comp z hΦ
    have hcd : ContDiffAt ℝ 1 (fun p =>
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (scalarFun Φ (basisVec i)) p)) z :=
      (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp z (hscal.fderiv_right (by norm_num))
    exact (hcd.congr_of_eventuallyEq (hev_diff.mono fun p hp => by
      symm
      apply ext_inner_right ℝ; intro w
      rw [InnerProductSpace.toDual_symm_apply, inner_horizField_eq_inner_fderiv _ hp w,
        fderiv_scalarFun_apply _ hp w])).differentiableAt (by norm_num)
  have hsum : HasFDerivAt (fun p => ∑ i : Fin N, a i • horizField Φ (basisVec i) p)
      (∑ i : Fin N, a i • fderiv ℝ (horizField Φ (basisVec i)) z) z := by
    have := HasFDerivAt.sum (u := Finset.univ) (fun i _ => (hdiff_i i).hasFDerivAt.const_smul (a i))
    convert this using 1; funext p; simp
  have htot := hsum.congr_of_eventuallyEq hev_eq
  have := congrArg (fun L : E →L[ℝ] E => L v) htot.fderiv
  simpa [Finset.sum_apply] using this

lemma norm_basisVec {N : ℕ} (i : Fin N) : ‖basisVec i‖ = 1 := by
  have hsq : ‖basisVec i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [basisVec, Pi.single_apply]
  nlinarith [norm_nonneg (basisVec i)]

lemma ntkMatrix_quad_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x : E} {M₁ : ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (hM₁ : ‖fderiv ℝ Φ x‖ ≤ M₁) (v : Fin N → ℝ) :
    dotProduct v (ntkMatrix Φ x *ᵥ v) ≤ M₁ ^ 2 * dotProduct v v := by
  let u := WithLp.toLp 2 v
  have hquad : dotProduct v (ntkMatrix Φ x *ᵥ v) = ‖horizField Φ u x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, horizField_sum_basis hΦ v, sum_inner]
    simp only [dotProduct, Matrix.mulVec, ntkMatrix, Matrix.of_apply, ntk2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hnorm_u : ‖u‖ ^ 2 = dotProduct v v := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, Real.norm_eq_abs, sq]
  have hbound := norm_horizField_le hΦ hM₁ u
  rw [hquad, ← hnorm_u, ← mul_pow]
  nlinarith [norm_nonneg (horizField Φ u x), norm_nonneg u, le_trans (norm_nonneg _) hM₁]

lemma frobNorm_SigmaM_le {Ω₀ : Type*} [MeasurableSpace Ω₀] {ν : MeasureTheory.Measure Ω₀}
    {N : ℕ} {SigmaM : Matrix (Fin N) (Fin N) ℝ} {CB Cξ : ℝ}
    (S : ShockSpec ν SigmaM CB Cξ) :
    frobNorm SigmaM ≤ (N : ℝ) * Cξ ^ 2 := by
  haveI := S.hprob
  have hentry : ∀ i j : Fin N, |SigmaM i j| ≤ Cξ ^ 2 := by
    intro i j
    rw [← S.hξ_cov i j]
    calc |∫ ω, (S.ξ ω) i * (S.ξ ω) j ∂ν|
        ≤ ∫ ω, |(S.ξ ω) i * (S.ξ ω) j| ∂ν := by
            simpa [Real.norm_eq_abs] using MeasureTheory.norm_integral_le_integral_norm
              (fun ω => (S.ξ ω) i * (S.ξ ω) j)
      _ ≤ ∫ _, Cξ ^ 2 ∂ν := by
            refine MeasureTheory.integral_mono ?_ (MeasureTheory.integrable_const _) fun ω => ?_
            · refine MeasureTheory.Integrable.of_bound
                ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp S.hξ_meas).mul
                  ((EuclideanSpace.proj j).continuous.measurable.comp S.hξ_meas)) |> (continuous_abs.measurable.comp ·)).aestronglyMeasurable
                (Cξ ^ 2) (Filter.Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_abs, abs_mul]
              have hi : |(S.ξ ω) i| ≤ Cξ :=
                (PiLp.norm_apply_le (S.ξ ω) i).trans (S.hξ_bound ω)
              have hj : |(S.ξ ω) j| ≤ Cξ :=
                (PiLp.norm_apply_le (S.ξ ω) j).trans (S.hξ_bound ω)
              nlinarith [abs_nonneg ((S.ξ ω) i), abs_nonneg ((S.ξ ω) j), S.hCξ_nn]
            · rw [abs_mul]
              have hi : |(S.ξ ω) i| ≤ Cξ :=
                (PiLp.norm_apply_le (S.ξ ω) i).trans (S.hξ_bound ω)
              have hj : |(S.ξ ω) j| ≤ Cξ :=
                (PiLp.norm_apply_le (S.ξ ω) j).trans (S.hξ_bound ω)
              nlinarith [abs_nonneg ((S.ξ ω) i), abs_nonneg ((S.ξ ω) j), S.hCξ_nn]
      _ = Cξ ^ 2 := by rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hsq : frobNormSq SigmaM ≤ ((N : ℝ) * Cξ ^ 2) ^ 2 := by
    unfold frobNormSq
    calc ∑ i : Fin N, ∑ j : Fin N, (SigmaM i j) ^ 2
        ≤ ∑ _ : Fin N, ∑ _ : Fin N, (Cξ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := hentry i j
            nlinarith [abs_nonneg (SigmaM i j), sq_abs (SigmaM i j), sq_nonneg Cξ]
      _ = ((N : ℝ) * Cξ ^ 2) ^ 2 := by simp; ring
  unfold frobNorm
  rw [← Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg Cξ))]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform Lipschitz bound on `ntkMatrix Φ x` inside the tube. -/
lemma frobNorm_ntkMatrix_sub_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {x₁ x₂ : EuclideanSpace ℝ (Fin P)}
    (h1 : ∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ)
    (h2 : ∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) :
    frobNorm (ntkMatrix Φ x₁ - ntkMatrix Φ x₂) ≤ (2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖ := by
  have hd1 : DifferentiableAt ℝ Φ x₁ := (sp.hΦ_C2 x₁ h1).differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ Φ x₂ := (sp.hΦ_C2 x₂ h2).differentiableAt (by norm_num)
  have hentry : ∀ i j : Fin N, |(ntkMatrix Φ x₁ - ntkMatrix Φ x₂) i j| ≤
      2 * M₁ * M₂ * ‖x₁ - x₂‖ := by
    intro i j
    simp only [Matrix.sub_apply, ntkMatrix, Matrix.of_apply, ntk2]
    set a1 := horizField Φ (basisVec i) x₁
    set a2 := horizField Φ (basisVec i) x₂
    set b1 := horizField Φ (basisVec j) x₁
    set b2 := horizField Φ (basisVec j) x₂
    have ha1 : ‖a1‖ ≤ M₁ := by simpa [norm_basisVec] using norm_horizField_le hd1 (sp.hΦ_d1 x₁ h1) (basisVec i)
    have hb2 : ‖b2‖ ≤ M₁ := by simpa [norm_basisVec] using norm_horizField_le hd2 (sp.hΦ_d1 x₂ h2) (basisVec j)
    have ha_sub : ‖a1 - a2‖ ≤ M₂ * ‖x₁ - x₂‖ := by
      simpa [norm_basisVec] using sp.hX_lip x₁ x₂ (basisVec i) h1 h2
    have hb_sub : ‖b1 - b2‖ ≤ M₂ * ‖x₁ - x₂‖ := by
      simpa [norm_basisVec] using sp.hX_lip x₁ x₂ (basisVec j) h1 h2
    have hsplit : inner ℝ a1 b1 - inner ℝ a2 b2 =
        inner ℝ a1 (b1 - b2) + inner ℝ (a1 - a2) b2 := by
      rw [inner_sub_right, inner_sub_left]; ring
    rw [hsplit]
    calc |inner ℝ a1 (b1 - b2) + inner ℝ (a1 - a2) b2|
        ≤ |inner ℝ a1 (b1 - b2)| + |inner ℝ (a1 - a2) b2| := abs_add_le _ _
      _ ≤ ‖a1‖ * ‖b1 - b2‖ + ‖a1 - a2‖ * ‖b2‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ M₁ * (M₂ * ‖x₁ - x₂‖) + (M₂ * ‖x₁ - x₂‖) * M₁ :=
          add_le_add
            (mul_le_mul ha1 hb_sub (norm_nonneg _) sp.hM₁)
            (mul_le_mul ha_sub hb2 (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _)))
      _ = 2 * M₁ * M₂ * ‖x₁ - x₂‖ := by ring
  have hsq : frobNormSq (ntkMatrix Φ x₁ - ntkMatrix Φ x₂) ≤
      (2 * (N : ℝ) * M₁ * M₂ * ‖x₁ - x₂‖) ^ 2 := by
    unfold frobNormSq
    calc ∑ i : Fin N, ∑ j : Fin N, ((ntkMatrix Φ x₁ - ntkMatrix Φ x₂) i j) ^ 2
        ≤ ∑ _ : Fin N, ∑ _ : Fin N, (2 * M₁ * M₂ * ‖x₁ - x₂‖) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            have := hentry i j
            have hnn : 0 ≤ 2 * M₁ * M₂ * ‖x₁ - x₂‖ := by
              exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) sp.hM₁) sp.hM₂) (norm_nonneg _)
            nlinarith [abs_nonneg ((ntkMatrix Φ x₁ - ntkMatrix Φ x₂) i j),
              sq_abs ((ntkMatrix Φ x₁ - ntkMatrix Φ x₂) i j)]
      _ = (2 * (N : ℝ) * M₁ * M₂ * ‖x₁ - x₂‖) ^ 2 := by simp; ring
  unfold frobNorm
  rw [← Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) sp.hM₁) sp.hM₂) (norm_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

/-- Uniform bound on `anisoDrift Φ x (ntkMatrix Φ x) X`. -/
lemma norm_anisoDrift_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {x : EuclideanSpace ℝ (Fin P)}
    (hx : ∃ t ∈ Set.Icc 0 T, ‖x - z t‖ < ρ) (hfx : Φ x = y)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    ‖anisoDrift Φ x (ntkMatrix Φ x) X‖ ≤
      ((N : ℝ) * Real.sqrt N * M₁ ^ 3 * M₂) * frobNorm X := by
  have hd : DifferentiableAt ℝ Φ x := (sp.hΦ_C2 x hx).differentiableAt (by norm_num)
  have hK : O39.IsSPDMat (ntkMatrix Φ x) := ntkMatrix_spd_of_surjective hd (sp.hΦ_surj x hx hfx)
  have hKf : frobNorm (ntkMatrix Φ x) ≤ Real.sqrt N * M₁ ^ 2 :=
    frobNorm_spd_le hK (sq_nonneg M₁) (ntkMatrix_quad_le hd (sp.hΦ_d1 x hx))
  have hS : ∀ i j : Fin N, ‖vertCoupling Φ x (basisVec i) (basisVec j)‖ ≤ M₁ * M₂ := by
    intro i j
    unfold vertCoupling rawCoupling vertProj
    calc ‖(vertSpace Φ x).starProjection (fderiv ℝ (horizField Φ (basisVec i)) x (horizField Φ (basisVec j) x))‖
        ≤ ‖fderiv ℝ (horizField Φ (basisVec i)) x (horizField Φ (basisVec j) x)‖ :=
          Submodule.norm_starProjection_apply_le _ _
      _ ≤ ‖fderiv ℝ (horizField Φ (basisVec i)) x‖ * ‖horizField Φ (basisVec j) x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M₂ * ‖basisVec i‖) * (M₁ * ‖basisVec j‖) :=
          mul_le_mul (sp.hX_d1 x (basisVec i) hx) (norm_horizField_le hd (sp.hΦ_d1 x hx) (basisVec j))
            (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _))
      _ = M₁ * M₂ := by rw [norm_basisVec, norm_basisVec]; ring
  unfold anisoDrift
  rw [norm_neg]
  calc ‖∑ i : Fin N, ∑ j : Fin N, (ntkMatrix Φ x * X) i j • vertCoupling Φ x (basisVec i) (basisVec j)‖
      ≤ ∑ i : Fin N, ∑ j : Fin N, |(ntkMatrix Φ x * X) i j| * ‖vertCoupling Φ x (basisVec i) (basisVec j)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (∑ i : Fin N, ∑ j : Fin N, |(ntkMatrix Φ x * X) i j|) * (M₁ * M₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hS i j) (abs_nonneg _)
    _ ≤ ((N : ℝ) * frobNorm (ntkMatrix Φ x * X)) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right (frobNorm_sum_entries_le _) (mul_nonneg sp.hM₁ sp.hM₂)
    _ ≤ ((N : ℝ) * (frobNorm (ntkMatrix Φ x) * frobNorm X)) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (Nat.cast_nonneg N))
            (mul_nonneg sp.hM₁ sp.hM₂)
    _ ≤ ((N : ℝ) * ((Real.sqrt N * M₁ ^ 2) * frobNorm X)) * (M₁ * M₂) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hKf (frobNorm_nonneg X)) (Nat.cast_nonneg N))
            (mul_nonneg sp.hM₁ sp.hM₂)
    _ = ((N : ℝ) * Real.sqrt N * M₁ ^ 3 * M₂) * frobNorm X := by ring

/-- Uniform Lipschitz bound on `vertProj Φ x v` across fiber points `x₁, x₂ ∈ U ∩ Γ`. -/
lemma norm_vertProj_sub_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {x₁ x₂ : EuclideanSpace ℝ (Fin P)}
    (h1 : ∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) (hf1 : Φ x₁ = y)
    (h2 : ∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) (hf2 : Φ x₂ = y)
    (v : EuclideanSpace ℝ (Fin P)) :
    ‖vertProj Φ x₁ v - vertProj Φ x₂ v‖ ≤
      (M₂ * (Real.sqrt N / κ) * M₁ +
        M₁ * (((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * M₁ + (Real.sqrt N / κ) * M₂)) *
        ‖x₁ - x₂‖ * ‖v‖ := by
  have hd1 := (sp.hΦ_C2 x₁ h1).differentiableAt (by norm_num)
  have hd2 := (sp.hΦ_C2 x₂ h2).differentiableAt (by norm_num)
  have hK1 := ntkMatrix_spd_of_surjective hd1 (sp.hΦ_surj x₁ h1 hf1)
  have hK2 := ntkMatrix_spd_of_surjective hd2 (sp.hΦ_surj x₂ h2 hf2)
  set K₁ := ntkMatrix Φ x₁
  set K₂ := ntkMatrix Φ x₂
  set a₁ := matVec K₁⁻¹ (fderiv ℝ Φ x₁ v)
  set a₂ := matVec K₂⁻¹ (fderiv ℝ Φ x₂ v)
  rw [vertProj_formula_of_spd hd1 hK1 v, vertProj_formula_of_spd hd2 hK2 v]
  have hrew : (v - horizField Φ a₁ x₁) - (v - horizField Φ a₂ x₂) =
      -(horizField Φ a₁ x₁ - horizField Φ a₁ x₂) - horizField Φ (a₁ - a₂) x₂ := by
    have hlin : horizField Φ (a₁ - a₂) x₂ = horizField Φ a₁ x₂ - horizField Φ a₂ x₂ := by
      apply ext_inner_right ℝ; intro w
      rw [inner_sub_left, inner_horizField_eq_inner_fderiv _ hd2 w,
        inner_horizField_eq_inner_fderiv _ hd2 w, inner_horizField_eq_inner_fderiv _ hd2 w,
        inner_sub_left]
    rw [hlin]; abel
  rw [hrew]
  have hK1inv : frobNorm K₁⁻¹ ≤ Real.sqrt N / κ := frobNorm_inv_spd_le hK1 sp.hκ (sp.hK_eig x₁ h1 hf1)
  have hK2inv : frobNorm K₂⁻¹ ≤ Real.sqrt N / κ := frobNorm_inv_spd_le hK2 sp.hκ (sp.hK_eig x₂ h2 hf2)
  have hKinv_sub : frobNorm (K₁⁻¹ - K₂⁻¹) ≤
      ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖ := by
    have hid : K₁⁻¹ - K₂⁻¹ = K₁⁻¹ * (K₂ - K₁) * K₂⁻¹ := by
      have h1u := inv_spd_isUnit hK1
      have h2u := inv_spd_isUnit hK2
      calc K₁⁻¹ - K₂⁻¹
          = K₁⁻¹ * (K₂ * K₂⁻¹) - (K₁⁻¹ * K₁) * K₂⁻¹ := by
              rw [Matrix.mul_nonsing_inv K₂ h2u, Matrix.nonsing_inv_mul K₁ h1u, Matrix.mul_one, Matrix.one_mul]
        _ = K₁⁻¹ * (K₂ - K₁) * K₂⁻¹ := by noncomm_ring
    rw [hid]
    calc frobNorm (K₁⁻¹ * (K₂ - K₁) * K₂⁻¹)
        ≤ frobNorm K₁⁻¹ * frobNorm (K₂ - K₁) * frobNorm K₂⁻¹ :=
          (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))
      _ ≤ (Real.sqrt N / κ) * ((2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖) * (Real.sqrt N / κ) := by
          have hsub : frobNorm (K₂ - K₁) ≤ (2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖ := by
            rw [show K₂ - K₁ = -(K₁ - K₂) by abel, frobNorm_neg]
            exact frobNorm_ntkMatrix_sub_le sp h1 h2
          exact mul_le_mul
            (mul_le_mul hK1inv hsub (frobNorm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) sp.hκ.le))
            hK2inv (frobNorm_nonneg _) (by positivity [sp.hM₁, sp.hM₂, sp.hκ])
      _ = ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖ := by
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
          field_simp; rw [show Real.sqrt N ^ 2 = (N : ℝ) from Real.sq_sqrt (Nat.cast_nonneg N)]; ring
  have ha1_norm : ‖a₁‖ ≤ (Real.sqrt N / κ) * M₁ * ‖v‖ := by
    calc ‖a₁‖ ≤ frobNorm K₁⁻¹ * ‖fderiv ℝ Φ x₁ v‖ := norm_matVec_le_frobNorm_mul _ _
      _ ≤ (Real.sqrt N / κ) * (M₁ * ‖v‖) :=
          mul_le_mul hK1inv ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (sp.hΦ_d1 x₁ h1) (norm_nonneg _)))
            (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) sp.hκ.le)
      _ = (Real.sqrt N / κ) * M₁ * ‖v‖ := by ring
  have ha_sub : ‖a₁ - a₂‖ ≤
      (((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * M₁ + (Real.sqrt N / κ) * M₂) *
        ‖x₁ - x₂‖ * ‖v‖ := by
    have hsplit : a₁ - a₂ = matVec (K₁⁻¹ - K₂⁻¹) (fderiv ℝ Φ x₁ v) +
        matVec K₂⁻¹ ((fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂) v) := by
      rw [matVec_sub, ContinuousLinearMap.sub_apply, matVec_map_sub]; abel
    rw [hsplit]
    calc ‖matVec (K₁⁻¹ - K₂⁻¹) (fderiv ℝ Φ x₁ v) +
            matVec K₂⁻¹ ((fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂) v)‖
        ≤ frobNorm (K₁⁻¹ - K₂⁻¹) * ‖fderiv ℝ Φ x₁ v‖ +
          frobNorm K₂⁻¹ * ‖(fderiv ℝ Φ x₁ - fderiv ℝ Φ x₂) v‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_matVec_le_frobNorm_mul _ _) (norm_matVec_le_frobNorm_mul _ _))
      _ ≤ (((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * ‖x₁ - x₂‖) * (M₁ * ‖v‖) +
          (Real.sqrt N / κ) * ((M₂ * ‖x₁ - x₂‖) * ‖v‖) :=
          add_le_add
            (mul_le_mul hKinv_sub ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 x₁ h1) (norm_nonneg _))) (norm_nonneg _) (by positivity [sp.hM₁, sp.hM₂, sp.hκ]))
            (mul_le_mul hK2inv ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d2 x₁ x₂ h1 h2) (norm_nonneg _))) (norm_nonneg _) (by positivity [sp.hκ]))
      _ = _ := by ring
  calc ‖-(horizField Φ a₁ x₁ - horizField Φ a₁ x₂) - horizField Φ (a₁ - a₂) x₂‖
      ≤ ‖horizField Φ a₁ x₁ - horizField Φ a₁ x₂‖ + ‖horizField Φ (a₁ - a₂) x₂‖ := by
          rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
    _ ≤ M₂ * ‖a₁‖ * ‖x₁ - x₂‖ + M₁ * ‖a₁ - a₂‖ :=
          add_le_add (sp.hX_lip x₁ x₂ a₁ h1 h2) (norm_horizField_le hd2 (sp.hΦ_d1 x₂ h2) _)
    _ ≤ M₂ * ((Real.sqrt N / κ) * M₁ * ‖v‖) * ‖x₁ - x₂‖ +
        M₁ * ((((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * M₁ + (Real.sqrt N / κ) * M₂) *
          ‖x₁ - x₂‖ * ‖v‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1_norm sp.hM₂) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ha_sub sp.hM₁)
    _ = _ := by ring

/-- Exact horizontal residual vs. fiber distance equivalence when `M₂ ‖θ̃ - z_p‖ ≤ √κ / 2`. -/
lemma delta_vs_res_bounds {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θt : EuclideanSpace ℝ (Fin P)}
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hsmall : M₂ * ‖θt - projP θt‖ ≤ Real.sqrt κ / 2) :
    let zp := projP θt
    let δ := θt - zp
    let r := Φ θt - y
    let u := matVec (ntkMatrix Φ zp)⁻¹ r
    ‖δ‖ ≤ (2 / Real.sqrt κ) * ‖r‖ ∧
    ‖r‖ ≤ (M₁ + Real.sqrt κ / 2) * ‖δ‖ ∧
    ‖u‖ ≤ κ⁻¹ * ‖r‖ ∧
    ‖δ - horizField Φ u zp‖ ≤ (M₁ * M₂ / κ) * ‖δ‖ ^ 2 := by
  intro zp δ r u
  have hzp : ∃ t ∈ Set.Icc 0 T, ‖zp - z t‖ < ρ := sp.hprojP_inTube θt hθt
  have hfzp : Φ zp = y := sp.hprojP_fiber θt hθt
  have hd_zp : DifferentiableAt ℝ Φ zp := (sp.hΦ_C2 zp hzp).differentiableAt (by norm_num)
  have hK : O39.IsSPDMat (ntkMatrix Φ zp) := ntkMatrix_spd_of_surjective hd_zp (sp.hΦ_surj zp hzp hfzp)
  have hδ_orth : δ ∈ (vertSpace Φ zp)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    have := sp.hprojP_orth θt hθt v hv
    rw [real_inner_comm]
    have hneg : δ = -(zp - θt) := by dsimp [δ, zp]; abel
    rw [hneg, inner_neg_left, this, neg_zero]
  set v : EuclideanSpace ℝ (Fin N) := matVec (ntkMatrix Φ zp)⁻¹ (fderiv ℝ Φ zp δ)
  have hδ_eq : δ = horizField Φ v zp := by
    have hpv := vertProj_formula_of_spd hd_zp hK δ
    have hpv0 : vertProj Φ zp δ = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ zp)).mpr hδ_orth
    rw [hpv0] at hpv
    exact sub_eq_zero.mp hpv.symm
  have hJδ_eq : fderiv ℝ Φ zp δ = matVec (ntkMatrix Φ zp) v := by
    ext i
    have h1 := inner_horizField_eq_inner_fderiv (basisVec i) hd_zp δ
    have h2 : inner ℝ (horizField Φ (basisVec i) zp) δ = (ntkMatrix Φ zp *ᵥ v.ofLp) i := by
      rw [hδ_eq, horizField_sum_basis hd_zp v.ofLp, inner_sum]
      simp only [Matrix.mulVec, dotProduct, ntkMatrix, Matrix.of_apply, ntk2]
      refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
    have h3 : inner ℝ (basisVec i) (fderiv ℝ Φ zp δ) = (fderiv ℝ Φ zp δ) i := by
      simp [basisVec, PiLp.inner_apply]
    change (fderiv ℝ Φ zp δ) i = (ntkMatrix Φ zp *ᵥ v.ofLp) i
    linarith
  have hJδ_ge : Real.sqrt κ * ‖δ‖ ≤ ‖fderiv ℝ Φ zp δ‖ := by
    have hδ_sq : ‖δ‖ ^ 2 = inner ℝ v (fderiv ℝ Φ zp δ) := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [show inner ℝ δ δ = inner ℝ (horizField Φ v zp) δ by rw [← hδ_eq]]
      exact inner_horizField_eq_inner_fderiv v hd_zp δ
    have hK_lo : κ * ‖v‖ ^ 2 ≤ ‖δ‖ ^ 2 := by
      have h := sp.hK_eig zp hzp hfzp v.ofLp
      have hv_sq : dotProduct v.ofLp v.ofLp = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      have hdot : dotProduct v.ofLp (ntkMatrix Φ zp *ᵥ v.ofLp) = inner ℝ v (fderiv ℝ Φ zp δ) := by
        rw [hJδ_eq]; simp [dotProduct, matVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hv_sq, hdot, ← hδ_sq] at h
      exact h
    have hcs : ‖δ‖ ^ 2 ≤ ‖v‖ * ‖fderiv ℝ Φ zp δ‖ := by
      rw [hδ_sq]; exact real_inner_le_norm _ _
    have hsq : (Real.sqrt κ * ‖δ‖) ^ 2 ≤ ‖fderiv ℝ Φ zp δ‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt sp.hκ.le]
      by_cases hδ0 : ‖δ‖ = 0
      · simp [hδ0]
      · have hδ_pos : 0 < ‖δ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
        have h4 : κ * ‖δ‖ ^ 4 ≤ ‖δ‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2 := by
          have hv2 : ‖δ‖ ^ 4 ≤ ‖v‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2 := by
            have h1 := pow_le_pow_left₀ (sq_nonneg ‖δ‖) hcs 2
            calc ‖δ‖ ^ 4 = (‖δ‖ ^ 2) ^ 2 := by ring
              _ ≤ (‖v‖ * ‖fderiv ℝ Φ zp δ‖) ^ 2 := h1
              _ = ‖v‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2 := by ring
          have hm := mul_le_mul_of_nonneg_right hK_lo (sq_nonneg ‖fderiv ℝ Φ zp δ‖)
          calc κ * ‖δ‖ ^ 4 ≤ κ * (‖v‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2) := mul_le_mul_of_nonneg_left hv2 sp.hκ.le
            _ = κ * ‖v‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2 := by ring
            _ ≤ ‖δ‖ ^ 2 * ‖fderiv ℝ Φ zp δ‖ ^ 2 := hm
        have hpos2 : 0 < ‖δ‖ ^ 2 := sq_pos_of_pos hδ_pos
        exact le_of_mul_le_mul_left (by simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using h4) hpos2
    nlinarith [Real.sqrt_nonneg κ, norm_nonneg δ, norm_nonneg (fderiv ℝ Φ zp δ)]
  have htay : ‖r - fderiv ℝ Φ zp δ‖ ≤ M₂ * ‖δ‖ ^ 2 := by
    simpa [r, hfzp, δ] using sp.hΦ_tay2 θt zp hθt hzp
  have h1 : ‖δ‖ ≤ (2 / Real.sqrt κ) * ‖r‖ := by
    have htri : ‖fderiv ℝ Φ zp δ‖ ≤ ‖r‖ + ‖r - fderiv ℝ Φ zp δ‖ := by
      have := norm_add_le r (fderiv ℝ Φ zp δ - r)
      have hsub : ‖fderiv ℝ Φ zp δ - r‖ = ‖r - fderiv ℝ Φ zp δ‖ := norm_sub_rev _ _
      rw [hsub] at this; simpa using this
    have hsqrt_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr sp.hκ
    have hstep : (Real.sqrt κ / 2) * ‖δ‖ ≤ ‖r‖ := by nlinarith [hJδ_ge, htri, htay, hsmall, norm_nonneg δ]
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 2 / Real.sqrt κ by positivity)
    calc ‖δ‖ = (2 / Real.sqrt κ) * ((Real.sqrt κ / 2) * ‖δ‖) := by field_simp
      _ ≤ (2 / Real.sqrt κ) * ‖r‖ := hmul
  have h2 : ‖r‖ ≤ (M₁ + Real.sqrt κ / 2) * ‖δ‖ := by
    have htri : ‖r‖ ≤ ‖fderiv ℝ Φ zp δ‖ + ‖r - fderiv ℝ Φ zp δ‖ := by
      have := norm_add_le (fderiv ℝ Φ zp δ) (r - fderiv ℝ Φ zp δ)
      simpa using this
    have hJ : ‖fderiv ℝ Φ zp δ‖ ≤ M₁ * ‖δ‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (sp.hΦ_d1 zp hzp) (norm_nonneg _))
    nlinarith [htay, hsmall, norm_nonneg δ]
  have hKinv_op : ∀ w : EuclideanSpace ℝ (Fin N), ‖matVec (ntkMatrix Φ zp)⁻¹ w‖ ≤ κ⁻¹ * ‖w‖ := by
    intro w
    rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
    have hKinv : (ntkMatrix Φ zp)⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
      have hmul : ntkMatrix Φ zp * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
        rw [hE.2.2]
        calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
            = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
                simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
                rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * 1 * Uᵀ := by
                congr 2; ext i j
                simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
                split_ifs with h
                · exact mul_inv_cancel₀ (hpos i).ne'
                · rfl
          _ = 1 := by rw [Matrix.mul_one, hE.2.1]
      calc (ntkMatrix Φ zp)⁻¹
          = (ntkMatrix Φ zp)⁻¹ * (ntkMatrix Φ zp * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)) := by
              rw [hmul, Matrix.mul_one]
        _ = ((ntkMatrix Φ zp)⁻¹ * ntkMatrix Φ zp) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
              rw [Matrix.nonsing_inv_mul _ (inv_spd_isUnit hK), Matrix.one_mul]
    set q : Fin N → ℝ := Uᵀ *ᵥ w.ofLp
    have hq_sq : dotProduct q q = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have : dotProduct q q = dotProduct w.ofLp w.ofLp := by
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec, dotProduct_comm]
      rw [this]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hsq : ‖matVec (ntkMatrix Φ zp)⁻¹ w‖ ^ 2 ≤ (κ⁻¹ * ‖w‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hq_sq, dotProduct, Finset.mul_sum]
      set s : Fin N → ℝ := Matrix.diagonal (fun i => (lam i)⁻¹) *ᵥ q
      have hdot : ∑ i : Fin N, ‖(matVec (ntkMatrix Φ zp)⁻¹ w) i‖ ^ 2 = dotProduct s s := by
        have hUs : (ntkMatrix Φ zp)⁻¹ *ᵥ w.ofLp = U *ᵥ s := by
          rw [hKinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        calc ∑ i : Fin N, ‖(matVec (ntkMatrix Φ zp)⁻¹ w) i‖ ^ 2
            = dotProduct ((ntkMatrix Φ zp)⁻¹ *ᵥ w.ofLp) ((ntkMatrix Φ zp)⁻¹ *ᵥ w.ofLp) := by
                simp [matVec, dotProduct, Real.norm_eq_abs, sq]
          _ = dotProduct (U *ᵥ s) (U *ᵥ s) := by rw [hUs]
          _ = dotProduct s s := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                  hE.1, Matrix.one_mulVec]
      rw [hdot, dotProduct]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := eigen_ge_of_quad_ge hE (sp.hK_eig zp hzp hfzp) i
      have hinv := inv_anti₀ sp.hκ hi
      simp only [s, Matrix.mulVec_diagonal]
      have hsq_inv : ((lam i)⁻¹) ^ 2 ≤ (κ⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (hpos i).le) hinv 2
      have := mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg (q i))
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
    exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr sp.hκ.le) (norm_nonneg w))
  have h3 : ‖u‖ ≤ κ⁻¹ * ‖r‖ := hKinv_op r
  have h4 : ‖δ - horizField Φ u zp‖ ≤ (M₁ * M₂ / κ) * ‖δ‖ ^ 2 := by
    have hsub : δ - horizField Φ u zp = horizField Φ (v - u) zp := by
      rw [hδ_eq]
      apply ext_inner_right ℝ; intro w
      rw [inner_sub_left, inner_horizField_eq_inner_fderiv _ hd_zp w,
        inner_horizField_eq_inner_fderiv _ hd_zp w, inner_horizField_eq_inner_fderiv _ hd_zp w,
        inner_sub_left]
    rw [hsub]
    have hvu : ‖v - u‖ ≤ (M₂ / κ) * ‖δ‖ ^ 2 := by
      rw [show v - u = matVec (ntkMatrix Φ zp)⁻¹ (fderiv ℝ Φ zp δ - r) from
        (matVec_map_sub _ _ _).symm]
      calc ‖matVec (ntkMatrix Φ zp)⁻¹ (fderiv ℝ Φ zp δ - r)‖
          ≤ κ⁻¹ * ‖fderiv ℝ Φ zp δ - r‖ := hKinv_op _
        _ ≤ κ⁻¹ * (M₂ * ‖δ‖ ^ 2) := by
            rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left htay (inv_nonneg.mpr sp.hκ.le)
        _ = (M₂ / κ) * ‖δ‖ ^ 2 := by ring
    calc ‖horizField Φ (v - u) zp‖
        ≤ M₁ * ‖v - u‖ := norm_horizField_le hd_zp (sp.hΦ_d1 zp hzp) _
      _ ≤ M₁ * ((M₂ / κ) * ‖δ‖ ^ 2) := mul_le_mul_of_nonneg_left hvu sp.hM₁
      _ = (M₁ * M₂ / κ) * ‖δ‖ ^ 2 := by ring
  exact ⟨h1, h2, h3, h4⟩

/-- Reduced-flow Euler discretization error from `hz_ode` and Lipschitzness of `anisoDrift`. -/
lemma ode_euler_bounds {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {Lz Ldrift : ℝ} (hLz_nn : 0 ≤ Lz) (hLd_nn : 0 ≤ Ldrift)
    (hLz : ∀ t ∈ Set.Icc 0 T,
      ‖anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤ Lz)
    (hLd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      ‖anisoDrift Φ (z s) (ntkMatrix Φ (z s)) (lyapInv (ntkMatrix Φ (z s)) SigmaM) -
        anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤
        Ldrift * ‖z s - z t‖) :
    (∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖z s - z t‖ ≤ Lz * |s - t|) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ h : ℝ, 0 ≤ h → s + h ∈ Set.Icc 0 T →
      ‖z (s + h) - z s -
        h • anisoDrift Φ (z s) (ntkMatrix Φ (z s)) (lyapInv (ntkMatrix Φ (z s)) SigmaM)‖ ≤
        Ldrift * Lz * h ^ 2) := by
  have hlip : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ‖z s - z t‖ ≤ Lz * |s - t| := by
    intro s hs t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (sp.hz_ode u hu).hasDerivWithinAt) hLz (convex_Icc 0 T) ht hs
    simpa [Real.norm_eq_abs] using hmv
  refine ⟨hlip, ?_⟩
  intro s hs h hh hsh
  let v := anisoDrift Φ (z s) (ntkMatrix Φ (z s)) (lyapInv (ntkMatrix Φ (z s)) SigmaM)
  let g : ℝ → EuclideanSpace ℝ (Fin P) := fun u => z u - u • v
  have hg_deriv : ∀ u ∈ Set.Icc s (s + h),
      HasDerivWithinAt g
        (anisoDrift Φ (z u) (ntkMatrix Φ (z u)) (lyapInv (ntkMatrix Φ (z u)) SigmaM) - v)
        (Set.Icc s (s + h)) u := by
    intro u hu
    have huT : u ∈ Set.Icc 0 T := ⟨le_trans hs.1 hu.1, le_trans hu.2 hsh.2⟩
    have hlin : HasDerivAt (fun t : ℝ => t • v) v u := by
      simpa using (hasDerivAt_id u).smul_const v
    exact ((sp.hz_ode u huT).sub hlin).hasDerivWithinAt
  have hg_bound : ∀ u ∈ Set.Icc s (s + h),
      ‖anisoDrift Φ (z u) (ntkMatrix Φ (z u)) (lyapInv (ntkMatrix Φ (z u)) SigmaM) - v‖ ≤
        Ldrift * Lz * h := by
    intro u hu
    have huT : u ∈ Set.Icc 0 T := ⟨le_trans hs.1 hu.1, le_trans hu.2 hsh.2⟩
    calc ‖anisoDrift Φ (z u) (ntkMatrix Φ (z u)) (lyapInv (ntkMatrix Φ (z u)) SigmaM) - v‖
        ≤ Ldrift * ‖z u - z s‖ := hLd u huT s hs
      _ ≤ Ldrift * (Lz * |u - s|) := mul_le_mul_of_nonneg_left (hlip u huT s hs) hLd_nn
      _ ≤ Ldrift * (Lz * h) := by
          apply mul_le_mul_of_nonneg_left _ hLd_nn
          apply mul_le_mul_of_nonneg_left _ hLz_nn
          rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]
      _ = Ldrift * Lz * h := by ring
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hg_deriv hg_bound (convex_Icc s (s + h)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hsub : g (s + h) - g s = z (s + h) - z s - h • v := by
    simp only [g, add_smul]; abel
  have habs : ‖(s + h) - s‖ = h := by rw [add_sub_cancel_left, Real.norm_of_nonneg hh]
  rw [hsub, habs] at hmv
  linarith

/-- Zero conditional mean of `horizField Φ (matVec (B ω - 1) r - ξ ω) θ` under `ShockSpec`. -/
lemma integral_horizField_noise_eq_zero {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀} {SigmaM : Matrix (Fin N) (Fin N) ℝ} {CB Cξ : ℝ}
    (S : ShockSpec ν SigmaM CB Cξ)
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {θ : EuclideanSpace ℝ (Fin P)} (hΦ : DifferentiableAt ℝ Φ θ)
    (r : EuclideanSpace ℝ (Fin N)) (L : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ) :
    ∫ ω, L (horizField Φ (matVec (S.B ω - 1) r - S.ξ ω) θ) ∂ν = 0 := by
  haveI := S.hprob
  have hlin : ∀ ω : Ω₀,
      L (horizField Φ (matVec (S.B ω - 1) r - S.ξ ω) θ) =
        ∑ i : Fin N, (∑ j : Fin N, (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j - (S.ξ ω) i) *
          L (horizField Φ (basisVec i) θ) := by
    intro ω
    rw [horizField_sum_basis hΦ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
  simp_rw [hlin]
  have hint_B : ∀ i j : Fin N,
      MeasureTheory.Integrable (fun ω => (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j) ν := by
    intro i j
    refine MeasureTheory.Integrable.of_bound
      (((S.hB_meas i j).sub measurable_const).mul_const (r j)).aestronglyMeasurable
      ((CB + 1) * |r j|) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |S.B ω i j| ≤ CB := (frobNorm_entry_le (S.B ω) i j).trans (S.hB_bound ω)
    have h2 : |(1 : Matrix (Fin N) (Fin N) ℝ) i j| ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
  have hint_ξ : ∀ i : Fin N, MeasureTheory.Integrable (fun ω => (S.ξ ω) i) ν := by
    intro i
    refine MeasureTheory.Integrable.of_bound
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp S.hξ_meas).aestronglyMeasurable
      Cξ (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le (S.ξ ω) i).trans (S.hξ_bound ω))
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub (MeasureTheory.integrable_finset_sum _ fun j _ => hint_B i j) (hint_ξ i),
      S.hξ_mean i, sub_zero, MeasureTheory.integral_finset_sum _ fun j _ => hint_B i j]
    have hsum0 : ∑ j : Fin N, ∫ ω, (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j ∂ν = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub (by
          refine MeasureTheory.Integrable.of_bound (S.hB_meas i j).aestronglyMeasurable CB
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]; exact (frobNorm_entry_le _ i j).trans (S.hB_bound ω)))
          (MeasureTheory.integrable_const _),
        S.hB_mean i j, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
        sub_self, zero_mul]
    rw [hsum0, zero_mul]
  · intro i _
    exact ((MeasureTheory.integrable_finset_sum _ fun j _ => hint_B i j).sub (hint_ξ i)).mul_const _

/-- Zero conditional mean of any linear functional applied to `B ω - 1` times `r` minus `ξ ω`. -/
lemma integral_vec_noise_eq_zero {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀} {SigmaM : Matrix (Fin N) (Fin N) ℝ} {CB Cξ : ℝ}
    (S : ShockSpec ν SigmaM CB Cξ) (r : EuclideanSpace ℝ (Fin N))
    (L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] ℝ) :
    ∫ ω, L (matVec (S.B ω - 1) r - S.ξ ω) ∂ν = 0 := by
  haveI := S.hprob
  have hlin : ∀ ω : Ω₀,
      L (matVec (S.B ω - 1) r - S.ξ ω) =
        ∑ i : Fin N, (∑ j : Fin N, (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j - (S.ξ ω) i) *
          L (basisVec i) := by
    intro ω
    have hv : matVec (S.B ω - 1) r - S.ξ ω =
        ∑ i : Fin N, ((matVec (S.B ω - 1) r - S.ξ ω) i) • basisVec i := by
      ext k; simp [basisVec, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
  simp_rw [hlin]
  have hint_B : ∀ i j : Fin N,
      MeasureTheory.Integrable (fun ω => (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j) ν := by
    intro i j
    refine MeasureTheory.Integrable.of_bound
      (((S.hB_meas i j).sub measurable_const).mul_const (r j)).aestronglyMeasurable
      ((CB + 1) * |r j|) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |S.B ω i j| ≤ CB := (frobNorm_entry_le (S.B ω) i j).trans (S.hB_bound ω)
    have h2 : |(1 : Matrix (Fin N) (Fin N) ℝ) i j| ≤ 1 := by
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
  have hint_ξ : ∀ i : Fin N, MeasureTheory.Integrable (fun ω => (S.ξ ω) i) ν := by
    intro i
    refine MeasureTheory.Integrable.of_bound
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp S.hξ_meas).aestronglyMeasurable
      Cξ (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le (S.ξ ω) i).trans (S.hξ_bound ω))
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_mul_const,
      MeasureTheory.integral_sub (MeasureTheory.integrable_finset_sum _ fun j _ => hint_B i j) (hint_ξ i),
      S.hξ_mean i, sub_zero, MeasureTheory.integral_finset_sum _ fun j _ => hint_B i j]
    have hsum0 : ∑ j : Fin N, ∫ ω, (S.B ω i j - (1 : Matrix (Fin N) (Fin N) ℝ) i j) * r j ∂ν = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub (by
          refine MeasureTheory.Integrable.of_bound (S.hB_meas i j).aestronglyMeasurable CB
            (Filter.Eventually.of_forall fun ω => by
              rw [Real.norm_eq_abs]; exact (frobNorm_entry_le _ i j).trans (S.hB_bound ω)))
          (MeasureTheory.integrable_const _),
        S.hB_mean i j, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
        sub_self, zero_mul]
    rw [hsum0, zero_mul]
  · intro i _
    exact ((MeasureTheory.integrable_finset_sum _ fun j _ => hint_B i j).sub (hint_ξ i)).mul_const _

/-- Zero conditional mean of any linear functional on `vecOuter (ξ ω) (ξ ω) - SigmaM`. -/
lemma integral_outer_xi_sub_eq_zero {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀} {SigmaM : Matrix (Fin N) (Fin N) ℝ} {CB Cξ : ℝ}
    (S : ShockSpec ν SigmaM CB Cξ) (L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ) :
    ∫ ω, L (vecOuter (S.ξ ω) (S.ξ ω) - SigmaM) ∂ν = 0 := by
  haveI := S.hprob
  have hlin : ∀ ω : Ω₀, L (vecOuter (S.ξ ω) (S.ξ ω) - SigmaM) =
      ∑ i : Fin N, ∑ j : Fin N, ((S.ξ ω) i * (S.ξ ω) j - SigmaM i j) *
        L (Matrix.single i j (1 : ℝ)) := by
    intro ω
    have hM : vecOuter (S.ξ ω) (S.ξ ω) - SigmaM =
        ∑ i : Fin N, ∑ j : Fin N, ((S.ξ ω) i * (S.ξ ω) j - SigmaM i j) •
          Matrix.single i j (1 : ℝ) := by
      ext a b
      simp only [Matrix.sub_apply, vecOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_and]
      simp [Finset.sum_ite_eq']
    rw [hM, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hlin]
  have hint : ∀ i j : Fin N,
      MeasureTheory.Integrable (fun ω => (S.ξ ω) i * (S.ξ ω) j) ν := by
    intro i j
    refine MeasureTheory.Integrable.of_bound
      (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp S.hξ_meas).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp S.hξ_meas)).aestronglyMeasurable
      (Cξ ^ 2) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        have hi := (PiLp.norm_apply_le (S.ξ ω) i).trans (S.hξ_bound ω)
        have hj := (PiLp.norm_apply_le (S.ξ ω) j).trans (S.hξ_bound ω)
        simpa [sq] using mul_le_mul hi hj (abs_nonneg _) S.hCξ_nn)
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_mul_const,
        MeasureTheory.integral_sub (hint i j) (MeasureTheory.integrable_const _),
        S.hξ_cov i j, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
        sub_self, zero_mul]
    · intro j _; exact ((hint i j).sub (MeasureTheory.integrable_const _)).mul_const _
  · intro i _; exact MeasureTheory.integrable_finset_sum _ fun j _ =>
      ((hint i j).sub (MeasureTheory.integrable_const _)).mul_const _

/-- Zero conditional mean of `L (vecOuter u v + vecOuter v u)` when `v` has zero mean. -/
lemma integral_sym_outer_eq_zero {N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀} [MeasureTheory.IsProbabilityMeasure ν]
    (u : EuclideanSpace ℝ (Fin N)) (v : Ω₀ → EuclideanSpace ℝ (Fin N)) {C : ℝ}
    (hv_meas : Measurable v) (hv_bound : ∀ ω, ‖v ω‖ ≤ C)
    (hv_mean : ∀ i : Fin N, ∫ ω, (v ω) i ∂ν = 0)
    (L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ) :
    ∫ ω, L (vecOuter u (v ω) + vecOuter (v ω) u) ∂ν = 0 := by
  have hlin : ∀ ω : Ω₀, L (vecOuter u (v ω) + vecOuter (v ω) u) =
      ∑ i : Fin N, (v ω) i * L (vecOuter u (basisVec i) + vecOuter (basisVec i) u) := by
    intro ω
    have hv : v ω = ∑ i : Fin N, (v ω) i • basisVec i := by
      ext k; simp [basisVec, Pi.single_apply]
    have hM : vecOuter u (v ω) + vecOuter (v ω) u =
        ∑ i : Fin N, (v ω) i • (vecOuter u (basisVec i) + vecOuter (basisVec i) u) := by
      ext a b
      simp only [Matrix.add_apply, vecOuter, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, basisVec, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      have hs1 : ∑ x : Fin N, (v ω).ofLp x * (u.ofLp a * if b = x then (1 : ℝ) else 0) =
          u.ofLp a * (v ω).ofLp b := by
        simp [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]; ring
      have hs2 : ∑ x : Fin N, (v ω).ofLp x * ((if a = x then (1 : ℝ) else 0) * u.ofLp b) =
          (v ω).ofLp a * u.ofLp b := by
        simp [ite_mul, one_mul, zero_mul, mul_ite, Finset.sum_ite_eq]
      rw [hs1, hs2]
    rw [hM, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hlin]
  have hint : ∀ i : Fin N, MeasureTheory.Integrable (fun ω => (v ω) i) ν := fun i =>
    MeasureTheory.Integrable.of_bound
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hv_meas).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact (PiLp.norm_apply_le (v ω) i).trans (hv_bound ω))
  rw [MeasureTheory.integral_finset_sum]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_mul_const, hv_mean i, zero_mul]
  · intro i _; exact (hint i).mul_const _

/-- Lipschitz constant helper for `vertCoupling`, `anisoDrift`, and `lyapInv` corrector on `U ∩ Γ`. -/
lemma norm_anisoDrift_sub_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {x₁ x₂ : EuclideanSpace ℝ (Fin P)}
    (h1 : ∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) (hf1 : Φ x₁ = y)
    (h2 : ∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) (hf2 : Φ x₂ = y)
    (X : Matrix (Fin N) (Fin N) ℝ) :
    let LKm := 2 * (N : ℝ) * M₁ * M₂
    let LPV := M₂ * (Real.sqrt N / κ) * M₁ +
      M₁ * (((N : ℝ) / κ ^ 2) * LKm * M₁ + (Real.sqrt N / κ) * M₂)
    let LS := LPV * M₁ * M₂ + M₃ * M₁ + M₂ * M₂
    let LD := (N : ℝ) * (LKm * M₁ * M₂ + Real.sqrt N * M₁ ^ 2 * LS)
    ‖anisoDrift Φ x₁ (ntkMatrix Φ x₁) X - anisoDrift Φ x₂ (ntkMatrix Φ x₂) X‖ ≤
      LD * ‖x₁ - x₂‖ * frobNorm X := by
  intro LKm LPV LS LD
  have hd1 := (sp.hΦ_C2 x₁ h1).differentiableAt (by norm_num)
  have hd2 := (sp.hΦ_C2 x₂ h2).differentiableAt (by norm_num)
  have hK2 := ntkMatrix_spd_of_surjective hd2 (sp.hΦ_surj x₂ h2 hf2)
  have hK2f : frobNorm (ntkMatrix Φ x₂) ≤ Real.sqrt N * M₁ ^ 2 :=
    frobNorm_spd_le hK2 (sq_nonneg M₁) (ntkMatrix_quad_le hd2 (sp.hΦ_d1 x₂ h2))
  have hS1 : ∀ i j : Fin N, ‖vertCoupling Φ x₁ (basisVec i) (basisVec j)‖ ≤ M₁ * M₂ := by
    intro i j
    calc ‖vertProj Φ x₁ (fderiv ℝ (horizField Φ (basisVec i)) x₁ (horizField Φ (basisVec j) x₁))‖
        ≤ ‖fderiv ℝ (horizField Φ (basisVec i)) x₁ (horizField Φ (basisVec j) x₁)‖ :=
          Submodule.norm_starProjection_apply_le _ _
      _ ≤ (M₂ * ‖basisVec i‖) * (M₁ * ‖basisVec j‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (sp.hX_d1 x₁ (basisVec i) h1) (norm_horizField_le hd1 (sp.hΦ_d1 x₁ h1) (basisVec j))
              (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _)))
      _ = M₁ * M₂ := by rw [norm_basisVec, norm_basisVec]; ring
  have hS_sub : ∀ i j : Fin N,
      ‖vertCoupling Φ x₁ (basisVec i) (basisVec j) - vertCoupling Φ x₂ (basisVec i) (basisVec j)‖ ≤
        LS * ‖x₁ - x₂‖ := by
    intro i j
    set r1 := rawCoupling Φ x₁ (basisVec i) (basisVec j)
    set r2 := rawCoupling Φ x₂ (basisVec i) (basisVec j)
    have hr2 : ‖r2‖ ≤ M₁ * M₂ := by
      calc ‖fderiv ℝ (horizField Φ (basisVec i)) x₂ (horizField Φ (basisVec j) x₂)‖
          ≤ (M₂ * ‖basisVec i‖) * (M₁ * ‖basisVec j‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hX_d1 x₂ (basisVec i) h2) (norm_horizField_le hd2 (sp.hΦ_d1 x₂ h2) (basisVec j))
                (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _)))
        _ = M₁ * M₂ := by rw [norm_basisVec, norm_basisVec]; ring
    have hr_sub : ‖r1 - r2‖ ≤ (M₃ * M₁ + M₂ * M₂) * ‖x₁ - x₂‖ := by
      have hsp : r1 - r2 =
          (fderiv ℝ (horizField Φ (basisVec i)) x₁ - fderiv ℝ (horizField Φ (basisVec i)) x₂)
            (horizField Φ (basisVec j) x₁) +
          fderiv ℝ (horizField Φ (basisVec i)) x₂
            (horizField Φ (basisVec j) x₁ - horizField Φ (basisVec j) x₂) := by
        simp only [r1, r2, rawCoupling, ContinuousLinearMap.sub_apply, map_sub]; abel
      rw [hsp]
      calc ‖(fderiv ℝ (horizField Φ (basisVec i)) x₁ - fderiv ℝ (horizField Φ (basisVec i)) x₂) (horizField Φ (basisVec j) x₁) +
            fderiv ℝ (horizField Φ (basisVec i)) x₂ (horizField Φ (basisVec j) x₁ - horizField Φ (basisVec j) x₂)‖
          ≤ ‖(fderiv ℝ (horizField Φ (basisVec i)) x₁ - fderiv ℝ (horizField Φ (basisVec i)) x₂)
                (horizField Φ (basisVec j) x₁)‖ +
            ‖fderiv ℝ (horizField Φ (basisVec i)) x₂
                (horizField Φ (basisVec j) x₁ - horizField Φ (basisVec j) x₂)‖ := norm_add_le _ _
        _ ≤ (M₃ * ‖basisVec i‖ * ‖x₁ - x₂‖) * (M₁ * ‖basisVec j‖) +
            (M₂ * ‖basisVec i‖) * (M₂ * ‖basisVec j‖ * ‖x₁ - x₂‖) :=
            add_le_add
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hX_d2 x₁ x₂ (basisVec i) h1 h2)
                  (norm_horizField_le hd1 (sp.hΦ_d1 x₁ h1) (basisVec j))
                  (norm_nonneg _) (by positivity [sp.hM₃])))
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hX_d1 x₂ (basisVec i) h2)
                  (sp.hX_lip x₁ x₂ (basisVec j) h1 h2)
                  (norm_nonneg _) (by positivity [sp.hM₂])))
        _ = (M₃ * M₁ + M₂ * M₂) * ‖x₁ - x₂‖ := by rw [norm_basisVec, norm_basisVec]; ring
    have hsplit : vertProj Φ x₁ r1 - vertProj Φ x₂ r2 =
        vertProj Φ x₁ (r1 - r2) + (vertProj Φ x₁ r2 - vertProj Φ x₂ r2) := by
      have hm : vertProj Φ x₁ (r1 - r2) = vertProj Φ x₁ r1 - vertProj Φ x₁ r2 := map_sub _ _ _
      rw [hm]; abel
    change ‖vertProj Φ x₁ r1 - vertProj Φ x₂ r2‖ ≤ LS * ‖x₁ - x₂‖
    rw [hsplit]
    calc ‖vertProj Φ x₁ (r1 - r2) + (vertProj Φ x₁ r2 - vertProj Φ x₂ r2)‖
        ≤ ‖r1 - r2‖ + LPV * ‖x₁ - x₂‖ * ‖r2‖ :=
          (norm_add_le _ _).trans (add_le_add (Submodule.norm_starProjection_apply_le _ _)
            (norm_vertProj_sub_le sp h1 hf1 h2 hf2 r2))
      _ ≤ (M₃ * M₁ + M₂ * M₂) * ‖x₁ - x₂‖ + LPV * ‖x₁ - x₂‖ * (M₁ * M₂) :=
          add_le_add hr_sub (mul_le_mul_of_nonneg_left hr2 (by
            have hLPV_nn : 0 ≤ LPV := by dsimp [LPV, LKm]; positivity [sp.hM₁, sp.hM₂, sp.hκ]
            exact mul_nonneg hLPV_nn (norm_nonneg _)))
      _ = LS * ‖x₁ - x₂‖ := by dsimp [LS]; ring
  set A₁ := ntkMatrix Φ x₁ * X
  set A₂ := ntkMatrix Φ x₂ * X
  unfold anisoDrift
  rw [show -(∑ i, ∑ j, A₁ i j • vertCoupling Φ x₁ (basisVec i) (basisVec j)) -
      -(∑ i, ∑ j, A₂ i j • vertCoupling Φ x₂ (basisVec i) (basisVec j)) =
      -(∑ i, ∑ j, ((A₁ - A₂) i j • vertCoupling Φ x₁ (basisVec i) (basisVec j) +
        A₂ i j • (vertCoupling Φ x₁ (basisVec i) (basisVec j) -
          vertCoupling Φ x₂ (basisVec i) (basisVec j)))) by
    simp only [Matrix.sub_apply, sub_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    abel]
  rw [norm_neg]
  have hA_sub : frobNorm (A₁ - A₂) ≤ LKm * ‖x₁ - x₂‖ * frobNorm X := by
    rw [show A₁ - A₂ = (ntkMatrix Φ x₁ - ntkMatrix Φ x₂) * X from (Matrix.sub_mul _ _ _).symm]
    exact (frobNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (frobNorm_ntkMatrix_sub_le sp h1 h2) (frobNorm_nonneg X))
  have hA2 : frobNorm A₂ ≤ Real.sqrt N * M₁ ^ 2 * frobNorm X :=
    (frobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hK2f (frobNorm_nonneg X))
  calc ‖∑ i : Fin N, ∑ j : Fin N,
          ((A₁ - A₂) i j • vertCoupling Φ x₁ (basisVec i) (basisVec j) +
            A₂ i j • (vertCoupling Φ x₁ (basisVec i) (basisVec j) -
              vertCoupling Φ x₂ (basisVec i) (basisVec j)))‖
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          (|(A₁ - A₂) i j| * (M₁ * M₂) + |A₂ i j| * (LS * ‖x₁ - x₂‖)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hS1 i j) (abs_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hS_sub i j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |(A₁ - A₂) i j|) * (M₁ * M₂) +
        (∑ i, ∑ j, |A₂ i j|) * (LS * ‖x₁ - x₂‖) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ ((N : ℝ) * frobNorm (A₁ - A₂)) * (M₁ * M₂) +
        ((N : ℝ) * frobNorm A₂) * (LS * ‖x₁ - x₂‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (frobNorm_sum_entries_le _) (mul_nonneg sp.hM₁ sp.hM₂))
            (mul_le_mul_of_nonneg_right (frobNorm_sum_entries_le _) (by
              have hLS_nn : 0 ≤ LS := by dsimp [LS, LPV, LKm]; positivity [sp.hM₁, sp.hM₂, sp.hM₃, sp.hκ]
              exact mul_nonneg hLS_nn (norm_nonneg _)))
    _ ≤ ((N : ℝ) * (LKm * ‖x₁ - x₂‖ * frobNorm X)) * (M₁ * M₂) +
        ((N : ℝ) * (Real.sqrt N * M₁ ^ 2 * frobNorm X)) * (LS * ‖x₁ - x₂‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sub (Nat.cast_nonneg N))
              (mul_nonneg sp.hM₁ sp.hM₂))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 (Nat.cast_nonneg N))
              (by
                have hLS_nn : 0 ≤ LS := by dsimp [LS, LPV, LKm]; positivity [sp.hM₁, sp.hM₂, sp.hM₃, sp.hκ]
                exact mul_nonneg hLS_nn (norm_nonneg _)))
    _ = LD * ‖x₁ - x₂‖ * frobNorm X := by dsimp [LD]; ring

/-- Elementary `sqrt`-only polylog bounds: for `0 < η ≤ min (1/4) ((δ/2)⁴)` (`δ > 0`),
`1 ≤ log η⁻¹`, `√(η log η⁻¹) ≤ δ`, `η log η⁻¹ ≤ δ³`, and `η (log η⁻¹)² ≤ 4 δ²`. -/
lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h
    have hm := mul_le_mul_of_nonneg_right h hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hm
    linarith
  have hm := mul_le_mul h12 h12 hpos.le (by norm_num)
  rw [← Real.exp_add] at hm
  norm_num at hm
  exact hm

lemma sqrt_eta_log_bounds {η δ : ℝ} (hδ : 0 < δ) (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 4) (hη2 : η ≤ (δ / 2) ^ 4) :
    1 ≤ Real.log η⁻¹ ∧
    Real.sqrt (η * Real.log η⁻¹) ≤ δ ∧
    η * Real.log η⁻¹ ≤ δ ^ 3 ∧
    η * (Real.log η⁻¹) ^ 2 ≤ 4 * δ ^ 2 := by
  have hinv_ge4 : 4 ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hη0]; linarith
  have hlog_ge1 : 1 ≤ Real.log η⁻¹ := by
    have he : Real.exp 1 ≤ 4 := exp_one_le_four
    have := Real.log_le_log (Real.exp_pos 1) (he.trans hinv_ge4)
    simpa [Real.log_exp] using this
  let s : ℝ := Real.sqrt (Real.sqrt η⁻¹)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (inv_pos.mpr hη0))
  have hs4 : s ^ 4 = η⁻¹ := by
    have hs2 : s ^ 2 = Real.sqrt η⁻¹ := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (Real.sqrt η⁻¹) ^ 2 := by rw [hs2]
      _ = η⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hη0.le)
  have hη_eq : η = (s ^ 4)⁻¹ := by rw [hs4, inv_inv]
  have hlog_le : Real.log η⁻¹ ≤ 4 * s := by
    rw [← hs4, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have hs_ge : 2 / δ ≤ s := by
    have h4 : (2 / δ) ^ 4 ≤ s ^ 4 := by
      rw [hs4]
      calc (2 / δ) ^ 4 = ((δ / 2) ^ 4)⁻¹ := by field_simp
        _ ≤ η⁻¹ := inv_anti₀ hη0 hη2
    by_contra hlt; push_neg at hlt
    have hpos2 : 0 ≤ 2 / δ := by positivity
    have hsq1 : s ^ 2 < (2 / δ) ^ 2 := by nlinarith
    have hsq2 : s ^ 4 < (2 / δ) ^ 4 := by nlinarith [sq_nonneg s, sq_nonneg (2 / δ)]
    linarith
  have hlog_nn : 0 ≤ Real.log η⁻¹ := by linarith
  have h2 : η * Real.log η⁻¹ ≤ δ ^ 3 := by
    calc η * Real.log η⁻¹
        = (s ^ 4)⁻¹ * Real.log η⁻¹ := by rw [← hη_eq]
      _ ≤ (s ^ 4)⁻¹ * (4 * s) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 4 / s ^ 3 := by field_simp
      _ ≤ 4 / (2 / δ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
          have h1 : (2 / δ) ^ 2 ≤ s ^ 2 := by nlinarith [show 0 ≤ 2 / δ by positivity]
          nlinarith [show 0 ≤ 2 / δ by positivity])
      _ = δ ^ 3 / 2 := by field_simp; ring
      _ ≤ δ ^ 3 := by linarith [pow_pos hδ 3]
  have h3 : η * (Real.log η⁻¹) ^ 2 ≤ 4 * δ ^ 2 := by
    have hlsq : (Real.log η⁻¹) ^ 2 ≤ (4 * s) ^ 2 := by nlinarith
    calc η * (Real.log η⁻¹) ^ 2
        = (s ^ 4)⁻¹ * (Real.log η⁻¹) ^ 2 := by rw [← hη_eq]
      _ ≤ (s ^ 4)⁻¹ * (4 * s) ^ 2 := mul_le_mul_of_nonneg_left hlsq (by positivity)
      _ = 16 / s ^ 2 := by field_simp; ring
      _ ≤ 16 / (2 / δ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
          nlinarith [show 0 ≤ 2 / δ by positivity])
      _ = 4 * δ ^ 2 := by field_simp; ring
  have h1 : Real.sqrt (η * Real.log η⁻¹) ≤ δ := by
    refine Real.sqrt_le_iff.mpr ⟨hδ.le, ?_⟩
    have h1_le_s : 1 ≤ s := by
      have h4 : (1 : ℝ) ^ 4 ≤ s ^ 4 := by rw [hs4]; linarith
      by_contra hlt; push_neg at hlt
      have : s ^ 2 < 1 := by nlinarith
      nlinarith [sq_nonneg s]
    calc η * Real.log η⁻¹
        = (s ^ 4)⁻¹ * Real.log η⁻¹ := by rw [← hη_eq]
      _ ≤ (s ^ 4)⁻¹ * (4 * s) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 4 / s ^ 3 := by field_simp
      _ ≤ 4 / s ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ ≤ 4 / (2 / δ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
          nlinarith [show 0 ≤ 2 / δ by positivity])
      _ = δ ^ 2 := by field_simp; ring
  exact ⟨hlog_ge1, h1, h2, h3⟩

/-- Elementary super-polynomial exponential decay via 4th-degree Taylor term `x⁴ / 24 ≤ exp x`. -/
lemma exp_neg_div_eta_le {A T η : ℝ} (hA : 0 < A) (hT : 0 < T) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hη2 : η ≤ A ^ 4 / (144 * (T + 2))) :
    Real.exp (-(A / η)) ≤ η / (6 * (T + 2)) * η ^ 2 := by
  have hx : 0 ≤ A / η := div_nonneg hA.le hη0.le
  have htay : (A / η) ^ 4 / 24 ≤ Real.exp (A / η) := by
    have h := Real.sum_le_exp_of_nonneg hx 5
    have hnn : ∀ i ∈ Finset.range 5, 0 ≤ (A / η) ^ i / (Nat.factorial i : ℝ) := fun i _ =>
      by positivity
    have h4 : (A / η) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ i ∈ Finset.range 5, (A / η) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum hnn (by decide : 4 ∈ Finset.range 5)
    norm_num [Nat.factorial] at h4
    linarith
  rw [Real.exp_neg]
  calc (Real.exp (A / η))⁻¹
      ≤ ((A / η) ^ 4 / 24)⁻¹ := inv_anti₀ (by positivity) htay
    _ = 24 * η ^ 4 / A ^ 4 := by field_simp
    _ = (24 * η / A ^ 4) * η ^ 3 := by ring
    _ ≤ (1 / (6 * (T + 2))) * η ^ 3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hmul : 144 * (T + 2) * η ≤ A ^ 4 := by
          have := mul_le_mul_of_nonneg_left hη2 (show 0 ≤ 144 * (T + 2) by positivity)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = η / (6 * (T + 2)) * η ^ 2 := by ring

/-! ### Part 6c: Deterministic 1-Step Decompositions (Residual, `u`, `u uᵀ`, Fiber) -/

/-- Exact identity `fderiv ℝ Φ p (horizField Φ a p) = matVec (ntkMatrix Φ p) a`. -/
lemma fderiv_horizField_eq_matVec_ntkMatrix
    {P N : ℕ} {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {p : EuclideanSpace ℝ (Fin P)} (hΦ : DifferentiableAt ℝ Φ p)
    (a : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ Φ p (horizField Φ a p) = matVec (ntkMatrix Φ p) a := by
  ext i
  have h1 := inner_horizField_eq_inner_fderiv (basisVec i) hΦ (horizField Φ a p)
  have h2 : inner ℝ (horizField Φ (basisVec i) p) (horizField Φ a p) =
      (ntkMatrix Φ p *ᵥ a.ofLp) i := by
    rw [horizField_sum_basis hΦ a.ofLp, inner_sum]
    simp only [Matrix.mulVec, dotProduct, ntkMatrix, Matrix.of_apply, ntk2]
    refine Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, mul_comm]
  have h3 : inner ℝ (basisVec i) (fderiv ℝ Φ p (horizField Φ a p)) =
      (fderiv ℝ Φ p (horizField Φ a p)) i := by
    simp [basisVec, PiLp.inner_apply]
  change (fderiv ℝ Φ p (horizField Φ a p)) i = (ntkMatrix Φ p *ᵥ a.ofLp) i
  linarith

/-- Linearity of `horizField Φ · x` in its output-space costate. -/
lemma horizField_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x : E} (hΦ : DifferentiableAt ℝ Φ x)
    (a b : EuclideanSpace ℝ (Fin N)) :
    horizField Φ (a + b) x = horizField Φ a x + horizField Φ b x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_add_left, inner_horizField_eq_inner_fderiv _ hΦ w,
    inner_horizField_eq_inner_fderiv _ hΦ w, inner_horizField_eq_inner_fderiv _ hΦ w,
    inner_add_left]

lemma horizField_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x : E} (hΦ : DifferentiableAt ℝ Φ x)
    (a b : EuclideanSpace ℝ (Fin N)) :
    horizField Φ (a - b) x = horizField Φ a x - horizField Φ b x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_sub_left, inner_horizField_eq_inner_fderiv _ hΦ w,
    inner_horizField_eq_inner_fderiv _ hΦ w, inner_horizField_eq_inner_fderiv _ hΦ w,
    inner_sub_left]

lemma horizField_neg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {x : E} (hΦ : DifferentiableAt ℝ Φ x)
    (a : EuclideanSpace ℝ (Fin N)) :
    horizField Φ (-a) x = -horizField Φ a x := by
  apply ext_inner_right ℝ; intro w
  rw [inner_neg_left, inner_horizField_eq_inner_fderiv _ hΦ w,
    inner_horizField_eq_inner_fderiv _ hΦ w, inner_neg_left]

/-- Exact bilinear identity `fderiv (horizField Φ r) z (horizField Φ u z)` projected to `V_z`
equals `-anisoDrift Φ z K_z (vecOuter u u)` when `r = K_z u`. -/
lemma neg_vertProj_deriv_horizField_eq_anisoDrift {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {zp : EuclideanSpace ℝ (Fin P)} (hΦ : ContDiffAt ℝ 2 Φ zp)
    (u : EuclideanSpace ℝ (Fin N)) :
    -(vertProj Φ zp (fderiv ℝ (horizField Φ (matVec (ntkMatrix Φ zp) u)) zp (horizField Φ u zp))) =
      anisoDrift Φ zp (ntkMatrix Φ zp) (vecOuter u u) := by
  have hd : DifferentiableAt ℝ Φ zp := hΦ.differentiableAt (by norm_num)
  have hstep : fderiv ℝ (horizField Φ (matVec (ntkMatrix Φ zp) u)) zp (horizField Φ u zp) =
      ∑ i : Fin N, ∑ j : Fin N, ((matVec (ntkMatrix Φ zp) u) i * u j) •
        fderiv ℝ (horizField Φ (basisVec i)) zp (horizField Φ (basisVec j) zp) := by
    rw [fderiv_horizField_sum_basis hΦ, horizField_sum_basis hd u.ofLp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]
  rw [hstep]
  have hlin_sum : vertProj Φ zp (∑ i : Fin N, ∑ j : Fin N, ((matVec (ntkMatrix Φ zp) u) i * u j) •
      fderiv ℝ (horizField Φ (basisVec i)) zp (horizField Φ (basisVec j) zp)) =
      ∑ i : Fin N, ∑ j : Fin N, ((matVec (ntkMatrix Φ zp) u) i * u j) •
        vertCoupling Φ zp (basisVec i) (basisVec j) := by
    change (vertSpace Φ zp).starProjection _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
  rw [hlin_sum]; unfold anisoDrift; congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; simp [matVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, vecOuter, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Deterministic 1-step residual expansion:
`r̃' = (I - η K_p) r̃ - η J(θ̃) gNoise + det_r0`, with
`‖det_r0‖ ≤ C * η * (‖δ‖² + η)`. -/
lemma step_decomp_residual_local {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θ θt θt' : EuclideanSpace ℝ (Fin P)} {g gNoise : EuclideanSpace ℝ (Fin P)}
    {η cm G : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcm : 0 ≤ cm) (hG : ‖g‖ ≤ G)
    (hθ : ∃ t ∈ Set.Icc 0 T, ‖θ - z t‖ < ρ)
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hθt' : ∃ t ∈ Set.Icc 0 T, ‖θt' - z t‖ < ρ)
    (hstep : θt' = θt - η • g)
    (hshadow : ‖θ - θt‖ ≤ cm * η)
    (hsplit : g = horizField Φ (Φ θ - y) θ + gNoise)
    (hδ_small : M₂ * ‖θt - projP θt‖ ≤ Real.sqrt κ / 2) :
    let zp := projP θt
    let δ := θt - zp
    let r := Φ θt - y
    let r' := Φ θt' - y
    let det0 := r' - matVec (1 - η • ntkMatrix Φ zp) r + η • fderiv ℝ Φ θt gNoise
    let Cr0 := M₂ * G ^ 2 + M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) +
      M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)
    ‖det0‖ ≤ Cr0 * η * (‖δ‖ ^ 2 + η) := by
  intro zp δ r r' det0 Cr0
  have hzp := sp.hprojP_inTube θt hθt
  have hfzp := sp.hprojP_fiber θt hθt
  have hd_θ := (sp.hΦ_C2 θ hθ).differentiableAt (by norm_num)
  have hd_θt := (sp.hΦ_C2 θt hθt).differentiableAt (by norm_num)
  have hd_zp := (sp.hΦ_C2 zp hzp).differentiableAt (by norm_num)
  have hdb := delta_vs_res_bounds sp hθt hδ_small
  have hr_le : ‖r‖ ≤ (M₁ + Real.sqrt κ / 2) * ‖δ‖ := hdb.2.1
  set rθ := Φ θ - y
  have hr_diff : ‖rθ - r‖ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
    have heq : rθ - r = fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt)) := by
      dsimp [rθ, r]; abel
    rw [heq]
    calc ‖fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt))‖
        ≤ ‖fderiv ℝ Φ θt (θ - θt)‖ + ‖Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt)‖ := norm_add_le _ _
      _ ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt)
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hshadow 2) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη1 hη0
          have hm := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg cm))
          linarith only [hm,
            show M₁ * (cm * η) + M₂ * (cm * η) ^ 2 = M₁ * cm * η + M₂ * cm ^ 2 * η ^ 2 by ring,
            show (M₁ * cm + M₂ * cm ^ 2) * η = M₁ * cm * η + M₂ * cm ^ 2 * η by ring]
  have hRΦ : ‖r' - r + η • fderiv ℝ Φ θt g‖ ≤ M₂ * G ^ 2 * η ^ 2 := by
    have heq : r' - r + η • fderiv ℝ Φ θt g =
        Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt) := by
      have hd : θt' - θt = -(η • g) := by rw [hstep]; abel
      rw [hd, map_neg, map_smul]; dsimp [r', r]; abel
    rw [heq]
    calc ‖Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt)‖
        ≤ M₂ * ‖θt' - θt‖ ^ 2 := sp.hΦ_tay2 θt' θt hθt' hθt
      _ = M₂ * (η * ‖g‖) ^ 2 := by
          have : θt' - θt = -(η • g) := by rw [hstep]; abel
          rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hη0]
      _ ≤ M₂ * (η * G) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hG hη0) 2) sp.hM₂
      _ = M₂ * G ^ 2 * η ^ 2 := by ring
  have hJdiff : ‖fderiv ℝ Φ θt (horizField Φ rθ θ) - matVec (ntkMatrix Φ zp) r‖ ≤
      (M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) +
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η) := by
    have hKeq : matVec (ntkMatrix Φ zp) r = fderiv ℝ Φ zp (horizField Φ r zp) :=
      (fderiv_horizField_eq_matVec_ntkMatrix hd_zp r).symm
    have hsplitJ : fderiv ℝ Φ θt (horizField Φ rθ θ) - matVec (ntkMatrix Φ zp) r =
        fderiv ℝ Φ θt (horizField Φ (rθ - r) θ) +
        fderiv ℝ Φ θt (horizField Φ r θ - horizField Φ r zp) +
        (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ r zp) := by
      rw [hKeq, horizField_sub hd_θ rθ r, map_sub, map_sub, ContinuousLinearMap.sub_apply]; abel
    rw [hsplitJ]
    have ht1 : ‖fderiv ℝ Φ θt (horizField Φ (rθ - r) θ)‖ ≤
        M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * η := by
      calc ‖fderiv ℝ Φ θt (horizField Φ (rθ - r) θ)‖
          ≤ M₁ * ‖horizField Φ (rθ - r) θ‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _))
        _ ≤ M₁ * (M₁ * ‖rθ - r‖) :=
            mul_le_mul_of_nonneg_left (norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) _) sp.hM₁
        _ ≤ M₁ * (M₁ * ((M₁ * cm + M₂ * cm ^ 2) * η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_diff sp.hM₁) sp.hM₁
        _ = M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * η := by ring
    have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
      rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
      exact (norm_add_le _ _).trans (by linarith only [hshadow])
    have ht2 : ‖fderiv ℝ Φ θt (horizField Φ r θ - horizField Φ r zp)‖ ≤
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (1 + cm) * (‖δ‖ ^ 2 + η) := by
      have hprod : ‖δ‖ * (‖δ‖ + cm * η) ≤ (1 + cm) * (‖δ‖ ^ 2 + η) := by
        have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη1 hη0
        have ham : ‖δ‖ * η ≤ ‖δ‖ ^ 2 + η := by
          linarith only [sq_nonneg (‖δ‖ - η), hη2, sq_nonneg ‖δ‖, hη0]
        have h1 : ‖δ‖ * (‖δ‖ + cm * η) = ‖δ‖ ^ 2 + cm * (‖δ‖ * η) := by ring
        rw [h1]
        have h2 : cm * (‖δ‖ * η) ≤ cm * (‖δ‖ ^ 2 + η) := mul_le_mul_of_nonneg_left ham hcm
        linarith only [h2, hη0,
          show (1 + cm) * (‖δ‖ ^ 2 + η) = ‖δ‖ ^ 2 + η + cm * (‖δ‖ ^ 2 + η) by ring]
      calc ‖fderiv ℝ Φ θt (horizField Φ r θ - horizField Φ r zp)‖
          ≤ M₁ * (M₂ * ‖r‖ * ‖θ - zp‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d1 θt hθt) (sp.hX_lip θ zp r hθ hzp)
                (norm_nonneg _) sp.hM₁)
        _ ≤ M₁ * (M₂ * ((M₁ + Real.sqrt κ / 2) * ‖δ‖) * (‖δ‖ + cm * η)) := by
            apply mul_le_mul_of_nonneg_left _ sp.hM₁
            exact mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hθzp (norm_nonneg _)
              (mul_nonneg sp.hM₂ (mul_nonneg (by positivity [sp.hM₁]) (norm_nonneg _)))
        _ = M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (‖δ‖ * (‖δ‖ + cm * η)) := by ring
        _ ≤ M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ((1 + cm) * (‖δ‖ ^ 2 + η)) :=
            mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg sp.hM₁ sp.hM₂) (by positivity [sp.hM₁]))
        _ = _ := by ring
    have ht3 : ‖(fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ r zp)‖ ≤
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ‖δ‖ ^ 2 := by
      calc ‖(fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ r zp)‖
          ≤ (M₂ * ‖δ‖) * (M₁ * ‖r‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d2 θt zp hθt hzp) (norm_horizField_le hd_zp (sp.hΦ_d1 zp hzp) r)
                (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _)))
        _ ≤ (M₂ * ‖δ‖) * (M₁ * ((M₁ + Real.sqrt κ / 2) * ‖δ‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_le sp.hM₁)
              (mul_nonneg sp.hM₂ (norm_nonneg _))
        _ = M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ‖δ‖ ^ 2 := by ring
    have hnn1 : 0 ≤ M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * ‖δ‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg M₁) (add_nonneg (mul_nonneg sp.hM₁ hcm) (mul_nonneg sp.hM₂ (sq_nonneg cm)))) (sq_nonneg _)
    have hnn3 : 0 ≤ M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * η :=
      mul_nonneg (mul_nonneg (mul_nonneg sp.hM₁ sp.hM₂) (add_nonneg sp.hM₁ (by positivity))) hη0
    have hsum : M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * η +
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (1 + cm) * (‖δ‖ ^ 2 + η) +
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ‖δ‖ ^ 2 ≤
        (M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) +
          M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η) := by
      have hrew : (M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) + M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η) =
          M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * η + M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * ‖δ‖ ^ 2 +
          M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (1 + cm) * (‖δ‖ ^ 2 + η) +
          M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ‖δ‖ ^ 2 + M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * η := by ring
      linarith only [hnn1, hnn3, hrew]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ((add_le_add (add_le_add ht1 ht2) ht3).trans hsum)
  have hdet_eq : det0 = (r' - r + η • fderiv ℝ Φ θt g) -
      η • (fderiv ℝ Φ θt (horizField Φ rθ θ) - matVec (ntkMatrix Φ zp) r) := by
    dsimp [det0]
    rw [matVec_sub, matVec_one, matVec_smul]
    have hg : fderiv ℝ Φ θt g = fderiv ℝ Φ θt (horizField Φ rθ θ) + fderiv ℝ Φ θt gNoise := by
      rw [hsplit, map_add]
    rw [hg, smul_add, smul_sub]
    abel
  rw [hdet_eq]
  calc ‖(r' - r + η • fderiv ℝ Φ θt g) -
          η • (fderiv ℝ Φ θt (horizField Φ rθ θ) - matVec (ntkMatrix Φ zp) r)‖
      ≤ ‖r' - r + η • fderiv ℝ Φ θt g‖ +
        η * ‖fderiv ℝ Φ θt (horizField Φ rθ θ) - matVec (ntkMatrix Φ zp) r‖ := by
          rw [sub_eq_add_neg]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    _ ≤ M₂ * G ^ 2 * η ^ 2 +
        η * ((M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) +
          M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η)) :=
          add_le_add hRΦ (mul_le_mul_of_nonneg_left hJdiff hη0)
    _ ≤ Cr0 * η * (‖δ‖ ^ 2 + η) := by
          have hnn : 0 ≤ M₂ * G ^ 2 * η * ‖δ‖ ^ 2 :=
            mul_nonneg (mul_nonneg (mul_nonneg sp.hM₂ (sq_nonneg G)) hη0) (sq_nonneg ‖δ‖)
          have hrew : Cr0 * η * (‖δ‖ ^ 2 + η) =
              M₂ * G ^ 2 * η ^ 2 + M₂ * G ^ 2 * η * ‖δ‖ ^ 2 +
              η * ((M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) + M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η)) := by
            dsimp [Cr0]; ring
          linarith only [hnn, hrew]

set_option maxHeartbeats 800000 in
/-- Deterministic 1-step slow-fiber expansion:
`Π(θ̃') - Π(θ̃) = η • anisoDrift z_p K_p (vecOuter u u) - η • DΠ(θ̃)[gNoise] + det_z`,
with `‖det_z‖ ≤ C_z * (η * ‖δ‖³ + η² * ‖δ‖ + η³)` (for `‖δ‖ ≤ 1, η ≤ 1`). -/
lemma step_decomp_fiber_local {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θ θt θt' : EuclideanSpace ℝ (Fin P)} {g gNoise : EuclideanSpace ℝ (Fin P)}
    {g0 : EuclideanSpace ℝ (Fin P)}
    {η cm G G0 Cg1 : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcm : 0 ≤ cm)
    (hG : ‖g‖ ≤ G) (hG0 : ‖g0‖ ≤ G0) (hCg1 : 0 ≤ Cg1)
    (hθ : ∃ t ∈ Set.Icc 0 T, ‖θ - z t‖ < ρ)
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hθt' : ∃ t ∈ Set.Icc 0 T, ‖θt' - z t‖ < ρ)
    (hstep : θt' = θt - η • g)
    (hshadow : ‖θ - θt‖ ≤ cm * η)
    (hsplit : g = horizField Φ (Φ θ - y) θ + gNoise)
    (hg0_orth : g0 ∈ (vertSpace Φ (projP θt))ᗮ)
    (hg_diff : ‖g - g0‖ ≤ Cg1 * (‖θt - projP θt‖ + η))
    (hδ1 : ‖θt - projP θt‖ ≤ 1)
    (hδ_small : M₂ * ‖θt - projP θt‖ ≤ Real.sqrt κ / 2) :
    let zp := projP θt
    let δ := θt - zp
    let r := Φ θt - y
    let u := matVec (ntkMatrix Φ zp)⁻¹ r
    let detz := projP θt' - zp - η • anisoDrift Φ zp (ntkMatrix Φ zp) (vecOuter u u) +
      η • fderiv ℝ projP θt gNoise
    let Mf := M₁ + Real.sqrt κ / 2
    let CprojP := LprojP₃ * G ^ 3 + (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1)
    let Cdrift := LprojP₃ * M₁ * (Mf + M₁ * cm + M₂ * cm ^ 2) +
      LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) +
      M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) +
      M₃ * Mf * (2 + 2 * cm ^ 2) +
      M₂ * Mf * cm +
      M₂ * Mf * (M₁ * M₂ / κ)
    ‖detz‖ ≤ (CprojP + Cdrift) * (η * ‖δ‖ ^ 3 + η ^ 2 * ‖δ‖ + η ^ 3) := by
  intro zp δ r u detz Mf CprojP Cdrift
  have hzp := sp.hprojP_inTube θt hθt
  have hfzp := sp.hprojP_fiber θt hθt
  have hd_θ := (sp.hΦ_C2 θ hθ).differentiableAt (by norm_num)
  have hd_θt := (sp.hΦ_C2 θt hθt).differentiableAt (by norm_num)
  have hd_zp := (sp.hΦ_C2 zp hzp).differentiableAt (by norm_num)
  have hK := ntkMatrix_spd_of_surjective hd_zp (sp.hΦ_surj zp hzp hfzp)
  have hKu : matVec (ntkMatrix Φ zp) u = r := by
    ext i
    have := congrFun (show ntkMatrix Φ zp *ᵥ ((ntkMatrix Φ zp)⁻¹ *ᵥ r.ofLp) = r.ofLp by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (inv_spd_isUnit hK), Matrix.one_mulVec]) i
    exact this
  -- Nearest-point projection derivative identities at zp
  have hprojP_prop : (∀ w, fderiv ℝ projP zp w = vertProj Φ zp w) ∧
      (∀ w₁ w₂, w₁ ∈ (vertSpace Φ zp)ᗮ → w₂ ∈ (vertSpace Φ zp)ᗮ →
        fderiv ℝ (fderiv ℝ projP) zp w₂ w₁ = 0) := by
    have hopen : ∀ᶠ p in nhds zp, ∃ t ∈ Set.Icc 0 T, ‖p - z t‖ < ρ := by
      rcases hzp with ⟨t₀, ht₀, hlt⟩
      have hball : projP θt ∈ Metric.ball (z t₀) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
        fun p hp => ⟨t₀, ht₀, by simpa [Metric.mem_ball, dist_eq_norm] using hp⟩
    exact fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
      (sp.hΦ_C2 zp hzp) (sp.hΦ_surj zp hzp hfzp) (sp.hprojP_C2 zp hzp)
      (sp.hprojP_id zp hzp hfzp) (hopen.mono fun p hp => sp.hprojP_fiber p hp)
      (hopen.mono fun p hp => sp.hprojP_orth p hp)
  have hδ_orth : δ ∈ (vertSpace Φ zp)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [real_inner_comm, show δ = -(zp - θt) by dsimp [δ, zp]; abel, inner_neg_left,
      sp.hprojP_orth θt hθt v hv, neg_zero]
  have hX_orth : ∀ a : EuclideanSpace ℝ (Fin N), horizField Φ a zp ∈ (vertSpace Φ zp)ᗮ := by
    intro a; rw [Submodule.mem_orthogonal]; intro v hv
    rw [real_inner_comm, inner_horizField_eq_inner_fderiv a hd_zp v,
      show fderiv ℝ Φ zp v = 0 from hv, inner_zero_right]
  have hdb := delta_vs_res_bounds sp hθt hδ_small
  have hr_le : ‖r‖ ≤ Mf * ‖δ‖ := hdb.2.1
  have hδ_u : ‖δ - horizField Φ u zp‖ ≤ (M₁ * M₂ / κ) * ‖δ‖ ^ 2 := hdb.2.2.2
  have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
  set rθ := Φ θ - y
  have hr_diff : ‖rθ - r‖ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
    have heq : rθ - r = fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt)) := by
      dsimp [rθ, r]; abel
    rw [heq]
    calc ‖fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt))‖
        ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt))
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hshadow 2) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη1 hη0
          have hm := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg cm))
          linarith only [hm,
            show M₁ * (cm * η) + M₂ * (cm * η) ^ 2 = M₁ * cm * η + M₂ * cm ^ 2 * η ^ 2 by ring,
            show (M₁ * cm + M₂ * cm ^ 2) * η = M₁ * cm * η + M₂ * cm ^ 2 * η by ring]
  have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
    rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
    exact (norm_add_le _ _).trans (by linarith only [hshadow])
  -- Step 1: R_Π = Π(θ̃') - Π(θ̃) + η DΠ(θ̃)[g] ≤ CΠ (η² ‖δ‖ + η³)
  have hRprojP : ‖projP θt' - zp + η • fderiv ℝ projP θt g‖ ≤ CprojP * (η * ‖δ‖ ^ 3 + η ^ 2 * ‖δ‖ + η ^ 3) := by
    have hd2_g : ‖fderiv ℝ (fderiv ℝ projP) θt g g‖ ≤
        (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by
      have h0 : fderiv ℝ (fderiv ℝ projP) zp g0 g0 = 0 := hprojP_prop.2 g0 g0 hg0_orth hg0_orth
      have hsp : fderiv ℝ (fderiv ℝ projP) θt g g =
          (fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0 g0 +
          fderiv ℝ (fderiv ℝ projP) θt (g - g0) g +
          fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0) := by
        simp only [ContinuousLinearMap.sub_apply, map_sub, h0]; abel
      rw [hsp]
      have ht1 : ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0 g0‖ ≤
          LprojP₃ * ‖δ‖ * G0 ^ 2 := by
        calc ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0 g0‖
            ≤ ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0‖ * ‖g0‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp‖ * ‖g0‖) * ‖g0‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ((LprojP₃ * ‖δ‖) * G0) * G0 := by
              have hsub := sp.hprojP_d2_lip θt zp hθt hzp
              exact mul_le_mul
                (mul_le_mul hsub hG0 (norm_nonneg _) (mul_nonneg sp.hLprojP₃ (norm_nonneg _)))
                hG0 (norm_nonneg _) (mul_nonneg (mul_nonneg sp.hLprojP₃ (norm_nonneg _)) (le_trans (norm_nonneg _) hG0))
          _ = LprojP₃ * ‖δ‖ * G0 ^ 2 := by ring
      have ht2 : ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0) g‖ ≤ LprojP₂ * ‖g - g0‖ * G := by
        calc ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0) g‖
            ≤ ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0)‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LprojP₂ * ‖g - g0‖) * G :=
              mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm θt hθt) (norm_nonneg _)))
                hG (norm_nonneg _) (mul_nonneg sp.hLprojP₂ (norm_nonneg _))
          _ = LprojP₂ * ‖g - g0‖ * G := by ring
      have ht3 : ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖ ≤ LprojP₂ * G0 * ‖g - g0‖ := by
        calc ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖
            ≤ ‖fderiv ℝ (fderiv ℝ projP) θt g0‖ * ‖g - g0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LprojP₂ * G0) * ‖g - g0‖ :=
              mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_norm θt hθt) hG0 (norm_nonneg _) sp.hLprojP₂)) (norm_nonneg _)
          _ = LprojP₂ * G0 * ‖g - g0‖ := by ring
      have hG_nn := le_trans (norm_nonneg g) hG
      have hG0_nn := le_trans (norm_nonneg g0) hG0
      calc ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0 g0 +
              fderiv ℝ (fderiv ℝ projP) θt (g - g0) g +
              fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖
          ≤ LprojP₃ * ‖δ‖ * G0 ^ 2 + LprojP₂ * (G + G0) * ‖g - g0‖ := by
            have htri := (norm_add_le
              ((fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) zp) g0 g0 +
                fderiv ℝ (fderiv ℝ projP) θt (g - g0) g)
              (fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0))).trans
              (add_le_add (norm_add_le _ _) le_rfl)
            have hsum := add_le_add (add_le_add ht1 ht2) ht3
            linarith only [htri, hsum]
        _ ≤ LprojP₃ * (‖δ‖ + η) * G0 ^ 2 + LprojP₂ * (G + G0) * (Cg1 * (‖δ‖ + η)) :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη0) sp.hLprojP₃)
                (sq_nonneg G0))
              (mul_le_mul_of_nonneg_left hg_diff (mul_nonneg sp.hLprojP₂ (add_nonneg hG_nn hG0_nn)))
        _ = (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by ring
    have hsp : projP θt' - zp + η • fderiv ℝ projP θt g =
        (projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)) +
        (2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g := by
      have hd : θt' - θt = -(η • g) := by rw [hstep]; abel
      rw [hd]
      simp only [map_neg, map_smul, neg_neg, smul_smul, smul_neg,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply]
      dsimp [zp]; rw [show (2⁻¹ : ℝ) * (η * η) = 2⁻¹ * η ^ 2 by ring]; abel
    rw [hsp]
    have ht3 : ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖ ≤ LprojP₃ * G ^ 3 * η ^ 3 := by
      calc ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖
          ≤ LprojP₃ * ‖θt' - θt‖ ^ 3 := sp.hprojP_tay3 θt' θt hθt' hθt
        _ = LprojP₃ * (η * ‖g‖) ^ 3 := by
            rw [show θt' - θt = -(η • g) by rw [hstep]; abel, norm_neg, norm_smul,
              Real.norm_of_nonneg hη0]
        _ ≤ LprojP₃ * (η * G) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hG hη0) 3) sp.hLprojP₃
        _ = LprojP₃ * G ^ 3 * η ^ 3 := by ring
    have hq : ‖(2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g‖ ≤
        (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (η ^ 2 * ‖δ‖ + η ^ 3) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hd2_g (show 0 ≤ 2⁻¹ * η ^ 2 by positivity)).trans_eq (by ring)
    have hnn : 0 ≤ CprojP * (η * ‖δ‖ ^ 3) := by
      dsimp [CprojP]
      have hG_nn := le_trans (norm_nonneg g) hG
      have hG0_nn := le_trans (norm_nonneg g0) hG0
      positivity [sp.hLprojP₂, sp.hLprojP₃]
    have hnn1 : 0 ≤ LprojP₃ * G ^ 3 * (η ^ 2 * ‖δ‖) := by
      have hG_nn := le_trans (norm_nonneg g) hG; positivity [sp.hLprojP₃]
    refine (norm_add_le _ _).trans ?_
    dsimp [CprojP] at hnn ⊢; linarith only [ht3, hq, hnn, hnn1]
  -- Step 2: ‖DΠ(θ̃)[gBar] - P_{V_{z_p}}(D X_r(z_p)[X_u(z_p)])‖ ≤ Cdrift * (‖δ‖³ + η ‖δ‖ + η²)
  set gBar := horizField Φ rθ θ
  have hdrift : ‖fderiv ℝ projP θt gBar -
      vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp))‖ ≤
      Cdrift * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
    have hPV_g0 : vertProj Φ zp (horizField Φ r zp) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ zp)).mpr (hX_orth r)
    have hD2_g0 : fderiv ℝ (fderiv ℝ projP) zp δ (horizField Φ r zp) = 0 :=
      hprojP_prop.2 (horizField Φ r zp) δ (hX_orth r) hδ_orth
    have hPV_rr : vertProj Φ zp (horizField Φ (rθ - r) zp) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ zp)).mpr (hX_orth (rθ - r))
    have hsplitD : fderiv ℝ projP θt gBar -
        vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp)) =
        (fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar +
        fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp) +
        vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp) +
        vertProj Φ zp (horizField Φ r θ - horizField Φ r zp - fderiv ℝ (horizField Φ r) zp (θ - zp)) +
        vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt)) +
        vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp)) := by
      have hm2 : gBar = horizField Φ (rθ - r) θ + horizField Φ r θ := by
        dsimp [gBar]; rw [← horizField_add hd_θ (rθ - r) r, sub_add_cancel]
      have hm3 : fderiv ℝ (horizField Φ r) zp (θ - zp) =
          fderiv ℝ (horizField Φ r) zp (θ - θt) + fderiv ℝ (horizField Φ r) zp δ := by
        rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel, map_add]
      have hm4 : fderiv ℝ (horizField Φ r) zp δ =
          fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp) +
          fderiv ℝ (horizField Φ r) zp (horizField Φ u zp) := by
        rw [← map_add, sub_add_cancel]
      have hPV_add : ∀ a b, vertProj Φ zp (a + b) = vertProj Φ zp a + vertProj Φ zp b :=
        fun a b => map_add (Submodule.starProjection (vertSpace Φ zp)) a b
      have hPV_sub : ∀ a b, vertProj Φ zp (a - b) = vertProj Φ zp a - vertProj Φ zp b :=
        fun a b => map_sub (Submodule.starProjection (vertSpace Φ zp)) a b
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
        map_sub (fderiv ℝ (fderiv ℝ projP) zp δ), hD2_g0, sub_zero,
        hprojP_prop.1 gBar,
        hm2, hm3, hm4]
      simp only [hPV_sub, hPV_add, hPV_g0, hPV_rr, sub_zero]
      abel
    rw [hsplitD]
    have hgBar_le : ‖gBar‖ ≤ M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η) := by
      have hrθ_le : ‖rθ‖ ≤ ‖r‖ + ‖rθ - r‖ := by
        have := norm_add_le r (rθ - r); simpa using this
      calc ‖gBar‖ ≤ M₁ * ‖rθ‖ := norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) rθ
        _ ≤ M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η) :=
            mul_le_mul_of_nonneg_left (by linarith only [hrθ_le, hr_le, hr_diff]) sp.hM₁
    have hgb_sub : ‖gBar - horizField Φ r zp‖ ≤
        (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 2 + η) := by
      have hsp : gBar - horizField Φ r zp =
          horizField Φ (rθ - r) θ + (horizField Φ r θ - horizField Φ r zp) := by
        dsimp [gBar]; rw [horizField_sub hd_θ rθ r]; abel
      rw [hsp]
      have hprod : ‖δ‖ * (‖δ‖ + cm * η) ≤ (1 + cm) * (‖δ‖ ^ 2 + η) := by
        have hη2 : η ^ 2 ≤ η := by
          calc η ^ 2 = η * η := sq η
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
            _ = η := mul_one η
        have ham : ‖δ‖ * η ≤ ‖δ‖ ^ 2 + η := by
          linarith only [sq_nonneg (‖δ‖ - η), hη2, sq_nonneg ‖δ‖, hη0]
        have h1 : ‖δ‖ * (‖δ‖ + cm * η) = ‖δ‖ ^ 2 + cm * (‖δ‖ * η) := by ring
        rw [h1]
        have h2 : cm * (‖δ‖ * η) ≤ cm * (‖δ‖ ^ 2 + η) := mul_le_mul_of_nonneg_left ham hcm
        linarith only [h2, hη0,
          show (1 + cm) * (‖δ‖ ^ 2 + η) = ‖δ‖ ^ 2 + η + cm * (‖δ‖ ^ 2 + η) by ring]
      calc ‖horizField Φ (rθ - r) θ + (horizField Φ r θ - horizField Φ r zp)‖
          ≤ M₁ * ‖rθ - r‖ + M₂ * ‖r‖ * ‖θ - zp‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) _)
              (sp.hX_lip θ zp r hθ hzp))
        _ ≤ M₁ * ((M₁ * cm + M₂ * cm ^ 2) * η) + M₂ * (Mf * ‖δ‖) * (‖δ‖ + cm * η) :=
            add_le_add (mul_le_mul_of_nonneg_left hr_diff sp.hM₁)
              (mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hθzp (norm_nonneg _)
                (mul_nonneg sp.hM₂ (mul_nonneg hMf_nn (norm_nonneg _))))
        _ ≤ M₁ * (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 2 + η) +
            M₂ * Mf * ((1 + cm) * (‖δ‖ ^ 2 + η)) :=
            add_le_add (by
              have hc : 0 ≤ M₁ * (M₁ * cm + M₂ * cm ^ 2) := by positivity [sp.hM₁, sp.hM₂, hcm]
              nlinarith only [hc, sq_nonneg ‖δ‖])
              (by
                rw [show M₂ * (Mf * ‖δ‖) * (‖δ‖ + cm * η) = M₂ * Mf * (‖δ‖ * (‖δ‖ + cm * η)) by ring]
                exact mul_le_mul_of_nonneg_left hprod (mul_nonneg sp.hM₂ hMf_nn))
        _ = _ := by ring
    have ha1 : ‖(fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar‖ ≤
        LprojP₃ * M₁ * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      have hc2 : ‖δ‖ ^ 2 * η ≤ η * ‖δ‖ := by
        have hsqδ : ‖δ‖ ^ 2 ≤ ‖δ‖ := by
          calc ‖δ‖ ^ 2 = ‖δ‖ * ‖δ‖ := sq ‖δ‖
            _ ≤ ‖δ‖ * 1 := mul_le_mul_of_nonneg_left hδ1 (norm_nonneg δ)
            _ = ‖δ‖ := mul_one _
        exact (mul_le_mul_of_nonneg_right hsqδ hη0).trans (le_of_eq (mul_comm _ _))
      calc ‖(fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar‖
          ≤ (LprojP₃ * ‖δ‖ ^ 2) * ‖gBar‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d1_tay2 θt zp hθt hzp) (norm_nonneg _))
        _ ≤ (LprojP₃ * ‖δ‖ ^ 2) * (M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η)) :=
            mul_le_mul_of_nonneg_left hgBar_le (by positivity [sp.hLprojP₃])
        _ = LprojP₃ * M₁ * (Mf * ‖δ‖ ^ 3 + (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 2 * η)) := by ring
        _ ≤ LprojP₃ * M₁ * ((Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg sp.hLprojP₃ sp.hM₁)
            have hc3 : 0 ≤ M₁ * cm + M₂ * cm ^ 2 := by positivity [sp.hM₁, sp.hM₂, hcm]
            have t1 : Mf * ‖δ‖ ^ 3 ≤ Mf * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η]) hMf_nn
            have t2 : (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 2 * η) ≤
                (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [hc2, pow_nonneg (norm_nonneg δ) 3, sq_nonneg η]) hc3
            linarith only [t1, t2]
        _ = _ := by ring
    have ha2 : ‖fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp)‖ ≤
        LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) *
          (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp)‖
          ≤ (LprojP₂ * ‖δ‖) * ‖gBar - horizField Φ r zp‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm zp hzp) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (LprojP₂ * ‖δ‖) * ((M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 2 + η)) :=
            mul_le_mul_of_nonneg_left hgb_sub (mul_nonneg sp.hLprojP₂ (norm_nonneg _))
        _ = LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 3 + η * ‖δ‖) := by ring
        _ ≤ LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
            apply mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg η])
            positivity [sp.hLprojP₂, sp.hM₁, sp.hM₂, hMf_nn, hcm]
    have ha3 : ‖vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp)‖ ≤
        M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp)‖
          ≤ ‖horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp‖ :=
            Submodule.norm_starProjection_apply_le _ _
        _ ≤ M₂ * ‖rθ - r‖ * ‖θ - zp‖ := sp.hX_lip θ zp (rθ - r) hθ hzp
        _ ≤ M₂ * ((M₁ * cm + M₂ * cm ^ 2) * η) * (‖δ‖ + cm * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_diff sp.hM₂) hθzp (norm_nonneg _)
              (by positivity [sp.hM₁, sp.hM₂, hcm, hη0])
        _ ≤ M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
            have hcc : 0 ≤ M₂ * (M₁ * cm + M₂ * cm ^ 2) := by positivity [sp.hM₁, sp.hM₂, hcm]
            rw [show M₂ * ((M₁ * cm + M₂ * cm ^ 2) * η) * (‖δ‖ + cm * η) =
                M₂ * (M₁ * cm + M₂ * cm ^ 2) * (η * ‖δ‖ + cm * η ^ 2) by ring,
              show M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) =
                M₂ * (M₁ * cm + M₂ * cm ^ 2) * ((1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2)) by ring]
            apply mul_le_mul_of_nonneg_left _ hcc
            have t1 : η * ‖δ‖ ≤ ‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2 := by
              linarith only [pow_nonneg (norm_nonneg δ) 3, sq_nonneg η]
            have t2 : cm * η ^ 2 ≤ cm * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith only [pow_nonneg (norm_nonneg δ) 3, mul_nonneg hη0 (norm_nonneg δ)]) hcm
            linarith only [t1, t2]
    have ha4 : ‖vertProj Φ zp (horizField Φ r θ - horizField Φ r zp -
        fderiv ℝ (horizField Φ r) zp (θ - zp))‖ ≤
        M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      have hsq : ‖θ - zp‖ ^ 2 ≤ 2 * ‖δ‖ ^ 2 + 2 * cm ^ 2 * η ^ 2 := by
        have hp := pow_le_pow_left₀ (norm_nonneg _) hθzp 2
        nlinarith only [hp, sq_nonneg (‖δ‖ - cm * η)]
      have hηd : ‖δ‖ * η ^ 2 ≤ η * ‖δ‖ := by
        have hη2 : η ^ 2 ≤ η := by
          calc η ^ 2 = η * η := sq η
            _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
            _ = η := mul_one η
        exact (mul_le_mul_of_nonneg_left hη2 (norm_nonneg δ)).trans (le_of_eq (mul_comm _ _))
      calc ‖vertProj Φ zp (horizField Φ r θ - horizField Φ r zp - fderiv ℝ (horizField Φ r) zp (θ - zp))‖
          ≤ M₃ * ‖r‖ * ‖θ - zp‖ ^ 2 :=
            (Submodule.norm_starProjection_apply_le _ _).trans (sp.hX_tay2 θ zp r hθ hzp)
        _ ≤ M₃ * (Mf * ‖δ‖) * (2 * ‖δ‖ ^ 2 + 2 * cm ^ 2 * η ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₃) hsq (sq_nonneg _)
              (by positivity [sp.hM₃, hMf_nn])
        _ ≤ M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
            rw [show M₃ * (Mf * ‖δ‖) * (2 * ‖δ‖ ^ 2 + 2 * cm ^ 2 * η ^ 2) =
                M₃ * Mf * (2 * ‖δ‖ ^ 3 + 2 * cm ^ 2 * (‖δ‖ * η ^ 2)) by ring,
              show M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) =
                M₃ * Mf * ((2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2)) by ring]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg sp.hM₃ hMf_nn)
            have t1 : 2 * ‖δ‖ ^ 3 ≤ 2 * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
              linarith only [mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η]
            have t2 : 2 * cm ^ 2 * (‖δ‖ * η ^ 2) ≤ 2 * cm ^ 2 * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) :=
              mul_le_mul_of_nonneg_left
                (by linarith only [hηd, pow_nonneg (norm_nonneg δ) 3, sq_nonneg η])
                (by positivity)
            linarith only [t1, t2]
    have ha5 : ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt))‖ ≤
        M₂ * Mf * cm * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt))‖
          ≤ (M₂ * ‖r‖) * ‖θ - θt‖ :=
            (Submodule.norm_starProjection_apply_le _ _).trans
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hX_d1 zp r hzp) (norm_nonneg _)))
        _ ≤ (M₂ * (Mf * ‖δ‖)) * (cm * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hshadow (norm_nonneg _)
              (by positivity [sp.hM₂, hMf_nn])
        _ = M₂ * Mf * cm * (η * ‖δ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (by linarith only [pow_nonneg (norm_nonneg δ) 3, sq_nonneg η])
            (by positivity [sp.hM₂, hMf_nn, hcm])
    have ha6 : ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp))‖ ≤
        M₂ * Mf * (M₁ * M₂ / κ) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp))‖
          ≤ (M₂ * ‖r‖) * ‖δ - horizField Φ u zp‖ :=
            (Submodule.norm_starProjection_apply_le _ _).trans
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hX_d1 zp r hzp) (norm_nonneg _)))
        _ ≤ (M₂ * (Mf * ‖δ‖)) * ((M₁ * M₂ / κ) * ‖δ‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hδ_u (norm_nonneg _)
              (by positivity [sp.hM₂, hMf_nn])
        _ = M₂ * Mf * (M₁ * M₂ / κ) * ‖δ‖ ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η])
            (by positivity [sp.hM₁, sp.hM₂, hMf_nn, sp.hκ])
    have htri : ‖(fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar +
        fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp) +
        vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp) +
        vertProj Φ zp (horizField Φ r θ - horizField Φ r zp - fderiv ℝ (horizField Φ r) zp (θ - zp)) +
        vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt)) +
        vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp))‖ ≤
        ‖(fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar‖ +
        ‖fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp)‖ +
        ‖vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp)‖ +
        ‖vertProj Φ zp (horizField Φ r θ - horizField Φ r zp - fderiv ℝ (horizField Φ r) zp (θ - zp))‖ +
        ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt))‖ +
        ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp))‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    have hCeq : Cdrift * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) =
        LprojP₃ * M₁ * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) +
        LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) +
        M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) +
        M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) +
        M₂ * Mf * cm * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) +
        M₂ * Mf * (M₁ * M₂ / κ) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by dsimp [Cdrift]; ring
    linarith only [htri, ha1, ha2, ha3, ha4, ha5, ha6, hCeq]
  -- Combine Steps 1 and 2
  have hdet_eq : detz = (projP θt' - zp + η • fderiv ℝ projP θt g) -
      η • (fderiv ℝ projP θt gBar - vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp))) := by
    dsimp [detz]
    have hA : anisoDrift Φ zp (ntkMatrix Φ zp) (vecOuter u u) =
        -(vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp))) := by
      rw [← hKu]; exact (neg_vertProj_deriv_horizField_eq_anisoDrift (sp.hΦ_C2 zp hzp) u).symm
    rw [hA, hsplit, map_add, smul_add, smul_neg, smul_sub]
    abel
  rw [hdet_eq]
  calc ‖(projP θt' - zp + η • fderiv ℝ projP θt g) - η • (fderiv ℝ projP θt gBar - vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp)))‖
      ≤ ‖projP θt' - zp + η • fderiv ℝ projP θt g‖ +
        η * ‖fderiv ℝ projP θt gBar - vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (horizField Φ u zp))‖ := by
          rw [sub_eq_add_neg]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    _ ≤ CprojP * (η * ‖δ‖ ^ 3 + η ^ 2 * ‖δ‖ + η ^ 3) +
        η * (Cdrift * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2)) :=
          add_le_add hRprojP (mul_le_mul_of_nonneg_left hdrift hη0)
    _ = (CprojP + Cdrift) * (η * ‖δ‖ ^ 3 + η ^ 2 * ‖δ‖ + η ^ 3) := by ring

/-! ### Part 6d: `u`-Step, Outer-Product Step, Summation-by-Parts & Measurability -/

/-- Matrix symmetry identity `vecOuter u (matVec K u) + vecOuter (matVec K u) u = K * U + U * K`
for symmetric `K` and `U = vecOuter u u`. -/
lemma sym_vecOuter_matVec_eq_lyap {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSymmMat K) (u : EuclideanSpace ℝ (Fin N)) :
    vecOuter u (matVec K u) + vecOuter (matVec K u) u =
      K * vecOuter u u + vecOuter u u * K := by
  ext i j
  simp only [Matrix.add_apply, vecOuter, Matrix.of_apply, matVec, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  have hsym : ∀ k, K j k = K k j := fun k => by
    have := congrFun (congrFun hK k) j
    simpa [Matrix.transpose_apply] using this
  have h1 : ∑ k : Fin N, u i * (K j k * u k) = ∑ k : Fin N, u i * u k * K k j :=
    Finset.sum_congr rfl fun k _ => by rw [hsym k]; ring
  have h2 : ∑ k : Fin N, K i k * u k * u j = ∑ k : Fin N, K i k * (u k * u j) :=
    Finset.sum_congr rfl fun k _ => by ring
  linarith

/-- Exact outer-product update identity splitting martingale `M_U` and remainder `det_U`. -/
lemma vecOuter_step_decomp {N : ℕ} {K SigmaM : Matrix (Fin N) (Fin N) ℝ}
    (hK : O39.IsSymmMat K) (η : ℝ)
    (u b c e : EuclideanSpace ℝ (Fin N)) :
    let a := -(η • matVec K u)
    let u' := u + a + b + c + e
    let U := vecOuter u u
    let MU := (vecOuter u b + vecOuter b u) + (vecOuter u c + vecOuter c u) +
      (vecOuter a b + vecOuter b a) + (vecOuter b b - η ^ 2 • SigmaM)
    let detU := (vecOuter u e + vecOuter e u) + (vecOuter b c + vecOuter c b) +
      (vecOuter b e + vecOuter e b) + vecOuter (a + c + e) (a + c + e)
    vecOuter u' u' - U = -(η • (K * U + U * K)) + η ^ 2 • SigmaM + MU + detU := by
  intro a u' U MU detU
  have hlyap := sym_vecOuter_matVec_eq_lyap hK u
  ext i j
  have hij := congrFun (congrFun hlyap i) j
  simp only [Matrix.add_apply, vecOuter, Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    a, u', U, MU, detU] at hij ⊢
  linear_combination -η * hij

/-- Deterministic 1-step fiber movement bound `‖projP θ̃' - projP θ̃‖ ≤ C_dz * η * (‖δ‖ + η)`
(sharper than naive `O(η G)` because `D projP(z_p)[g₀] = 0`!). -/
lemma norm_projP_step_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θt θt' g g0 : EuclideanSpace ℝ (Fin P)} {η G G0 Cg1 : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hG : ‖g‖ ≤ G) (hG0 : ‖g0‖ ≤ G0) (hCg1 : 0 ≤ Cg1)
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hθt' : ∃ t ∈ Set.Icc 0 T, ‖θt' - z t‖ < ρ)
    (hstep : θt' = θt - η • g)
    (hg0_orth : g0 ∈ (vertSpace Φ (projP θt))ᗮ)
    (hg_diff : ‖g - g0‖ ≤ Cg1 * (‖θt - projP θt‖ + η)) :
    let δ := θt - projP θt
    let CprojP := LprojP₃ * G ^ 3 + (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1)
    ‖projP θt' - projP θt‖ ≤ (LprojP₁ * Cg1 + LprojP₂ * G0 + CprojP) * η * (‖δ‖ + η) := by
  intro δ CprojP
  have hzp := sp.hprojP_inTube θt hθt
  have hfzp := sp.hprojP_fiber θt hθt
  have hopen : ∀ᶠ p in nhds (projP θt), ∃ t ∈ Set.Icc 0 T, ‖p - z t‖ < ρ := by
    rcases hzp with ⟨t₀, ht₀, hlt⟩
    have hball : projP θt ∈ Metric.ball (z t₀) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
      fun p hp => ⟨t₀, ht₀, by simpa [Metric.mem_ball, dist_eq_norm] using hp⟩
  have hprojP_prop := fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    (sp.hΦ_C2 _ hzp) (sp.hΦ_surj _ hzp hfzp) (sp.hprojP_C2 _ hzp)
    (sp.hprojP_id _ hzp hfzp) (hopen.mono fun p hp => sp.hprojP_fiber p hp)
    (hopen.mono fun p hp => sp.hprojP_orth p hp)
  have hDg0 : fderiv ℝ projP (projP θt) g0 = 0 := by
    rw [hprojP_prop.1 g0]
    exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ (projP θt))).mpr hg0_orth
  have hDg : ‖fderiv ℝ projP θt g‖ ≤ (LprojP₁ * Cg1 + LprojP₂ * G0) * (‖δ‖ + η) := by
    have hsp : fderiv ℝ projP θt g =
        fderiv ℝ projP θt (g - g0) + (fderiv ℝ projP θt - fderiv ℝ projP (projP θt)) g0 := by
      rw [ContinuousLinearMap.sub_apply, hDg0, sub_zero, ← map_add, sub_add_cancel]
    rw [hsp]
    calc ‖fderiv ℝ projP θt (g - g0) + (fderiv ℝ projP θt - fderiv ℝ projP (projP θt)) g0‖
        ≤ LprojP₁ * ‖g - g0‖ + (LprojP₂ * ‖δ‖) * ‖g0‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d1 θt hθt) (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d2 θt (projP θt) hθt hzp) (norm_nonneg _))))
      _ ≤ LprojP₁ * (Cg1 * (‖δ‖ + η)) + (LprojP₂ * (‖δ‖ + η)) * G0 :=
          add_le_add (mul_le_mul_of_nonneg_left hg_diff sp.hLprojP₁)
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hη0]) sp.hLprojP₂) hG0 (norm_nonneg _)
              (mul_nonneg sp.hLprojP₂ (by linarith only [norm_nonneg δ, hη0])))
      _ = (LprojP₁ * Cg1 + LprojP₂ * G0) * (‖δ‖ + η) := by ring
  have hd2_g : ‖fderiv ℝ (fderiv ℝ projP) θt g g‖ ≤
      (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by
    have h0 : fderiv ℝ (fderiv ℝ projP) (projP θt) g0 g0 = 0 :=
      hprojP_prop.2 g0 g0 hg0_orth hg0_orth
    have hsp : fderiv ℝ (fderiv ℝ projP) θt g g =
        (fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) (projP θt)) g0 g0 +
        fderiv ℝ (fderiv ℝ projP) θt (g - g0) g +
        fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0) := by
      simp only [ContinuousLinearMap.sub_apply, map_sub, h0]; abel
    rw [hsp]
    have hG_nn := le_trans (norm_nonneg g) hG
    have hG0_nn := le_trans (norm_nonneg g0) hG0
    have ht1 : ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) (projP θt)) g0 g0‖ ≤
        LprojP₃ * ‖δ‖ * G0 ^ 2 := by
      calc ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) (projP θt)) g0 g0‖
          ≤ ((LprojP₃ * ‖δ‖) * G0) * G0 :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_lip θt (projP θt) hθt hzp) hG0 (norm_nonneg _)
                  (mul_nonneg sp.hLprojP₃ (norm_nonneg _))))
                hG0 (norm_nonneg _) (by positivity [sp.hLprojP₃]))
        _ = LprojP₃ * ‖δ‖ * G0 ^ 2 := by ring
    have ht2 : ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0) g‖ ≤ LprojP₂ * ‖g - g0‖ * G := by
      calc ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0) g‖
          ≤ (LprojP₂ * ‖g - g0‖) * G :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm θt hθt) (norm_nonneg _)))
                hG (norm_nonneg _) (mul_nonneg sp.hLprojP₂ (norm_nonneg _)))
        _ = LprojP₂ * ‖g - g0‖ * G := by ring
    have ht3 : ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖ ≤ LprojP₂ * G0 * ‖g - g0‖ := by
      calc ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖
          ≤ (LprojP₂ * G0) * ‖g - g0‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_norm θt hθt) hG0 (norm_nonneg _) sp.hLprojP₂)) (norm_nonneg _))
        _ = LprojP₂ * G0 * ‖g - g0‖ := by ring
    calc ‖(fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) (projP θt)) g0 g0 + fderiv ℝ (fderiv ℝ projP) θt (g - g0) g + fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖
        ≤ LprojP₃ * ‖δ‖ * G0 ^ 2 + LprojP₂ * (G + G0) * ‖g - g0‖ := by
          have htri := (norm_add_le ((fderiv ℝ (fderiv ℝ projP) θt - fderiv ℝ (fderiv ℝ projP) (projP θt)) g0 g0 + fderiv ℝ (fderiv ℝ projP) θt (g - g0) g) (fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0))).trans (add_le_add (norm_add_le _ _) le_rfl)
          linarith only [htri, ht1, ht2, ht3]
      _ ≤ LprojP₃ * (‖δ‖ + η) * G0 ^ 2 + LprojP₂ * (G + G0) * (Cg1 * (‖δ‖ + η)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη0) sp.hLprojP₃)
              (sq_nonneg G0))
            (mul_le_mul_of_nonneg_left hg_diff (mul_nonneg sp.hLprojP₂ (add_nonneg hG_nn hG0_nn)))
      _ = (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by ring
  have hRprojP : ‖projP θt' - projP θt + η • fderiv ℝ projP θt g‖ ≤ CprojP * η * (‖δ‖ + η) := by
    have hsp : projP θt' - projP θt + η • fderiv ℝ projP θt g =
        (projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)) +
        (2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g := by
      rw [show θt' - θt = -(η • g) by rw [hstep]; abel]
      simp only [map_neg, map_smul, neg_neg, smul_smul, smul_neg,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
        show (2⁻¹ : ℝ) * (η * η) = 2⁻¹ * η ^ 2 by ring]
      abel
    rw [hsp]
    have ht3 : ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖ ≤
        LprojP₃ * G ^ 3 * η ^ 3 := by
      calc ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖
          ≤ LprojP₃ * ‖θt' - θt‖ ^ 3 := sp.hprojP_tay3 θt' θt hθt' hθt
        _ = LprojP₃ * (η * ‖g‖) ^ 3 := by
            rw [show θt' - θt = -(η • g) by rw [hstep]; abel, norm_neg, norm_smul,
              Real.norm_of_nonneg hη0]
        _ ≤ LprojP₃ * (η * G) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hG hη0) 3) sp.hLprojP₃
        _ = LprojP₃ * G ^ 3 * η ^ 3 := by ring
    have hq : ‖(2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g‖ ≤
        (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * η ^ 2 * (‖δ‖ + η) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc 2⁻¹ * η ^ 2 * ‖fderiv ℝ (fderiv ℝ projP) θt g g‖
          ≤ 2⁻¹ * η ^ 2 * ((LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η)) :=
            mul_le_mul_of_nonneg_left hd2_g (by positivity)
        _ = (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * η ^ 2 * (‖δ‖ + η) := by ring
    have hG_nn := le_trans (norm_nonneg g) hG
    have hG0_nn := le_trans (norm_nonneg g0) hG0
    have hη2 : η ^ 2 ≤ η := by
      calc η ^ 2 = η * η := sq η
        _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
        _ = η := mul_one η
    have hη3 : η ^ 3 ≤ η ^ 2 := by
      calc η ^ 3 = η ^ 2 * η := by ring
        _ ≤ η ^ 2 * 1 := mul_le_mul_of_nonneg_left hη1 (sq_nonneg η)
        _ = η ^ 2 := mul_one _
    have hpos_q : 0 ≤ (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) := by
      positivity [sp.hLprojP₂, sp.hLprojP₃]
    have hpos_3 : 0 ≤ LprojP₃ * G ^ 3 := by positivity [sp.hLprojP₃]
    have hb1 : LprojP₃ * G ^ 3 * η ^ 3 ≤ LprojP₃ * G ^ 3 * η * (‖δ‖ + η) := by
      calc LprojP₃ * G ^ 3 * η ^ 3 ≤ LprojP₃ * G ^ 3 * η ^ 2 :=
            mul_le_mul_of_nonneg_left hη3 hpos_3
        _ = LprojP₃ * G ^ 3 * η * η := by ring
        _ ≤ LprojP₃ * G ^ 3 * η * (‖δ‖ + η) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg δ))
              (mul_nonneg hpos_3 hη0)
    have hb2 : (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * η ^ 2 * (‖δ‖ + η) ≤
        (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * η * (‖δ‖ + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2 hpos_q)
        (add_nonneg (norm_nonneg δ) hη0)
    refine (norm_add_le _ _).trans ?_
    dsimp [CprojP]; linarith only [ht3, hq, hb1, hb2]
  have heq : projP θt' - projP θt =
      (projP θt' - projP θt + η • fderiv ℝ projP θt g) - η • fderiv ℝ projP θt g := by abel
  rw [heq]
  calc ‖(projP θt' - projP θt + η • fderiv ℝ projP θt g) - η • fderiv ℝ projP θt g‖
      ≤ ‖projP θt' - projP θt + η • fderiv ℝ projP θt g‖ + η * ‖fderiv ℝ projP θt g‖ := by
          rw [sub_eq_add_neg]; refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    _ ≤ CprojP * η * (‖δ‖ + η) + η * ((LprojP₁ * Cg1 + LprojP₂ * G0) * (‖δ‖ + η)) :=
          add_le_add hRprojP (mul_le_mul_of_nonneg_left hDg hη0)
    _ = (LprojP₁ * Cg1 + LprojP₂ * G0 + CprojP) * η * (‖δ‖ + η) := by ring

/-- Exact Abel summation by parts for linear maps `Λ : ℕ → M →ₗ[ℝ] E`. -/
lemma sum_linear_diff_by_parts {M E : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup E] [Module ℝ E]
    (Λ : ℕ → M →ₗ[ℝ] E) (D : ℕ → M) (k : ℕ) :
    ∑ j ∈ Finset.range k, Λ j (D j - D (j + 1)) =
      (if k = 0 then 0 else Λ 0 (D 0) - Λ (k - 1) (D k)) +
        ∑ j ∈ Finset.range (k - 1), (Λ (j + 1) (D (j + 1)) - Λ j (D (j + 1))) := by
  induction k with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_sub]
      rw [Finset.sum_range_succ]
      abel

/-- Measurability of `gradAdj Φ (a x) x` from `hdΦ_meas`. -/
lemma measurable_gradAdj {P N : ℕ} {α : Type*} [MeasurableSpace α]
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {a : α → EuclideanSpace ℝ (Fin N)} {x : α → EuclideanSpace ℝ (Fin P)}
    (hdΦ : Measurable (fderiv ℝ Φ)) (ha : Measurable a) (hx : Measurable x) :
    Measurable (fun ω => gradAdj Φ (a ω) (x ω)) := by
  have hcomp : Measurable (fun ω => (innerSL ℝ (a ω)).comp (fderiv ℝ Φ (x ω))) := by
    have hin : Measurable (fun ω => innerSL ℝ (a ω)) := (innerSL ℝ).continuous.measurable.comp ha
    have hfd : Measurable (fun ω => fderiv ℝ Φ (x ω)) := hdΦ.comp hx
    have hbil : Continuous (fun p : (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) ×
        (EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin N)) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin P)) (EuclideanSpace ℝ (Fin N)) ℝ).continuous₂
    exact hbil.measurable.comp (hin.prodMk hfd)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P))).symm.continuous.measurable.comp hcomp

/-- Measurability of `matVec (B ω) (v ω)` from entrywise measurability of `B` and `v`. -/
lemma measurable_matVec {N : ℕ} {α : Type*} [MeasurableSpace α]
    {B : α → Matrix (Fin N) (Fin N) ℝ} {v : α → EuclideanSpace ℝ (Fin N)}
    (hB : ∀ i j, Measurable (fun ω => B ω i j)) (hv : Measurable v) :
    Measurable (fun ω => matVec (B ω) (v ω)) := by
  refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_lambda _ fun i => ?_
  change Measurable (fun ω => ∑ j : Fin N, B ω i j * (v ω) j)
  exact Finset.measurable_sum _ fun j _ =>
    (hB i j).mul ((EuclideanSpace.proj j).continuous.measurable.comp hv)

/-- Measurability of `momTraj` for every step `n : ℕ`. -/
lemma measurable_momTraj {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)}
    {B : Ω₀ → Matrix (Fin N) (Fin N) ℝ} {ξ : Ω₀ → EuclideanSpace ℝ (Fin N)}
    (hΦ : Measurable Φ) (hdΦ : Measurable (fderiv ℝ Φ))
    (hB : ∀ i j, Measurable (fun ω => B ω i j)) (hξ : Measurable ξ)
    (η β : ℝ) (θ₀ m₀ : EuclideanSpace ℝ (Fin P)) :
    ∀ n : ℕ, Measurable (momTraj Φ y B ξ η β θ₀ m₀ n)
  | 0 => measurable_const
  | n + 1 => by
    have hs : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        momTraj Φ y B ξ η β θ₀ m₀ n (Fin.init ω)) :=
      (measurable_momTraj hΦ hdΦ hB hξ η β θ₀ m₀ n).comp (TheoryLab.Support.measurable_finInit n)
    have hθ : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        (momTraj Φ y B ξ η β θ₀ m₀ n (Fin.init ω)).1) := measurable_fst.comp hs
    have hm : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        (momTraj Φ y B ξ η β θ₀ m₀ n (Fin.init ω)).2) := measurable_snd.comp hs
    have hωn : Measurable (fun ω : Fin (n + 1) → Ω₀ => ω (Fin.last n)) :=
      measurable_pi_apply (Fin.last n)
    have ha : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        matVec (B (ω (Fin.last n))) (Φ (momTraj Φ y B ξ η β θ₀ m₀ n (Fin.init ω)).1 - y) -
        ξ (ω (Fin.last n))) :=
      (measurable_matVec (fun i j => (hB i j).comp hωn) ((hΦ.comp hθ).sub measurable_const)).sub
        (hξ.comp hωn)
    have hg := measurable_gradAdj hdΦ ha hθ
    have hm' := (hm.const_smul β).add (hg.const_smul (1 - β))
    exact (hθ.sub (hm'.const_smul η)).prodMk hm'

/-! ### Part 7a: Measurable Inverse, Deterministic Transition Contraction & `u`-Step -/

/-- Globally measurable NTK surrogate matching `ntkMatrix Φ x` wherever `Φ` is differentiable. -/
noncomputable def matOfGradAdj {P N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin P)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => inner ℝ (gradAdj Φ (basisVec i) x) (gradAdj Φ (basisVec j) x)

lemma matOfGradAdj_eq_ntkMatrix {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin P)} (hΦ : DifferentiableAt ℝ Φ x) :
    matOfGradAdj Φ x = ntkMatrix Φ x := by
  ext i j
  simp [matOfGradAdj, ntkMatrix, ntk2, gradAdj_eq_horizField hΦ]

lemma measurable_matOfGradAdj {P N : ℕ} {α : Type*} [MeasurableSpace α]
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {x : α → EuclideanSpace ℝ (Fin P)}
    (hdΦ : Measurable (fderiv ℝ Φ)) (hx : Measurable x) (i j : Fin N) :
    Measurable (fun ω => matOfGradAdj Φ (x ω) i j) :=
  continuous_inner.measurable.comp
    ((measurable_gradAdj hdΦ measurable_const hx).prodMk
      (measurable_gradAdj hdΦ measurable_const hx))

/-- Entrywise measurability of `A ↦ A⁻¹` via Cramer's rule `(det A)⁻¹ • adjugate A`. -/
lemma measurable_matrix_inv {N : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin N) (Fin N) ℝ}
    (hA : ∀ i j, Measurable (fun ω => A ω i j)) (i j : Fin N) :
    Measurable (fun ω => (A ω)⁻¹ i j) := by
  have hdet : Measurable (fun ω => (A ω).det) := by
    have heq : (fun ω => (A ω).det) = fun ω =>
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin N, A ω (σ k) k := by
      funext ω; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => hA (σ k) k)
  have hadj : Measurable (fun ω => (A ω).adjugate i j) := by
    have heq : (fun ω => (A ω).adjugate i j) = fun ω =>
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin N, (Function.update (A ω) j (Pi.single i 1)) (σ k) k := by
      funext ω; rw [Matrix.adjugate_apply, Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
      congr 1
    rw [heq]
    refine Finset.measurable_sum _ fun σ _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => ?_)
    by_cases hσ : σ k = j
    · simp only [hσ, Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hσ]; exact hA (σ k) k
  have heq : (fun ω => (A ω)⁻¹ i j) = fun ω => ((A ω).det)⁻¹ * (A ω).adjugate i j := by
    funext ω; simp [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet.inv.mul hadj

/-- Deterministic transition matrix `Ψ(k, j) = (I - η K_{k-1}) ⋯ (I - η K_j)` for `j ≤ k`. -/
def detTrans {N : ℕ} (Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (j : ℕ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ
  | 0 => 1
  | k + 1 => if j ≤ k then (1 - η • Kstar k) * detTrans Kstar η j k else 1

lemma detTrans_self {N : ℕ} (Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ) (η : ℝ) (k : ℕ) :
    detTrans Kstar η k k = 1 := by
  cases k with
  | zero => rfl
  | succ n => simp [detTrans]

lemma detTrans_succ_of_le {N : ℕ} (Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ) (η : ℝ) {j k : ℕ}
    (hjk : j ≤ k) :
    detTrans Kstar η j (k + 1) = (1 - η • Kstar k) * detTrans Kstar η j k := by
  simp [detTrans, hjk]

/-- Uniform contraction `‖Ψ(k, j) v‖ ≤ (1 - η κ)^{k - j} ‖v‖` (zero commutativity needed!). -/
lemma norm_matVec_detTrans_le {N : ℕ} {Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ}
    {η κ L : ℝ} (hκ_pos : 0 < κ) (hη0 : 0 ≤ η) (hηL : η * L ≤ 1)
    {M : ℕ}
    (hSPD : ∀ m < M, O39.IsSPDMat (Kstar m))
    (hlo : ∀ m < M, ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (Kstar m *ᵥ v))
    (hhi : ∀ m < M, ∀ v : Fin N → ℝ, dotProduct v (Kstar m *ᵥ v) ≤ L * dotProduct v v)
    (j : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    ∀ k ≤ M, j ≤ k → ‖matVec (detTrans Kstar η j k) v‖ ≤ (1 - η * κ) ^ (k - j) * ‖v‖ := by
  intro k hk hjk
  induction k with
  | zero =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj0; simp [detTrans, matVec_one]
  | succ n ih =>
    by_cases hjn : j = n + 1
    · subst hjn; simp [detTrans_self, matVec_one]
    · have hle : j ≤ n := by omega
      rw [detTrans_succ_of_le Kstar η hle, matVec_mul]
      have h1 := norm_matVec_one_sub_eta_K_le (hSPD n (by omega)) hκ_pos hη0 hηL
        (hlo n (by omega)) (hhi n (by omega)) (matVec (detTrans Kstar η j n) v)
      have h2 := ih (by omega) hle
      by_cases hN : 0 < N
      · have h1κ_nn : 0 ≤ 1 - η * κ := by
          let i0 : Fin N := ⟨0, hN⟩
          rcases isOrthEigen_pos_of_spd (hSPD n (by omega)) with ⟨U, lam, hE, _⟩
          have := eigen_ge_of_quad_ge hE (hlo n (by omega)) i0
          have := eigen_le_of_quad_le hE (hhi n (by omega)) i0
          nlinarith
        calc ‖matVec (1 - η • Kstar n) (matVec (detTrans Kstar η j n) v)‖
            ≤ (1 - η * κ) * ‖matVec (detTrans Kstar η j n) v‖ := h1
          _ ≤ (1 - η * κ) * ((1 - η * κ) ^ (n - j) * ‖v‖) :=
              mul_le_mul_of_nonneg_left h2 h1κ_nn
          _ = (1 - η * κ) ^ (n + 1 - j) * ‖v‖ := by
              rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
      · push_neg at hN
        haveI : IsEmpty (Fin N) := ⟨fun i => by have := i.2; omega⟩
        have hv0 : v = 0 := Subsingleton.elim _ _
        have hmv0 : matVec (1 - η • Kstar n) (matVec (detTrans Kstar η j n) v) = 0 := Subsingleton.elim _ _
        rw [hmv0, hv0, norm_zero, mul_zero]

/-- Exact unrolling of `s 0 = 0`, `s (k + 1) = (I - η K*_k) s k + f k`. -/
lemma linear_rec_unroll {N : ℕ} (Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ) (η : ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin N)) (s : ℕ → EuclideanSpace ℝ (Fin N))
    (hs0 : s 0 = 0)
    (hs : ∀ k, s (k + 1) = matVec (1 - η • Kstar k) (s k) + f k) :
    ∀ k : ℕ, s k = ∑ j ∈ Finset.range k, matVec (detTrans Kstar η (j + 1) k) (f j)
  | 0 => by simp [hs0]
  | k + 1 => by
    rw [hs k, linear_rec_unroll Kstar η f s hs0 hs k, Finset.sum_range_succ, detTrans_self,
      matVec_one]
    congr 1
    have hmap : ∀ (A : Matrix (Fin N) (Fin N) ℝ) (S : Finset ℕ)
        (g : ℕ → EuclideanSpace ℝ (Fin N)),
        matVec A (∑ j ∈ S, g j) = ∑ j ∈ S, matVec A (g j) := by
      intro A S g
      induction S using Finset.cons_induction with
      | empty => ext i; simp [matVec]
      | cons a s ha ih => rw [Finset.sum_cons, matVec_map_add, ih, Finset.sum_cons]
    rw [hmap]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [detTrans_succ_of_le Kstar η hjk, matVec_mul]

/-- Union bound over `Fin M` for probability `≤ δ`. -/
lemma measure_exists_fin_le {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {M : ℕ} (E : Fin M → Set Ω) {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i : Fin M, μ (E i) ≤ ENNReal.ofReal δ) :
    μ {ω | ∃ i : Fin M, ω ∈ E i} ≤ ENNReal.ofReal ((M : ℝ) * δ) := by
  have heq : {ω | ∃ i : Fin M, ω ∈ E i} = ⋃ i : Fin M, E i := by ext ω; simp
  rw [heq]
  calc μ (⋃ i : Fin M, E i)
      ≤ ∑ i : Fin M, μ (E i) := MeasureTheory.measure_iUnion_fintype_le μ E
    _ ≤ ∑ _ : Fin M, ENNReal.ofReal δ := Finset.sum_le_sum fun i _ => hE i
    _ = (M : ℝ≥0∞) * ENNReal.ofReal δ := by simp
    _ = ENNReal.ofReal ((M : ℝ) * δ) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]

/-- Norm bound from coordinatewise `|v i| ≤ t`: `‖v‖ ≤ √N * t`. -/
lemma norm_le_sqrt_mul_of_coord_le {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i : Fin N, |v i| ≤ t) :
    ‖v‖ ≤ Real.sqrt N * t := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt N * t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    calc ∑ i : Fin N, ‖v i‖ ^ 2
        ≤ ∑ _ : Fin N, t ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]; have := h i; nlinarith [abs_nonneg (v i)]
      _ = (N : ℝ) * t ^ 2 := by simp
  nlinarith [norm_nonneg v, mul_nonneg (Real.sqrt_nonneg N) ht]

/-- Elementary Azuma threshold lemma: for `K ≤ ⌊T / η²⌋₊`, `0 < η ≤ 1/4`, `V₀ > 0`, `M ≥ 1`:
`t = √(2 * V₀ * η * (log(12 * M * (T + 2)) + 3 * log η⁻¹))` gives
`2 * exp(-t² / (2 * V₀ * η)) ≤ η / (6 * M * (K + 1))` and
`t ≤ √(2 * V₀ * (log(12 * M * (T + 2)) + 3)) * √(η * log η⁻¹)`. -/
lemma azuma_threshold_bound {T V₀ η : ℝ} {M K : ℕ}
    (hT : 0 < T) (hV₀ : 0 < V₀) (hM : 0 < M) (hη0 : 0 < η) (hη1 : η ≤ 1 / 4)
    (hK : (K : ℝ) ≤ T / η ^ 2) :
    let Lc := Real.log (12 * (M : ℝ) * (T + 2))
    let t := Real.sqrt (2 * V₀ * η * (Lc + 3 * Real.log η⁻¹))
    0 ≤ t ∧
    2 * Real.exp (-(t ^ 2 / (2 * (V₀ * η)))) ≤ η / (6 * (M : ℝ) * ((K : ℝ) + 1)) ∧
    t ≤ Real.sqrt (2 * V₀ * (Lc + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
  intro Lc t
  have hlog_ge1 : 1 ≤ Real.log η⁻¹ := by
    have h4 : 4 ≤ η⁻¹ := by rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hη0]; linarith
    have he : Real.exp 1 ≤ 4 := exp_one_le_four
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (he.trans h4)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLc_nn : 0 ≤ Lc := Real.log_nonneg (by nlinarith)
  have harg_nn : 0 ≤ 2 * V₀ * η * (Lc + 3 * Real.log η⁻¹) := by positivity
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · have htsq : t ^ 2 = 2 * V₀ * η * (Lc + 3 * Real.log η⁻¹) := Real.sq_sqrt harg_nn
    have hrat : t ^ 2 / (2 * (V₀ * η)) = Lc + 3 * Real.log η⁻¹ := by
      rw [htsq]; field_simp
    rw [hrat, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    have hexp3 : Real.exp (-(3 * Real.log η⁻¹)) = η ^ 3 := by
      rw [show -(3 * Real.log η⁻¹) = (3 : ℕ) * Real.log η by
        rw [Real.log_inv]; push_cast; ring, Real.exp_nat_mul, Real.exp_log hη0]
    rw [hexp3]
    have hKη : ((K : ℝ) + 1) * η ^ 2 ≤ T + 2 := by
      have h1 : (K : ℝ) * η ^ 2 ≤ T := by
        have := mul_le_mul_of_nonneg_right hK (sq_nonneg η)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have heq : 2 * ((12 * (M : ℝ) * (T + 2))⁻¹ * η ^ 3) = η ^ 3 / (6 * (M : ℝ) * (T + 2)) := by
      field_simp; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hm1 := mul_le_mul_of_nonneg_left hKη (mul_nonneg hη0.le (show 0 ≤ 6 * (M : ℝ) by positivity))
    linarith
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hmul := mul_le_mul_of_nonneg_left hLc_nn (show 0 ≤ 2 * V₀ * η * (Real.log η⁻¹ - 1) by
      exact mul_nonneg (by positivity) (by linarith))
    linarith

set_option maxHeartbeats 800000 in
/-- Deterministic 1-step `u`-expansion `u' = u - η K_p u + η ξ + W_u + det_u`
with explicit bounds on `W_u` (zero mean) and `det_u`. -/
lemma step_decomp_u_local {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θ θt θt' : EuclideanSpace ℝ (Fin P)} {g g0 : EuclideanSpace ℝ (Fin P)}
    {B : Matrix (Fin N) (Fin N) ℝ} {ξ : EuclideanSpace ℝ (Fin N)}
    {η cm G G0 Cg1 CB Cξ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcm : 0 ≤ cm) (hCB : 0 ≤ CB) (hCξ : 0 ≤ Cξ)
    (hG : ‖g‖ ≤ G) (hG0 : ‖g0‖ ≤ G0) (hCg1 : 0 ≤ Cg1)
    (hB : frobNorm B ≤ CB) (hξ : ‖ξ‖ ≤ Cξ)
    (hθ : ∃ t ∈ Set.Icc 0 T, ‖θ - z t‖ < ρ)
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hθt' : ∃ t ∈ Set.Icc 0 T, ‖θt' - z t‖ < ρ)
    (hstep : θt' = θt - η • g)
    (hshadow : ‖θ - θt‖ ≤ cm * η)
    (hg_eq : g = horizField Φ (matVec B (Φ θ - y) - ξ) θ)
    (hg0_orth : g0 ∈ (vertSpace Φ (projP θt))ᗮ)
    (hg_diff : ‖g - g0‖ ≤ Cg1 * (‖θt - projP θt‖ + η))
    (hδ1 : ‖θt - projP θt‖ ≤ 1)
    (hδ_small : M₂ * ‖θt - projP θt‖ ≤ Real.sqrt κ / 2) :
    let zp := projP θt
    let zp' := projP θt'
    let δ := θt - zp
    let r := Φ θt - y
    let r' := Φ θt' - y
    let K := ntkMatrix Φ zp
    let K' := ntkMatrix Φ zp'
    let u := matVec K⁻¹ r
    let u' := matVec K'⁻¹ r'
    let gNoise := horizField Φ (matVec (B - 1) (Φ θ - y) - ξ) θ
    let Wu := -(η • matVec K⁻¹ (fderiv ℝ Φ θt gNoise)) - η • ξ
    let detu := u' - (u - η • matVec K u + η • ξ + Wu)
    let Mf := M₁ + Real.sqrt κ / 2
    let Cr0 := M₂ * G ^ 2 + M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) + M₁ * M₂ * Mf * (2 + cm)
    let CprojP := LprojP₃ * G ^ 3 + (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1)
    let Cdz := LprojP₁ * Cg1 + LprojP₂ * G0 + CprojP
    let CWu := (Real.sqrt N / κ) *
      (M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) +
        2 * M₁ * M₂ * Cξ * (1 + cm))
    let Cdu := κ⁻¹ * Cr0 +
      ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * 2
    ‖Wu‖ ≤ CWu * η * (‖δ‖ + η) ∧ ‖detu‖ ≤ Cdu * η * (‖δ‖ ^ 2 + η) := by
  intro zp zp' δ r r' K K' u u' gNoise Wu detu Mf Cr0 CprojP Cdz CWu Cdu
  have hzp := sp.hprojP_inTube θt hθt
  have hzp' := sp.hprojP_inTube θt' hθt'
  have hfzp := sp.hprojP_fiber θt hθt
  have hfzp' := sp.hprojP_fiber θt' hθt'
  have hd_θ := (sp.hΦ_C2 θ hθ).differentiableAt (by norm_num)
  have hd_θt := (sp.hΦ_C2 θt hθt).differentiableAt (by norm_num)
  have hd_zp := (sp.hΦ_C2 zp hzp).differentiableAt (by norm_num)
  have hd_zp' := (sp.hΦ_C2 zp' hzp').differentiableAt (by norm_num)
  have hK : O39.IsSPDMat K := ntkMatrix_spd_of_surjective hd_zp (sp.hΦ_surj zp hzp hfzp)
  have hK' : O39.IsSPDMat K' := ntkMatrix_spd_of_surjective hd_zp' (sp.hΦ_surj zp' hzp' hfzp')
  have hKinv_f : frobNorm K⁻¹ ≤ Real.sqrt N / κ := frobNorm_inv_spd_le hK sp.hκ (sp.hK_eig zp hzp hfzp)
  have hK'inv_f : frobNorm K'⁻¹ ≤ Real.sqrt N / κ := frobNorm_inv_spd_le hK' sp.hκ (sp.hK_eig zp' hzp' hfzp')
  have hdb := delta_vs_res_bounds sp hθt hδ_small
  have hr_le : ‖r‖ ≤ Mf * ‖δ‖ := hdb.2.1
  set rθ := Φ θ - y
  have hr_diff : ‖rθ - r‖ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
    have heq : rθ - r = fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt)) := by
      dsimp [rθ, r]; abel
    rw [heq]
    calc ‖fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt))‖
        ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt))
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hshadow 2) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη1 hη0
          have hm := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg cm))
          linarith only [hm,
            show M₁ * (cm * η) + M₂ * (cm * η) ^ 2 = M₁ * cm * η + M₂ * cm ^ 2 * η ^ 2 by ring,
            show (M₁ * cm + M₂ * cm ^ 2) * η = M₁ * cm * η + M₂ * cm ^ 2 * η by ring]
  have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
    rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
    exact (norm_add_le _ _).trans (by linarith only [hshadow])
  have hg_split : g = horizField Φ rθ θ + gNoise := by
    rw [hg_eq]
    rw [← horizField_add hd_θ rθ (matVec (B - 1) rθ - ξ)]
    congr 1; rw [matVec_sub, matVec_one]; abel
  -- Bound 1: ‖Wu‖ ≤ CWu * η * (‖δ‖ + η)
  have hWu_le : ‖Wu‖ ≤ CWu * η * (‖δ‖ + η) := by
    have hKinv_Kξ : matVec K⁻¹ (fderiv ℝ Φ zp (horizField Φ ξ zp)) = ξ := by
      rw [fderiv_horizField_eq_matVec_ntkMatrix hd_zp ξ, ← matVec_mul,
        Matrix.nonsing_inv_mul K (inv_spd_isUnit hK), matVec_one]
    have hW_eq : Wu = -(η • matVec K⁻¹
        (fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ) -
          (fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp) +
            (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp)))) := by
      set A := fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ)
      set B1 := fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp)
      set B2 := (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp)
      have hf : fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ - ξ) θ) =
          A - (B1 + B2 + fderiv ℝ Φ zp (horizField Φ ξ zp)) := by
        rw [horizField_sub hd_θ (matVec (B - 1) rθ) ξ, map_sub]
        dsimp [A, B1, B2]; rw [map_sub]; abel
      dsimp [Wu, gNoise]
      change -(η • matVec K⁻¹ (fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ - ξ) θ))) - η • ξ =
        -(η • matVec K⁻¹ (A - (B1 + B2)))
      rw [hf, matVec_map_sub, matVec_map_add, hKinv_Kξ, smul_sub, smul_add, matVec_map_sub, smul_sub]
      abel
    rw [hW_eq, norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    have hB1 : frobNorm (B - 1) ≤ CB + Real.sqrt N := by
      have h1f : frobNorm (1 : Matrix (Fin N) (Fin N) ℝ) = Real.sqrt N := by
        unfold frobNorm frobNormSq; simp [Matrix.one_apply]
      exact (frobNorm_sub_le B 1).trans (by rw [h1f]; linarith only [hB])
    have htb : ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ)‖ ≤
        M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
      have hrθ_le : ‖rθ‖ ≤ (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
        have htri : ‖rθ‖ ≤ ‖r‖ + ‖rθ - r‖ := by
          have := norm_add_le r (rθ - r); simpa using this
        have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
        have hcc : 0 ≤ M₁ * cm + M₂ * cm ^ 2 := by positivity [sp.hM₁, sp.hM₂, hcm]
        have h1 : Mf * ‖δ‖ ≤ Mf * (‖δ‖ + η) := mul_le_mul_of_nonneg_left (by linarith only [hη0]) hMf_nn
        have h2 : (M₁ * cm + M₂ * cm ^ 2) * η ≤ (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) :=
          mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg δ]) hcc
        linarith only [htri, hr_le, hr_diff, h1, h2]
      calc ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ)‖
          ≤ M₁ * (M₁ * (frobNorm (B - 1) * ‖rθ‖)) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d1 θt hθt)
                ((norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) _).trans
                  (mul_le_mul_of_nonneg_left (norm_matVec_le_frobNorm_mul _ _) sp.hM₁))
                (norm_nonneg _) sp.hM₁)
        _ ≤ M₁ * (M₁ * ((CB + Real.sqrt N) * ((Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η)))) := by
            apply mul_le_mul_of_nonneg_left _ sp.hM₁
            apply mul_le_mul_of_nonneg_left _ sp.hM₁
            exact mul_le_mul hB1 hrθ_le (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have htξ1 : ‖fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp)‖ ≤
        M₁ * M₂ * Cξ * (‖δ‖ + cm * η) := by
      calc ‖fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp)‖
          ≤ M₁ * (M₂ * ‖ξ‖ * ‖θ - zp‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d1 θt hθt) (sp.hX_lip θ zp ξ hθ hzp) (norm_nonneg _) sp.hM₁)
        _ ≤ M₁ * (M₂ * Cξ * (‖δ‖ + cm * η)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hξ sp.hM₂) hθzp (norm_nonneg _)
                (mul_nonneg sp.hM₂ hCξ)) sp.hM₁
        _ = _ := by ring
    have htξ2 : ‖(fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp)‖ ≤
        M₁ * M₂ * Cξ * ‖δ‖ := by
      calc ‖(fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp)‖
          ≤ (M₂ * ‖δ‖) * (M₁ * ‖ξ‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d2 θt zp hθt hzp) (norm_horizField_le hd_zp (sp.hΦ_d1 zp hzp) ξ)
                (norm_nonneg _) (mul_nonneg sp.hM₂ (norm_nonneg _)))
        _ ≤ (M₂ * ‖δ‖) * (M₁ * Cξ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ sp.hM₁)
              (mul_nonneg sp.hM₂ (norm_nonneg _))
        _ = _ := by ring
    have ht_sum : ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ) -
        (fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp) +
          (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp))‖ ≤
        (M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) +
          2 * M₁ * M₂ * Cξ * (1 + cm)) * (‖δ‖ + η) := by
      have htri : ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ) -
          (fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp) +
            (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp))‖ ≤
          ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ)‖ +
          (‖fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp)‖ +
            ‖(fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp)‖) := by
        rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans (add_le_add le_rfl
          (by rw [norm_neg]; exact norm_add_le _ _))
      have h1 : M₁ * M₂ * Cξ * (‖δ‖ + cm * η) ≤ M₁ * M₂ * Cξ * (1 + cm) * (‖δ‖ + η) := by
        have hnn : 0 ≤ M₁ * M₂ * Cξ := mul_nonneg (mul_nonneg sp.hM₁ sp.hM₂) hCξ
        have : ‖δ‖ + cm * η ≤ (1 + cm) * (‖δ‖ + η) := by
          linarith only [mul_nonneg hcm (norm_nonneg δ), hη0,
            show (1 + cm) * (‖δ‖ + η) = ‖δ‖ + cm * η + cm * ‖δ‖ + η by ring]
        exact (mul_le_mul_of_nonneg_left this hnn).trans (le_of_eq (by ring))
      have h2 : M₁ * M₂ * Cξ * ‖δ‖ ≤ M₁ * M₂ * Cξ * (1 + cm) * (‖δ‖ + η) := by
        have hnn : 0 ≤ M₁ * M₂ * Cξ := mul_nonneg (mul_nonneg sp.hM₁ sp.hM₂) hCξ
        have : ‖δ‖ ≤ (1 + cm) * (‖δ‖ + η) := by
          linarith only [mul_nonneg hcm (norm_nonneg δ), mul_nonneg hcm hη0, hη0,
            show (1 + cm) * (‖δ‖ + η) = ‖δ‖ + cm * ‖δ‖ + cm * η + η by ring]
        exact (mul_le_mul_of_nonneg_left this hnn).trans (le_of_eq (by ring))
      linarith only [htri, htb, htξ1, htξ2, h1, h2]
    calc η * ‖matVec K⁻¹ _‖
        ≤ η * (frobNorm K⁻¹ * ‖_‖) := mul_le_mul_of_nonneg_left (norm_matVec_le_frobNorm_mul _ _) hη0
      _ ≤ η * ((Real.sqrt N / κ) * ((M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) +
            2 * M₁ * M₂ * Cξ * (1 + cm)) * (‖δ‖ + η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hKinv_f ht_sum (norm_nonneg _) (div_nonneg (Real.sqrt_nonneg _) sp.hκ.le)) hη0
      _ = CWu * η * (‖δ‖ + η) := by dsimp [CWu]; ring
  -- Bound 2: ‖detu‖ ≤ Cdu * η * (‖δ‖² + η)
  have hdetu_le : ‖detu‖ ≤ Cdu * η * (‖δ‖ ^ 2 + η) := by
    have hres := step_decomp_residual_local sp hη0 hη1 hcm hG hθ hθt hθt' hstep hshadow hg_split hδ_small
    set det0 := r' - matVec (1 - η • K) r + η • fderiv ℝ Φ θt gNoise
    have hKu : matVec K u = r := by
      rw [show u = matVec K⁻¹ r from rfl, ← matVec_mul, Matrix.mul_nonsing_inv K (inv_spd_isUnit hK),
        matVec_one]
    have hKinv_lin : matVec K⁻¹ (matVec (1 - η • K) r) = u - η • matVec K u := by
      rw [matVec_sub, matVec_one, matVec_smul, matVec_map_sub, matVec_map_smul, hKu,
        ← matVec_mul, Matrix.nonsing_inv_mul K (inv_spd_isUnit hK), matVec_one]
    have hdetu_eq : detu = matVec K⁻¹ det0 + matVec (K'⁻¹ - K⁻¹) r' := by
      dsimp [detu, u', Wu]
      have : matVec K'⁻¹ r' = matVec K⁻¹ r' + matVec (K'⁻¹ - K⁻¹) r' := by
        rw [matVec_sub]; abel
      rw [this]
      have hdet_m : matVec K⁻¹ det0 =
          matVec K⁻¹ r' - (u - η • matVec K u) + η • matVec K⁻¹ (fderiv ℝ Φ θt gNoise) := by
        dsimp [det0]
        rw [matVec_map_add, matVec_map_sub, hKinv_lin, matVec_map_smul]
      rw [hdet_m]; abel
    rw [hdetu_eq]
    have ht1 : ‖matVec K⁻¹ det0‖ ≤ κ⁻¹ * Cr0 * η * (‖δ‖ ^ 2 + η) := by
      have hKinv_op : ‖matVec K⁻¹ det0‖ ≤ κ⁻¹ * ‖det0‖ := by
        rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
        have hKinv : K⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
          have hmul : K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
            rw [hE.2.2]
            calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
                = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
                    simp only [Matrix.mul_assoc]
              _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
                    rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = U * 1 * Uᵀ := by
                    congr 2; ext i j
                    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
                    split_ifs with h
                    · exact mul_inv_cancel₀ (hpos i).ne'
                    · rfl
              _ = 1 := by rw [Matrix.mul_one, hE.2.1]
          calc K⁻¹ = K⁻¹ * (K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)) := by
                  rw [hmul, Matrix.mul_one]
            _ = (K⁻¹ * K) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) := by
                  simp only [Matrix.mul_assoc]
            _ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
                  rw [Matrix.nonsing_inv_mul K (inv_spd_isUnit hK), Matrix.one_mul]
        set q : Fin N → ℝ := Uᵀ *ᵥ det0.ofLp
        have hq_sq : dotProduct q q = ‖det0‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have : dotProduct q q = dotProduct det0.ofLp det0.ofLp := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose, Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec,
              dotProduct_comm]
          rw [this]; simp [dotProduct, Real.norm_eq_abs, sq]
        have hsq : ‖matVec K⁻¹ det0‖ ^ 2 ≤ (κ⁻¹ * ‖det0‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hq_sq, dotProduct, Finset.mul_sum]
          set s : Fin N → ℝ := Matrix.diagonal (fun i => (lam i)⁻¹) *ᵥ q
          have hdot : ∑ i : Fin N, ‖(matVec K⁻¹ det0) i‖ ^ 2 = dotProduct s s := by
            have hUs : K⁻¹ *ᵥ det0.ofLp = U *ᵥ s := by
              rw [hKinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            calc ∑ i : Fin N, ‖(matVec K⁻¹ det0) i‖ ^ 2
                = dotProduct (K⁻¹ *ᵥ det0.ofLp) (K⁻¹ *ᵥ det0.ofLp) := by
                    simp [matVec, dotProduct, Real.norm_eq_abs, sq]
              _ = dotProduct (U *ᵥ s) (U *ᵥ s) := by rw [hUs]
              _ = dotProduct s s := by
                    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                      hE.1, Matrix.one_mulVec]
          rw [hdot, dotProduct]
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := eigen_ge_of_quad_ge hE (sp.hK_eig zp hzp hfzp) i
          have hinv := inv_anti₀ sp.hκ hi
          simp only [s, Matrix.mulVec_diagonal]
          have hsq_inv : ((lam i)⁻¹) ^ 2 ≤ (κ⁻¹) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (hpos i).le) hinv 2
          have hm := mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg (q i))
          calc (lam i)⁻¹ * q i * ((lam i)⁻¹ * q i)
              = ((lam i)⁻¹) ^ 2 * (q i) ^ 2 := by ring
            _ ≤ (κ⁻¹) ^ 2 * (q i) ^ 2 := hm
            _ = κ⁻¹ ^ 2 * (q i * q i) := by ring
        exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr sp.hκ.le) (norm_nonneg det0))
      exact hKinv_op.trans (by
        calc κ⁻¹ * ‖det0‖ ≤ κ⁻¹ * (Cr0 * η * (‖δ‖ ^ 2 + η)) :=
              mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr sp.hκ.le)
          _ = κ⁻¹ * Cr0 * η * (‖δ‖ ^ 2 + η) := by ring)
    have hdz := norm_projP_step_le sp hη0 hη1 hG hG0 hCg1 hθt hθt' hstep hg0_orth hg_diff
    have hKinv_diff : frobNorm (K'⁻¹ - K⁻¹) ≤
        ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η * (‖δ‖ + η) := by
      have hid : K'⁻¹ - K⁻¹ = K'⁻¹ * (K - K') * K⁻¹ := by
        calc K'⁻¹ - K⁻¹
            = K'⁻¹ * (K * K⁻¹) - (K'⁻¹ * K') * K⁻¹ := by
                rw [Matrix.mul_nonsing_inv K (inv_spd_isUnit hK),
                  Matrix.nonsing_inv_mul K' (inv_spd_isUnit hK'), Matrix.mul_one, Matrix.one_mul]
          _ = K'⁻¹ * (K - K') * K⁻¹ := by noncomm_ring
      rw [hid]
      have hsub : frobNorm (K - K') ≤ (2 * (N : ℝ) * M₁ * M₂) * ‖zp' - zp‖ := by
        rw [show K - K' = -(K' - K) by abel, frobNorm_neg]
        exact frobNorm_ntkMatrix_sub_le sp hzp' hzp
      calc frobNorm (K'⁻¹ * (K - K') * K⁻¹)
          ≤ frobNorm K'⁻¹ * frobNorm (K - K') * frobNorm K⁻¹ :=
            (frobNorm_mul_le _ _).trans
              (mul_le_mul_of_nonneg_right (frobNorm_mul_le _ _) (frobNorm_nonneg _))
        _ ≤ (Real.sqrt N / κ) * ((2 * (N : ℝ) * M₁ * M₂) * (Cdz * η * (‖δ‖ + η))) *
            (Real.sqrt N / κ) := by
            have hL := mul_le_mul_of_nonneg_left hdz
              (show 0 ≤ 2 * (N : ℝ) * M₁ * M₂ by positivity [sp.hM₁, sp.hM₂])
            exact mul_le_mul
              (mul_le_mul hK'inv_f (hsub.trans hL) (frobNorm_nonneg _)
                (div_nonneg (Real.sqrt_nonneg _) sp.hκ.le))
              hKinv_f (frobNorm_nonneg _) (by
                have hCdz_nn : 0 ≤ Cdz := by
                  dsimp [Cdz, CprojP]
                  have hG_nn := le_trans (norm_nonneg g) hG
                  have hG0_nn := le_trans (norm_nonneg g0) hG0
                  positivity [sp.hLprojP₁, sp.hLprojP₂, sp.hLprojP₃]
                positivity [sp.hM₁, sp.hM₂, sp.hκ])
        _ = ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η * (‖δ‖ + η) := by
            have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
            calc (Real.sqrt N / κ) * ((2 * (N : ℝ) * M₁ * M₂) * (Cdz * η * (‖δ‖ + η))) *
                  (Real.sqrt N / κ)
                = (Real.sqrt N * Real.sqrt N) / κ ^ 2 *
                  (2 * (N : ℝ) * M₁ * M₂) * Cdz * η * (‖δ‖ + η) := by ring
              _ = ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η * (‖δ‖ + η) := by
                  rw [hsq]
    have hr'_le : ‖r'‖ ≤ (Mf + M₁ * G + M₂ * G ^ 2) * (‖δ‖ + η) := by
      have hsp : r' = r + fderiv ℝ Φ θt (θt' - θt) + (Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt)) := by
        dsimp [r', r]; abel
      rw [hsp]
      have hstep_n : ‖θt' - θt‖ ≤ G * η := by
        rw [show θt' - θt = -(η • g) by rw [hstep]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hη0]
        exact (mul_le_mul_of_nonneg_left hG hη0).trans (le_of_eq (mul_comm _ _))
      have htri : ‖r + fderiv ℝ Φ θt (θt' - θt) + (Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt))‖ ≤
          ‖r‖ + ‖fderiv ℝ Φ θt (θt' - θt)‖ + ‖Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ θt) (θt' - θt)).trans
        (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _))
      have h2 := sp.hΦ_tay2 θt' θt hθt' hθt
      have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
      have hG_nn := le_trans (norm_nonneg g) hG
      have hη2 : η ^ 2 ≤ η := by
        calc η ^ 2 = η * η := sq η
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
          _ = η := mul_one η
      have hb_r : ‖r‖ ≤ Mf * ‖δ‖ := hr_le
      have hb_1 : ‖fderiv ℝ Φ θt (θt' - θt)‖ ≤ M₁ * (G * η) :=
        h1.trans (mul_le_mul_of_nonneg_left hstep_n sp.hM₁)
      have hb_2 : ‖Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt)‖ ≤ M₂ * (G * η) ^ 2 :=
        h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hstep_n 2) sp.hM₂)
      have h2s : M₂ * (G * η) ^ 2 ≤ M₂ * G ^ 2 * η := by
        calc M₂ * (G * η) ^ 2 = M₂ * G ^ 2 * η ^ 2 := by ring
          _ ≤ M₂ * G ^ 2 * η := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg G))
      nlinarith only [htri, hb_r, hb_1, hb_2, h2s, norm_nonneg δ, hη0, hMf_nn,
        mul_nonneg sp.hM₁ hG_nn, mul_nonneg sp.hM₂ (sq_nonneg G)]
    have hsq_le : (‖δ‖ + η) * (‖δ‖ + η) ≤ 2 * (‖δ‖ ^ 2 + η) := by
      have hη2 : η ^ 2 ≤ η := by
        calc η ^ 2 = η * η := sq η
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left hη1 hη0
          _ = η := mul_one η
      nlinarith only [sq_nonneg (‖δ‖ - η), hη2]
    have ht2 : ‖matVec (K'⁻¹ - K⁻¹) r'‖ ≤
        ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * 2 *
          η * (‖δ‖ ^ 2 + η) := by
      have hCdz_nn : 0 ≤ Cdz := by
        dsimp [Cdz, CprojP]
        have hG_nn := le_trans (norm_nonneg g) hG
        have hG0_nn := le_trans (norm_nonneg g0) hG0
        positivity [sp.hLprojP₁, sp.hLprojP₂, sp.hLprojP₃]
      have hKpref : 0 ≤ ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η := by
        positivity [sp.hM₁, sp.hM₂, sp.hκ]
      have hMpref : 0 ≤ Mf + M₁ * G + M₂ * G ^ 2 := by
        have hG_nn := le_trans (norm_nonneg g) hG
        dsimp [Mf]; positivity [sp.hM₁, sp.hM₂]
      calc ‖matVec (K'⁻¹ - K⁻¹) r'‖
          ≤ frobNorm (K'⁻¹ - K⁻¹) * ‖r'‖ := norm_matVec_le_frobNorm_mul _ _
        _ ≤ (((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η * (‖δ‖ + η)) *
            ((Mf + M₁ * G + M₂ * G ^ 2) * (‖δ‖ + η)) :=
            mul_le_mul hKinv_diff hr'_le (norm_nonneg _) (by positivity)
        _ = ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * η *
            ((‖δ‖ + η) * (‖δ‖ + η)) := by ring
        _ ≤ ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * η *
            (2 * (‖δ‖ ^ 2 + η)) :=
            mul_le_mul_of_nonneg_left hsq_le (by
              have : ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * η =
                  (((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * η) * (Mf + M₁ * G + M₂ * G ^ 2) := by ring
              rw [this]; exact mul_nonneg hKpref hMpref)
        _ = _ := by ring
    have hCdu_eq : Cdu * η * (‖δ‖ ^ 2 + η) =
        κ⁻¹ * Cr0 * η * (‖δ‖ ^ 2 + η) +
        ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * 2 * η * (‖δ‖ ^ 2 + η) := by
      dsimp [Cdu]; ring
    exact (norm_add_le _ _).trans (by linarith only [ht1, ht2, hCdu_eq])
  exact ⟨hWu_le, hdetu_le⟩

/-! ### Part 7b: Main Theorem — Finite-Step Momentum SGD Fiber Tracking (`O37` Stage 2) -/

/-- Operator-norm upper bound `‖matVec K u‖ ≤ L * ‖u‖` for SPD `K` with `vᵀ K v ≤ L vᵀ v`. -/
lemma norm_matVec_spd_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {L : ℝ}
    (hK : O39.IsSPDMat K) (hL_nn : 0 ≤ L)
    (hL : ∀ v : Fin N → ℝ, dotProduct v (K *ᵥ v) ≤ L * dotProduct v v)
    (u : EuclideanSpace ℝ (Fin N)) :
    ‖matVec K u‖ ≤ L * ‖u‖ := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
  set q : Fin N → ℝ := Uᵀ *ᵥ u.ofLp
  have hq_sq : dotProduct q q = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : dotProduct q q = dotProduct u.ofLp u.ofLp := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec,
        dotProduct_comm]
    rw [this]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hsq : ‖matVec K u‖ ^ 2 ≤ (L * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hq_sq, dotProduct, Finset.mul_sum]
    set s : Fin N → ℝ := Matrix.diagonal lam *ᵥ q
    have hdot : ∑ i : Fin N, ‖(matVec K u) i‖ ^ 2 = dotProduct s s := by
      have hUs : K *ᵥ u.ofLp = U *ᵥ s := by
        rw [hE.2.2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc ∑ i : Fin N, ‖(matVec K u) i‖ ^ 2
          = dotProduct (K *ᵥ u.ofLp) (K *ᵥ u.ofLp) := by
              simp [matVec, dotProduct, Real.norm_eq_abs, sq]
        _ = dotProduct (U *ᵥ s) (U *ᵥ s) := by rw [hUs]
        _ = dotProduct s s := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                hE.1, Matrix.one_mulVec]
    rw [hdot, dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := eigen_le_of_quad_le hE hL i
    have hsq_l : (lam i) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (hpos i).le hi 2
    simp only [s, Matrix.mulVec_diagonal]
    have := mul_le_mul_of_nonneg_right hsq_l (sq_nonneg (q i))
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  exact le_of_sq_le_sq hsq (mul_nonneg hL_nn (norm_nonneg u))

/-- Operator-norm upper bound `‖matVec K⁻¹ w‖ ≤ κ⁻¹ * ‖w‖` for SPD `K` with `κ vᵀ v ≤ vᵀ K v`. -/
lemma norm_matVec_inv_spd_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v))
    (w : EuclideanSpace ℝ (Fin N)) :
    ‖matVec K⁻¹ w‖ ≤ κ⁻¹ * ‖w‖ := by
  rcases isOrthEigen_pos_of_spd hK with ⟨U, lam, hE, hpos⟩
  have hKinv : K⁻¹ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
    have hmul : K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) = 1 := by
      rw [hE.2.2]
      calc (U * Matrix.diagonal lam * Uᵀ) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
          = U * Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
              rw [hE.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
              congr 2; ext i j
              simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
              split_ifs with h
              · exact mul_inv_cancel₀ (hpos i).ne'
              · rfl
        _ = 1 := by rw [Matrix.mul_one, hE.2.1]
    calc K⁻¹ = K⁻¹ * (K * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)) := by
            rw [hmul, Matrix.mul_one]
      _ = (K⁻¹ * K) * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ := by
            rw [Matrix.nonsing_inv_mul K (inv_spd_isUnit hK), Matrix.one_mul]
  set q : Fin N → ℝ := Uᵀ *ᵥ w.ofLp
  have hq_sq : dotProduct q q = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have : dotProduct q q = dotProduct w.ofLp w.ofLp := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec,
        dotProduct_comm]
    rw [this]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hsq : ‖matVec K⁻¹ w‖ ^ 2 ≤ (κ⁻¹ * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, ← hq_sq, dotProduct, Finset.mul_sum]
    set s : Fin N → ℝ := Matrix.diagonal (fun i => (lam i)⁻¹) *ᵥ q
    have hdot : ∑ i : Fin N, ‖(matVec K⁻¹ w) i‖ ^ 2 = dotProduct s s := by
      have hUs : K⁻¹ *ᵥ w.ofLp = U *ᵥ s := by
        rw [hKinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      calc ∑ i : Fin N, ‖(matVec K⁻¹ w) i‖ ^ 2
          = dotProduct (K⁻¹ *ᵥ w.ofLp) (K⁻¹ *ᵥ w.ofLp) := by
              simp [matVec, dotProduct, Real.norm_eq_abs, sq]
        _ = dotProduct (U *ᵥ s) (U *ᵥ s) := by rw [hUs]
        _ = dotProduct s s := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
                hE.1, Matrix.one_mulVec]
    rw [hdot, dotProduct]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := eigen_ge_of_quad_ge hE hκ i
    have hinv := inv_anti₀ hκ_pos hi
    have hsq_inv : ((lam i)⁻¹) ^ 2 ≤ (κ⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (hpos i).le) hinv 2
    simp only [s, Matrix.mulVec_diagonal]
    have := mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg (q i))
    simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  exact le_of_sq_le_sq hsq (mul_nonneg (inv_nonneg.mpr hκ_pos.le) (norm_nonneg w))

/-- Linearity of `anisoDrift` in the matrix argument `Q`. -/
lemma anisoDrift_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ) :
    anisoDrift Φ θ K (Q₁ + Q₂) = anisoDrift Φ θ K Q₁ + anisoDrift Φ θ K Q₂ := by
  unfold anisoDrift
  simp only [Matrix.mul_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  abel

lemma anisoDrift_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K Q₁ Q₂ : Matrix (Fin N) (Fin N) ℝ) :
    anisoDrift Φ θ K (Q₁ - Q₂) = anisoDrift Φ θ K Q₁ - anisoDrift Φ θ K Q₂ := by
  unfold anisoDrift
  simp only [Matrix.mul_sub, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

lemma anisoDrift_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K Q : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) :
    anisoDrift Φ θ K (c • Q) = c • anisoDrift Φ θ K Q := by
  unfold anisoDrift
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_neg]

/-- Linear map `Y ↦ anisoDrift Φ θ K (lyapInv K Y)` for SPD `K`. -/
noncomputable def lyapCorrLM
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {N : ℕ} (Φ : E → EuclideanSpace ℝ (Fin N)) (θ : E)
    (K : Matrix (Fin N) (Fin N) ℝ) (hK : O39.IsSPDMat K) :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] E where
  toFun Y := anisoDrift Φ θ K (lyapInv K Y)
  map_add' Y₁ Y₂ := by rw [lyapInv_add hK, anisoDrift_add]
  map_smul' c Y := by simp [lyapInv_smul hK, anisoDrift_smul]

/-- Uniform bound and Lipschitz estimate for `Y ↦ anisoDrift Φ x (ntkMatrix Φ x) (lyapInv (ntkMatrix Φ x) Y)`. -/
lemma norm_lyapCorr_sub_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {x₁ x₂ : EuclideanSpace ℝ (Fin P)}
    (h1 : ∃ t ∈ Set.Icc 0 T, ‖x₁ - z t‖ < ρ) (hf1 : Φ x₁ = y)
    (h2 : ∃ t ∈ Set.Icc 0 T, ‖x₂ - z t‖ < ρ) (hf2 : Φ x₂ = y)
    (Y : Matrix (Fin N) (Fin N) ℝ) :
    let LKm := 2 * (N : ℝ) * M₁ * M₂
    let LPV := M₂ * (Real.sqrt N / κ) * M₁ +
      M₁ * (((N : ℝ) / κ ^ 2) * LKm * M₁ + (Real.sqrt N / κ) * M₂)
    let LS := LPV * M₁ * M₂ + M₃ * M₁ + M₂ * M₂
    let LD := (N : ℝ) * (LKm * M₁ * M₂ + Real.sqrt N * M₁ ^ 2 * LS)
    let CD := (N : ℝ) * Real.sqrt N * M₁ ^ 3 * M₂
    let LΛ := LD * (2 * κ)⁻¹ + CD * ((2 * κ ^ 2)⁻¹ * LKm)
    ‖anisoDrift Φ x₁ (ntkMatrix Φ x₁) (lyapInv (ntkMatrix Φ x₁) Y) -
      anisoDrift Φ x₂ (ntkMatrix Φ x₂) (lyapInv (ntkMatrix Φ x₂) Y)‖ ≤
      LΛ * ‖x₁ - x₂‖ * frobNorm Y := by
  intro LKm LPV LS LD CD LΛ
  set K₁ := ntkMatrix Φ x₁
  set K₂ := ntkMatrix Φ x₂
  have hd1 := (sp.hΦ_C2 x₁ h1).differentiableAt (by norm_num)
  have hd2 := (sp.hΦ_C2 x₂ h2).differentiableAt (by norm_num)
  have hK1 := ntkMatrix_spd_of_surjective hd1 (sp.hΦ_surj x₁ h1 hf1)
  have hK2 := ntkMatrix_spd_of_surjective hd2 (sp.hΦ_surj x₂ h2 hf2)
  have hsp : anisoDrift Φ x₁ K₁ (lyapInv K₁ Y) - anisoDrift Φ x₂ K₂ (lyapInv K₂ Y) =
      (anisoDrift Φ x₁ K₁ (lyapInv K₂ Y) - anisoDrift Φ x₂ K₂ (lyapInv K₂ Y)) +
      anisoDrift Φ x₁ K₁ (lyapInv K₁ Y - lyapInv K₂ Y) := by
    rw [anisoDrift_sub]; abel
  rw [hsp]
  have ht1 : ‖anisoDrift Φ x₁ K₁ (lyapInv K₂ Y) - anisoDrift Φ x₂ K₂ (lyapInv K₂ Y)‖ ≤
      LD * (2 * κ)⁻¹ * ‖x₁ - x₂‖ * frobNorm Y := by
    have hL := norm_anisoDrift_sub_le sp h1 hf1 h2 hf2 (lyapInv K₂ Y)
    have hQ := lyapInv_frobNorm_le hK2 sp.hκ (sp.hK_eig x₂ h2 hf2) (Y := Y)
    have hLD_nn : 0 ≤ LD := by
      dsimp [LD, LS, LPV, LKm]; positivity [sp.hM₁, sp.hM₂, sp.hM₃, sp.hκ]
    calc _ ≤ LD * ‖x₁ - x₂‖ * frobNorm (lyapInv K₂ Y) := hL
      _ ≤ LD * ‖x₁ - x₂‖ * ((2 * κ)⁻¹ * frobNorm Y) :=
          mul_le_mul_of_nonneg_left hQ (mul_nonneg hLD_nn (norm_nonneg _))
      _ = LD * (2 * κ)⁻¹ * ‖x₁ - x₂‖ * frobNorm Y := by ring
  have ht2 : ‖anisoDrift Φ x₁ K₁ (lyapInv K₁ Y - lyapInv K₂ Y)‖ ≤
      CD * ((2 * κ ^ 2)⁻¹ * LKm) * ‖x₁ - x₂‖ * frobNorm Y := by
    have hD := norm_anisoDrift_le sp h1 hf1 (lyapInv K₁ Y - lyapInv K₂ Y)
    have hQ := lyapInv_sub_frobNorm_le hK1 hK2 sp.hκ
      (sp.hK_eig x₁ h1 hf1) (sp.hK_eig x₂ h2 hf2) (Y := Y)
    have hKsub := frobNorm_ntkMatrix_sub_le sp h1 h2
    have hCD_nn : 0 ≤ CD := by dsimp [CD]; positivity [sp.hM₁, sp.hM₂]
    calc _ ≤ CD * frobNorm (lyapInv K₁ Y - lyapInv K₂ Y) := hD
      _ ≤ CD * ((2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y) :=
          mul_le_mul_of_nonneg_left hQ hCD_nn
      _ ≤ CD * ((2 * κ ^ 2)⁻¹ * (LKm * ‖x₁ - x₂‖) * frobNorm Y) := by
          apply mul_le_mul_of_nonneg_left _ hCD_nn
          apply mul_le_mul_of_nonneg_right _ (frobNorm_nonneg Y)
          exact mul_le_mul_of_nonneg_left hKsub (by positivity [sp.hκ])
      _ = CD * ((2 * κ ^ 2)⁻¹ * LKm) * ‖x₁ - x₂‖ * frobNorm Y := by ring
  have hLΛ_eq : LΛ * ‖x₁ - x₂‖ * frobNorm Y =
      LD * (2 * κ)⁻¹ * ‖x₁ - x₂‖ * frobNorm Y +
      CD * ((2 * κ ^ 2)⁻¹ * LKm) * ‖x₁ - x₂‖ * frobNorm Y := by dsimp [LΛ]; ring
  exact (norm_add_le _ _).trans (by linarith only [ht1, ht2, hLΛ_eq])

/-- Sharp `O(‖δ‖ + η)` bound on the slow-fiber noise increment `D projP(θ̃)[gNoise]`,
using `D projP(z_p)[horizField Φ ξ z_p] = 0`. -/
lemma norm_projP_gNoise_le {P N : ℕ}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ} {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    {θ θt : EuclideanSpace ℝ (Fin P)} {B : Matrix (Fin N) (Fin N) ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} {η cm CB Cξ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hcm : 0 ≤ cm) (hCB : 0 ≤ CB) (hCξ : 0 ≤ Cξ)
    (hB : frobNorm B ≤ CB) (hξ : ‖ξ‖ ≤ Cξ)
    (hθ : ∃ t ∈ Set.Icc 0 T, ‖θ - z t‖ < ρ)
    (hθt : ∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ)
    (hshadow : ‖θ - θt‖ ≤ cm * η)
    (hδ_small : M₂ * ‖θt - projP θt‖ ≤ Real.sqrt κ / 2) :
    let zp := projP θt
    let δ := θt - zp
    let Mf := M₁ + Real.sqrt κ / 2
    let CMz := LprojP₁ * (M₁ * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) +
        M₂ * Cξ * (1 + cm)) + LprojP₂ * M₁ * Cξ
    ‖fderiv ℝ projP θt (horizField Φ (matVec (B - 1) (Φ θ - y) - ξ) θ)‖ ≤
      CMz * (‖δ‖ + η) := by
  intro zp δ Mf CMz
  have hzp := sp.hprojP_inTube θt hθt
  have hfzp := sp.hprojP_fiber θt hθt
  have hd_θ := (sp.hΦ_C2 θ hθ).differentiableAt (by norm_num)
  have hd_zp := (sp.hΦ_C2 zp hzp).differentiableAt (by norm_num)
  have hopen : ∀ᶠ p in nhds zp, ∃ t ∈ Set.Icc 0 T, ‖p - z t‖ < ρ := by
    rcases hzp with ⟨t₀, ht₀, hlt⟩
    have hball : zp ∈ Metric.ball (z t₀) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hlt
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hball)
      fun p hp => ⟨t₀, ht₀, by simpa [Metric.mem_ball, dist_eq_norm] using hp⟩
  have hprop := fderiv_proj_eq_vertProj_and_fderiv2_horiz_eq_zero
    (sp.hΦ_C2 zp hzp) (sp.hΦ_surj zp hzp hfzp) (sp.hprojP_C2 zp hzp)
    (sp.hprojP_id zp hzp hfzp) (hopen.mono fun p hp => sp.hprojP_fiber p hp)
    (hopen.mono fun p hp => sp.hprojP_orth p hp)
  have hξ_orth : horizField Φ ξ zp ∈ (vertSpace Φ zp)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro v hv
    rw [real_inner_comm, inner_horizField_eq_inner_fderiv ξ hd_zp v,
      show fderiv ℝ Φ zp v = 0 from hv, inner_zero_right]
  have hDξ0 : fderiv ℝ projP zp (horizField Φ ξ zp) = 0 := by
    rw [hprop.1]
    exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ zp)).mpr hξ_orth
  set rθ := Φ θ - y
  set r := Φ θt - y
  have hr_le : ‖r‖ ≤ Mf * ‖δ‖ := (delta_vs_res_bounds sp hθt hδ_small).2.1
  have hr_diff : ‖rθ - r‖ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
    have heq : rθ - r = fderiv ℝ Φ θt (θ - θt) + (Φ θ - Φ θt - fderiv ℝ Φ θt (θ - θt)) := by
      dsimp [rθ, r]; abel
    rw [heq]
    calc _ ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt))
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hshadow 2) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη1 hη0
          have hm := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg cm))
          linarith only [hm,
            show M₁ * (cm * η) + M₂ * (cm * η) ^ 2 = M₁ * cm * η + M₂ * cm ^ 2 * η ^ 2 by ring,
            show (M₁ * cm + M₂ * cm ^ 2) * η = M₁ * cm * η + M₂ * cm ^ 2 * η by ring]
  have hrθ_le : ‖rθ‖ ≤ (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
    have htri : ‖rθ‖ ≤ ‖r‖ + ‖rθ - r‖ := by
      have := norm_add_le r (rθ - r); simpa using this
    have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
    have hcc : 0 ≤ M₁ * cm + M₂ * cm ^ 2 := by positivity [sp.hM₁, sp.hM₂, hcm]
    have t1 : Mf * ‖δ‖ ≤ Mf * (‖δ‖ + η) := mul_le_mul_of_nonneg_left (by linarith only [hη0]) hMf_nn
    have t2 : (M₁ * cm + M₂ * cm ^ 2) * η ≤ (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) :=
      mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg δ]) hcc
    linarith only [htri, hr_le, hr_diff, t1, t2]
  have hB1 : frobNorm (B - 1) ≤ CB + Real.sqrt N := by
    have h1f : frobNorm (1 : Matrix (Fin N) (Fin N) ℝ) = Real.sqrt N := by
      unfold frobNorm frobNormSq; simp [Matrix.one_apply]
    exact (frobNorm_sub_le B 1).trans (by rw [h1f]; linarith only [hB])
  have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
    rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
    exact (norm_add_le _ _).trans (by linarith only [hshadow])
  have hsplit : fderiv ℝ projP θt (horizField Φ (matVec (B - 1) rθ - ξ) θ) =
      fderiv ℝ projP θt (horizField Φ (matVec (B - 1) rθ) θ - (horizField Φ ξ θ - horizField Φ ξ zp)) -
      (fderiv ℝ projP θt - fderiv ℝ projP zp) (horizField Φ ξ zp) := by
    rw [horizField_sub hd_θ, map_sub, map_sub, map_sub, ContinuousLinearMap.sub_apply, hDξ0, sub_zero]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
    abel
  rw [hsplit]
  have ht1 : ‖horizField Φ (matVec (B - 1) rθ) θ‖ ≤
      M₁ * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
    calc _ ≤ M₁ * (frobNorm (B - 1) * ‖rθ‖) :=
          (norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) _).trans
            (mul_le_mul_of_nonneg_left (norm_matVec_le_frobNorm_mul _ _) sp.hM₁)
      _ ≤ M₁ * ((CB + Real.sqrt N) * ((Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hB1 hrθ_le (norm_nonneg _) (by positivity)) sp.hM₁
      _ = _ := by ring
  have ht2 : ‖horizField Φ ξ θ - horizField Φ ξ zp‖ ≤ M₂ * Cξ * (1 + cm) * (‖δ‖ + η) := by
    calc _ ≤ M₂ * ‖ξ‖ * ‖θ - zp‖ := sp.hX_lip θ zp ξ hθ hzp
      _ ≤ M₂ * Cξ * ((1 + cm) * (‖δ‖ + η)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hξ sp.hM₂)
            (by linarith only [hθzp, mul_nonneg hcm (norm_nonneg δ), hη0]) (norm_nonneg _) (mul_nonneg sp.hM₂ hCξ)
      _ = _ := by ring
  have ht3 : ‖(fderiv ℝ projP θt - fderiv ℝ projP zp) (horizField Φ ξ zp)‖ ≤
      LprojP₂ * M₁ * Cξ * (‖δ‖ + η) := by
    calc _ ≤ (LprojP₂ * ‖δ‖) * (M₁ * ‖ξ‖) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (sp.hprojP_d2 θt zp hθt hzp) (norm_horizField_le hd_zp (sp.hΦ_d1 zp hzp) ξ)
              (norm_nonneg _) (mul_nonneg sp.hLprojP₂ (norm_nonneg _)))
      _ ≤ (LprojP₂ * (‖δ‖ + η)) * (M₁ * Cξ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hη0]) sp.hLprojP₂)
            (mul_le_mul_of_nonneg_left hξ sp.hM₁)
            (mul_nonneg sp.hM₁ (norm_nonneg _))
            (mul_nonneg sp.hLprojP₂ (by linarith only [norm_nonneg δ, hη0]))
      _ = _ := by ring
  calc _ ≤ LprojP₁ * (‖horizField Φ (matVec (B - 1) rθ) θ‖ +
          ‖horizField Φ ξ θ - horizField Φ ξ zp‖) +
        ‖(fderiv ℝ projP θt - fderiv ℝ projP zp) (horizField Φ ξ zp)‖ := by
          rw [sub_eq_add_neg]
          refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_neg]))
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          exact mul_le_mul (sp.hprojP_d1 θt hθt)
            (by rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans (by rw [norm_neg]))
            (norm_nonneg _) sp.hLprojP₁
    _ ≤ LprojP₁ * (M₁ * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) +
          M₂ * Cξ * (1 + cm) * (‖δ‖ + η)) + LprojP₂ * M₁ * Cξ * (‖δ‖ + η) :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) sp.hLprojP₁) ht3
    _ = CMz * (‖δ‖ + η) := by dsimp [CMz]; ring

/-- One-step energy inequality for `‖u‖²` absorbing all quadratic error terms into `-κ η ‖u‖²`. -/
lemma step_decomp_energy_local {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    {u u' ξ Wu detu : EuclideanSpace ℝ (Fin N)}
    {η κ M₁ Cξ CWu Cdu cu Rδ δn : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hκ : 0 < κ) (hM₁ : 0 ≤ M₁)
    (hCξ : 0 ≤ Cξ) (hCWu : 0 ≤ CWu) (hCdu : 0 ≤ Cdu)
    (hcu : 0 ≤ cu) (hRδ : 0 ≤ Rδ) (hδn_nn : 0 ≤ δn)
    (hK_lo : κ * ‖u‖ ^ 2 ≤ inner ℝ u (matVec K u))
    (hKu_le : ‖matVec K u‖ ≤ M₁ ^ 2 * ‖u‖)
    (hξ : ‖ξ‖ ≤ Cξ) (hδ_u : δn ≤ cu * ‖u‖) (hδ_le : δn ≤ Rδ)
    (hWu : ‖Wu‖ ≤ CWu * η * (δn + η))
    (hdetu : ‖detu‖ ≤ Cdu * η * (δn ^ 2 + η))
    (hu' : u' = u - η • matVec K u + η • ξ + Wu + detu)
    (hs1 : 4 * M₁ ^ 4 * η ≤ κ / 8)
    (hs2 : 8 * CWu ^ 2 * cu ^ 2 * η ≤ κ / 8)
    (hs3 : 8 * CWu ^ 2 * η ^ 2 ≤ 1)
    (hs4 : 8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η ≤ κ / 8)
    (hs5 : 8 * Cdu ^ 2 * η ^ 2 ≤ 1)
    (hs6 : 2 * Cdu * cu * Rδ ≤ κ / 8)
    (hs7 : 8 * Cdu ^ 2 * η ≤ κ) :
    ‖u'‖ ^ 2 - ‖u‖ ^ 2 ≤
      -(κ * η * ‖u‖ ^ 2) + 2 * inner ℝ u (η • ξ + Wu) + (4 * Cξ ^ 2 + 3) * η ^ 2 := by
  set a := -(η • matVec K u)
  set b := η • ξ
  have hu'_eq : u' = u + (a + b + Wu + detu) := by rw [hu']; dsimp [a, b]; abel
  have hexp : ‖u'‖ ^ 2 - ‖u‖ ^ 2 =
      2 * inner ℝ u a + 2 * inner ℝ u (b + Wu) + 2 * inner ℝ u detu +
      ‖a + b + Wu + detu‖ ^ 2 := by
    rw [hu'_eq, norm_add_sq_real]
    have hsplit : inner ℝ u (a + b + Wu + detu) =
        inner ℝ u a + inner ℝ u (b + Wu) + inner ℝ u detu := by
      rw [show a + b + Wu + detu = a + (b + Wu) + detu by abel, inner_add_right, inner_add_right]
    rw [hsplit]; ring
  have h4sq : ‖a + b + Wu + detu‖ ^ 2 ≤
      4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖Wu‖ ^ 2 + 4 * ‖detu‖ ^ 2 := by
    have htri : ‖a + b + Wu + detu‖ ≤ ‖a‖ + ‖b‖ + ‖Wu‖ + ‖detu‖ :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hrew : (‖a‖ + ‖b‖ + ‖Wu‖ + ‖detu‖) ^ 2 +
        (‖a‖ - ‖b‖) ^ 2 + (‖a‖ - ‖Wu‖) ^ 2 + (‖a‖ - ‖detu‖) ^ 2 +
        (‖b‖ - ‖Wu‖) ^ 2 + (‖b‖ - ‖detu‖) ^ 2 + (‖Wu‖ - ‖detu‖) ^ 2 =
        4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * ‖Wu‖ ^ 2 + 4 * ‖detu‖ ^ 2 := by ring
    linarith only [h1, hrew,
      sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖Wu‖), sq_nonneg (‖a‖ - ‖detu‖),
      sq_nonneg (‖b‖ - ‖Wu‖), sq_nonneg (‖b‖ - ‖detu‖), sq_nonneg (‖Wu‖ - ‖detu‖)]
  have hia : 2 * inner ℝ u a ≤ -(2 * κ * η * ‖u‖ ^ 2) := by
    have : inner ℝ u a = -(η * inner ℝ u (matVec K u)) := by
      dsimp [a]; rw [inner_neg_right, inner_smul_right]
    rw [this]
    have hm := mul_le_mul_of_nonneg_left hK_lo hη0.le
    linarith only [hm]
  have ha2 : 4 * ‖a‖ ^ 2 ≤ (κ / 8) * η * ‖u‖ ^ 2 := by
    have hn : ‖a‖ ≤ M₁ ^ 2 * η * ‖u‖ := by
      dsimp [a]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]
      exact (mul_le_mul_of_nonneg_left hKu_le hη0.le).trans_eq (by ring)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have h2 : 4 * ‖a‖ ^ 2 ≤ (4 * M₁ ^ 4 * η) * (η * ‖u‖ ^ 2) := by
      calc 4 * ‖a‖ ^ 2 ≤ 4 * (M₁ ^ 2 * η * ‖u‖) ^ 2 := by linarith only [h1]
        _ = (4 * M₁ ^ 4 * η) * (η * ‖u‖ ^ 2) := by ring
    exact h2.trans ((mul_le_mul_of_nonneg_right hs1 (mul_nonneg hη0.le (sq_nonneg ‖u‖))).trans_eq (by ring))
  have hb2 : 4 * ‖b‖ ^ 2 ≤ 4 * Cξ ^ 2 * η ^ 2 := by
    have hn : ‖b‖ ≤ Cξ * η := by
      dsimp [b]; rw [norm_smul, Real.norm_of_nonneg hη0.le]
      exact (mul_le_mul_of_nonneg_left hξ hη0.le).trans_eq (mul_comm _ _)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    calc 4 * ‖b‖ ^ 2 ≤ 4 * (Cξ * η) ^ 2 := by linarith only [h1]
      _ = 4 * Cξ ^ 2 * η ^ 2 := by ring
  have hW2 : 4 * ‖Wu‖ ^ 2 ≤ (κ / 8) * η * ‖u‖ ^ 2 + η ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hWu 2
    have hsq2 : (δn + η) ^ 2 ≤ 2 * (cu ^ 2 * ‖u‖ ^ 2 + η ^ 2) := by
      have hδ2 : δn ^ 2 ≤ cu ^ 2 * ‖u‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ hδn_nn hδ_u 2
      nlinarith only [sq_nonneg (δn - η), hδ2]
    have h2 : 4 * ‖Wu‖ ^ 2 ≤
        (8 * CWu ^ 2 * cu ^ 2 * η) * (η * ‖u‖ ^ 2) + (8 * CWu ^ 2 * η ^ 2) * η ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq2 (show 0 ≤ 4 * CWu ^ 2 * η ^ 2 by positivity)
      calc 4 * ‖Wu‖ ^ 2 ≤ 4 * (CWu * η * (δn + η)) ^ 2 := by linarith only [h1]
        _ = (4 * CWu ^ 2 * η ^ 2) * (δn + η) ^ 2 := by ring
        _ ≤ (4 * CWu ^ 2 * η ^ 2) * (2 * (cu ^ 2 * ‖u‖ ^ 2 + η ^ 2)) := hm
        _ = (8 * CWu ^ 2 * cu ^ 2 * η) * (η * ‖u‖ ^ 2) + (8 * CWu ^ 2 * η ^ 2) * η ^ 2 := by ring
    have h3 : (8 * CWu ^ 2 * cu ^ 2 * η) * (η * ‖u‖ ^ 2) ≤ (κ / 8) * η * ‖u‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hs2 (mul_nonneg hη0.le (sq_nonneg ‖u‖))
      calc (8 * CWu ^ 2 * cu ^ 2 * η) * (η * ‖u‖ ^ 2)
          ≤ (κ / 8) * (η * ‖u‖ ^ 2) := hm
        _ = (κ / 8) * η * ‖u‖ ^ 2 := by ring
    have h4 : (8 * CWu ^ 2 * η ^ 2) * η ^ 2 ≤ η ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hs3 (sq_nonneg η)
      calc (8 * CWu ^ 2 * η ^ 2) * η ^ 2 ≤ 1 * η ^ 2 := hm
        _ = η ^ 2 := one_mul _
    linarith only [h2, h3, h4]
  have hD2 : 4 * ‖detu‖ ^ 2 ≤ (κ / 8) * η * ‖u‖ ^ 2 + η ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hdetu 2
    have hδ4 : (δn ^ 2) ^ 2 ≤ cu ^ 2 * Rδ ^ 2 * ‖u‖ ^ 2 := by
      have hd2 : δn ^ 2 ≤ cu * Rδ * ‖u‖ := by
        calc δn ^ 2 = δn * δn := sq δn
          _ ≤ (cu * ‖u‖) * Rδ := mul_le_mul hδ_u hδ_le hδn_nn (mul_nonneg hcu (norm_nonneg u))
          _ = cu * Rδ * ‖u‖ := by ring
      have hpw := pow_le_pow_left₀ (sq_nonneg δn) hd2 2
      calc (δn ^ 2) ^ 2 ≤ (cu * Rδ * ‖u‖) ^ 2 := hpw
        _ = cu ^ 2 * Rδ ^ 2 * ‖u‖ ^ 2 := by ring
    have hsq2 : (δn ^ 2 + η) ^ 2 ≤ 2 * (cu ^ 2 * Rδ ^ 2 * ‖u‖ ^ 2 + η ^ 2) := by
      nlinarith only [sq_nonneg (δn ^ 2 - η), hδ4]
    have h2 : 4 * ‖detu‖ ^ 2 ≤
        (8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η) * (η * ‖u‖ ^ 2) + (8 * Cdu ^ 2 * η ^ 2) * η ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsq2 (show 0 ≤ 4 * Cdu ^ 2 * η ^ 2 by positivity)
      calc 4 * ‖detu‖ ^ 2 ≤ 4 * (Cdu * η * (δn ^ 2 + η)) ^ 2 := by linarith only [h1]
        _ = (4 * Cdu ^ 2 * η ^ 2) * (δn ^ 2 + η) ^ 2 := by ring
        _ ≤ (4 * Cdu ^ 2 * η ^ 2) * (2 * (cu ^ 2 * Rδ ^ 2 * ‖u‖ ^ 2 + η ^ 2)) := hm
        _ = (8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η) * (η * ‖u‖ ^ 2) + (8 * Cdu ^ 2 * η ^ 2) * η ^ 2 := by ring
    have h3 : (8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η) * (η * ‖u‖ ^ 2) ≤ (κ / 8) * η * ‖u‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hs4 (mul_nonneg hη0.le (sq_nonneg ‖u‖))
      calc (8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η) * (η * ‖u‖ ^ 2)
          ≤ (κ / 8) * (η * ‖u‖ ^ 2) := hm
        _ = (κ / 8) * η * ‖u‖ ^ 2 := by ring
    have h4 : (8 * Cdu ^ 2 * η ^ 2) * η ^ 2 ≤ η ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hs5 (sq_nonneg η)
      calc (8 * Cdu ^ 2 * η ^ 2) * η ^ 2 ≤ 1 * η ^ 2 := hm
        _ = η ^ 2 := one_mul _
    linarith only [h2, h3, h4]
  have hid : 2 * inner ℝ u detu ≤ (κ / 4) * η * ‖u‖ ^ 2 + η ^ 2 := by
    have hcs : inner ℝ u detu ≤ ‖u‖ * (Cdu * η * (δn ^ 2 + η)) :=
      (real_inner_le_norm u detu).trans (mul_le_mul_of_nonneg_left hdetu (norm_nonneg u))
    have ht1 : 2 * Cdu * η * ‖u‖ * δn ^ 2 ≤ (κ / 8) * η * ‖u‖ ^ 2 := by
      have hd2 : δn ^ 2 ≤ cu * Rδ * ‖u‖ := by
        have h := mul_le_mul hδ_u hδ_le hδn_nn (mul_nonneg hcu (norm_nonneg u))
        simpa only [← sq, mul_right_comm] using h
      have hm1 : 2 * Cdu * η * ‖u‖ * δn ^ 2 ≤ (2 * Cdu * cu * Rδ) * (η * ‖u‖ ^ 2) := by
        have := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 2 * Cdu * η * ‖u‖ by positivity)
        calc 2 * Cdu * η * ‖u‖ * δn ^ 2 ≤ 2 * Cdu * η * ‖u‖ * (cu * Rδ * ‖u‖) := this
          _ = (2 * Cdu * cu * Rδ) * (η * ‖u‖ ^ 2) := by ring
      exact hm1.trans ((mul_le_mul_of_nonneg_right hs6 (mul_nonneg hη0.le (sq_nonneg ‖u‖))).trans_eq (by ring))
    have ht2 : 2 * Cdu * η ^ 2 * ‖u‖ ≤ (κ / 8) * η * ‖u‖ ^ 2 + η ^ 2 := by
      have ham : 0 ≤ (κ * ‖u‖ - 8 * Cdu * η) ^ 2 := sq_nonneg _
      have hdiv : 2 * Cdu * η ^ 2 * ‖u‖ ≤ (κ / 8) * η * ‖u‖ ^ 2 + (8 * Cdu ^ 2 / κ) * η ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left ham (show 0 ≤ η / (8 * κ) by positivity)
        have heq : η / (8 * κ) * (κ * ‖u‖ - 8 * Cdu * η) ^ 2 =
            (κ / 8) * η * ‖u‖ ^ 2 - 2 * Cdu * η ^ 2 * ‖u‖ + (8 * Cdu ^ 2 / κ) * η ^ 3 := by
          field_simp; ring
        linarith only [hm, heq]
      have h3 : (8 * Cdu ^ 2 / κ) * η ^ 3 ≤ η ^ 2 := by
        have : (8 * Cdu ^ 2 * η) / κ ≤ 1 := (div_le_one hκ).mpr hs7
        calc (8 * Cdu ^ 2 / κ) * η ^ 3 = ((8 * Cdu ^ 2 * η) / κ) * η ^ 2 := by ring
          _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg η)
          _ = η ^ 2 := one_mul _
      linarith only [hdiv, h3]
    linarith only [hcs, ht1, ht2]
  have hκnn : 0 ≤ κ * η * ‖u‖ ^ 2 := by positivity
  linarith only [hexp, h4sq, hia, ha2, hb2, hW2, hD2, hid, hκnn]

/-- Recursive tracking state `(energySum n p, goodAll n p)` on `Fin n → Ω₀` (zero `Fin.cast`). -/
noncomputable def o37TrackState {P N : ℕ} {Ω₀ : Type*}
    (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N))
    (projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P))
    (y : EuclideanSpace ℝ (Fin N)) (z : ℝ → EuclideanSpace ℝ (Fin P))
    (B : Ω₀ → Matrix (Fin N) (Fin N) ℝ) (ξ : Ω₀ → EuclideanSpace ℝ (Fin N))
    (η β G Rr Rδ Rz CE : ℝ) :
    ∀ n : ℕ, (Fin n → Ω₀) → ℝ × Prop
  | 0, _ =>
    let θt := shadowParam (z 0) 0 η β
    let zp := projP θt
    (0, ‖(0 : EuclideanSpace ℝ (Fin P))‖ ≤ G ∧ ‖Φ θt - y‖ ≤ Rr ∧
        ‖θt - zp‖ ≤ Rδ ∧ ‖zp - z 0‖ ≤ Rz)
  | n + 1, ω =>
    let prev := o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE n (Fin.init ω)
    let sp0 := momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)
    let θt0 := shadowParam sp0.1 sp0.2 η β
    let zp0 := projP θt0
    let u0 := matVec (matOfGradAdj Φ zp0)⁻¹ (Φ θt0 - y)
    let en' := prev.1 + @ite _ prev.2 (Classical.propDecidable _) (‖u0‖ ^ 2) 0
    let sp1 := momTraj Φ y B ξ η β (z 0) 0 (n + 1) ω
    let θt1 := shadowParam sp1.1 sp1.2 η β
    let zp1 := projP θt1
    (en', prev.2 ∧
      (‖sp1.2‖ ≤ G ∧ ‖Φ θt1 - y‖ ≤ Rr ∧ ‖θt1 - zp1‖ ≤ Rδ ∧
        ‖zp1 - z (((n + 1 : ℕ) : ℝ) * η ^ 2)‖ ≤ Rz) ∧
      en' ≤ CE / η)

lemma measurable_o37TrackState {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {B : Ω₀ → Matrix (Fin N) (Fin N) ℝ} {ξ : Ω₀ → EuclideanSpace ℝ (Fin N)}
    (hΦ : Measurable Φ) (hdΦ : Measurable (fderiv ℝ Φ)) (hprojP : Measurable projP)
    (hB : ∀ i j, Measurable (fun ω => B ω i j)) (hξ : Measurable ξ)
    (η β G Rr Rδ Rz CE : ℝ) :
    ∀ n : ℕ,
      Measurable (fun p : Fin n → Ω₀ => (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE n p).1) ∧
      MeasurableSet {p : Fin n → Ω₀ | (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE n p).2}
  | 0 => ⟨measurable_const, MeasurableSet.const _⟩
  | n + 1 => by
    have ⟨hen_n, hgd_n⟩ := measurable_o37TrackState (y := y) (z := z) hΦ hdΦ hprojP hB hξ η β G Rr Rδ Rz CE n
    have hinit := TheoryLab.Support.measurable_finInit (Ω₀ := Ω₀) n
    have htr0 := (measurable_momTraj (y := y) hΦ hdΦ hB hξ η β (z 0) 0 n).comp hinit
    have hθt0 : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        shadowParam (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).1
          (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).2 η β) :=
      (measurable_fst.comp htr0).sub ((measurable_snd.comp htr0).const_smul (η * β / (1 - β)))
    have hzp0 := hprojP.comp hθt0
    have hKinv := measurable_matrix_inv (fun i j => measurable_matOfGradAdj hdΦ hzp0 i j)
    have hres0 : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        Φ (shadowParam (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).1
          (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).2 η β) - y) :=
      (hΦ.comp hθt0).sub measurable_const
    have hu0 := measurable_matVec hKinv hres0
    have hgood0 : MeasurableSet {ω : Fin (n + 1) → Ω₀ |
        (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE n (Fin.init ω)).2} := hgd_n.preimage hinit
    have hite : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        @ite _ (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE n (Fin.init ω)).2
          (Classical.propDecidable _)
          (‖matVec (matOfGradAdj Φ (projP (shadowParam
            (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).1
            (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).2 η β)))⁻¹
            (Φ (shadowParam
              (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).1
              (momTraj Φ y B ξ η β (z 0) 0 n (Fin.init ω)).2 η β) - y)‖ ^ 2) 0) :=
      Measurable.ite hgood0 (hu0.norm.pow_const 2) measurable_const
    have hen1 : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE (n + 1) ω).1) :=
      (hen_n.comp hinit).add hite
    have htr1 := measurable_momTraj (y := y) hΦ hdΦ hB hξ η β (z 0) 0 (n + 1)
    have hθt1 : Measurable (fun ω : Fin (n + 1) → Ω₀ =>
        shadowParam (momTraj Φ y B ξ η β (z 0) 0 (n + 1) ω).1
          (momTraj Φ y B ξ η β (z 0) 0 (n + 1) ω).2 η β) :=
      (measurable_fst.comp htr1).sub ((measurable_snd.comp htr1).const_smul (η * β / (1 - β)))
    have hzp1 := hprojP.comp hθt1
    have hgd1 : MeasurableSet {ω : Fin (n + 1) → Ω₀ |
        (o37TrackState Φ projP y z B ξ η β G Rr Rδ Rz CE (n + 1) ω).2} :=
      hgood0.inter (((measurableSet_le (measurable_snd.comp htr1).norm measurable_const).inter
        ((measurableSet_le ((hΦ.comp hθt1).sub measurable_const).norm measurable_const).inter
          ((measurableSet_le (hθt1.sub hzp1).norm measurable_const).inter
            (measurableSet_le (hzp1.sub measurable_const).norm measurable_const)))).inter
        (measurableSet_le hen1 measurable_const))
    exact ⟨hen1, hgd1⟩

private lemma matrix_eq_sum_single {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M = ∑ a : Fin N, ∑ b : Fin N, M a b • Matrix.single a b (1 : ℝ) := by
  ext r c
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single r
    (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single c
    (fun b _ hb => by simp [hb])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

set_option maxHeartbeats 8000000 in
/-- **Flagship `O37` Stage 2 — Finite-Step Normalized Momentum SGD Fiber Tracking**:
For normalized momentum SGD (`g_k = J(θ_k)ᵀ (B_k (Φ θ_k - y) - ξ_k)`,
`m_{k+1} = β m_k + (1 - β) g_k`, `θ_{k+1} = θ_k - η m_{k+1}`, fixed `0 ≤ β < 1`, bounded i.i.d.
shocks `(B_k, ξ_k)` with `𝔼[B] = I`, `𝔼[ξ] = 0`, `𝔼[ξ ξᵀ] = Σ`) initialized at `(z 0, 0)` under
uniform smoothness and `λ_min(K_z) ≥ κ > 0` on the `ρ`-tube around the reduced fiber flow `z([0, T])`:
there exist constants `CT > 0` and `η₀ > 0` (independent of `η`) such that for all `0 < η ≤ η₀`,
`Pr(∃ k ≤ ⌊T / η²⌋₊, ‖θ_k - z(k η²)‖ > CT * √(η * log η⁻¹)) ≤ η`. -/
theorem momentum_sgd_fiber_tracking {P N : ℕ} {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {ν : MeasureTheory.Measure Ω₀}
    {Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin N)}
    {projP : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)}
    {y : EuclideanSpace ℝ (Fin N)} {z : ℝ → EuclideanSpace ℝ (Fin P)}
    {SigmaM : Matrix (Fin N) (Fin N) ℝ}
    {T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃ CB Cξ β : ℝ}
    (sp : FiberTrackSpec Φ projP y z SigmaM T ρ κ M₁ M₂ M₃ LprojP₁ LprojP₂ LprojP₃)
    (sh : ShockSpec ν SigmaM CB Cξ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊T / η ^ 2⌋₊ => ν)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η := by
  haveI := sh.hprob
  -- Degenerate output dimension `N = 0`: `g ≡ 0`, `anisoDrift ≡ 0`, exact tracking `0 ≤ η`.
  by_cases hN0 : N = 0
  · subst hN0
    refine ⟨1, by norm_num, 1 / 4, by norm_num, fun η hη0 hη1 => ?_⟩
    have hgrad0 : ∀ a θ, gradAdj Φ a θ = 0 := fun a θ => by
      apply ext_inner_right ℝ; intro w
      rw [gradAdj, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, show a = 0 from Subsingleton.elim _ _, inner_zero_left, inner_zero_left]
    have htraj0 : ∀ k (p : Fin k → Ω₀), momTraj Φ y sh.B sh.ξ η β (z 0) 0 k p = (z 0, 0) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ n ih =>
        intro ω; simp [momTraj, ih (Fin.init ω), momStep, hgrad0]
    have hz_const : ∀ t ∈ Set.Icc 0 T, z t = z 0 := by
      intro t ht
      have hderiv0 : ∀ u ∈ Set.Icc 0 T, HasDerivWithinAt z (0 : EuclideanSpace ℝ (Fin P)) (Set.Icc 0 T) u := by
        intro u hu
        have hd := (sp.hz_ode u hu).hasDerivWithinAt (s := Set.Icc 0 T)
        simpa [anisoDrift] using hd
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hderiv0
        (fun _ _ => by simp) (convex_Icc 0 T) ⟨le_rfl, sp.hT.le⟩ ht
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hmv))
    have hempty : {ω : Fin ⌊T / η ^ 2⌋₊ → Ω₀ |
        ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > 1 * Real.sqrt (η * Real.log η⁻¹)} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro k hk
      have hkT : (k : ℝ) * η ^ 2 ∈ Set.Icc 0 T := by
        refine ⟨by positivity, ?_⟩
        have hfl : (k : ℝ) ≤ T / η ^ 2 :=
          (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity [sp.hT]))
        have := mul_le_mul_of_nonneg_right hfl (sq_nonneg η)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      rw [htraj0, hz_const _ hkT, sub_self, norm_zero]
      have hlog_nn : 0 ≤ Real.log η⁻¹ := by
        have h4 : 4 ≤ η⁻¹ := by rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hη0]; linarith only [hη1]
        exact le_trans (by norm_num : (0 : ℝ) ≤ 1)
          (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans h4))
      positivity
    rw [hempty, MeasureTheory.measure_empty]; exact zero_le _
  -- Main case: `0 < N`.
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hM₁_pos : 0 < M₁ := by
    have hz0 : ∃ t ∈ Set.Icc 0 T, ‖z 0 - z t‖ < ρ := ⟨0, ⟨le_rfl, sp.hT.le⟩, by simpa using sp.hρ⟩
    have hd0 := (sp.hΦ_C2 (z 0) hz0).differentiableAt (by norm_num)
    have hlo := sp.hK_eig (z 0) hz0 (sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩) (basisVec ⟨0, hN_pos⟩).ofLp
    have hhi := ntkMatrix_quad_le hd0 (sp.hΦ_d1 (z 0) hz0) (basisVec ⟨0, hN_pos⟩).ofLp
    have hdot1 : dotProduct (basisVec ⟨0, hN_pos⟩).ofLp (basisVec ⟨0, hN_pos⟩).ofLp = 1 := by
      simp [basisVec, dotProduct]
    have hsq : κ ≤ M₁ ^ 2 := by rw [hdot1, mul_one] at hlo hhi; exact hlo.trans hhi
    by_contra hle; push_neg at hle
    have h0 : M₁ = 0 := le_antisymm hle sp.hM₁
    rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hsq; linarith only [sp.hκ, hsq]
  -- All η-independent geometric, momentum, variance, and Grönwall constants.
  have ⟨G, hdef_G⟩ : ∃ x : ℝ, x = M₁ * (CB + Cξ) + 1 := ⟨_, rfl⟩
  have ⟨cm, hdef_cm⟩ : ∃ x : ℝ, x = (β / (1 - β)) * G := ⟨_, rfl⟩
  have ⟨Mf, hdef_Mf⟩ : ∃ x : ℝ, x = M₁ + Real.sqrt κ / 2 := ⟨_, rfl⟩
  have ⟨G0, hdef_G0⟩ : ∃ x : ℝ, x = G := ⟨_, rfl⟩
  have ⟨Cg1, hdef_Cg1⟩ : ∃ x : ℝ, x = M₂ * (CB + Cξ) * (1 + cm) := ⟨_, rfl⟩
  have ⟨cu, hdef_cu⟩ : ∃ x : ℝ, x = (2 / Real.sqrt κ) * M₁ ^ 2 := ⟨_, rfl⟩
  have ⟨Cr0, hdef_Cr0⟩ : ∃ x : ℝ, x = M₂ * G ^ 2 + M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) + M₁ * M₂ * Mf * (2 + cm) := ⟨_, rfl⟩
  have ⟨CprojP, hdef_CprojP⟩ : ∃ x : ℝ, x = LprojP₃ * G ^ 3 + (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) := ⟨_, rfl⟩
  have ⟨Cdrift, hdef_Cdrift⟩ : ∃ x : ℝ, x =
LprojP₃ * M₁ * (Mf + M₁ * cm + M₂ * cm ^ 2) +
    LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) +
    M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) +
    M₃ * Mf * (2 + 2 * cm ^ 2) + M₂ * Mf * cm + M₂ * Mf * (M₁ * M₂ / κ) := ⟨_, rfl⟩
  have ⟨Cdz, hdef_Cdz⟩ : ∃ x : ℝ, x = LprojP₁ * Cg1 + LprojP₂ * G0 + CprojP := ⟨_, rfl⟩
  have ⟨CdzErr, hdef_CdzErr⟩ : ∃ x : ℝ, x = CprojP + Cdrift := ⟨_, rfl⟩
  have ⟨CWu, hdef_CWu⟩ : ∃ x : ℝ, x =
(Real.sqrt N / κ) *
    (M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) + 2 * M₁ * M₂ * Cξ * (1 + cm)) := ⟨_, rfl⟩
  have ⟨Cdu, hdef_Cdu⟩ : ∃ x : ℝ, x =
κ⁻¹ * Cr0 +
    ((N : ℝ) / κ ^ 2) * (2 * (N : ℝ) * M₁ * M₂) * Cdz * (Mf + M₁ * G + M₂ * G ^ 2) * 2 := ⟨_, rfl⟩
  have ⟨CWr, hdef_CWr⟩ : ∃ x : ℝ, x = M₁ ^ 2 * (CB + Real.sqrt N + Cξ) := ⟨_, rfl⟩
  have ⟨CMz, hdef_CMz⟩ : ∃ x : ℝ, x =
LprojP₁ * (M₁ * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) +
    M₂ * Cξ * (1 + cm)) + LprojP₂ * M₁ * Cξ := ⟨_, rfl⟩
  have ⟨LKm, hdef_LKm⟩ : ∃ x : ℝ, x = 2 * (N : ℝ) * M₁ * M₂ := ⟨_, rfl⟩
  have ⟨LPV, hdef_LPV⟩ : ∃ x : ℝ, x =
M₂ * (Real.sqrt N / κ) * M₁ +
    M₁ * (((N : ℝ) / κ ^ 2) * LKm * M₁ + (Real.sqrt N / κ) * M₂) := ⟨_, rfl⟩
  have ⟨LS, hdef_LS⟩ : ∃ x : ℝ, x = LPV * M₁ * M₂ + M₃ * M₁ + M₂ * M₂ := ⟨_, rfl⟩
  have ⟨LD, hdef_LD⟩ : ∃ x : ℝ, x = (N : ℝ) * (LKm * M₁ * M₂ + Real.sqrt N * M₁ ^ 2 * LS) := ⟨_, rfl⟩
  have ⟨CD, hdef_CD⟩ : ∃ x : ℝ, x = (N : ℝ) * Real.sqrt N * M₁ ^ 3 * M₂ := ⟨_, rfl⟩
  have ⟨CΛ, hdef_CΛ⟩ : ∃ x : ℝ, x = CD * (2 * κ)⁻¹ := ⟨_, rfl⟩
  have ⟨LΛ, hdef_LΛ⟩ : ∃ x : ℝ, x = LD * (2 * κ)⁻¹ + CD * ((2 * κ ^ 2)⁻¹ * LKm) := ⟨_, rfl⟩
  have ⟨Lz, hdef_Lz⟩ : ∃ x : ℝ, x = CD * ((2 * κ)⁻¹ * ((N : ℝ) * Cξ ^ 2)) := ⟨_, rfl⟩
  have ⟨αE, hdef_αE⟩ : ∃ x : ℝ, x = 2 * (Cξ + 1) := ⟨_, rfl⟩
  have ⟨AE, hdef_AE⟩ : ∃ x : ℝ, x = κ / αE ^ 2 := ⟨_, rfl⟩
  have ⟨CE, hdef_CE⟩ : ∃ x : ℝ, x = ((8 * Cξ ^ 2 + 6) * T + 2) / κ := ⟨_, rfl⟩
  have ⟨CMU, hdef_CMU⟩ : ∃ x : ℝ, x = 2 * Cξ + 2 + 2 * M₁ ^ 2 * Cξ + ((N : ℝ) + 1) * Cξ ^ 2 := ⟨_, rfl⟩
  -- Variance constants (strictly positive via `+ 1`).
  have ⟨Vr, hdef_Vr⟩ : ∃ x : ℝ, x = CWr ^ 2 / κ + 1 := ⟨_, rfl⟩
  have ⟨Vz, hdef_Vz⟩ : ∃ x : ℝ, x = 2 * CMz ^ 2 * (cu ^ 2 * CE + T) + 1 := ⟨_, rfl⟩
  have ⟨VL, hdef_VL⟩ : ∃ x : ℝ, x = 2 * CΛ ^ 2 * CMU ^ 2 * (CE + T) + 1 := ⟨_, rfl⟩
  have ⟨Lcr, hdef_Lcr⟩ : ∃ x : ℝ, x = Real.log (12 * (N : ℝ) * (T + 2)) := ⟨_, rfl⟩
  have ⟨Lcp, hdef_Lcp⟩ : ∃ x : ℝ, x = Real.log (12 * (P : ℝ) * (T + 2)) := ⟨_, rfl⟩
  -- High-probability threshold constants (independent of η and of each other!).
  have ⟨Cr, hdef_Cr⟩ : ∃ x : ℝ, x = 2 * Real.sqrt N * Real.sqrt (2 * Vr * (Lcr + 3)) + 1 := ⟨_, rfl⟩
  have ⟨Cδ, hdef_Cδ⟩ : ∃ x : ℝ, x = (2 / Real.sqrt κ) * Cr := ⟨_, rfl⟩
  have ⟨Cu, hdef_Cu⟩ : ∃ x : ℝ, x = κ⁻¹ * Cr := ⟨_, rfl⟩
  have ⟨CMzT, hdef_CMzT⟩ : ∃ x : ℝ, x = Real.sqrt P * Real.sqrt (2 * Vz * (Lcp + 3)) := ⟨_, rfl⟩
  have ⟨CMLT, hdef_CMLT⟩ : ∃ x : ℝ, x = Real.sqrt P * Real.sqrt (2 * VL * (Lcp + 3)) := ⟨_, rfl⟩
  have ⟨CdetU, hdef_CdetU⟩ : ∃ x : ℝ, x =
    2 * Cdu * Cu * (cu ^ 2 * CE + T) +
    2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * T +
    2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * T +
    3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * CE + 2 * (CWu ^ 2 + Cdu ^ 2) * T) := ⟨_, rfl⟩
  have ⟨CdetZ, hdef_CdetZ⟩ : ∃ x : ℝ, x = CdzErr * (Cδ * cu ^ 2 * CE + Cδ * T + T) := ⟨_, rfl⟩
  have ⟨Cbase, hdef_Cbase⟩ : ∃ x : ℝ, x = CMzT + CMLT + CΛ * Cu ^ 2 + LΛ * Lz * CE + CΛ * CdetU + CdetZ + LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T + 1 := ⟨_, rfl⟩
  have ⟨Ca, hdef_Ca⟩ : ∃ x : ℝ, x = LD + 2 * CΛ * LKm := ⟨_, rfl⟩
  have ⟨Cz, hdef_Cz⟩ : ∃ x : ℝ, x = Cbase * Real.exp (Ca * (CE + T)) + 1 := ⟨_, rfl⟩
  have ⟨CT, hdef_CT⟩ : ∃ x : ℝ, x = cm + Cδ + Cz + 1 := ⟨_, rfl⟩
  -- Nonnegativity & positivity facts.
  have hG_pos : 0 < G := by rw [hdef_G]; positivity [sp.hM₁, sh.hCB_nn, sh.hCξ_nn]
  have hcm_nn : 0 ≤ cm := by
    rw [hdef_cm]; exact mul_nonneg (div_nonneg hβ0 (sub_nonneg.mpr hβ1.le)) hG_pos.le
  have hMf_pos : 0 < Mf := by rw [hdef_Mf]; positivity [hM₁_pos, sp.hκ]
  have hCg1_nn : 0 ≤ Cg1 := by rw [hdef_Cg1]; positivity [sp.hM₂, sh.hCB_nn, sh.hCξ_nn, hcm_nn]
  have hcu_nn : 0 ≤ cu := by rw [hdef_cu]; positivity [sp.hκ]
  have hCr0_nn : 0 ≤ Cr0 := by rw [hdef_Cr0]; positivity [sp.hM₁, sp.hM₂, hG_pos.le, hcm_nn, hMf_pos.le]
  have hCprojP_nn : 0 ≤ CprojP := by
    rw [hdef_CprojP, hdef_G0]; positivity [sp.hLprojP₂, sp.hLprojP₃, hG_pos.le, hCg1_nn]
  have hCdrift_nn : 0 ≤ Cdrift := by
    rw [hdef_Cdrift]; positivity [sp.hLprojP₂, sp.hLprojP₃, sp.hM₁, sp.hM₂, sp.hM₃, sp.hκ, hMf_pos.le, hcm_nn]
  have hCdz_nn : 0 ≤ Cdz := by rw [hdef_Cdz, hdef_G0]; positivity [sp.hLprojP₁, sp.hLprojP₂, hCg1_nn, hG_pos.le, hCprojP_nn]
  have hCdzErr_nn : 0 ≤ CdzErr := by rw [hdef_CdzErr]; exact add_nonneg hCprojP_nn hCdrift_nn
  have hCWu_nn : 0 ≤ CWu := by
    rw [hdef_CWu]; positivity [sp.hM₁, sp.hM₂, sp.hκ, sh.hCB_nn, sh.hCξ_nn, hMf_pos.le, hcm_nn]
  have hCdu_nn : 0 ≤ Cdu := by
    rw [hdef_Cdu]; positivity [sp.hM₁, sp.hM₂, sp.hκ, hCr0_nn, hCdz_nn, hMf_pos.le, hG_pos.le]
  have hCWr_nn : 0 ≤ CWr := by rw [hdef_CWr]; positivity [sp.hM₁, sh.hCB_nn, sh.hCξ_nn]
  have hCMz_nn : 0 ≤ CMz := by
    rw [hdef_CMz]; positivity [sp.hLprojP₁, sp.hLprojP₂, sp.hM₁, sp.hM₂, sh.hCB_nn, sh.hCξ_nn, hMf_pos.le, hcm_nn]
  have hLKm_nn : 0 ≤ LKm := by rw [hdef_LKm]; positivity [sp.hM₁, sp.hM₂]
  have hLD_nn : 0 ≤ LD := by rw [hdef_LD, hdef_LS, hdef_LPV]; positivity [sp.hM₁, sp.hM₂, sp.hM₃, sp.hκ, hLKm_nn]
  have hCD_nn : 0 ≤ CD := by rw [hdef_CD]; positivity [sp.hM₁, sp.hM₂]
  have hCΛ_nn : 0 ≤ CΛ := by rw [hdef_CΛ]; positivity [hCD_nn, sp.hκ]
  have hLΛ_nn : 0 ≤ LΛ := by rw [hdef_LΛ]; exact add_nonneg (mul_nonneg hLD_nn (by positivity [sp.hκ])) (mul_nonneg hCD_nn (mul_nonneg (by positivity [sp.hκ]) hLKm_nn))
  have hLz_nn : 0 ≤ Lz := by rw [hdef_Lz]; positivity [hCD_nn, sp.hκ, sh.hCξ_nn]
  have hαE_pos : 0 < αE := by rw [hdef_αE]; positivity [sh.hCξ_nn]
  have hAE_pos : 0 < AE := by rw [hdef_AE]; positivity [sp.hκ, hαE_pos]
  have hCE_pos : 0 < CE := by rw [hdef_CE]; positivity [sp.hT, sp.hκ, sh.hCξ_nn]
  have hCMU_nn : 0 ≤ CMU := by rw [hdef_CMU]; positivity [sp.hM₁, sh.hCξ_nn]
  have hVr_pos : 0 < Vr := by rw [hdef_Vr]; positivity [sp.hκ]
  have hVz_pos : 0 < Vz := by rw [hdef_Vz]; positivity [sp.hT, hCE_pos.le]
  have hVL_pos : 0 < VL := by rw [hdef_VL]; positivity [sp.hT, hCE_pos.le]
  have hCr_pos : 0 < Cr := by rw [hdef_Cr]; positivity
  have hCδ_pos : 0 < Cδ := by rw [hdef_Cδ]; positivity [sp.hκ, hCr_pos]
  have hCu_pos : 0 < Cu := by rw [hdef_Cu]; positivity [sp.hκ, hCr_pos]
  have hCa_nn : 0 ≤ Ca := by rw [hdef_Ca]; positivity [hLD_nn, hCΛ_nn, hLKm_nn]
  have hCz_pos : 0 < Cz := by
    have h1 : 0 ≤ CMzT := by rw [hdef_CMzT]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ CMLT := by rw [hdef_CMLT]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ CdetU := by
      rw [hdef_CdetU]
      positivity [hCdu_nn, hCu_pos.le, hcu_nn, hCE_pos.le, sp.hT.le, sh.hCξ_nn, hCWu_nn, hCδ_pos.le, sp.hM₁]
    have h4 : 0 ≤ CdetZ := by
      rw [hdef_CdetZ]
      positivity [hCdzErr_nn, hCδ_pos.le, hcu_nn, hCE_pos.le, sp.hT.le]
    have h5 : 0 ≤ Cbase := by
      rw [hdef_Cbase]
      positivity [h1, h2, hCΛ_nn, hCu_pos.le, hLΛ_nn, hLz_nn, hCE_pos.le, h3, h4, sh.hCξ_nn, sp.hT.le]
    rw [hdef_Cz]
    exact add_pos_of_nonneg_of_pos (mul_nonneg h5 (Real.exp_pos _).le) one_pos
  have hCbase_nn : 0 ≤ Cbase := by
    have h1 : 0 ≤ CMzT := by rw [hdef_CMzT]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ CMLT := by rw [hdef_CMLT]; exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : 0 ≤ CdetU := by
      rw [hdef_CdetU]
      positivity [hCdu_nn, hCu_pos.le, hcu_nn, hCE_pos.le, sp.hT.le, sh.hCξ_nn, hCWu_nn, hCδ_pos.le, sp.hM₁]
    have h4 : 0 ≤ CdetZ := by
      rw [hdef_CdetZ]
      positivity [hCdzErr_nn, hCδ_pos.le, hcu_nn, hCE_pos.le, sp.hT.le]
    rw [hdef_Cbase]
    positivity [h1, h2, hCΛ_nn, hCu_pos.le, hLΛ_nn, hLz_nn, hCE_pos.le, h3, h4, sh.hCξ_nn, sp.hT.le]
  have hCT_pos : 0 < CT := by rw [hdef_CT]; positivity [hcm_nn, hCδ_pos, hCz_pos]
  -- Handle `P = 0` trivially (parameter space is a singleton).
  by_cases hP0 : P = 0
  · subst hP0
    refine ⟨CT, hCT_pos, 1 / 4, by norm_num, fun η hη0 hη1 => ?_⟩
    have hempty : {ω : Fin ⌊T / η ^ 2⌋₊ → Ω₀ |
        ∃ k : ℕ, ∃ hk : k ≤ ⌊T / η ^ 2⌋₊,
          ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 -
            z ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro k hk
      rw [show (momTraj Φ y sh.B sh.ξ η β (z 0) 0 k (TheoryLab.Support.pref k hk ω)).1 =
          z ((k : ℝ) * η ^ 2) from Subsingleton.elim _ _, sub_self, norm_zero]
      positivity
    rw [hempty, MeasureTheory.measure_empty]; exact zero_le _
  have hP_pos : 0 < P := Nat.pos_of_ne_zero hP0
  -- Choose `δ₀ > 0` small enough to enforce every tube, Taylor, contraction, and absorption inequality.
  have ⟨Dsum, hdef_Dsum⟩ : ∃ x : ℝ, x = cm + Cδ + Cz + G + 1 := ⟨_, rfl⟩
  have ⟨δ₀, hdef_δ₀⟩ : ∃ x : ℝ, x = min 1
    (min (ρ / (2 * Dsum))
    (min (Real.sqrt κ / (4 * (M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1)))
    (min (1 / (2 * (Cδ + (1 + LprojP₁) * G + 1)))
    (min (1 / (2 * (Mf * Cδ + M₁ * cm + M₂ * cm ^ 2 + 1)))
    (min (1 / (2 * (CWu * (Cδ + 1) + 1)))
    (min (κ / (4 * (LKm * Cz + 1)))
    (min (1 / (4 * (κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) + 1)))
    (min (1 / (2 * (Cu + 1)))
    (min (κ / (8 * (4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 + 1)))
    (1 / (8 * (CWu ^ 2 + Cdu ^ 2 + 1)))))))))))) := ⟨_, rfl⟩
  have hDsum_pos : 0 < Dsum := by
    rw [hdef_Dsum]
    exact add_pos (add_pos (add_pos (add_pos_of_nonneg_of_pos hcm_nn hCδ_pos) hCz_pos) hG_pos) one_pos
  have hδ₀_pos : 0 < δ₀ := by
    have hp1 : 0 < Cδ + (1 + LprojP₁) * G + 1 := by
      have h1 : 0 ≤ (1 + LprojP₁) * G := mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le
      exact add_pos (add_pos_of_pos_of_nonneg hCδ_pos h1) one_pos
    have hp2 : 0 < M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg sp.hM₂ hp1.le) one_pos
    have hp3 : 0 < Mf * Cδ + M₁ * cm + M₂ * cm ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (mul_nonneg hMf_pos.le hCδ_pos.le)
        (mul_nonneg sp.hM₁ hcm_nn)) (mul_nonneg sp.hM₂ (sq_nonneg cm))) one_pos
    have hp4 : 0 < CWu * (Cδ + 1) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hCWu_nn (add_pos hCδ_pos one_pos).le) one_pos
    have hp5 : 0 < LKm * Cz + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg hLKm_nn hCz_pos.le) one_pos
    have hp6 : 0 < κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (inv_nonneg.mpr sp.hκ.le) hCr0_nn)
        (add_nonneg (sq_nonneg Cδ) zero_le_one)) one_pos
    have hp7 : 0 < Cu + 1 := add_pos hCu_pos one_pos
    have hp8 : 0 < 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 +
        2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 + 1 := by
      have t1 : 0 ≤ 4 * M₁ ^ 4 := mul_nonneg (by norm_num) (pow_nonneg sp.hM₁ 4)
      have t2 : 0 ≤ 8 * CWu ^ 2 * cu ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg CWu)) (sq_nonneg cu)
      have t3 : 0 ≤ 8 * Cdu ^ 2 * cu ^ 2 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg Cdu)) (sq_nonneg cu)
      have t4 : 0 ≤ 2 * Cdu * cu * Cδ := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCdu_nn) hcu_nn) hCδ_pos.le
      have t5 : 0 ≤ 8 * Cdu ^ 2 := mul_nonneg (by norm_num) (sq_nonneg Cdu)
      exact add_pos_of_nonneg_of_pos (add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 t2) t3) t4) t5) one_pos
    have hp9 : 0 < CWu ^ 2 + Cdu ^ 2 + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg CWu) (sq_nonneg Cdu)) one_pos
    rw [hdef_δ₀]
    exact lt_min one_pos (lt_min (div_pos sp.hρ (mul_pos (by norm_num) hDsum_pos))
      (lt_min (div_pos (Real.sqrt_pos.mpr sp.hκ) (mul_pos (by norm_num) hp2))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) hp1))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) hp3))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) hp4))
      (lt_min (div_pos sp.hκ (mul_pos (by norm_num) hp5))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) hp6))
      (lt_min (div_pos one_pos (mul_pos (by norm_num) hp7))
      (lt_min (div_pos sp.hκ (mul_pos (by norm_num) hp8))
        (div_pos one_pos (mul_pos (by norm_num) hp9)))))))))))
  -- Choose `η₀ > 0` enforcing `sqrt_eta_log_bounds` at `δ₀`, `η₀ M₁² ≤ 1`, and `exp_neg_div_eta_le`.
  have ⟨η₀, hdef_η₀⟩ : ∃ x : ℝ, x = min (1 / 4)
    (min ((δ₀ / 2) ^ 4)
    (min (AE ^ 4 / (144 * (T + 2)))
    (min (1 / (M₁ ^ 2 + 1))
    (1 / (Cr0 * (Cδ ^ 2 + 1) * (4 / (κ * Cr)) + 1))))) := ⟨_, rfl⟩
  have hη₀_pos : 0 < η₀ := by
    rw [hdef_η₀]
    refine lt_min (by norm_num) (lt_min (pow_pos (half_pos hδ₀_pos) 4)
      (lt_min (div_pos (pow_pos hAE_pos 4) (mul_pos (by norm_num) (add_pos sp.hT (by norm_num))))
      (lt_min (div_pos one_pos (by positivity [sp.hM₁]))
        (div_pos one_pos (by positivity [hCr0_nn, hCδ_pos, sp.hκ, hCr_pos])))))
  refine ⟨CT, hCT_pos, η₀, hη₀_pos, fun η hη0 hη_le => ?_⟩
  -- Unpack smallness bounds at `η`.
  have hη_q : η ≤ 1 / 4 := hη_le.trans (by rw [hdef_η₀]; exact min_le_left _ _)
  have hη_1 : η ≤ 1 := hη_q.trans (by norm_num)
  have hη_d4 : η ≤ (δ₀ / 2) ^ 4 := hη_le.trans (by rw [hdef_η₀]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hη_AE : η ≤ AE ^ 4 / (144 * (T + 2)) :=
    hη_le.trans (by rw [hdef_η₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη_M1 : η * M₁ ^ 2 ≤ 1 := by
    have h : η ≤ 1 / (M₁ ^ 2 + 1) := by
      rw [hdef_η₀] at hη_le
      exact hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ M₁ ^ 2 + 1 by positivity)
    rw [one_div_mul_cancel (by positivity)] at hm
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη0.le).trans hm
  have hlog_b := sqrt_eta_log_bounds hδ₀_pos hη0 hη_q hη_d4
  set s := Real.sqrt (η * Real.log η⁻¹)
  have hlog_ge1 : 1 ≤ Real.log η⁻¹ := hlog_b.1
  have hs_le : s ≤ δ₀ := hlog_b.2.1
  have hs_sq_le : η * Real.log η⁻¹ ≤ δ₀ ^ 3 := hlog_b.2.2.1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = η * Real.log η⁻¹ := Real.sq_sqrt (by positivity)
  have hη_le_s : η ≤ s := by
    have h1 : η ≤ η * Real.log η⁻¹ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_ge1 hη0.le
    have hs1 : s ≤ 1 := hs_le.trans (by rw [hdef_δ₀]; exact min_le_left _ _)
    have h2 : η ≤ s ^ 2 := by rw [hs_sq]; exact h1
    have hs2_s : s ^ 2 ≤ s := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hs1 hs_pos.le
    exact h2.trans hs2_s
  -- Step-level radii `Rr = Cr * s`, `Rδ = Cδ * s`, `Rz = Cz * s`.
  let Rr : ℝ := Cr * s
  let Rδ : ℝ := Cδ * s
  let Rz : ℝ := Cz * s
  let K : ℕ := ⌊T / η ^ 2⌋₊
  have hK_le : (K : ℝ) ≤ T / η ^ 2 := Nat.floor_le (by positivity [sp.hT])
  have hKη : (K : ℝ) * η ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right hK_le (sq_nonneg η)
    rwa [div_mul_cancel₀ _ (by positivity)] at this
  have hδ0_1 : δ₀ ≤ 1 := by rw [hdef_δ₀]; exact min_le_left _ _
  have hδ0_ρ : δ₀ * Dsum < ρ := by
    have h : δ₀ ≤ ρ / (2 * Dsum) := by rw [hdef_δ₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hd := h
    have hD_pos : 0 < Dsum := hDsum_pos
    have hm := mul_le_mul_of_nonneg_right hd hD_pos.le
    calc δ₀ * Dsum ≤ ρ / (2 * Dsum) * Dsum := hm
      _ = ρ / 2 := by field_simp
      _ < ρ := half_lt_self sp.hρ
  have hδ0_small : M₂ * (Cδ + (1 + LprojP₁) * G + 1) * δ₀ ≤ Real.sqrt κ / 2 := by
    have h : δ₀ ≤ Real.sqrt κ / (4 * (M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hden_pos : 0 < M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1 := by
      positivity [sp.hM₂, sp.hLprojP₁, hCδ_pos, hG_pos]
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1 by positivity)
    calc M₂ * (Cδ + (1 + LprojP₁) * G + 1) * δ₀
        ≤ (M₂ * (Cδ + (1 + LprojP₁) * G + 1) + 1) * δ₀ := by
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le
      _ ≤ Real.sqrt κ / 4 := by
          refine hm.trans (le_of_eq ?_); field_simp
      _ ≤ Real.sqrt κ / 2 := div_le_div_of_nonneg_left (Real.sqrt_nonneg κ) (by norm_num) (by norm_num)
  have hδ0_d1 : (Cδ + (1 + LprojP₁) * G + 1) * δ₀ ≤ 1 := by
    have h : δ₀ ≤ 1 / (2 * (Cδ + (1 + LprojP₁) * G + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hpos : 0 < Cδ + (1 + LprojP₁) * G + 1 := by positivity [sp.hLprojP₁, hCδ_pos, hG_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    calc (Cδ + (1 + LprojP₁) * G + 1) * δ₀ ≤ 1 / 2 := hm.trans (le_of_eq (by field_simp))
      _ ≤ 1 := by norm_num
  have hδ0_rθ : (Mf * Cδ + M₁ * cm + M₂ * cm ^ 2) * δ₀ ≤ 1 := by
    have h : δ₀ ≤ 1 / (2 * (Mf * Cδ + M₁ * cm + M₂ * cm ^ 2 + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hpos : 0 < Mf * Cδ + M₁ * cm + M₂ * cm ^ 2 + 1 := by
      positivity [hMf_pos, hCδ_pos, sp.hM₁, sp.hM₂, hcm_nn]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (Mf * Cδ + M₁ * cm + M₂ * cm ^ 2 + 1) * δ₀ ≤ 1 / 2 :=
      hm.trans (le_of_eq (by rw [mul_one_div, mul_comm 2, ← div_div, div_self hpos.ne']))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans (h1.trans (by norm_num))
  have hδ0_Wu : CWu * (Cδ + 1) * δ₀ ≤ 1 := by
    have h : δ₀ ≤ 1 / (2 * (CWu * (Cδ + 1) + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hpos : 0 < CWu * (Cδ + 1) + 1 := by positivity [hCWu_nn, hCδ_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (CWu * (Cδ + 1) + 1) * δ₀ ≤ 1 / 2 := hm.trans (le_of_eq (by field_simp))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans (h1.trans (by norm_num))
  have hδ0_K : LKm * Cz * δ₀ ≤ κ / 4 := by
    have h : δ₀ ≤ κ / (4 * (LKm * Cz + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have hpos : 0 < LKm * Cz + 1 := by positivity [hLKm_nn, hCz_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (LKm * Cz + 1) * δ₀ ≤ κ / 4 := hm.trans (le_of_eq (by field_simp))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans h1
  have hδ0_res : κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) * δ₀ ≤ Cr / 4 := by
    have h : δ₀ ≤ 1 / (4 * (κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))))
    have hpos : 0 < κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) + 1 := by positivity [sp.hκ, hCr0_nn, hCδ_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) + 1) * δ₀ ≤ 1 / 4 :=
      hm.trans (le_of_eq (by rw [mul_one_div, mul_comm 4, ← div_div, div_self hpos.ne']))
    have hCr1 : 1 ≤ Cr := by rw [hdef_Cr]; exact le_add_of_nonneg_left (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans
      (h1.trans (div_le_div_of_nonneg_right hCr1 (by norm_num)))
  have hδ0_u : Cu * δ₀ ≤ 1 := by
    have h : δ₀ ≤ 1 / (2 * (Cu + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
    have hpos : 0 < Cu + 1 := by positivity [hCu_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (Cu + 1) * δ₀ ≤ 1 / 2 := hm.trans (le_of_eq (by field_simp))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans (h1.trans (by norm_num))
  have hδ0_en1 : (4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 +
      2 * Cdu * cu * Cδ + 8 * Cdu ^ 2) * δ₀ ≤ κ / 8 := by
    have h : δ₀ ≤ κ / (8 * (4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 +
        2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
    have hpos : 0 < 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 +
        2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 + 1 := by
      positivity [sp.hM₁, hCWu_nn, hCdu_nn, hcu_nn, hCδ_pos]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 +
        2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 + 1) * δ₀ ≤ κ / 8 := hm.trans (le_of_eq (by field_simp))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans h1
  have hδ0_en2 : (CWu ^ 2 + Cdu ^ 2) * δ₀ ≤ 1 / 8 := by
    have h : δ₀ ≤ 1 / (8 * (CWu ^ 2 + Cdu ^ 2 + 1)) := by
      rw [hdef_δ₀]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))
    have hpos : 0 < CWu ^ 2 + Cdu ^ 2 + 1 := by positivity [hCWu_nn, hCdu_nn]
    have hm := mul_le_mul_of_nonneg_left h hpos.le
    have h1 : (CWu ^ 2 + Cdu ^ 2 + 1) * δ₀ ≤ 1 / 8 := hm.trans (le_of_eq (by field_simp))
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ₀_pos.le).trans h1
  have hRδ_le_δ0 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
  have hη_le_δ0 : η ≤ δ₀ := hη_le_s.trans hs_le
  -- Deterministic reference matrices `Kstar j = ntkMatrix Φ (z (j * η²))`.
  let Kstar : ℕ → Matrix (Fin N) (Fin N) ℝ := fun j => ntkMatrix Φ (z ((j : ℝ) * η ^ 2))
  have hKstar_spd : ∀ j ≤ K, O39.IsSPDMat (Kstar j) := fun j hj => by
    have ht : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := by
      refine ⟨by positivity, ?_⟩
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg η)).trans hKη
    have hzt : ∃ t ∈ Set.Icc 0 T, ‖z ((j : ℝ) * η ^ 2) - z t‖ < ρ := ⟨_, ht, by simpa using sp.hρ⟩
    exact ntkMatrix_spd_of_surjective ((sp.hΦ_C2 _ hzt).differentiableAt (by norm_num))
      (sp.hΦ_surj _ hzt (sp.hz_zero _ ht))
  have hKstar_lo : ∀ j ≤ K, ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (Kstar j *ᵥ v) :=
    fun j hj => by
      have ht : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg η)).trans hKη⟩
      exact sp.hK_eig _ ⟨_, ht, by simpa using sp.hρ⟩ (sp.hz_zero _ ht)
  have hKstar_hi : ∀ j ≤ K, ∀ v : Fin N → ℝ, dotProduct v (Kstar j *ᵥ v) ≤ M₁ ^ 2 * dotProduct v v :=
    fun j hj => by
      have ht : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg η)).trans hKη⟩
      have hzt : ∃ t ∈ Set.Icc 0 T, ‖z ((j : ℝ) * η ^ 2) - z t‖ < ρ := ⟨_, ht, by simpa using sp.hρ⟩
      exact ntkMatrix_quad_le ((sp.hΦ_C2 _ hzt).differentiableAt (by norm_num)) (sp.hΦ_d1 _ hzt)
  have hηκ_pos : 0 < η * κ := mul_pos hη0 sp.hκ
  have hηκ_le1 : η * κ ≤ 1 := by
    have hκ_le : κ ≤ M₁ ^ 2 := by
      have := hKstar_lo 0 (Nat.zero_le K) (basisVec ⟨0, hN_pos⟩).ofLp
      have h2 := hKstar_hi 0 (Nat.zero_le K) (basisVec ⟨0, hN_pos⟩).ofLp
      have hd1 : dotProduct (basisVec ⟨0, hN_pos⟩).ofLp (basisVec ⟨0, hN_pos⟩).ofLp = 1 := by
        simp [basisVec, dotProduct]
      rw [hd1, mul_one] at this h2; exact this.trans h2
    exact (mul_le_mul_of_nonneg_left hκ_le hη0.le).trans hη_M1
  -- Shorthand accessors for `o37TrackState`, `shd`, `projAt`, `uAt`, `gNoiseAt`, `WuAt`, `ΛAt`.
  let st := o37TrackState Φ projP y z sh.B sh.ξ η β G Rr Rδ Rz CE
  let good : ∀ n, (Fin n → Ω₀) → Prop := fun n p => (st n p).2
  let enSum : ∀ n, (Fin n → Ω₀) → ℝ := fun n p => (st n p).1
  let traj := momTraj Φ y sh.B sh.ξ η β (z 0) 0
  let shd : ∀ n, (Fin n → Ω₀) → EuclideanSpace ℝ (Fin P) := fun n p =>
    shadowParam (traj n p).1 (traj n p).2 η β
  let zpAt : ∀ n, (Fin n → Ω₀) → EuclideanSpace ℝ (Fin P) := fun n p => projP (shd n p)
  let uAt : ∀ n, (Fin n → Ω₀) → EuclideanSpace ℝ (Fin N) := fun n p =>
    matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (Φ (shd n p) - y)
  let gNoiseAt : ∀ n, (Fin n → Ω₀) → Ω₀ → EuclideanSpace ℝ (Fin P) := fun n p ω₀ =>
    gradAdj Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1
  let WuAt : ∀ n, (Fin n → Ω₀) → Ω₀ → EuclideanSpace ℝ (Fin N) := fun n p ω₀ =>
    -(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))) -
      η • sh.ξ ω₀
  let ΛAt : ℕ → Matrix (Fin N) (Fin N) ℝ → EuclideanSpace ℝ (Fin P) := fun j Y =>
    anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) Y)
  -- Measurability primitives reused by all 4 stopped martingales.
  have hmeas_traj : ∀ n, Measurable (traj n) :=
    measurable_momTraj sp.hΦ_meas sp.hdΦ_meas sh.hB_meas sh.hξ_meas η β (z 0) 0
  have hmeas_shd : ∀ n, Measurable (shd n) := fun n =>
    (measurable_fst.comp (hmeas_traj n)).sub ((measurable_snd.comp (hmeas_traj n)).const_smul (η * β / (1 - β)))
  have hmeas_zp : ∀ n, Measurable (zpAt n) := fun n => sp.hprojP_meas.comp (hmeas_shd n)
  have hmeas_u : ∀ n, Measurable (uAt n) := fun n =>
    measurable_matVec (measurable_matrix_inv fun i j => measurable_matOfGradAdj sp.hdΦ_meas (hmeas_zp n) i j)
      ((sp.hΦ_meas.comp (hmeas_shd n)).sub measurable_const)
  have hmeas_good : ∀ n, MeasurableSet {p : Fin n → Ω₀ | good n p} := fun n =>
    (measurable_o37TrackState sp.hΦ_meas sp.hdΦ_meas sp.hprojP_meas sh.hB_meas sh.hξ_meas
      η β G Rr Rδ Rz CE n).2
  have hmeas_gN : ∀ n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => gNoiseAt n q.1 q.2) := fun n =>
    have hθ : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => (traj n q.1).1) :=
      (measurable_fst.comp (hmeas_traj n)).comp measurable_fst
    have hB1 : ∀ i j, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => (sh.B q.2 - 1) i j) := fun i j =>
      ((sh.hB_meas i j).comp measurable_snd).sub measurable_const
    have ha : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        matVec (sh.B q.2 - 1) (Φ (traj n q.1).1 - y) - sh.ξ q.2) :=
      (measurable_matVec hB1 ((sp.hΦ_meas.comp hθ).sub measurable_const)).sub
        (sh.hξ_meas.comp measurable_snd)
    measurable_gradAdj sp.hdΦ_meas ha hθ
  have hmeas_Wu : ∀ n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => WuAt n q.1 q.2) := fun n =>
    have hKinv : ∀ i j, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => (matOfGradAdj Φ (zpAt n q.1))⁻¹ i j) :=
      measurable_matrix_inv
        (fun i j => measurable_matOfGradAdj sp.hdΦ_meas ((hmeas_zp n).comp measurable_fst) i j)
    have hfd : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)) :=
      (isBoundedBilinearMap_apply.continuous.measurable.comp
        ((sp.hdΦ_meas.comp ((hmeas_shd n).comp measurable_fst)).prodMk (hmeas_gN n)))
    (((measurable_matVec hKinv hfd).const_smul η).neg).sub
      ((sh.hξ_meas.comp measurable_snd).const_smul η)
  -- Helper unpacking all geometric consequences of `good n p` for `n ≤ K`.
  have hgood_geom : ∀ (n : ℕ) (hn : n ≤ K) (p : Fin n → Ω₀), good n p →
      let θ := (traj n p).1
      let m := (traj n p).2
      let θt := shd n p
      let zp := zpAt n p
      let δ := θt - zp
      let r := Φ θt - y
      ‖m‖ ≤ G ∧ ‖r‖ ≤ Rr ∧ ‖δ‖ ≤ Rδ ∧ ‖zp - z ((n : ℝ) * η ^ 2)‖ ≤ Rz ∧
      (∃ t ∈ Set.Icc 0 T, ‖θ - z t‖ < ρ) ∧
      (∃ t ∈ Set.Icc 0 T, ‖θt - z t‖ < ρ) ∧
      DifferentiableAt ℝ Φ θ ∧ DifferentiableAt ℝ Φ θt ∧ DifferentiableAt ℝ Φ zp ∧
      matOfGradAdj Φ zp = ntkMatrix Φ zp ∧
      O39.IsSPDMat (ntkMatrix Φ zp) ∧
      ‖θ - θt‖ ≤ cm * η ∧ ‖Φ θ - y‖ ≤ 1 ∧ ‖δ‖ ≤ 1 ∧
      M₂ * ‖δ‖ ≤ Real.sqrt κ / 2 ∧
      ‖uAt n p‖ ≤ κ⁻¹ * ‖r‖ ∧ ‖uAt n p‖ ≤ Cu * s ∧ ‖uAt n p‖ ≤ 1 ∧
      ‖δ‖ ≤ cu * ‖uAt n p‖ := by
    intro n hn p hp
    have hspec : ‖(traj n p).2‖ ≤ G ∧ ‖Φ (shd n p) - y‖ ≤ Rr ∧
        ‖shd n p - zpAt n p‖ ≤ Rδ ∧ ‖zpAt n p - z ((n : ℝ) * η ^ 2)‖ ≤ Rz := by
      cases n with
      | zero => simpa [good, st, o37TrackState, shd, zpAt, traj, momTraj, norm_zero] using hp
      | succ m => exact hp.2.1
    rcases hspec with ⟨hm, hr, hδ, hz⟩
    have hnt : (n : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sq_nonneg η)).trans hKη⟩
    have hsh : ‖(traj n p).1 - shd n p‖ ≤ cm * η := by
      have := norm_sub_shadowParam_le (θ := (traj n p).1) hη0.le hβ0 hβ1 hm
      simpa [hdef_cm, mul_div_right_comm, mul_assoc, mul_left_comm, mul_comm] using this
    have hθt_tube : ∃ t ∈ Set.Icc 0 T, ‖shd n p - z t‖ < ρ := by
      refine ⟨(n : ℝ) * η ^ 2, hnt, ?_⟩
      have htri : ‖shd n p - z ((n : ℝ) * η ^ 2)‖ ≤ ‖shd n p - zpAt n p‖ + ‖zpAt n p - z ((n : ℝ) * η ^ 2)‖ := by
        rw [show shd n p - z ((n : ℝ) * η ^ 2) = (shd n p - zpAt n p) + (zpAt n p - z ((n : ℝ) * η ^ 2)) by abel]
        exact norm_add_le _ _
      have hle : Rδ + Rz ≤ δ₀ * Dsum := by
        have h1 : Rδ + Rz ≤ (Cδ + Cz) * δ₀ := by
          rw [show Rδ + Rz = (Cδ + Cz) * s from by dsimp [Rδ, Rz]; exact (add_mul Cδ Cz s).symm]
          exact mul_le_mul_of_nonneg_left hs_le (add_nonneg hCδ_pos.le hCz_pos.le)
        have h2 : 0 ≤ (cm + G + 1) * δ₀ :=
          mul_nonneg (add_nonneg (add_nonneg hcm_nn hG_pos.le) zero_le_one) hδ₀_pos.le
        exact (h1.trans (le_add_of_nonneg_right h2)).trans_eq (by rw [hdef_Dsum]; rw [← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl)
      exact (htri.trans (add_le_add hδ hz)).trans_lt (hle.trans_lt hδ0_ρ)
    have hθ_tube : ∃ t ∈ Set.Icc 0 T, ‖(traj n p).1 - z t‖ < ρ := by
      refine ⟨(n : ℝ) * η ^ 2, hnt, ?_⟩
      have htri : ‖(traj n p).1 - z ((n : ℝ) * η ^ 2)‖ ≤
          ‖(traj n p).1 - shd n p‖ + ‖shd n p - zpAt n p‖ + ‖zpAt n p - z ((n : ℝ) * η ^ 2)‖ := by
        rw [show (traj n p).1 - z ((n : ℝ) * η ^ 2) =
          ((traj n p).1 - shd n p) + (shd n p - zpAt n p) + (zpAt n p - z ((n : ℝ) * η ^ 2)) by abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hle : cm * η + Rδ + Rz ≤ δ₀ * Dsum := by
        have h1 : cm * η ≤ cm * δ₀ := mul_le_mul_of_nonneg_left hη_le_δ0 hcm_nn
        have h2 : Rδ + Rz ≤ (Cδ + Cz) * δ₀ := by
          rw [show Rδ + Rz = (Cδ + Cz) * s from by dsimp [Rδ, Rz]; exact (add_mul Cδ Cz s).symm]
          exact mul_le_mul_of_nonneg_left hs_le (add_nonneg hCδ_pos.le hCz_pos.le)
        have h3 : 0 ≤ (G + 1) * δ₀ := mul_nonneg (add_nonneg hG_pos.le zero_le_one) hδ₀_pos.le
        calc cm * η + Rδ + Rz = cm * η + (Rδ + Rz) := add_assoc _ _ _
          _ ≤ cm * δ₀ + (Cδ + Cz) * δ₀ := add_le_add h1 h2
          _ ≤ cm * δ₀ + (Cδ + Cz) * δ₀ + (G + 1) * δ₀ := le_add_of_nonneg_right h3
          _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
      exact (htri.trans (add_le_add (add_le_add hsh hδ) hz)).trans_lt (hle.trans_lt hδ0_ρ)
    have hzp_tube := sp.hprojP_inTube _ hθt_tube
    have hd_θ := (sp.hΦ_C2 _ hθ_tube).differentiableAt (by norm_num)
    have hd_θt := (sp.hΦ_C2 _ hθt_tube).differentiableAt (by norm_num)
    have hd_zp := (sp.hΦ_C2 _ hzp_tube).differentiableAt (by norm_num)
    have hmat_eq := matOfGradAdj_eq_ntkMatrix hd_zp
    have hK_spd := ntkMatrix_spd_of_surjective hd_zp (sp.hΦ_surj _ hzp_tube (sp.hprojP_fiber _ hθt_tube))
    have hδ_1 : ‖shd n p - zpAt n p‖ ≤ 1 := by
      have hR : Rδ ≤ (Cδ + (1 + LprojP₁) * G + 1) * δ₀ := by
        have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
        have t2 : 0 ≤ ((1 + LprojP₁) * G + 1) * δ₀ :=
          mul_nonneg (add_nonneg (mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le) zero_le_one) hδ₀_pos.le
        exact (t1.trans (le_add_of_nonneg_right t2)).trans_eq (by rw [← add_mul, add_assoc])
      exact (hδ.trans hR).trans hδ0_d1
    have hδ_sm : M₂ * ‖shd n p - zpAt n p‖ ≤ Real.sqrt κ / 2 := by
      have h1 : ‖shd n p - zpAt n p‖ ≤ (Cδ + (1 + LprojP₁) * G + 1) * δ₀ := by
        have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
        have t2 : 0 ≤ ((1 + LprojP₁) * G + 1) * δ₀ :=
          mul_nonneg (add_nonneg (mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le) zero_le_one) hδ₀_pos.le
        exact hδ.trans ((t1.trans (le_add_of_nonneg_right t2)).trans_eq (by rw [← add_mul, add_assoc]))
      exact (mul_le_mul_of_nonneg_left h1 sp.hM₂).trans (by simpa only [mul_assoc] using hδ0_small)
    have hdb := delta_vs_res_bounds sp hθt_tube hδ_sm
    have hrθ_1 : ‖Φ (traj n p).1 - y‖ ≤ 1 := by
      have hdiff : ‖(Φ (traj n p).1 - y) - (Φ (shd n p) - y)‖ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
        have heq : (Φ (traj n p).1 - y) - (Φ (shd n p) - y) =
            fderiv ℝ Φ (shd n p) ((traj n p).1 - shd n p) +
            (Φ (traj n p).1 - Φ (shd n p) - fderiv ℝ Φ (shd n p) ((traj n p).1 - shd n p)) := by abel
        rw [heq]
        calc _ ≤ M₁ * ‖(traj n p).1 - shd n p‖ + M₂ * ‖(traj n p).1 - shd n p‖ ^ 2 :=
              (norm_add_le _ _).trans (add_le_add
                ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (sp.hΦ_d1 _ hθt_tube) (norm_nonneg _)))
                (sp.hΦ_tay2 _ _ hθ_tube hθt_tube))
          _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hsh sp.hM₁)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsh 2) sp.hM₂)
          _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
              have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη_1 hη0.le
              have hm2 := mul_le_mul_of_nonneg_left hη2 (mul_nonneg sp.hM₂ (sq_nonneg cm))
              have hrew1 : M₁ * (cm * η) + M₂ * (cm * η) ^ 2 = M₁ * cm * η + M₂ * cm ^ 2 * η ^ 2 := by ring
              have hrew2 : (M₁ * cm + M₂ * cm ^ 2) * η = M₁ * cm * η + M₂ * cm ^ 2 * η := by ring
              linarith only [hm2, hrew1, hrew2]
      have htri : ‖Φ (traj n p).1 - y‖ ≤ ‖Φ (shd n p) - y‖ + ‖(Φ (traj n p).1 - y) - (Φ (shd n p) - y)‖ := by
        have := norm_add_le (Φ (shd n p) - y) ((Φ (traj n p).1 - y) - (Φ (shd n p) - y)); simpa using this
      have hsum : Mf * Rδ + (M₁ * cm + M₂ * cm ^ 2) * η ≤ (Mf * Cδ + M₁ * cm + M₂ * cm ^ 2) * δ₀ := by
        dsimp [Rδ]
        have h1 : Mf * (Cδ * s) ≤ Mf * Cδ * δ₀ := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hs_le (mul_nonneg hMf_pos.le hCδ_pos.le)
        have h2 : (M₁ * cm + M₂ * cm ^ 2) * η ≤ (M₁ * cm + M₂ * cm ^ 2) * δ₀ :=
          mul_le_mul_of_nonneg_left hη_le_δ0 (by positivity [sp.hM₁, sp.hM₂, hcm_nn])
        linarith only [h1, h2]
      have hMr : Mf * ‖shd n p - zpAt n p‖ ≤ Mf * Rδ := mul_le_mul_of_nonneg_left hδ hMf_pos.le
      have hdb_r : ‖Φ (shd n p) - y‖ ≤ Mf * ‖shd n p - zpAt n p‖ := by rw [hdef_Mf]; exact hdb.2.1
      exact (htri.trans (add_le_add (hdb_r.trans hMr) hdiff)).trans (hsum.trans hδ0_rθ)
    have hu_r : ‖uAt n p‖ ≤ κ⁻¹ * ‖Φ (shd n p) - y‖ := by
      change ‖matVec (matOfGradAdj Φ (projP (shd n p)))⁻¹ (Φ (shd n p) - y)‖ ≤ _
      rw [hmat_eq]; exact hdb.2.2.1
    have hu_Cu : ‖uAt n p‖ ≤ Cu * s :=
      hu_r.trans (by
        have h := mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr sp.hκ.le)
        simpa only [hdef_Cu, Rr, mul_assoc] using h)
    have hu_1 : ‖uAt n p‖ ≤ 1 := hu_Cu.trans ((mul_le_mul_of_nonneg_left hs_le hCu_pos.le).trans hδ0_u)
    have hδ_u : ‖shd n p - zpAt n p‖ ≤ cu * ‖uAt n p‖ := by
      have hKu : matVec (ntkMatrix Φ (zpAt n p)) (uAt n p) = Φ (shd n p) - y := by
        rw [show uAt n p = matVec (ntkMatrix Φ (zpAt n p))⁻¹ (Φ (shd n p) - y) from by
            change matVec (matOfGradAdj Φ (projP (shd n p)))⁻¹ _ = _
            rw [hmat_eq],
          ← matVec_mul, Matrix.mul_nonsing_inv _ (inv_spd_isUnit hK_spd), matVec_one]
      have hKu_le := norm_matVec_spd_le hK_spd (sq_nonneg M₁)
        (ntkMatrix_quad_le hd_zp (sp.hΦ_d1 _ hzp_tube)) (uAt n p)
      rw [hKu] at hKu_le
      exact hdb.1.trans (by
        have h := mul_le_mul_of_nonneg_left hKu_le (show 0 ≤ 2 / Real.sqrt κ by positivity [sp.hκ])
        simpa only [hdef_cu, mul_assoc] using h)
    exact ⟨hm, hr, hδ, hz, hθ_tube, hθt_tube, hd_θ, hd_θt, hd_zp, hmat_eq, hK_spd,
      hsh, hrθ_1, hδ_1, hδ_sm, hu_r, hu_Cu, hu_1, hδ_u⟩
  -- Helper: bound on `g`, `gNoise`, `Wu` under `good n p`.
  have hgood_noise : ∀ (n : ℕ) (hn : n ≤ K) (p : Fin n → Ω₀) (ω₀ : Ω₀), good n p →
      let g := gradAdj Φ (matVec (sh.B ω₀) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1
      let g0 := horizField Φ (matVec (sh.B ω₀) (Φ (traj n p).1 - y) - sh.ξ ω₀) (zpAt n p)
      g = horizField Φ (Φ (traj n p).1 - y) (traj n p).1 + gNoiseAt n p ω₀ ∧
      gNoiseAt n p ω₀ = horizField Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1 ∧
      ‖g‖ ≤ G ∧ ‖g0‖ ≤ G0 ∧ g0 ∈ (vertSpace Φ (zpAt n p))ᗮ ∧
      ‖g - g0‖ ≤ Cg1 * (‖shd n p - zpAt n p‖ + η) ∧
      ‖WuAt n p ω₀‖ ≤ CWu * η * (‖shd n p - zpAt n p‖ + η) ∧
      ‖fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)‖ ≤ CWr ∧
      ‖fderiv ℝ projP (shd n p) (gNoiseAt n p ω₀)‖ ≤ CMz * (‖shd n p - zpAt n p‖ + η) ∧
      ‖-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))‖ ≤
        (Cξ + 1) * η := by
    intro n hn p ω₀ hp g g0
    have hg := hgood_geom n hn p hp
    rcases hg with ⟨_, _, hδ_le, _, hθ_t, hθt_t, hd_θ, hd_θt, hd_zp, hmat_eq, hK_spd,
      hsh, hrθ_1, hδ_1, hδ_sm, _, _, _, _⟩
    have hzp_t := sp.hprojP_inTube _ hθt_t
    set rθ := Φ (traj n p).1 - y
    have hgeq : g = horizField Φ (matVec (sh.B ω₀) rθ - sh.ξ ω₀) (traj n p).1 :=
      gradAdj_eq_horizField hd_θ _
    have hgNeq : gNoiseAt n p ω₀ = horizField Φ (matVec (sh.B ω₀ - 1) rθ - sh.ξ ω₀) (traj n p).1 :=
      gradAdj_eq_horizField hd_θ _
    have hsplit : g = horizField Φ rθ (traj n p).1 + gNoiseAt n p ω₀ := by
      rw [hgeq, hgNeq, ← horizField_add hd_θ]; congr 1; rw [matVec_sub, matVec_one]; abel
    have ha_le : ‖matVec (sh.B ω₀) rθ - sh.ξ ω₀‖ ≤ CB + Cξ := by
      calc ‖matVec (sh.B ω₀) rθ - sh.ξ ω₀‖
          ≤ frobNorm (sh.B ω₀) * ‖rθ‖ + ‖sh.ξ ω₀‖ := by
            rw [sub_eq_add_neg]; exact (norm_add_le _ _).trans
              (add_le_add (norm_matVec_le_frobNorm_mul _ _) (by rw [norm_neg]))
        _ ≤ CB * 1 + Cξ := add_le_add (mul_le_mul (sh.hB_bound ω₀) hrθ_1 (norm_nonneg _) sh.hCB_nn) (sh.hξ_bound ω₀)
        _ = CB + Cξ := by ring
    have hg_le : ‖g‖ ≤ G := by
      rw [hgeq]
      have := (norm_horizField_le hd_θ (sp.hΦ_d1 _ hθ_t) _).trans
        (mul_le_mul_of_nonneg_left ha_le sp.hM₁)
      rw [hdef_G]; exact this.trans (le_add_of_nonneg_right zero_le_one)
    have hg0_le : ‖g0‖ ≤ G0 := by
      have := (norm_horizField_le hd_zp (sp.hΦ_d1 _ hzp_t) _).trans
        (mul_le_mul_of_nonneg_left ha_le sp.hM₁)
      rw [hdef_G0, hdef_G]; exact this.trans (le_add_of_nonneg_right zero_le_one)
    have hg0_orth : g0 ∈ (vertSpace Φ (zpAt n p))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv
      rw [real_inner_comm, inner_horizField_eq_inner_fderiv _ hd_zp v,
        show fderiv ℝ Φ (zpAt n p) v = 0 from hv, inner_zero_right]
    have hg_diff : ‖g - g0‖ ≤ Cg1 * (‖shd n p - zpAt n p‖ + η) := by
      rw [hgeq]
      have hθzp : ‖(traj n p).1 - zpAt n p‖ ≤ ‖shd n p - zpAt n p‖ + cm * η := by
        rw [show (traj n p).1 - zpAt n p = ((traj n p).1 - shd n p) + (shd n p - zpAt n p) by abel]
        exact (norm_add_le _ _).trans (by linarith only [hsh])
      calc _ ≤ M₂ * ‖matVec (sh.B ω₀) rθ - sh.ξ ω₀‖ * ‖(traj n p).1 - zpAt n p‖ :=
            sp.hX_lip _ _ _ hθ_t hzp_t
        _ ≤ M₂ * (CB + Cξ) * ((1 + cm) * (‖shd n p - zpAt n p‖ + η)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha_le sp.hM₂)
              (by
                have h1 : 0 ≤ cm * ‖shd n p - zpAt n p‖ := mul_nonneg hcm_nn (norm_nonneg _)
                linarith only [hθzp, h1, hη0])
              (norm_nonneg _) (mul_nonneg sp.hM₂ (add_nonneg sh.hCB_nn sh.hCξ_nn))
        _ = Cg1 * (‖shd n p - zpAt n p‖ + η) := by rw [hdef_Cg1]; ring
    have hstep_t : shadowParam (momStep Φ y sh.B sh.ξ η β (traj n p) ω₀).1
        (momStep Φ y sh.B sh.ξ η β (traj n p) ω₀).2 η β = shd n p - η • g :=
      shadowParam_step _ _ _ η β hβ1.ne
    have hθt'_tube : ∃ t ∈ Set.Icc 0 T, ‖(shd n p - η • g) - z t‖ < ρ := by
      refine ⟨(n : ℝ) * η ^ 2, ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sq_nonneg η)).trans hKη⟩, ?_⟩
      have hz_le : ‖zpAt n p - z ((n : ℝ) * η ^ 2)‖ ≤ Rz := by
        cases n with
        | zero => simpa [good, st, o37TrackState, shd, zpAt, traj, momTraj] using hp.2.2.2
        | succ _ => exact hp.2.1.2.2.2
      have htri : ‖(shd n p - η • g) - z ((n : ℝ) * η ^ 2)‖ ≤
          ‖shd n p - zpAt n p‖ + ‖zpAt n p - z ((n : ℝ) * η ^ 2)‖ + η * ‖g‖ := by
        rw [show (shd n p - η • g) - z ((n : ℝ) * η ^ 2) =
          (shd n p - zpAt n p) + (zpAt n p - z ((n : ℝ) * η ^ 2)) + -(η • g) by abel]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
          (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
      have hle : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
        have h1 : Rδ + Rz ≤ (Cδ + Cz) * δ₀ := by
          rw [show Rδ + Rz = (Cδ + Cz) * s from by dsimp [Rδ, Rz]; exact (add_mul Cδ Cz s).symm]
          exact mul_le_mul_of_nonneg_left hs_le (add_nonneg hCδ_pos.le hCz_pos.le)
        have h2 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
        have h3 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
        calc Rδ + Rz + η * G
            ≤ (Cδ + Cz) * δ₀ + G * δ₀ := add_le_add h1 h2
          _ ≤ (Cδ + Cz) * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right h3
          _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
      have hηg : η * ‖g‖ ≤ η * G := mul_le_mul_of_nonneg_left hg_le hη0.le
      exact (htri.trans (add_le_add (add_le_add hδ_le hz_le) hηg)).trans_lt (hle.trans_lt hδ0_ρ)
    have hWu_le : ‖WuAt n p ω₀‖ ≤ CWu * η * (‖shd n p - zpAt n p‖ + η) := by
      have hu := step_decomp_u_local sp hη0.le hη_1 hcm_nn sh.hCB_nn sh.hCξ_nn hg_le hg0_le hCg1_nn
        (sh.hB_bound ω₀) (sh.hξ_bound ω₀) hθ_t hθt_t hθt'_tube rfl hsh hgeq hg0_orth hg_diff hδ_1 hδ_sm
      have heq_W : WuAt n p ω₀ =
          -(η • matVec (ntkMatrix Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p)
            (horizField Φ (matVec (sh.B ω₀ - 1) rθ - sh.ξ ω₀) (traj n p).1))) - η • sh.ξ ω₀ := by
        simp [WuAt, hmat_eq, hgNeq]
      rw [heq_W, hdef_CWu, hdef_Mf]; exact hu.1
    have hB1 : frobNorm (sh.B ω₀ - 1) ≤ CB + Real.sqrt N := by
      have h1f : frobNorm (1 : Matrix (Fin N) (Fin N) ℝ) = Real.sqrt N := by
        unfold frobNorm frobNormSq; simp [Matrix.one_apply]
      exact (frobNorm_sub_le _ _).trans (by rw [h1f]; linarith only [sh.hB_bound ω₀])
    have hWr_le : ‖fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)‖ ≤ CWr := by
      rw [hgNeq]
      have han : ‖matVec (sh.B ω₀ - 1) rθ - sh.ξ ω₀‖ ≤ CB + Real.sqrt N + Cξ := by
        calc _ ≤ ‖matVec (sh.B ω₀ - 1) rθ‖ + ‖sh.ξ ω₀‖ := norm_sub_le _ _
          _ ≤ frobNorm (sh.B ω₀ - 1) * ‖rθ‖ + ‖sh.ξ ω₀‖ :=
              add_le_add (norm_matVec_le_frobNorm_mul _ _) le_rfl
          _ ≤ (CB + Real.sqrt N) * 1 + Cξ :=
              add_le_add (mul_le_mul hB1 hrθ_1 (norm_nonneg _) (by positivity [sh.hCB_nn])) (sh.hξ_bound ω₀)
          _ = _ := by ring
      calc _ ≤ M₁ * (M₁ * (CB + Real.sqrt N + Cξ)) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (sp.hΦ_d1 _ hθt_t)
                ((norm_horizField_le hd_θ (sp.hΦ_d1 _ hθ_t) _).trans
                  (mul_le_mul_of_nonneg_left han sp.hM₁))
                (norm_nonneg _) sp.hM₁)
        _ = CWr := by rw [hdef_CWr]; ring
    have hMz_le : ‖fderiv ℝ projP (shd n p) (gNoiseAt n p ω₀)‖ ≤ CMz * (‖shd n p - zpAt n p‖ + η) := by
      rw [hgNeq, hdef_CMz, hdef_Mf]
      exact norm_projP_gNoise_le sp hη0.le hη_1 hcm_nn sh.hCB_nn sh.hCξ_nn
        (sh.hB_bound ω₀) (sh.hξ_bound ω₀) hθ_t hθt_t hsh hδ_sm
    have hKW_le : ‖-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))‖ ≤
        (Cξ + 1) * η := by
      have hid : -(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))) =
          WuAt n p ω₀ + η • sh.ξ ω₀ := by dsimp [WuAt]; abel
      rw [hid]
      have hWu1 : CWu * (‖shd n p - zpAt n p‖ + η) ≤ 1 := by
        have hsum : ‖shd n p - zpAt n p‖ + η ≤ (Cδ + 1) * δ₀ := by
          linarith only [hδ_le, hRδ_le_δ0, hη_le_δ0]
        exact (mul_le_mul_of_nonneg_left hsum hCWu_nn).trans (by simpa only [mul_assoc] using hδ0_Wu)
      calc _ ≤ ‖WuAt n p ω₀‖ + η * ‖sh.ξ ω₀‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (by rw [norm_smul, Real.norm_of_nonneg hη0.le]))
        _ ≤ CWu * η * (‖shd n p - zpAt n p‖ + η) + η * Cξ :=
            add_le_add hWu_le (mul_le_mul_of_nonneg_left (sh.hξ_bound ω₀) hη0.le)
        _ ≤ 1 * η + η * Cξ := by
            have h := mul_le_mul_of_nonneg_right hWu1 hη0.le
            have hrew : CWu * η * (‖shd n p - zpAt n p‖ + η) = CWu * (‖shd n p - zpAt n p‖ + η) * η := by ring
            linarith only [h, hrew]
        _ = (Cξ + 1) * η := by ring
    exact ⟨hsplit, hgNeq, hg_le, hg0_le, hg0_orth, hg_diff, hWu_le, hWr_le, hMz_le, hKW_le⟩
  -- =========================================================================
  -- Bad Event 1: Energy supermartingale (`Pr(B_E) ≤ η / 6`).
  -- =========================================================================
  let dE : ∀ n, (Fin n → Ω₀) → Ω₀ → ℝ := fun n p ω₀ =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _)
      (2 * inner ℝ (uAt n p)
        (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))))) 0
  let αEf : ∀ n, (Fin n → Ω₀) → ℝ := fun n p =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _) (αE * η * ‖uAt n p‖) 0
  have hdE_meas : ∀ n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => dE n q.1 q.2) := fun n => by
    dsimp only [dE]
    have hKinv : ∀ i j, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => (matOfGradAdj Φ (zpAt n q.1))⁻¹ i j) :=
      measurable_matrix_inv
        (fun i j => measurable_matOfGradAdj sp.hdΦ_meas ((hmeas_zp n).comp measurable_fst) i j)
    have hfd : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        ((sp.hdΦ_meas.comp ((hmeas_shd n).comp measurable_fst)).prodMk (hmeas_gN n))
    have hvec : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        -(η • matVec (matOfGradAdj Φ (zpAt n q.1))⁻¹ (fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)))) :=
      ((measurable_matVec hKinv hfd).const_smul η).neg
    have hval : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        2 * inner ℝ (uAt n q.1)
          (-(η • matVec (matOfGradAdj Φ (zpAt n q.1))⁻¹ (fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2))))) :=
      measurable_const.mul (continuous_inner.measurable.comp (((hmeas_u n).comp measurable_fst).prodMk hvec))
    exact Measurable.ite (((hmeas_good n).preimage measurable_fst).inter (MeasurableSet.const (n < K))) hval measurable_const
  have hαE_meas : ∀ n, Measurable (αEf n) := fun n =>
    Measurable.ite ((hmeas_good n).inter (MeasurableSet.const _))
      (measurable_const.mul (hmeas_u n).norm) measurable_const
  have hαE_nn : ∀ n p, 0 ≤ αEf n p := fun n p => by
    dsimp [αEf]; split_ifs <;> positivity [hαE_pos]
  have hdE_bd : ∀ n p ω₀, |dE n p ω₀| ≤ αEf n p := fun n p ω₀ => by
    dsimp [dE, αEf]; split_ifs with h
    · have hKW := (hgood_noise n h.2.le p ω₀ h.1).2.2.2.2.2.2.2.2.2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |inner ℝ (uAt n p) _|
          ≤ 2 * (‖uAt n p‖ * ((Cξ + 1) * η)) :=
            mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left hKW (norm_nonneg _))) (by norm_num)
        _ = αE * η * ‖uAt n p‖ := by rw [hdef_αE]; ring
    · simp
  have hdE_mean : ∀ n p, ∫ ω₀, dE n p ω₀ ∂ν = 0 := fun n p => by
    dsimp [dE]; split_ifs with h
    · have hg := hgood_geom n h.2.le p h.1
      let L : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ :=
        { toFun := fun v => 2 * inner ℝ (uAt n p) (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) v)))
          map_add' := fun v₁ v₂ => by rw [map_add, matVec_map_add, smul_add, neg_add, inner_add_right, mul_add]
          map_smul' := fun c v => by
            simp only [map_smul, matVec_map_smul, smul_comm η c, inner_neg_right, inner_smul_right,
              RingHom.id_apply, smul_eq_mul]; ring }
      have heq : (fun ω₀ => 2 * inner ℝ (uAt n p)
          (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))))) =
          (fun ω₀ => L (horizField Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1)) := by
        funext ω₀; simp [L, gNoiseAt, gradAdj_eq_horizField hg.2.2.2.2.2.2.1]
      rw [heq]; exact integral_horizField_noise_eq_zero sh hg.2.2.2.2.2.2.1 _ L
    · simp
  let lamE : ℝ := AE / η
  let BE : Set (Fin K → Ω₀) := {ω | ∃ k : Fin (K + 1),
    lamE ≤ lamE * TheoryLab.Support.martingaleSum dE k.1 (TheoryLab.Support.pref k.1 (by omega) ω) -
      (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf k.1 (TheoryLab.Support.pref k.1 (by omega) ω)}
  have hBE_le : (MeasureTheory.Measure.pi fun _ : Fin K => ν) BE ≤ ENNReal.ofReal (η / 6) := by
    have hE := measure_exists_fin_le (MeasureTheory.Measure.pi fun _ : Fin K => ν)
      (fun k : Fin (K + 1) => {ω |
        lamE ≤ lamE * TheoryLab.Support.martingaleSum dE k.1 (TheoryLab.Support.pref k.1 (by omega) ω) -
          (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf k.1 (TheoryLab.Support.pref k.1 (by omega) ω)})
      (δ := η / (6 * ((K : ℝ) + 1))) (by positivity) fun k => by
        have hmp := TheoryLab.Support.measurePreserving_pref ν (K := K) (n := k.1) (by omega)
        have hms : MeasurableSet {p : Fin k.1 → Ω₀ |
            lamE ≤ lamE * TheoryLab.Support.martingaleSum dE k.1 p -
              (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf k.1 p} :=
          measurableSet_le measurable_const
            ((measurable_const.mul (TheoryLab.Support.measurable_martingaleSum dE hdE_meas k.1)).sub
              (measurable_const.mul (TheoryLab.Support.measurable_predictVarSum αEf hαE_meas k.1)))
        dsimp only
        rw [show ({ω : Fin K → Ω₀ |
            lamE ≤ lamE * TheoryLab.Support.martingaleSum dE k.1 (TheoryLab.Support.pref k.1 (by omega) ω) -
              (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf k.1 (TheoryLab.Support.pref k.1 (by omega) ω)}) =
            TheoryLab.Support.pref k.1 (by omega) ⁻¹' {p : Fin k.1 → Ω₀ |
              lamE ≤ lamE * TheoryLab.Support.martingaleSum dE k.1 p -
                (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf k.1 p} from rfl]
        rw [hmp.measure_preimage hms.nullMeasurableSet]
        refine (TheoryLab.Support.product_self_norm_energy_bound ν dE αEf hdE_meas hαE_meas hαE_nn
          hdE_bd hdE_mean k.1 lamE lamE).trans (ENNReal.ofReal_le_ofReal ?_)
        have hexp := exp_neg_div_eta_le hAE_pos sp.hT hη0 hη_1 hη_AE
        have hKη2 : ((K : ℝ) + 1) * η ^ 2 ≤ T + 2 := by
          have hη2 : η ^ 2 ≤ 1 := by simpa only [sq, mul_one] using mul_le_mul hη_1 hη_1 hη0.le zero_le_one
          linarith only [hKη, hη2]
        refine hexp.trans ?_
        rw [show η / (6 * (T + 2)) * η ^ 2 = η ^ 3 / (6 * (T + 2)) by ring,
          show η / (6 * ((K : ℝ) + 1)) = η / (6 * ((K : ℝ) + 1)) from rfl,
          div_le_div_iff₀ (by positivity [sp.hT]) (by positivity)]
        have h1 : η ^ 3 * (6 * ((K : ℝ) + 1)) = η * (6 * (((K : ℝ) + 1) * η ^ 2)) := by ring
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKη2 (by norm_num : (0 : ℝ) ≤ 6)) hη0.le
        linarith only [h1, h2]
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    have hK1 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hK1]; field_simp; rfl
  -- =========================================================================
  -- Bad Event 2: Fast-residual Azuma–Hoeffding (`Pr(BR) ≤ η / 6`).
  -- =========================================================================
  let dR : ℕ → Fin N → ∀ n, (Fin n → Ω₀) → Ω₀ → ℝ := fun k i n p ω₀ =>
    @ite _ (good n p ∧ n < k ∧ k ≤ K) (Classical.propDecidable _)
      ((matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) i) 0
  have hdR_meas : ∀ k i n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => dR k i n q.1 q.2) := fun k i n => by
    dsimp only [dR]
    have hfd : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)) :=
      isBoundedBilinearMap_apply.continuous.measurable.comp
        ((sp.hdΦ_meas.comp ((hmeas_shd n).comp measurable_fst)).prodMk (hmeas_gN n))
    have hv : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)))) :=
      measurable_matVec (fun _ _ => measurable_const) (hfd.const_smul η).neg
    have hval : Measurable (fun q : (Fin n → Ω₀) × Ω₀ =>
        (matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n q.1) (gNoiseAt n q.1 q.2)))) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hv
    exact Measurable.ite (((hmeas_good n).preimage measurable_fst).inter (MeasurableSet.const (n < k ∧ k ≤ K)))
      hval measurable_const
  let cR : ℕ → ℕ → ℝ := fun k n => if n < k ∧ k ≤ K then (1 - η * κ) ^ (k - 1 - n) * (η * CWr) else 0
  have hcR_nn : ∀ k n, 0 ≤ cR k n := fun k n => by
    dsimp [cR]; split_ifs
    · exact mul_nonneg (pow_nonneg (by linarith only [hηκ_le1]) _) (mul_nonneg hη0.le hCWr_nn)
    · rfl
  have hdR_bd : ∀ k i n p ω₀, |dR k i n p ω₀| ≤ cR k n := fun k i n p ω₀ => by
    dsimp [dR, cR]; split_ifs with h1 h2
    · have hWr := (hgood_noise n (by omega) p ω₀ h1.1).2.2.2.2.2.2.2.1
      have hcon := norm_matVec_detTrans_le sp.hκ hη0.le hη_M1
        (fun m hm => hKstar_spd m (by omega)) (fun m hm => hKstar_lo m (by omega))
        (fun m hm => hKstar_hi m (by omega)) (n + 1)
        (-(η • fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))) k h1.2.2 (by omega)
      have hcoord := PiLp.norm_apply_le
        (matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) i
      rw [Real.norm_eq_abs] at hcoord
      have harg : ‖-(η • fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀))‖ ≤ η * CWr := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]
        exact mul_le_mul_of_nonneg_left hWr hη0.le
      refine hcoord.trans (hcon.trans ?_)
      rw [show k - (n + 1) = k - 1 - n by omega]
      exact mul_le_mul_of_nonneg_left harg (pow_nonneg (by linarith only [hηκ_le1]) _)
    · exact absurd h1.2 h2
    · rw [abs_zero]; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hηκ_le1) _) (mul_nonneg hη0.le hCWr_nn)
    · simp
  have hdR_mean : ∀ k i n p, ∫ ω₀, dR k i n p ω₀ ∂ν = 0 := fun k i n p => by
    dsimp [dR]; split_ifs with h
    · have hg := hgood_geom n (by omega) p h.1
      let L : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ :=
        { toFun := fun v => (matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n p) v))) i
          map_add' := fun v₁ v₂ => by rw [map_add, smul_add, neg_add, matVec_map_add, PiLp.add_apply]
          map_smul' := fun c v => by rw [map_smul, smul_comm η c, ← smul_neg, matVec_map_smul, PiLp.smul_apply]; simp only [RingHom.id_apply, smul_eq_mul] }
      rw [show (∫ ω₀, (matVec (detTrans Kstar η (n + 1) k) (-(η • fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))).ofLp i ∂ν) =
          ∫ ω₀, L (horizField Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1) ∂ν from
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => by
          simp only [L, gNoiseAt, gradAdj_eq_horizField hg.2.2.2.2.2.2.1, LinearMap.coe_mk, AddHom.coe_mk])]
      exact integral_horizField_noise_eq_zero sh hg.2.2.2.2.2.2.1 _ L
    · simp
  let tR : ℝ := Real.sqrt (2 * Vr * η * (Lcr + 3 * Real.log η⁻¹))
  let BR : Set (Fin K → Ω₀) := {ω | ∃ p : Fin (K + 1) × Fin N,
    tR ≤ |TheoryLab.Support.martingaleSum (dR p.1.1 p.2) p.1.1 (TheoryLab.Support.pref p.1.1 (by omega) ω)|}
  have hBR_le : (MeasureTheory.Measure.pi fun _ : Fin K => ν) BR ≤ ENNReal.ofReal (η / 6) := by
    let e := Fintype.equivFin (Fin (K + 1) × Fin N)
    have hcard : Fintype.card (Fin (K + 1) × Fin N) = (K + 1) * N := by simp
    have hth : 0 ≤ tR ∧
        2 * Real.exp (-(tR ^ 2 / (2 * (Vr * η)))) ≤ η / (6 * (N : ℝ) * ((K : ℝ) + 1)) ∧
        tR ≤ Real.sqrt (2 * Vr * (Lcr + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
      dsimp only [tR]; rw [hdef_Lcr]
      exact azuma_threshold_bound sp.hT hVr_pos hN_pos hη0 hη_q hK_le
    have hsub : BR ⊆ {ω | ∃ idx : Fin ((K + 1) * N),
        tR ≤ |TheoryLab.Support.martingaleSum (dR ((e.symm (idx.cast hcard.symm)).1.1) (e.symm (idx.cast hcard.symm)).2)
          ((e.symm (idx.cast hcard.symm)).1.1)
          (TheoryLab.Support.pref ((e.symm (idx.cast hcard.symm)).1.1) (by omega) ω)|} := by
      intro ω ⟨pq, hpq⟩
      refine ⟨(e pq).cast hcard, ?_⟩
      dsimp only
      have hsym : e.symm (((e pq).cast hcard).cast hcard.symm) = pq := e.symm_apply_apply pq
      exact (congrArg (fun q : Fin (K + 1) × Fin N =>
        tR ≤ |TheoryLab.Support.martingaleSum (dR q.1.1 q.2) q.1.1
          (TheoryLab.Support.pref q.1.1 (Nat.lt_succ_iff.mp q.1.2) ω)|) hsym).mpr hpq
    refine (MeasureTheory.measure_mono hsub).trans ?_
    have hU := measure_exists_fin_le (MeasureTheory.Measure.pi fun _ : Fin K => ν)
      (fun idx : Fin ((K + 1) * N) =>
        let pq := e.symm (idx.cast hcard.symm)
        {ω | tR ≤ |TheoryLab.Support.martingaleSum (dR pq.1.1 pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)|})
      (δ := η / (6 * (N : ℝ) * ((K : ℝ) + 1))) (by positivity) fun idx => by
        set pq := e.symm (idx.cast hcard.symm)
        have hmp := TheoryLab.Support.measurePreserving_pref ν (K := K) (n := pq.1.1) (by omega)
        have hms : MeasurableSet {p : Fin pq.1.1 → Ω₀ |
            tR ≤ |TheoryLab.Support.martingaleSum (dR pq.1.1 pq.2) pq.1.1 p|} :=
          measurableSet_le measurable_const
            (continuous_abs.measurable.comp (TheoryLab.Support.measurable_martingaleSum _ (hdR_meas pq.1.1 pq.2) pq.1.1))
        dsimp only
        rw [show ({ω : Fin K → Ω₀ |
            tR ≤ |TheoryLab.Support.martingaleSum (dR pq.1.1 pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)|}) =
            TheoryLab.Support.pref pq.1.1 (by omega) ⁻¹' {p : Fin pq.1.1 → Ω₀ |
              tR ≤ |TheoryLab.Support.martingaleSum (dR pq.1.1 pq.2) pq.1.1 p|} from rfl]
        rw [hmp.measure_preimage hms.nullMeasurableSet]
        have hsum : ∑ n ∈ Finset.range pq.1.1, (cR pq.1.1 n) ^ 2 ≤ Vr * η := by
          have heq : ∑ n ∈ Finset.range pq.1.1, (cR pq.1.1 n) ^ 2 =
              (η * CWr) ^ 2 * ∑ n ∈ Finset.range pq.1.1, ((1 - η * κ) ^ (pq.1.1 - 1 - n)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn => ?_
            have hlt : n < pq.1.1 := Finset.mem_range.mp hn
            have hle : pq.1.1 ≤ K := by omega
            simp only [cR, hlt, hle, and_self, ↓reduceIte]; ring
          rw [heq]
          have hgeom := TheoryLab.Support.geom_rev_sq_sum_le_inv hηκ_pos hηκ_le1 pq.1.1
          calc _ ≤ (η * CWr) ^ 2 * (η * κ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
            _ = (CWr ^ 2 / κ) * η := by field_simp
            _ ≤ Vr * η := by
                have h : CWr ^ 2 / κ ≤ Vr := by rw [hdef_Vr]; exact le_add_of_nonneg_right zero_le_one
                exact mul_le_mul_of_nonneg_right h hη0.le
        exact (TheoryLab.Support.product_azuma_hoeffding_bound ν (dR pq.1.1 pq.2) (cR pq.1.1)
          (hdR_meas pq.1.1 pq.2) (hcR_nn pq.1.1) (hdR_bd pq.1.1 pq.2) (hdR_mean pq.1.1 pq.2)
          pq.1.1 hth.1 (by positivity [hVr_pos]) hsum).trans (ENNReal.ofReal_le_ofReal hth.2.1)
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcast : (((K + 1) * N : ℕ) : ℝ) = ((K : ℝ) + 1) * (N : ℝ) := by push_cast; ring
    rw [hcast]; field_simp; rfl
  -- =========================================================================
  -- Bad Event 3: Slow-fiber self-normalized martingale (`Pr(BZ) ≤ η / 6`).
  -- =========================================================================
  let dZ : Fin P → ∀ n, (Fin n → Ω₀) → Ω₀ → ℝ := fun i n p ω₀ =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _)
      ((-(η • fderiv ℝ projP (shd n p) (gNoiseAt n p ω₀))) i) 0
  let αZf : ∀ n, (Fin n → Ω₀) → ℝ := fun n p =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _) (CMz * η * (cu * ‖uAt n p‖ + η)) 0
  have hdZ_meas : ∀ i n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => dZ i n q.1 q.2) := fun i n => by
    have hfd := isBoundedBilinearMap_apply.continuous.measurable.comp
      ((sp.hdprojP_meas.comp ((hmeas_shd n).comp measurable_fst)).prodMk (hmeas_gN n))
    exact Measurable.ite (((hmeas_good n).preimage measurable_fst).inter (MeasurableSet.const _))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hfd.const_smul η).neg) measurable_const
  have hαZ_meas : ∀ n, Measurable (αZf n) := fun n =>
    Measurable.ite ((hmeas_good n).inter (MeasurableSet.const _))
      (measurable_const.mul ((measurable_const.mul (hmeas_u n).norm).add measurable_const)) measurable_const
  have hαZ_nn : ∀ n p, 0 ≤ αZf n p := fun n p => by
    dsimp [αZf]; split_ifs <;> positivity [hCMz_nn, hcu_nn]
  have hdZ_bd : ∀ i n p ω₀, |dZ i n p ω₀| ≤ αZf n p := fun i n p ω₀ => by
    dsimp [dZ, αZf]; split_ifs with h
    · have hδu := (hgood_geom n h.2.le p h.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have hMz := (hgood_noise n h.2.le p ω₀ h.1).2.2.2.2.2.2.2.2.1
      have hcoord := PiLp.norm_apply_le (-(η • fderiv ℝ projP (shd n p) (gNoiseAt n p ω₀))) i
      rw [Real.norm_eq_abs, norm_neg, norm_smul, Real.norm_of_nonneg hη0.le] at hcoord
      have h1 : ‖shd n p - zpAt n p‖ + η ≤ cu * ‖uAt n p‖ + η := add_le_add hδu le_rfl
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCMz_nn hη0.le)
      have h3 := mul_le_mul_of_nonneg_left hMz hη0.le
      exact hcoord.trans ((h3.trans_eq (by ring)).trans h2)
    · simp
  have hdZ_mean : ∀ i n p, ∫ ω₀, dZ i n p ω₀ ∂ν = 0 := fun i n p => by
    dsimp [dZ]; split_ifs with h
    · have hg := hgood_geom n h.2.le p h.1
      let L : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ :=
        { toFun := fun v => (-(η • fderiv ℝ projP (shd n p) v)) i
          map_add' := fun v₁ v₂ => by rw [map_add, smul_add, neg_add, PiLp.add_apply]
          map_smul' := fun c v => by rw [map_smul, smul_comm η c, ← smul_neg, PiLp.smul_apply]; simp only [RingHom.id_apply, smul_eq_mul] }
      rw [show (∫ ω₀, -(η * ((fderiv ℝ projP (shd n p)) (gNoiseAt n p ω₀)).ofLp i) ∂ν) =
          ∫ ω₀, L (horizField Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1) ∂ν from
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => by
          simp only [L, gNoiseAt, gradAdj_eq_horizField hg.2.2.2.2.2.2.1, LinearMap.coe_mk, AddHom.coe_mk,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul])]
      exact integral_horizField_noise_eq_zero sh hg.2.2.2.2.2.2.1 _ L
    · simp
  let tZ : ℝ := Real.sqrt (2 * Vz * η * (Lcp + 3 * Real.log η⁻¹))
  let BZ : Set (Fin K → Ω₀) := {ω | ∃ p : Fin (K + 1) × Fin P,
    tZ ≤ |TheoryLab.Support.martingaleSum (dZ p.2) p.1.1 (TheoryLab.Support.pref p.1.1 (by omega) ω)| ∧
    TheoryLab.Support.predictVarSum αZf p.1.1 (TheoryLab.Support.pref p.1.1 (by omega) ω) ≤ Vz * η}
  have hBZ_le : (MeasureTheory.Measure.pi fun _ : Fin K => ν) BZ ≤ ENNReal.ofReal (η / 6) := by
    let e := Fintype.equivFin (Fin (K + 1) × Fin P)
    have hcard : Fintype.card (Fin (K + 1) × Fin P) = (K + 1) * P := by simp
    have hth : 0 ≤ tZ ∧
        2 * Real.exp (-(tZ ^ 2 / (2 * (Vz * η)))) ≤ η / (6 * (P : ℝ) * ((K : ℝ) + 1)) ∧
        tZ ≤ Real.sqrt (2 * Vz * (Lcp + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
      dsimp only [tZ]; rw [hdef_Lcp]
      exact azuma_threshold_bound sp.hT hVz_pos hP_pos hη0 hη_q hK_le
    have hsub : BZ ⊆ {ω | ∃ idx : Fin ((K + 1) * P),
        let pq := e.symm (idx.cast hcard.symm)
        tZ ≤ |TheoryLab.Support.martingaleSum (dZ pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
        TheoryLab.Support.predictVarSum αZf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ Vz * η} := by
      intro ω ⟨pq, hpq⟩
      refine ⟨(e pq).cast hcard, ?_⟩
      dsimp only
      have hsym : e.symm (((e pq).cast hcard).cast hcard.symm) = pq := e.symm_apply_apply pq
      exact (congrArg (fun q : Fin (K + 1) × Fin P =>
        tZ ≤ |TheoryLab.Support.martingaleSum (dZ q.2) q.1.1
          (TheoryLab.Support.pref q.1.1 (Nat.lt_succ_iff.mp q.1.2) ω)| ∧
        TheoryLab.Support.predictVarSum αZf q.1.1
          (TheoryLab.Support.pref q.1.1 (Nat.lt_succ_iff.mp q.1.2) ω) ≤ Vz * η) hsym).mpr hpq
    refine (MeasureTheory.measure_mono hsub).trans ?_
    have hU := measure_exists_fin_le (MeasureTheory.Measure.pi fun _ : Fin K => ν)
      (fun idx : Fin ((K + 1) * P) =>
        let pq := e.symm (idx.cast hcard.symm)
        {ω | tZ ≤ |TheoryLab.Support.martingaleSum (dZ pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
          TheoryLab.Support.predictVarSum αZf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ Vz * η})
      (δ := η / (6 * (P : ℝ) * ((K : ℝ) + 1))) (by positivity) fun idx => by
        set pq := e.symm (idx.cast hcard.symm)
        have hmp := TheoryLab.Support.measurePreserving_pref ν (K := K) (n := pq.1.1) (by omega)
        have hms : MeasurableSet {p : Fin pq.1.1 → Ω₀ |
            tZ ≤ |TheoryLab.Support.martingaleSum (dZ pq.2) pq.1.1 p| ∧
            TheoryLab.Support.predictVarSum αZf pq.1.1 p ≤ Vz * η} :=
          (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (TheoryLab.Support.measurable_martingaleSum _ (hdZ_meas pq.2) pq.1.1))).inter
          (measurableSet_le (TheoryLab.Support.measurable_predictVarSum _ hαZ_meas pq.1.1) measurable_const)
        dsimp only
        rw [show ({ω : Fin K → Ω₀ |
            tZ ≤ |TheoryLab.Support.martingaleSum (dZ pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
            TheoryLab.Support.predictVarSum αZf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ Vz * η}) =
            TheoryLab.Support.pref pq.1.1 (by omega) ⁻¹' {p : Fin pq.1.1 → Ω₀ |
              tZ ≤ |TheoryLab.Support.martingaleSum (dZ pq.2) pq.1.1 p| ∧
              TheoryLab.Support.predictVarSum αZf pq.1.1 p ≤ Vz * η} from rfl]
        rw [hmp.measure_preimage hms.nullMeasurableSet]
        exact (TheoryLab.Support.product_self_norm_abs_tail_bound ν (dZ pq.2) αZf
          (hdZ_meas pq.2) hαZ_meas hαZ_nn (hdZ_bd pq.2) (hdZ_mean pq.2)
          pq.1.1 hth.1 (by positivity [hVz_pos])).trans (ENNReal.ofReal_le_ofReal hth.2.1)
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcast : (((K + 1) * P : ℕ) : ℝ) = ((K : ℝ) + 1) * (P : ℝ) := by push_cast; ring
    rw [hcast]; field_simp; rfl
  -- =========================================================================
  -- Bad Event 4: Lyapunov-corrector self-normalized martingale (`Pr(BL) ≤ η / 6`).
  -- =========================================================================
  let MUAt : ∀ n, (Fin n → Ω₀) → Ω₀ → Matrix (Fin N) (Fin N) ℝ := fun n p ω₀ =>
    let u := uAt n p
    let a := -(η • matVec (matOfGradAdj Φ (zpAt n p)) u)
    let b := η • sh.ξ ω₀
    let c := WuAt n p ω₀
    (vecOuter u b + vecOuter b u) + (vecOuter u c + vecOuter c u) +
      (vecOuter a b + vecOuter b a) + (vecOuter b b - η ^ 2 • SigmaM)
  let dL : Fin P → ∀ n, (Fin n → Ω₀) → Ω₀ → ℝ := fun i n p ω₀ =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _) ((ΛAt n (MUAt n p ω₀)) i) 0
  let αLf : ∀ n, (Fin n → Ω₀) → ℝ := fun n p =>
    @ite _ (good n p ∧ n < K) (Classical.propDecidable _) (CΛ * CMU * η * (‖uAt n p‖ + η)) 0
  have hmeas_MU : ∀ n a b, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => MUAt n q.1 q.2 a b) := fun n a b => by
    dsimp only [MUAt, vecOuter]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hu : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => uAt n q.1) := (hmeas_u n).comp measurable_fst
    have ha : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => -(η • matVec (matOfGradAdj Φ (zpAt n q.1)) (uAt n q.1))) :=
      ((measurable_matVec
        (fun i j => measurable_matOfGradAdj sp.hdΦ_meas ((hmeas_zp n).comp measurable_fst) i j) hu).const_smul η).neg
    have hb : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => η • sh.ξ q.2) := (sh.hξ_meas.comp measurable_snd).const_smul η
    have hc : Measurable (fun q : (Fin n → Ω₀) × Ω₀ => WuAt n q.1 q.2) := hmeas_Wu n
    have hproj : ∀ (f : (Fin n → Ω₀) × Ω₀ → EuclideanSpace ℝ (Fin N)) (k : Fin N), Measurable f →
        Measurable (fun q => (f q).ofLp k) := fun f k hf => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hf
    exact (((((hproj _ a hu).mul (hproj _ b hb)).add ((hproj _ a hb).mul (hproj _ b hu))).add
      (((hproj _ a hu).mul (hproj _ b hc)).add ((hproj _ a hc).mul (hproj _ b hu)))).add
      (((hproj _ a ha).mul (hproj _ b hb)).add ((hproj _ a hb).mul (hproj _ b ha)))).add
      (((hproj _ a hb).mul (hproj _ b hb)).sub measurable_const)
  have hdL_meas : ∀ i n, Measurable (fun q : (Fin n → Ω₀) × Ω₀ => dL i n q.1 q.2) := fun i n => by
    by_cases hnK : n ≤ K
    · let LM := lyapCorrLM Φ (z ((n : ℝ) * η ^ 2)) (Kstar n) (hKstar_spd n hnK)
      let LMi : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.comp LM
      have hlin : (fun q : (Fin n → Ω₀) × Ω₀ => (ΛAt n (MUAt n q.1 q.2)) i) =
          fun q => ∑ a : Fin N, ∑ b : Fin N, MUAt n q.1 q.2 a b * LMi (Matrix.single a b 1) := by
        funext q
        have hM := matrix_eq_sum_single (MUAt n q.1 q.2)
        change LMi (MUAt n q.1 q.2) = _
        conv_lhs => rw [hM]
        simp only [map_sum, map_smul, smul_eq_mul]
      exact Measurable.ite (((hmeas_good n).preimage measurable_fst).inter (MeasurableSet.const _))
        (by rw [hlin]; exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
          (hmeas_MU n a b).mul measurable_const) measurable_const
    · have : (fun q : (Fin n → Ω₀) × Ω₀ => dL i n q.1 q.2) = fun _ => 0 := by
        funext q; dsimp [dL]; split_ifs with h; exact absurd (by omega : n ≤ K) hnK; rfl
      rw [this]; exact measurable_const
  have hαL_meas : ∀ n, Measurable (αLf n) := fun n =>
    Measurable.ite ((hmeas_good n).inter (MeasurableSet.const _))
      (measurable_const.mul ((hmeas_u n).norm.add measurable_const)) measurable_const
  have hαL_nn : ∀ n p, 0 ≤ αLf n p := fun n p => by
    dsimp [αLf]; split_ifs <;> positivity [hCΛ_nn, hCMU_nn]
  have hdL_bd : ∀ i n p ω₀, |dL i n p ω₀| ≤ αLf n p := fun i n p ω₀ => by
    dsimp [dL, αLf]; split_ifs with h
    · have hg := hgood_geom n h.2.le p h.1
      have hWu := (hgood_noise n h.2.le p ω₀ h.1).2.2.2.2.2.2.1
      have hzp_t := sp.hprojP_inTube _ hg.2.2.2.2.2.1
      have hKu_le := norm_matVec_spd_le hg.2.2.2.2.2.2.2.2.2.2.1 (sq_nonneg M₁)
        (ntkMatrix_quad_le hg.2.2.2.2.2.2.2.2.1 (sp.hΦ_d1 _ hzp_t)) (uAt n p)
      have ha_le : ‖-(η • matVec (matOfGradAdj Φ (zpAt n p)) (uAt n p))‖ ≤ M₁ ^ 2 * η * ‖uAt n p‖ := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le, hg.2.2.2.2.2.2.2.2.2.1]
        exact (mul_le_mul_of_nonneg_left hKu_le hη0.le).trans_eq (by ring)
      have hb_le : ‖η • sh.ξ ω₀‖ ≤ Cξ * η := by
        rw [norm_smul, Real.norm_of_nonneg hη0.le]
        exact (mul_le_mul_of_nonneg_left (sh.hξ_bound ω₀) hη0.le).trans_eq (mul_comm _ _)
      have hWu1 : CWu * (‖shd n p - zpAt n p‖ + η) ≤ 1 := by
        have hsum : ‖shd n p - zpAt n p‖ + η ≤ (Cδ + 1) * δ₀ :=
          (add_le_add (hg.2.2.1.trans hRδ_le_δ0) hη_le_δ0).trans_eq (by rw [add_mul, one_mul])
        exact (mul_le_mul_of_nonneg_left hsum hCWu_nn).trans (by simpa only [mul_assoc] using hδ0_Wu)
      have hc_le : ‖WuAt n p ω₀‖ ≤ η := by
        calc _ ≤ CWu * η * (‖shd n p - zpAt n p‖ + η) := hWu
          _ = (CWu * (‖shd n p - zpAt n p‖ + η)) * η := by ring
          _ ≤ 1 * η := mul_le_mul_of_nonneg_right hWu1 hη0.le
          _ = η := one_mul _
      have hMU_f : frobNorm (MUAt n p ω₀) ≤ CMU * η * (‖uAt n p‖ + η) := by
        set u := uAt n p
        set a := -(η • matVec (matOfGradAdj Φ (zpAt n p)) u)
        set b := η • sh.ξ ω₀
        set c := WuAt n p ω₀
        have ht1 : frobNorm (vecOuter u b + vecOuter b u) ≤ 2 * Cξ * η * ‖u‖ :=
          (frobNorm_add_le _ _).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
            have h := mul_le_mul_of_nonneg_left hb_le (norm_nonneg u)
            rw [mul_comm ‖b‖ ‖u‖, ← two_mul]
            exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))
        have ht2 : frobNorm (vecOuter u c + vecOuter c u) ≤ 2 * η * ‖u‖ :=
          (frobNorm_add_le _ _).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
            have h := mul_le_mul_of_nonneg_left hc_le (norm_nonneg u)
            rw [mul_comm ‖c‖ ‖u‖, ← two_mul]
            exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring))
        have ht3 : frobNorm (vecOuter a b + vecOuter b a) ≤ 2 * M₁ ^ 2 * Cξ * η * ‖u‖ :=
          (frobNorm_add_le _ _).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
            have hη2 : η ^ 2 ≤ η := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη_1 hη0.le
            have h1 := mul_le_mul ha_le hb_le (norm_nonneg b) (by positivity [sp.hM₁])
            have h2 := mul_le_mul_of_nonneg_right hη2 (mul_nonneg (mul_nonneg (sq_nonneg M₁) sh.hCξ_nn) (norm_nonneg u))
            have h12 : ‖a‖ * ‖b‖ ≤ M₁ ^ 2 * Cξ * η * ‖u‖ :=
              (h1.trans_eq (by ring)).trans (h2.trans_eq (by ring))
            rw [mul_comm ‖b‖ ‖a‖, ← two_mul]
            exact (mul_le_mul_of_nonneg_left h12 (by norm_num)).trans_eq (by ring))
        have ht4 : frobNorm (vecOuter b b - η ^ 2 • SigmaM) ≤ ((N : ℝ) + 1) * Cξ ^ 2 * η ^ 2 :=
          (frobNorm_sub_le _ _).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_smul, abs_of_nonneg (sq_nonneg η)]
            have hSig := frobNorm_SigmaM_le sh
            have hbb : ‖b‖ * ‖b‖ ≤ Cξ ^ 2 * η ^ 2 :=
              (mul_le_mul hb_le hb_le (norm_nonneg b) (by positivity [sh.hCξ_nn])).trans_eq (by ring)
            have hS : η ^ 2 * frobNorm SigmaM ≤ (N : ℝ) * Cξ ^ 2 * η ^ 2 :=
              (mul_le_mul_of_nonneg_left hSig (sq_nonneg η)).trans_eq (by ring)
            exact (add_le_add hbb hS).trans_eq (by ring))
        have htri : frobNorm (MUAt n p ω₀) ≤
            frobNorm (vecOuter u b + vecOuter b u) + frobNorm (vecOuter u c + vecOuter c u) +
            frobNorm (vecOuter a b + vecOuter b a) + frobNorm (vecOuter b b - η ^ 2 • SigmaM) :=
          (frobNorm_add_le _ _).trans (add_le_add ((frobNorm_add_le _ _).trans
            (add_le_add (frobNorm_add_le _ _) le_rfl)) le_rfl)
        have hnn1 : 0 ≤ (2 * Cξ + 2 + 2 * M₁ ^ 2 * Cξ) * η ^ 2 := by positivity [sh.hCξ_nn]
        have hnn2 : 0 ≤ ((N : ℝ) + 1) * Cξ ^ 2 * η * ‖u‖ := by positivity [sh.hCξ_nn]
        have hdiff : CMU * η * (‖u‖ + η) =
            (2 * Cξ * η * ‖u‖ + 2 * η * ‖u‖ + 2 * M₁ ^ 2 * Cξ * η * ‖u‖ + ((N : ℝ) + 1) * Cξ ^ 2 * η ^ 2) +
              (2 * Cξ + 2 + 2 * M₁ ^ 2 * Cξ) * η ^ 2 + ((N : ℝ) + 1) * Cξ ^ 2 * η * ‖u‖ := by
          rw [hdef_CMU]; ring
        exact ((htri.trans (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)).trans
          (le_add_of_nonneg_right (add_nonneg hnn1 hnn2))).trans_eq (by rw [← add_assoc]; exact hdiff.symm)
      have hnt : (n : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2.le) (sq_nonneg η)).trans hKη⟩
      have hzt : ∃ t ∈ Set.Icc 0 T, ‖z ((n : ℝ) * η ^ 2) - z t‖ < ρ := ⟨_, hnt, by simpa using sp.hρ⟩
      have hΛ_le : ‖ΛAt n (MUAt n p ω₀)‖ ≤ CΛ * frobNorm (MUAt n p ω₀) := by
        have h1 : ‖ΛAt n (MUAt n p ω₀)‖ ≤ CD * frobNorm (lyapInv (Kstar n) (MUAt n p ω₀)) := by
          rw [hdef_CD]; exact norm_anisoDrift_le sp hzt (sp.hz_zero _ hnt) (lyapInv (Kstar n) (MUAt n p ω₀))
        have h2 := lyapInv_frobNorm_le (hKstar_spd n h.2.le) sp.hκ (hKstar_lo n h.2.le) (Y := MUAt n p ω₀)
        calc _ ≤ CD * frobNorm (lyapInv (Kstar n) (MUAt n p ω₀)) := h1
          _ ≤ CD * ((2 * κ)⁻¹ * frobNorm (MUAt n p ω₀)) := mul_le_mul_of_nonneg_left h2 hCD_nn
          _ = CΛ * frobNorm (MUAt n p ω₀) := by rw [hdef_CΛ]; ring
      have hcoord := PiLp.norm_apply_le (ΛAt n (MUAt n p ω₀)) i
      rw [Real.norm_eq_abs] at hcoord
      exact hcoord.trans (hΛ_le.trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hMU_f hCΛ_nn))
    · simp
  have hdL_mean : ∀ i n p, ∫ ω₀, dL i n p ω₀ ∂ν = 0 := fun i n p => by
    dsimp [dL]; split_ifs with h
    · have hg := hgood_geom n h.2.le p h.1
      let L : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.comp (lyapCorrLM Φ (z ((n : ℝ) * η ^ 2)) (Kstar n) (hKstar_spd n h.2.le))
      have hint_term : ∀ (f : Ω₀ → ℝ), Measurable f → (∃ C, ∀ ω₀, |f ω₀| ≤ C) →
          MeasureTheory.Integrable f ν := fun f hf ⟨C, hC⟩ =>
        MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C
          (Filter.Eventually.of_forall fun ω₀ => by rw [Real.norm_eq_abs]; exact hC ω₀)
      have hL_bd : ∀ (Y : Ω₀ → Matrix (Fin N) (Fin N) ℝ) C, (∀ ω₀, frobNorm (Y ω₀) ≤ C) →
          ∀ ω₀, |L (Y ω₀)| ≤ CΛ * C := fun Y C hY ω₀ => by
        have hnt : (n : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.2.le) (sq_nonneg η)).trans hKη⟩
        have hzt : ∃ t ∈ Set.Icc 0 T, ‖z ((n : ℝ) * η ^ 2) - z t‖ < ρ := ⟨_, hnt, by simpa using sp.hρ⟩
        have h1 : ‖ΛAt n (Y ω₀)‖ ≤ CD * frobNorm (lyapInv (Kstar n) (Y ω₀)) := by
          rw [hdef_CD]; exact norm_anisoDrift_le sp hzt (sp.hz_zero _ hnt) (lyapInv (Kstar n) (Y ω₀))
        have h2 := lyapInv_frobNorm_le (hKstar_spd n h.2.le) sp.hκ (hKstar_lo n h.2.le) (Y := Y ω₀)
        have hcoord := PiLp.norm_apply_le (ΛAt n (Y ω₀)) i
        rw [Real.norm_eq_abs] at hcoord
        calc |L (Y ω₀)| ≤ ‖ΛAt n (Y ω₀)‖ := hcoord
          _ ≤ CD * frobNorm (lyapInv (Kstar n) (Y ω₀)) := h1
          _ ≤ CD * ((2 * κ)⁻¹ * frobNorm (Y ω₀)) := mul_le_mul_of_nonneg_left h2 hCD_nn
          _ ≤ CD * ((2 * κ)⁻¹ * C) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hY ω₀) (by positivity [sp.hκ])) hCD_nn
          _ = CΛ * C := by rw [hdef_CΛ]; ring
      have hL_meas : ∀ (Y : Ω₀ → Matrix (Fin N) (Fin N) ℝ), (∀ a b, Measurable fun ω₀ => Y ω₀ a b) →
          Measurable (fun ω₀ => L (Y ω₀)) := fun Y hY => by
        have hlin : (fun ω₀ => L (Y ω₀)) = fun ω₀ => ∑ a : Fin N, ∑ b : Fin N, Y ω₀ a b * L (Matrix.single a b 1) := by
          funext ω₀
          have hM := matrix_eq_sum_single (Y ω₀)
          conv_lhs => rw [hM]
          simp only [map_sum, map_smul, smul_eq_mul]
        rw [hlin]
        exact Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => (hY a b).mul measurable_const
      set u := uAt n p
      set a := -(η • matVec (matOfGradAdj Φ (zpAt n p)) u)
      let bf : Ω₀ → EuclideanSpace ℝ (Fin N) := fun ω₀ => η • sh.ξ ω₀
      let cf : Ω₀ → EuclideanSpace ℝ (Fin N) := fun ω₀ => WuAt n p ω₀
      have hbf_m : Measurable bf := sh.hξ_meas.const_smul η
      have hcf_m : Measurable cf := by
        have hKinv : ∀ a b, Measurable (fun _ : Ω₀ => (matOfGradAdj Φ (zpAt n p))⁻¹ a b) :=
          fun _ _ => measurable_const
        have hB1 : ∀ a b, Measurable (fun ω₀ : Ω₀ => (sh.B ω₀ - 1) a b) := fun a b =>
          (sh.hB_meas a b).sub measurable_const
        have ha_m : Measurable (fun ω₀ : Ω₀ => matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) :=
          (measurable_matVec hB1 measurable_const).sub sh.hξ_meas
        have hgN_m : Measurable (fun ω₀ : Ω₀ => gNoiseAt n p ω₀) :=
          measurable_gradAdj sp.hdΦ_meas ha_m measurable_const
        have hfd_m : Measurable (fun ω₀ : Ω₀ => fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)) :=
          (fderiv ℝ Φ (shd n p)).continuous.measurable.comp hgN_m
        exact (((measurable_matVec hKinv hfd_m).const_smul η).neg).sub (sh.hξ_meas.const_smul η)
      have hbf_bd : ∀ ω₀, ‖bf ω₀‖ ≤ η * Cξ := fun ω₀ => by
        dsimp [bf]; rw [norm_smul, Real.norm_of_nonneg hη0.le]; exact mul_le_mul_of_nonneg_left (sh.hξ_bound ω₀) hη0.le
      have hcf_bd : ∀ ω₀, ‖cf ω₀‖ ≤ CWu * η * (‖shd n p - zpAt n p‖ + η) := fun ω₀ =>
        (hgood_noise n h.2.le p ω₀ h.1).2.2.2.2.2.2.1
      have hbf_mean : ∀ j : Fin N, ∫ ω₀, (bf ω₀) j ∂ν = 0 := fun j => by
        simp [bf, MeasureTheory.integral_const_mul, sh.hξ_mean j]
      have hcf_mean : ∀ j : Fin N, ∫ ω₀, (cf ω₀) j ∂ν = 0 := fun j => by
        let Lj : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] ℝ :=
          { toFun := fun v => (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) v))) j
            map_add' := fun v₁ v₂ => by rw [map_add, matVec_map_add, smul_add, neg_add, PiLp.add_apply]
            map_smul' := fun c v => by rw [map_smul, matVec_map_smul, smul_comm η c, ← smul_neg, PiLp.smul_apply]; simp only [RingHom.id_apply, smul_eq_mul] }
        have h1 : ∫ ω₀, (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) j ∂ν = 0 := by
          rw [show (∫ ω₀, (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))).ofLp j ∂ν) =
              ∫ ω₀, Lj (horizField Φ (matVec (sh.B ω₀ - 1) (Φ (traj n p).1 - y) - sh.ξ ω₀) (traj n p).1) ∂ν from
            MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω₀ => by
              simp only [Lj, gNoiseAt, gradAdj_eq_horizField hg.2.2.2.2.2.2.1, LinearMap.coe_mk, AddHom.coe_mk])]
          exact integral_horizField_noise_eq_zero sh hg.2.2.2.2.2.2.1 _ Lj
        have hi1 : MeasureTheory.Integrable (fun ω₀ => (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) j) ν :=
          hint_term _ (by
              have h := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hcf_m.add hbf_m)
              convert h using 1; funext ω₀; simp [cf, bf, WuAt])
            ⟨(Cξ + 1) * η, fun ω₀ => by
              have hKW := (hgood_noise n h.2.le p ω₀ h.1).2.2.2.2.2.2.2.2.2
              have hc := PiLp.norm_apply_le (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) j
              rw [Real.norm_eq_abs] at hc; exact hc.trans hKW⟩
        have hi2 : MeasureTheory.Integrable (fun ω₀ => (bf ω₀) j) ν :=
          hint_term _ ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hbf_m)
            ⟨η * Cξ, fun ω₀ => by
              have hc := PiLp.norm_apply_le (bf ω₀) j
              rw [Real.norm_eq_abs] at hc; exact hc.trans (hbf_bd ω₀)⟩
        have heq_cf : (fun ω₀ => (cf ω₀) j) = fun ω₀ =>
            (-(η • matVec (matOfGradAdj Φ (zpAt n p))⁻¹ (fderiv ℝ Φ (shd n p) (gNoiseAt n p ω₀)))) j - (bf ω₀) j := by
          funext ω₀; simp [cf, bf, WuAt]
        rw [heq_cf, MeasureTheory.integral_sub hi1 hi2, h1, hbf_mean j, sub_self]
      have hz1 : ∫ ω₀, L (vecOuter u (bf ω₀) + vecOuter (bf ω₀) u) ∂ν = 0 :=
        integral_sym_outer_eq_zero u bf hbf_m hbf_bd hbf_mean L
      have hz2 : ∫ ω₀, L (vecOuter u (cf ω₀) + vecOuter (cf ω₀) u) ∂ν = 0 :=
        integral_sym_outer_eq_zero u cf hcf_m hcf_bd hcf_mean L
      have hz3 : ∫ ω₀, L (vecOuter a (bf ω₀) + vecOuter (bf ω₀) a) ∂ν = 0 :=
        integral_sym_outer_eq_zero a bf hbf_m hbf_bd hbf_mean L
      have hz4 : ∫ ω₀, L (vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM) ∂ν = 0 := by
        have heq : (fun ω₀ => L (vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM)) =
            fun ω₀ => η ^ 2 * L (vecOuter (sh.ξ ω₀) (sh.ξ ω₀) - SigmaM) := by
          funext ω₀
          have hM : vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM = η ^ 2 • (vecOuter (sh.ξ ω₀) (sh.ξ ω₀) - SigmaM) := by
            ext r c; simp [bf, vecOuter]; ring
          rw [hM, map_smul, smul_eq_mul]
        rw [heq, MeasureTheory.integral_const_mul, integral_outer_xi_sub_eq_zero sh L, mul_zero]
      have heq_tot : (fun ω₀ => (ΛAt n (MUAt n p ω₀)) i) = fun ω₀ =>
          L (vecOuter u (bf ω₀) + vecOuter (bf ω₀) u) + L (vecOuter u (cf ω₀) + vecOuter (cf ω₀) u) +
          L (vecOuter a (bf ω₀) + vecOuter (bf ω₀) a) + L (vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM) := by
        funext ω₀; change L (MUAt n p ω₀) = _; simp [MUAt, map_add, bf, cf, u, a]
      have hpr : ∀ (f : Ω₀ → EuclideanSpace ℝ (Fin N)) k, Measurable f → Measurable fun ω₀ => (f ω₀) k :=
        fun f k hf => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hf
      have hi1 := hint_term (fun ω₀ => L (vecOuter u (bf ω₀) + vecOuter (bf ω₀) u))
        (hL_meas (fun ω₀ => vecOuter u (bf ω₀) + vecOuter (bf ω₀) u) fun r c =>
          (measurable_const.mul (hpr bf c hbf_m)).add ((hpr bf r hbf_m).mul measurable_const))
        ⟨CΛ * (2 * ‖u‖ * (η * Cξ)), hL_bd (fun ω₀ => vecOuter u (bf ω₀) + vecOuter (bf ω₀) u) (2 * ‖u‖ * (η * Cξ)) fun ω₀ =>
          (frobNorm_add_le (vecOuter u (bf ω₀)) (vecOuter (bf ω₀) u)).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
            have h := mul_le_mul_of_nonneg_left (hbf_bd ω₀) (norm_nonneg u)
            rw [mul_comm ‖bf ω₀‖ ‖u‖, ← two_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left h (by norm_num))⟩
      have hi2 := hint_term (fun ω₀ => L (vecOuter u (cf ω₀) + vecOuter (cf ω₀) u))
        (hL_meas (fun ω₀ => vecOuter u (cf ω₀) + vecOuter (cf ω₀) u) fun r c =>
          (measurable_const.mul (hpr cf c hcf_m)).add ((hpr cf r hcf_m).mul measurable_const))
        ⟨CΛ * (2 * ‖u‖ * (CWu * η * (‖shd n p - zpAt n p‖ + η))),
          hL_bd (fun ω₀ => vecOuter u (cf ω₀) + vecOuter (cf ω₀) u) (2 * ‖u‖ * (CWu * η * (‖shd n p - zpAt n p‖ + η))) fun ω₀ =>
            (frobNorm_add_le (vecOuter u (cf ω₀)) (vecOuter (cf ω₀) u)).trans (by
              rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
              have h := mul_le_mul_of_nonneg_left (hcf_bd ω₀) (norm_nonneg u)
              rw [mul_comm ‖cf ω₀‖ ‖u‖, ← two_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left h (by norm_num))⟩
      have hi3 := hint_term (fun ω₀ => L (vecOuter a (bf ω₀) + vecOuter (bf ω₀) a))
        (hL_meas (fun ω₀ => vecOuter a (bf ω₀) + vecOuter (bf ω₀) a) fun r c =>
          (measurable_const.mul (hpr bf c hbf_m)).add ((hpr bf r hbf_m).mul measurable_const))
        ⟨CΛ * (2 * ‖a‖ * (η * Cξ)), hL_bd (fun ω₀ => vecOuter a (bf ω₀) + vecOuter (bf ω₀) a) (2 * ‖a‖ * (η * Cξ)) fun ω₀ =>
          (frobNorm_add_le (vecOuter a (bf ω₀)) (vecOuter (bf ω₀) a)).trans (by
            rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
            have h := mul_le_mul_of_nonneg_left (hbf_bd ω₀) (norm_nonneg a)
            rw [mul_comm ‖bf ω₀‖ ‖a‖, ← two_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left h (by norm_num))⟩
      have hi4 := hint_term (fun ω₀ => L (vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM))
        (hL_meas (fun ω₀ => vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM) fun r c =>
          ((hpr bf r hbf_m).mul (hpr bf c hbf_m)).sub measurable_const)
        ⟨CΛ * ((η * Cξ) ^ 2 + η ^ 2 * frobNorm SigmaM),
          hL_bd (fun ω₀ => vecOuter (bf ω₀) (bf ω₀) - η ^ 2 • SigmaM) ((η * Cξ) ^ 2 + η ^ 2 * frobNorm SigmaM) fun ω₀ =>
            (frobNorm_sub_le (vecOuter (bf ω₀) (bf ω₀)) (η ^ 2 • SigmaM)).trans (by
              rw [frobNorm_vecOuter_eq, frobNorm_smul, abs_of_nonneg (sq_nonneg η)]
              have h : ‖bf ω₀‖ * ‖bf ω₀‖ ≤ (η * Cξ) ^ 2 := by
                simpa only [sq] using mul_le_mul (hbf_bd ω₀) (hbf_bd ω₀) (norm_nonneg _) (mul_nonneg hη0.le sh.hCξ_nn)
              exact add_le_add h le_rfl)⟩
      rw [heq_tot]
      have hadd1 := MeasureTheory.integral_add ((hi1.add hi2).add hi3) hi4
      have hadd2 := MeasureTheory.integral_add (hi1.add hi2) hi3
      have hadd3 := MeasureTheory.integral_add hi1 hi2
      dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
      rw [hadd1, hadd2, hadd3, hz1, hz2, hz3, hz4]; ring
    · simp
  let tL : ℝ := Real.sqrt (2 * VL * η * (Lcp + 3 * Real.log η⁻¹))
  let BL : Set (Fin K → Ω₀) := {ω | ∃ p : Fin (K + 1) × Fin P,
    tL ≤ |TheoryLab.Support.martingaleSum (dL p.2) p.1.1 (TheoryLab.Support.pref p.1.1 (by omega) ω)| ∧
    TheoryLab.Support.predictVarSum αLf p.1.1 (TheoryLab.Support.pref p.1.1 (by omega) ω) ≤ VL * η}
  have hBL_le : (MeasureTheory.Measure.pi fun _ : Fin K => ν) BL ≤ ENNReal.ofReal (η / 6) := by
    let e := Fintype.equivFin (Fin (K + 1) × Fin P)
    have hcard : Fintype.card (Fin (K + 1) × Fin P) = (K + 1) * P := by simp
    have hth : 0 ≤ tL ∧
        2 * Real.exp (-(tL ^ 2 / (2 * (VL * η)))) ≤ η / (6 * (P : ℝ) * ((K : ℝ) + 1)) ∧
        tL ≤ Real.sqrt (2 * VL * (Lcp + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
      dsimp only [tL]; rw [hdef_Lcp]
      exact azuma_threshold_bound sp.hT hVL_pos hP_pos hη0 hη_q hK_le
    have hsub : BL ⊆ {ω | ∃ idx : Fin ((K + 1) * P),
        let pq := e.symm (idx.cast hcard.symm)
        tL ≤ |TheoryLab.Support.martingaleSum (dL pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
        TheoryLab.Support.predictVarSum αLf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ VL * η} := by
      intro ω ⟨pq, hpq⟩
      refine ⟨(e pq).cast hcard, ?_⟩
      dsimp only
      have hsym : e.symm (((e pq).cast hcard).cast hcard.symm) = pq := e.symm_apply_apply pq
      exact (congrArg (fun q : Fin (K + 1) × Fin P =>
        tL ≤ |TheoryLab.Support.martingaleSum (dL q.2) q.1.1
          (TheoryLab.Support.pref q.1.1 (Nat.lt_succ_iff.mp q.1.2) ω)| ∧
        TheoryLab.Support.predictVarSum αLf q.1.1
          (TheoryLab.Support.pref q.1.1 (Nat.lt_succ_iff.mp q.1.2) ω) ≤ VL * η) hsym).mpr hpq
    refine (MeasureTheory.measure_mono hsub).trans ?_
    have hU := measure_exists_fin_le (MeasureTheory.Measure.pi fun _ : Fin K => ν)
      (fun idx : Fin ((K + 1) * P) =>
        let pq := e.symm (idx.cast hcard.symm)
        {ω | tL ≤ |TheoryLab.Support.martingaleSum (dL pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
          TheoryLab.Support.predictVarSum αLf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ VL * η})
      (δ := η / (6 * (P : ℝ) * ((K : ℝ) + 1))) (by positivity) fun idx => by
        set pq := e.symm (idx.cast hcard.symm)
        have hmp := TheoryLab.Support.measurePreserving_pref ν (K := K) (n := pq.1.1) (by omega)
        have hms : MeasurableSet {p : Fin pq.1.1 → Ω₀ |
            tL ≤ |TheoryLab.Support.martingaleSum (dL pq.2) pq.1.1 p| ∧
            TheoryLab.Support.predictVarSum αLf pq.1.1 p ≤ VL * η} :=
          (measurableSet_le measurable_const
            (continuous_abs.measurable.comp (TheoryLab.Support.measurable_martingaleSum _ (hdL_meas pq.2) pq.1.1))).inter
          (measurableSet_le (TheoryLab.Support.measurable_predictVarSum _ hαL_meas pq.1.1) measurable_const)
        dsimp only
        rw [show ({ω : Fin K → Ω₀ |
            tL ≤ |TheoryLab.Support.martingaleSum (dL pq.2) pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω)| ∧
            TheoryLab.Support.predictVarSum αLf pq.1.1 (TheoryLab.Support.pref pq.1.1 (by omega) ω) ≤ VL * η}) =
            TheoryLab.Support.pref pq.1.1 (by omega) ⁻¹' {p : Fin pq.1.1 → Ω₀ |
              tL ≤ |TheoryLab.Support.martingaleSum (dL pq.2) pq.1.1 p| ∧
              TheoryLab.Support.predictVarSum αLf pq.1.1 p ≤ VL * η} from rfl]
        rw [hmp.measure_preimage hms.nullMeasurableSet]
        exact (TheoryLab.Support.product_self_norm_abs_tail_bound ν (dL pq.2) αLf
          (hdL_meas pq.2) hαL_meas hαL_nn (hdL_bd pq.2) (hdL_mean pq.2)
          pq.1.1 hth.1 (by positivity [hVL_pos])).trans (ENNReal.ofReal_le_ofReal hth.2.1)
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcast : (((K + 1) * P : ℕ) : ℝ) = ((K : ℝ) + 1) * (P : ℝ) := by push_cast; ring
    rw [hcast]; field_simp; rfl
  -- =========================================================================
  -- Main deterministic induction on the good event `ω ∉ BE ∪ BR ∪ BZ ∪ BL`.
  -- =========================================================================
  have hbad_sub : {ω : Fin K → Ω₀ | ∃ k : ℕ, ∃ hk : k ≤ K,
      ‖(traj k (TheoryLab.Support.pref k hk ω)).1 - z ((k : ℝ) * η ^ 2)‖ > CT * s} ⊆
      BE ∪ BR ∪ BZ ∪ BL := by
    intro ω hbad
    by_contra hnot
    have hnE : ω ∉ BE := fun h => hnot (Or.inl (Or.inl (Or.inl h)))
    have hnR : ω ∉ BR := fun h => hnot (Or.inl (Or.inl (Or.inr h)))
    have hnZ : ω ∉ BZ := fun h => hnot (Or.inl (Or.inr h))
    have hnL : ω ∉ BL := fun h => hnot (Or.inr h)
    -- Prove `∀ k ≤ K, good k (pref k _ ω)` by strong induction on `k`!
    have hgood_all : ∀ k (hk : k ≤ K), good k (TheoryLab.Support.pref k hk ω) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        cases k with
        | zero =>
          have hz0 : ∃ t ∈ Set.Icc 0 T, ‖z 0 - z t‖ < ρ := ⟨0, ⟨le_rfl, sp.hT.le⟩, by simpa using sp.hρ⟩
          have hpz : projP (z 0) = z 0 := sp.hprojP_id (z 0) hz0 (sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩)
          simp only [good, st, o37TrackState, shadowParam, smul_zero, sub_zero, hpz, sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩,
            sub_self, norm_zero]
          exact ⟨hG_pos.le, (mul_pos hCr_pos hs_pos).le, (mul_pos hCδ_pos hs_pos).le, (mul_pos hCz_pos hs_pos).le⟩
        | succ m =>
          have hprev : ∀ j (hj : j ≤ m), good j (TheoryLab.Support.pref j (by omega) ω) :=
            fun j hj => ih j (by omega) (by omega)
          have hgood_m := hprev m le_rfl
          have hgm := hgood_geom m (by omega) _ hgood_m
          have hnm := hgood_noise m (by omega) _ (ω ⟨m, hk⟩) hgood_m
          have hpref_snoc : ∀ j (hj : j < K),
              TheoryLab.Support.pref (j + 1) (by omega) ω =
                Fin.snoc (TheoryLab.Support.pref j (by omega) ω) (ω ⟨j, hj⟩) := fun j hj => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [TheoryLab.Support.pref_last, Fin.snoc_last]
            · intro i'; simp [TheoryLab.Support.pref, Fin.snoc_castSucc]
          -- Totalized sequence wrappers avoid dependent `by omega` proofs inside `Finset.range` sums.
          let uW : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
            if hj : j ≤ K then uAt j (TheoryLab.Support.pref j hj ω) else 0
          let zpW : ℕ → EuclideanSpace ℝ (Fin P) := fun j =>
            if hj : j ≤ K then zpAt j (TheoryLab.Support.pref j hj ω) else 0
          let shdW : ℕ → EuclideanSpace ℝ (Fin P) := fun j =>
            if hj : j ≤ K then shd j (TheoryLab.Support.pref j hj ω) else 0
          let gNW : ℕ → EuclideanSpace ℝ (Fin P) := fun j =>
            if hj : j < K then gNoiseAt j (TheoryLab.Support.pref j hj.le ω) (ω ⟨j, hj⟩) else 0
          let MUW : ℕ → Matrix (Fin N) (Fin N) ℝ := fun j =>
            if hj : j < K then MUAt j (TheoryLab.Support.pref j hj.le ω) (ω ⟨j, hj⟩) else 0
          have huW_eq : ∀ j (hj : j ≤ K), uW j = uAt j (TheoryLab.Support.pref j hj ω) := fun j hj => by simp [uW, hj]
          have hzpW_eq : ∀ j (hj : j ≤ K), zpW j = zpAt j (TheoryLab.Support.pref j hj ω) := fun j hj => by simp [zpW, hj]
          have hshdW_eq : ∀ j (hj : j ≤ K), shdW j = shd j (TheoryLab.Support.pref j hj ω) := fun j hj => by simp [shdW, hj]
          have hgNW_eq : ∀ j (hj : j < K), gNW j = gNoiseAt j (TheoryLab.Support.pref j hj.le ω) (ω ⟨j, hj⟩) := fun j hj => by simp [gNW, hj]
          have hMUW_eq : ∀ j (hj : j < K), MUW j = MUAt j (TheoryLab.Support.pref j hj.le ω) (ω ⟨j, hj⟩) := fun j hj => by simp [MUW, hj]
          -- Helper: energySum at `n ≤ m + 1` equals `∑_{j < n} ‖u_j‖²`.
          have hen_eq : ∀ n (hn : n ≤ m + 1),
              enSum n (TheoryLab.Support.pref n (by omega) ω) =
                ∑ j ∈ Finset.range n, ‖uW j‖ ^ 2 := by
            intro n
            induction n with
            | zero => intro _; simp [enSum, st, o37TrackState]
            | succ j ihj =>
              intro hj
              rw [Finset.sum_range_succ, ← ihj (by omega), huW_eq j (by omega)]
              change (o37TrackState Φ projP y z sh.B sh.ξ η β G Rr Rδ Rz CE (j + 1)
                (TheoryLab.Support.pref (j + 1) (by omega) ω)).1 = _
              have hgj : (o37TrackState Φ projP y z sh.B sh.ξ η β G Rr Rδ Rz CE j
                  (TheoryLab.Support.pref j (by omega) ω)).2 := hprev j (by omega)
              simp only [o37TrackState, TheoryLab.Support.pref_init, enSum, st, uAt, zpAt, shd, traj,
                hgj, ↓reduceIte]
          -- Helper: one-step `u` decomposition at every `j ≤ m`.
          have hu_step : ∀ j (hj : j ≤ m),
              let pj := TheoryLab.Support.pref j (by omega) ω
              let pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
              let uj := uAt j pj
              let uj1 := uAt (j + 1) pj1
              let Kj := ntkMatrix Φ (zpAt j pj)
              let Wuj := WuAt j pj (ω ⟨j, by omega⟩)
              let detuj := uj1 - (uj - η • matVec Kj uj + η • sh.ξ (ω ⟨j, by omega⟩) + Wuj)
              ‖Wuj‖ ≤ CWu * η * (‖shd j pj - zpAt j pj‖ + η) ∧
              ‖detuj‖ ≤ Cdu * η * (‖shd j pj - zpAt j pj‖ ^ 2 + η) ∧
              κ * ‖uj‖ ^ 2 ≤ inner ℝ uj (matVec Kj uj) ∧
              ‖matVec Kj uj‖ ≤ M₁ ^ 2 * ‖uj‖ ∧
              ‖shd j pj - zpAt j pj‖ ≤ cu * ‖uj‖ ∧
              ‖shd j pj - zpAt j pj‖ ≤ Rδ := by
            intro j hj
            have hgj := hprev j hj
            have hg_j := hgood_geom j (by omega) _ hgj
            have hn_j := hgood_noise j (by omega) _ (ω ⟨j, by omega⟩) hgj
            set pj := TheoryLab.Support.pref j (by omega) ω
            set pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
            have htr1 : traj (j + 1) pj1 = momStep Φ y sh.B sh.ξ η β (traj j pj) (ω ⟨j, by omega⟩) := by
              dsimp only [pj1, traj]; rw [hpref_snoc j (by omega)]; exact momTraj_snoc _ _ _ _ _ _ _ _ _ _ _
            set g := gradAdj Φ (matVec (sh.B (ω ⟨j, by omega⟩)) (Φ (traj j pj).1 - y) - sh.ξ (ω ⟨j, by omega⟩)) (traj j pj).1
            have hsh1 : shd (j + 1) pj1 = shd j pj - η • g := by
              dsimp [shd]; rw [htr1]; exact shadowParam_step _ _ _ η β hβ1.ne
            have hθt1_tube : ∃ t ∈ Set.Icc 0 T, ‖shd (j + 1) pj1 - z t‖ < ρ := by
              refine ⟨(j : ℝ) * η ^ 2, ⟨by positivity,
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩, ?_⟩
              have htri : ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖ ≤
                  ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := by
                rw [show (shd j pj - η • g) - z ((j : ℝ) * η ^ 2) =
                  (shd j pj - zpAt j pj) + (zpAt j pj - z ((j : ℝ) * η ^ 2)) + -(η • g) by abel]
                exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
                  (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
              rw [hsh1]
              have : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
                have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                have t2 : Rz ≤ Cz * δ₀ := mul_le_mul_of_nonneg_left hs_le hCz_pos.le
                have t3 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
                have t4 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
                calc Rδ + Rz + η * G
                    ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ := add_le_add (add_le_add t1 t2) t3
                  _ ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right t4
                  _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
              calc ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖
                  ≤ ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := htri
                _ ≤ Rδ + Rz + η * G := add_le_add (add_le_add hg_j.2.2.1 hg_j.2.2.2.1) (mul_le_mul_of_nonneg_left hn_j.2.2.1 hη0.le)
                _ ≤ δ₀ * Dsum := this
                _ < ρ := hδ0_ρ
            have hzp1_t := sp.hprojP_inTube _ hθt1_tube
            have hd_zp1 := (sp.hΦ_C2 _ hzp1_t).differentiableAt (by norm_num)
            have hmat1 : matOfGradAdj Φ (zpAt (j + 1) pj1) = ntkMatrix Φ (zpAt (j + 1) pj1) :=
              matOfGradAdj_eq_ntkMatrix hd_zp1
            have hu_d := step_decomp_u_local sp hη0.le hη_1 hcm_nn sh.hCB_nn sh.hCξ_nn
              hn_j.2.2.1 hn_j.2.2.2.1 hCg1_nn (sh.hB_bound _) (sh.hξ_bound _)
              hg_j.2.2.2.2.1 hg_j.2.2.2.2.2.1 hθt1_tube hsh1 hg_j.2.2.2.2.2.2.2.2.2.2.2.1
              (gradAdj_eq_horizField hg_j.2.2.2.2.2.2.1 _)
              hn_j.2.2.2.2.1 hn_j.2.2.2.2.2.1 hg_j.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              hg_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hK_lo_u : κ * ‖uAt j pj‖ ^ 2 ≤ inner ℝ (uAt j pj) (matVec (ntkMatrix Φ (zpAt j pj)) (uAt j pj)) := by
              have hzp_t := sp.hprojP_inTube _ hg_j.2.2.2.2.2.1
              have h := sp.hK_eig _ hzp_t (sp.hprojP_fiber _ hg_j.2.2.2.2.2.1) (uAt j pj).ofLp
              have h1 : dotProduct (uAt j pj).ofLp (uAt j pj).ofLp = ‖uAt j pj‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
              have h2 : dotProduct (uAt j pj).ofLp (ntkMatrix Φ (zpAt j pj) *ᵥ (uAt j pj).ofLp) =
                  inner ℝ (uAt j pj) (matVec (ntkMatrix Φ (zpAt j pj)) (uAt j pj)) := by
                simp [dotProduct, matVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [h1, h2] at h; exact h
            have hKu_le := norm_matVec_spd_le hg_j.2.2.2.2.2.2.2.2.2.2.1 (sq_nonneg M₁)
              (ntkMatrix_quad_le hg_j.2.2.2.2.2.2.2.2.1 (sp.hΦ_d1 _ (sp.hprojP_inTube _ hg_j.2.2.2.2.2.1))) (uAt j pj)
            have heq_W : WuAt j pj (ω ⟨j, by omega⟩) =
                -(η • matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (fderiv ℝ Φ (shd j pj)
                  (horizField Φ (matVec (sh.B (ω ⟨j, by omega⟩) - 1) (Φ (traj j pj).1 - y) -
                    sh.ξ (ω ⟨j, by omega⟩)) (traj j pj).1))) - η • sh.ξ (ω ⟨j, by omega⟩) := by
              simp [WuAt, hg_j.2.2.2.2.2.2.2.2.2.1, hn_j.2.1]
            have heq_u : uAt j pj = matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (Φ (shd j pj) - y) := by
              simp [uAt, hg_j.2.2.2.2.2.2.2.2.2.1]
            have heq_u1 : uAt (j + 1) pj1 = matVec (ntkMatrix Φ (zpAt (j + 1) pj1))⁻¹ (Φ (shd (j + 1) pj1) - y) := by
              simp [uAt, hmat1]
            refine ⟨hn_j.2.2.2.2.2.2.1, ?_, hK_lo_u, hKu_le,
              hg_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hg_j.2.2.1⟩
            have hd := hu_d.2
            rw [← heq_u, ← heq_u1, ← heq_W, hdef_G0] at hd
            rw [hdef_Cdu, hdef_Cr0, hdef_Cdz, hdef_CprojP, hdef_G0, hdef_Mf]
            exact hd
          -- 1) Momentum bound: `‖m_{m+1}‖ ≤ G`.
          have hm1 : ‖(traj (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)).2‖ ≤ G := by
            rw [hpref_snoc m hk]
            change ‖(momTraj Φ y sh.B sh.ξ η β (z 0) 0 (m + 1) (Fin.snoc _ _)).2‖ ≤ G
            rw [momTraj_snoc]
            exact momentum_step_norm_le hβ0 hβ1.le hgm.1 hnm.2.2.1
          -- 2) Energy bound: `energySum (m + 1) ≤ CE / η`.
          have hen1 : enSum (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) ≤ CE / η := by
            rw [hen_eq (m + 1) le_rfl]
            have htel : ‖uAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ^ 2 -
                ‖uW 0‖ ^ 2 ≤
                -(κ * η * ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2) +
                TheoryLab.Support.martingaleSum dE (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) +
                (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
              have hstep_sum : ∀ r (hr : r ≤ m + 1),
                  ‖uAt r (TheoryLab.Support.pref r (by omega) ω)‖ ^ 2 -
                    ‖uW 0‖ ^ 2 ≤
                    -(κ * η * ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2) +
                    TheoryLab.Support.martingaleSum dE r (TheoryLab.Support.pref r (by omega) ω) +
                    (4 * Cξ ^ 2 + 3) * (r : ℝ) * η ^ 2 := by
                intro r
                induction r with
                | zero => intro _; simp [TheoryLab.Support.martingaleSum, huW_eq 0 (Nat.zero_le K)]
                | succ j ihj =>
                  intro hj
                  have hprevj := ihj (by omega)
                  have hus := hu_step j (by omega)
                  have hgj := hprev j (by omega)
                  have hg_j := hgood_geom j (by omega) _ hgj
                  have hs_e : ‖uW (j + 1)‖ ^ 2 -
                      ‖uW j‖ ^ 2 ≤
                      -(κ * η * ‖uW j‖ ^ 2) +
                      2 * inner ℝ (uW j)
                        (η • sh.ξ (ω ⟨j, by omega⟩) + WuAt j (TheoryLab.Support.pref j (by omega) ω) (ω ⟨j, by omega⟩)) +
                      (4 * Cξ ^ 2 + 3) * η ^ 2 := by
                    rw [huW_eq (j + 1) (by omega), huW_eq j (by omega)]
                    refine step_decomp_energy_local hη0 hη_1 sp.hκ sp.hM₁ sh.hCξ_nn hCWu_nn hCdu_nn
                      hcu_nn (mul_pos hCδ_pos hs_pos).le (norm_nonneg _)
                      hus.2.2.1 hus.2.2.2.1 (sh.hξ_bound _) hus.2.2.2.2.1 hus.2.2.2.2.2
                      hus.1 hus.2.1 (by abel) ?_ ?_ ?_ ?_ ?_ ?_ ?_
                    · have hle : 4 * M₁ ^ 4 ≤ 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 :=
                        le_trans (le_add_of_nonneg_right (by positivity [hCWu_nn, hcu_nn]))
                          (le_trans (le_add_of_nonneg_right (by positivity [hCdu_nn, hcu_nn]))
                            (le_trans (le_add_of_nonneg_right (by positivity [hCdu_nn, hcu_nn, hCδ_pos]))
                              (le_add_of_nonneg_right (by positivity [hCdu_nn]))))
                      exact (mul_le_mul_of_nonneg_left hη_le_δ0 (by positivity [sp.hM₁])).trans
                        ((mul_le_mul_of_nonneg_right hle hδ₀_pos.le).trans hδ0_en1)
                    · have hle : 8 * CWu ^ 2 * cu ^ 2 ≤ 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 :=
                        le_trans (le_add_of_nonneg_left (by positivity [sp.hM₁]))
                          (le_trans (le_add_of_nonneg_right (by positivity [hCdu_nn, hcu_nn]))
                            (le_trans (le_add_of_nonneg_right (by positivity [hCdu_nn, hcu_nn, hCδ_pos]))
                              (le_add_of_nonneg_right (by positivity [hCdu_nn]))))
                      exact (mul_le_mul_of_nonneg_left hη_le_δ0 (by positivity [hCWu_nn, hcu_nn])).trans
                        ((mul_le_mul_of_nonneg_right hle hδ₀_pos.le).trans hδ0_en1)
                    · have hη2 : η ^ 2 ≤ δ₀ := (by rw [sq]; exact (mul_le_mul_of_nonneg_left hη_1 hη0.le).trans (by rw [mul_one]) : η ^ 2 ≤ η).trans hη_le_δ0
                      have hb : CWu ^ 2 * δ₀ ≤ 1 / 8 :=
                        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg Cdu)) hδ₀_pos.le).trans hδ0_en2
                      have h := (mul_le_mul_of_nonneg_left hη2 (sq_nonneg CWu)).trans hb
                      linarith only [h]
                    · have hCδ_le : Cδ ≤ Cδ + (1 + LprojP₁) * G + 1 :=
                        le_trans (le_add_of_nonneg_right (mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le))
                          (le_add_of_nonneg_right zero_le_one)
                      have hRδ1 : Rδ ≤ 1 := hRδ_le_δ0.trans ((mul_le_mul_of_nonneg_right hCδ_le hδ₀_pos.le).trans hδ0_d1)
                      have hRδ2 : Rδ ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_mul hRδ1 hRδ1 (mul_pos hCδ_pos hs_pos).le zero_le_one).trans (by norm_num)
                      have hle : 8 * Cdu ^ 2 * cu ^ 2 ≤ 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 :=
                        le_trans (le_add_of_nonneg_left (by positivity [sp.hM₁, hCWu_nn, hcu_nn]))
                          (le_trans (le_add_of_nonneg_right (by positivity [hCdu_nn, hcu_nn, hCδ_pos]))
                            (le_add_of_nonneg_right (by positivity [hCdu_nn])))
                      have hmul : 8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η ≤ 8 * Cdu ^ 2 * cu ^ 2 * δ₀ := by
                        calc 8 * Cdu ^ 2 * cu ^ 2 * Rδ ^ 2 * η
                            ≤ 8 * Cdu ^ 2 * cu ^ 2 * 1 * δ₀ := mul_le_mul (mul_le_mul_of_nonneg_left hRδ2 (by positivity [hCdu_nn, hcu_nn])) hη_le_δ0 hη0.le (by positivity [hCdu_nn, hcu_nn])
                          _ = 8 * Cdu ^ 2 * cu ^ 2 * δ₀ := by rw [mul_one]
                      exact hmul.trans ((mul_le_mul_of_nonneg_right hle hδ₀_pos.le).trans hδ0_en1)
                    · have hη2 : η ^ 2 ≤ δ₀ := (by rw [sq]; exact (mul_le_mul_of_nonneg_left hη_1 hη0.le).trans (by rw [mul_one]) : η ^ 2 ≤ η).trans hη_le_δ0
                      have hb : Cdu ^ 2 * δ₀ ≤ 1 / 8 :=
                        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg CWu)) hδ₀_pos.le).trans hδ0_en2
                      have h := (mul_le_mul_of_nonneg_left hη2 (sq_nonneg Cdu)).trans hb
                      linarith only [h]
                    · have hle : 2 * Cdu * cu * Cδ ≤ 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 :=
                        le_trans (le_add_of_nonneg_left (by positivity [sp.hM₁, hCWu_nn, hCdu_nn, hcu_nn]))
                          (le_add_of_nonneg_right (by positivity [hCdu_nn]))
                      exact (mul_le_mul_of_nonneg_left hRδ_le_δ0 (by positivity [hCdu_nn, hcu_nn])).trans (by
                        rw [show 2 * Cdu * cu * (Cδ * δ₀) = 2 * Cdu * cu * Cδ * δ₀ by ring]
                        exact (mul_le_mul_of_nonneg_right hle hδ₀_pos.le).trans hδ0_en1)
                    · have hle : 8 * Cdu ^ 2 ≤ 4 * M₁ ^ 4 + 8 * CWu ^ 2 * cu ^ 2 + 8 * Cdu ^ 2 * cu ^ 2 + 2 * Cdu * cu * Cδ + 8 * Cdu ^ 2 :=
                        le_add_of_nonneg_left (by positivity [sp.hM₁, hCWu_nn, hCdu_nn, hcu_nn, hCδ_pos])
                      exact (mul_le_mul_of_nonneg_left hη_le_δ0 (by positivity [hCdu_nn])).trans
                        (((mul_le_mul_of_nonneg_right hle hδ₀_pos.le).trans hδ0_en1).trans (by linarith only [sp.hκ]))
                  have hdEj : TheoryLab.Support.martingaleSum dE (j + 1) (TheoryLab.Support.pref (j + 1) (by omega) ω) =
                      TheoryLab.Support.martingaleSum dE j (TheoryLab.Support.pref j (by omega) ω) +
                      2 * inner ℝ (uW j)
                        (η • sh.ξ (ω ⟨j, by omega⟩) + WuAt j (TheoryLab.Support.pref j (by omega) ω) (ω ⟨j, by omega⟩)) := by
                    rw [hpref_snoc j (by omega), TheoryLab.Support.martingaleSum_snoc, huW_eq j (by omega)]
                    congr 1
                    have hlt : j < K := by omega
                    simp only [dE, hgj, hlt, and_self, ↓reduceIte]
                    congr 2; dsimp [WuAt]; abel
                  rw [← huW_eq (j + 1) (by omega)]
                  rw [← huW_eq j (by omega)] at hprevj
                  rw [Finset.sum_range_succ, hdEj]; push_cast
                  have hadd := add_le_add hprevj hs_e
                  have hlhs : ‖uW (j + 1)‖ ^ 2 - ‖uW 0‖ ^ 2 =
                      (‖uW j‖ ^ 2 - ‖uW 0‖ ^ 2) + (‖uW (j + 1)‖ ^ 2 - ‖uW j‖ ^ 2) := by abel
                  have hrhs : (-(κ * η * ∑ x ∈ Finset.range j, ‖uW x‖ ^ 2) +
                        TheoryLab.Support.martingaleSum dE j (TheoryLab.Support.pref j (by omega) ω) +
                        (4 * Cξ ^ 2 + 3) * (j : ℝ) * η ^ 2) +
                      (-(κ * η * ‖uW j‖ ^ 2) +
                        2 * inner ℝ (uW j) (η • sh.ξ (ω ⟨j, by omega⟩) + WuAt j (TheoryLab.Support.pref j (by omega) ω) (ω ⟨j, by omega⟩)) +
                        (4 * Cξ ^ 2 + 3) * η ^ 2) =
                      -(κ * η * (∑ x ∈ Finset.range j, ‖uW x‖ ^ 2 + ‖uW j‖ ^ 2)) +
                        (TheoryLab.Support.martingaleSum dE j (TheoryLab.Support.pref j (by omega) ω) +
                          2 * inner ℝ (uW j) (η • sh.ξ (ω ⟨j, by omega⟩) + WuAt j (TheoryLab.Support.pref j (by omega) ω) (ω ⟨j, by omega⟩))) +
                        (4 * Cξ ^ 2 + 3) * ((j : ℝ) + 1) * η ^ 2 := by
                    ring
                  rw [hlhs, ← hrhs]; exact hadd
              exact hstep_sum (m + 1) le_rfl
            have hV_eq : TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) =
                αE ^ 2 * η ^ 2 * ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2 := by
              have hv : ∀ r (hr : r ≤ m + 1),
                  TheoryLab.Support.predictVarSum αEf r (TheoryLab.Support.pref r (by omega) ω) =
                    αE ^ 2 * η ^ 2 * ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2 := by
                intro r
                induction r with
                | zero => intro _; simp [TheoryLab.Support.predictVarSum]
                | succ j ihj =>
                  intro hj
                  rw [hpref_snoc j (by omega), TheoryLab.Support.predictVarSum_snoc, ihj (by omega), Finset.sum_range_succ]
                  have hgj := hprev j (by omega)
                  have hlt : j < K := by omega
                  rw [huW_eq j (by omega)]
                  simp only [αEf, hgj, hlt, and_self, ↓reduceIte]; ring
              exact hv (m + 1) le_rfl
            have hgoodE : TheoryLab.Support.martingaleSum dE (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
                (lamE / 2) * TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) ≤ 1 := by
              have hnot : ¬ (lamE ≤ lamE * TheoryLab.Support.martingaleSum dE (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
                  (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)) :=
                fun h => hnE ⟨⟨m + 1, by omega⟩, h⟩
              push_neg at hnot
              have hlam_pos : 0 < lamE := div_pos hAE_pos hη0
              have hm := mul_le_mul_of_nonneg_left hnot.le (inv_nonneg.mpr hlam_pos.le)
              calc _ = lamE⁻¹ * (lamE * TheoryLab.Support.martingaleSum dE (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
                    (lamE ^ 2 / 2) * TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)) := by
                    field_simp
                _ ≤ lamE⁻¹ * lamE := hm
                _ = 1 := inv_mul_cancel₀ hlam_pos.ne'
            have hlamV : (lamE / 2) * TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) =
                (κ / 2) * η * ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2 := by
              rw [hV_eq]; dsimp [lamE]; rw [hdef_AE]; field_simp
            have hu0_zero : uW 0 = 0 := by
              have hz0 : ∃ t ∈ Set.Icc 0 T, ‖z 0 - z t‖ < ρ := ⟨0, ⟨le_rfl, sp.hT.le⟩, by simpa using sp.hρ⟩
              have hpz : projP (z 0) = z 0 := sp.hprojP_id (z 0) hz0 (sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩)
              rw [huW_eq 0 (Nat.zero_le K)]
              simp [uAt, shd, zpAt, traj, momTraj, shadowParam, sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩, matVec]
            rw [hu0_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at htel
            have htime : ((m + 1 : ℕ) : ℝ) * η ^ 2 ≤ T :=
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (sq_nonneg η)).trans hKη
            have hsum_le : (κ / 2) * η * ∑ j ∈ Finset.range (m + 1),
                ‖uW j‖ ^ 2 ≤ (4 * Cξ ^ 2 + 3) * T + 1 := by
              have ht := mul_le_mul_of_nonneg_left htime (by positivity [sh.hCξ_nn] : 0 ≤ 4 * Cξ ^ 2 + 3)
              have hrew : (4 * Cξ ^ 2 + 3) * (((m + 1 : ℕ) : ℝ) * η ^ 2) = (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 := by ring
              set uM := ‖uAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ^ 2
              set S := ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2
              set M := TheoryLab.Support.martingaleSum dE (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)
              set V := (lamE / 2) * TheoryLab.Support.predictVarSum αEf (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)
              have htel' : uM + (κ * η * S - V) ≤ (M - V) + (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
                have h := add_le_add_right htel (κ * η * S - V)
                have hr : -(κ * η * S) + M + (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 + (κ * η * S - V) =
                    (M - V) + (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 := by abel
                linarith only [h, hr]
              have hhalf : κ * η * S - V = (κ / 2) * η * S := by
                rw [hlamV, show κ * η * S = (κ / 2) * η * S + (κ / 2) * η * S by rw [← add_mul, ← add_mul, add_halves]]
                exact add_sub_cancel_right _ _
              rw [hhalf] at htel'
              calc (κ / 2) * η * S
                  ≤ uM + (κ / 2) * η * S := le_add_of_nonneg_left (sq_nonneg _)
                _ ≤ (M - V) + (4 * Cξ ^ 2 + 3) * ((m + 1 : ℕ) : ℝ) * η ^ 2 := htel'
                _ ≤ 1 + (4 * Cξ ^ 2 + 3) * T := add_le_add hgoodE (by rw [← hrew]; exact ht)
                _ = (4 * Cξ ^ 2 + 3) * T + 1 := add_comm _ _
            have hCE_eq : CE / η = ((4 * Cξ ^ 2 + 3) * T + 1) / ((κ / 2) * η) := by
              rw [hdef_CE]; field_simp; ring
            rw [hCE_eq, le_div_iff₀ (by positivity [sp.hκ, hη0]), mul_comm]
            exact hsum_le
          -- 3) Fast residual bound: `‖r_{m+1}‖ ≤ Rr`.
          have hr1 : ‖Φ (shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)) - y‖ ≤ Rr := by
            let rSeq : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
              if hj : j ≤ m + 1 then Φ (shd j (TheoryLab.Support.pref j (by omega) ω)) - y else 0
            let fSeq : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
              if hj : j ≤ m then
                let pj := TheoryLab.Support.pref j (by omega) ω
                let pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
                let rj := Φ (shd j pj) - y
                let rj1 := Φ (shd (j + 1) pj1) - y
                rj1 - matVec (1 - η • Kstar j) rj
              else 0
            have hr0 : rSeq 0 = 0 := by
              simp [rSeq, shd, traj, momTraj, shadowParam, sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩]
            have hr_rec : ∀ j ≤ m, rSeq (j + 1) = matVec (1 - η • Kstar j) (rSeq j) + fSeq j := fun j hj => by
              simp only [rSeq, fSeq, show j + 1 ≤ m + 1 by omega, show j ≤ m + 1 by omega, hj, ↓reduceDIte]
              abel
            have hunroll : rSeq (m + 1) = ∑ j ∈ Finset.range (m + 1),
                matVec (detTrans Kstar η (j + 1) (m + 1)) (fSeq j) := by
              have h := linear_rec_unroll Kstar η
                (fun j => if j ≤ m then fSeq j else rSeq (j + 1) - matVec (1 - η • Kstar j) (rSeq j))
                rSeq hr0 (fun j => by by_cases hjm : j ≤ m <;> [simp [hjm, hr_rec j hjm]; simp [hjm]]) (m + 1)
              rw [h]; refine Finset.sum_congr rfl fun j hj => ?_
              have hle : j ≤ m := by have := Finset.mem_range.mp hj; omega
              simp [hle]
            -- Split `fSeq j` into martingale `W_r(j)` and deterministic remainder `R_r(j)`.
            let WSeq : ℕ → EuclideanSpace ℝ (Fin N) := fun j =>
              if hj : j ≤ m then
                -(η • fderiv ℝ Φ (shdW j)
                  (gNW j))
              else 0
            let RSeq : ℕ → EuclideanSpace ℝ (Fin N) := fun j => fSeq j - WSeq j
            have hR_le : ∀ j ≤ m, ‖RSeq j‖ ≤ η * (LKm * Rz * Rr + Cr0 * (Rδ ^ 2 + η)) := fun j hj => by
              have hgj := hprev j hj
              have hg_j := hgood_geom j (by omega) _ hgj
              have hn_j := hgood_noise j (by omega) _ (ω ⟨j, by omega⟩) hgj
              set pj := TheoryLab.Support.pref j (by omega) ω
              set pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
              have htr1 : traj (j + 1) pj1 = momStep Φ y sh.B sh.ξ η β (traj j pj) (ω ⟨j, by omega⟩) := by
                dsimp only [pj1, traj]; rw [hpref_snoc j (by omega)]; exact momTraj_snoc _ _ _ _ _ _ _ _ _ _ _
              set g := gradAdj Φ (matVec (sh.B (ω ⟨j, by omega⟩)) (Φ (traj j pj).1 - y) - sh.ξ (ω ⟨j, by omega⟩)) (traj j pj).1
              have hsh1 : shd (j + 1) pj1 = shd j pj - η • g := by
                dsimp [shd]; rw [htr1]; exact shadowParam_step _ _ _ η β hβ1.ne
              have hθt1_tube : ∃ t ∈ Set.Icc 0 T, ‖shd (j + 1) pj1 - z t‖ < ρ := by
                refine ⟨(j : ℝ) * η ^ 2, ⟨by positivity,
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩, ?_⟩
                rw [hsh1]
                have htri : ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖ ≤
                    ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := by
                  rw [show (shd j pj - η • g) - z ((j : ℝ) * η ^ 2) =
                    (shd j pj - zpAt j pj) + (zpAt j pj - z ((j : ℝ) * η ^ 2)) + -(η • g) by abel]
                  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
                    (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
                have : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
                  have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                  have t2 : Rz ≤ Cz * δ₀ := mul_le_mul_of_nonneg_left hs_le hCz_pos.le
                  have t3 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
                  have t4 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
                  calc Rδ + Rz + η * G
                      ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ := add_le_add (add_le_add t1 t2) t3
                    _ ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right t4
                    _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
                calc ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖
                    ≤ ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := htri
                  _ ≤ Rδ + Rz + η * G := add_le_add (add_le_add hg_j.2.2.1 hg_j.2.2.2.1) (mul_le_mul_of_nonneg_left hn_j.2.2.1 hη0.le)
                  _ ≤ δ₀ * Dsum := this
                  _ < ρ := hδ0_ρ
              have hres0 : ‖(Φ (shd (j + 1) pj1) - y) -
                    matVec (1 - η • ntkMatrix Φ (zpAt j pj)) (Φ (shd j pj) - y) +
                    η • fderiv ℝ Φ (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))‖ ≤
                  Cr0 * η * (‖shd j pj - zpAt j pj‖ ^ 2 + η) := by
                rw [hdef_Cr0, hdef_Mf]
                exact step_decomp_residual_local sp hη0.le hη_1 hcm_nn hn_j.2.2.1
                  hg_j.2.2.2.2.1 hg_j.2.2.2.2.2.1 hθt1_tube hsh1
                  hg_j.2.2.2.2.2.2.2.2.2.2.2.1 hn_j.1 hg_j.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hsplitR : RSeq j =
                  ((Φ (shd (j + 1) pj1) - y) - matVec (1 - η • ntkMatrix Φ (zpAt j pj)) (Φ (shd j pj) - y) +
                    η • fderiv ℝ Φ (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))) +
                  η • matVec (Kstar j - ntkMatrix Φ (zpAt j pj)) (Φ (shd j pj) - y) := by
                simp only [RSeq, fSeq, WSeq, hj, ↓reduceDIte, hshdW_eq j (by omega), hgNW_eq j (by omega)]
                rw [matVec_sub, matVec_one, matVec_smul, matVec_sub, matVec_one, matVec_smul,
                  matVec_sub, smul_sub]
                abel
              rw [hsplitR]
              have hnt : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
              have hKdiff : frobNorm (Kstar j - ntkMatrix Φ (zpAt j pj)) ≤ LKm * Rz := by
                have h := frobNorm_ntkMatrix_sub_le sp (x₁ := z ((j : ℝ) * η ^ 2)) (x₂ := zpAt j pj)
                  ⟨(j : ℝ) * η ^ 2, hnt, by simpa using sp.hρ⟩ (sp.hprojP_inTube _ hg_j.2.2.2.2.2.1)
                rw [norm_sub_rev, ← hdef_LKm] at h
                exact h.trans (mul_le_mul_of_nonneg_left hg_j.2.2.2.1 hLKm_nn)
              have ht1 : ‖(Φ (shd (j + 1) pj1) - y) - matVec (1 - η • ntkMatrix Φ (zpAt j pj)) (Φ (shd j pj) - y) +
                  η • fderiv ℝ Φ (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))‖ ≤ Cr0 * η * (Rδ ^ 2 + η) := by
                refine hres0.trans ?_
                have hsq : ‖shd j pj - zpAt j pj‖ ^ 2 ≤ Rδ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_j.2.2.1 2
                exact mul_le_mul_of_nonneg_left (add_le_add hsq le_rfl) (mul_nonneg hCr0_nn hη0.le)
              have ht2 : ‖η • matVec (Kstar j - ntkMatrix Φ (zpAt j pj)) (Φ (shd j pj) - y)‖ ≤
                  η * (LKm * Rz * Rr) := by
                rw [norm_smul, Real.norm_of_nonneg hη0.le]
                exact mul_le_mul_of_nonneg_left ((norm_matVec_le_frobNorm_mul _ _).trans
                  (mul_le_mul hKdiff hg_j.2.1 (norm_nonneg _) (by positivity [hLKm_nn, hCz_pos]))) hη0.le
              exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
            have hM_part : ‖∑ j ∈ Finset.range (m + 1), matVec (detTrans Kstar η (j + 1) (m + 1)) (WSeq j)‖ ≤
                (Cr / 2) * s := by
              have hth : 0 ≤ tR ∧
                  2 * Real.exp (-(tR ^ 2 / (2 * (Vr * η)))) ≤ η / (6 * (N : ℝ) * ((K : ℝ) + 1)) ∧
                  tR ≤ Real.sqrt (2 * Vr * (Lcr + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
                dsimp only [tR]; rw [hdef_Lcr]
                exact azuma_threshold_bound sp.hT hVr_pos hN_pos hη0 hη_q hK_le
              refine (norm_le_sqrt_mul_of_coord_le hth.1 fun i => ?_).trans ?_
              · have hcoord : (∑ j ∈ Finset.range (m + 1), matVec (detTrans Kstar η (j + 1) (m + 1)) (WSeq j)) i =
                    TheoryLab.Support.martingaleSum (dR (m + 1) i) (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) := by
                  have hc : ∀ r (hr : r ≤ m + 1),
                      (∑ j ∈ Finset.range r, matVec (detTrans Kstar η (j + 1) (m + 1)) (WSeq j)) i =
                        TheoryLab.Support.martingaleSum (dR (m + 1) i) r (TheoryLab.Support.pref r (by omega) ω) := by
                    intro r
                    induction r with
                    | zero => intro _; simp [TheoryLab.Support.martingaleSum]
                    | succ j ihj =>
                      intro hj
                      rw [Finset.sum_range_succ, hpref_snoc j (by omega), TheoryLab.Support.martingaleSum_snoc,
                        PiLp.add_apply, ihj (by omega)]
                      have hgj := hprev j (by omega)
                      have hjm : j ≤ m := by omega
                      have hlt : j < m + 1 := by omega
                      simp [dR, WSeq, hgj, hjm, hlt, hk, hshdW_eq j (by omega), hgNW_eq j (by omega)]
                  exact hc (m + 1) le_rfl
                rw [hcoord]
                by_contra hgt; push_neg at hgt
                exact hnR ⟨(⟨m + 1, by omega⟩, i), hgt.le⟩
              · have := mul_le_mul_of_nonneg_left hth.2.2 (Real.sqrt_nonneg N)
                have hCr_half : Real.sqrt N * Real.sqrt (2 * Vr * (Lcr + 3)) ≤ Cr / 2 := by
                  rw [show Cr / 2 = Real.sqrt N * Real.sqrt (2 * Vr * (Lcr + 3)) + 1 / 2 by rw [hdef_Cr]; rw [add_div, mul_assoc, mul_div_cancel_left₀ _ (by norm_num)]]
                  exact le_add_of_nonneg_right (by norm_num)
                rw [← mul_assoc] at this
                exact this.trans (mul_le_mul_of_nonneg_right hCr_half hs_pos.le)
            have hD_part : ‖∑ j ∈ Finset.range (m + 1), matVec (detTrans Kstar η (j + 1) (m + 1)) (RSeq j)‖ ≤
                (Cr / 2) * s := by
              calc _ ≤ ∑ j ∈ Finset.range (m + 1), ‖matVec (detTrans Kstar η (j + 1) (m + 1)) (RSeq j)‖ := norm_sum_le _ _
                _ ≤ ∑ j ∈ Finset.range (m + 1), (1 - η * κ) ^ (m + 1 - (j + 1)) * (η * (LKm * Rz * Rr + Cr0 * (Rδ ^ 2 + η))) := by
                    refine Finset.sum_le_sum fun j hj => ?_
                    have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
                    exact (norm_matVec_detTrans_le sp.hκ hη0.le hη_M1
                      (fun r hr => hKstar_spd r (by omega)) (fun r hr => hKstar_lo r (by omega))
                      (fun r hr => hKstar_hi r (by omega)) (j + 1) (RSeq j) (m + 1) hk (by omega)).trans
                      (mul_le_mul_of_nonneg_left (hR_le j hjm) (pow_nonneg (sub_nonneg.mpr hηκ_le1) _))
                _ = (∑ j ∈ Finset.range (m + 1), (1 - η * κ) ^ (m - j)) * η * (LKm * Rz * Rr + Cr0 * (Rδ ^ 2 + η)) := by
                    rw [← Finset.sum_mul, ← mul_assoc]; congr 2
                    refine Finset.sum_congr rfl fun j _ => by rw [Nat.succ_sub_succ]
                _ ≤ (η * κ)⁻¹ * η * (LKm * Rz * Rr + Cr0 * (Rδ ^ 2 + η)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                      (TheoryLab.Support.geom_rev_sum_le_inv hηκ_pos hηκ_le1 (m + 1)) hη0.le)
                      (add_nonneg (mul_nonneg (mul_nonneg hLKm_nn (mul_pos hCz_pos hs_pos).le) (mul_pos hCr_pos hs_pos).le) (mul_nonneg hCr0_nn (add_nonneg (sq_nonneg Rδ) hη0.le)))
                _ = κ⁻¹ * (LKm * Rz * Rr + Cr0 * (Rδ ^ 2 + η)) := by field_simp
                _ ≤ (Cr / 4) * s + (Cr / 4) * s := by
                    have h1 : κ⁻¹ * (LKm * Rz * Rr) ≤ (Cr / 4) * s := by
                      have : LKm * Rz ≤ κ / 4 := by
                        dsimp [Rz]; rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left hs_le (mul_nonneg hLKm_nn hCz_pos.le)).trans hδ0_K
                      have hm := mul_le_mul_of_nonneg_right this (mul_pos hCr_pos hs_pos).le
                      calc κ⁻¹ * (LKm * Rz * Rr) ≤ κ⁻¹ * ((κ / 4) * Rr) := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr sp.hκ.le)
                        _ = (Cr / 4) * s := by dsimp [Rr]; field_simp [sp.hκ.ne']
                    have h2 : κ⁻¹ * (Cr0 * (Rδ ^ 2 + η)) ≤ (Cr / 4) * s := by
                      have hs2_le : Rδ ^ 2 + η ≤ (Cδ ^ 2 + 1) * δ₀ * s := by
                        dsimp [Rδ]
                        have h1 : (Cδ * s) ^ 2 ≤ Cδ ^ 2 * δ₀ * s := by
                          have := mul_le_mul_of_nonneg_right hs_le (mul_nonneg (sq_nonneg Cδ) hs_pos.le)
                          rwa [show s * (Cδ ^ 2 * s) = (Cδ * s) ^ 2 by ring,
                            show δ₀ * (Cδ ^ 2 * s) = Cδ ^ 2 * δ₀ * s by ring] at this
                        have h2 : η ≤ δ₀ * s := by
                          have hη_s2 : η ≤ s ^ 2 := by
                            rw [hs_sq]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_ge1 hη0.le
                          have hs2_ds : s ^ 2 ≤ δ₀ * s := by
                            rw [sq]; exact mul_le_mul_of_nonneg_right hs_le hs_pos.le
                          exact hη_s2.trans hs2_ds
                        exact (add_le_add h1 h2).trans_eq (by rw [add_mul, one_mul, add_mul])
                      have hm := mul_le_mul_of_nonneg_left hs2_le (mul_nonneg (inv_nonneg.mpr sp.hκ.le) hCr0_nn)
                      calc κ⁻¹ * (Cr0 * (Rδ ^ 2 + η))
                          = κ⁻¹ * Cr0 * (Rδ ^ 2 + η) := by ring
                        _ ≤ κ⁻¹ * Cr0 * ((Cδ ^ 2 + 1) * δ₀ * s) := hm
                        _ = (κ⁻¹ * Cr0 * (Cδ ^ 2 + 1) * δ₀) * s := by ring
                        _ ≤ (Cr / 4) * s := mul_le_mul_of_nonneg_right hδ0_res hs_pos.le
                    rw [mul_add]; exact add_le_add h1 h2
                _ = (Cr / 2) * s := by ring
            have hsum_eq : rSeq (m + 1) =
                (∑ j ∈ Finset.range (m + 1), matVec (detTrans Kstar η (j + 1) (m + 1)) (WSeq j)) +
                (∑ j ∈ Finset.range (m + 1), matVec (detTrans Kstar η (j + 1) (m + 1)) (RSeq j)) := by
              rw [hunroll, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by
                rw [← matVec_map_add]; congr 1; dsimp [RSeq]; abel
            have : ‖rSeq (m + 1)‖ ≤ Rr := by
              rw [hsum_eq]; exact (norm_add_le _ _).trans ((add_le_add hM_part hD_part).trans_eq (by dsimp [Rr]; rw [← add_mul, add_halves]))
            simpa [rSeq] using this
          -- 4) Normal-offset bound: `‖δ_{m+1}‖ ≤ Rδ`.
          have hδ1 : ‖shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
              zpAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ≤ Rδ := by
            set pm1 := TheoryLab.Support.pref (m + 1) hk ω
            have htr1 : traj (m + 1) pm1 = momStep Φ y sh.B sh.ξ η β (traj m (TheoryLab.Support.pref m (by omega) ω)) (ω ⟨m, hk⟩) := by
              dsimp only [pm1, traj]; rw [hpref_snoc m hk]; exact momTraj_snoc _ _ _ _ _ _ _ _ _ _ _
            set g := gradAdj Φ (matVec (sh.B (ω ⟨m, hk⟩)) (Φ (traj m (TheoryLab.Support.pref m (by omega) ω)).1 - y) - sh.ξ (ω ⟨m, hk⟩))
              (traj m (TheoryLab.Support.pref m (by omega) ω)).1
            have hsh1 : shd (m + 1) pm1 = shd m (TheoryLab.Support.pref m (by omega) ω) - η • g := by
              dsimp [shd]; rw [htr1]; exact shadowParam_step _ _ _ η β hβ1.ne
            have hθt1_t : ∃ t ∈ Set.Icc 0 T, ‖shd (m + 1) pm1 - z t‖ < ρ := by
              refine ⟨(m : ℝ) * η ^ 2, ⟨by positivity,
                (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩, ?_⟩
              rw [hsh1]
              have htri : ‖(shd m (TheoryLab.Support.pref m (by omega) ω) - η • g) - z ((m : ℝ) * η ^ 2)‖ ≤
                  ‖shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ +
                  ‖zpAt m (TheoryLab.Support.pref m (by omega) ω) - z ((m : ℝ) * η ^ 2)‖ + η * ‖g‖ := by
                rw [show (shd m (TheoryLab.Support.pref m (by omega) ω) - η • g) - z ((m : ℝ) * η ^ 2) =
                  (shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)) +
                  (zpAt m (TheoryLab.Support.pref m (by omega) ω) - z ((m : ℝ) * η ^ 2)) + -(η • g) by abel]
                exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
                  (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
              have : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
                have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                have t2 : Rz ≤ Cz * δ₀ := mul_le_mul_of_nonneg_left hs_le hCz_pos.le
                have t3 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
                have t4 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
                calc Rδ + Rz + η * G
                    ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ := add_le_add (add_le_add t1 t2) t3
                  _ ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right t4
                  _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
              calc ‖(shd m (TheoryLab.Support.pref m (by omega) ω) - η • g) - z ((m : ℝ) * η ^ 2)‖
                  ≤ ‖shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ +
                    ‖zpAt m (TheoryLab.Support.pref m (by omega) ω) - z ((m : ℝ) * η ^ 2)‖ + η * ‖g‖ := htri
                _ ≤ Rδ + Rz + η * G := add_le_add (add_le_add hgm.2.2.1 hgm.2.2.2.1) (mul_le_mul_of_nonneg_left hnm.2.2.1 hη0.le)
                _ ≤ δ₀ * Dsum := this
                _ < ρ := hδ0_ρ
            have hδ_crude : ‖shd (m + 1) pm1 - zpAt (m + 1) pm1‖ ≤ Rδ + (1 + LprojP₁) * G * η := by
              have hstep_n : ‖shd (m + 1) pm1 - shd m (TheoryLab.Support.pref m (by omega) ω)‖ ≤ G * η := by
                rw [hsh1, show shd m _ - η • g - shd m _ = -(η • g) by abel, norm_neg, norm_smul,
                  Real.norm_of_nonneg hη0.le]
                exact (mul_le_mul_of_nonneg_left hnm.2.2.1 hη0.le).trans_eq (mul_comm _ _)
              have hzp_lip : ‖zpAt (m + 1) pm1 - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ ≤ LprojP₁ * (G * η) :=
                (sp.hprojP_lip _ _ hθt1_t hgm.2.2.2.2.2.1).trans
                  (mul_le_mul_of_nonneg_left hstep_n sp.hLprojP₁)
              have htri : ‖shd (m + 1) pm1 - zpAt (m + 1) pm1‖ ≤
                  ‖shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ +
                  ‖shd (m + 1) pm1 - shd m (TheoryLab.Support.pref m (by omega) ω)‖ +
                  ‖zpAt (m + 1) pm1 - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ := by
                rw [show shd (m + 1) pm1 - zpAt (m + 1) pm1 =
                  (shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)) +
                  (shd (m + 1) pm1 - shd m (TheoryLab.Support.pref m (by omega) ω)) -
                  (zpAt (m + 1) pm1 - zpAt m (TheoryLab.Support.pref m (by omega) ω)) by abel, sub_eq_add_neg]
                exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_neg]))
              calc ‖shd (m + 1) pm1 - zpAt (m + 1) pm1‖
                  ≤ ‖shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ +
                    ‖shd (m + 1) pm1 - shd m (TheoryLab.Support.pref m (by omega) ω)‖ +
                    ‖zpAt (m + 1) pm1 - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ := htri
                _ ≤ Rδ + G * η + LprojP₁ * (G * η) := add_le_add (add_le_add hgm.2.2.1 hstep_n) hzp_lip
                _ = Rδ + (1 + LprojP₁) * G * η := by rw [add_assoc, add_mul, one_mul, add_mul, mul_assoc]
            have hδ_sm1 : M₂ * ‖shd (m + 1) pm1 - zpAt (m + 1) pm1‖ ≤ Real.sqrt κ / 2 := by
              have h1 : Rδ + (1 + LprojP₁) * G * η ≤ (Cδ + (1 + LprojP₁) * G + 1) * δ₀ := by
                have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                have t2 : (1 + LprojP₁) * G * η ≤ (1 + LprojP₁) * G * δ₀ :=
                  mul_le_mul_of_nonneg_left hη_le_δ0 (mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le)
                calc Rδ + (1 + LprojP₁) * G * η
                    ≤ Cδ * δ₀ + (1 + LprojP₁) * G * δ₀ := add_le_add t1 t2
                  _ ≤ Cδ * δ₀ + (1 + LprojP₁) * G * δ₀ + δ₀ := le_add_of_nonneg_right hδ₀_pos.le
                  _ = (Cδ + (1 + LprojP₁) * G + 1) * δ₀ := by ring
              exact (mul_le_mul_of_nonneg_left (hδ_crude.trans h1) sp.hM₂).trans (by rw [← mul_assoc]; exact hδ0_small)
            exact (delta_vs_res_bounds sp hθt1_t hδ_sm1).1.trans
              (by dsimp [Rδ, Rr]; rw [hdef_Cδ, mul_assoc]; exact mul_le_mul_of_nonneg_left hr1 (div_nonneg (by norm_num) (Real.sqrt_nonneg κ)))
          -- 5) Slow-fiber tracking bound via Lyapunov corrector + Abel summation + discrete Grönwall!
          have hz1 : ‖zpAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) - z (((m + 1 : ℕ) : ℝ) * η ^ 2)‖ ≤ Rz := by
            let eZ : ℕ → ℝ := fun n =>
              if hn : n ≤ m + 1 then ‖zpAt n (TheoryLab.Support.pref n (by omega) ω) - z ((n : ℝ) * η ^ 2)‖ else 0
            let aZ : ℕ → ℝ := fun j =>
              if hj : j ≤ m then Ca * (η * ‖uW j‖ ^ 2 + η ^ 2) else 0
            have ha_nn : ∀ j < m + 1, 0 ≤ aZ j := fun j hj => by
              simp only [aZ, show j ≤ m by omega, ↓reduceDIte]; positivity [hCa_nn]
            have ha_sum : ∀ r ≤ m + 1, ∑ j ∈ Finset.range r, aZ j ≤ Ca * (CE + T) := fun r hr => by
              calc ∑ j ∈ Finset.range r, aZ j
                  = Ca * (η * ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2 + (r : ℝ) * η ^ 2) := by
                      calc ∑ j ∈ Finset.range r, aZ j
                          = ∑ j ∈ Finset.range r, (Ca * η * ‖uW j‖ ^ 2 + Ca * η ^ 2) := by
                              refine Finset.sum_congr rfl fun j hj => ?_
                              have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
                              simp [aZ, hjm]; ring
                        _ = Ca * (η * ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2 + (r : ℝ) * η ^ 2) := by
                              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                                Finset.card_range, nsmul_eq_mul]; ring
                _ ≤ Ca * (CE + T) := by
                    have hsum_u : η * ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2 ≤ CE := by
                      have hmono : ∑ j ∈ Finset.range r, ‖uW j‖ ^ 2 ≤
                          ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2 :=
                        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun _ _ _ => sq_nonneg _)
                      rw [← hen_eq (m + 1) le_rfl] at hmono
                      have := mul_le_mul_of_nonneg_left (hmono.trans hen1) hη0.le
                      rwa [mul_div_cancel₀ _ hη0.ne'] at this
                    have htr : (r : ℝ) * η ^ 2 ≤ T :=
                      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη
                    exact mul_le_mul_of_nonneg_left (add_le_add hsum_u htr) hCa_nn
            have hrec : ∀ r ≤ m + 1, eZ r ≤ Cbase * s + ∑ j ∈ Finset.range r, aZ j * eZ j := by
              intro r hr
              cases r with
              | zero =>
                have hz0 : ∃ t ∈ Set.Icc 0 T, ‖z 0 - z t‖ < ρ := ⟨0, ⟨le_rfl, sp.hT.le⟩, by simpa using sp.hρ⟩
                have hpz := sp.hprojP_id (z 0) hz0 (sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩)
                simp [eZ, zpAt, shd, traj, momTraj, shadowParam, hpz]; positivity
              | succ r' =>
                have hr'm : r' ≤ m := by omega
                have hen_r : ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 ≤ CE / η := by
                  have hmono : ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 ≤
                      ∑ j ∈ Finset.range (m + 1), ‖uW j‖ ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun _ _ _ => sq_nonneg _)
                  rw [← hen_eq (m + 1) le_rfl] at hmono
                  exact hmono.trans hen1
                have heta_u_sum : η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 ≤ CE := by
                  have := mul_le_mul_of_nonneg_left hen_r hη0.le
                  rwa [mul_div_cancel₀ _ hη0.ne'] at this
                have hr_time : ((r' + 1 : ℕ) : ℝ) * η ^ 2 ≤ T :=
                  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη
                -- Telescope `z_{r'+1} - z((r'+1)η²)` via `vecOuter_step_decomp` + `sum_linear_diff_by_parts`!
                let USeq : ℕ → Matrix (Fin N) (Fin N) ℝ := fun j =>
                  if hj : j ≤ r' + 1 then
                    let pj := TheoryLab.Support.pref j (by omega) ω
                    vecOuter (uAt j pj) (uAt j pj)
                  else 0
                let ΛLM : ℕ → Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin P) := fun j =>
                  if hj : j ≤ K then lyapCorrLM Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (hKstar_spd j hj)
                  else 0
                have hΛ_bd : ∀ j ≤ K, ∀ Y, ‖ΛLM j Y‖ ≤ CΛ * frobNorm Y := fun j hj Y => by
                  simp only [ΛLM, hj, ↓reduceDIte, lyapCorrLM, LinearMap.coe_mk, AddHom.coe_mk]
                  have hnt : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (sq_nonneg η)).trans hKη⟩
                  have h1 : ‖anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) Y)‖ ≤
                      CD * frobNorm (lyapInv (Kstar j) Y) := by
                    rw [hdef_CD]
                    exact norm_anisoDrift_le sp ⟨_, hnt, by simpa using sp.hρ⟩ (sp.hz_zero _ hnt) (lyapInv (Kstar j) Y)
                  have h2 := lyapInv_frobNorm_le (hKstar_spd j hj) sp.hκ (hKstar_lo j hj) (Y := Y)
                  calc _ ≤ CD * frobNorm (lyapInv (Kstar j) Y) := h1
                    _ ≤ CD * ((2 * κ)⁻¹ * frobNorm Y) := mul_le_mul_of_nonneg_left h2 hCD_nn
                    _ = CΛ * frobNorm Y := by rw [hdef_CΛ]; ring
                have hΛ_solve : ∀ j ≤ K, ∀ U, ΛLM j (Kstar j * U + U * Kstar j) =
                    anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) U := fun j hj U => by
                  simp only [ΛLM, hj, ↓reduceDIte, lyapCorrLM, LinearMap.coe_mk, AddHom.coe_mk]
                  rw [← lyapInv_eq_of_solve (hKstar_spd j hj) rfl]
                -- Exact 1-step decomposition of `z_{j+1} - z_j - (z((j+1)η²) - z(jη²))`.
                have hstep_z : ∀ j, ∀ hj : j ≤ r',
                    let pj := TheoryLab.Support.pref j (by omega) ω
                    let pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
                    let Kj := ntkMatrix Φ (zpAt j pj)
                    let detzj := zpAt (j + 1) pj1 - zpAt j pj - η • anisoDrift Φ (zpAt j pj) Kj (USeq j) +
                      η • fderiv ℝ projP (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))
                    let detUj := (USeq (j + 1) - USeq j) + η • (Kj * USeq j + USeq j * Kj) -
                      η ^ 2 • SigmaM - MUAt j pj (ω ⟨j, by omega⟩)
                    let eulj := η ^ 2 • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) SigmaM) -
                      (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2))
                    (zpAt (j + 1) pj1 - z (((j + 1 : ℕ) : ℝ) * η ^ 2)) -
                      (zpAt j pj - z ((j : ℝ) * η ^ 2)) =
                      (-(η • fderiv ℝ projP (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩)))) +
                      ΛLM j (MUAt j pj (ω ⟨j, by omega⟩)) +
                      ΛLM j (USeq j - USeq (j + 1)) +
                      ΛLM j detUj +
                      detzj +
                      eulj +
                      η • (anisoDrift Φ (zpAt j pj) Kj (USeq j) -
                        anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j)) +
                      η • ΛLM j ((Kstar j - Kj) * USeq j + USeq j * (Kstar j - Kj)) := by
                  intro j hj
                  set pj := TheoryLab.Support.pref j (by omega) ω
                  set pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
                  set Kj := ntkMatrix Φ (zpAt j pj)
                  have hlin_u : η • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j) =
                      η • ΛLM j ((Kstar j - Kj) * USeq j + USeq j * (Kstar j - Kj)) +
                      η • ΛLM j (Kj * USeq j + USeq j * Kj) := by
                    rw [← smul_add, ← map_add, ← hΛ_solve j (by omega) (USeq j)]
                    congr 2; noncomm_ring
                  have hlyap_eq : η • ΛLM j (Kj * USeq j + USeq j * Kj) =
                      ΛLM j (USeq j - USeq (j + 1)) +
                      η ^ 2 • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) SigmaM) +
                      ΛLM j (MUAt j pj (ω ⟨j, by omega⟩)) +
                      ΛLM j ((USeq (j + 1) - USeq j) + η • (Kj * USeq j + USeq j * Kj) -
                        η ^ 2 • SigmaM - MUAt j pj (ω ⟨j, by omega⟩)) := by
                    rw [← map_smul, show η ^ 2 • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j)
                        (lyapInv (Kstar j) SigmaM) = ΛLM j (η ^ 2 • SigmaM) by
                      simp [ΛLM, show j ≤ K by omega, lyapCorrLM, map_smul]]
                    rw [← map_add, ← map_add, ← map_add]
                    congr 1; abel
                  rw [hlyap_eq] at hlin_u
                  have hsub_u : η • anisoDrift Φ (zpAt j pj) Kj (USeq j) =
                      η • (anisoDrift Φ (zpAt j pj) Kj (USeq j) -
                        anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j)) +
                      η • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j) := by
                    rw [smul_sub]; abel
                  rw [hlin_u] at hsub_u
                  calc _ = (zpAt (j + 1) pj1 - zpAt j pj - η • anisoDrift Φ (zpAt j pj) Kj (USeq j) +
                          η • fderiv ℝ projP (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))) +
                        (-(η • fderiv ℝ projP (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩)))) +
                        η • anisoDrift Φ (zpAt j pj) Kj (USeq j) -
                        (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2)) := by abel
                    _ = _ := by rw [hsub_u]; abel
                -- Sum `hstep_z` from `0` to `r'`, noting `z_0 - z(0) = 0`.
                have htel_z : zpAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) -
                    z (((r' + 1 : ℕ) : ℝ) * η ^ 2) =
                    (∑ j ∈ Finset.range (r' + 1), -(η • fderiv ℝ projP (shdW j)
                      (gNW j))) +
                    (∑ j ∈ Finset.range (r' + 1), ΛLM j (MUW j)) +
                    (∑ j ∈ Finset.range (r' + 1), ΛLM j (USeq j - USeq (j + 1))) +
                    (∑ j ∈ Finset.range (r' + 1), ΛLM j ((USeq (j + 1) - USeq j) +
                      η • (ntkMatrix Φ (zpW j) * USeq j +
                        USeq j * ntkMatrix Φ (zpW j)) -
                      η ^ 2 • SigmaM - MUW j)) +
                    (∑ j ∈ Finset.range (r' + 1),
                      (zpW (j + 1) -
                        zpW j -
                        η • anisoDrift Φ (zpW j)
                          (ntkMatrix Φ (zpW j)) (USeq j) +
                        η • fderiv ℝ projP (shdW j)
                          (gNW j))) +
                    (∑ j ∈ Finset.range (r' + 1),
                      (η ^ 2 • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) SigmaM) -
                        (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2)))) +
                    (∑ j ∈ Finset.range (r' + 1),
                      (η • (anisoDrift Φ (zpW j)
                          (ntkMatrix Φ (zpW j)) (USeq j) -
                        anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j)) +
                      η • ΛLM j ((Kstar j - ntkMatrix Φ (zpW j)) * USeq j +
                        USeq j * (Kstar j - ntkMatrix Φ (zpW j))))) := by
                  have hsum_t : ∀ q, ∀ hq : q ≤ r' + 1,
                      zpAt q (TheoryLab.Support.pref q (by omega) ω) - z ((q : ℝ) * η ^ 2) =
                        ∑ j ∈ Finset.range q,
                          ((zpW (j + 1) - z (((j + 1 : ℕ) : ℝ) * η ^ 2)) -
                           (zpW j - z ((j : ℝ) * η ^ 2))) := by
                    intro q
                    induction q with
                    | zero =>
                      intro _
                      have hz0 : ∃ t ∈ Set.Icc 0 T, ‖z 0 - z t‖ < ρ := ⟨0, ⟨le_rfl, sp.hT.le⟩, by simpa using sp.hρ⟩
                      simp [zpAt, shd, traj, momTraj, shadowParam, sp.hprojP_id (z 0) hz0 (sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩)]
                    | succ j ihj =>
                      intro hj
                      rw [Finset.sum_range_succ, ← ihj (by omega), hzpW_eq (j + 1) (by omega), hzpW_eq j (by omega)]
                      abel
                  rw [hsum_t (r' + 1) le_rfl]
                  simp_rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjr' : j ≤ r' := by have := Finset.mem_range.mp hj; omega
                  simp only [hzpW_eq j (by omega), hzpW_eq (j + 1) (by omega),
                    hshdW_eq j (by omega), hgNW_eq j (by omega), hMUW_eq j (by omega)]
                  rw [hstep_z j hjr']; abel
                -- Bound Term 1: `M_z(r'+1)` ≤ `CMzT * s`.
                have hT1 : ‖∑ j ∈ Finset.range (r' + 1), -(η • fderiv ℝ projP (shdW j)
                    (gNW j))‖ ≤ CMzT * s := by
                  have hV_le : TheoryLab.Support.predictVarSum αZf (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) ≤ Vz * η := by
                    have hv : ∀ q (hq : q ≤ r' + 1),
                        TheoryLab.Support.predictVarSum αZf q (TheoryLab.Support.pref q (by omega) ω) ≤
                          2 * CMz ^ 2 * η ^ 2 * (cu ^ 2 * ∑ j ∈ Finset.range q, ‖uW j‖ ^ 2 + (q : ℝ) * η ^ 2) := by
                      intro q
                      induction q with
                      | zero => intro _; simp [TheoryLab.Support.predictVarSum]
                      | succ j ihj =>
                        intro hj
                        rw [hpref_snoc j (by omega), TheoryLab.Support.predictVarSum_snoc, Finset.sum_range_succ]
                        have hgj := hprev j (by omega)
                        have hlt : j < K := by omega
                        simp only [αZf, hgj, hlt, and_self, ↓reduceIte, ← huW_eq j (by omega)]
                        have hsq : (CMz * η * (cu * ‖uW j‖ + η)) ^ 2 ≤
                            2 * CMz ^ 2 * η ^ 2 * (cu ^ 2 * ‖uW j‖ ^ 2 + η ^ 2) := by
                          have h2ab : (cu * ‖uW j‖ + η) ^ 2 ≤
                              2 * (cu ^ 2 * ‖uW j‖ ^ 2 + η ^ 2) := by
                            rw [← sub_nonneg]; convert sq_nonneg (cu * ‖uW j‖ - η) using 1; ring
                          calc (CMz * η * (cu * ‖uW j‖ + η)) ^ 2
                              = (CMz * η) ^ 2 * (cu * ‖uW j‖ + η) ^ 2 := by ring
                            _ ≤ (CMz * η) ^ 2 * (2 * (cu ^ 2 * ‖uW j‖ ^ 2 + η ^ 2)) :=
                                mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)
                            _ = 2 * CMz ^ 2 * η ^ 2 * (cu ^ 2 * ‖uW j‖ ^ 2 + η ^ 2) := by ring
                        push_cast
                        exact (add_le_add (ihj (by omega)) hsq).trans_eq (by
                          rw [← mul_add]; congr 1; rw [mul_add, add_mul, one_mul]; abel)
                    have h1 := hv (r' + 1) le_rfl
                    have h2 : cu ^ 2 * (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2) ≤ cu ^ 2 * CE :=
                      mul_le_mul_of_nonneg_left heta_u_sum (sq_nonneg cu)
                    have h3 : η * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤ T := by
                      calc η * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤ 1 * T := mul_le_mul hη_1 hr_time (by positivity) zero_le_one
                        _ = T := one_mul T
                    have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg CMz)) hη0.le)
                    have hVz : 2 * CMz ^ 2 * (cu ^ 2 * CE + T) ≤ Vz := by rw [hdef_Vz]; exact le_add_of_nonneg_right zero_le_one
                    have h5 := mul_le_mul_of_nonneg_right hVz hη0.le
                    have hrew : 2 * CMz ^ 2 * η ^ 2 * (cu ^ 2 * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 + ((r' + 1 : ℕ) : ℝ) * η ^ 2) =
                        2 * CMz ^ 2 * η * (cu ^ 2 * (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2) + η * (((r' + 1 : ℕ) : ℝ) * η ^ 2)) := by ring
                    have h5' : 2 * CMz ^ 2 * η * (cu ^ 2 * CE + T) ≤ Vz * η := by
                      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hVz hη0.le
                    exact h1.trans ((by rw [hrew]; exact h4 : _ ≤ _).trans h5')
                  have hth : 0 ≤ tZ ∧
                      2 * Real.exp (-(tZ ^ 2 / (2 * (Vz * η)))) ≤ η / (6 * (P : ℝ) * ((K : ℝ) + 1)) ∧
                      tZ ≤ Real.sqrt (2 * Vz * (Lcp + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
                    dsimp only [tZ]; rw [hdef_Lcp]
                    exact azuma_threshold_bound sp.hT hVz_pos hP_pos hη0 hη_q hK_le
                  refine (norm_le_sqrt_mul_of_coord_le hth.1 fun i => ?_).trans
                    ((mul_le_mul_of_nonneg_left hth.2.2 (Real.sqrt_nonneg P)).trans (le_of_eq (by rw [hdef_CMzT]; ring)))
                  have hcoord : (∑ j ∈ Finset.range (r' + 1), -(η • fderiv ℝ projP (shdW j)
                      (gNW j))) i =
                      TheoryLab.Support.martingaleSum (dZ i) (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) := by
                    have hc : ∀ q (hq : q ≤ r' + 1),
                        (∑ j ∈ Finset.range q, -(η • fderiv ℝ projP (shdW j)
                          (gNW j))) i =
                          TheoryLab.Support.martingaleSum (dZ i) q (TheoryLab.Support.pref q (by omega) ω) := by
                      intro q
                      induction q with
                      | zero => intro _; simp [TheoryLab.Support.martingaleSum]
                      | succ j ihj =>
                        intro hj
                        rw [Finset.sum_range_succ, hpref_snoc j (by omega), TheoryLab.Support.martingaleSum_snoc,
                          PiLp.add_apply, ihj (by omega)]
                        have hgj := hprev j (by omega)
                        have hlt : j < K := by omega
                        simp [dZ, hgj, hlt, hshdW_eq j (by omega), hgNW_eq j hlt]
                    exact hc (r' + 1) le_rfl
                  rw [hcoord]
                  by_contra hgt; push_neg at hgt
                  exact hnZ ⟨(⟨r' + 1, by omega⟩, i), hgt.le, hV_le⟩
                -- Bound Term 2: `M_L(r'+1)` ≤ `CMLT * s`.
                have hT2 : ‖∑ j ∈ Finset.range (r' + 1), ΛLM j (MUW j)‖ ≤ CMLT * s := by
                  have hV_le : TheoryLab.Support.predictVarSum αLf (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) ≤ VL * η := by
                    have hv : ∀ q (hq : q ≤ r' + 1),
                        TheoryLab.Support.predictVarSum αLf q (TheoryLab.Support.pref q (by omega) ω) ≤
                          2 * CΛ ^ 2 * CMU ^ 2 * η ^ 2 * (∑ j ∈ Finset.range q, ‖uW j‖ ^ 2 + (q : ℝ) * η ^ 2) := by
                      intro q
                      induction q with
                      | zero => intro _; simp [TheoryLab.Support.predictVarSum]
                      | succ j ihj =>
                        intro hj
                        rw [hpref_snoc j (by omega), TheoryLab.Support.predictVarSum_snoc, Finset.sum_range_succ]
                        have hgj := hprev j (by omega)
                        have hlt : j < K := by omega
                        simp only [αLf, hgj, hlt, and_self, ↓reduceIte, ← huW_eq j (by omega)]
                        have hsq : (CΛ * CMU * η * (‖uW j‖ + η)) ^ 2 ≤
                            2 * CΛ ^ 2 * CMU ^ 2 * η ^ 2 * (‖uW j‖ ^ 2 + η ^ 2) := by
                          have h2ab : (‖uW j‖ + η) ^ 2 ≤
                              2 * (‖uW j‖ ^ 2 + η ^ 2) := by
                            rw [← sub_nonneg]; convert sq_nonneg (‖uW j‖ - η) using 1; ring
                          calc (CΛ * CMU * η * (‖uW j‖ + η)) ^ 2
                              = (CΛ * CMU * η) ^ 2 * (‖uW j‖ + η) ^ 2 := by ring
                            _ ≤ (CΛ * CMU * η) ^ 2 * (2 * (‖uW j‖ ^ 2 + η ^ 2)) :=
                                mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)
                            _ = 2 * CΛ ^ 2 * CMU ^ 2 * η ^ 2 * (‖uW j‖ ^ 2 + η ^ 2) := by ring
                        push_cast
                        exact (add_le_add (ihj (by omega)) hsq).trans_eq (by
                          rw [← mul_add]; congr 1; rw [add_mul, one_mul]; abel)
                    have h1 := hv (r' + 1) le_rfl
                    have h3 : η * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤ T := by
                      calc η * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤ 1 * T := mul_le_mul hη_1 hr_time (by positivity) zero_le_one
                        _ = T := one_mul T
                    have h4 := mul_le_mul_of_nonneg_left (add_le_add heta_u_sum h3) (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (CΛ * CMU))) hη0.le)
                    have hVL : 2 * CΛ ^ 2 * CMU ^ 2 * (CE + T) ≤ VL := by rw [hdef_VL]; exact le_add_of_nonneg_right zero_le_one
                    have h5 := mul_le_mul_of_nonneg_right hVL hη0.le
                    have hrew : 2 * CΛ ^ 2 * CMU ^ 2 * η ^ 2 * (∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 + ((r' + 1 : ℕ) : ℝ) * η ^ 2) =
                        2 * (CΛ * CMU) ^ 2 * η * (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 + η * (((r' + 1 : ℕ) : ℝ) * η ^ 2)) := by ring
                    have h5' : 2 * (CΛ * CMU) ^ 2 * η * (CE + T) ≤ VL * η := by
                      rw [mul_right_comm, mul_pow, ← mul_assoc 2]; exact mul_le_mul_of_nonneg_right hVL hη0.le
                    exact h1.trans ((by rw [hrew]; exact h4 : _ ≤ _).trans h5')
                  have hth : 0 ≤ tL ∧
                      2 * Real.exp (-(tL ^ 2 / (2 * (VL * η)))) ≤ η / (6 * (P : ℝ) * ((K : ℝ) + 1)) ∧
                      tL ≤ Real.sqrt (2 * VL * (Lcp + 3)) * Real.sqrt (η * Real.log η⁻¹) := by
                    dsimp only [tL]; rw [hdef_Lcp]
                    exact azuma_threshold_bound sp.hT hVL_pos hP_pos hη0 hη_q hK_le
                  refine (norm_le_sqrt_mul_of_coord_le hth.1 fun i => ?_).trans
                    ((mul_le_mul_of_nonneg_left hth.2.2 (Real.sqrt_nonneg P)).trans (le_of_eq (by rw [hdef_CMLT]; ring)))
                  have hcoord : (∑ j ∈ Finset.range (r' + 1), ΛLM j (MUW j)) i =
                      TheoryLab.Support.martingaleSum (dL i) (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) := by
                    have hc : ∀ q (hq : q ≤ r' + 1),
                        (∑ j ∈ Finset.range q, ΛLM j (MUW j)) i =
                          TheoryLab.Support.martingaleSum (dL i) q (TheoryLab.Support.pref q (by omega) ω) := by
                      intro q
                      induction q with
                      | zero => intro _; simp [TheoryLab.Support.martingaleSum]
                      | succ j ihj =>
                        intro hj
                        rw [Finset.sum_range_succ, hpref_snoc j (by omega), TheoryLab.Support.martingaleSum_snoc,
                          PiLp.add_apply, ihj (by omega)]
                        have hgj := hprev j (by omega)
                        have hlt : j < K := by omega
                        have hleK : j ≤ K := by omega
                        simp [dL, ΛLM, ΛAt, lyapCorrLM, hgj, hlt, hleK, hMUW_eq j hlt]
                    exact hc (r' + 1) le_rfl
                  rw [hcoord]
                  by_contra hgt; push_neg at hgt
                  exact hnL ⟨(⟨r' + 1, by omega⟩, i), hgt.le, hV_le⟩
                -- Bound Term 3: Abel summation by parts `∑ Λ_j(U_j - U_{j+1}) ≤ (CΛ Cu² + LΛ Lz CE) * s`.
                have hT3 : ‖∑ j ∈ Finset.range (r' + 1), ΛLM j (USeq j - USeq (j + 1))‖ ≤
                    (CΛ * Cu ^ 2 + LΛ * Lz * CE) * s := by
                  rw [sum_linear_diff_by_parts ΛLM USeq (r' + 1)]
                  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                  have hU0 : USeq 0 = 0 := by
                    have hu0 : uAt 0 (TheoryLab.Support.pref 0 (by omega) ω) = 0 := by
                      simp [uAt, shd, zpAt, traj, momTraj, shadowParam, sp.hz_zero 0 ⟨le_rfl, sp.hT.le⟩, matVec]
                    ext a b; simp [USeq, hu0, vecOuter]
                  rw [hU0, map_zero, zero_sub]
                  have hbd : ‖-(ΛLM r' (USeq (r' + 1)))‖ ≤ CΛ * Cu ^ 2 * s := by
                    rw [norm_neg]
                    have h1 := hΛ_bd r' (by omega) (USeq (r' + 1))
                    have hU_f : frobNorm (USeq (r' + 1)) = ‖uAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω)‖ ^ 2 := by
                      simp [USeq, frobNorm_vecOuter_eq, sq]
                    have hgu : ‖uAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω)‖ ≤ Cu * s := by
                      by_cases hle_m : r' + 1 ≤ m
                      · exact (hgood_geom (r' + 1) (by omega) _ (hprev (r' + 1) hle_m)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      · have heq_r : r' + 1 = m + 1 := by omega
                        have hpm : traj (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) =
                            momStep Φ y sh.B sh.ξ η β (traj m (TheoryLab.Support.pref m (by omega) ω)) (ω ⟨m, hk⟩) := by
                          dsimp only [traj]; rw [hpref_snoc m hk]; exact momTraj_snoc _ _ _ _ _ _ _ _ _ _ _
                        have hsh_m1 : shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) =
                            shd m (TheoryLab.Support.pref m (by omega) ω) -
                              η • gradAdj Φ (matVec (sh.B (ω ⟨m, hk⟩)) (Φ (traj m (TheoryLab.Support.pref m (by omega) ω)).1 - y) -
                                sh.ξ (ω ⟨m, hk⟩)) (traj m (TheoryLab.Support.pref m (by omega) ω)).1 := by
                          dsimp [shd]; rw [hpm]; exact shadowParam_step _ _ _ η β hβ1.ne
                        have hθt_m1 : ∃ t ∈ Set.Icc 0 T,
                            ‖shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) - z t‖ < ρ := by
                          refine ⟨(m : ℝ) * η ^ 2, ⟨by positivity,
                            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩, ?_⟩
                          rw [hsh_m1]
                          set gm := gradAdj Φ (matVec (sh.B (ω ⟨m, hk⟩)) (Φ (traj m (TheoryLab.Support.pref m (by omega) ω)).1 - y) -
                            sh.ξ (ω ⟨m, hk⟩)) (traj m (TheoryLab.Support.pref m (by omega) ω)).1
                          have htri : ‖(shd m (TheoryLab.Support.pref m (by omega) ω) - η • gm) - z ((m : ℝ) * η ^ 2)‖ ≤
                              ‖shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)‖ +
                              ‖zpAt m (TheoryLab.Support.pref m (by omega) ω) - z ((m : ℝ) * η ^ 2)‖ + η * ‖gm‖ := by
                            rw [show (shd m (TheoryLab.Support.pref m (by omega) ω) - η • gm) - z ((m : ℝ) * η ^ 2) =
                              (shd m (TheoryLab.Support.pref m (by omega) ω) - zpAt m (TheoryLab.Support.pref m (by omega) ω)) +
                              (zpAt m (TheoryLab.Support.pref m (by omega) ω) - z ((m : ℝ) * η ^ 2)) + -(η • gm) by abel]
                            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
                              (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
                          have hD : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
                            have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                            have t2 : Rz ≤ Cz * δ₀ := mul_le_mul_of_nonneg_left hs_le hCz_pos.le
                            have t3 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
                            have t4 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
                            calc Rδ + Rz + η * G
                                ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ := add_le_add (add_le_add t1 t2) t3
                              _ ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right t4
                              _ = δ₀ * Dsum := by rw [hdef_Dsum]; ring
                          exact (htri.trans (add_le_add (add_le_add hgm.2.2.1 hgm.2.2.2.1)
                            (mul_le_mul_of_nonneg_left hnm.2.2.1 hη0.le))).trans_lt (hD.trans_lt hδ0_ρ)
                        have hδ_sm_m1 : M₂ * ‖shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
                            zpAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ≤ Real.sqrt κ / 2 := by
                          have h1 : ‖shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω) -
                              zpAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ≤ (Cδ + (1 + LprojP₁) * G + 1) * δ₀ := by
                            have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                            have t2 : 0 ≤ ((1 + LprojP₁) * G + 1) * δ₀ :=
                              mul_nonneg (add_nonneg (mul_nonneg (add_nonneg zero_le_one sp.hLprojP₁) hG_pos.le) zero_le_one) hδ₀_pos.le
                            exact hδ1.trans ((t1.trans (le_add_of_nonneg_right t2)).trans_eq (by ring))
                          exact (mul_le_mul_of_nonneg_left h1 sp.hM₂).trans (by rw [← mul_assoc]; exact hδ0_small)
                        have hzp_m1 := sp.hprojP_inTube _ hθt_m1
                        have hd_m1 := (sp.hΦ_C2 _ hzp_m1).differentiableAt (by norm_num)
                        have hmat_m1 := matOfGradAdj_eq_ntkMatrix hd_m1
                        have hdb_m1 := (delta_vs_res_bounds sp hθt_m1 hδ_sm_m1).2.2.1
                        have hres : ‖uAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)‖ ≤ Cu * s := by
                          change ‖matVec (matOfGradAdj Φ (zpAt (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)))⁻¹
                            (Φ (shd (m + 1) (TheoryLab.Support.pref (m + 1) hk ω)) - y)‖ ≤ Cu * s
                          rw [hmat_m1]
                          exact hdb_m1.trans (by
                            have h := mul_le_mul_of_nonneg_left hr1 (inv_nonneg.mpr sp.hκ.le)
                            simpa only [hdef_Cu, Rr, mul_assoc] using h)
                        exact (show ∀ k (hk' : k ≤ K), k = m + 1 →
                            ‖uAt k (TheoryLab.Support.pref k hk' ω)‖ ≤ Cu * s by
                          intro k hk' heqk; subst heqk; exact hres) (r' + 1) (by omega) heq_r
                    have hsq_u : ‖uAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω)‖ ^ 2 ≤ Cu ^ 2 * s := by
                      have h1 := pow_le_pow_left₀ (norm_nonneg _) hgu 2
                      have hs1 : s ≤ 1 := hs_le.trans hδ0_1
                      calc ‖uAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω)‖ ^ 2
                          ≤ (Cu * s) ^ 2 := h1
                        _ = Cu ^ 2 * (s * s) := by ring
                        _ ≤ Cu ^ 2 * (s * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs1 hs_pos.le) (sq_nonneg Cu)
                        _ = Cu ^ 2 * s := by ring
                    rw [hU_f] at h1
                    exact h1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq_u hCΛ_nn)
                  have hint : ‖∑ j ∈ Finset.range r', (ΛLM (j + 1) (USeq (j + 1)) - ΛLM j (USeq (j + 1)))‖ ≤
                      LΛ * Lz * CE * s := by
                    have hLz_bd : ∀ t ∈ Set.Icc 0 T,
                        ‖anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤ Lz := fun t ht => by
                      have hzt : ∃ u ∈ Set.Icc 0 T, ‖z t - z u‖ < ρ := ⟨t, ht, by simpa using sp.hρ⟩
                      have hK := ntkMatrix_spd_of_surjective ((sp.hΦ_C2 _ hzt).differentiableAt (by norm_num))
                        (sp.hΦ_surj _ hzt (sp.hz_zero _ ht))
                      have h1 : ‖anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤
                          CD * frobNorm (lyapInv (ntkMatrix Φ (z t)) SigmaM) := by
                        rw [hdef_CD]; exact norm_anisoDrift_le sp hzt (sp.hz_zero _ ht) _
                      calc _ ≤ CD * frobNorm (lyapInv (ntkMatrix Φ (z t)) SigmaM) := h1
                        _ ≤ CD * ((2 * κ)⁻¹ * frobNorm SigmaM) :=
                            mul_le_mul_of_nonneg_left (lyapInv_frobNorm_le hK sp.hκ (sp.hK_eig _ hzt (sp.hz_zero _ ht))) hCD_nn
                        _ ≤ CD * ((2 * κ)⁻¹ * ((N : ℝ) * Cξ ^ 2)) :=
                            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frobNorm_SigmaM_le sh) (by positivity [sp.hκ])) hCD_nn
                        _ = Lz := by rw [hdef_Lz]
                    have hlip_z : ∀ j < r', ‖z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2)‖ ≤ Lz * η ^ 2 := fun j hj => by
                      have ht1 : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
                      have ht2 : ((j + 1 : ℕ) : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
                      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
                        (fun u hu => (sp.hz_ode u hu).hasDerivWithinAt) hLz_bd (convex_Icc 0 T) ht1 ht2
                      have hsub : ((j + 1 : ℕ) : ℝ) * η ^ 2 - (j : ℝ) * η ^ 2 = η ^ 2 := by push_cast; ring
                      rwa [hsub, Real.norm_of_nonneg (sq_nonneg η)] at hmv
                    calc _ ≤ ∑ j ∈ Finset.range r', ‖ΛLM (j + 1) (USeq (j + 1)) - ΛLM j (USeq (j + 1))‖ := norm_sum_le _ _
                      _ ≤ ∑ j ∈ Finset.range r', (LΛ * Lz * η ^ 2) *
                          ‖uW (j + 1)‖ ^ 2 := by
                          refine Finset.sum_le_sum fun j hj => ?_
                          have hlt : j < r' := Finset.mem_range.mp hj
                          have hle1 : j + 1 ≤ K := by omega
                          have hle0 : j ≤ K := by omega
                          simp only [ΛLM, hle1, hle0, ↓reduceDIte, lyapCorrLM, LinearMap.coe_mk, AddHom.coe_mk]
                          have ht1 : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle0) (sq_nonneg η)).trans hKη⟩
                          have ht2 : ((j + 1 : ℕ) : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle1) (sq_nonneg η)).trans hKη⟩
                          have hL : ‖anisoDrift Φ (z (((j + 1 : ℕ) : ℝ) * η ^ 2)) (ntkMatrix Φ (z (((j + 1 : ℕ) : ℝ) * η ^ 2)))
                                (lyapInv (ntkMatrix Φ (z (((j + 1 : ℕ) : ℝ) * η ^ 2))) (USeq (j + 1))) -
                              anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (ntkMatrix Φ (z ((j : ℝ) * η ^ 2)))
                                (lyapInv (ntkMatrix Φ (z ((j : ℝ) * η ^ 2))) (USeq (j + 1)))‖ ≤
                              LΛ * ‖z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2)‖ * frobNorm (USeq (j + 1)) := by
                            rw [hdef_LΛ, hdef_LD, hdef_CD, hdef_LS, hdef_LPV, hdef_LKm]
                            exact norm_lyapCorr_sub_le sp ⟨_, ht2, by simpa using sp.hρ⟩ (sp.hz_zero _ ht2)
                              ⟨_, ht1, by simpa using sp.hρ⟩ (sp.hz_zero _ ht1) (USeq (j + 1))
                          have hUf : frobNorm (USeq (j + 1)) = ‖uW (j + 1)‖ ^ 2 := by
                            rw [huW_eq (j + 1) (by omega)]
                            simp [USeq, show j + 1 ≤ r' + 1 by omega, frobNorm_vecOuter_eq, sq]
                          rw [hUf] at hL
                          exact hL.trans (by
                            have := mul_le_mul_of_nonneg_left (hlip_z j hlt) hLΛ_nn
                            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlip_z j hlt) hLΛ_nn)
                              (sq_nonneg ‖uW (j + 1)‖)).trans_eq (by ring))
                      _ = (LΛ * Lz * η) * (η * ∑ j ∈ Finset.range r', ‖uW (j + 1)‖ ^ 2) := by
                          rw [← Finset.mul_sum]; ring
                      _ ≤ (LΛ * Lz * η) * CE := by
                          apply mul_le_mul_of_nonneg_left _ (by positivity [hLΛ_nn, hLz_nn])
                          have hsub_s : ∑ j ∈ Finset.range r', ‖uW (j + 1)‖ ^ 2 ≤
                              ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2 := by
                            rw [Finset.sum_range_succ']; exact le_add_of_nonneg_right (sq_nonneg _)
                          exact (mul_le_mul_of_nonneg_left hsub_s hη0.le).trans heta_u_sum
                      _ ≤ LΛ * Lz * CE * s := by
                          rw [show (LΛ * Lz * η) * CE = (LΛ * Lz * CE) * η by ring]
                          exact mul_le_mul_of_nonneg_left hη_le_s (by positivity [hLΛ_nn, hLz_nn, hCE_pos])
                  exact (norm_add_le _ _).trans ((add_le_add hbd hint).trans_eq (add_mul _ _ _).symm)
                -- Bound Term 4: `∑ Λ_j(detU_j) ≤ CΛ * CdetU * s`.
                have hT4 : ‖∑ j ∈ Finset.range (r' + 1), ΛLM j ((USeq (j + 1) - USeq j) +
                    η • (ntkMatrix Φ (zpW j) * USeq j +
                      USeq j * ntkMatrix Φ (zpW j)) -
                    η ^ 2 • SigmaM - MUW j)‖ ≤
                    CΛ * CdetU * s := by
                  have hterm : ∀ j ∈ Finset.range (r' + 1),
                      ‖ΛLM j ((USeq (j + 1) - USeq j) +
                        η • (ntkMatrix Φ (zpW j) * USeq j +
                          USeq j * ntkMatrix Φ (zpW j)) -
                        η ^ 2 • SigmaM - MUW j)‖ ≤
                      CΛ * s *
                        (2 * Cdu * Cu * (cu ^ 2 * η * ‖uW j‖ ^ 2 + η ^ 2) +
                         2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * η ^ 2 +
                         2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * η ^ 2 +
                         3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) *
                           (η * ‖uW j‖ ^ 2) +
                           2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 2)) := by
                    intro j hj
                    have hjr' : j ≤ r' := by have := Finset.mem_range.mp hj; omega
                    simp only [huW_eq j (by omega), hzpW_eq j (by omega), hMUW_eq j (by omega)]
                    set pj := TheoryLab.Support.pref j (by omega) ω
                    set pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
                    set u := uAt j pj
                    set u1 := uAt (j + 1) pj1
                    set Kj := ntkMatrix Φ (zpAt j pj)
                    have hgj := hprev j (by omega)
                    rcases hgood_geom j (by omega) _ hgj with
                      ⟨_, _, _, _, _, _, _, _, _, hmat_j, hKspd_j, _, _, hδ_1, _, _, hu_Cu, hu_1, hδ_u⟩
                    have hus := hu_step j (by omega)
                    have hKsym : O39.IsSymmMat Kj := hKspd_j.1
                    set a := -(η • matVec Kj u)
                    set b := η • sh.ξ (ω ⟨j, by omega⟩)
                    set c := WuAt j pj (ω ⟨j, by omega⟩)
                    set e := u1 - (u - η • matVec Kj u + η • sh.ξ (ω ⟨j, by omega⟩) + c)
                    have hdecomp := vecOuter_step_decomp (SigmaM := SigmaM) hKsym η u b c e
                    have heq_U : (USeq (j + 1) - USeq j) + η • (Kj * USeq j + USeq j * Kj) -
                        η ^ 2 • SigmaM - MUAt j pj (ω ⟨j, by omega⟩) =
                        (vecOuter u e + vecOuter e u) + (vecOuter b c + vecOuter c b) +
                        (vecOuter b e + vecOuter e b) + vecOuter (a + c + e) (a + c + e) := by
                      have hu1_eq : u1 = u + a + b + c + e := by dsimp [a, b, c, e]; abel
                      have hU1 : USeq (j + 1) = vecOuter u1 u1 := by
                        dsimp only [USeq]; rw [dif_pos (show j + 1 ≤ r' + 1 by omega)]
                      have hU0 : USeq j = vecOuter u u := by
                        dsimp only [USeq]; rw [dif_pos (show j ≤ r' + 1 by omega)]
                      have hM_eq : MUAt j pj (ω ⟨j, by omega⟩) =
                          (vecOuter u b + vecOuter b u) + (vecOuter u c + vecOuter c u) +
                          (vecOuter a b + vecOuter b a) + (vecOuter b b - η ^ 2 • SigmaM) := by
                        dsimp only [MUAt]
                        rw [hmat_j]
                      rw [hU1, hU0, hM_eq, hu1_eq]
                      have := congrArg (fun M => M + η • (Kj * vecOuter u u + vecOuter u u * Kj) - η ^ 2 • SigmaM -
                        ((vecOuter u b + vecOuter b u) + (vecOuter u c + vecOuter c u) +
                          (vecOuter a b + vecOuter b a) + (vecOuter b b - η ^ 2 • SigmaM))) hdecomp
                      dsimp only at this
                      rw [this]; abel
                    rw [heq_U]
                    refine (hΛ_bd j (by omega) _).trans ?_
                    have hb_le : ‖b‖ ≤ Cξ * η := by
                      dsimp [b]; rw [norm_smul, Real.norm_of_nonneg hη0.le]
                      exact (mul_le_mul_of_nonneg_left (sh.hξ_bound (ω ⟨j, by omega⟩)) hη0.le).trans_eq (mul_comm _ _)
                    have ha_le : ‖a‖ ≤ M₁ ^ 2 * η * ‖u‖ := by
                      dsimp [a]; rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]
                      exact (mul_le_mul_of_nonneg_left hus.2.2.2.1 hη0.le).trans_eq (by ring)
                    have hc_le : ‖c‖ ≤ CWu * η * (cu * ‖u‖ + η) :=
                      hus.1.trans (mul_le_mul_of_nonneg_left (add_le_add hδ_u le_rfl) (mul_nonneg hCWu_nn hη0.le))
                    have hδ2_le : ‖shd j pj - zpAt j pj‖ ^ 2 ≤ cu ^ 2 * ‖u‖ ^ 2 := by
                      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hδ_u 2
                    have he_le : ‖e‖ ≤ Cdu * η * (cu ^ 2 * ‖u‖ ^ 2 + η) :=
                      hus.2.1.trans (mul_le_mul_of_nonneg_left (add_le_add hδ2_le le_rfl) (mul_nonneg hCdu_nn hη0.le))
                    have hδ2_1 : ‖shd j pj - zpAt j pj‖ ^ 2 ≤ 1 := by
                      have := pow_le_pow_left₀ (norm_nonneg _) hδ_1 2; simpa only [one_pow] using this
                    have hue : frobNorm (vecOuter u e + vecOuter e u) ≤
                        s * (2 * Cdu * Cu * (cu ^ 2 * η * ‖u‖ ^ 2 + η ^ 2)) := by
                      refine (frobNorm_add_le _ _).trans ?_
                      rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
                      have h1 : ‖u‖ * ‖e‖ ≤ (Cu * s) * (Cdu * η * (cu ^ 2 * ‖u‖ ^ 2 + η)) :=
                        mul_le_mul hu_Cu he_le (norm_nonneg _) (by positivity [hCu_pos])
                      rw [mul_comm ‖e‖ ‖u‖, ← two_mul]
                      exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans_eq (by ring)
                    have hbc : frobNorm (vecOuter b c + vecOuter c b) ≤
                        s * (2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * η ^ 2) := by
                      refine (frobNorm_add_le _ _).trans ?_
                      rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
                      have hδ_le_s : ‖shd j pj - zpAt j pj‖ ≤ Cδ * s :=
                        (hgood_geom j (by omega) _ hgj).2.2.1
                      have hc1 : ‖c‖ ≤ CWu * η * ((Cδ + 1) * s) :=
                        hus.1.trans (mul_le_mul_of_nonneg_left ((add_le_add hδ_le_s hη_le_s).trans_eq (by rw [add_mul, one_mul])) (mul_nonneg hCWu_nn hη0.le))
                      have hm : ‖b‖ * ‖c‖ ≤ (Cξ * η) * (CWu * η * ((Cδ + 1) * s)) :=
                        mul_le_mul hb_le hc1 (norm_nonneg _) (by positivity [sh.hCξ_nn])
                      have hnn : 0 ≤ 2 * (Cξ * CWu * cu * (Cδ + 1) * η ^ 2 * s) := by positivity [sh.hCξ_nn, hCWu_nn, hcu_nn, hCδ_pos]
                      rw [mul_comm ‖c‖ ‖b‖, ← two_mul]
                      exact ((mul_le_mul_of_nonneg_left hm (by norm_num)).trans (le_add_of_nonneg_right hnn)).trans_eq (by ring)
                    have hbe : frobNorm (vecOuter b e + vecOuter e b) ≤
                        s * (2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * η ^ 2) := by
                      refine (frobNorm_add_le _ _).trans ?_
                      rw [frobNorm_vecOuter_eq, frobNorm_vecOuter_eq]
                      have he1 : ‖e‖ ≤ Cdu * η * ((cu ^ 2 + 1) * (Cδ * s + η)) := by
                        have hδs : ‖shd j pj - zpAt j pj‖ ^ 2 ≤ Cδ * s := by
                          have h := mul_le_mul hδ_1 (hgood_geom j (by omega) _ hgj).2.2.1 (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
                          simpa only [one_mul, ← sq, Rδ] using h
                        have hcu_nn' : 0 ≤ cu ^ 2 * (Cδ * s + η) :=
                          mul_nonneg (sq_nonneg cu) (add_nonneg (mul_nonneg hCδ_pos.le hs_pos.le) hη0.le)
                        exact hus.2.1.trans (mul_le_mul_of_nonneg_left
                          (((add_le_add hδs le_rfl).trans (le_add_of_nonneg_left hcu_nn')).trans_eq (by rw [add_mul, one_mul]))
                          (mul_nonneg hCdu_nn hη0.le))
                      have hsm : Cδ * s + η ≤ (Cδ + 1) * s :=
                        (add_le_add le_rfl hη_le_s).trans_eq (by rw [add_mul, one_mul])
                      have hm : ‖b‖ * ‖e‖ ≤ (Cξ * η) * (Cdu * η * ((cu ^ 2 + 1) * ((Cδ + 1) * s))) :=
                        mul_le_mul hb_le (he1.trans (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left hsm (by positivity)) (mul_nonneg hCdu_nn hη0.le)))
                          (norm_nonneg _) (by positivity [sh.hCξ_nn])
                      rw [mul_comm ‖e‖ ‖b‖, ← two_mul]
                      exact (mul_le_mul_of_nonneg_left hm (by norm_num)).trans_eq (by ring)
                    have hace : frobNorm (vecOuter (a + c + e) (a + c + e)) ≤
                        s * (3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) *
                          (η * ‖u‖ ^ 2) + 2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 2)) := by
                      rw [frobNorm_vecOuter_eq]
                      have htri : ‖a + c + e‖ ≤ ‖a‖ + ‖c‖ + ‖e‖ :=
                        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
                      have hsq3 : ‖a + c + e‖ * ‖a + c + e‖ ≤ 3 * (‖a‖ ^ 2 + ‖c‖ ^ 2 + ‖e‖ ^ 2) := by
                        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
                        have hnn : 0 ≤ (‖a‖ - ‖c‖) ^ 2 + (‖a‖ - ‖e‖) ^ 2 + (‖c‖ - ‖e‖) ^ 2 :=
                          add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
                        rw [← sq]
                        exact h1.trans ((le_add_of_nonneg_right hnn).trans_eq (by ring))
                      have ha2 : ‖a‖ ^ 2 ≤ M₁ ^ 4 * η ^ 2 * ‖u‖ ^ 2 :=
                        (pow_le_pow_left₀ (norm_nonneg _) ha_le 2).trans_eq (by ring)
                      have hc2 : ‖c‖ ^ 2 ≤ CWu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) := by
                        have h1 := pow_le_pow_left₀ (norm_nonneg _) hc_le 2
                        have h2ab : (cu * ‖u‖ + η) ^ 2 ≤ 2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2 := by
                          rw [← sub_nonneg]; convert sq_nonneg (cu * ‖u‖ - η) using 1; ring
                        calc ‖c‖ ^ 2 ≤ (CWu * η * (cu * ‖u‖ + η)) ^ 2 := h1
                          _ = (CWu * η) ^ 2 * (cu * ‖u‖ + η) ^ 2 := by ring
                          _ ≤ (CWu * η) ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) := mul_le_mul_of_nonneg_left h2ab (sq_nonneg _)
                          _ = CWu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) := by ring
                      have he2 : ‖e‖ ^ 2 ≤ Cdu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) := by
                        have hδ4 : (‖shd j pj - zpAt j pj‖ ^ 2) ^ 2 ≤ cu ^ 2 * ‖u‖ ^ 2 := by
                          have h := mul_le_mul hδ2_1 hδ2_le (sq_nonneg _) zero_le_one
                          simpa only [one_mul, ← sq] using h
                        have hsq_e := pow_le_pow_left₀ (norm_nonneg _) hus.2.1 2
                        have h2ab : (‖shd j pj - zpAt j pj‖ ^ 2 + η) ^ 2 ≤ 2 * (‖shd j pj - zpAt j pj‖ ^ 2) ^ 2 + 2 * η ^ 2 := by
                          rw [← sub_nonneg]; convert sq_nonneg (‖shd j pj - zpAt j pj‖ ^ 2 - η) using 1; ring
                        have h2ab' : 2 * (‖shd j pj - zpAt j pj‖ ^ 2) ^ 2 + 2 * η ^ 2 ≤ 2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2 := by
                          rw [mul_assoc 2]; exact add_le_add (mul_le_mul_of_nonneg_left hδ4 (by norm_num)) le_rfl
                        calc ‖e‖ ^ 2 ≤ (Cdu * η * (‖shd j pj - zpAt j pj‖ ^ 2 + η)) ^ 2 := hsq_e
                          _ = (Cdu * η) ^ 2 * (‖shd j pj - zpAt j pj‖ ^ 2 + η) ^ 2 := by ring
                          _ ≤ (Cdu * η) ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) :=
                              mul_le_mul_of_nonneg_left (h2ab.trans h2ab') (sq_nonneg _)
                          _ = Cdu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) := by ring
                      have hη2_s : η ^ 2 ≤ s * η := by
                        rw [sq]; exact mul_le_mul_of_nonneg_right hη_le_s hη0.le
                      have hη4_s : η ^ 4 ≤ s * η ^ 2 := by
                        calc η ^ 4 = η ^ 2 * η ^ 2 := by ring
                          _ ≤ η * η ^ 2 := mul_le_mul_of_nonneg_right (by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη_1 hη0.le) (sq_nonneg η)
                          _ ≤ s * η ^ 2 := mul_le_mul_of_nonneg_right hη_le_s (sq_nonneg η)
                      have hsum : ‖a‖ ^ 2 + ‖c‖ ^ 2 + ‖e‖ ^ 2 ≤
                          s * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * (η * ‖u‖ ^ 2) +
                            2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 2) := by
                        have h1 : (M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * η ^ 2 * ‖u‖ ^ 2 ≤
                            s * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * (η * ‖u‖ ^ 2)) := by
                          have h := mul_le_mul_of_nonneg_right hη2_s (mul_nonneg (by positivity [sp.hM₁, hCWu_nn, hCdu_nn, hcu_nn] : 0 ≤ M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) (sq_nonneg ‖u‖))
                          calc (M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * η ^ 2 * ‖u‖ ^ 2
                              = η ^ 2 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * ‖u‖ ^ 2) := by ring
                            _ ≤ s * η * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * ‖u‖ ^ 2) := h
                            _ = s * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * (η * ‖u‖ ^ 2)) := by ring
                        have h2 : 2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 4 ≤ s * (2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 2) :=
                          (mul_le_mul_of_nonneg_left hη4_s (by positivity [hCWu_nn, hCdu_nn] : 0 ≤ 2 * (CWu ^ 2 + Cdu ^ 2))).trans_eq (by ring)
                        have hcomb : M₁ ^ 4 * η ^ 2 * ‖u‖ ^ 2 +
                            CWu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) +
                            Cdu ^ 2 * η ^ 2 * (2 * cu ^ 2 * ‖u‖ ^ 2 + 2 * η ^ 2) =
                            (M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * η ^ 2 * ‖u‖ ^ 2 +
                            2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 4 := by ring
                        exact ((add_le_add (add_le_add ha2 hc2) he2).trans_eq hcomb).trans
                          ((add_le_add h1 h2).trans_eq (mul_add _ _ _).symm)
                      exact hsq3.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring))
                    have htri : frobNorm ((vecOuter u e + vecOuter e u) + (vecOuter b c + vecOuter c b) +
                        (vecOuter b e + vecOuter e b) + vecOuter (a + c + e) (a + c + e)) ≤
                        frobNorm (vecOuter u e + vecOuter e u) + frobNorm (vecOuter b c + vecOuter c b) +
                        frobNorm (vecOuter b e + vecOuter e b) + frobNorm (vecOuter (a + c + e) (a + c + e)) :=
                      (frobNorm_add_le _ _).trans (add_le_add ((frobNorm_add_le _ _).trans
                        (add_le_add (frobNorm_add_le _ _) le_rfl)) le_rfl)
                    exact (mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add (add_le_add hue hbc) hbe) hace)) hCΛ_nn).trans (le_of_eq (by ring))
                  calc _ ≤ ∑ j ∈ Finset.range (r' + 1), _ := norm_sum_le _ _
                    _ ≤ ∑ j ∈ Finset.range (r' + 1), _ := Finset.sum_le_sum hterm
                    _ ≤ CΛ * CdetU * s := by
                        rw [← Finset.mul_sum]
                        have hinner : ∑ j ∈ Finset.range (r' + 1),
                            (2 * Cdu * Cu * (cu ^ 2 * η * ‖uW j‖ ^ 2 + η ^ 2) +
                             2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * η ^ 2 +
                             2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * η ^ 2 +
                             3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) *
                               (η * ‖uW j‖ ^ 2) +
                               2 * (CWu ^ 2 + Cdu ^ 2) * η ^ 2)) ≤ CdetU := by
                          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                            Finset.card_range, nsmul_eq_mul]
                          have hp1 : 2 * Cdu * Cu * (cu ^ 2 * (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2) + ((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤
                              2 * Cdu * Cu * (cu ^ 2 * CE + T) :=
                            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left heta_u_sum (sq_nonneg cu)) hr_time) (by positivity [hCdu_nn, hCu_pos])
                          have hp2 : 2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤
                              2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * T :=
                            mul_le_mul_of_nonneg_left hr_time (by positivity [sh.hCξ_nn, hCWu_nn, hcu_nn, hCδ_pos])
                          have hp3 : 2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * (((r' + 1 : ℕ) : ℝ) * η ^ 2) ≤
                              2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * T :=
                            mul_le_mul_of_nonneg_left hr_time (by positivity [sh.hCξ_nn, hCdu_nn, hcu_nn, hCδ_pos])
                          have hp4 : 3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) *
                              (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2) +
                              2 * (CWu ^ 2 + Cdu ^ 2) * (((r' + 1 : ℕ) : ℝ) * η ^ 2)) ≤
                              3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * CE + 2 * (CWu ^ 2 + Cdu ^ 2) * T) :=
                            mul_le_mul_of_nonneg_left (add_le_add
                              (mul_le_mul_of_nonneg_left heta_u_sum (by positivity [sp.hM₁, hCWu_nn, hCdu_nn, hcu_nn]))
                              (mul_le_mul_of_nonneg_left hr_time (by positivity [hCWu_nn, hCdu_nn]))) (by norm_num)
                          have hCdetU_eq : CdetU = 2 * Cdu * Cu * (cu ^ 2 * CE + T) +
                              2 * Cξ * CWu * (cu + 1) * (Cδ + 1) * T +
                              2 * Cξ * Cdu * (cu ^ 2 + 1) * (Cδ + 1) * T +
                              3 * ((M₁ ^ 4 + 2 * CWu ^ 2 * cu ^ 2 + 2 * Cdu ^ 2 * cu ^ 2) * CE + 2 * (CWu ^ 2 + Cdu ^ 2) * T) := hdef_CdetU
                          rw [mul_assoc (cu ^ 2) η]
                          exact (add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4).trans_eq hCdetU_eq.symm
                        have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hCΛ_nn hs_pos.le)
                        exact hmul.trans_eq (by ring)
                -- Bound Term 5: `∑ detz_j ≤ CdetZ * s`.
                have hT5 : ‖∑ j ∈ Finset.range (r' + 1),
                    (zpW (j + 1) -
                      zpW j -
                      η • anisoDrift Φ (zpW j)
                        (ntkMatrix Φ (zpW j)) (USeq j) +
                      η • fderiv ℝ projP (shdW j)
                        (gNW j))‖ ≤ CdetZ * s := by
                  calc _ ≤ ∑ j ∈ Finset.range (r' + 1), _ := norm_sum_le _ _
                    _ ≤ ∑ j ∈ Finset.range (r' + 1),
                        CdzErr * s * (Cδ * cu ^ 2 * (η * ‖uW j‖ ^ 2) +
                          Cδ * η ^ 2 + η ^ 2) := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        have hjr' : j ≤ r' := by have := Finset.mem_range.mp hj; omega
                        simp only [huW_eq j (by omega), hzpW_eq j (by omega), hzpW_eq (j + 1) (by omega),
                          hshdW_eq j (by omega), hgNW_eq j (by omega)]
                        set pj := TheoryLab.Support.pref j (by omega) ω
                        set pj1 := TheoryLab.Support.pref (j + 1) (by omega) ω
                        have hgj := hprev j (by omega)
                        rcases hgood_geom j (by omega) _ hgj with
                          ⟨_, _, hδ_le, hz_le, hθ_t, hθt_t, hd_θ, _, _, hmat_j, _, hsh, _, hδ_1, hδ_sm, _, _, _, hδ_u⟩
                        have hn_j := hgood_noise j (by omega) _ (ω ⟨j, by omega⟩) hgj
                        have htr1 : traj (j + 1) pj1 = momStep Φ y sh.B sh.ξ η β (traj j pj) (ω ⟨j, by omega⟩) := by
                          dsimp only [pj1, traj]; rw [hpref_snoc j (by omega)]; exact momTraj_snoc _ _ _ _ _ _ _ _ _ _ _
                        set g := gradAdj Φ (matVec (sh.B (ω ⟨j, by omega⟩)) (Φ (traj j pj).1 - y) - sh.ξ (ω ⟨j, by omega⟩)) (traj j pj).1
                        have hsh1 : shd (j + 1) pj1 = shd j pj - η • g := by
                          dsimp [shd]; rw [htr1]; exact shadowParam_step _ _ _ η β hβ1.ne
                        have hθt1_t : ∃ t ∈ Set.Icc 0 T, ‖shd (j + 1) pj1 - z t‖ < ρ := by
                          refine ⟨(j : ℝ) * η ^ 2, ⟨by positivity,
                            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩, ?_⟩
                          rw [hsh1]
                          have htri : ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖ ≤
                              ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := by
                            rw [show (shd j pj - η • g) - z ((j : ℝ) * η ^ 2) =
                              (shd j pj - zpAt j pj) + (zpAt j pj - z ((j : ℝ) * η ^ 2)) + -(η • g) by abel]
                            exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _)
                              (by rw [norm_neg, norm_smul, Real.norm_of_nonneg hη0.le]))
                          have : Rδ + Rz + η * G ≤ δ₀ * Dsum := by
                            have t1 : Rδ ≤ Cδ * δ₀ := mul_le_mul_of_nonneg_left hs_le hCδ_pos.le
                            have t2 : Rz ≤ Cz * δ₀ := mul_le_mul_of_nonneg_left hs_le hCz_pos.le
                            have t3 : η * G ≤ G * δ₀ := (mul_le_mul_of_nonneg_right hη_le_δ0 hG_pos.le).trans_eq (mul_comm _ _)
                            have t4 : 0 ≤ (cm + 1) * δ₀ := mul_nonneg (add_nonneg hcm_nn zero_le_one) hδ₀_pos.le
                            calc Rδ + Rz + η * G
                                ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ := add_le_add (add_le_add t1 t2) t3
                              _ ≤ Cδ * δ₀ + Cz * δ₀ + G * δ₀ + (cm + 1) * δ₀ := le_add_of_nonneg_right t4
                              _ = δ₀ * Dsum := by rw [hdef_Dsum]; rw [← add_mul, ← add_mul, ← add_mul, mul_comm _ δ₀]; congr 1; ac_rfl
                          calc ‖(shd j pj - η • g) - z ((j : ℝ) * η ^ 2)‖
                              ≤ ‖shd j pj - zpAt j pj‖ + ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ + η * ‖g‖ := htri
                            _ ≤ Rδ + Rz + η * G := add_le_add (add_le_add hδ_le hz_le) (mul_le_mul_of_nonneg_left hn_j.2.2.1 hη0.le)
                            _ ≤ δ₀ * Dsum := this
                            _ < ρ := hδ0_ρ
                        have hfib : ‖projP (shd (j + 1) pj1) - zpAt j pj -
                              η • anisoDrift Φ (zpAt j pj) (ntkMatrix Φ (zpAt j pj))
                                (vecOuter (matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (Φ (shd j pj) - y))
                                  (matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (Φ (shd j pj) - y))) +
                              η • fderiv ℝ projP (shd j pj) (gNoiseAt j pj (ω ⟨j, by omega⟩))‖ ≤
                            CdzErr * (η * ‖shd j pj - zpAt j pj‖ ^ 3 + η ^ 2 * ‖shd j pj - zpAt j pj‖ + η ^ 3) := by
                          rw [hdef_CdzErr, hdef_CprojP, hdef_Cdrift, hdef_G0, hdef_Mf]
                          exact step_decomp_fiber_local sp hη0.le hη_1 hcm_nn hn_j.2.2.1
                            (by rw [← hdef_G0]; exact hn_j.2.2.2.1) hCg1_nn hθ_t hθt_t hθt1_t hsh1 hsh hn_j.1
                            hn_j.2.2.2.2.1 hn_j.2.2.2.2.2.1 hδ_1 hδ_sm
                        have hUeq : USeq j = vecOuter (matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (Φ (shd j pj) - y))
                            (matVec (ntkMatrix Φ (zpAt j pj))⁻¹ (Φ (shd j pj) - y)) := by
                          dsimp only [USeq]; rw [dif_pos (show j ≤ r' + 1 by omega)]
                          simp only [uAt, hmat_j, pj]
                        rw [hUeq]
                        refine hfib.trans ?_
                        have hδ2_le : ‖shd j pj - zpAt j pj‖ ^ 2 ≤ cu ^ 2 * ‖uAt j pj‖ ^ 2 := by
                          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hδ_u 2
                        have ht1 : η * ‖shd j pj - zpAt j pj‖ ^ 3 ≤
                            s * (Cδ * cu ^ 2 * (η * ‖uAt j pj‖ ^ 2)) := by
                          have h3 : ‖shd j pj - zpAt j pj‖ ^ 3 ≤ (Cδ * s) * (cu ^ 2 * ‖uAt j pj‖ ^ 2) := by
                            have h := mul_le_mul hδ_le hδ2_le (sq_nonneg _) (mul_pos hCδ_pos hs_pos).le
                            have hpow : ‖shd j pj - zpAt j pj‖ ^ 3 = ‖shd j pj - zpAt j pj‖ * ‖shd j pj - zpAt j pj‖ ^ 2 := by ring
                            exact hpow.le.trans (by simpa only [Rδ] using h)
                          exact (mul_le_mul_of_nonneg_left h3 hη0.le).trans_eq (by ring)
                        have ht2 : η ^ 2 * ‖shd j pj - zpAt j pj‖ ≤ s * (Cδ * η ^ 2) := by
                          exact (mul_le_mul_of_nonneg_left (show ‖shd j pj - zpAt j pj‖ ≤ Cδ * s from hδ_le) (sq_nonneg η)).trans_eq (by ring)
                        have ht3 : η ^ 3 ≤ s * η ^ 2 := by
                          rw [show η ^ 3 = η * η ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hη_le_s (sq_nonneg η)
                        have hsum_t : η * ‖shd j pj - zpAt j pj‖ ^ 3 + η ^ 2 * ‖shd j pj - zpAt j pj‖ + η ^ 3 ≤
                            s * (Cδ * cu ^ 2 * (η * ‖uAt j pj‖ ^ 2) + Cδ * η ^ 2 + η ^ 2) :=
                          (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by rw [← mul_add, ← mul_add])
                        exact (mul_le_mul_of_nonneg_left hsum_t hCdzErr_nn).trans_eq (by ring)
                    _ ≤ CdetZ * s := by
                        rw [← Finset.mul_sum]
                        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                          Finset.card_range, nsmul_eq_mul]
                        have h1 := mul_le_mul_of_nonneg_left heta_u_sum (mul_nonneg hCδ_pos.le (sq_nonneg cu))
                        have h2 := mul_le_mul_of_nonneg_left hr_time hCδ_pos.le
                        have hsum_z : Cδ * cu ^ 2 * (η * ∑ j ∈ Finset.range (r' + 1), ‖uW j‖ ^ 2) +
                            Cδ * (((r' + 1 : ℕ) : ℝ) * η ^ 2) + ((r' + 1 : ℕ) : ℝ) * η ^ 2 ≤
                            Cδ * cu ^ 2 * CE + Cδ * T + T := by
                          exact add_le_add (add_le_add h1 h2) hr_time
                        have hmul := mul_le_mul_of_nonneg_left hsum_z (mul_nonneg hCdzErr_nn hs_pos.le)
                        exact hmul.trans_eq (by rw [hdef_CdetZ]; ring)
                -- Bound Term 6: ODE Euler error `≤ LΛ * Lz * T * s`.
                have hT6 : ‖∑ j ∈ Finset.range (r' + 1),
                    (η ^ 2 • anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (lyapInv (Kstar j) SigmaM) -
                      (z (((j + 1 : ℕ) : ℝ) * η ^ 2) - z ((j : ℝ) * η ^ 2)))‖ ≤ LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T * s := by
                  have hLz_bd : ∀ t ∈ Set.Icc 0 T,
                      ‖anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤ Lz := fun t ht => by
                    have hzt : ∃ u ∈ Set.Icc 0 T, ‖z t - z u‖ < ρ := ⟨t, ht, by simpa using sp.hρ⟩
                    have hK := ntkMatrix_spd_of_surjective ((sp.hΦ_C2 _ hzt).differentiableAt (by norm_num))
                      (sp.hΦ_surj _ hzt (sp.hz_zero _ ht))
                    have h1 : ‖anisoDrift Φ (z t) (ntkMatrix Φ (z t)) (lyapInv (ntkMatrix Φ (z t)) SigmaM)‖ ≤
                        CD * frobNorm (lyapInv (ntkMatrix Φ (z t)) SigmaM) := by
                      rw [hdef_CD]; exact norm_anisoDrift_le sp hzt (sp.hz_zero _ ht) _
                    calc _ ≤ CD * frobNorm (lyapInv (ntkMatrix Φ (z t)) SigmaM) := h1
                      _ ≤ CD * ((2 * κ)⁻¹ * frobNorm SigmaM) :=
                          mul_le_mul_of_nonneg_left (lyapInv_frobNorm_le hK sp.hκ (sp.hK_eig _ hzt (sp.hz_zero _ ht))) hCD_nn
                      _ ≤ CD * ((2 * κ)⁻¹ * ((N : ℝ) * Cξ ^ 2)) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frobNorm_SigmaM_le sh) (by positivity [sp.hκ])) hCD_nn
                      _ = Lz := by rw [hdef_Lz]
                  have hLd_bd : ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
                      ‖anisoDrift Φ (z t₁) (ntkMatrix Φ (z t₁)) (lyapInv (ntkMatrix Φ (z t₁)) SigmaM) -
                        anisoDrift Φ (z t₂) (ntkMatrix Φ (z t₂)) (lyapInv (ntkMatrix Φ (z t₂)) SigmaM)‖ ≤
                        (LΛ * ((N : ℝ) * Cξ ^ 2)) * ‖z t₁ - z t₂‖ := fun t₁ ht1 t₂ ht2 => by
                    have h : ‖anisoDrift Φ (z t₁) (ntkMatrix Φ (z t₁)) (lyapInv (ntkMatrix Φ (z t₁)) SigmaM) -
                          anisoDrift Φ (z t₂) (ntkMatrix Φ (z t₂)) (lyapInv (ntkMatrix Φ (z t₂)) SigmaM)‖ ≤
                        LΛ * ‖z t₁ - z t₂‖ * frobNorm SigmaM := by
                      rw [hdef_LΛ, hdef_LD, hdef_CD, hdef_LS, hdef_LPV, hdef_LKm]
                      exact norm_lyapCorr_sub_le sp ⟨t₁, ht1, by simpa using sp.hρ⟩ (sp.hz_zero _ ht1)
                        ⟨t₂, ht2, by simpa using sp.hρ⟩ (sp.hz_zero _ ht2) SigmaM
                    calc _ ≤ LΛ * ‖z t₁ - z t₂‖ * frobNorm SigmaM := h
                      _ ≤ LΛ * ‖z t₁ - z t₂‖ * ((N : ℝ) * Cξ ^ 2) :=
                          mul_le_mul_of_nonneg_left (frobNorm_SigmaM_le sh) (mul_nonneg hLΛ_nn (norm_nonneg _))
                      _ = (LΛ * ((N : ℝ) * Cξ ^ 2)) * ‖z t₁ - z t₂‖ := by ring
                  have heul := (ode_euler_bounds sp hLz_nn (by positivity [hLΛ_nn, sh.hCξ_nn]) hLz_bd hLd_bd).2
                  calc _ ≤ ∑ j ∈ Finset.range (r' + 1), _ := norm_sum_le _ _
                    _ ≤ ∑ _j ∈ Finset.range (r' + 1), (LΛ * ((N : ℝ) * Cξ ^ 2)) * Lz * η ^ 4 := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        have hjr' : j ≤ r' := by have := Finset.mem_range.mp hj; omega
                        have ht1 : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
                        have ht2 : (j : ℝ) * η ^ 2 + η ^ 2 ∈ Set.Icc 0 T := by
                          rw [show (j : ℝ) * η ^ 2 + η ^ 2 = ((j + 1 : ℕ) : ℝ) * η ^ 2 by push_cast; ring]
                          exact ⟨by positivity,
                            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
                        have h := heul _ ht1 (η ^ 2) (sq_nonneg η) ht2
                        rw [norm_sub_rev] at h
                        rw [show ((j + 1 : ℕ) : ℝ) * η ^ 2 = (j : ℝ) * η ^ 2 + η ^ 2 by push_cast; ring]
                        exact h.trans (le_of_eq (by ring))
                    _ = ((LΛ * ((N : ℝ) * Cξ ^ 2)) * Lz) * (((r' + 1 : ℕ) : ℝ) * η ^ 2) * η ^ 2 := by
                        simp [Finset.sum_const, nsmul_eq_mul]; ring
                    _ ≤ LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T * s := by
                        have hη2_s : η ^ 2 ≤ s :=
                          (show η ^ 2 ≤ η by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hη_1 hη0.le).trans hη_le_s
                        have h1 : (((r' + 1 : ℕ) : ℝ) * η ^ 2) * η ^ 2 ≤ T * s := mul_le_mul hr_time hη2_s (sq_nonneg η) sp.hT.le
                        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ LΛ * ((N : ℝ) * Cξ ^ 2) * Lz by positivity [hLΛ_nn, hLz_nn])
                        exact (le_of_eq (by ring)).trans (h2.trans_eq (by ring))
                -- Bound Term 7: Grönwall sum `∑ aZ j * eZ j`.
                have hT7 : ‖∑ j ∈ Finset.range (r' + 1),
                    (η • (anisoDrift Φ (zpW j)
                        (ntkMatrix Φ (zpW j)) (USeq j) -
                      anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j)) +
                    η • ΛLM j ((Kstar j - ntkMatrix Φ (zpW j)) * USeq j +
                      USeq j * (Kstar j - ntkMatrix Φ (zpW j))))‖ ≤
                    ∑ j ∈ Finset.range (r' + 1), aZ j * eZ j := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
                  have hjr' : j ≤ r' := by have := Finset.mem_range.mp hj; omega
                  simp only [hzpW_eq j (by omega)]
                  set pj := TheoryLab.Support.pref j (by omega) ω
                  have hgj := hprev j (by omega)
                  have hθt_t := (hgood_geom j (by omega) _ hgj).2.2.2.2.2.1
                  have hzp_t := sp.hprojP_inTube _ hθt_t
                  have hfzp := sp.hprojP_fiber _ hθt_t
                  have hnt : (j : ℝ) * η ^ 2 ∈ Set.Icc 0 T := ⟨by positivity,
                    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (sq_nonneg η)).trans hKη⟩
                  have hzt : ∃ t ∈ Set.Icc 0 T, ‖z ((j : ℝ) * η ^ 2) - z t‖ < ρ := ⟨_, hnt, by simpa using sp.hρ⟩
                  have hUf : frobNorm (USeq j) = ‖uAt j pj‖ ^ 2 := by
                    dsimp only [USeq]; rw [dif_pos (show j ≤ r' + 1 by omega)]
                    simp only [frobNorm_vecOuter_eq, sq, pj]
                  have hd1 : ‖η • (anisoDrift Φ (zpAt j pj) (ntkMatrix Φ (zpAt j pj)) (USeq j) -
                      anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j))‖ ≤
                      LD * (η * ‖uAt j pj‖ ^ 2) * eZ j := by
                    rw [norm_smul, Real.norm_of_nonneg hη0.le]
                    have hL : ‖anisoDrift Φ (zpAt j pj) (ntkMatrix Φ (zpAt j pj)) (USeq j) -
                          anisoDrift Φ (z ((j : ℝ) * η ^ 2)) (Kstar j) (USeq j)‖ ≤
                        LD * ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ * frobNorm (USeq j) := by
                      rw [hdef_LD, hdef_LS, hdef_LPV, hdef_LKm]
                      exact norm_anisoDrift_sub_le sp hzp_t hfzp hzt (sp.hz_zero _ hnt) (USeq j)
                    rw [hUf] at hL
                    have heZ : eZ j = ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ := by
                      simp [eZ, show j ≤ m + 1 by omega, pj]
                    rw [heZ]
                    exact (mul_le_mul_of_nonneg_left hL hη0.le).trans (le_of_eq (by ring))
                  have hd2 : ‖η • ΛLM j ((Kstar j - ntkMatrix Φ (zpAt j pj)) * USeq j +
                      USeq j * (Kstar j - ntkMatrix Φ (zpAt j pj)))‖ ≤
                      2 * CΛ * LKm * (η * ‖uAt j pj‖ ^ 2) * eZ j := by
                    let Mdiff : Matrix (Fin N) (Fin N) ℝ :=
                      (Kstar j - ntkMatrix Φ (zpAt j pj)) * USeq j +
                      USeq j * (Kstar j - ntkMatrix Φ (zpAt j pj))
                    change ‖η • ΛLM j Mdiff‖ ≤ 2 * CΛ * LKm * (η * ‖uAt j pj‖ ^ 2) * eZ j
                    have h1 : ‖ΛLM j Mdiff‖ ≤ CΛ * frobNorm Mdiff := hΛ_bd j (by omega) Mdiff
                    have h2 : frobNorm Mdiff ≤
                        2 * LKm * ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ * ‖uAt j pj‖ ^ 2 := by
                      have hKs : frobNorm (Kstar j - ntkMatrix Φ (zpAt j pj)) ≤ LKm * ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ := by
                        have h := frobNorm_ntkMatrix_sub_le sp hzt hzp_t
                        rw [norm_sub_rev, ← hdef_LKm] at h; exact h
                      refine (frobNorm_add_le _ _).trans ?_
                      have hm1 := frobNorm_mul_le (Kstar j - ntkMatrix Φ (zpAt j pj)) (USeq j)
                      have hm2 := frobNorm_mul_le (USeq j) (Kstar j - ntkMatrix Φ (zpAt j pj))
                      rw [hUf] at hm1 hm2
                      have hadd := add_le_add hm1 hm2
                      exact hadd.trans ((add_le_add
                        (mul_le_mul_of_nonneg_right hKs (sq_nonneg ‖uAt j pj‖))
                        (mul_le_mul_of_nonneg_left hKs (sq_nonneg ‖uAt j pj‖))).trans_eq (by ring))
                    have heZ : eZ j = ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ := by
                      simp [eZ, show j ≤ m + 1 by omega, pj]
                    rw [norm_smul, Real.norm_of_nonneg hη0.le, heZ]
                    calc η * ‖ΛLM j Mdiff‖
                        ≤ η * (CΛ * frobNorm Mdiff) := mul_le_mul_of_nonneg_left h1 hη0.le
                      _ ≤ η * (CΛ * (2 * LKm * ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ * ‖uAt j pj‖ ^ 2)) :=
                          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hCΛ_nn) hη0.le
                      _ = 2 * CΛ * LKm * (η * ‖uAt j pj‖ ^ 2) * ‖zpAt j pj - z ((j : ℝ) * η ^ 2)‖ := by ring
                  refine (norm_add_le _ _).trans ((add_le_add hd1 hd2).trans ?_)
                  have ha_eq : aZ j = (LD + 2 * CΛ * LKm) * (η * ‖uAt j pj‖ ^ 2 + η ^ 2) := by
                    dsimp only [aZ]; rw [dif_pos (show j ≤ m by omega), hdef_Ca, huW_eq j (by omega)]
                  have heZ_nn : 0 ≤ eZ j := by simp [eZ, show j ≤ m + 1 by omega]
                  rw [ha_eq]
                  have h1 : 0 ≤ Ca * η ^ 2 * eZ j := mul_nonneg (mul_nonneg hCa_nn (sq_nonneg η)) heZ_nn
                  have hrew : (LD + 2 * CΛ * LKm) * (η * ‖uAt j pj‖ ^ 2 + η ^ 2) * eZ j =
                      LD * (η * ‖uAt j pj‖ ^ 2) * eZ j + 2 * CΛ * LKm * (η * ‖uAt j pj‖ ^ 2) * eZ j + Ca * η ^ 2 * eZ j := by
                    rw [hdef_Ca]; rw [mul_add, add_mul, add_mul, add_mul]
                  exact (le_add_of_nonneg_right h1).trans_eq hrew.symm
                -- Combine all 7 terms via triangle inequality!
                have htri7 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : EuclideanSpace ℝ (Fin P),
                    ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇‖ ≤
                      ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ + ‖x₇‖ := by
                  intro x₁ x₂ x₃ x₄ x₅ x₆ x₇
                  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                    (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
                    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
                    le_rfl)) le_rfl)) le_rfl)) le_rfl)
                have heZ_eq : eZ (r' + 1) = ‖zpAt (r' + 1) (TheoryLab.Support.pref (r' + 1) (by omega) ω) -
                    z (((r' + 1 : ℕ) : ℝ) * η ^ 2)‖ := by simp [eZ, hr]
                rw [heZ_eq, htel_z]
                refine (htri7 _ _ _ _ _ _ _).trans ?_
                have hsum_c : CMzT * s + CMLT * s + (CΛ * Cu ^ 2 + LΛ * Lz * CE) * s +
                    CΛ * CdetU * s + CdetZ * s + LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T * s ≤ Cbase * s := by
                  have hrem : LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T * s ≤
                      (LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T + 1) * s :=
                    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs_pos.le
                  have hCb : Cbase * s = CMzT * s + CMLT * s + (CΛ * Cu ^ 2 + LΛ * Lz * CE) * s +
                      CΛ * CdetU * s + CdetZ * s + (LΛ * ((N : ℝ) * Cξ ^ 2) * Lz * T + 1) * s := by
                    rw [hdef_Cbase]; simp only [add_mul, one_mul, add_assoc]
                  rw [hCb]
                  exact add_le_add le_rfl hrem
                exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6) hT7).trans (add_le_add hsum_c le_rfl)
            have hgron := TheoryLab.Support.discrete_gronwall_exp (K := m + 1) (e := eZ) (a := aZ)
              (ε := Cbase * s) (mul_nonneg hCbase_nn hs_pos.le)
              ha_nn hrec (m + 1) le_rfl
            have hbound : eZ (m + 1) ≤ Rz :=
              hgron.trans (by
                have hexp := Real.exp_le_exp.mpr (ha_sum (m + 1) le_rfl)
                have hm := mul_le_mul_of_nonneg_left hexp (mul_nonneg hCbase_nn hs_pos.le)
                have hRz_eq : Rz = Cbase * s * Real.exp (Ca * (CE + T)) + s := by dsimp [Rz]; rw [hdef_Cz]; rw [add_mul, one_mul]; congr 1; ac_rfl
                rw [hRz_eq]
                exact hm.trans (le_add_of_nonneg_right hs_pos.le))
            simpa [eZ] using hbound
          exact ⟨hgood_m, ⟨hm1, hr1, hδ1, hz1⟩, hen1⟩
    rcases hbad with ⟨k, hk, hgt⟩
    have hgk := hgood_geom k hk _ (hgood_all k hk)
    have htri : ‖(traj k (TheoryLab.Support.pref k hk ω)).1 - z ((k : ℝ) * η ^ 2)‖ ≤
        ‖(traj k (TheoryLab.Support.pref k hk ω)).1 - shd k (TheoryLab.Support.pref k hk ω)‖ +
        ‖shd k (TheoryLab.Support.pref k hk ω) - zpAt k (TheoryLab.Support.pref k hk ω)‖ +
        ‖zpAt k (TheoryLab.Support.pref k hk ω) - z ((k : ℝ) * η ^ 2)‖ := by
      rw [show (traj k (TheoryLab.Support.pref k hk ω)).1 - z ((k : ℝ) * η ^ 2) =
        ((traj k (TheoryLab.Support.pref k hk ω)).1 - shd k (TheoryLab.Support.pref k hk ω)) +
        (shd k (TheoryLab.Support.pref k hk ω) - zpAt k (TheoryLab.Support.pref k hk ω)) +
        (zpAt k (TheoryLab.Support.pref k hk ω) - z ((k : ℝ) * η ^ 2)) by abel]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hle : cm * η + Rδ + Rz ≤ CT * s := by
      have h1 : cm * η ≤ cm * s := mul_le_mul_of_nonneg_left hη_le_s hcm_nn
      have hCT : CT * s = cm * s + Rδ + Rz + s := by dsimp [Rδ, Rz]; rw [hdef_CT]; rw [add_mul, add_mul, add_mul, one_mul]
      rw [hCT]
      exact (add_le_add (add_le_add h1 le_rfl) le_rfl).trans (le_add_of_nonneg_right hs_pos.le)
    have hsh_le := hgk.2.2.2.2.2.2.2.2.2.2.2.1
    exact (not_lt_of_ge ((htri.trans (add_le_add (add_le_add hsh_le hgk.2.2.1) hgk.2.2.2.1)).trans hle)) hgt
  -- Final union bound: `4 * (η / 6) ≤ η`.
  calc (MeasureTheory.Measure.pi fun _ : Fin K => ν) _
      ≤ (MeasureTheory.Measure.pi fun _ : Fin K => ν) (BE ∪ BR ∪ BZ ∪ BL) := MeasureTheory.measure_mono hbad_sub
    _ ≤ (MeasureTheory.Measure.pi fun _ : Fin K => ν) BE +
        (MeasureTheory.Measure.pi fun _ : Fin K => ν) BR +
        (MeasureTheory.Measure.pi fun _ : Fin K => ν) BZ +
        (MeasureTheory.Measure.pi fun _ : Fin K => ν) BL := by
          exact (MeasureTheory.measure_union_le _ _).trans
            (add_le_add ((MeasureTheory.measure_union_le _ _).trans
              (add_le_add (MeasureTheory.measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (η / 6) + ENNReal.ofReal (η / 6) +
        ENNReal.ofReal (η / 6) + ENNReal.ofReal (η / 6) := by
          exact add_le_add (add_le_add (add_le_add hBE_le hBR_le) hBZ_le) hBL_le
    _ = ENNReal.ofReal (4 * (η / 6)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by rw [← mul_div_assoc]; exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 6)).mpr (by rw [mul_comm η 6]; exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 6) hη0.le))

/-! ### Part 7c: Concrete Non-Commuting Pure-Holonomy Witness (`RoPE` Network) -/

/-- 2-output RoPE-rotated linear network `Φ(x, y, z) = (2 (x cos z - y sin z), x sin z + y cos z)`:
constant SPD NTK `K(0, 0, z) = diag(4, 1)`, identically zero symmetric coupling `S⁺ ≡ 0`,
and nonzero skew holonomy `S⁻(e₀, e₁) = -2 e₂` for ALL `z ∈ ℝ`. -/
noncomputable def ropePhi (θ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![2 * (θ 0 * Real.cos (θ 2) - θ 1 * Real.sin (θ 2)),
      θ 0 * Real.sin (θ 2) + θ 1 * Real.cos (θ 2)]

/-- Linear orthogonal projection `Π(x, y, z) = (0, 0, z)` onto the zero-loss fiber `{x = y = 0}`. -/
noncomputable def ropeProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => WithLp.toLp 2 ![0, 0, θ 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- Anisotropic covariance `Σ = ![![8, 4], ![4, 4]]` (`det = 16 > 0`, `tr = 12`). -/
def ropeSigma : Matrix (Fin 2) (Fin 2) ℝ := ![![8, 4], ![4, 4]]

/-- Equal-trace isotropic covariance `Σ_iso = 6 I₂` (`tr = 12`). -/
def ropeIsoSigma : Matrix (Fin 2) (Fin 2) ℝ := ![![6, 0], ![0, 6]]

/-- Exact reduced fiber flow `z(t) = (0, 0, (24 / 5) t)` under `ropeSigma`. -/
noncomputable def ropeZ (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, (24 / 5 : ℝ) * t]

/-- Uniform probability measure on `Fin 4`. -/
noncomputable def ropeNu : MeasureTheory.Measure (Fin 4) :=
  (4⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.count

/-- Pure-integer 4-outcome shock vectors generating `𝔼[ξ] = 0`, `𝔼[ξ ξᵀ] = ![![8, 4], ![4, 4]]`. -/
def ropeXi : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![4, 2], WithLp.toLp 2 ![-4, -2],
    WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![0, -2]]

/-- Open convex cylindrical tube `{θ | θ₀² + θ₁² < 1}`. -/
def ropeTube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {θ | θ 0 ^ 2 + θ 1 ^ 2 < 1}

lemma convex_ropeTube : Convex ℝ ropeTube := by
  intro a ha b hb u v hu hv huv
  change (u * a 0 + v * b 0) ^ 2 + (u * a 1 + v * b 1) ^ 2 < 1
  have h1 : (u * a 0 + v * b 0) ^ 2 + (u * a 1 + v * b 1) ^ 2 ≤
      u * (a 0 ^ 2 + a 1 ^ 2) + v * (b 0 ^ 2 + b 1 ^ 2) := by
    have : u * v * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) ≥ 0 := by positivity
    nlinarith [show v = 1 - u by linarith]
  have h2 : u * (a 0 ^ 2 + a 1 ^ 2) + v * (b 0 ^ 2 + b 1 ^ 2) < u * 1 + v * 1 := by
    by_cases hu0 : u = 0
    · subst hu0; simp_all [ropeTube]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      nlinarith [ha.out, hb.out]
  linarith

lemma mem_ropeTube_of_dist {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∃ t ∈ Set.Icc (0 : ℝ) 1, ‖x - ropeZ t‖ < 1) : x ∈ ropeTube := by
  rcases hx with ⟨t, _, hlt⟩
  have hsq : ‖x - ropeZ t‖ ^ 2 < 1 := by nlinarith [norm_nonneg (x - ropeZ t)]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simp only [PiLp.sub_apply, ropeZ, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, sub_zero] at hsq
  change x 0 ^ 2 + x 1 ^ 2 < 1
  nlinarith [sq_nonneg (x 2 - (24 / 5 : ℝ) * t)]

/-- Exact Jacobian `D ropePhi(θ)` as a continuous linear map. -/
noncomputable def ropeJac (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2
        ![2 * Real.cos (θ 2) * v 0 - 2 * Real.sin (θ 2) * v 1 -
            2 * (θ 0 * Real.sin (θ 2) + θ 1 * Real.cos (θ 2)) * v 2,
          Real.sin (θ 2) * v 0 + Real.cos (θ 2) * v 1 +
            (θ 0 * Real.cos (θ 2) - θ 1 * Real.sin (θ 2)) * v 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp <;> ring }

/-- Exact horizontal lift `X_a(θ) = J(θ)ᵀ a`. -/
noncomputable def ropeHoriz (a : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * a 0 * Real.cos (θ 2) + a 1 * Real.sin (θ 2),
      -2 * a 0 * Real.sin (θ 2) + a 1 * Real.cos (θ 2),
      -2 * a 0 * (θ 0 * Real.sin (θ 2) + θ 1 * Real.cos (θ 2)) +
        a 1 * (θ 0 * Real.cos (θ 2) - θ 1 * Real.sin (θ 2))]

/-- Exact derivative `D(ropeHoriz a)(θ)`. -/
noncomputable def ropeHorizJac (a : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        let p := -2 * a 0 * Real.sin (θ 2) + a 1 * Real.cos (θ 2)
        let q := -2 * a 0 * Real.cos (θ 2) - a 1 * Real.sin (θ 2)
        let r := -2 * a 0 * (θ 0 * Real.cos (θ 2) - θ 1 * Real.sin (θ 2)) -
          a 1 * (θ 0 * Real.sin (θ 2) + θ 1 * Real.cos (θ 2))
        WithLp.toLp 2 ![p * v 2, q * v 2, p * v 0 + q * v 1 + r * v 2]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }

lemma ropePhi_hasFDerivAt (θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt ropePhi (ropeJac θ) θ := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) θ :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.cos (x 2))
      ((-Real.sin (θ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ 2)).comp_hasFDerivAt θ (hp 2)
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.sin (x 2))
      ((Real.cos (θ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ 2)).comp_hasFDerivAt θ (hp 2)
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) =>
      2 * (x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2))) _ θ :=
    (((hp 0).mul hcos).sub ((hp 1).mul hsin)).const_mul 2
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) =>
      x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2)) _ θ :=
    ((hp 0).mul hsin).add ((hp 1).mul hcos)
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (ropePhi x).ofLp)
      (ContinuousLinearMap.pi fun i : Fin 2 => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ropeJac θ)) θ := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · convert h0 using 1; ext v; simp [ropeJac]; ring
    · convert h1 using 1; ext v; simp [ropeJac]; ring
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  convert hcomp using 1

lemma ropePhi_contDiff : ContDiff ℝ 2 ropePhi := by
  have hp : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpi : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) => (ropePhi x).ofLp) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.mul (((hp 0).mul (Real.contDiff_cos.comp (hp 2))).sub
          ((hp 1).mul (Real.contDiff_sin.comp (hp 2))))
      · exact ((hp 0).mul (Real.contDiff_sin.comp (hp 2))).add
          ((hp 1).mul (Real.contDiff_cos.comp (hp 2)))
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma ropeHoriz_eq (a : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    horizField ropePhi a θ = ropeHoriz a θ := by
  apply ext_inner_right ℝ; intro w
  rw [inner_horizField_eq_inner_fderiv a (ropePhi_hasFDerivAt θ).differentiableAt w,
    (ropePhi_hasFDerivAt θ).fderiv]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two, ropeHoriz, ropeJac,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma ropeHoriz_hasFDerivAt (a : EuclideanSpace ℝ (Fin 2)) (θ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (horizField ropePhi a) (ropeHorizJac a θ) θ := by
  have heq : horizField ropePhi a = ropeHoriz a := funext (ropeHoriz_eq a)
  rw [heq]
  have hp : ∀ i : Fin 3, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i) (EuclideanSpace.proj (𝕜 := ℝ) i) θ :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcos : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.cos (x 2))
      ((-Real.sin (θ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (θ 2)).comp_hasFDerivAt θ (hp 2)
  have hsin : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.sin (x 2))
      ((Real.cos (θ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 2) θ := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ 2)).comp_hasFDerivAt θ (hp 2)
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => 2 * a 0 * Real.cos (x 2) + a 1 * Real.sin (x 2)) _ θ :=
    (hcos.const_mul (2 * a 0)).add (hsin.const_mul (a 1))
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => -2 * a 0 * Real.sin (x 2) + a 1 * Real.cos (x 2)) _ θ :=
    (hsin.const_mul (-2 * a 0)).add (hcos.const_mul (a 1))
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) =>
      -2 * a 0 * (x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2)) +
        a 1 * (x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2))) _ θ :=
    ((((hp 0).mul hsin).add ((hp 1).mul hcos)).const_mul (-2 * a 0)).add
      ((((hp 0).mul hcos).sub ((hp 1).mul hsin)).const_mul (a 1))
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => (ropeHoriz a x).ofLp)
      (ContinuousLinearMap.pi fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).comp (ropeHorizJac a θ)) θ := by
    refine hasFDerivAt_pi.mpr fun i => ?_
    fin_cases i
    · convert h0 using 1; ext v; simp [ropeHorizJac]; ring
    · convert h1 using 1; ext v; simp [ropeHorizJac]; ring
    · convert h2 using 1; ext v; simp [ropeHorizJac]; ring
  have hcomp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  convert hcomp using 1

lemma rope_ntkMatrix_fiber (z : ℝ) :
    ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]) = ![![4, 0], ![0, 1]] := by
  ext i j
  have hsc : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
  simp only [ntkMatrix, Matrix.of_apply, ntk2, ropeHoriz_eq, ropeHoriz, basisVec,
    PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith [hsc]

lemma rope_vertSpace_fiber (z : ℝ) :
    ∀ v : EuclideanSpace ℝ (Fin 3),
      v ∈ vertSpace ropePhi (WithLp.toLp 2 ![0, 0, z]) ↔ v 0 = 0 ∧ v 1 = 0 := by
  intro v
  have hsc : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
  change fderiv ℝ ropePhi (WithLp.toLp 2 ![0, 0, z]) v = 0 ↔ v 0 = 0 ∧ v 1 = 0
  rw [(ropePhi_hasFDerivAt (WithLp.toLp 2 ![0, 0, z])).fderiv]
  constructor
  · intro h
    have h0 : 2 * Real.cos z * v 0 - 2 * Real.sin z * v 1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
      simpa [ropeJac] using this
    have h1 : Real.sin z * v 0 + Real.cos z * v 1 = 0 := by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
      simpa [ropeJac] using this
    exact ⟨by linear_combination (Real.cos z / 2) * h0 + Real.sin z * h1 - v 0 * hsc,
           by linear_combination -(Real.sin z / 2) * h0 + Real.cos z * h1 - v 1 * hsc⟩
  · rintro ⟨hv0, hv1⟩
    ext i; fin_cases i <;> simp [ropeJac, hv0, hv1]

lemma rope_vertProj_fiber (z : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    vertProj ropePhi (WithLp.toLp 2 ![0, 0, z]) w = WithLp.toLp 2 ![0, 0, w 2] := by
  have hmem : WithLp.toLp 2 ![0, 0, w 2] ∈ vertSpace ropePhi (WithLp.toLp 2 ![0, 0, z]) :=
    (rope_vertSpace_fiber z _).mpr ⟨rfl, rfl⟩
  have hsub : w - WithLp.toLp 2 ![0, 0, w 2] ∈ (vertSpace ropePhi (WithLp.toLp 2 ![0, 0, z]))ᗮ := by
    intro v hv
    rcases (rope_vertSpace_fiber z v).mp hv with ⟨hv0, hv1⟩
    simp [PiLp.inner_apply, Fin.sum_univ_three, hv0, hv1]
  have hp := Submodule.starProjection_eq_self_iff.mpr hmem
  have h0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr hsub
  have := map_sub (vertSpace ropePhi (WithLp.toLp 2 ![0, 0, z])).starProjection w (WithLp.toLp 2 ![0, 0, w 2])
  rw [h0, hp] at this
  exact sub_eq_zero.mp this.symm

lemma rope_vertCoupling_fiber (z : ℝ) (i j : Fin 2) :
    vertCoupling ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) =
      WithLp.toLp 2 ![0, 0, if i = 0 ∧ j = 1 then (-2 : ℝ) else if i = 1 ∧ j = 0 then (2 : ℝ) else 0] := by
  have hsc : Real.sin z ^ 2 + Real.cos z ^ 2 = 1 := Real.sin_sq_add_cos_sq z
  unfold vertCoupling rawCoupling
  rw [(ropeHoriz_hasFDerivAt (basisVec i) _).fderiv, ropeHoriz_eq, rope_vertProj_fiber]
  ext k; fin_cases k
  · rfl
  · rfl
  · fin_cases i <;> fin_cases j <;>
      simp [ropeHorizJac, ropeHoriz, basisVec] <;> nlinarith [hsc]

private lemma rope_jac_bd_tube : ∀ θ ∈ ropeTube, ‖ropeJac θ‖ ≤ 10 := by
  intro θ hθ
  have hxy : θ 0 ^ 2 + θ 1 ^ 2 ≤ 1 := hθ.le
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
  have hθ0 : |θ 0| ≤ 1 := by
    have : θ 0 ^ 2 ≤ 1 := by linarith [hxy, sq_nonneg (θ 1)]
    nlinarith only [this, abs_nonneg (θ 0), sq_abs (θ 0)]
  have hθ1 : |θ 1| ≤ 1 := by
    have : θ 1 ^ 2 ≤ 1 := by linarith [hxy, sq_nonneg (θ 0)]
    nlinarith only [this, abs_nonneg (θ 1), sq_abs (θ 1)]
  have hs : |Real.sin (θ 2)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (θ 2)| ≤ 1 := Real.abs_cos_le_one _
  have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : |(ropeJac θ v) 0| ≤ 8 * ‖v‖ := by
    simp only [ropeJac, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero]
    have hsc1 : |θ 0 * Real.sin (θ 2) + θ 1 * Real.cos (θ 2)| ≤ 2 :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]
        have a := mul_le_mul hθ0 hs (abs_nonneg _) zero_le_one
        have b := mul_le_mul hθ1 hc (abs_nonneg _) zero_le_one
        linarith)
    refine ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
    simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have a := mul_le_mul hc (hv 0) (abs_nonneg _) zero_le_one
    have b := mul_le_mul hs (hv 1) (abs_nonneg _) zero_le_one
    have c := mul_le_mul hsc1 (hv 2) (abs_nonneg _) (by norm_num)
    linarith
  have h1 : |(ropeJac θ v) 1| ≤ 4 * ‖v‖ := by
    simp only [ropeJac, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val]
    have hsc2 : |θ 0 * Real.cos (θ 2) - θ 1 * Real.sin (θ 2)| ≤ 2 :=
      (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul]
        have a := mul_le_mul hθ0 hc (abs_nonneg _) zero_le_one
        have b := mul_le_mul hθ1 hs (abs_nonneg _) zero_le_one
        linarith)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul]
    have a := mul_le_mul hs (hv 0) (abs_nonneg _) zero_le_one
    have b := mul_le_mul hc (hv 1) (abs_nonneg _) zero_le_one
    have c := mul_le_mul hsc2 (hv 2) (abs_nonneg _) (by norm_num)
    linarith
  have hsq : ‖ropeJac θ v‖ ^ 2 ≤ (10 * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have s0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith only [s0, s1, sq_nonneg ‖v‖]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma rope_cos_lip (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    |Real.cos (x₁ 2) - Real.cos (x₂ 2)| ≤ ‖x₁ - x₂‖ := by
  have h1 : |Real.cos (x₁ 2) - Real.cos (x₂ 2)| ≤ |x₁ 2 - x₂ 2| := by
    simpa [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.cos) (C := 1)
        (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
        (fun x _ => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x)
        convex_univ (Set.mem_univ _) (Set.mem_univ _))
  exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 2)

private lemma rope_sin_lip (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) :
    |Real.sin (x₁ 2) - Real.sin (x₂ 2)| ≤ ‖x₁ - x₂‖ := by
  have h1 : |Real.sin (x₁ 2) - Real.sin (x₂ 2)| ≤ |x₁ 2 - x₂ 2| := by
    simpa [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sin) (C := 1)
        (fun x _ => (Real.hasDerivAt_sin x).hasDerivWithinAt)
        (fun x _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one x)
        convex_univ (Set.mem_univ _) (Set.mem_univ _))
  exact h1.trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 2)

private lemma rope_cs_diff_le {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    (hx1 : x₁ ∈ ropeTube) :
    |(x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2)) -
      (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2))| ≤ 4 * ‖x₁ - x₂‖ := by
  have hsin_l := rope_sin_lip x₁ x₂
  have hcos_l := rope_cos_lip x₁ x₂
  have hdx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
  have hdx1 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
  have hx10 : |x₁ 0| ≤ 1 := by
    have : x₁ 0 ^ 2 ≤ 1 := by linarith [hx1.out, sq_nonneg (x₁ 1)]
    nlinarith only [this, abs_nonneg (x₁ 0), sq_abs (x₁ 0)]
  have hx11 : |x₁ 1| ≤ 1 := by
    have : x₁ 1 ^ 2 ≤ 1 := by linarith [hx1.out, sq_nonneg (x₁ 0)]
    nlinarith only [this, abs_nonneg (x₁ 1), sq_abs (x₁ 1)]
  have hs2 : |Real.sin (x₂ 2)| ≤ 1 := Real.abs_sin_le_one _
  have hc2 : |Real.cos (x₂ 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsp : (x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2)) -
      (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2)) =
      x₁ 0 * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) + (x₁ 0 - x₂ 0) * Real.sin (x₂ 2) +
      x₁ 1 * (Real.cos (x₁ 2) - Real.cos (x₂ 2)) + (x₁ 1 - x₂ 1) * Real.cos (x₂ 2) := by ring
  rw [hsp]
  calc _ ≤ |x₁ 0| * |Real.sin (x₁ 2) - Real.sin (x₂ 2)| + |x₁ 0 - x₂ 0| * |Real.sin (x₂ 2)| +
        |x₁ 1| * |Real.cos (x₁ 2) - Real.cos (x₂ 2)| + |x₁ 1 - x₂ 1| * |Real.cos (x₂ 2)| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul])))
            (by rw [abs_mul]))) (by rw [abs_mul]))
    _ ≤ 1 * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * 1 + 1 * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * 1 :=
          add_le_add (add_le_add (add_le_add
            (mul_le_mul hx10 hsin_l (abs_nonneg _) zero_le_one)
            (mul_le_mul hdx0 hs2 (abs_nonneg _) (norm_nonneg _)))
            (mul_le_mul hx11 hcos_l (abs_nonneg _) zero_le_one))
            (mul_le_mul hdx1 hc2 (abs_nonneg _) (norm_nonneg _))
    _ = 4 * ‖x₁ - x₂‖ := by ring

private lemma rope_cc_diff_le {x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    (hx1 : x₁ ∈ ropeTube) :
    |(x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
      (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2))| ≤ 4 * ‖x₁ - x₂‖ := by
  have hsin_l := rope_sin_lip x₁ x₂
  have hcos_l := rope_cos_lip x₁ x₂
  have hdx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 0
  have hdx1 : |x₁ 1 - x₂ 1| ≤ ‖x₁ - x₂‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x₁ - x₂) 1
  have hx10 : |x₁ 0| ≤ 1 := by
    have : x₁ 0 ^ 2 ≤ 1 := by linarith [hx1.out, sq_nonneg (x₁ 1)]
    nlinarith only [this, abs_nonneg (x₁ 0), sq_abs (x₁ 0)]
  have hx11 : |x₁ 1| ≤ 1 := by
    have : x₁ 1 ^ 2 ≤ 1 := by linarith [hx1.out, sq_nonneg (x₁ 0)]
    nlinarith only [this, abs_nonneg (x₁ 1), sq_abs (x₁ 1)]
  have hs2 : |Real.sin (x₂ 2)| ≤ 1 := Real.abs_sin_le_one _
  have hc2 : |Real.cos (x₂ 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsp : (x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
      (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2)) =
      x₁ 0 * (Real.cos (x₁ 2) - Real.cos (x₂ 2)) + (x₁ 0 - x₂ 0) * Real.cos (x₂ 2) -
      (x₁ 1 * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) + (x₁ 1 - x₂ 1) * Real.sin (x₂ 2)) := by ring
  rw [hsp]
  calc _ ≤ |x₁ 0| * |Real.cos (x₁ 2) - Real.cos (x₂ 2)| + |x₁ 0 - x₂ 0| * |Real.cos (x₂ 2)| +
        (|x₁ 1| * |Real.sin (x₁ 2) - Real.sin (x₂ 2)| + |x₁ 1 - x₂ 1| * |Real.sin (x₂ 2)|) := by
          refine (abs_sub _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul])))
            ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))))
    _ ≤ 1 * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * 1 + (1 * ‖x₁ - x₂‖ + ‖x₁ - x₂‖ * 1) :=
          add_le_add (add_le_add
            (mul_le_mul hx10 hcos_l (abs_nonneg _) zero_le_one)
            (mul_le_mul hdx0 hc2 (abs_nonneg _) (norm_nonneg _)))
            (add_le_add
            (mul_le_mul hx11 hsin_l (abs_nonneg _) zero_le_one)
            (mul_le_mul hdx1 hs2 (abs_nonneg _) (norm_nonneg _)))
    _ = 4 * ‖x₁ - x₂‖ := by ring

private lemma rope_jac_lip_tube :
    ∀ x₁ ∈ ropeTube, ∀ x₂ ∈ ropeTube, ‖ropeJac x₁ - ropeJac x₂‖ ≤ 24 * ‖x₁ - x₂‖ := by
  intro x₁ hx1 x₂ _hx2
  have hcos_l := rope_cos_lip x₁ x₂
  have hsin_l := rope_sin_lip x₁ x₂
  have hcs_d := rope_cs_diff_le (x₂ := x₂) hx1
  have hcc_d := rope_cc_diff_le (x₂ := x₂) hx1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : |((ropeJac x₁ - ropeJac x₂) v) 0| ≤ 12 * ‖x₁ - x₂‖ * ‖v‖ := by
    have heq : ((ropeJac x₁ - ropeJac x₂) v) 0 =
        2 * (Real.cos (x₁ 2) - Real.cos (x₂ 2)) * v 0 -
        2 * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) * v 1 -
        2 * ((x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2)) -
          (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2))) * v 2 := by
      simp [ropeJac]; ring
    rw [heq]
    calc _ ≤ 2 * |Real.cos (x₁ 2) - Real.cos (x₂ 2)| * |v 0| +
          2 * |Real.sin (x₁ 2) - Real.sin (x₂ 2)| * |v 1| +
          2 * |(x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2)) -
            (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2))| * |v 2| := by
            refine (abs_sub _ _).trans (add_le_add
              ((abs_sub _ _).trans (add_le_add (by simp [abs_mul]) (by simp [abs_mul])))
              (by simp [abs_mul]))
      _ ≤ 2 * ‖x₁ - x₂‖ * ‖v‖ + 2 * ‖x₁ - x₂‖ * ‖v‖ + 2 * (4 * ‖x₁ - x₂‖) * ‖v‖ :=
            add_le_add (add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_left hcos_l (by norm_num)) (hv 0) (abs_nonneg _) (by positivity))
              (mul_le_mul (mul_le_mul_of_nonneg_left hsin_l (by norm_num)) (hv 1) (abs_nonneg _) (by positivity)))
              (mul_le_mul (mul_le_mul_of_nonneg_left hcs_d (by norm_num)) (hv 2) (abs_nonneg _) (by positivity))
      _ = 12 * ‖x₁ - x₂‖ * ‖v‖ := by ring
  have h1 : |((ropeJac x₁ - ropeJac x₂) v) 1| ≤ 6 * ‖x₁ - x₂‖ * ‖v‖ := by
    have heq : ((ropeJac x₁ - ropeJac x₂) v) 1 =
        (Real.sin (x₁ 2) - Real.sin (x₂ 2)) * v 0 +
        (Real.cos (x₁ 2) - Real.cos (x₂ 2)) * v 1 +
        ((x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
          (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2))) * v 2 := by
      simp [ropeJac]; ring
    rw [heq]
    calc _ ≤ |Real.sin (x₁ 2) - Real.sin (x₂ 2)| * |v 0| +
          |Real.cos (x₁ 2) - Real.cos (x₂ 2)| * |v 1| +
          |(x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
            (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2))| * |v 2| := by
            refine (abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul])))
              (by rw [abs_mul]))
      _ ≤ ‖x₁ - x₂‖ * ‖v‖ + ‖x₁ - x₂‖ * ‖v‖ + (4 * ‖x₁ - x₂‖) * ‖v‖ :=
            add_le_add (add_le_add
              (mul_le_mul hsin_l (hv 0) (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hcos_l (hv 1) (abs_nonneg _) (norm_nonneg _)))
              (mul_le_mul hcc_d (hv 2) (abs_nonneg _) (by positivity))
      _ = 6 * ‖x₁ - x₂‖ * ‖v‖ := by ring
  have hsq : ‖(ropeJac x₁ - ropeJac x₂) v‖ ^ 2 ≤ (24 * ‖x₁ - x₂‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have s0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith only [s0, s1, sq_nonneg (‖x₁ - x₂‖ * ‖v‖)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma rope_X_d1_bd_tube :
    ∀ x ∈ ropeTube, ∀ a : EuclideanSpace ℝ (Fin 2), ‖ropeHorizJac a x‖ ≤ 24 * ‖a‖ := by
  intro x hx a
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 1
  have hx0 : |x 0| ≤ 1 := by
    have : x 0 ^ 2 ≤ 1 := by linarith [hx.out, sq_nonneg (x 1)]
    nlinarith only [this, abs_nonneg (x 0), sq_abs (x 0)]
  have hx1 : |x 1| ≤ 1 := by
    have : x 1 ^ 2 ≤ 1 := by linarith [hx.out, sq_nonneg (x 0)]
    nlinarith only [this, abs_nonneg (x 1), sq_abs (x 1)]
  have hs : |Real.sin (x 2)| ≤ 1 := Real.abs_sin_le_one _
  have hc : |Real.cos (x 2)| ≤ 1 := Real.abs_cos_le_one _
  have hp_le : |-2 * a 0 * Real.sin (x 2) + a 1 * Real.cos (x 2)| ≤ 3 * ‖a‖ := by
    calc _ ≤ 2 * |a 0| * |Real.sin (x 2)| + |a 1| * |Real.cos (x 2)| := by
          refine (abs_add_le _ _).trans (add_le_add (by simp [abs_mul]) (by rw [abs_mul]))
      _ ≤ 2 * ‖a‖ * 1 + ‖a‖ * 1 :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num)) hs (abs_nonneg _) (by positivity))
            (mul_le_mul ha1 hc (abs_nonneg _) (norm_nonneg _))
      _ = 3 * ‖a‖ := by ring
  have hq_le : |-2 * a 0 * Real.cos (x 2) - a 1 * Real.sin (x 2)| ≤ 3 * ‖a‖ := by
    calc _ ≤ 2 * |a 0| * |Real.cos (x 2)| + |a 1| * |Real.sin (x 2)| := by
          refine (abs_sub _ _).trans (add_le_add (by simp [abs_mul]) (by rw [abs_mul]))
      _ ≤ 2 * ‖a‖ * 1 + ‖a‖ * 1 :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num)) hc (abs_nonneg _) (by positivity))
            (mul_le_mul ha1 hs (abs_nonneg _) (norm_nonneg _))
      _ = 3 * ‖a‖ := by ring
  have hr_le : |-2 * a 0 * (x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2)) -
      a 1 * (x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2))| ≤ 6 * ‖a‖ := by
    have h1 : |x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2)| ≤ 2 := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith only [mul_le_mul hx0 hc (abs_nonneg _) zero_le_one, mul_le_mul hx1 hs (abs_nonneg _) zero_le_one]
    have h2 : |x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2)| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      linarith only [mul_le_mul hx0 hs (abs_nonneg _) zero_le_one, mul_le_mul hx1 hc (abs_nonneg _) zero_le_one]
    calc _ ≤ 2 * |a 0| * |x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2)| +
          |a 1| * |x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2)| := by
          refine (abs_sub _ _).trans (add_le_add (by simp [abs_mul]) (by rw [abs_mul]))
      _ ≤ 2 * ‖a‖ * 2 + ‖a‖ * 2 :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num)) h1 (abs_nonneg _) (by positivity))
            (mul_le_mul ha1 h2 (abs_nonneg _) (norm_nonneg _))
      _ = 6 * ‖a‖ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : |(ropeHorizJac a x v) 0| ≤ 3 * ‖a‖ * ‖v‖ := by
    simp only [ropeHorizJac, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, abs_mul]
    exact mul_le_mul hp_le (hv 2) (abs_nonneg _) (by positivity)
  have h1 : |(ropeHorizJac a x v) 1| ≤ 3 * ‖a‖ * ‖v‖ := by
    simp only [ropeHorizJac, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val, abs_mul]
    exact mul_le_mul hq_le (hv 2) (abs_nonneg _) (by positivity)
  have h2 : |(ropeHorizJac a x v) 2| ≤ 12 * ‖a‖ * ‖v‖ := by
    simp only [ropeHorizJac, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have t0 := mul_le_mul hp_le (hv 0) (abs_nonneg _) (by positivity)
    have t1 := mul_le_mul hq_le (hv 1) (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul hr_le (hv 2) (abs_nonneg _) (by positivity)
    linarith only [t0, t1, t2]
  have hsq : ‖ropeHorizJac a x v‖ ^ 2 ≤ (24 * ‖a‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
    have s0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith only [s0, s1, s2, sq_nonneg (‖a‖ * ‖v‖)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma rope_X_d2_lip_tube :
    ∀ x₁ ∈ ropeTube, ∀ x₂ ∈ ropeTube, ∀ a : EuclideanSpace ℝ (Fin 2),
      ‖ropeHorizJac a x₁ - ropeHorizJac a x₂‖ ≤ 48 * ‖a‖ * ‖x₁ - x₂‖ := by
  intro x₁ hx1 x₂ _hx2 a
  have ha0 : |a 0| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 0
  have ha1 : |a 1| ≤ ‖a‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le a 1
  have hcos_l := rope_cos_lip x₁ x₂
  have hsin_l := rope_sin_lip x₁ x₂
  have hcs_d := rope_cs_diff_le (x₂ := x₂) hx1
  have hcc_d := rope_cc_diff_le (x₂ := x₂) hx1
  have habs_neg2 : |(-2 : ℝ)| = 2 := by norm_num
  have hp_d : |(-2 * a 0 * Real.sin (x₁ 2) + a 1 * Real.cos (x₁ 2)) -
      (-2 * a 0 * Real.sin (x₂ 2) + a 1 * Real.cos (x₂ 2))| ≤ 3 * ‖a‖ * ‖x₁ - x₂‖ := by
    have : (-2 * a 0 * Real.sin (x₁ 2) + a 1 * Real.cos (x₁ 2)) -
        (-2 * a 0 * Real.sin (x₂ 2) + a 1 * Real.cos (x₂ 2)) =
        -2 * a 0 * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) + a 1 * (Real.cos (x₁ 2) - Real.cos (x₂ 2)) := by ring
    rw [this]; refine (abs_add_le _ _).trans ?_; simp only [abs_mul, habs_neg2]
    have t0 := mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 2)) hsin_l (abs_nonneg _) (by positivity)
    have t1 := mul_le_mul ha1 hcos_l (abs_nonneg _) (norm_nonneg _)
    linarith only [t0, t1]
  have hq_d : |(-2 * a 0 * Real.cos (x₁ 2) - a 1 * Real.sin (x₁ 2)) -
      (-2 * a 0 * Real.cos (x₂ 2) - a 1 * Real.sin (x₂ 2))| ≤ 3 * ‖a‖ * ‖x₁ - x₂‖ := by
    have : (-2 * a 0 * Real.cos (x₁ 2) - a 1 * Real.sin (x₁ 2)) -
        (-2 * a 0 * Real.cos (x₂ 2) - a 1 * Real.sin (x₂ 2)) =
        -2 * a 0 * (Real.cos (x₁ 2) - Real.cos (x₂ 2)) - a 1 * (Real.sin (x₁ 2) - Real.sin (x₂ 2)) := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; simp only [abs_mul, habs_neg2]
    have t0 := mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 2)) hcos_l (abs_nonneg _) (by positivity)
    have t1 := mul_le_mul ha1 hsin_l (abs_nonneg _) (norm_nonneg _)
    linarith only [t0, t1]
  have hr_d : |(-2 * a 0 * (x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
      a 1 * (x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2))) -
      (-2 * a 0 * (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2)) -
      a 1 * (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2)))| ≤ 12 * ‖a‖ * ‖x₁ - x₂‖ := by
    have : (-2 * a 0 * (x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
        a 1 * (x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2))) -
        (-2 * a 0 * (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2)) -
        a 1 * (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2))) =
        -2 * a 0 * ((x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
        (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2))) -
        a 1 * ((x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2)) -
        (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2))) := by ring
    rw [this]; refine (abs_sub _ _).trans ?_; simp only [abs_mul, habs_neg2]
    have t0 := mul_le_mul (mul_le_mul_of_nonneg_left ha0 (by norm_num : (0 : ℝ) ≤ 2)) hcc_d (abs_nonneg _) (by positivity)
    have t1 := mul_le_mul ha1 hcs_d (abs_nonneg _) (norm_nonneg _)
    linarith only [t0, t1]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hv : ∀ i : Fin 3, |v i| ≤ ‖v‖ := fun i => by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  have h0 : |((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 0| ≤ 3 * ‖a‖ * ‖x₁ - x₂‖ * ‖v‖ := by
    have : ((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 0 =
        ((-2 * a 0 * Real.sin (x₁ 2) + a 1 * Real.cos (x₁ 2)) -
          (-2 * a 0 * Real.sin (x₂ 2) + a 1 * Real.cos (x₂ 2))) * v 2 := by simp [ropeHorizJac]; ring
    rw [this, abs_mul]; exact mul_le_mul hp_d (hv 2) (abs_nonneg _) (by positivity)
  have h1 : |((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 1| ≤ 3 * ‖a‖ * ‖x₁ - x₂‖ * ‖v‖ := by
    have : ((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 1 =
        ((-2 * a 0 * Real.cos (x₁ 2) - a 1 * Real.sin (x₁ 2)) -
          (-2 * a 0 * Real.cos (x₂ 2) - a 1 * Real.sin (x₂ 2))) * v 2 := by simp [ropeHorizJac]; ring
    rw [this, abs_mul]; exact mul_le_mul hq_d (hv 2) (abs_nonneg _) (by positivity)
  have h2 : |((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 2| ≤ 18 * ‖a‖ * ‖x₁ - x₂‖ * ‖v‖ := by
    have : ((ropeHorizJac a x₁ - ropeHorizJac a x₂) v) 2 =
        ((-2 * a 0 * Real.sin (x₁ 2) + a 1 * Real.cos (x₁ 2)) -
          (-2 * a 0 * Real.sin (x₂ 2) + a 1 * Real.cos (x₂ 2))) * v 0 +
        ((-2 * a 0 * Real.cos (x₁ 2) - a 1 * Real.sin (x₁ 2)) -
          (-2 * a 0 * Real.cos (x₂ 2) - a 1 * Real.sin (x₂ 2))) * v 1 +
        ((-2 * a 0 * (x₁ 0 * Real.cos (x₁ 2) - x₁ 1 * Real.sin (x₁ 2)) -
          a 1 * (x₁ 0 * Real.sin (x₁ 2) + x₁ 1 * Real.cos (x₁ 2))) -
          (-2 * a 0 * (x₂ 0 * Real.cos (x₂ 2) - x₂ 1 * Real.sin (x₂ 2)) -
          a 1 * (x₂ 0 * Real.sin (x₂ 2) + x₂ 1 * Real.cos (x₂ 2)))) * v 2 := by simp [ropeHorizJac]; ring
    rw [this]; refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul]
    have t0 := mul_le_mul hp_d (hv 0) (abs_nonneg _) (by positivity)
    have t1 := mul_le_mul hq_d (hv 1) (abs_nonneg _) (by positivity)
    have t2 := mul_le_mul hr_d (hv 2) (abs_nonneg _) (by positivity)
    linarith only [t0, t1, t2]
  have hsq : ‖(ropeHorizJac a x₁ - ropeHorizJac a x₂) v‖ ^ 2 ≤ (48 * ‖a‖ * ‖x₁ - x₂‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs]
    have s0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have s1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith only [s0, s1, s2, sq_nonneg (‖a‖ * ‖x₁ - x₂‖ * ‖v‖)]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma rope_tay2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 3) → F)
    (df : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] F)
    (L : ℝ) (hL : 0 ≤ L) (hdf : ∀ x, HasFDerivAt f (df x) x)
    (hlip : ∀ x₁ ∈ ropeTube, ∀ x₂ ∈ ropeTube, ‖df x₁ - df x₂‖ ≤ L * ‖x₁ - x₂‖)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hx1 : x₁ ∈ ropeTube) (hx2 : x₂ ∈ ropeTube) :
    ‖f x₁ - f x₂ - df x₂ (x₁ - x₂)‖ ≤ L * ‖x₁ - x₂‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 3) → F := fun x => f x - df x₂ x
  have hgb : ∀ x ∈ segment ℝ x₂ x₁, ‖df x - df x₂‖ ≤ L * ‖x₁ - x₂‖ := by
    intro x hx
    have hm := convex_ropeTube.segment_subset hx2 hx1 hx
    rcases hx with ⟨a, b, _ha, hb, hab, rfl⟩
    have hsub : ‖(a • x₂ + b • x₁) - x₂‖ ≤ ‖x₁ - x₂‖ := by
      have heq : a • x₂ + b • x₁ - x₂ = b • (x₁ - x₂) := by
        rw [show a = 1 - b by linarith only [hab], sub_smul, one_smul, smul_sub]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [_ha, hab])
    exact (hlip _ hm x₂ hx2).trans (mul_le_mul_of_nonneg_left hsub hL)
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := g)
    (fun x _ => ((hdf x).sub (df x₂).hasFDerivAt).hasFDerivWithinAt) hgb
    (convex_segment x₂ x₁) (left_mem_segment ℝ x₂ x₁) (right_mem_segment ℝ x₂ x₁)
  have heq : g x₁ - g x₂ = f x₁ - f x₂ - df x₂ (x₁ - x₂) := by simp [g, map_sub]; abel
  rw [heq] at hmv
  exact hmv.trans (le_of_eq (by ring))

private lemma rope_lip {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 3) → F)
    (df : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] F)
    (L : ℝ) (hdf : ∀ x, HasFDerivAt f (df x) x) (hbd : ∀ x ∈ ropeTube, ‖df x‖ ≤ L)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 3)} (hx1 : x₁ ∈ ropeTube) (hx2 : x₂ ∈ ropeTube) :
    ‖f x₁ - f x₂‖ ≤ L * ‖x₁ - x₂‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hdf x).hasFDerivWithinAt) hbd convex_ropeTube hx2 hx1

private lemma rope_zero_coords {x : EuclideanSpace ℝ (Fin 3)} (hfx : ropePhi x = 0) :
    x 0 = 0 ∧ x 1 = 0 := by
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have a0 : 2 * (x 0 * Real.cos (x 2) - x 1 * Real.sin (x 2)) = 0 := by
    simpa [ropePhi] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hfx
  have a1 : x 0 * Real.sin (x 2) + x 1 * Real.cos (x 2) = 0 := by
    simpa [ropePhi] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hfx
  exact ⟨by linear_combination (Real.cos (x 2) / 2) * a0 + Real.sin (x 2) * a1 - x 0 * hsc,
         by linear_combination -(Real.sin (x 2) / 2) * a0 + Real.cos (x 2) * a1 - x 1 * hsc⟩

private lemma ropeProjCLM_norm_le (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ropeProjCLM v‖ ≤ ‖v‖ := by
  have hsq : ‖ropeProjCLM v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [ropeProjCLM, Real.norm_eq_abs]
    nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

set_option maxHeartbeats 800000 in
private lemma rope_fiberTrackSpec
    (hdrift : ∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) =
        (24 / 5 : ℝ) • WithLp.toLp 2 ![0, 0, 1]) :
    FiberTrackSpec ropePhi ropeProjCLM 0 ropeZ ropeSigma 1 1 1 10 24 48 1 0 0 :=
  { hT := by norm_num
    hρ := by norm_num
    hκ := by norm_num
    hM₁ := by norm_num
    hM₂ := by norm_num
    hM₃ := by norm_num
    hLprojP₁ := by norm_num
    hLprojP₂ := by norm_num
    hLprojP₃ := by norm_num
    hz_zero := fun t _ => by ext i; fin_cases i <;> simp [ropePhi, ropeZ]
    hz_ode := fun t _ => by
      have hd : HasDerivAt ropeZ ((24 / 5 : ℝ) • WithLp.toLp 2 ![0, 0, 1]) t := by
        have hpi : HasDerivAt (fun s : ℝ => (ropeZ s).ofLp) (![0, 0, (24 / 5 : ℝ)]) t :=
          hasDerivAt_pi.mpr fun i => by
            fin_cases i
            · exact hasDerivAt_const t 0
            · exact hasDerivAt_const t 0
            · simpa using (hasDerivAt_id t).const_mul (24 / 5 : ℝ)
        convert (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
        ext i; fin_cases i <;> simp
      simpa [ropeZ, hdrift] using hd
    hΦ_meas := ropePhi_contDiff.continuous.measurable
    hdΦ_meas := (ropePhi_contDiff.continuous_fderiv (by norm_num)).measurable
    hprojP_meas := ropeProjCLM.continuous.measurable
    hdprojP_meas := by
      have : fderiv ℝ ropeProjCLM = fun _ => ropeProjCLM := funext fun _ => ropeProjCLM.fderiv
      rw [this]; exact measurable_const
    hΦ_C2 := fun _ _ => ropePhi_contDiff.contDiffAt
    hΦ_surj := fun x _ hfx => by
      have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      rcases rope_zero_coords hfx with ⟨h0, h1⟩
      intro w
      refine ⟨WithLp.toLp 2
        ![(1 / 2 : ℝ) * Real.cos (x 2) * w 0 + Real.sin (x 2) * w 1,
          -(1 / 2 : ℝ) * Real.sin (x 2) * w 0 + Real.cos (x 2) * w 1, 0], ?_⟩
      rw [(ropePhi_hasFDerivAt x).fderiv]
      ext i; fin_cases i <;> simp [ropeJac, h0, h1]
      · linear_combination w 0 * hsc
      · linear_combination w 1 * hsc
    hK_eig := fun x _ hfx v => by
      rcases rope_zero_coords hfx with ⟨h0, h1⟩
      have hx_eq : x = WithLp.toLp 2 ![0, 0, x 2] := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hx_eq, rope_ntkMatrix_fiber]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith only [sq_nonneg (v 0), sq_nonneg (v 1)]
    hprojP_C2 := fun _ _ => ropeProjCLM.contDiff.contDiffAt
    hprojP_id := fun x _ hfx => by
      rcases rope_zero_coords hfx with ⟨h0, h1⟩
      ext i; fin_cases i <;> simp [ropeProjCLM, h0, h1]
    hprojP_fiber := fun x _ => by ext i; fin_cases i <;> simp [ropePhi, ropeProjCLM]
    hprojP_orth := fun x _ v hv => by
      have hx : ropeProjCLM x = WithLp.toLp 2 ![0, 0, x 2] := rfl
      rw [hx] at hv ⊢
      rcases (rope_vertSpace_fiber (x 2) v).mp hv with ⟨hv0, hv1⟩
      simp [PiLp.inner_apply, Fin.sum_univ_three, hv0, hv1]
    hprojP_inTube := fun x ⟨t, ht, hlt⟩ => by
      refine ⟨t, ht, lt_of_le_of_lt ?_ hlt⟩
      have hsq : ‖ropeProjCLM x - ropeZ t‖ ^ 2 ≤ ‖x - ropeZ t‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [ropeProjCLM, ropeZ, Real.norm_eq_abs]
        nlinarith only [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    hΦ_d1 := fun x hx => by
      rw [(ropePhi_hasFDerivAt x).fderiv]; exact rope_jac_bd_tube x (mem_ropeTube_of_dist hx)
    hΦ_d2 := fun x₁ x₂ h1 h2 => by
      rw [(ropePhi_hasFDerivAt x₁).fderiv, (ropePhi_hasFDerivAt x₂).fderiv]
      exact rope_jac_lip_tube x₁ (mem_ropeTube_of_dist h1) x₂ (mem_ropeTube_of_dist h2)
    hΦ_tay2 := fun x₁ x₂ h1 h2 => by
      rw [(ropePhi_hasFDerivAt x₂).fderiv]
      exact rope_tay2 ropePhi ropeJac 24 (by norm_num) ropePhi_hasFDerivAt rope_jac_lip_tube
        (mem_ropeTube_of_dist h1) (mem_ropeTube_of_dist h2)
    hX_d1 := fun x a hx => by
      rw [(ropeHoriz_hasFDerivAt a x).fderiv]; exact rope_X_d1_bd_tube x (mem_ropeTube_of_dist hx) a
    hX_lip := fun x₁ x₂ a h1 h2 =>
      rope_lip (horizField ropePhi a) (ropeHorizJac a) (24 * ‖a‖) (ropeHoriz_hasFDerivAt a)
        (fun x hx => rope_X_d1_bd_tube x hx a) (mem_ropeTube_of_dist h1) (mem_ropeTube_of_dist h2)
    hX_d2 := fun x₁ x₂ a h1 h2 => by
      rw [(ropeHoriz_hasFDerivAt a x₁).fderiv, (ropeHoriz_hasFDerivAt a x₂).fderiv]
      exact rope_X_d2_lip_tube x₁ (mem_ropeTube_of_dist h1) x₂ (mem_ropeTube_of_dist h2) a
    hX_tay2 := fun x₁ x₂ a h1 h2 => by
      rw [(ropeHoriz_hasFDerivAt a x₂).fderiv]
      exact rope_tay2 (horizField ropePhi a) (ropeHorizJac a) (48 * ‖a‖) (by positivity)
        (ropeHoriz_hasFDerivAt a) (fun u hu v hv => rope_X_d2_lip_tube u hu v hv a)
        (mem_ropeTube_of_dist h1) (mem_ropeTube_of_dist h2)
    hprojP_lip := fun x₁ x₂ _ _ => by
      rw [← map_sub]; simpa only [one_mul] using ropeProjCLM_norm_le (x₁ - x₂)
    hprojP_d1 := fun _ _ => by
      rw [ropeProjCLM.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => by
        simpa only [one_mul] using ropeProjCLM_norm_le v
    hprojP_d2_norm := fun _ _ => by
      have : fderiv ℝ ropeProjCLM = fun _ => ropeProjCLM := funext fun _ => ropeProjCLM.fderiv
      rw [this, fderiv_const_apply]
      exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ => by simp
    hprojP_d2 := fun _ _ _ _ => by
      simp only [ropeProjCLM.fderiv, sub_self, norm_zero, zero_mul, le_refl]
    hprojP_d2_lip := fun _ _ _ _ => by
      have : fderiv ℝ ropeProjCLM = fun _ => ropeProjCLM := funext fun _ => ropeProjCLM.fderiv
      rw [this, fderiv_const_apply, fderiv_const_apply, zero_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun _ => by simp
    hprojP_d1_tay2 := fun _ _ _ _ => by
      have : fderiv ℝ ropeProjCLM = fun _ => ropeProjCLM := funext fun _ => ropeProjCLM.fderiv
      rw [this, fderiv_const_apply]; simp
    hprojP_tay3 := fun _ _ _ _ => by
      have : fderiv ℝ ropeProjCLM = fun _ => ropeProjCLM := funext fun _ => ropeProjCLM.fderiv
      rw [this, fderiv_const_apply]; simp [map_sub] }

private lemma ropeNu_isProb : MeasureTheory.IsProbabilityMeasure ropeNu := by
  constructor
  simp [ropeNu, MeasureTheory.Measure.count_univ, ENNReal.inv_mul_cancel]

private lemma ropeNu_integral (f : Fin 4 → ℝ) :
    ∫ ω, f ω ∂ropeNu = (4⁻¹ : ℝ) * ∑ ω : Fin 4, f ω := by
  have hsm := MeasureTheory.integral_smul_measure (μ := MeasureTheory.Measure.count) (f := f) (4⁻¹ : ℝ≥0∞)
  have hcnt : ∫ ω : Fin 4, f ω ∂MeasureTheory.Measure.count = ∑ ω : Fin 4, f ω := by
    rw [MeasureTheory.integral_fintype f (MeasureTheory.Integrable.of_finite)]
    simp [MeasureTheory.Measure.real]
  simp only [ropeNu, hsm, hcnt, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private def ropeShockSpec : ShockSpec ropeNu ropeSigma 2 5 :=
  { hprob := ropeNu_isProb
    B := fun _ => 1
    ξ := ropeXi
    hB_meas := fun _ _ => measurable_const
    hξ_meas := measurable_of_finite ropeXi
    hCB_nn := by norm_num
    hCξ_nn := by norm_num
    hB_bound := fun _ => by
      unfold frobNorm frobNormSq
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      apply Real.sqrt_le_sqrt
      norm_num [Fin.sum_univ_two, Matrix.one_apply]
    hξ_bound := fun ω => by
      have hsq : ‖ropeXi ω‖ ^ 2 ≤ (5 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        fin_cases ω <;> norm_num [ropeXi, Real.norm_eq_abs]
      exact le_of_sq_le_sq hsq (by norm_num)
    hB_mean := fun i j => by
      rw [ropeNu_integral]; fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four, Matrix.one_apply]
    hξ_mean := fun i => by
      rw [ropeNu_integral]; fin_cases i <;> simp [Fin.sum_univ_four, ropeXi]
    hξ_cov := fun i j => by
      rw [ropeNu_integral]; fin_cases i <;> fin_cases j <;> (simp [Fin.sum_univ_four, ropeXi, ropeSigma]; norm_num) }

private lemma rope_K_spd : O39.IsSPDMat (![![4, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · intro v hv
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_contra hle; push_neg at hle
    have h0 : v 0 = 0 := by nlinarith only [hle, sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith only [hle, sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i => by fin_cases i <;> assumption)

private lemma rope_drift_eq (z : ℝ) :
    anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
      (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
      (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) =
      (24 / 5 : ℝ) • WithLp.toLp 2 ![0, 0, 1] := by
  have hQ_eq : lyapInv (![![4, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ropeSigma =
      ![![1, 4 / 5], ![4 / 5, 2]] :=
    (lyapInv_eq_of_solve rope_K_spd (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ropeSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)).symm
  rw [rope_ntkMatrix_fiber, hQ_eq]; unfold anisoDrift
  simp only [Fin.sum_univ_two, rope_vertCoupling_fiber]
  ext k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma rope_drift_iso_eq (z : ℝ) :
    anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
      (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
      (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeIsoSigma) = 0 := by
  have hQiso_eq : lyapInv (![![4, 0], ![0, 1]] : Matrix (Fin 2) (Fin 2) ℝ) ropeIsoSigma =
      ![![3 / 4, 0], ![0, 3]] :=
    (lyapInv_eq_of_solve rope_K_spd (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [ropeIsoSigma, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)).symm
  rw [rope_ntkMatrix_fiber, hQiso_eq]; unfold anisoDrift
  simp only [Fin.sum_univ_two, rope_vertCoupling_fiber]
  ext k; fin_cases k <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 800000 in
/-- **Concrete Witness for `O37` Stage 2 (`RoPE` Network)**:
Instantiates `momentum_sgd_fiber_tracking` on the 2-output RoPE-rotated linear network
`Φ(x, y, z) = (2 (x cos z - y sin z), x sin z + y cos z)` with pure-integer 4-outcome shock
distribution `𝔼[ξ] = 0`, `𝔼[ξ ξᵀ] = Σ = ![![8, 4], ![4, 4]]` (`β = 1/2, T = 1, ρ = 1, κ = 1`):
1. `K(0, 0, z) = diag(4, 1)` SPD for ALL `z ∈ ℝ`;
2. `S⁺(e_i, e_j) = 0` identically for ALL `i, j` (100% pure holonomy drift!), while `S⁻(e₀, e₁) = -2 e₂ ≠ 0`;
3. `Q = ![![1, 4/5], ![4/5, 2]]` solves `K Q + Q K = Σ`, `[K, Q] = ![![0, 12/5], ![-12/5, 0]] ≠ 0`;
4. Total drift is `(24 / 5) e₂` (exact ODE `z(t) = (0, 0, (24/5) t)`), strictly distinct from
   equal-trace isotropic `6 I₂` which produces zero drift `0`;
5. High-probability finite-step tracking `Pr(∃ k ≤ ⌊1/η²⌋₊, ‖θ_k - z(k η²)‖ > CT √(η log η⁻¹)) ≤ η`
   holds for all `0 < η ≤ η₀`. -/
theorem rope_holonomy_tracking_witness :
    let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    (∀ z : ℝ, ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]) = ![![4, 0], ![0, 1]]) ∧
    (∀ (z : ℝ) (i j : Fin 2),
      vertCouplingPlus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) = 0) ∧
    (∀ z : ℝ,
      vertCouplingMinus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec 0) (basisVec 1) = (-2 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeSigma) = (24 / 5 : ℝ) • e2) ∧
    (∀ z : ℝ,
      anisoDrift ropePhi (WithLp.toLp 2 ![0, 0, z])
        (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z]))
        (lyapInv (ntkMatrix ropePhi (WithLp.toLp 2 ![0, 0, z])) ropeIsoSigma) = 0) ∧
    (∃ CT : ℝ, 0 < CT ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      (MeasureTheory.Measure.pi fun _ : Fin ⌊(1 : ℝ) / η ^ 2⌋₊ => ropeNu)
        {ω | ∃ k : ℕ, ∃ hk : k ≤ ⌊(1 : ℝ) / η ^ 2⌋₊,
          ‖(momTraj ropePhi 0 (fun _ => 1) ropeXi η (1 / 2) (ropeZ 0) 0 k
              (TheoryLab.Support.pref k hk ω)).1 -
            ropeZ ((k : ℝ) * η ^ 2)‖ > CT * Real.sqrt (η * Real.log η⁻¹)} ≤
        ENNReal.ofReal η) := by
  intro e2
  have hSplus : ∀ (z : ℝ) (i j : Fin 2),
      vertCouplingPlus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec i) (basisVec j) = 0 := by
    intro z i j
    unfold vertCouplingPlus
    rw [rope_vertCoupling_fiber, rope_vertCoupling_fiber]
    ext k; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp
  have hSminus : ∀ z : ℝ,
      vertCouplingMinus ropePhi (WithLp.toLp 2 ![0, 0, z]) (basisVec 0) (basisVec 1) = (-2 : ℝ) • e2 := by
    intro z
    unfold vertCouplingMinus
    rw [rope_vertCoupling_fiber, rope_vertCoupling_fiber]
    ext k; fin_cases k <;> simp [e2] <;> norm_num
  have hsp := rope_fiberTrackSpec rope_drift_eq
  exact ⟨rope_ntkMatrix_fiber, hSplus, hSminus, rope_drift_eq, rope_drift_iso_eq,
    momentum_sgd_fiber_tracking hsp ropeShockSpec (β := 1 / 2) (by norm_num) (by norm_num)⟩

end TheoryLab.NNSubRiemannian.O37
