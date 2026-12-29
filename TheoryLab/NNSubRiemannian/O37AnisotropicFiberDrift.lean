import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
  have h1κ_nn : 0 ≤ 1 - η * κ := by
    by_cases hN : 0 < N
    · let i0 : Fin N := ⟨0, hN⟩
      have := eigen_ge_of_quad_ge hE hκ i0
      have := eigen_le_of_quad_le hE hL i0
      nlinarith
    · push_neg at hN
      haveI : IsEmpty (Fin N) := ⟨fun i => by have := i.2; omega⟩
      have hv0 : v = 0 := Subsingleton.elim _ _
      simp [hv0]
  have hsq : ‖matVec (1 - η • K) v‖ ^ 2 ≤ ((1 - η * κ) * ‖v‖) ^ 2 := by
    rw [hnorm_out, mul_pow, ← hnorm_w, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi_lo := eigen_ge_of_quad_ge hE hκ i
    have hi_hi := eigen_le_of_quad_le hE hL i
    have h0 : 0 ≤ 1 - η * lam i := by nlinarith
    have hle : 1 - η * lam i ≤ 1 - η * κ := by nlinarith
    have hsq_le : (1 - η * lam i) ^ 2 ≤ (1 - η * κ) ^ 2 := by nlinarith
    simpa [sq] using mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (w i))
  nlinarith [norm_nonneg (matVec (1 - η • K) v), mul_nonneg h1κ_nn (norm_nonneg v)]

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
        have := (hentry (σ a) a).mul ih
        simpa [Finset.prod_cons] using this
    exact hprod Finset.univ
  have hadj_cd : ContDiffAt ℝ 1 (fun p => (ntkMatrix Φ p).adjugate i j) z := by
    have : (fun p => (ntkMatrix Φ p).adjugate i j) = fun p =>
        ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ k : Fin N, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k := by
      funext p; rw [Matrix.adjugate_apply, Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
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
        simpa [Finset.prod_cons] using hfac.mul ih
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
        ext i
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
        (hasFDerivAt_const y z).congr_of_eventuallyEq hfiber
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
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hzero_ev
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hprojPz, sub_self,
        inner_zero_left, add_zero, hvz] at heq
      have hsub : fderiv ℝ (fun θ => projP θ - θ) z u = fderiv ℝ projP z u - u := by
        have := (hprojP_diff.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
        simp [this]
      simpa [ContinuousLinearMap.sub_apply, inner_zero_right] using heq
    have hdiff_mem : fderiv ℝ projP z u - vertProj Φ z u ∈ vertSpace Φ z :=
      (vertSpace Φ z).sub_mem (hmem u) (vertProj_mem_vertSpace Φ z u)
    have hself : inner ℝ (fderiv ℝ projP z u - vertProj Φ z u) (fderiv ℝ projP z u - vertProj Φ z u) = 0 := by
      have hp1 := hperp _ hdiff_mem
      have hp2 : inner ℝ (vertProj Φ z u - u) (fderiv ℝ projP z u - vertProj Φ z u) = 0 := by
        have hmem_orth := Submodule.sub_starProjection_mem_orthogonal (K := vertSpace Φ z) u
        have h0 := Submodule.mem_orthogonal.mp hmem_orth (fderiv ℝ projP z u - vertProj Φ z u) hdiff_mem
        rw [real_inner_comm, show vertProj Φ z u - u = -(u - (vertSpace Φ z).starProjection u) by
          change (vertSpace Φ z).starProjection u - u = _; abel, inner_neg_left, real_inner_comm, h0, neg_zero]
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
      (hΦ.fderiv_right (by norm_num)).differentiableAt (by norm_num)
    -- Step 2a: D²Π(z)[w, u] ∈ vertSpace Φ z
    have hmem : fderiv ℝ (fderiv ℝ projP) z w u ∈ vertSpace Φ z := by
      change fderiv ℝ Φ z (fderiv ℝ (fderiv ℝ projP) z w u) = 0
      have hfd_comp : (fun θ => fderiv ℝ Φ (projP θ) (fderiv ℝ projP θ u)) =ᶠ[nhds z]
          fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
        have hfib_nhds : ∀ᶠ θ in nhds z, (fun x => Φ (projP x)) =ᶠ[nhds θ] fun _ => y :=
          eventually_eventually_nhds.mpr hfiber
        have hmap_nhds : Filter.Tendsto projP (nhds z) (nhds z) := by
          rw [← hprojPz]; exact hprojP_diff.continuousAt
        filter_upwards [hfib_nhds, hprojP_ev_diff, hmap_nhds.eventually hΦ_ev_diff] with θ hθfib hθprojP hθΦ
        have hc : HasFDerivAt (fun x => Φ (projP x)) ((fderiv ℝ Φ (projP θ)).comp (fderiv ℝ projP θ)) θ :=
          hθΦ.hasFDerivAt.comp θ hθprojP.hasFDerivAt
        have hc0 : HasFDerivAt (fun x => Φ (projP x)) 0 θ :=
          (hasFDerivAt_const y θ).congr_of_eventuallyEq hθfib
        have := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L u) (hc.unique hc0)
        simpa using this
      have hL_fd : HasFDerivAt (fun θ => fderiv ℝ Φ (projP θ))
          ((fderiv ℝ (fderiv ℝ Φ) z).comp (fderiv ℝ projP z)) z := by
        simpa [hprojPz] using hdΦ_diff.hasFDerivAt.comp z hprojP_diff.hasFDerivAt
      have ha_fd : HasFDerivAt (fun θ => fderiv ℝ projP θ u)
          ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ (fderiv ℝ projP) z)) z :=
        (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2projP_diff.hasFDerivAt
      have hprod := hL_fd.clm_apply ha_fd
      have h0 := (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) z).congr_of_eventuallyEq hfd_comp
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
      rw [← hprojPz]; exact hprojP_diff.continuousAt
    have hv_ev_diff : ∀ᶠ θ in nhds z, DifferentiableAt ℝ v θ := by
      have := hv_cd.eventually (by norm_num)
      exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
    have hDvu0 : fderiv ℝ v z u = 0 := by
      have hve := (hvExt_cd v₀).differentiableAt (by norm_num)
      rw [← hprojPz] at hve
      have hc := hve.hasFDerivAt.comp z hprojP_diff.hasFDerivAt
      have := congrArg (fun L : E →L[ℝ] E => L u) hc.fderiv
      simpa [hDu0] using this
    have hzero_ev : (fun θ => inner ℝ (projP θ - θ) (v θ)) =ᶠ[nhds z] fun _ => (0 : ℝ) :=
      horth.mono fun θ hθ => hθ (v θ) (vertProj_mem_vertSpace Φ (projP θ) v₀)
    have hsum_ev : (fun θ => inner ℝ (fderiv ℝ projP θ u - u) (v θ) +
        inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      have hzn := eventually_eventually_nhds.mpr hzero_ev
      filter_upwards [hzn, hprojP_ev_diff, hv_ev_diff] with θ hθz hθprojP hθv
      have hfd1 := (hθprojP.hasFDerivAt.sub (hasFDerivAt_id θ)).inner ℝ hθv.hasFDerivAt
      have hfd0 : HasFDerivAt (fun x => inner ℝ (projP x - x) (v x)) 0 θ :=
        (hasFDerivAt_const (0 : ℝ) θ).congr_of_eventuallyEq hθz
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
        add_comm] using heq
    -- Second term `inner (Π θ - θ) (Dv θ u)` has Fréchet derivative 0 at z via `IsLittleO`!
    have hg_fd : HasFDerivAt (fun θ => inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) 0 z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hcont_dv : Filter.Tendsto (fun h => fderiv ℝ v (z + h) u) (nhds 0) (nhds 0) := by
        have hc_dv : ContinuousAt (fun θ => fderiv ℝ v θ u) z :=
          ((ContinuousLinearMap.apply ℝ E u).continuous.comp_continuousAt
            (hv_cd.fderiv_right (by norm_num)).continuousAt)
        simpa [hDvu0] using hc_dv.comp (continuous_const.add continuous_id).continuousAt
      have hlin : (fun h => ‖projP (z + h) - (z + h)‖) =O[nhds 0] fun h => ‖h‖ := by
        have hd := (hprojP_diff.hasFDerivAt.sub (hasFDerivAt_id z))
        have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).isBigO
        refine (hlo.add ((fderiv ℝ projP z - ContinuousLinearMap.id ℝ E).isBigO_comp _ _)).congr' ?_ ?_
        · exact Filter.Eventually.of_forall fun h => by simp [hprojPz]
        · exact Filter.Eventually.of_forall fun _ => rfl
      have hlo_dv : (fun h => ‖fderiv ℝ v (z + h) u‖) =o[nhds 0] fun _ => (1 : ℝ) :=
        (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using hcont_dv.norm)
      refine (Asymptotics.IsBigO.trans_isLittleO
        (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => by
          simpa [hprojPz, Real.norm_eq_abs] using abs_real_inner_le_norm (projP (z + h) - (z + h)) (fderiv ℝ v (z + h) u)))
        (by simpa [mul_one] using hlin.mul_isLittleO hlo_dv))
    have hf_fd : HasFDerivAt (fun θ => inner ℝ (fderiv ℝ projP θ u - u) (v θ)) _ z :=
      (((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2projP_diff.hasFDerivAt).sub
        (hasFDerivAt_const u z)).inner ℝ (hv_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h0_fd : HasFDerivAt (fun θ => inner ℝ (fderiv ℝ projP θ u - u) (v θ) +
        inner ℝ (projP θ - θ) (fderiv ℝ v θ u)) 0 z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hsum_ev
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L w) ((hf_fd.add hg_fd).unique h0_fd)
    have hvz : v z = v₀ := by
      dsimp only [v]; rw [hprojPz]; exact (Submodule.starProjection_eq_self_iff).mpr hmem
    have hself : inner ℝ v₀ v₀ = 0 := by
      simpa [hvz, hDu0, hDvu0, v₀, real_inner_comm] using heq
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
                ((((EuclideanSpace.proj i).continuous.measurable.comp S.hξ_meas).mul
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
          field_simp; nlinarith [hsq]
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
      conv_lhs => arg 1; rw [hδ_eq]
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
    nlinarith [norm_nonneg (matVec (ntkMatrix Φ zp)⁻¹ w), norm_nonneg w, inv_nonneg.mpr sp.hκ.le]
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
      ((EuclideanSpace.proj i).continuous.measurable.comp S.hξ_meas).aestronglyMeasurable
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
      ((EuclideanSpace.proj i).continuous.measurable.comp S.hξ_meas).aestronglyMeasurable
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
        smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      simp [Finset.sum_ite_eq']
    rw [hM, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hlin]
  have hint : ∀ i j : Fin N,
      MeasureTheory.Integrable (fun ω => (S.ξ ω) i * (S.ξ ω) j) ν := by
    intro i j
    refine MeasureTheory.Integrable.of_bound
      (((EuclideanSpace.proj i).continuous.measurable.comp S.hξ_meas).mul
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
        smul_eq_mul, basisVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
        mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hM, map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  simp_rw [hlin]
  have hint : ∀ i : Fin N, MeasureTheory.Integrable (fun ω => (v ω) i) ν := fun i =>
    MeasureTheory.Integrable.of_bound
      ((EuclideanSpace.proj i).continuous.measurable.comp hv_meas).aestronglyMeasurable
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
      calc ‖_‖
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
        ≤ (s ^ 4)⁻¹ * (4 * s) ^ 2 := mul_le_mul_of_nonneg_left hlsq (by positivity)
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
  rw [fderiv_horizField_sum_basis hΦ, horizField_sum_basis hd u.ofLp]
  simp only [map_sum, map_smul]
  unfold anisoDrift
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  · simp [matVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, vecOuter, Finset.sum_mul]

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
            (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (θ - θt)]) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have : η ^ 2 ≤ η := by nlinarith
          nlinarith [mul_nonneg sp.hM₂ (sq_nonneg cm)]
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
      exact (norm_add_le _ _).trans (by linarith)
    have ht2 : ‖fderiv ℝ Φ θt (horizField Φ r θ - horizField Φ r zp)‖ ≤
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (1 + cm) * (‖δ‖ ^ 2 + η) := by
      have hprod : ‖δ‖ * (‖δ‖ + cm * η) ≤ (1 + cm) * (‖δ‖ ^ 2 + η) := by
        have hη2 : η ^ 2 ≤ η := by nlinarith
        have ham : ‖δ‖ * η ≤ ‖δ‖ ^ 2 + η := by
          have : 0 ≤ (‖δ‖ - η) ^ 2 := sq_nonneg _
          nlinarith
        have h1 : ‖δ‖ * (‖δ‖ + cm * η) = ‖δ‖ ^ 2 + cm * (‖δ‖ * η) := by ring
        rw [h1]
        have h2 : cm * (‖δ‖ * η) ≤ cm * (‖δ‖ ^ 2 + η) := mul_le_mul_of_nonneg_left ham hcm
        linarith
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
    have htri := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hnn1 : 0 ≤ M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * ‖δ‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg M₁) (add_nonneg (mul_nonneg sp.hM₁ hcm) (mul_nonneg sp.hM₂ (sq_nonneg cm)))) (sq_nonneg _)
    have hnn3 : 0 ≤ M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * η :=
      mul_nonneg (mul_nonneg (mul_nonneg sp.hM₁ sp.hM₂) (add_nonneg sp.hM₁ (by positivity))) hη0
    have hsum : M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) * η +
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (1 + cm) * (‖δ‖ ^ 2 + η) +
        M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * ‖δ‖ ^ 2 ≤
        (M₁ ^ 2 * (M₁ * cm + M₂ * cm ^ 2) +
          M₁ * M₂ * (M₁ + Real.sqrt κ / 2) * (2 + cm)) * (‖δ‖ ^ 2 + η) := by
      linarith
    exact htri.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans hsum)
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
          dsimp [Cr0]
          nlinarith [mul_nonneg sp.hM₂ (sq_nonneg G), sq_nonneg ‖δ‖, hη0]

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
    calc ‖_‖
        ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt))
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (θ - θt)]) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have : η ^ 2 ≤ η := by nlinarith
          nlinarith [mul_nonneg sp.hM₂ (sq_nonneg cm)]
  have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
    rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
    exact (norm_add_le _ _).trans (by linarith)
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
        calc ‖_‖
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
        calc ‖_‖
            ≤ ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0)‖ * ‖g‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LprojP₂ * ‖g - g0‖) * G :=
              mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm θt hθt) (norm_nonneg _)))
                hG (norm_nonneg _) (mul_nonneg sp.hLprojP₂ (norm_nonneg _))
          _ = LprojP₂ * ‖g - g0‖ * G := by ring
      have ht3 : ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖ ≤ LprojP₂ * G0 * ‖g - g0‖ := by
        calc ‖_‖
            ≤ ‖fderiv ℝ (fderiv ℝ projP) θt g0‖ * ‖g - g0‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (LprojP₂ * G0) * ‖g - g0‖ :=
              mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_norm θt hθt) hG0 (norm_nonneg _) sp.hLprojP₂)) (norm_nonneg _)
          _ = LprojP₂ * G0 * ‖g - g0‖ := by ring
      have htri := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hG_nn := le_trans (norm_nonneg g) hG
      have hG0_nn := le_trans (norm_nonneg g0) hG0
      calc ‖fderiv ℝ (fderiv ℝ projP) θt g g‖
          ≤ LprojP₃ * ‖δ‖ * G0 ^ 2 + LprojP₂ * (G + G0) * ‖g - g0‖ := by linarith
        _ ≤ LprojP₃ * (‖δ‖ + η) * G0 ^ 2 + LprojP₂ * (G + G0) * (Cg1 * (‖δ‖ + η)) :=
            add_le_add (by nlinarith [sp.hLprojP₃, sq_nonneg G0])
              (mul_le_mul_of_nonneg_left hg_diff (mul_nonneg sp.hLprojP₂ (add_nonneg hG_nn hG0_nn)))
        _ = (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by ring
    have hsp : projP θt' - zp + η • fderiv ℝ projP θt g =
        (projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)) +
        (2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g := by
      have hd : θt' - θt = -(η • g) := by rw [hstep]; abel
      rw [hd, map_neg, map_smul, map_neg, map_smul,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply,
        neg_neg, smul_smul, smul_smul]
      dsimp [zp]; rw [show (2⁻¹ : ℝ) * (η * η) = 2⁻¹ * η ^ 2 by ring]; abel
    rw [hsp]
    have ht3 : ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖ ≤ LprojP₃ * G ^ 3 * η ^ 3 := by
      calc ‖_‖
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
      have := mul_le_mul_of_nonneg_left hd2_g (show 0 ≤ 2⁻¹ * η ^ 2 by positivity)
      linarith
    have htri := norm_add_le _ _
    have hnn : 0 ≤ CprojP * (η * ‖δ‖ ^ 3) := by
      dsimp [CprojP]
      have hG_nn := le_trans (norm_nonneg g) hG
      have hG0_nn := le_trans (norm_nonneg g0) hG0
      positivity [sp.hLprojP₂, sp.hLprojP₃]
    have hnn1 : 0 ≤ LprojP₃ * G ^ 3 * (η ^ 2 * ‖δ‖) := by
      have hG_nn := le_trans (norm_nonneg g) hG; positivity [sp.hLprojP₃]
    dsimp [CprojP] at hnn ⊢; linarith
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
      have hm1 : fderiv ℝ projP zp gBar = vertProj Φ zp gBar := hprojP_prop.1 gBar
      have hm2 : gBar = horizField Φ (rθ - r) θ + horizField Φ r θ := by
        dsimp [gBar]; rw [← horizField_add hd_θ (rθ - r) r, sub_add_cancel]
      have hm3 : fderiv ℝ (horizField Φ r) zp (θ - zp) =
          fderiv ℝ (horizField Φ r) zp (θ - θt) + fderiv ℝ (horizField Φ r) zp δ := by
        rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel, map_add]
      have hm4 : fderiv ℝ (horizField Φ r) zp δ =
          fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp) +
          fderiv ℝ (horizField Φ r) zp (horizField Φ u zp) := by
        rw [← map_add, sub_add_cancel]
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply,
        hm1, hm2, hm3, hm4, hD2_g0, hPV_g0, hPV_rr]
      simp only [map_sub, map_add, sub_zero, add_zero]
      abel
    rw [hsplitD]
    have hgBar_le : ‖gBar‖ ≤ M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η) := by
      have hrθ_le : ‖rθ‖ ≤ ‖r‖ + ‖rθ - r‖ := by
        have := norm_add_le r (rθ - r); simpa using this
      calc ‖gBar‖ ≤ M₁ * ‖rθ‖ := norm_horizField_le hd_θ (sp.hΦ_d1 θ hθ) rθ
        _ ≤ M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η) :=
            mul_le_mul_of_nonneg_left (by linarith) sp.hM₁
    have hgb_sub : ‖gBar - horizField Φ r zp‖ ≤
        (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 2 + η) := by
      have hsp : gBar - horizField Φ r zp =
          horizField Φ (rθ - r) θ + (horizField Φ r θ - horizField Φ r zp) := by
        dsimp [gBar]; rw [← horizField_sub hd_θ rθ r]; abel
      rw [hsp]
      have hprod : ‖δ‖ * (‖δ‖ + cm * η) ≤ (1 + cm) * (‖δ‖ ^ 2 + η) := by
        have hη2 : η ^ 2 ≤ η := by nlinarith
        have ham : ‖δ‖ * η ≤ ‖δ‖ ^ 2 + η := by
          have : 0 ≤ (‖δ‖ - η) ^ 2 := sq_nonneg _
          nlinarith
        have h1 : ‖δ‖ * (‖δ‖ + cm * η) = ‖δ‖ ^ 2 + cm * (‖δ‖ * η) := by ring
        rw [h1]
        have h2 : cm * (‖δ‖ * η) ≤ cm * (‖δ‖ ^ 2 + η) := mul_le_mul_of_nonneg_left ham hcm
        linarith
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
              nlinarith [sq_nonneg ‖δ‖])
              (by
                rw [show M₂ * (Mf * ‖δ‖) * (‖δ‖ + cm * η) = M₂ * Mf * (‖δ‖ * (‖δ‖ + cm * η)) by ring]
                exact mul_le_mul_of_nonneg_left hprod (mul_nonneg sp.hM₂ hMf_nn))
        _ = _ := by ring
    have ha1 : ‖(fderiv ℝ projP θt - fderiv ℝ projP zp - fderiv ℝ (fderiv ℝ projP) zp δ) gBar‖ ≤
        LprojP₃ * M₁ * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      have hc1 : ‖δ‖ ^ 2 * ‖δ‖ = ‖δ‖ ^ 3 := by ring
      have hc2 : ‖δ‖ ^ 2 * η ≤ η * ‖δ‖ := by nlinarith [norm_nonneg δ, hδ1]
      calc ‖_‖
          ≤ (LprojP₃ * ‖δ‖ ^ 2) * ‖gBar‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d1_tay2 θt zp hθt hzp) (norm_nonneg _))
        _ ≤ (LprojP₃ * ‖δ‖ ^ 2) * (M₁ * (Mf * ‖δ‖ + (M₁ * cm + M₂ * cm ^ 2) * η)) :=
            mul_le_mul_of_nonneg_left hgBar_le (by positivity [sp.hLprojP₃])
        _ = LprojP₃ * M₁ * (Mf * ‖δ‖ ^ 3 + (M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 2 * η)) := by ring
        _ ≤ LprojP₃ * M₁ * ((Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2)) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg sp.hLprojP₃ sp.hM₁)
            have hc3 : 0 ≤ M₁ * cm + M₂ * cm ^ 2 := by positivity [sp.hM₁, sp.hM₂, hcm]
            nlinarith [pow_nonneg (norm_nonneg δ) 3, mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η, hc2]
        _ = _ := by ring
    have ha2 : ‖fderiv ℝ (fderiv ℝ projP) zp δ (gBar - horizField Φ r zp)‖ ≤
        LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) *
          (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖_‖
          ≤ (LprojP₂ * ‖δ‖) * ‖gBar - horizField Φ r zp‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm zp hzp) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (LprojP₂ * ‖δ‖) * ((M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 2 + η)) :=
            mul_le_mul_of_nonneg_left hgb_sub (mul_nonneg sp.hLprojP₂ (norm_nonneg _))
        _ = LprojP₂ * (M₁ * (M₁ * cm + M₂ * cm ^ 2) + M₂ * Mf * (1 + cm)) * (‖δ‖ ^ 3 + η * ‖δ‖) := by ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η])
            positivity [sp.hLprojP₂, sp.hM₁, sp.hM₂, hMf_nn, hcm]
    have ha3 : ‖vertProj Φ zp (horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp)‖ ≤
        M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖_‖
          ≤ ‖horizField Φ (rθ - r) θ - horizField Φ (rθ - r) zp‖ :=
            Submodule.norm_starProjection_apply_le _ _
        _ ≤ M₂ * ‖rθ - r‖ * ‖θ - zp‖ := sp.hX_lip θ zp (rθ - r) hθ hzp
        _ ≤ M₂ * ((M₁ * cm + M₂ * cm ^ 2) * η) * (‖δ‖ + cm * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_diff sp.hM₂) hθzp (norm_nonneg _)
              (by positivity [sp.hM₁, sp.hM₂, hcm, hη0])
        _ ≤ M₂ * (M₁ * cm + M₂ * cm ^ 2) * (1 + cm) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
            have hcc : 0 ≤ M₂ * (M₁ * cm + M₂ * cm ^ 2) := by positivity [sp.hM₁, sp.hM₂, hcm]
            nlinarith [pow_nonneg (norm_nonneg δ) 3, mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η, hcm]
    have ha4 : ‖vertProj Φ zp (horizField Φ r θ - horizField Φ r zp -
        fderiv ℝ (horizField Φ r) zp (θ - zp))‖ ≤
        M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      have hsq : ‖θ - zp‖ ^ 2 ≤ 2 * ‖δ‖ ^ 2 + 2 * cm ^ 2 * η ^ 2 := by
        nlinarith [sq_nonneg (‖δ‖ - cm * η), norm_nonneg (θ - zp), hθzp]
      have hηd : ‖δ‖ * η ^ 2 ≤ η * ‖δ‖ := by nlinarith [norm_nonneg δ, hη0, hη1]
      calc ‖_‖
          ≤ M₃ * ‖r‖ * ‖θ - zp‖ ^ 2 :=
            (Submodule.norm_starProjection_apply_le _ _).trans (sp.hX_tay2 θ zp r hθ hzp)
        _ ≤ M₃ * (Mf * ‖δ‖) * (2 * ‖δ‖ ^ 2 + 2 * cm ^ 2 * η ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₃) hsq (sq_nonneg _)
              (by positivity [sp.hM₃, hMf_nn])
        _ ≤ M₃ * Mf * (2 + 2 * cm ^ 2) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg sp.hM₃ hMf_nn)
            nlinarith [pow_nonneg (norm_nonneg δ) 3, mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η, hηd, sq_nonneg cm]
    have ha5 : ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (θ - θt))‖ ≤
        M₂ * Mf * cm * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖_‖
          ≤ (M₂ * ‖r‖) * ‖θ - θt‖ :=
            (Submodule.norm_starProjection_apply_le _ _).trans
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hX_d1 zp r hzp) (norm_nonneg _)))
        _ ≤ (M₂ * (Mf * ‖δ‖)) * (cm * η) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hshadow (norm_nonneg _)
              (by positivity [sp.hM₂, hMf_nn])
        _ = M₂ * Mf * cm * (η * ‖δ‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [pow_nonneg (norm_nonneg δ) 3, sq_nonneg η])
            (by positivity [sp.hM₂, hMf_nn, hcm])
    have ha6 : ‖vertProj Φ zp (fderiv ℝ (horizField Φ r) zp (δ - horizField Φ u zp))‖ ≤
        M₂ * Mf * (M₁ * M₂ / κ) * (‖δ‖ ^ 3 + η * ‖δ‖ + η ^ 2) := by
      calc ‖_‖
          ≤ (M₂ * ‖r‖) * ‖δ - horizField Φ u zp‖ :=
            (Submodule.norm_starProjection_apply_le _ _).trans
              ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hX_d1 zp r hzp) (norm_nonneg _)))
        _ ≤ (M₂ * (Mf * ‖δ‖)) * ((M₁ * M₂ / κ) * ‖δ‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hr_le sp.hM₂) hδ_u (norm_nonneg _)
              (by positivity [sp.hM₂, hMf_nn])
        _ = M₂ * Mf * (M₁ * M₂ / κ) * ‖δ‖ ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hη0 (norm_nonneg δ), sq_nonneg η])
            (by positivity [sp.hM₁, sp.hM₂, hMf_nn, sp.hκ])
    have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    dsimp [Cdrift]; linarith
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
  calc ‖_‖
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
  linarith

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
    calc ‖_‖
        ≤ LprojP₁ * ‖g - g0‖ + (LprojP₂ * ‖δ‖) * ‖g0‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d1 θt hθt) (norm_nonneg _)))
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hprojP_d2 θt (projP θt) hθt hzp) (norm_nonneg _))))
      _ ≤ LprojP₁ * (Cg1 * (‖δ‖ + η)) + (LprojP₂ * (‖δ‖ + η)) * G0 :=
          add_le_add (mul_le_mul_of_nonneg_left hg_diff sp.hLprojP₁)
            (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) sp.hLprojP₂) hG0 (norm_nonneg _)
              (mul_nonneg sp.hLprojP₂ (by linarith [norm_nonneg δ])))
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
      calc ‖_‖
          ≤ ((LprojP₃ * ‖δ‖) * G0) * G0 :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_lip θt (projP θt) hθt hzp) hG0 (norm_nonneg _)
                  (mul_nonneg sp.hLprojP₃ (norm_nonneg _))))
                hG0 (norm_nonneg _) (by positivity [sp.hLprojP₃]))
        _ = LprojP₃ * ‖δ‖ * G0 ^ 2 := by ring
    have ht2 : ‖fderiv ℝ (fderiv ℝ projP) θt (g - g0) g‖ ≤ LprojP₂ * ‖g - g0‖ * G := by
      calc ‖_‖
          ≤ (LprojP₂ * ‖g - g0‖) * G :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (sp.hprojP_d2_norm θt hθt) (norm_nonneg _)))
                hG (norm_nonneg _) (mul_nonneg sp.hLprojP₂ (norm_nonneg _)))
        _ = LprojP₂ * ‖g - g0‖ * G := by ring
    have ht3 : ‖fderiv ℝ (fderiv ℝ projP) θt g0 (g - g0)‖ ≤ LprojP₂ * G0 * ‖g - g0‖ := by
      calc ‖_‖
          ≤ (LprojP₂ * G0) * ‖g - g0‖ :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (sp.hprojP_d2_norm θt hθt) hG0 (norm_nonneg _) sp.hLprojP₂)) (norm_nonneg _))
        _ = LprojP₂ * G0 * ‖g - g0‖ := by ring
    have htri := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc ‖_‖
        ≤ LprojP₃ * ‖δ‖ * G0 ^ 2 + LprojP₂ * (G + G0) * ‖g - g0‖ := by linarith
      _ ≤ LprojP₃ * (‖δ‖ + η) * G0 ^ 2 + LprojP₂ * (G + G0) * (Cg1 * (‖δ‖ + η)) :=
          add_le_add (by nlinarith [sp.hLprojP₃, sq_nonneg G0])
            (mul_le_mul_of_nonneg_left hg_diff (mul_nonneg sp.hLprojP₂ (add_nonneg hG_nn hG0_nn)))
      _ = (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) * (‖δ‖ + η) := by ring
  have hRprojP : ‖projP θt' - projP θt + η • fderiv ℝ projP θt g‖ ≤ CprojP * η * (‖δ‖ + η) := by
    have hsp : projP θt' - projP θt + η • fderiv ℝ projP θt g =
        (projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
          (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)) +
        (2⁻¹ * η ^ 2) • fderiv ℝ (fderiv ℝ projP) θt g g := by
      rw [show θt' - θt = -(η • g) by rw [hstep]; abel, map_neg, map_smul, map_neg, map_smul,
        ContinuousLinearMap.neg_apply, ContinuousLinearMap.smul_apply, map_neg, map_smul,
        neg_neg, smul_smul, smul_smul, show (2⁻¹ : ℝ) * (η * η) = 2⁻¹ * η ^ 2 by ring]
      abel
    rw [hsp]
    have ht3 : ‖projP θt' - projP θt - fderiv ℝ projP θt (θt' - θt) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ projP) θt (θt' - θt) (θt' - θt)‖ ≤
        LprojP₃ * G ^ 3 * η ^ 3 := by
      calc ‖_‖ ≤ LprojP₃ * ‖θt' - θt‖ ^ 3 := sp.hprojP_tay3 θt' θt hθt' hθt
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
      have := mul_le_mul_of_nonneg_left hd2_g (show 0 ≤ 2⁻¹ * η ^ 2 by positivity)
      linarith
    have hG_nn := le_trans (norm_nonneg g) hG
    have hG0_nn := le_trans (norm_nonneg g0) hG0
    have hη2 : η ^ 2 ≤ η := by nlinarith
    have hη3 : η ^ 3 ≤ η ^ 2 := by nlinarith
    have htri := norm_add_le _ _
    have hpos_q : 0 ≤ (2⁻¹ : ℝ) * (LprojP₃ * G0 ^ 2 + LprojP₂ * (G + G0) * Cg1) := by
      positivity [sp.hLprojP₂, sp.hLprojP₃]
    have hpos_3 : 0 ≤ LprojP₃ * G ^ 3 := by positivity [sp.hLprojP₃]
    dsimp [CprojP]
    nlinarith [norm_nonneg δ, mul_le_mul_of_nonneg_right hη2 (add_nonneg (norm_nonneg δ) hη0),
      mul_le_mul_of_nonneg_left hη3 hpos_3]
  have heq : projP θt' - projP θt =
      (projP θt' - projP θt + η • fderiv ℝ projP θt g) - η • fderiv ℝ projP θt g := by abel
  rw [heq]
  calc ‖_‖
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
      rw [show (m + 1 + 1 - 1) = m + 1 by omega, show (m + 1 - 1) = m by omega,
        Finset.sum_range_succ]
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
    have hm' := (measurable_const.smul hm).add (measurable_const.smul hg)
    exact (hθ.sub (measurable_const.smul hm')).prodMk hm'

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
  (measurable_gradAdj hdΦ measurable_const hx).inner
    (measurable_gradAdj hdΦ measurable_const hx)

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
      simp [Units.smul_def, zsmul_eq_mul]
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
      have h1κ_nn : 0 ≤ 1 - η * κ := by
        by_cases hN : 0 < N
        · let i0 : Fin N := ⟨0, hN⟩
          rcases isOrthEigen_pos_of_spd (hSPD n (by omega)) with ⟨U, lam, hE, _⟩
          have := eigen_ge_of_quad_ge hE (hlo n (by omega)) i0
          have := eigen_le_of_quad_le hE (hhi n (by omega)) i0
          nlinarith
        · push_neg at hN
          haveI : IsEmpty (Fin N) := ⟨fun i => by have := i.2; omega⟩
          have hv0 : v = 0 := Subsingleton.elim _ _
          simp [hv0]
      calc ‖matVec (1 - η • Kstar n) (matVec (detTrans Kstar η j n) v)‖
          ≤ (1 - η * κ) * ‖matVec (detTrans Kstar η j n) v‖ := h1
        _ ≤ (1 - η * κ) * ((1 - η * κ) ^ (n - j) * ‖v‖) :=
            mul_le_mul_of_nonneg_left h2 h1κ_nn
        _ = (1 - η * κ) ^ (n + 1 - j) * ‖v‖ := by
            rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring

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
    have heq : 2 * (12 * (M : ℝ) * (T + 2))⁻¹ * η ^ 3 = η ^ 3 / (6 * (M : ℝ) * (T + 2)) := by
      field_simp; ring
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hη0.le (show 0 ≤ (M : ℝ) by positivity)]
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg hV₀.le hη0.le]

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
    calc ‖_‖
        ≤ M₁ * ‖θ - θt‖ + M₂ * ‖θ - θt‖ ^ 2 :=
          (norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _)))
            (sp.hΦ_tay2 θ θt hθ hθt))
      _ ≤ M₁ * (cm * η) + M₂ * (cm * η) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hshadow sp.hM₁)
            (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (θ - θt)]) sp.hM₂)
      _ ≤ (M₁ * cm + M₂ * cm ^ 2) * η := by
          have : η ^ 2 ≤ η := by nlinarith
          nlinarith [mul_nonneg sp.hM₂ (sq_nonneg cm)]
  have hθzp : ‖θ - zp‖ ≤ ‖δ‖ + cm * η := by
    rw [show θ - zp = (θ - θt) + δ by dsimp [δ]; abel]
    exact (norm_add_le _ _).trans (by linarith)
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
      dsimp [Wu, gNoise]
      rw [horizField_sub hd_θ (matVec (B - 1) rθ) ξ, map_sub, matVec_map_sub, smul_sub]
      rw [show fderiv ℝ Φ θt (horizField Φ ξ θ) =
          fderiv ℝ Φ θt (horizField Φ ξ θ - horizField Φ ξ zp) +
          (fderiv ℝ Φ θt - fderiv ℝ Φ zp) (horizField Φ ξ zp) +
          fderiv ℝ Φ zp (horizField Φ ξ zp) by
        rw [map_sub, ContinuousLinearMap.sub_apply]; abel]
      rw [matVec_map_add, hKinv_Kξ, smul_add]; abel
    rw [hW_eq, norm_neg, norm_smul, Real.norm_of_nonneg hη0]
    have hB1 : frobNorm (B - 1) ≤ CB + Real.sqrt N := by
      have h1f : frobNorm (1 : Matrix (Fin N) (Fin N) ℝ) = Real.sqrt N := by
        unfold frobNorm frobNormSq; simp [Matrix.one_apply]
      exact (frobNorm_sub_le B 1).trans (by rw [h1f]; linarith)
    have htb : ‖fderiv ℝ Φ θt (horizField Φ (matVec (B - 1) rθ) θ)‖ ≤
        M₁ ^ 2 * (CB + Real.sqrt N) * (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
      have hrθ_le : ‖rθ‖ ≤ (Mf + M₁ * cm + M₂ * cm ^ 2) * (‖δ‖ + η) := by
        have htri : ‖rθ‖ ≤ ‖r‖ + ‖rθ - r‖ := by
          have := norm_add_le r (rθ - r); simpa using this
        have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
        have hcc : 0 ≤ M₁ * cm + M₂ * cm ^ 2 := by positivity [sp.hM₁, sp.hM₂, hcm]
        nlinarith [norm_nonneg δ, hη0]
      calc ‖_‖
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
      calc ‖_‖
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
      calc ‖_‖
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
      nlinarith [htb, htξ1, htξ2, sp.hM₁, sp.hM₂, hCξ, hcm, norm_nonneg δ, hη0]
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
      rw [matVec_sub, matVec_one, matVec_smul, matVec_map_sub, matVec_map_smul, hKu]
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
          have := mul_le_mul_of_nonneg_right hsq_inv (sq_nonneg (q i))
          simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using this
        nlinarith [norm_nonneg (matVec K⁻¹ det0), norm_nonneg det0, inv_nonneg.mpr sp.hκ.le]
      exact hKinv_op.trans (by
        have := mul_le_mul_of_nonneg_left hres (inv_nonneg.mpr sp.hκ.le)
        linarith)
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
            field_simp; nlinarith [hsq]
    have hr'_le : ‖r'‖ ≤ (Mf + M₁ * G + M₂ * G ^ 2) * (‖δ‖ + η) := by
      have hsp : r' = r + fderiv ℝ Φ θt (θt' - θt) + (Φ θt' - Φ θt - fderiv ℝ Φ θt (θt' - θt)) := by
        dsimp [r', r]; abel
      rw [hsp]
      have hstep_n : ‖θt' - θt‖ ≤ G * η := by
        rw [show θt' - θt = -(η • g) by rw [hstep]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hη0]; nlinarith
      have htri := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have h1 := (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ θt) (θt' - θt)).trans
        (mul_le_mul_of_nonneg_right (sp.hΦ_d1 θt hθt) (norm_nonneg _))
      have h2 := sp.hΦ_tay2 θt' θt hθt' hθt
      have hMf_nn : 0 ≤ Mf := by dsimp [Mf]; positivity [sp.hM₁]
      have hG_nn := le_trans (norm_nonneg g) hG
      have hη2 : η ^ 2 ≤ η := by nlinarith
      nlinarith [norm_nonneg δ, sp.hM₁, sp.hM₂, mul_nonneg sp.hM₂ (sq_nonneg G)]
    have hsq_le : (‖δ‖ + η) * (‖δ‖ + η) ≤ 2 * (‖δ‖ ^ 2 + η) := by
      have hη2 : η ^ 2 ≤ η := by nlinarith
      nlinarith [sq_nonneg (‖δ‖ - η)]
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
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
        _ = _ := by ring
    exact (norm_add_le _ _).trans (by dsimp [Cdu]; linarith)
  exact ⟨hWu_le, hdetu_le⟩

end TheoryLab.NNSubRiemannian.O37
