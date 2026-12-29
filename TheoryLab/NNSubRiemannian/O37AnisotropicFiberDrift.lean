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
      nlinarith [sq_nonneg (∑ i : Fin N, ∑ j : Fin N, A i j * B i j - frobNorm A * frobNorm B),
        frobNorm_nonneg A, frobNorm_nonneg B]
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
    (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1) :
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
  if hK : O39.IsSPDMat K then
    let U := (isOrthEigen_pos_of_spd hK).choose
    let lam := (isOrthEigen_pos_of_spd hK).choose_spec.choose
    U * (Matrix.of fun i j => (Uᵀ * Y * U) i j / (lam i + lam j)) * Uᵀ
  else 0

theorem lyapInv_solves {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} (hK : O39.IsSPDMat K) :
    K * lyapInv K Y + lyapInv K Y * K = Y := by
  unfold lyapInv
  rw [dif_pos hK]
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
    field_simp; ring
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
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, hcol]
      simp [dotProduct, Pi.single_apply]
    rw [hUcol, mul_one]
  have h := hκ vi
  linarith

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
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, hcol]
      simp [dotProduct, Pi.single_apply]
    rw [hUcol, mul_one]
  have h := hL vi
  linarith

/-- Frobenius-norm bound `‖ℒ_K⁻¹(Y)‖_F ≤ (2 κ)⁻¹ ‖Y‖_F`. -/
theorem lyapInv_frobNorm_le {N : ℕ} {K Y : Matrix (Fin N) (Fin N) ℝ} {κ : ℝ}
    (hK : O39.IsSPDMat K) (hκ_pos : 0 < κ)
    (hκ : ∀ v : Fin N → ℝ, κ * dotProduct v v ≤ dotProduct v (K *ᵥ v)) :
    frobNorm (lyapInv K Y) ≤ (2 * κ)⁻¹ * frobNorm Y := by
  unfold lyapInv
  rw [dif_pos hK]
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
    _ = (2 * κ ^ 2)⁻¹ * frobNorm (K₁ - K₂) * frobNorm Y := by field_simp; ring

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
            rw [Matrix.mul_assoc]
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
    rw [h1, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    simp [Matrix.diagonal]
  set w : Fin N → ℝ := Uᵀ *ᵥ v.ofLp
  have hnorm_w : dotProduct w w = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : dotProduct w w = dotProduct v.ofLp v.ofLp := by
      calc dotProduct (Uᵀ *ᵥ v.ofLp) (Uᵀ *ᵥ v.ofLp)
          = dotProduct v.ofLp (U *ᵥ (Uᵀ *ᵥ v.ofLp)) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
              congr 1; exact Matrix.mulVec_transpose Uᵀ _
        _ = dotProduct v.ofLp v.ofLp := by rw [Matrix.mulVec_mulVec, hE.2.1, Matrix.one_mulVec]
    rw [hdot]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hnorm_out : ‖matVec (1 - η • K) v‖ ^ 2 = ∑ i : Fin N, (1 - η * lam i) ^ 2 * (w i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    set z : Fin N → ℝ := Matrix.diagonal (fun i => 1 - η * lam i) *ᵥ w
    have hUz : (1 - η • K) *ᵥ v.ofLp = U *ᵥ z := by
      rw [h1sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdot : dotProduct ((1 - η • K) *ᵥ v.ofLp) ((1 - η • K) *ᵥ v.ofLp) = dotProduct z z := by
      rw [hUz, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hE.1,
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
      haveI : IsEmpty (Fin N) := ⟨fun i => by omega⟩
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
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin N, ntkMatrix Φ p (σ k) k := by
      funext p; rw [Matrix.det_apply]; simp [zsmul_eq_mul]
    rw [this]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    exact ContDiffAt.prod fun k _ => hentry (σ k) k
  have hadj_cd : ContDiffAt ℝ 1 (fun p => (ntkMatrix Φ p).adjugate i j) z := by
    have : (fun p => (ntkMatrix Φ p).adjugate i j) = fun p =>
        ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin N, (Function.update (ntkMatrix Φ p) j (Pi.single i 1)) (σ k) k := by
      funext p; rw [Matrix.adjugate_apply, Matrix.det_apply]; simp [zsmul_eq_mul]
    rw [this]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    refine ContDiffAt.prod fun k _ => ?_
    by_cases hσ : σ k = j
    · simp only [hσ, Function.update_self]; exact contDiffAt_const
    · simp only [Function.update_of_ne hσ]; exact hentry (σ k) k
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
    {N : ℕ} {Φ : E → EuclideanSpace ℝ (Fin N)} {Π : E → E} {y : EuclideanSpace ℝ (Fin N)} {z : E}
    (hΦ : ContDiffAt ℝ 2 Φ z) (hsurj : Function.Surjective (fderiv ℝ Φ z))
    (hΠ : ContDiffAt ℝ 2 Π z) (hΠz : Π z = z)
    (hfiber : ∀ᶠ θ in Filter.nhds z, Φ (Π θ) = y)
    (horth : ∀ᶠ θ in Filter.nhds z, ∀ v ∈ vertSpace Φ (Π θ), inner ℝ (Π θ - θ) v = 0) :
    (∀ u : E, fderiv ℝ Π z u = vertProj Φ z u) ∧
    (∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ Π) z w u = 0) := by
  have hΦ_diff : DifferentiableAt ℝ Φ z := hΦ.differentiableAt (by norm_num)
  have hΠ_diff : DifferentiableAt ℝ Π z := hΠ.differentiableAt (by norm_num)
  have hK : O39.IsSPDMat (ntkMatrix Φ z) := ntkMatrix_spd_of_surjective hΦ_diff hsurj
  have hΦ_ev_diff : ∀ᶠ θ in Filter.nhds z, DifferentiableAt ℝ Φ θ := by
    have := hΦ.eventually (by norm_num)
    exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
  have hΠ_ev_diff : ∀ᶠ θ in Filter.nhds z, DifferentiableAt ℝ Π θ := by
    have := hΠ.eventually (by norm_num)
    exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
  have hK_ev_spd : ∀ᶠ p in Filter.nhds z, O39.IsSPDMat (ntkMatrix Φ p) := by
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
          refine hcd.continuousAt.congr ?_
          exact hΦ_ev_diff.mono fun p hp => by
            apply ext_inner_right ℝ; intro w
            rw [InnerProductSpace.toDual_symm_apply, inner_horizField_eq_inner_fderiv _ hp w,
              fderiv_scalarFun_apply _ hp w]
        exact (hX a).inner (hX b)
      have hdet : (fun p => (ntkMatrix Φ p).det) = fun p =>
          ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ k : Fin N, ntkMatrix Φ p (σ k) k := by
        funext p; rw [Matrix.det_apply]; simp [zsmul_eq_mul]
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
  have h1 : ∀ u : E, fderiv ℝ Π z u = vertProj Φ z u := by
    have hmem : ∀ u : E, fderiv ℝ Π z u ∈ vertSpace Φ z := by
      intro u
      change fderiv ℝ Φ z (fderiv ℝ Π z u) = 0
      have hc : HasFDerivAt (fun θ => Φ (Π θ)) ((fderiv ℝ Φ z).comp (fderiv ℝ Π z)) z := by
        simpa [hΠz] using hΦ_diff.hasFDerivAt.comp z hΠ_diff.hasFDerivAt
      have hc0 : HasFDerivAt (fun θ => Φ (Π θ)) 0 z :=
        (hasFDerivAt_const y z).congr_of_eventuallyEq hfiber
      have := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L u) (hc.unique hc0)
      simpa using this
    intro u
    have hperp : ∀ v₀ ∈ vertSpace Φ z, inner ℝ (fderiv ℝ Π z u - u) v₀ = 0 := by
      intro v₀ hv₀
      let v : E → E := fun θ => vertProj Φ (Π θ) v₀
      have hv_diff : DifferentiableAt ℝ v z := by
        have := (hvExt_cd v₀).differentiableAt (by norm_num)
        rw [← hΠz] at this
        exact this.comp z hΠ_diff
      have hvz : v z = v₀ := by
        dsimp only [v]; rw [hΠz]
        exact (Submodule.starProjection_eq_self_iff).mpr hv₀
      have hzero_ev : (fun θ => inner ℝ (Π θ - θ) (v θ)) =ᶠ[Filter.nhds z] fun _ => (0 : ℝ) :=
        horth.mono fun θ hθ => hθ (v θ) (vertProj_mem_vertSpace Φ (Π θ) v₀)
      have hfd1 := (hΠ_diff.hasFDerivAt.sub (hasFDerivAt_id z)).inner ℝ hv_diff.hasFDerivAt
      have hfd0 : HasFDerivAt (fun θ => inner ℝ (Π θ - θ) (v θ)) 0 z :=
        (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hzero_ev
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, hΠz, sub_self,
        inner_zero_left, add_zero, hvz] at heq
      have hsub : fderiv ℝ (fun θ => Π θ - θ) z u = fderiv ℝ Π z u - u := by
        have := (hΠ_diff.hasFDerivAt.sub (hasFDerivAt_id z)).fderiv
        simp [this]
      simpa [ContinuousLinearMap.sub_apply, inner_zero_right] using heq
    have hdiff_mem : fderiv ℝ Π z u - vertProj Φ z u ∈ vertSpace Φ z :=
      (vertSpace Φ z).sub_mem (hmem u) (vertProj_mem_vertSpace Φ z u)
    have hself : inner ℝ (fderiv ℝ Π z u - vertProj Φ z u) (fderiv ℝ Π z u - vertProj Φ z u) = 0 := by
      have hp1 := hperp _ hdiff_mem
      have hp2 : inner ℝ (vertProj Φ z u - u) (fderiv ℝ Π z u - vertProj Φ z u) = 0 := by
        rw [real_inner_comm]
        have := (Submodule.starProjection_inner_eq_zero (vertSpace Φ z) u)
        rw [show (vertSpace Φ z).starProjection u = vertProj Φ z u from rfl] at this
        have h := this (fderiv ℝ Π z u - vertProj Φ z u) hdiff_mem
        rw [inner_sub_right] at h ⊢
        linarith
      calc inner ℝ (fderiv ℝ Π z u - vertProj Φ z u) (fderiv ℝ Π z u - vertProj Φ z u)
          = inner ℝ (fderiv ℝ Π z u - u) (fderiv ℝ Π z u - vertProj Φ z u) -
            inner ℝ (vertProj Φ z u - u) (fderiv ℝ Π z u - vertProj Φ z u) := by
              rw [← inner_sub_left]; congr 1; abel
        _ = 0 := by rw [hp1, hp2, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
  -- Part 2: D²Π(z)[w, u] = 0 for u, w ∈ H_z = V_zᗮ
  have h2 : ∀ u w : E, u ∈ (vertSpace Φ z)ᗮ → w ∈ (vertSpace Φ z)ᗮ →
      fderiv ℝ (fderiv ℝ Π) z w u = 0 := by
    intro u w hu hw
    have hDu0 : fderiv ℝ Π z u = 0 := by
      rw [h1 u]; exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr hu
    have hDw0 : fderiv ℝ Π z w = 0 := by
      rw [h1 w]; exact (Submodule.starProjection_apply_eq_zero_iff (vertSpace Φ z)).mpr hw
    have hd2Π_diff : DifferentiableAt ℝ (fderiv ℝ Π) z :=
      (hΠ.fderiv_right (by norm_num)).differentiableAt (by norm_num)
    have hdΦ_diff : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
      (hΦ.fderiv_right (by norm_num)).differentiableAt (by norm_num)
    -- Step 2a: D²Π(z)[w, u] ∈ vertSpace Φ z
    have hmem : fderiv ℝ (fderiv ℝ Π) z w u ∈ vertSpace Φ z := by
      change fderiv ℝ Φ z (fderiv ℝ (fderiv ℝ Π) z w u) = 0
      have hfd_comp : (fun θ => fderiv ℝ Φ (Π θ) (fderiv ℝ Π θ u)) =ᶠ[Filter.nhds z]
          fun _ => (0 : EuclideanSpace ℝ (Fin N)) := by
        have hfib_nhds : ∀ᶠ θ in Filter.nhds z, (fun x => Φ (Π x)) =ᶠ[Filter.nhds θ] fun _ => y :=
          eventually_eventually_nhds.mpr hfiber
        have hmap_nhds : Filter.Tendsto Π (Filter.nhds z) (Filter.nhds z) := by
          rw [← hΠz]; exact hΠ_diff.continuousAt
        filter_upwards [hfib_nhds, hΠ_ev_diff, hmap_nhds.eventually hΦ_ev_diff] with θ hθfib hθΠ hθΦ
        have hc : HasFDerivAt (fun x => Φ (Π x)) ((fderiv ℝ Φ (Π θ)).comp (fderiv ℝ Π θ)) θ :=
          hθΦ.hasFDerivAt.comp θ hθΠ.hasFDerivAt
        have hc0 : HasFDerivAt (fun x => Φ (Π x)) 0 θ :=
          (hasFDerivAt_const y θ).congr_of_eventuallyEq hθfib
        have := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L u) (hc.unique hc0)
        simpa using this
      have hL_fd : HasFDerivAt (fun θ => fderiv ℝ Φ (Π θ))
          ((fderiv ℝ (fderiv ℝ Φ) z).comp (fderiv ℝ Π z)) z := by
        simpa [hΠz] using hdΦ_diff.hasFDerivAt.comp z hΠ_diff.hasFDerivAt
      have ha_fd : HasFDerivAt (fun θ => fderiv ℝ Π θ u)
          ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ (fderiv ℝ Π) z)) z :=
        (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2Π_diff.hasFDerivAt
      have hprod := hL_fd.clm_apply ha_fd
      have h0 := (hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin N)) z).congr_of_eventuallyEq hfd_comp
      have heq := congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin N) => L w) (hprod.unique h0)
      simpa [hΠz, hDu0, hDw0] using heq
    -- Step 2b: inner ℝ (D²Π(z)[w, u]) v₀ = 0 for all v₀ ∈ vertSpace Φ z
    set v₀ := fderiv ℝ (fderiv ℝ Π) z w u
    let v : E → E := fun θ => vertProj Φ (Π θ) v₀
    have hv_cd : ContDiffAt ℝ 1 v z := by
      have := hvExt_cd v₀
      rw [← hΠz] at this
      exact this.comp z (hΠ.of_le (by norm_num))
    have hmap_nhds : Filter.Tendsto Π (Filter.nhds z) (Filter.nhds z) := by
      rw [← hΠz]; exact hΠ_diff.continuousAt
    have hv_ev_diff : ∀ᶠ θ in Filter.nhds z, DifferentiableAt ℝ v θ := by
      have := hv_cd.eventually (by norm_num)
      exact this.mono fun θ hθ => hθ.differentiableAt (by norm_num)
    have hDvu0 : fderiv ℝ v z u = 0 := by
      have hve := (hvExt_cd v₀).differentiableAt (by norm_num)
      rw [← hΠz] at hve
      have hc := hve.hasFDerivAt.comp z hΠ_diff.hasFDerivAt
      have := congrArg (fun L : E →L[ℝ] E => L u) hc.fderiv
      simpa [hDu0] using this
    have hzero_ev : (fun θ => inner ℝ (Π θ - θ) (v θ)) =ᶠ[Filter.nhds z] fun _ => (0 : ℝ) :=
      horth.mono fun θ hθ => hθ (v θ) (vertProj_mem_vertSpace Φ (Π θ) v₀)
    have hsum_ev : (fun θ => inner ℝ (fderiv ℝ Π θ u - u) (v θ) +
        inner ℝ (Π θ - θ) (fderiv ℝ v θ u)) =ᶠ[Filter.nhds z] fun _ => (0 : ℝ) := by
      have hzn := eventually_eventually_nhds.mpr hzero_ev
      filter_upwards [hzn, hΠ_ev_diff, hv_ev_diff] with θ hθz hθΠ hθv
      have hfd1 := (hθΠ.hasFDerivAt.sub (hasFDerivAt_id θ)).inner ℝ hθv.hasFDerivAt
      have hfd0 : HasFDerivAt (fun x => inner ℝ (Π x - x) (v x)) 0 θ :=
        (hasFDerivAt_const (0 : ℝ) θ).congr_of_eventuallyEq hθz
      have heq := congrArg (fun L : E →L[ℝ] ℝ => L u) (hfd1.unique hfd0)
      simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.id_apply, InnerProductSpace.toDual_apply_apply,
        add_comm] using heq
    -- Second term `inner (Π θ - θ) (Dv θ u)` has Fréchet derivative 0 at z via `IsLittleO`!
    have hg_fd : HasFDerivAt (fun θ => inner ℝ (Π θ - θ) (fderiv ℝ v θ u)) 0 z := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hcont_dv : Filter.Tendsto (fun h => fderiv ℝ v (z + h) u) (Filter.nhds 0) (Filter.nhds 0) := by
        have hc_dv : ContinuousAt (fun θ => fderiv ℝ v θ u) z :=
          ((ContinuousLinearMap.apply ℝ E u).continuous.comp_continuousAt
            (hv_cd.fderiv_right (by norm_num)).continuousAt)
        simpa [hDvu0] using hc_dv.comp (continuous_const.add continuous_id).continuousAt
      have hlin : (fun h => ‖Π (z + h) - (z + h)‖) =O[Filter.nhds 0] fun h => ‖h‖ := by
        have hd := (hΠ_diff.hasFDerivAt.sub (hasFDerivAt_id z))
        have hlo := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).isBigO
        refine (hlo.add ((fderiv ℝ Π z - ContinuousLinearMap.id ℝ E).isBigO_comp _ _)).congr' ?_ ?_
        · exact Filter.Eventually.of_forall fun h => by simp [hΠz]
        · exact Filter.Eventually.of_forall fun _ => rfl
      have hlo_dv : (fun h => ‖fderiv ℝ v (z + h) u‖) =o[Filter.nhds 0] fun _ => (1 : ℝ) :=
        (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using hcont_dv.norm)
      refine (Asymptotics.IsBigO.trans_isLittleO
        (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun h => by
          simpa [hΠz, Real.norm_eq_abs] using abs_real_inner_le_norm (Π (z + h) - (z + h)) (fderiv ℝ v (z + h) u)))
        (by simpa [mul_one] using hlin.mul_isLittleO hlo_dv))
    have hf_fd : HasFDerivAt (fun θ => inner ℝ (fderiv ℝ Π θ u - u) (v θ)) _ z :=
      (((ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp z hd2Π_diff.hasFDerivAt).sub
        (hasFDerivAt_const u z)).inner ℝ (hv_cd.differentiableAt (by norm_num)).hasFDerivAt
    have h0_fd : HasFDerivAt (fun θ => inner ℝ (fderiv ℝ Π θ u - u) (v θ) +
        inner ℝ (Π θ - θ) (fderiv ℝ v θ u)) 0 z :=
      (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq hsum_ev
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L w) ((hf_fd.add hg_fd).unique h0_fd)
    have hvz : v z = v₀ := by
      dsimp only [v]; rw [hΠz]; exact (Submodule.starProjection_eq_self_iff).mpr hmem
    have hself : inner ℝ v₀ v₀ = 0 := by
      simpa [hvz, hDu0, hDvu0, v₀, real_inner_comm] using heq
    exact inner_self_eq_zero.mp hself
  exact ⟨h1, h2⟩

end TheoryLab.NNSubRiemannian.O37
