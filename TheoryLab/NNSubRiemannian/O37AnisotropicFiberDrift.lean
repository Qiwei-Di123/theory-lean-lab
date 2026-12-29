import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C04ClosureSubmersion
import TheoryLab.NNSubRiemannian.C05HolonomyShift
import TheoryLab.NNSubRiemannian.O27AnisotropicSGDDiffusion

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
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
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
    have h1 := (Submodule.starProjection_eq_self_iff).mpr ((vertSpace gatedWitnessPhi θ₀).smul_mem _ hb2_mem)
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
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb00, hb01, hb02, hb11, hb12,
      hb20, hb21, hb22]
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

end TheoryLab.NNSubRiemannian.O37
