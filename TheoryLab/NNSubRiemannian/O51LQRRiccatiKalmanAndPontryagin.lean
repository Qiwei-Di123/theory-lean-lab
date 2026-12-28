import Mathlib
import TheoryLab.NNSubRiemannian.A50HamiltonianSymplecticAdjointAndRealNVP

/-!
# O51 (`O-15` | NEW Level-2 Frontier: Optimal Control, Discrete LQR/DARE, Kalman Duality & `H_∞` Riccati)

Opens brand-new Level-2 frontier **`O-15`** (**230th Lean file**, completing the Tier-15 quartet
`{M-15, A-15, D-15, O-15}`!), directly bridging `A50`'s canonical symplectic matrix `sympJ` to
optimal control, filtering, and zero-sum differential games:

1. **Arbitrary-Dimension Discrete LQR, Joseph Form & Infinite-Horizon DARE
   (`lqr_bellman_riccati_and_dare`)**:
   - Exact completing-the-square Bellman stage identity for arbitrary `n × n`, `n × m` matrices
     `(A, B)`, symmetric PSD `Q, P`, and symmetric PD `R`, yielding unique optimal feedback
     `u* = -K x` (`K = (R + Bᵀ P B)⁻¹ Bᵀ P A`).
   - Exact Joseph / Lyapunov form `riccatiStep P = Q + Kᵀ R K + (A - B K)ᵀ P (A - B K)`, proving
     PSD preservation (and PD preservation whenever `Q` is PD) without Schur complements.
   - Exact `T`-horizon quadratic value-deficit telescoping identity and unique feedback optimality.
   - Loewner monotonicity of `riccatiStep`, monotone entrywise convergence (via polarization) under
     ANY stabilizing linear feedback Lyapunov barrier `P_bar`, continuity of `riccatiStep` on the
     PSD cone (via `M⁻¹ = det(M)⁻¹ • adjugate M`), yielding an **exact DARE fixed point `P*`**!
   - Unconditional infinite-horizon lower bound `x₀ᵀ P* x₀ ≤ J_∞(x₀, u)` (via `P_T ⪯ P*`), exact
     attainment under `u_t* = -K* x_t`, and asymptotic stability `x_t → 0` when `Q` is PD!

2. **Exact Kalman–LQR Transpose Duality, Joseph Covariance & Information Filter
   (`kalman_lqr_duality_and_joseph`)**:
   - Arbitrary `(n, p)` Joseph posterior covariance matrix completing-the-square identity:
     `josephCov(G) = josephCov(L) + (G - L)(R_v + C Σ Cᵀ)(G - L)ᵀ`, proving full Loewner-order
     MMSE optimality of the Kalman gain `L = Σ Cᵀ (R_v + C Σ Cᵀ)⁻¹` with strict uniqueness `G = L`.
   - Exact reduction to `Σ - Σ Cᵀ (R_v + C Σ Cᵀ)⁻¹ C Σ` and exact **Information-Filter (Woodbury)**
     precision additivity `Σ_post⁻¹ = Σ⁻¹ + Cᵀ R_v⁻¹ C` whenever `Σ` is PD.
   - Exact Kalman–LQR transpose duality `kalmanStep A C Q_w R_v Σ = riccatiStep Aᵀ Cᵀ Q_w R_v Σ`
     and gain duality `(A * L(Σ))ᵀ = riccatiGain Aᵀ Cᵀ R_v Σ`, inheriting Loewner monotonicity,
     PSD preservation, and DARE convergence directly from Section 1!
   - Exact 1D steady-state random-walk Kalman filter closed form `p* = (q + √(q² + 4 q r)) / 2`,
     `k* = p* / (p* + r) ∈ (0, 1)`, high-SNR limit `k* → 1`, and low-SNR limit `k* → 0`!

3. **Continuous-Time CARE, Pontryagin Symplectic `sp(2n)` Matrix & `H_∞` Game Riccati
   (`continuous_care_pontryagin_and_hinfty`)**:
   - Direct cross-pillar bridge to `A50.sympJ n`: the `2n × 2n` LQR Hamiltonian matrix
     `H_LQR = [A, -B R⁻¹ Bᵀ; -Q, -Aᵀ]` lies in the symplectic Lie algebra `sp(2n)`
     (`Hᵀ J + J H = 0`), satisfies exact Hamiltonian eigenvalue symmetry `det(λI - H) = det(-λI - H)`,
     and leaves the Riccati graph subspace `[I; P]` invariant with restricted closed-loop matrix
     `A_cl = A - B R⁻¹ Bᵀ P`!
   - Exact continuous-time LQR integral completing-the-square identity & global optimality of
     `u* = -R⁻¹ Bᵀ P x` via CARE.
   - Exact zero-sum differential game / `H_∞` robust control GARE saddle-point identity
     `xᵀ Q x + uᵀ R u - γ² wᵀ w + d/dt(xᵀ P x) = (u + K x)ᵀ R (u + K x) - γ² ‖w - w*‖₂²`,
     guaranteed `L₂`-gain attenuation under `u*` with equality iff `w = w* = γ⁻² Dᵀ P x`, and
     exact 1D `H_∞` breakdown phase transition at `γ_c = 1` (`p*(γ) = 1/√(1 - γ⁻²) → ∞`, impossible
     for `γ ≤ 1`)!

4. **Concrete Witnesses (`lqr_kalman_hinfty_o51_witness`)**:
   - 2D double integrator `A = [[1, 1], [0, 1]], B = [[0], [1]], Q = I₂, R = [1]`: strict Loewner
     growth `0 = P₀ ≺ P₁ = I₂ ≺ P₂ = [[2, 1], [1, 5/2]]` and exact suboptimal cost gap `3 - 5/2 = 1/2`.
   - 1D golden-ratio DARE & Kalman filter (`a = b = q = r = 1`): `P* = φ = (1 + √5)/2`,
     `K* = 1/φ`, `A_cl = 1/φ² < 1`, `Σ_post* = 1/φ`, and exact precision check `1/Σ_post* = 1/φ + 1 = φ`.
   - 1D continuous `sp(2)` Hamiltonian matrix witness (`a = 0, b = q = r = 1, p = 1`):
     `Hᵀ J + J H = 0`, graph invariance `H [1; 1] = -1 [1; 1]`, and sharp `H_∞` transition
     (`γ = √2 ⇒ p* = √2` vs. `γ = 1 ⇒ ∀ p : ℝ, -p²(1 - 1) + 1 ≠ 0`).
-/

namespace TheoryLab.NNSubRiemannian.O51

open scoped BigOperators Matrix
open Filter Topology
open TheoryLab.NNSubRiemannian.A50

/-! ### Section 0: Self-Contained Real Quadratic Forms, Loewner Order & Matrix Continuity -/

/-- Real symmetric positive semidefinite matrix predicate via quadratic forms. -/
def IsPSD {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ x : Fin n → ℝ, 0 ≤ dotProduct x (M *ᵥ x)

/-- Real symmetric positive definite matrix predicate via quadratic forms. -/
def IsPD {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < dotProduct x (M *ᵥ x)

/-- Loewner order `M₁ ⪯ M₂` (`M₂ - M₁` is symmetric PSD). -/
def LoewnerLe {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPSD (M₂ - M₁)

/-- Strict Loewner order `M₁ ≺ M₂` (`M₂ - M₁` is symmetric PD). -/
def LoewnerLt {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPD (M₂ - M₁)

lemma isPD_isPSD {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPD M) : IsPSD M :=
  ⟨hM.1, fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · exact (hM.2 x hx).le⟩

lemma isPSD_zero (n : ℕ) : IsPSD (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.isSymm_zero, fun _ => by simp⟩

lemma isPSD_add {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPSD M) (hN : IsPSD N) : IsPSD (M + N) :=
  ⟨hM.1.add hN.1, fun x => by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_nonneg (hM.2 x) (hN.2 x)⟩

lemma isPD_add_isPSD {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPD M) (hN : IsPSD N) : IsPD (M + N) :=
  ⟨hM.1.add hN.1, fun x hx => by
    rw [Matrix.add_mulVec, dotProduct_add]
    exact add_pos_of_pos_of_nonneg (hM.2 x hx) (hN.2 x)⟩

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (v : ι → ℝ) (u : κ → ℝ) :
    dotProduct (M *ᵥ v) u = dotProduct v (Mᵀ *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]

private lemma quad_conj_eq {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) :
    dotProduct (A *ᵥ x) (P *ᵥ (A *ᵥ x)) = dotProduct x ((Aᵀ * P * A) *ᵥ x) := by
  rw [mulVec_dotProduct_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma isPSD_conj {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsPSD P)
    (A : Matrix (Fin n) (Fin m) ℝ) : IsPSD (Aᵀ * P * A) := by
  refine ⟨?_, fun x => ?_⟩
  · change (Aᵀ * P * A)ᵀ = Aᵀ * P * A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hP.1.eq,
      Matrix.mul_assoc]
  · rw [← quad_conj_eq]
    exact hP.2 (A *ᵥ x)

lemma isPSD_conj_right {n p : ℕ} {P : Matrix (Fin p) (Fin p) ℝ} (hP : IsPSD P)
    (A : Matrix (Fin n) (Fin p) ℝ) : IsPSD (A * P * Aᵀ) := by
  simpa [Matrix.transpose_transpose] using isPSD_conj hP Aᵀ

lemma isPD_isUnit_det {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPD M) : IsUnit M.det := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := hM.2 v hne
    simp only [Matrix.mulVecLin_apply] at hv
    simp [hv] at hpos
  have hbij : Function.Bijective M.mulVecLin :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e := LinearEquiv.ofBijective M.mulVecLin hbij
  let N : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hMN : M * N = 1 := by
    ext i j
    have h1 : (M * N) *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [← Matrix.mulVec_mulVec]
      change M.mulVecLin (N.mulVecLin (Pi.single j 1)) = Pi.single j 1
      have hN : N.mulVecLin (Pi.single j 1) = e.symm (Pi.single j 1) := by
        change Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap) (Pi.single j 1) = _
        rw [Matrix.toLin'_toMatrix']; rfl
      rw [hN]
      exact e.apply_symm_apply (Pi.single j 1)
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun h1 i
  exact isUnit_iff_exists_inv.mpr ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩

lemma isSymm_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) : M⁻¹.IsSymm := by
  change (M⁻¹)ᵀ = M⁻¹
  rw [Matrix.transpose_nonsing_inv, hM.eq]

lemma isPD_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsPD M) : IsPD M⁻¹ := by
  have hu := isPD_isUnit_det hM
  refine ⟨isSymm_inv hM.1, fun x hx => ?_⟩
  have hy_ne : M⁻¹ *ᵥ x ≠ 0 := fun h0 => hx (by
    calc x = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
      _ = (M * M⁻¹) *ᵥ x := by rw [Matrix.mul_nonsing_inv _ hu]
      _ = M *ᵥ (M⁻¹ *ᵥ x) := (Matrix.mulVec_mulVec x M M⁻¹).symm
      _ = 0 := by rw [h0, Matrix.mulVec_zero])
  have h := hM.2 (M⁻¹ *ᵥ x) hy_ne
  rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm] at h

lemma isPSD_eq_zero_of_quad_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPD M) {x : Fin n → ℝ} (h : dotProduct x (M *ᵥ x) = 0) : x = 0 := by
  by_contra hne
  exact (hM.2 x hne).ne' h

lemma symm_quad_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) : dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  rw [dotProduct_mulVec_eq, hM.eq, dotProduct_comm]

lemma symm_polarization {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : Fin n → ℝ) :
    dotProduct x (M *ᵥ y) =
      (dotProduct (x + y) (M *ᵥ (x + y)) - dotProduct (x - y) (M *ᵥ (x - y))) / 4 := by
  have h1 : dotProduct (x + y) (M *ᵥ (x + y)) =
      dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) + 2 * dotProduct x (M *ᵥ y) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      symm_quad_comm hM y x]
    ring
  have h2 : dotProduct (x - y) (M *ᵥ (x - y)) =
      dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) - 2 * dotProduct x (M *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      symm_quad_comm hM y x]
    ring
  linarith

lemma entry_eq_polarization {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (i j : Fin n) :
    M i j =
      (dotProduct (Pi.single i 1 + Pi.single j 1) (M *ᵥ (Pi.single i 1 + Pi.single j 1)) -
       dotProduct (Pi.single i 1 - Pi.single j 1) (M *ᵥ (Pi.single i 1 - Pi.single j 1))) / 4 := by
  rw [← symm_polarization hM]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma loewnerLe_refl {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : LoewnerLe M M := by
  simpa [LoewnerLe] using isPSD_zero n

lemma loewnerLe_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (h1 : LoewnerLe A B) (h2 : LoewnerLe B C) : LoewnerLe A C := by
  have heq : C - A = (C - B) + (B - A) := by abel
  rw [LoewnerLe, heq]
  exact isPSD_add h2 h1

lemma loewnerLe_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : LoewnerLe A B) (x : Fin n → ℝ) :
    dotProduct x (A *ᵥ x) ≤ dotProduct x (B *ᵥ x) := by
  have hnn := h.2 x
  rw [Matrix.sub_mulVec, dotProduct_sub] at hnn
  linarith

lemma loewnerLe_of_quad {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hq : ∀ x : Fin n → ℝ, dotProduct x (A *ᵥ x) ≤ dotProduct x (B *ᵥ x)) :
    LoewnerLe A B := by
  refine ⟨hB.sub hA, fun x => ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith [hq x]

/-- Entrywise continuity of matrix determinant. -/
lemma continuous_matrix_det {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
  have : (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) =
      fun M => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M (σ i) i := by
    ext M; rw [Matrix.det_apply]; refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [this]
  exact continuous_finset_sum Finset.univ fun σ _ =>
    continuous_const.mul (continuous_finset_prod Finset.univ fun i _ =>
      (continuous_apply i).comp (continuous_apply (σ i)))

/-- Entrywise continuity of matrix adjugate. -/
lemma continuous_matrix_adjugate {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => M.adjugate) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine (continuous_matrix_det).comp ?_
  refine continuous_pi fun r => continuous_pi fun c => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hr]
    exact (continuous_apply c).comp (continuous_apply r)

/-- Entrywise continuity of matrix inverse at any invertible matrix (`det M ≠ 0`). -/
lemma continuousAt_matrix_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0) :
    ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) M := by
  have heq : (fun X : Matrix (Fin n) (Fin n) ℝ => X⁻¹) =
      fun X => (X.det)⁻¹ • X.adjugate := by
    ext X i j
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((continuous_matrix_det.continuousAt.inv₀ hdet).smul
    continuous_matrix_adjugate.continuousAt)

/-! ### Section 1: Arbitrary-Dimension Discrete LQR, Joseph Form & Infinite-Horizon DARE -/

/-- LQR control-Gram matrix `S(P) = R + Bᵀ P B`. -/
def lqrS {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  R + Bᵀ * P * B

/-- LQR optimal feedback gain `K(P) = (R + Bᵀ P B)⁻¹ Bᵀ P A` (`u* = -K x`). -/
noncomputable def lqrGain {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  (lqrS B R P)⁻¹ * (Bᵀ * P * A)

/-- Discrete-time Riccati backup operator `Q + Aᵀ P A - Aᵀ P B (R + Bᵀ P B)⁻¹ Bᵀ P A`. -/
noncomputable def riccatiStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q + Aᵀ * P * A - (Aᵀ * P * B) * (lqrS B R P)⁻¹ * (Bᵀ * P * A)

/-- Backward Riccati recursion starting from terminal cost `P_f`. -/
noncomputable def riccatiSeq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P_f : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P_f
  | k + 1 => riccatiStep A B Q R (riccatiSeq A B Q R P_f k)

/-- Linear state rollout `x_{t+1} = A x_t + B u_t`. -/
def lqrState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => A *ᵥ lqrState A B x₀ u t + B *ᵥ u t

/-- Finite-horizon LQR quadratic cost `∑_{t<T} (x_tᵀ Q x_t + u_tᵀ R u_t) + x_Tᵀ P_f x_T`. -/
def lqrCost {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (P_f : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T,
    (dotProduct (lqrState A B x₀ u t) (Q *ᵥ lqrState A B x₀ u t) +
     dotProduct (u t) (R *ᵥ u t))) +
  dotProduct (lqrState A B x₀ u T) (P_f *ᵥ lqrState A B x₀ u T)

lemma lqrS_isPD {n m : ℕ} (B : Matrix (Fin n) (Fin m) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPD R) (hP : IsPSD P) : IsPD (lqrS B R P) :=
  isPD_add_isPSD hR (isPSD_conj hP B)

/-- Exact completing-the-square identity for the one-step Bellman Q-function. -/
lemma lqr_stage_complete_square {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPD R) (hP : IsPSD P) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    dotProduct x (Q *ᵥ x) + dotProduct u (R *ᵥ u) +
      dotProduct (A *ᵥ x + B *ᵥ u) (P *ᵥ (A *ᵥ x + B *ᵥ u)) =
    dotProduct x (riccatiStep A B Q R P *ᵥ x) +
      dotProduct (u + lqrGain A B R P *ᵥ x)
        (lqrS B R P *ᵥ (u + lqrGain A B R P *ᵥ x)) := by
  have hS : IsPD (lqrS B R P) := lqrS_isPD B hR hP
  have huS : IsUnit (lqrS B R P).det := isPD_isUnit_det hS
  set S := lqrS B R P
  set K := lqrGain A B R P
  have hSK : S * K = Bᵀ * P * A := by
    change S * (S⁻¹ * (Bᵀ * P * A)) = Bᵀ * P * A
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huS, Matrix.one_mul]
  have hcross1 : dotProduct (A *ᵥ x) (P *ᵥ (B *ᵥ u)) = dotProduct u ((Bᵀ * P * A) *ᵥ x) := by
    rw [symm_quad_comm hP.1, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hcross2 : dotProduct (B *ᵥ u) (P *ᵥ (A *ᵥ x)) = dotProduct u ((Bᵀ * P * A) *ᵥ x) := by
    rw [mulVec_dotProduct_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have huBu : dotProduct (B *ᵥ u) (P *ᵥ (B *ᵥ u)) = dotProduct u ((Bᵀ * P * B) *ᵥ u) :=
    quad_conj_eq B P u
  have hKx_term : dotProduct (K *ᵥ x) (S *ᵥ (K *ᵥ x)) =
      dotProduct x (((Aᵀ * P * B) * S⁻¹ * (Bᵀ * P * A)) *ᵥ x) := by
    have hKT : Kᵀ = (Aᵀ * P * B) * S⁻¹ := by
      change (S⁻¹ * (Bᵀ * P * A))ᵀ = (Aᵀ * P * B) * S⁻¹
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hP.1.eq, (isSymm_inv hS.1).eq]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, hSK, mulVec_dotProduct_eq, hKT, Matrix.mulVec_mulVec]
  have huKx : dotProduct u (S *ᵥ (K *ᵥ x)) = dotProduct u ((Bᵀ * P * A) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hSK]
  have hKxu : dotProduct (K *ᵥ x) (S *ᵥ u) = dotProduct u ((Bᵀ * P * A) *ᵥ x) := by
    rw [symm_quad_comm hS.1, huKx]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hcross1, hcross2, huBu]
  rw [riccatiStep, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, huKx, hKxu, hKx_term]
  have hSu : dotProduct u (S *ᵥ u) = dotProduct u (R *ᵥ u) + dotProduct u ((Bᵀ * P * B) *ᵥ u) := by
    simp only [S, lqrS, Matrix.add_mulVec, dotProduct_add]
  have hAPA : dotProduct (A *ᵥ x) (P *ᵥ (A *ᵥ x)) = dotProduct x ((Aᵀ * P * A) *ᵥ x) :=
    quad_conj_eq A P x
  rw [hSu, hAPA]
  ring

/-- Exact **Joseph / Lyapunov identity**: `riccatiStep P = Q + Kᵀ R K + (A - B K)ᵀ P (A - B K)`. -/
lemma riccatiStep_joseph_eq {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hR : IsPD R) (hP : IsPSD P) :
    let K := lqrGain A B R P
    riccatiStep A B Q R P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by
  intro K
  have hS : IsPD (lqrS B R P) := lqrS_isPD B hR hP
  have huS : IsUnit (lqrS B R P).det := isPD_isUnit_det hS
  have hSK : lqrS B R P * K = Bᵀ * P * A := by
    simp only [K, lqrGain, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huS, Matrix.one_mul]
  have hKT_BPA : Kᵀ * (Bᵀ * P * A) = (Aᵀ * P * B) * (lqrS B R P)⁻¹ * (Bᵀ * P * A) := by
    have hKT : Kᵀ = (Aᵀ * P * B) * (lqrS B R P)⁻¹ := by
      simp only [K, lqrGain, Matrix.transpose_mul, Matrix.transpose_transpose, hP.1.eq,
        (isSymm_inv hS.1).eq, Matrix.mul_assoc]
    rw [hKT]
  have hKTSK : Kᵀ * lqrS B R P * K = (Aᵀ * P * B) * (lqrS B R P)⁻¹ * (Bᵀ * P * A) := by
    rw [Matrix.mul_assoc, hSK, hKT_BPA]
  have hexp : Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) =
      Aᵀ * P * A - Kᵀ * (Bᵀ * P * A) - (Aᵀ * P * B) * K + Kᵀ * lqrS B R P * K := by
    simp only [lqrS, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hATPBK : (Aᵀ * P * B) * K = (Aᵀ * P * B) * (lqrS B R P)⁻¹ * (Bᵀ * P * A) := by
    simp only [K, lqrGain, Matrix.mul_assoc]
  rw [riccatiStep, add_assoc, hexp, hKT_BPA, hATPBK, hKTSK]
  abel

lemma riccatiStep_isPSD {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPSD Q) (hR : IsPD R) (hP : IsPSD P) : IsPSD (riccatiStep A B Q R P) := by
  rw [riccatiStep_joseph_eq A B Q hR hP]
  exact isPSD_add (isPSD_add hQ (isPSD_conj (isPD_isPSD hR) _)) (isPSD_conj hP _)

lemma riccatiStep_isPD_of_Q {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPD Q) (hR : IsPD R) (hP : IsPSD P) : IsPD (riccatiStep A B Q R P) := by
  rw [riccatiStep_joseph_eq A B Q hR hP, add_assoc]
  exact isPD_add_isPSD hQ (isPSD_add (isPSD_conj (isPD_isPSD hR) _) (isPSD_conj hP _))

/-- One-step comparison against ANY linear feedback matrix `F` (Lyapunov upper bound!). -/
lemma riccatiStep_le_feedback {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPSD Q) (hR : IsPD R) (hP : IsPSD P) (F : Matrix (Fin m) (Fin n) ℝ) :
    LoewnerLe (riccatiStep A B Q R P) (Q + Fᵀ * R * F + (A - B * F)ᵀ * P * (A - B * F)) := by
  have hS := lqrS_isPD B hR hP
  refine loewnerLe_of_quad (riccatiStep_isPSD A B hQ hR hP).1
    (isPSD_add (isPSD_add hQ (isPSD_conj (isPD_isPSD hR) F)) (isPSD_conj hP (A - B * F))).1
    fun x => ?_
  have hcs := lqr_stage_complete_square A B Q hR hP x (-(F *ᵥ x))
  have hlhs : dotProduct x (Q *ᵥ x) + dotProduct (-(F *ᵥ x)) (R *ᵥ (-(F *ᵥ x))) +
      dotProduct (A *ᵥ x + B *ᵥ (-(F *ᵥ x))) (P *ᵥ (A *ᵥ x + B *ᵥ (-(F *ᵥ x)))) =
      dotProduct x ((Q + Fᵀ * R * F + (A - B * F)ᵀ * P * (A - B * F)) *ᵥ x) := by
    have h1 : A *ᵥ x + B *ᵥ (-(F *ᵥ x)) = (A - B * F) *ᵥ x := by
      rw [Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, sub_eq_add_neg]
    have h2 : dotProduct (-(F *ᵥ x)) (R *ᵥ (-(F *ᵥ x))) = dotProduct x ((Fᵀ * R * F) *ᵥ x) := by
      rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, quad_conj_eq]
    have h3 : dotProduct ((A - B * F) *ᵥ x) (P *ᵥ ((A - B * F) *ᵥ x)) =
        dotProduct x (((A - B * F)ᵀ * P * (A - B * F)) *ᵥ x) :=
      quad_conj_eq (A - B * F) P x
    rw [h1, h2, h3, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
  have hnn : 0 ≤ dotProduct (-(F *ᵥ x) + lqrGain A B R P *ᵥ x)
      (lqrS B R P *ᵥ (-(F *ᵥ x) + lqrGain A B R P *ᵥ x)) := (isPD_isPSD hS).2 _
  linarith

/-- **Loewner monotonicity of `riccatiStep`**: `P₁ ⪯ P₂ ⇒ T(P₁) ⪯ T(P₂)` in 3 lines! -/
lemma loewnerLe_riccatiStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P₁ P₂ : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPSD Q) (hR : IsPD R) (hP₁ : IsPSD P₁) (hP₂ : IsPSD P₂)
    (hle : LoewnerLe P₁ P₂) :
    LoewnerLe (riccatiStep A B Q R P₁) (riccatiStep A B Q R P₂) := by
  rw [riccatiStep_joseph_eq A B Q hR hP₂]
  have h1 := riccatiStep_le_feedback A B hQ hR hP₁ (lqrGain A B R P₂)
  have h2 : LoewnerLe
      (Q + (lqrGain A B R P₂)ᵀ * R * lqrGain A B R P₂ +
        (A - B * lqrGain A B R P₂)ᵀ * P₁ * (A - B * lqrGain A B R P₂))
      (Q + (lqrGain A B R P₂)ᵀ * R * lqrGain A B R P₂ +
        (A - B * lqrGain A B R P₂)ᵀ * P₂ * (A - B * lqrGain A B R P₂)) := by
    rw [LoewnerLe]
    have hsub : (Q + (lqrGain A B R P₂)ᵀ * R * lqrGain A B R P₂ +
        (A - B * lqrGain A B R P₂)ᵀ * P₂ * (A - B * lqrGain A B R P₂)) -
        (Q + (lqrGain A B R P₂)ᵀ * R * lqrGain A B R P₂ +
        (A - B * lqrGain A B R P₂)ᵀ * P₁ * (A - B * lqrGain A B R P₂)) =
        (A - B * lqrGain A B R P₂)ᵀ * (P₂ - P₁) * (A - B * lqrGain A B R P₂) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsub]
    exact isPSD_conj hle _
  exact loewnerLe_trans h1 h2

lemma riccatiSeq_isPSD {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {P_f : Matrix (Fin n) (Fin n) ℝ}
    (hQ : IsPSD Q) (hR : IsPD R) (hPf : IsPSD P_f) :
    ∀ k, IsPSD (riccatiSeq A B Q R P_f k)
  | 0 => hPf
  | k + 1 => riccatiStep_isPSD A B hQ hR (riccatiSeq_isPSD A B hQ hR hPf k)

/-- **Theorem 1 (`lqr_bellman_riccati_and_dare`)**:
1. Exact `T`-horizon quadratic value-deficit telescoping identity and unique optimal linear
   feedback `u_t* = -K_{T-1-t} x_t` for arbitrary `(n, m)`.
2. Exact Joseph-form PSD preservation and Loewner monotonicity of `riccatiStep`.
3. Under ANY symmetric PSD upper barrier `P_bar` with `riccatiStep P_bar ⪯ P_bar` (for instance,
   the Lyapunov matrix of any stabilizing linear feedback `F`), the zero-terminal Riccati sequence
   converges monotonically entrywise to an **exact DARE fixed point `P*`**, attaining optimal
   infinite-horizon cost `x₀ᵀ P* x₀`, with unconditional lower bound `x₀ᵀ P* x₀ ≤ J_∞(x₀, u)` and
   asymptotic state stability `x_t → 0` whenever `Q` is PD! -/
theorem lqr_bellman_riccati_and_dare {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (hQ : IsPSD Q) (hR : IsPD R) :
    -- (1) Exact T-horizon Bellman telescoping & unique optimality
    (∀ (P_f : Matrix (Fin n) (Fin n) ℝ), IsPSD P_f →
      ∀ (T : ℕ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ),
        lqrCost A B Q R P_f x₀ u T =
          dotProduct x₀ (riccatiSeq A B Q R P_f T *ᵥ x₀) +
          (∑ t ∈ Finset.range T,
            let Pk := riccatiSeq A B Q R P_f (T - 1 - t)
            let xt := lqrState A B x₀ u t
            dotProduct (u t + lqrGain A B R Pk *ᵥ xt)
              (lqrS B R Pk *ᵥ (u t + lqrGain A B R Pk *ᵥ xt))) ∧
        dotProduct x₀ (riccatiSeq A B Q R P_f T *ᵥ x₀) ≤ lqrCost A B Q R P_f x₀ u T ∧
        (lqrCost A B Q R P_f x₀ u T = dotProduct x₀ (riccatiSeq A B Q R P_f T *ᵥ x₀) ↔
          ∀ t < T, u t = -(lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
            lqrState A B x₀ u t))) ∧
    -- (2) Monotone DARE convergence under ANY Lyapunov/Riccati upper barrier P_bar
    (∀ (P_bar : Matrix (Fin n) (Fin n) ℝ), IsPSD P_bar →
      LoewnerLe (riccatiStep A B Q R P_bar) P_bar →
      ∃ Pstar : Matrix (Fin n) (Fin n) ℝ,
        Tendsto (riccatiSeq A B Q R 0) atTop (nhds Pstar) ∧
        IsPSD Pstar ∧
        (∀ k, LoewnerLe (riccatiSeq A B Q R 0 k) Pstar) ∧
        LoewnerLe Pstar P_bar ∧
        Pstar = riccatiStep A B Q R Pstar ∧
        -- Unconditional infinite-horizon lower bound & exact optimal feedback attainment
        (∀ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (Bcost : ℝ),
          (∀ T, lqrCost A B Q R 0 x₀ u T ≤ Bcost) →
          dotProduct x₀ (Pstar *ᵥ x₀) ≤ Bcost) ∧
        (∀ (x₀ : Fin n → ℝ),
          let Kstar := lqrGain A B R Pstar
          let Acl := A - B * Kstar
          (∀ T, ∑ t ∈ Finset.range T,
            (dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)) +
             dotProduct (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))) (R *ᵥ (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))))) =
            dotProduct x₀ (Pstar *ᵥ x₀) -
              dotProduct (Acl ^ T *ᵥ x₀) (Pstar *ᵥ (Acl ^ T *ᵥ x₀))) ∧
          (IsPD Q → Tendsto (fun t => Acl ^ t *ᵥ x₀) atTop (nhds 0)))) := by
  constructor
  · -- (1) Finite-horizon Bellman telescoping by induction on T
    intro P_f hPf T
    have htel : ∀ (T : ℕ) (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ),
        lqrCost A B Q R P_f x₀ u T =
          dotProduct x₀ (riccatiSeq A B Q R P_f T *ᵥ x₀) +
          ∑ t ∈ Finset.range T,
            let Pk := riccatiSeq A B Q R P_f (T - 1 - t)
            let xt := lqrState A B x₀ u t
            dotProduct (u t + lqrGain A B R Pk *ᵥ xt)
              (lqrS B R Pk *ᵥ (u t + lqrGain A B R Pk *ᵥ xt)) := by
      intro T
      induction T with
      | zero =>
        intro x₀ u
        simp [lqrCost, lqrState, riccatiSeq]
      | succ T ih =>
        intro x₀ u
        let u' : ℕ → Fin m → ℝ := fun t => u (t + 1)
        have hst : ∀ t, lqrState A B (A *ᵥ x₀ + B *ᵥ u 0) u' t = lqrState A B x₀ u (t + 1) := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => simp only [lqrState, u', iht]
        have hcost_split : lqrCost A B Q R P_f x₀ u (T + 1) =
            dotProduct x₀ (Q *ᵥ x₀) + dotProduct (u 0) (R *ᵥ u 0) +
              lqrCost A B Q R P_f (A *ᵥ x₀ + B *ᵥ u 0) u' T := by
          simp only [lqrCost, Finset.sum_range_succ', lqrState, hst]
          ring
        rw [hcost_split, ih (A *ᵥ x₀ + B *ᵥ u 0) u']
        have hPT := riccatiSeq_isPSD A B hQ hR hPf T
        have hcs := lqr_stage_complete_square A B Q hR hPT x₀ (u 0)
        rw [← add_assoc, hcs]
        rw [show riccatiSeq A B Q R P_f (T + 1) =
            riccatiStep A B Q R (riccatiSeq A B Q R P_f T) from rfl]
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_zero, lqrState, hst, u']
        have hidx : ∀ t ∈ Finset.range T, T - 1 - t = T - (t + 1) := fun t _ => by omega
        have hsum_eq : ∑ t ∈ Finset.range T,
              dotProduct (u (t + 1) + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
                lqrState A B x₀ u (t + 1))
                (lqrS B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
                  (u (t + 1) + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
                    lqrState A B x₀ u (t + 1))) =
            ∑ t ∈ Finset.range T,
              dotProduct (u (t + 1) + lqrGain A B R (riccatiSeq A B Q R P_f (T - (t + 1))) *ᵥ
                lqrState A B x₀ u (t + 1))
                (lqrS B R (riccatiSeq A B Q R P_f (T - (t + 1))) *ᵥ
                  (u (t + 1) + lqrGain A B R (riccatiSeq A B Q R P_f (T - (t + 1))) *ᵥ
                    lqrState A B x₀ u (t + 1))) :=
          Finset.sum_congr rfl fun t ht => by simp only [hidx t ht]
        linarith [hsum_eq]
    intro x₀ u
    have hnn_term : ∀ t ∈ Finset.range T,
        0 ≤ dotProduct (u t + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
            lqrState A B x₀ u t)
            (lqrS B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
              (u t + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
                lqrState A B x₀ u t)) := fun t _ =>
      (isPD_isPSD (lqrS_isPD B hR (riccatiSeq_isPSD A B hQ hR hPf _))).2 _
    have hsum_nn := Finset.sum_nonneg hnn_term
    refine ⟨htel T x₀ u, by linarith [htel T x₀ u], ?_⟩
    constructor
    · intro heq t ht
      have hsum0 : ∑ s ∈ Finset.range T,
          dotProduct (u s + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - s)) *ᵥ
            lqrState A B x₀ u s)
            (lqrS B R (riccatiSeq A B Q R P_f (T - 1 - s)) *ᵥ
              (u s + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - s)) *ᵥ
                lqrState A B x₀ u s)) = 0 := by linarith [htel T x₀ u]
      have ht0 := (Finset.sum_eq_zero_iff_of_nonneg hnn_term).mp hsum0 t (Finset.mem_range.mpr ht)
      have hzero := isPSD_eq_zero_of_quad_eq_zero
        (lqrS_isPD B hR (riccatiSeq_isPSD A B hQ hR hPf _)) ht0
      exact eq_neg_of_add_eq_zero_left hzero
    · intro hu
      rw [htel T x₀ u]
      have hsum0 : ∑ t ∈ Finset.range T,
          dotProduct (u t + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
            lqrState A B x₀ u t)
            (lqrS B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
              (u t + lqrGain A B R (riccatiSeq A B Q R P_f (T - 1 - t)) *ᵥ
                lqrState A B x₀ u t)) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          rw [hu t (Finset.mem_range.mp ht), neg_add_cancel]; simp
      linarith
  · -- (2) Monotone DARE convergence & infinite-horizon optimality
    intro P_bar hPbar hstep_bar
    let P : ℕ → Matrix (Fin n) (Fin n) ℝ := riccatiSeq A B Q R 0
    have hP_psd : ∀ k, IsPSD (P k) := riccatiSeq_isPSD A B hQ hR (isPSD_zero n)
    have hP_mono : ∀ k, LoewnerLe (P k) (P (k + 1)) := by
      intro k; induction k with
      | zero =>
        change IsPSD (riccatiStep A B Q R 0 - 0)
        rw [sub_zero]; exact riccatiStep_isPSD A B hQ hR (isPSD_zero n)
      | succ k ih =>
        exact loewnerLe_riccatiStep A B hQ hR (hP_psd k) (hP_psd (k + 1)) ih
    have hP_bdd : ∀ k, LoewnerLe (P k) P_bar := by
      intro k; induction k with
      | zero =>
        change IsPSD (P_bar - 0); rw [sub_zero]; exact hPbar
      | succ k ih =>
        exact loewnerLe_trans
          (loewnerLe_riccatiStep A B hQ hR (hP_psd k) hPbar ih) hstep_bar
    -- Build Pstar via monotone quadratic forms + polarization
    have hmono_q : ∀ v : Fin n → ℝ, Monotone (fun k => dotProduct v (P k *ᵥ v)) := fun v =>
      monotone_nat_of_le_succ fun k => loewnerLe_quad (hP_mono k) v
    have hbdd_q : ∀ v : Fin n → ℝ, BddAbove (Set.range (fun k => dotProduct v (P k *ᵥ v))) :=
      fun v => ⟨dotProduct v (P_bar *ᵥ v), by rintro _ ⟨k, rfl⟩; exact loewnerLe_quad (hP_bdd k) v⟩
    let qLim : (Fin n → ℝ) → ℝ := fun v => ⨆ k, dotProduct v (P k *ᵥ v)
    have htend_q : ∀ v : Fin n → ℝ,
        Tendsto (fun k => dotProduct v (P k *ᵥ v)) atTop (nhds (qLim v)) :=
      fun v => tendsto_atTop_ciSup (hmono_q v) (hbdd_q v)
    let Pstar : Matrix (Fin n) (Fin n) ℝ := fun i j =>
      (qLim (Pi.single i 1 + Pi.single j 1) - qLim (Pi.single i 1 - Pi.single j 1)) / 4
    have htend_entry : ∀ i j, Tendsto (fun k => P k i j) atTop (nhds (Pstar i j)) := by
      intro i j
      have hfun : (fun k => P k i j) = fun k =>
          (dotProduct (Pi.single i 1 + Pi.single j 1) (P k *ᵥ (Pi.single i 1 + Pi.single j 1)) -
           dotProduct (Pi.single i 1 - Pi.single j 1) (P k *ᵥ (Pi.single i 1 - Pi.single j 1))) / 4 := by
        ext k; exact entry_eq_polarization (hP_psd k).1 i j
      rw [hfun]
      exact ((htend_q _).sub (htend_q _)).div_const 4
    have htend : Tendsto P atTop (nhds Pstar) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => htend_entry i j
    have hPstar_symm : Pstar.IsSymm := by
      ext i j
      exact tendsto_nhds_unique (htend_entry j i)
        ((htend_entry i j).congr fun k => ((hP_psd k).1.apply i j).symm)
    have htend_quad_Pstar : ∀ v : Fin n → ℝ,
        Tendsto (fun k => dotProduct v (P k *ᵥ v)) atTop (nhds (dotProduct v (Pstar *ᵥ v))) := by
      intro v
      have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ => dotProduct v (M *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finset_sum _ fun i _ =>
          continuous_const.mul (continuous_finset_sum _ fun j _ =>
            ((continuous_apply j).comp (continuous_apply i)).mul continuous_const)
      exact (hcont.tendsto Pstar).comp htend
    have hPstar_psd : IsPSD Pstar :=
      ⟨hPstar_symm, fun v => ge_of_tendsto' (htend_quad_Pstar v) fun k => (hP_psd k).2 v⟩
    have hle_Pstar : ∀ k, LoewnerLe (P k) Pstar := fun k =>
      loewnerLe_of_quad (hP_psd k).1 hPstar_symm fun v => by
        have heq : qLim v = dotProduct v (Pstar *ᵥ v) :=
          tendsto_nhds_unique (htend_q v) (htend_quad_Pstar v)
        rw [← heq]; exact le_ciSup (hbdd_q v) k
    have hPstar_le : LoewnerLe Pstar P_bar :=
      loewnerLe_of_quad hPstar_symm hPbar.1 fun v =>
        le_of_tendsto' (htend_quad_Pstar v) fun k => loewnerLe_quad (hP_bdd k) v
    -- Continuity of riccatiStep at Pstar gives exact DARE fixed point
    have hSstar_det : (lqrS B R Pstar).det ≠ 0 :=
      (isPD_isUnit_det (lqrS_isPD B hR hPstar_psd)).ne_zero
    have hcont_step : ContinuousAt (riccatiStep A B Q R) Pstar := by
      have hmul_cont : ∀ {a b c : ℕ},
          Continuous (fun p : Matrix (Fin a) (Fin b) ℝ × Matrix (Fin b) (Fin c) ℝ => p.1 * p.2) := by
        intro a b c
        refine continuous_pi fun i => continuous_pi fun j => ?_
        simp only [Matrix.mul_apply]
        exact continuous_finset_sum _ fun k _ =>
          ((continuous_apply k).comp ((continuous_apply i).comp continuous_fst)).mul
            ((continuous_apply j).comp ((continuous_apply k).comp continuous_snd))
      have hcont_S : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => lqrS B R X) := by
        refine continuous_const.add ?_
        exact hmul_cont.comp ((hmul_cont.comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const)
      have hcont_invS : ContinuousAt (fun X => (lqrS B R X)⁻¹) Pstar :=
        (continuousAt_matrix_inv hSstar_det).comp hcont_S.continuousAt
      have h1 : ContinuousAt (fun X => Q + Aᵀ * X * A) Pstar :=
        (continuous_const.add (hmul_cont.comp
          ((hmul_cont.comp (continuous_const.prodMk continuous_id)).prodMk
            continuous_const))).continuousAt
      have h2 : ContinuousAt (fun X => Aᵀ * X * B) Pstar :=
        (hmul_cont.comp ((hmul_cont.comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const)).continuousAt
      have h3 : ContinuousAt (fun X => Bᵀ * X * A) Pstar :=
        (hmul_cont.comp ((hmul_cont.comp (continuous_const.prodMk continuous_id)).prodMk
          continuous_const)).continuousAt
      have h23 : ContinuousAt (fun X => (Aᵀ * X * B) * (lqrS B R X)⁻¹ * (Bᵀ * X * A)) Pstar :=
        hmul_cont.continuousAt.comp
          ((hmul_cont.continuousAt.comp (h2.prodMk hcont_invS)).prodMk h3)
      exact h1.sub h23
    have hdare : Pstar = riccatiStep A B Q R Pstar := by
      have ht1 : Tendsto (fun k => P (k + 1)) atTop (nhds Pstar) :=
        htend.comp (tendsto_add_atTop_nat 1)
      have ht2 : Tendsto (fun k => riccatiStep A B Q R (P k)) atTop
          (nhds (riccatiStep A B Q R Pstar)) :=
        hcont_step.tendsto.comp htend
      exact tendsto_nhds_unique ht1 ht2
    -- Unconditional infinite-horizon lower bound
    have hlb : ∀ (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (Bcost : ℝ),
        (∀ T, lqrCost A B Q R 0 x₀ u T ≤ Bcost) →
        dotProduct x₀ (Pstar *ᵥ x₀) ≤ Bcost := fun x₀ u Bcost hB => by
      refine le_of_tendsto' (htend_quad_Pstar x₀) fun T => ?_
      have hfin : dotProduct x₀ (P T *ᵥ x₀) ≤ lqrCost A B Q R 0 x₀ u T := by
        -- prove directly via induction on T using stage completing the square
        have aux : ∀ (k : ℕ) (z : Fin n → ℝ) (v : ℕ → Fin m → ℝ),
            dotProduct z (P k *ᵥ z) ≤ lqrCost A B Q R 0 z v k := by
          intro k; induction k with
          | zero => intro z v; simp [P, lqrCost, lqrState, riccatiSeq]
          | succ k ihk =>
            intro z v
            let v' : ℕ → Fin m → ℝ := fun t => v (t + 1)
            have hst : ∀ t, lqrState A B (A *ᵥ z + B *ᵥ v 0) v' t = lqrState A B z v (t + 1) := by
              intro t; induction t with
              | zero => rfl
              | succ t iht => simp only [lqrState, v', iht]
            have hsplit : lqrCost A B Q R 0 z v (k + 1) =
                dotProduct z (Q *ᵥ z) + dotProduct (v 0) (R *ᵥ v 0) +
                  lqrCost A B Q R 0 (A *ᵥ z + B *ᵥ v 0) v' k := by
              simp only [lqrCost, Finset.sum_range_succ', lqrState, hst]; ring
            have hcs := lqr_stage_complete_square A B Q hR (hP_psd k) z (v 0)
            have hnn := (isPD_isPSD (lqrS_isPD B hR (hP_psd k))).2
              (v 0 + lqrGain A B R (P k) *ᵥ z)
            have hPk1 : P (k + 1) = riccatiStep A B Q R (P k) := rfl
            rw [hPk1]
            linarith [ihk (A *ᵥ z + B *ᵥ v 0) v']
        exact aux T x₀ u
      exact hfin.trans (hB T)
    -- Closed-loop telescoping & asymptotic stability when Q is PD
    have hcl : ∀ x₀ : Fin n → ℝ,
        let Kstar := lqrGain A B R Pstar
        let Acl := A - B * Kstar
        (∀ T, ∑ t ∈ Finset.range T,
          (dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)) +
           dotProduct (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))) (R *ᵥ (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))))) =
          dotProduct x₀ (Pstar *ᵥ x₀) -
            dotProduct (Acl ^ T *ᵥ x₀) (Pstar *ᵥ (Acl ^ T *ᵥ x₀))) ∧
        (IsPD Q → Tendsto (fun t => Acl ^ t *ᵥ x₀) atTop (nhds 0)) := by
      intro x₀ Kstar Acl
      have hlyap : Q + Kstarᵀ * R * Kstar + Aclᵀ * Pstar * Acl = Pstar := by
        have := riccatiStep_joseph_eq A B Q hR hPstar_psd
        dsimp only at this
        rw [← hdare] at this
        exact this.symm
      have hstage : ∀ z : Fin n → ℝ,
          dotProduct z (Q *ᵥ z) + dotProduct (-(Kstar *ᵥ z)) (R *ᵥ (-(Kstar *ᵥ z))) =
          dotProduct z (Pstar *ᵥ z) - dotProduct (Acl *ᵥ z) (Pstar *ᵥ (Acl *ᵥ z)) := fun z => by
        have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => dotProduct z (M *ᵥ z)) hlyap
        dsimp only at h1
        rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
          ← quad_conj_eq Kstar R z, ← quad_conj_eq Acl Pstar z] at h1
        rw [Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
        linarith
      have htel_cl : ∀ T, ∑ t ∈ Finset.range T,
          (dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)) +
           dotProduct (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))) (R *ᵥ (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))))) =
          dotProduct x₀ (Pstar *ᵥ x₀) -
            dotProduct (Acl ^ T *ᵥ x₀) (Pstar *ᵥ (Acl ^ T *ᵥ x₀)) := by
        intro T; induction T with
        | zero => simp
        | succ T ihT =>
          rw [Finset.sum_range_succ, ihT, hstage (Acl ^ T *ᵥ x₀)]
          have hpow : Acl *ᵥ (Acl ^ T *ᵥ x₀) = Acl ^ (T + 1) *ᵥ x₀ := by
            rw [Matrix.mulVec_mulVec, ← pow_succ']
          rw [hpow]; ring
      refine ⟨htel_cl, fun hQpd => ?_⟩
      have hsumm : Summable (fun t => dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀))) :=
        summable_of_sum_range_le
          (c := dotProduct x₀ (Pstar *ᵥ x₀))
          (fun t => hQ.2 _)
          (fun T => by
            have h1 : ∑ t ∈ Finset.range T,
                  dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)) ≤
                ∑ t ∈ Finset.range T,
                  (dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)) +
                   dotProduct (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀)))
                     (R *ᵥ (-(Kstar *ᵥ (Acl ^ t *ᵥ x₀))))) :=
              Finset.sum_le_sum fun t _ => le_add_of_nonneg_right ((isPD_isPSD hR).2 _)
            calc ∑ t ∈ Finset.range T,
                  dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀))
                ≤ dotProduct x₀ (Pstar *ᵥ x₀) -
                    dotProduct (Acl ^ T *ᵥ x₀) (Pstar *ᵥ (Acl ^ T *ᵥ x₀)) := by
                  rwa [htel_cl T] at h1
              _ ≤ dotProduct x₀ (Pstar *ᵥ x₀) :=
                  sub_le_self _ (hPstar_psd.2 (Acl ^ T *ᵥ x₀)))
      have htend_q0 : Tendsto (fun t => dotProduct (Acl ^ t *ᵥ x₀) (Q *ᵥ (Acl ^ t *ᵥ x₀)))
          atTop (nhds 0) := hsumm.tendsto_atTop_zero
      -- On finite-dim unit sphere, continuous strictly positive xᵀ Q x attains λ_min > 0
      by_cases hn : n = 0
      · subst hn; exact tendsto_const_nhds.congr fun t => funext fun i => Fin.elim0 i
      · haveI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        let S : Set (Fin n → ℝ) := Metric.sphere 0 1
        have hSc : IsCompact S := isCompact_sphere 0 1
        have hSne : S.Nonempty := ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by
          simp [S, Pi.norm_single]⟩
        have hcontQ : Continuous (fun v : Fin n → ℝ => dotProduct v (Q *ᵥ v)) := by
          simp only [dotProduct, Matrix.mulVec]
          exact continuous_finset_sum _ fun i _ =>
            (continuous_apply i).mul (continuous_finset_sum _ fun j _ =>
              continuous_const.mul (continuous_apply j))
        obtain ⟨vmin, hvS, hvmin⟩ := hSc.exists_isMinOn hSne hcontQ.continuousOn
        have hv_ne : vmin ≠ 0 := fun h0 => by simp [S, h0] at hvS
        set lam := dotProduct vmin (Q *ᵥ vmin)
        have hlam_pos : 0 < lam := hQpd.2 vmin hv_ne
        have hcoerc : ∀ v : Fin n → ℝ, lam * ‖v‖ ^ 2 ≤ dotProduct v (Q *ᵥ v) := fun v => by
          by_cases hv : v = 0
          · simp [hv]
          · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have hu : (‖v‖⁻¹ • v) ∈ S := by
              simp [S, norm_smul, inv_mul_cancel₀ hn_pos.ne']
            have hle : lam ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * dotProduct v (Q *ᵥ v)) := by
              have h0 : lam ≤ dotProduct (‖v‖⁻¹ • v) (Q *ᵥ (‖v‖⁻¹ • v)) := hvmin hu
              rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
                smul_eq_mul] at h0
              exact h0
            have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
            have hsimp : ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * dotProduct v (Q *ᵥ v))) =
                dotProduct v (Q *ᵥ v) := by field_simp [hn_pos.ne']
            rw [hsimp] at hmul
            linarith
        have hnorm_sq : Tendsto (fun t => ‖Acl ^ t *ᵥ x₀‖ ^ 2) atTop (nhds 0) :=
          squeeze_zero (fun t => sq_nonneg _)
            (fun t => (le_div_iff₀ hlam_pos).mpr (by
              have hc := hcoerc (Acl ^ t *ᵥ x₀); linarith))
            (by simpa using htend_q0.div_const lam)
        have hnorm : Tendsto (fun t => ‖Acl ^ t *ᵥ x₀‖) atTop (nhds 0) := by
          have := hnorm_sq.sqrt
          simpa [Real.sqrt_sq (norm_nonneg _)] using this
        exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
    exact ⟨Pstar, htend, hPstar_psd, hle_Pstar, hPstar_le, hdare, hlb, hcl⟩

/-! ### Section 2: Exact Kalman–LQR Duality, Joseph Covariance & Information Filter -/

/-- Exact Joseph-form posterior covariance `(I - G C) Pcov (I - G C)ᵀ + G R_v Gᵀ`. -/
def josephCov {n p : ℕ} (Pcov : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (R_v : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - G * C) * Pcov * (1 - G * C)ᵀ + G * R_v * Gᵀ

/-- Innovation covariance `S_K = R_v + C Pcov Cᵀ`. -/
def kalmanS {n p : ℕ} (Pcov : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (R_v : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  R_v + C * Pcov * Cᵀ

/-- Optimal Kalman gain `L = Pcov Cᵀ (R_v + C Pcov Cᵀ)⁻¹`. -/
noncomputable def kalmanGain {n p : ℕ} (Pcov : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (R_v : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  Pcov * Cᵀ * (kalmanS Pcov C R_v)⁻¹

/-- One-step Kalman predict-update covariance map `Q_w + A Pcov_post Aᵀ`. -/
noncomputable def kalmanStep {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (Q_w : Matrix (Fin n) (Fin n) ℝ)
    (R_v : Matrix (Fin p) (Fin p) ℝ) (Pcov : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Q_w + A * josephCov Pcov C R_v (kalmanGain Pcov C R_v) * Aᵀ

/-- **Theorem 2 (`kalman_lqr_duality_and_joseph`)**:
1. Exact matrix completing-the-square Joseph identity: for ALL estimator gains `G`,
   `josephCov G = josephCov L + (G - L) S_K (G - L)ᵀ`, proving full Loewner-order MMSE optimality
   `josephCov L ⪯ josephCov G` with strict uniqueness `josephCov G = josephCov L ↔ G = L`!
2. Exact classic update `josephCov L = Pcov - Pcov Cᵀ (R_v + C Pcov Cᵀ)⁻¹ C Pcov` and exact **Information-Filter
   (Woodbury)** precision additivity `Pcov_post⁻¹ = Pcov⁻¹ + Cᵀ R_v⁻¹ C` whenever `Pcov` is PD.
3. Exact **Kalman–LQR transpose duality**: `kalmanStep A C Q_w R_v Pcov = riccatiStep Aᵀ Cᵀ Q_w R_v Pcov`
   and `(A * kalmanGain Pcov C R_v)ᵀ = lqrGain Aᵀ Cᵀ R_v Pcov`!
4. Exact 1D steady-state random-walk Kalman filter closed form `p* = (q + √(q² + 4 q r)) / 2`,
   gain `k* = p* / (p* + r) ∈ (0, 1)`, high-SNR `q/r → ∞ ⇒ k* → 1`, and low-SNR `q/r → 0⁺ ⇒ k* → 0`! -/
theorem kalman_lqr_duality_and_joseph :
    -- (1) Arbitrary-(n, p) Joseph optimality, classic reduction & Information-Filter Woodbury
    (∀ {n p : ℕ} (Pcov : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
       (R_v : Matrix (Fin p) (Fin p) ℝ), IsPSD Pcov → IsPD R_v →
       let L := kalmanGain Pcov C R_v
       let SK := kalmanS Pcov C R_v
       (∀ G : Matrix (Fin n) (Fin p) ℝ,
         josephCov Pcov C R_v G = josephCov Pcov C R_v L + (G - L) * SK * (G - L)ᵀ ∧
         LoewnerLe (josephCov Pcov C R_v L) (josephCov Pcov C R_v G) ∧
         (josephCov Pcov C R_v G = josephCov Pcov C R_v L ↔ G = L)) ∧
       josephCov Pcov C R_v L = Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov ∧
       (IsPD Pcov → IsPD (josephCov Pcov C R_v L) ∧
         (josephCov Pcov C R_v L)⁻¹ = Pcov⁻¹ + Cᵀ * R_v⁻¹ * C)) ∧
    -- (2) Exact Kalman–LQR transpose duality
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
       (Q_w : Matrix (Fin n) (Fin n) ℝ) (R_v : Matrix (Fin p) (Fin p) ℝ)
       (Pcov : Matrix (Fin n) (Fin n) ℝ), IsPSD Pcov → IsPD R_v →
       kalmanStep A C Q_w R_v Pcov = riccatiStep Aᵀ Cᵀ Q_w R_v Pcov ∧
       (A * kalmanGain Pcov C R_v)ᵀ = lqrGain Aᵀ Cᵀ R_v Pcov) ∧
    -- (3) 1D steady-state random-walk Kalman filter & SNR limits
    (∀ (q r : ℝ), 0 < q → 0 < r →
      let pStar := (q + Real.sqrt (q ^ 2 + 4 * q * r)) / 2
      let kStar := pStar / (pStar + r)
      0 < pStar ∧
      pStar = q + pStar * r / (r + pStar) ∧
      (∀ p : ℝ, 0 < p → p = q + p * r / (r + p) → p = pStar) ∧
      0 < kStar ∧ kStar < 1 ∧
      kStar = (q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r))) /
        (2 + q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r)))) ∧
    Tendsto (fun s : ℝ => (s + Real.sqrt (s ^ 2 + 4 * s)) / (2 + s + Real.sqrt (s ^ 2 + 4 * s)))
      atTop (nhds 1) ∧
    Tendsto (fun s : ℝ => (s + Real.sqrt (s ^ 2 + 4 * s)) / (2 + s + Real.sqrt (s ^ 2 + 4 * s)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Joseph form, uniqueness, classic formula, Woodbury
    intro n p Pcov C R_v hPcov hRv L SK
    have hSK : IsPD SK := isPD_add_isPSD hRv (isPSD_conj_right hPcov C)
    have huSK : IsUnit SK.det := isPD_isUnit_det hSK
    have hLSK : L * SK = Pcov * Cᵀ := by
      change (Pcov * Cᵀ * SK⁻¹) * SK = Pcov * Cᵀ
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huSK, Matrix.mul_one]
    have hSKLT : SK * Lᵀ = C * Pcov := by
      have := congrArg Matrix.transpose hLSK
      simpa [Matrix.transpose_mul, hSK.1.eq, hPcov.1.eq] using this
    have hopt : ∀ G : Matrix (Fin n) (Fin p) ℝ,
        josephCov Pcov C R_v G = josephCov Pcov C R_v L + (G - L) * SK * (G - L)ᵀ ∧
        LoewnerLe (josephCov Pcov C R_v L) (josephCov Pcov C R_v G) ∧
        (josephCov Pcov C R_v G = josephCov Pcov C R_v L ↔ G = L) := fun G => by
      have hsq : josephCov Pcov C R_v G = josephCov Pcov C R_v L + (G - L) * SK * (G - L)ᵀ := by
        have hG_exp : josephCov Pcov C R_v G = Pcov - G * (C * Pcov) - Pcov * (Cᵀ * Gᵀ) + G * (SK * Gᵀ) := by
          simp only [josephCov, SK, kalmanS, Matrix.transpose_sub, Matrix.transpose_mul,
            Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
        have hL_exp : josephCov Pcov C R_v L = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + L * (SK * Lᵀ) := by
          simp only [josephCov, SK, kalmanS, Matrix.transpose_sub, Matrix.transpose_mul,
            Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
        have h1 : G * (SK * Lᵀ) = G * (C * Pcov) := by rw [hSKLT]
        have h2 : L * (SK * Gᵀ) = Pcov * (Cᵀ * Gᵀ) := by rw [← Matrix.mul_assoc, hLSK, Matrix.mul_assoc]
        have h3 : L * (SK * Lᵀ) = Pcov * (Cᵀ * Lᵀ) := by rw [← Matrix.mul_assoc, hLSK, Matrix.mul_assoc]
        have h4 : L * (SK * Lᵀ) = L * (C * Pcov) := by rw [hSKLT]
        have hcross : (G - L) * SK * (G - L)ᵀ =
            G * (SK * Gᵀ) - G * (SK * Lᵀ) - L * (SK * Gᵀ) + L * (SK * Lᵀ) := by
          simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
        rw [hG_exp, hL_exp, hcross, h1, h2]
        calc Pcov - G * (C * Pcov) - Pcov * (Cᵀ * Gᵀ) + G * (SK * Gᵀ)
            = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + Pcov * (Cᵀ * Lᵀ) +
                (G * (SK * Gᵀ) - G * (C * Pcov) - Pcov * (Cᵀ * Gᵀ) + L * (C * Pcov)) := by abel
          _ = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + L * (SK * Lᵀ) +
                (G * (SK * Gᵀ) - G * (C * Pcov) - Pcov * (Cᵀ * Gᵀ) + L * (SK * Lᵀ)) := by rw [← h3, ← h4]
      have hpsd_diff : IsPSD ((G - L) * SK * (G - L)ᵀ) :=
        isPSD_conj_right (isPD_isPSD hSK) (G - L)
      have hle : LoewnerLe (josephCov Pcov C R_v L) (josephCov Pcov C R_v G) := by
        rw [LoewnerLe, hsq, add_sub_cancel_left]; exact hpsd_diff
      refine ⟨hsq, hle, ?_⟩
      constructor
      · intro heq
        have h0 : (G - L) * SK * (G - L)ᵀ = 0 := by
          have := congrArg (· - josephCov Pcov C R_v L) hsq
          simp only [heq, sub_self, add_sub_cancel_left] at this
          exact this.symm
        ext i j
        have hv0 : (G - L)ᵀ *ᵥ Pi.single i 1 = 0 := by
          refine isPSD_eq_zero_of_quad_eq_zero hSK ?_
          have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
            dotProduct (Pi.single i 1) (M *ᵥ Pi.single i 1)) h0
          dsimp only at this
          rw [Matrix.zero_mulVec, dotProduct_zero, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, dotProduct_mulVec_eq] at this
          exact this
        have hent : ((G - L)ᵀ *ᵥ Pi.single i 1) j = 0 := congrFun hv0 j
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, sub_eq_zero] at hent
        exact hent
      · rintro rfl; rfl
    have hclassic : josephCov Pcov C R_v L = Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov := by
      have hLT : Lᵀ = SK⁻¹ * (C * Pcov) := by
        change (Pcov * Cᵀ * SK⁻¹)ᵀ = SK⁻¹ * (C * Pcov)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSymm_inv hSK.1).eq, hPcov.1.eq]
      have hLSK_LT : L * (SK * Lᵀ) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        rw [← Matrix.mul_assoc, hLSK, hLT]; simp only [Matrix.mul_assoc]
      have h1 : L * (C * Pcov) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        change (Pcov * Cᵀ * SK⁻¹) * (C * Pcov) = _; simp only [Matrix.mul_assoc]
      have h2 : Pcov * (Cᵀ * Lᵀ) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        rw [hLT]
      have hL : L * (R_v * Lᵀ) + L * (C * (Pcov * (Cᵀ * Lᵀ))) = L * (SK * Lᵀ) := by
        simp only [SK, kalmanS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      simp only [josephCov, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      calc Pcov - L * (C * Pcov) - (Pcov * (Cᵀ * Lᵀ) - L * (C * (Pcov * (Cᵀ * Lᵀ)))) + L * (R_v * Lᵀ)
          = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + (L * (R_v * Lᵀ) + L * (C * (Pcov * (Cᵀ * Lᵀ)))) := by abel
        _ = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + L * (SK * Lᵀ) := by rw [hL]
        _ = Pcov - Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by rw [h1, h2, hLSK_LT]; abel
    have hwood : IsPD Pcov → IsPD (josephCov Pcov C R_v L) ∧
        (josephCov Pcov C R_v L)⁻¹ = Pcov⁻¹ + Cᵀ * R_v⁻¹ * C := fun hPcovpd => by
      have huPcov := isPD_isUnit_det hPcovpd
      have huRv := isPD_isUnit_det hRv
      have hprod : (Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov) * (Pcov⁻¹ + Cᵀ * R_v⁻¹ * C) = 1 := by
        have hstep : SK⁻¹ * C * Pcov * Cᵀ * R_v⁻¹ = R_v⁻¹ - SK⁻¹ := by
          have hCSCT : C * Pcov * Cᵀ = SK - R_v := by simp [SK, kalmanS]
          calc SK⁻¹ * C * Pcov * Cᵀ * R_v⁻¹
              = SK⁻¹ * (C * Pcov * Cᵀ) * R_v⁻¹ := by simp only [Matrix.mul_assoc]
            _ = SK⁻¹ * (SK - R_v) * R_v⁻¹ := by rw [hCSCT]
            _ = (SK⁻¹ * SK - SK⁻¹ * R_v) * R_v⁻¹ := by rw [Matrix.mul_sub]
            _ = (1 - SK⁻¹ * R_v) * R_v⁻¹ := by rw [Matrix.nonsing_inv_mul _ huSK]
            _ = R_v⁻¹ - SK⁻¹ * (R_v * R_v⁻¹) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
            _ = R_v⁻¹ - SK⁻¹ := by rw [Matrix.mul_nonsing_inv _ huRv, Matrix.mul_one]
        calc (Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov) * (Pcov⁻¹ + Cᵀ * R_v⁻¹ * C)
            = Pcov * Pcov⁻¹ + Pcov * Cᵀ * R_v⁻¹ * C - Pcov * Cᵀ * SK⁻¹ * C * (Pcov * Pcov⁻¹) -
                Pcov * Cᵀ * (SK⁻¹ * C * Pcov * Cᵀ * R_v⁻¹) * C := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc]
              abel
          _ = 1 + Pcov * Cᵀ * R_v⁻¹ * C - Pcov * Cᵀ * SK⁻¹ * C -
                Pcov * Cᵀ * (R_v⁻¹ - SK⁻¹) * C := by
              rw [Matrix.mul_nonsing_inv _ huPcov, Matrix.mul_one, hstep]
          _ = 1 := by
              simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
              abel
      have hpost_eq : josephCov Pcov C R_v L = Pcov - Pcov * Cᵀ * SK⁻¹ * C * Pcov := hclassic
      have hinv_eq : (josephCov Pcov C R_v L)⁻¹ = Pcov⁻¹ + Cᵀ * R_v⁻¹ * C := by
        rw [hpost_eq]
        exact Matrix.inv_eq_right_inv hprod
      have hprec_pd : IsPD (Pcov⁻¹ + Cᵀ * R_v⁻¹ * C) :=
        isPD_add_isPSD (isPD_inv hPcovpd) (isPSD_conj (isPD_isPSD (isPD_inv hRv)) C)
      have hpost_pd : IsPD (josephCov Pcov C R_v L) := by
        have h1 := isPD_inv hprec_pd
        rw [← hinv_eq] at h1
        have hdet_ne : IsUnit (josephCov Pcov C R_v L).det := by
          rw [hpost_eq]
          exact isUnit_iff_exists_inv.mpr ⟨(Pcov⁻¹ + Cᵀ * R_v⁻¹ * C).det, by
            rw [← Matrix.det_mul, hprod, Matrix.det_one]⟩
        have hinv_inv : (josephCov Pcov C R_v L)⁻¹⁻¹ = josephCov Pcov C R_v L :=
          Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul _ hdet_ne)
        rwa [hinv_inv] at h1
      exact ⟨hpost_pd, hinv_eq⟩
    exact ⟨hopt, hclassic, hwood⟩
  · -- (2) Exact Kalman–LQR transpose duality
    intro n p A C Q_w R_v Pcov hPcov hRv
    have hSK : IsPD (kalmanS Pcov C R_v) := isPD_add_isPSD hRv (isPSD_conj_right hPcov C)
    have huSK : IsUnit (kalmanS Pcov C R_v).det := isPD_isUnit_det hSK
    have hSeq : kalmanS Pcov C R_v = lqrS Cᵀ R_v Pcov := by
      simp [kalmanS, lqrS]
    have hclassic : josephCov Pcov C R_v (kalmanGain Pcov C R_v) =
        Pcov - Pcov * Cᵀ * (kalmanS Pcov C R_v)⁻¹ * C * Pcov := by
      set L := kalmanGain Pcov C R_v
      set SK := kalmanS Pcov C R_v
      have hLSK : L * SK = Pcov * Cᵀ := by
        change (Pcov * Cᵀ * SK⁻¹) * SK = Pcov * Cᵀ
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ huSK, Matrix.mul_one]
      have hLT : Lᵀ = SK⁻¹ * (C * Pcov) := by
        change (Pcov * Cᵀ * SK⁻¹)ᵀ = SK⁻¹ * (C * Pcov)
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          (isSymm_inv hSK.1).eq, hPcov.1.eq]
      have hLSK_LT : L * (SK * Lᵀ) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        rw [← Matrix.mul_assoc, hLSK, hLT]; simp only [Matrix.mul_assoc]
      have h1 : L * (C * Pcov) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        change (Pcov * Cᵀ * SK⁻¹) * (C * Pcov) = _; simp only [Matrix.mul_assoc]
      have h2 : Pcov * (Cᵀ * Lᵀ) = Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by
        rw [hLT]
      have hL : L * (R_v * Lᵀ) + L * (C * (Pcov * (Cᵀ * Lᵀ))) = L * (SK * Lᵀ) := by
        simp only [SK, kalmanS, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      simp only [josephCov, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
      calc Pcov - L * (C * Pcov) - (Pcov * (Cᵀ * Lᵀ) - L * (C * (Pcov * (Cᵀ * Lᵀ)))) + L * (R_v * Lᵀ)
          = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + (L * (R_v * Lᵀ) + L * (C * (Pcov * (Cᵀ * Lᵀ)))) := by abel
        _ = Pcov - L * (C * Pcov) - Pcov * (Cᵀ * Lᵀ) + L * (SK * Lᵀ) := by rw [hL]
        _ = Pcov - Pcov * (Cᵀ * (SK⁻¹ * (C * Pcov))) := by rw [h1, h2, hLSK_LT]; abel
    constructor
    · simp only [kalmanStep, hclassic, riccatiStep, ← hSeq, Matrix.transpose_transpose,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    · simp only [kalmanGain, lqrGain, ← hSeq, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_inv hSK.1).eq, hPcov.1.eq, Matrix.mul_assoc]
  · -- (3) 1D steady-state random-walk Kalman filter
    intro q r hq hr pStar kStar
    have hd_pos : 0 < q ^ 2 + 4 * q * r := by positivity
    have hs_pos : 0 < Real.sqrt (q ^ 2 + 4 * q * r) := Real.sqrt_pos.mpr hd_pos
    have hs_sq : Real.sqrt (q ^ 2 + 4 * q * r) ^ 2 = q ^ 2 + 4 * q * r := Real.sq_sqrt hd_pos.le
    have hp_pos : 0 < pStar := by dsimp only [pStar]; linarith
    have hquad : pStar ^ 2 - q * pStar - q * r = 0 := by
      dsimp only [pStar]; linear_combination (1 / 4 : ℝ) * hs_sq
    have hfp : pStar = q + pStar * r / (r + pStar) := by
      have hden : r + pStar ≠ 0 := by linarith
      field_simp [hden]; linarith
    have huniq : ∀ p : ℝ, 0 < p → p = q + p * r / (r + p) → p = pStar := fun p hp hpeq => by
      have hden : r + p ≠ 0 := by linarith
      have hq2 : p ^ 2 - q * p - q * r = 0 := by field_simp [hden] at hpeq; linarith
      have hfac : (p - pStar) * (p - (q - Real.sqrt (q ^ 2 + 4 * q * r)) / 2) = 0 := by
        dsimp only [pStar]; linear_combination hq2 - (1 / 4 : ℝ) * hs_sq
      have hs_gt : q < Real.sqrt (q ^ 2 + 4 * q * r) := by nlinarith
      have hneg : p - (q - Real.sqrt (q ^ 2 + 4 * q * r)) / 2 > 0 := by linarith
      linarith [(mul_eq_zero.mp hfac).resolve_right hneg.ne']
    have hk_eq : kStar = (q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r))) /
        (2 + q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r))) := by
      have hsqrt_scale : Real.sqrt (q ^ 2 + 4 * q * r) =
          r * Real.sqrt ((q / r) ^ 2 + 4 * (q / r)) := by
        rw [show q ^ 2 + 4 * q * r = r ^ 2 * ((q / r) ^ 2 + 4 * (q / r)) by
          field_simp [hr.ne'], Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      dsimp only [kStar, pStar]
      rw [hsqrt_scale]
      have hd1 : (q + r * Real.sqrt ((q / r) ^ 2 + 4 * (q / r))) / 2 + r ≠ 0 := by
        have := Real.sqrt_nonneg ((q / r) ^ 2 + 4 * (q / r)); linarith
      have hd2 : 2 + q / r + Real.sqrt ((q / r) ^ 2 + 4 * (q / r)) ≠ 0 := by
        have := Real.sqrt_nonneg ((q / r) ^ 2 + 4 * (q / r)); positivity
      field_simp [hr.ne', hd1, hd2]
      ring
    exact ⟨hp_pos, hfp, huniq, div_pos hp_pos (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), hk_eq⟩
  · -- (4) High-SNR limit s = q/r → ∞ ⇒ k* → 1
    have hdiv : Tendsto (fun s : ℝ => 2 / (2 + s + Real.sqrt (s ^ 2 + 4 * s))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop <|
        Filter.tendsto_atTop_mono (fun s => by dsimp only [id]; linarith [Real.sqrt_nonneg (s ^ 2 + 4 * s)])
          (tendsto_atTop_add_const_left atTop 2 tendsto_id)
    have h1 : Tendsto (fun s : ℝ => 1 - 2 / (2 + s + Real.sqrt (s ^ 2 + 4 * s)))
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    refine h1.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    have hd : 2 + s + Real.sqrt (s ^ 2 + 4 * s) ≠ 0 := by
      have := Real.sqrt_nonneg (s ^ 2 + 4 * s); linarith
    field_simp [hd]; ring
  · -- (5) Low-SNR limit s = q/r → 0⁺ ⇒ k* → 0
    have hnum : Tendsto (fun s : ℝ => s + Real.sqrt (s ^ 2 + 4 * s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun s : ℝ => s + Real.sqrt (s ^ 2 + 4 * s)) :=
        continuous_id.add (Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id)))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun s : ℝ => 2 + s + Real.sqrt (s ^ 2 + 4 * s))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hc : Continuous (fun s : ℝ => 2 + s + Real.sqrt (s ^ 2 + 4 * s)) :=
        (continuous_const.add continuous_id).add
          (Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id)))
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hnum.div hden (by norm_num)

/-! ### Section 3: Continuous-Time CARE, Pontryagin Symplectic `sp(2n)` Matrix & `H_∞` Game Riccati -/

/-- Continuous-time `2n × 2n` LQR Pontryagin Hamiltonian matrix `[A, -B R⁻¹ Bᵀ; -Q, -Aᵀ]`. -/
noncomputable def lqrHam {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks A (-(B * R⁻¹ * Bᵀ)) (-Q) (-Aᵀ)

/-- Exact derivative of a symmetric quadratic form `s ↦ x(s)ᵀ P x(s)`. -/
lemma hasDerivAt_quad_symm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun s => x s i) (x' i) t) :
    HasDerivAt (fun s => dotProduct (x s) (P *ᵥ x s)) (2 * dotProduct (x t) (P *ᵥ x')) t := by
  have hfun : (fun s => dotProduct (x s) (P *ᵥ x s)) =
      fun s => ∑ i : Fin n, ∑ j : Fin n, P i j * (x s i * x s j) := by
    ext s; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hfun]
  have hd : HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, P i j * (x s i * x s j))
      (∑ i : Fin n, ∑ j : Fin n, P i j * (x' i * x t j + x t i * x' j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hx i).mul (hx j)).const_mul (P i j)
  refine hd.congr_deriv ?_
  have hsplit : ∑ i : Fin n, ∑ j : Fin n, P i j * (x' i * x t j + x t i * x' j) =
      (∑ i : Fin n, ∑ j : Fin n, P i j * (x' i * x t j)) +
      (∑ i : Fin n, ∑ j : Fin n, P i j * (x t i * x' j)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, P i j * (x' i * x t j)) =
      ∑ i : Fin n, ∑ j : Fin n, P i j * (x t i * x' j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hP.apply i j]; ring
  rw [hsplit, hswap, ← two_mul]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Theorem 3 (`continuous_care_pontryagin_and_hinfty`)**:
1. Direct bridge to `A50.sympJ n`: `H_LQR ∈ sp(2n)` (`Hᵀ J + J H = 0`), exact Hamiltonian
   eigenvalue symmetry `det(λI - H) = det(-λI - H)`, and exact CARE graph-subspace invariance
   `H_LQR [I; P] = [I; P] A_cl` (`A_cl = A - B R⁻¹ Bᵀ P`).
2. Continuous-time LQR exact integral completing-the-square identity & global optimality of
   `u* = -R⁻¹ Bᵀ P x`.
3. Zero-sum differential game / `H_∞` robust control GARE exact saddle-point identity
   `xᵀ Q x + uᵀ R u - γ² ‖w‖₂² + d/dt(xᵀ P x) = (u + K x)ᵀ R (u + K x) - γ² ‖w - w*‖₂²`,
   guaranteed `L₂`-gain attenuation under `u*` (equality iff `w = w* = γ⁻² Dᵀ P x`), and exact
   1D `H_∞` breakdown phase transition at `γ_c = 1`! -/
theorem continuous_care_pontryagin_and_hinfty :
    -- (1) Symplectic Lie algebra sp(2n), eigenvalue symmetry & CARE graph invariance
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
       Q.IsSymm → R.IsSymm →
       let H := lqrHam A B Q R
       Hᵀ * sympJ n + sympJ n * H = 0 ∧
       (∀ lam : ℝ, (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det =
         ((-lam) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det) ∧
       (∀ P : Matrix (Fin n) (Fin n) ℝ,
         Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ) * P + Q = 0 →
         H * (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 P 0 :
           Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
           Matrix.fromBlocks (A - B * R⁻¹ * Bᵀ * P) 0 (P * (A - B * R⁻¹ * Bᵀ * P)) 0)) ∧
    -- (2) Continuous-time LQR exact completing-the-square integral & global optimality
    (∀ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (Q P : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
       Q.IsSymm → IsPD R → P.IsSymm →
       Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ) * P + Q = 0 →
       let K := R⁻¹ * Bᵀ * P
       ∀ (T : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
         0 ≤ T →
         (∀ t ∈ Set.uIcc 0 T, ∀ i, HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ u t) i) t) →
         IntervalIntegrable (fun t => dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))
           MeasureTheory.volume 0 T →
         IntervalIntegrable (fun t => dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)))
           MeasureTheory.volume 0 T →
         (∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) =
           dotProduct (x 0) (P *ᵥ x 0) - dotProduct (x T) (P *ᵥ x T) +
           ∫ t in (0 : ℝ)..T, dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) ∧
         dotProduct (x 0) (P *ᵥ x 0) - dotProduct (x T) (P *ᵥ x T) ≤
           ∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) ∧
    -- (3) Zero-sum H_∞ differential game GARE saddle-point & L₂-gain attenuation
    (∀ {n m q : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
       (D : Matrix (Fin n) (Fin q) ℝ) (Q P : Matrix (Fin n) (Fin n) ℝ)
       (R : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ),
       0 < γ → IsPD R → P.IsSymm →
       Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ - (γ ^ 2)⁻¹ • (D * Dᵀ)) * P + Q = 0 →
       let K := R⁻¹ * Bᵀ * P
       let Kw := (γ ^ 2)⁻¹ • (Dᵀ * P)
       ∀ (T : ℝ) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) (w : ℝ → Fin q → ℝ),
         0 ≤ T →
         (∀ t ∈ Set.uIcc 0 T, ∀ i,
           HasDerivAt (fun s => x s i) ((A *ᵥ x t + B *ᵥ u t + D *ᵥ w t) i) t) →
         (∀ t ∈ Set.uIcc 0 T,
           dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t) - γ ^ 2 * dotProduct (w t) (w t) +
             2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ u t + D *ᵥ w t)) =
           dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) -
             γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t)) ∧
         (∀ (hu : ∀ t ∈ Set.uIcc 0 T, u t = -(K *ᵥ x t)),
           IntervalIntegrable (fun t => dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))
             MeasureTheory.volume 0 T →
           IntervalIntegrable (fun t => dotProduct (w t) (w t)) MeasureTheory.volume 0 T →
           IntervalIntegrable (fun t => dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t))
             MeasureTheory.volume 0 T →
           (∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) +
             dotProduct (x T) (P *ᵥ x T) ≤
             dotProduct (x 0) (P *ᵥ x 0) + γ ^ 2 * ∫ t in (0 : ℝ)..T, dotProduct (w t) (w t))) ∧
    -- (4) Exact 1D H_∞ breakdown phase transition at γ_c = 1
    (∀ γ : ℝ, 0 < γ →
      ((∃ p : ℝ, 0 < p ∧ -p ^ 2 * (1 - (γ ^ 2)⁻¹) + 1 = 0) ↔ 1 < γ) ∧
      (1 < γ → ∀ p : ℝ, 0 < p → -p ^ 2 * (1 - (γ ^ 2)⁻¹) + 1 = 0 →
        p = 1 / Real.sqrt (1 - (γ ^ 2)⁻¹))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) sp(2n), eigenvalue symmetry & CARE graph invariance
    intro n m A B Q R hQ hR H
    have hBRB_symm : (B * R⁻¹ * Bᵀ).IsSymm := by
      change (B * R⁻¹ * Bᵀ)ᵀ = B * R⁻¹ * Bᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        (isSymm_inv hR).eq, Matrix.mul_assoc]
    have hsp : Hᵀ * sympJ n + sympJ n * H = 0 := by
      have hHT : Hᵀ = Matrix.fromBlocks Aᵀ (-Q) (-(B * R⁻¹ * Bᵀ)) (-A) := by
        simp only [H, lqrHam, Matrix.fromBlocks_transpose, Matrix.transpose_neg,
          Matrix.transpose_transpose, hQ.eq, hBRB_symm.eq]
      rw [hHT, sympJ]
      dsimp only [H, lqrHam]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      ext i j; cases i <;> cases j <;> simp
    have hsym_det : ∀ lam : ℝ, (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det =
        ((-lam) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H).det := fun lam => by
      have hJmul : sympJ n * (-sympJ n) = 1 := by
        rw [Matrix.mul_neg, sympJ_mul_self, neg_neg]
      have hJH : sympJ n * H = -Hᵀ * sympJ n := by
        rw [Matrix.neg_mul]
        exact eq_neg_of_add_eq_zero_right hsp
      have hconj : sympJ n * (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - H) *
          (-sympJ n) = (lam • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) + H)ᵀ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hJmul, hJH, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.mul_assoc, sympJ_mul_self, Matrix.mul_neg, Matrix.mul_one, sub_neg_eq_add]
        simp [Matrix.transpose_add, Matrix.transpose_smul]
      have hJdet : (sympJ n).det = 1 := sympJ_det n
      have hcard_even : (-1 : ℝ) ^ Fintype.card (Fin n ⊕ Fin n) = 1 := by
        have hc : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
        rw [hc, pow_mul]; norm_num
      have hnegJdet : (-sympJ n).det = 1 := by
        rw [Matrix.det_neg, hcard_even, hJdet, one_mul]
      calc (lam • 1 - H).det
          = (sympJ n).det * (lam • 1 - H).det * (-sympJ n).det := by rw [hJdet, hnegJdet]; ring
        _ = (sympJ n * (lam • 1 - H) * (-sympJ n)).det := by rw [← Matrix.det_mul, ← Matrix.det_mul]
        _ = (lam • 1 + H)ᵀ.det := by rw [hconj]
        _ = (lam • 1 + H).det := Matrix.det_transpose _
        _ = (-((-lam) • 1 - H)).det := by congr 1; ext i j; simp [neg_smul]; ring
        _ = (-1 : ℝ) ^ Fintype.card (Fin n ⊕ Fin n) * ((-lam) • 1 - H).det := Matrix.det_neg _
        _ = ((-lam) • 1 - H).det := by rw [hcard_even, one_mul]
    have hinv : ∀ P : Matrix (Fin n) (Fin n) ℝ,
        Aᵀ * P + P * A - P * (B * R⁻¹ * Bᵀ) * P + Q = 0 →
        H * (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 P 0 :
          Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
          Matrix.fromBlocks (A - B * R⁻¹ * Bᵀ * P) 0 (P * (A - B * R⁻¹ * Bᵀ * P)) 0 :=
      fun P hcare => by
      set Acl := A - B * R⁻¹ * Bᵀ * P
      have hbl : -Q - Aᵀ * P = P * Acl := by
        have h0 : Aᵀ * P + P * A - P * (B * (R⁻¹ * (Bᵀ * P))) + Q = 0 := by
          simpa [Matrix.mul_assoc] using hcare
        have h1 : P * A - P * (B * (R⁻¹ * (Bᵀ * P))) = -(Aᵀ * P + Q) :=
          eq_neg_of_add_eq_zero_left (by rw [← h0]; abel)
        simp only [Acl, Matrix.mul_sub, Matrix.mul_assoc, h1]; abel
      dsimp only [H, lqrHam]
      rw [Matrix.fromBlocks_multiply]
      have h21 : -Q * 1 + -Aᵀ * P = P * Acl := by
        simpa [sub_eq_add_neg, Matrix.neg_mul] using hbl
      ext i j; cases i <;> cases j <;>
        simp [Acl, sub_eq_add_neg, Matrix.mul_one, Matrix.mul_assoc, h21]
    exact ⟨hsp, hsym_det, hinv⟩
  · -- (2) Continuous-time LQR integral completing the square
    intro n m A B Q P R _hQ hR hP hcare K T x u hT hxd hix hiu
    have huR := isPD_isUnit_det hR
    have hRK : R * K = Bᵀ * P := by
      simp only [K, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huR, Matrix.one_mul]
    have hKT_BP : Kᵀ * (Bᵀ * P) = P * (B * R⁻¹ * Bᵀ) * P := by
      simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
        (isSymm_inv hR.1).eq, Matrix.mul_assoc]
    have hpt : ∀ t ∈ Set.uIcc 0 T,
        dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t) +
          2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ u t)) =
        dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) := fun t _ => by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => dotProduct (x t) (M *ᵥ x t)) hcare
      dsimp only at h0
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_zero, Matrix.zero_mulVec] at h0
      have hATPx : dotProduct (x t) ((Aᵀ * P) *ᵥ x t) = dotProduct (x t) (P *ᵥ (A *ᵥ x t)) := by
        rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct_eq, symm_quad_comm hP]
      have hPAx : dotProduct (x t) ((P * A) *ᵥ x t) = dotProduct (x t) (P *ᵥ (A *ᵥ x t)) := by
        rw [Matrix.mulVec_mulVec]
      have hBPu : dotProduct (x t) (P *ᵥ (B *ᵥ u t)) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [symm_quad_comm hP, mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      have hKx_term : dotProduct (K *ᵥ x t) (R *ᵥ (K *ᵥ x t)) =
          dotProduct (x t) ((P * (B * R⁻¹ * Bᵀ) * P) *ᵥ x t) := by
        rw [Matrix.mulVec_mulVec, hRK, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, hKT_BP]
      have huKx : dotProduct (u t) (R *ᵥ (K *ᵥ x t)) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [Matrix.mulVec_mulVec, hRK]
      have hKxu : dotProduct (K *ᵥ x t) (R *ᵥ u t) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [symm_quad_comm hR.1, huKx]
      rw [Matrix.mulVec_add, dotProduct_add, hBPu]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, huKx, hKxu, hKx_term]
      linarith
    have hftc : (∫ t in (0 : ℝ)..T,
        (dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) -
          (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t)))) =
        dotProduct (x T) (P *ᵥ x T) - dotProduct (x 0) (P *ᵥ x 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => (hasDerivAt_quad_symm hP (hxd t ht)).congr_deriv (by linarith [hpt t ht]))
        (hiu.sub hix)
    rw [intervalIntegral.integral_sub hiu hix] at hftc
    have heq : (∫ t in (0 : ℝ)..T, (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t))) =
        dotProduct (x 0) (P *ᵥ x 0) - dotProduct (x T) (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T, dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) := by linarith
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) :=
      intervalIntegral.integral_nonneg hT fun t _ => (isPD_isPSD hR).2 _
    exact ⟨heq, by linarith⟩
  · -- (3) Zero-sum H_∞ differential game GARE saddle-point & L₂-gain attenuation
    intro n m q A B D Q P R γ hγ hR hP hgare K Kw T x u w hT hxd
    have huR := isPD_isUnit_det hR
    have hRK : R * K = Bᵀ * P := by
      simp only [K, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huR, Matrix.one_mul]
    have hKT_BP : Kᵀ * (Bᵀ * P) = P * (B * R⁻¹ * Bᵀ) * P := by
      simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq,
        (isSymm_inv hR.1).eq, Matrix.mul_assoc]
    have hpt : ∀ t ∈ Set.uIcc 0 T,
        dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t) -
          γ ^ 2 * dotProduct (w t) (w t) +
          2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ u t + D *ᵥ w t)) =
        dotProduct (u t + K *ᵥ x t) (R *ᵥ (u t + K *ᵥ x t)) -
          γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t) := fun t _ => by
      have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => dotProduct (x t) (M *ᵥ x t)) hgare
      simp only [Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
        dotProduct_zero, Matrix.zero_mulVec, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h0
      have hATPx : dotProduct (x t) ((Aᵀ * P) *ᵥ x t) = dotProduct (x t) (P *ᵥ (A *ᵥ x t)) := by
        rw [← Matrix.mulVec_mulVec, ← mulVec_dotProduct_eq, symm_quad_comm hP]
      have hPAx : dotProduct (x t) ((P * A) *ᵥ x t) = dotProduct (x t) (P *ᵥ (A *ᵥ x t)) := by
        rw [Matrix.mulVec_mulVec]
      have hBPu : dotProduct (x t) (P *ᵥ (B *ᵥ u t)) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [symm_quad_comm hP, mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      have hDPw : dotProduct (x t) (P *ᵥ (D *ᵥ w t)) = dotProduct (w t) ((Dᵀ * P) *ᵥ x t) := by
        rw [symm_quad_comm hP, mulVec_dotProduct_eq, Matrix.mulVec_mulVec]
      have hKx_term : dotProduct (K *ᵥ x t) (R *ᵥ (K *ᵥ x t)) =
          dotProduct (x t) ((P * (B * R⁻¹ * Bᵀ) * P) *ᵥ x t) := by
        rw [Matrix.mulVec_mulVec, hRK, mulVec_dotProduct_eq, Matrix.mulVec_mulVec, hKT_BP]
      have huKx : dotProduct (u t) (R *ᵥ (K *ᵥ x t)) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [Matrix.mulVec_mulVec, hRK]
      have hKxu : dotProduct (K *ᵥ x t) (R *ᵥ u t) = dotProduct (u t) ((Bᵀ * P) *ᵥ x t) := by
        rw [symm_quad_comm hR.1, huKx]
      have hγ2_ne : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ.ne'
      have hKw_sq : γ ^ 2 * dotProduct (Kw *ᵥ x t) (Kw *ᵥ x t) =
          (γ ^ 2)⁻¹ * dotProduct (x t) ((P * (D * Dᵀ) * P) *ᵥ x t) := by
        simp only [Kw, Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hDP : dotProduct ((Dᵀ * P) *ᵥ x t) ((Dᵀ * P) *ᵥ x t) =
            dotProduct (x t) ((P * (D * Dᵀ) * P) *ᵥ x t) := by
          calc dotProduct ((Dᵀ * P) *ᵥ x t) ((Dᵀ * P) *ᵥ x t)
              = dotProduct ((Dᵀ * P) *ᵥ x t) ((1 : Matrix (Fin q) (Fin q) ℝ) *ᵥ ((Dᵀ * P) *ᵥ x t)) := by
                  rw [Matrix.one_mulVec]
            _ = dotProduct (x t) (((Dᵀ * P)ᵀ * 1 * (Dᵀ * P)) *ᵥ x t) :=
                  quad_conj_eq (Dᵀ * P) 1 (x t)
            _ = dotProduct (x t) ((P * (D * Dᵀ) * P) *ᵥ x t) := by
                  simp [Matrix.transpose_mul, Matrix.transpose_transpose, hP.eq, Matrix.mul_assoc]
        rw [hDP]; field_simp [hγ2_ne]
      have hwKw : γ ^ 2 * dotProduct (w t) (Kw *ᵥ x t) = dotProduct (w t) ((Dᵀ * P) *ᵥ x t) := by
        simp only [Kw, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        field_simp [hγ2_ne]
      have hKww : dotProduct (Kw *ᵥ x t) (w t) = dotProduct (w t) (Kw *ᵥ x t) := dotProduct_comm _ _
      rw [Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add, hBPu, hDPw]
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, huKx, hKxu, hKx_term]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hKww]
      linarith
    refine ⟨hpt, fun hu hiq hiw hiwd => ?_⟩
    have hftc : (∫ t in (0 : ℝ)..T,
        ((γ ^ 2 * dotProduct (w t) (w t) - γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t)) -
          (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t)))) =
        dotProduct (x T) (P *ᵥ x T) - dotProduct (x 0) (P *ᵥ x 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => (hasDerivAt_quad_symm hP (hxd t ht)).congr_deriv (by
          have hp := hpt t ht
          rw [hu t ht, neg_add_cancel, Matrix.mulVec_zero, zero_dotProduct, zero_sub] at hp
          have h1 : dotProduct (x t) (Q *ᵥ x t) + dotProduct (-(K *ᵥ x t)) (R *ᵥ (-(K *ᵥ x t))) -
              γ ^ 2 * dotProduct (w t) (w t) +
              2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ (-(K *ᵥ x t)) + D *ᵥ w t)) =
              -(γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t)) := by
            simpa [hu t ht] using hp
          have h2 : 2 * dotProduct (x t) (P *ᵥ (A *ᵥ x t + B *ᵥ u t + D *ᵥ w t)) =
              (γ ^ 2 * dotProduct (w t) (w t) -
                γ ^ 2 * dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t)) -
              (dotProduct (x t) (Q *ᵥ x t) + dotProduct (u t) (R *ᵥ u t)) := by
            rw [hu t ht]; linarith
          exact h2))
        (((hiw.const_mul (γ ^ 2)).sub (hiwd.const_mul (γ ^ 2))).sub hiq)
    rw [intervalIntegral.integral_sub ((hiw.const_mul (γ ^ 2)).sub (hiwd.const_mul (γ ^ 2))) hiq,
      intervalIntegral.integral_sub (hiw.const_mul (γ ^ 2)) (hiwd.const_mul (γ ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hwnn : 0 ≤ γ ^ 2 * ∫ t in (0 : ℝ)..T,
        dotProduct (w t - Kw *ᵥ x t) (w t - Kw *ᵥ x t) :=
      mul_nonneg (sq_nonneg γ) (intervalIntegral.integral_nonneg hT fun t _ =>
        Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    linarith
  · -- (4) 1D H_∞ breakdown phase transition at γ_c = 1
    intro γ hγ
    constructor
    · constructor
      · rintro ⟨p, hp, heq⟩
        have hpos : 0 < 1 - (γ ^ 2)⁻¹ := by
          have : p ^ 2 * (1 - (γ ^ 2)⁻¹) = 1 := by linarith
          nlinarith [sq_pos_of_ne_zero hp.ne']
        have hinv_lt : (γ ^ 2)⁻¹ < 1 := by linarith
        have h1 : 1 < γ ^ 2 := by
          have := mul_lt_mul_of_pos_right hinv_lt (sq_pos_of_ne_zero hγ.ne')
          rwa [inv_mul_cancel₀ (pow_ne_zero 2 hγ.ne'), one_mul] at this
        nlinarith
      · intro hgt
        have hpos : 0 < 1 - (γ ^ 2)⁻¹ := by
          have h1 : 1 < γ ^ 2 := by nlinarith
          have : (γ ^ 2)⁻¹ < 1 := by
            rw [inv_lt_one_iff₀]; right; exact h1
          linarith
        refine ⟨1 / Real.sqrt (1 - (γ ^ 2)⁻¹), by positivity, ?_⟩
        rw [div_pow, one_pow, Real.sq_sqrt hpos.le, neg_mul, one_div, inv_mul_cancel₀ hpos.ne',
          neg_add_cancel]
    · intro hgt p hp heq
      have hpos : 0 < 1 - (γ ^ 2)⁻¹ := by
        have h1 : 1 < γ ^ 2 := by nlinarith
        have : (γ ^ 2)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; exact h1
        linarith
      have hsq : p ^ 2 = 1 / (1 - (γ ^ 2)⁻¹) := by
        rw [eq_div_iff hpos.ne']; linarith
      have := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq hp.le, Real.sqrt_div zero_le_one, Real.sqrt_one] at this
      exact this

/-! ### Section 4: Concrete Witnesses -/

/-- **Theorem 4 (`lqr_kalman_hinfty_o51_witness`)**:
1. 2D double integrator `A = [[1, 1], [0, 1]], B = [[0], [1]], Q = I₂, R = [1]`:
   exact `P₀ = 0 ≺ P₁ = I₂ ≺ P₂ = [[2, 1], [1, 5/2]]`, optimal cost `5/2`, suboptimal `u = 0`
   cost `3`, exact gap `1/2`.
2. 1D golden-ratio DARE & steady-state Kalman filter (`a = b = q = r = 1`):
   `P* = φ = (1 + √5)/2`, `K* = 1/φ`, `A_cl = 1/φ² < 1`, `Pcov_post* = 1/φ`, exact precision `1/φ + 1 = φ`.
3. 1D continuous `sp(2)` Hamiltonian matrix (`a = 0, b = q = r = 1, p = 1`):
   `Hᵀ J + J H = 0`, graph invariance `H [1; 1] = -1 [1; 1]`, and sharp `H_∞` phase transition
   (`γ = √2 ⇒ p* = √2` vs. `γ = 1 ⇒ ∀ p : ℝ, -p²(1 - 1) + 1 ≠ 0`). -/
theorem lqr_kalman_hinfty_o51_witness :
    -- (1) 2D double integrator strict Loewner growth & optimality gap
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
     let B : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
     let R : Matrix (Fin 1) (Fin 1) ℝ := 1
     let P2 : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 5 / 2]]
     riccatiSeq A B Q R 0 1 = 1 ∧
     riccatiSeq A B Q R 0 2 = P2 ∧
     LoewnerLt 1 P2 ∧
     lqrCost A B Q R 0 ![0, 1] (fun _ => ![0]) 2 = 3 ∧
     dotProduct (![0, 1] : Fin 2 → ℝ) (P2 *ᵥ ![0, 1]) = 5 / 2 ∧
     lqrCost A B Q R 0 ![0, 1] (fun t => if t = 0 then ![-(1 / 2)] else ![0]) 2 = 5 / 2) ∧
    -- (2) Golden-ratio 1D DARE & Kalman precision duality
    (let φ : ℝ := (1 + Real.sqrt 5) / 2
     let K : ℝ := φ / (1 + φ)
     φ = 1 + φ - φ ^ 2 / (1 + φ) ∧
     K = 1 / φ ∧
     0 < 1 - K ∧ 1 - K < 1 ∧
     (1 / φ)⁻¹ = φ ∧
     φ⁻¹ + 1 = φ) ∧
    -- (3) Continuous sp(2) Hamiltonian matrix & H_∞ breakdown at γ = 1
    (let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
       lqrHam (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1
     Hᵀ * sympJ 1 + sympJ 1 * H = 0 ∧
     H * (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 0 :
       Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) =
       Matrix.fromBlocks (-1) 0 (-1) 0 ∧
     -((Real.sqrt 2) ^ 2) * (1 - ((Real.sqrt 2) ^ 2)⁻¹) + 1 = 0 ∧
     ∀ p : ℝ, -p ^ 2 * (1 - ((1 : ℝ) ^ 2)⁻¹) + 1 ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 2D double integrator
    intro A B Q R P2
    have hP1 : riccatiSeq A B Q R 0 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [riccatiSeq, riccatiStep, lqrS, Q, R]
    have hS1 : lqrS B R (1 : Matrix (Fin 2) (Fin 2) ℝ) = ![![2]] := by
      ext i j; fin_cases i; fin_cases j
      simp [lqrS, B, R, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have hS1_inv : (lqrS B R (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = ![![(1 / 2 : ℝ)]] := by
      rw [hS1]
      exact Matrix.inv_eq_right_inv (by
        ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
    have hP2 : riccatiSeq A B Q R 0 2 = P2 := by
      change riccatiStep A B Q R (riccatiSeq A B Q R 0 1) = P2
      rw [hP1, riccatiStep, hS1_inv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, Q, P2, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hlt : LoewnerLt 1 P2 := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P2], fun x hx => ?_⟩
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push_neg at h; exact hx (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
      have hval : dotProduct x ((P2 - 1) *ᵥ x) =
          (x 0 + x 1) ^ 2 + (1 / 2 : ℝ) * (x 1) ^ 2 := by
        simp [P2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · simp [hx1]; positivity
        · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero hx1]
      · nlinarith [sq_nonneg (x 0 + x 1), sq_pos_of_ne_zero h1]
    have hcost0 : lqrCost A B Q R 0 ![0, 1] (fun _ => ![0]) 2 = 3 := by
      simp [lqrCost, lqrState, A, B, Q, R, Finset.sum_range_succ, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]; norm_num
    have hval_opt : dotProduct (![0, 1] : Fin 2 → ℝ) (P2 *ᵥ ![0, 1]) = 5 / 2 := by
      simp [P2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    have hcost_opt :
        lqrCost A B Q R 0 ![0, 1] (fun t => if t = 0 then ![-(1 / 2)] else ![0]) 2 = 5 / 2 := by
      simp [lqrCost, lqrState, A, B, Q, R, Finset.sum_range_succ, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two]; norm_num
    exact ⟨hP1, hP2, hlt, hcost0, hval_opt, hcost_opt⟩
  · -- (2) Golden ratio
    intro φ K
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hφ_pos : 0 < φ := by dsimp only [φ]; linarith [Real.sqrt_nonneg 5]
    have hφ2 : φ ^ 2 = φ + 1 := by dsimp only [φ]; linear_combination (1 / 4 : ℝ) * hsq
    have hK_eq : K = 1 / φ := by
      dsimp only [K]; field_simp [hφ_pos.ne', show (1 + φ : ℝ) ≠ 0 by linarith]; linarith
    refine ⟨by field_simp [show (1 + φ : ℝ) ≠ 0 by linarith]; linarith,
      hK_eq,
      by rw [hK_eq]; have : 1 / φ < 1 := (div_lt_one hφ_pos).mpr (by
          dsimp only [φ]; nlinarith [Real.sqrt_nonneg 5]); linarith,
      by rw [hK_eq]; exact sub_lt_self 1 (div_pos one_pos hφ_pos),
      by simp,
      by field_simp [hφ_pos.ne']; linarith⟩
  · -- (3) sp(2) Hamiltonian & H_∞ breakdown
    intro H
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; cases i <;> cases j <;> simp [H, lqrHam, sympJ, Matrix.mul_apply, Matrix.one_apply]
    · ext i j; cases i <;> cases j <;> simp [H, lqrHam, Matrix.fromBlocks_multiply]
    · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [h2]; norm_num
    · intro p; norm_num

end TheoryLab.NNSubRiemannian.O51
