import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D05GeneralizationAndChinchilla

/-!
# M33 (`M-1` | `M01 × M30` | Unconditional Nonlinear `NTK` Convergence & `μP` Coupling Limit)

Closes the two open items in `FRAMEWORK.md` **`M-1`** after `M30`:
1. **Unconditional Finite-Width Smooth-Activation `NTK` Global Exponential Convergence
   (Du–Zhai–Póczos–Singh 2019)** — completely removes `M30`'s assumed empirical loss bound `B²`!
   For any finite `(N, n, d)` (`0 < N`), frozen unit-magnitude readout `a : Fin N → ℝ` (`(a j)² = 1`),
   any `L₁`-Lipschitz `L₂`-smooth activation `σ` (`∀ z, HasDerivAt σ (σ' z) z`), bounded data
   `‖x_i‖₂ ≤ R`, and initial NTK Gram minimum eigenvalue `λ_min(K(0)) ≥ λ₀ > 0`, pure width lower
   bounds guarantee for **ALL `t : ℕ` (to `t = ∞`)**:
   - `‖r(t)‖₂ ≤ (1 - η λ₀ / 4)^t ‖r(0)‖₂` (global exponential decay of loss to `0`);
   - `∀ j, ‖W_t j - W₀ j‖₂ ≤ 4 L₁ R √n ‖r(0)‖₂ / (λ₀ √N) = O(1/√N)` (uniform in `t`!);
   - `∀ v, |vᵀ (K(W_t) - K(W₀)) v| ≤ (λ₀ / 2) ‖v‖₂²` and `vᵀ K(W_t) v ≥ (λ₀ / 2) ‖v‖₂²`.
2. **Nonlinear Multi-Step `μP` Empirical-Measure Replication Invariance & `W₁` Coupling Grönwall**:
   For two-layer nonlinear `μP` networks `f(z) = (1/N) ∑_j a_j σ(w_jᵀ z)` with `η_a = η_W = N η`
   (both layers trained!), proves:
   - Exact width-replication invariance across ALL `t : ℕ` (`N ↦ k * N`, identical outputs & feature
     kernels `K_H(t)`!);
   - Width-independent discrete `W₁` coupling stability `D_t ≤ (1 + η C)^t D_0 ≤ e^{η C t} D_0`
     for ANY two finite widths `N₁, N₂ ≥ 1` and ANY coupling matrix `π` with uniform marginals.
3. **Concrete `tanh` `NTK` vs `μP` Separation Witness (`m33_ntk_vs_mup_tanh_witness`)**:
   - `NTK` (`N ≥ 1024, d = 1, n = 1, x = 1, y = 1, η = 1/2`): unconditional `|r(t)| ≤ (7/8)^t`
     AND `|w_j(t) - w_j(0)| ≤ 4 / √N` for ALL `t : ℕ`;
   - `μP` (`∀ N ≥ 1, a_j(0) = 1, w_j(0) = 0, η = 1/2`): `w_j(1) = 1/2` and feature kernel jump
     `K_H(1) - K_H(0) = tanh(1/2)² > 1/9` independent of `N`!
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.M33MuPNTK

/-! ### 0. Euclidean Vector Helpers -/

/-- Squared Euclidean norm `∑_k v_k²` on `Fin d → ℝ`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ k : Fin d, (v k) ^ 2

/-- Euclidean norm `√(∑_k v_k²)` on `Fin d → ℝ`. -/
noncomputable def vecNorm {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (vecNormSq v)

lemma vecNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNorm_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ vecNorm v := Real.sqrt_nonneg _

lemma vecNorm_sq {d : ℕ} (v : Fin d → ℝ) : vecNorm v ^ 2 = vecNormSq v :=
  Real.sq_sqrt (vecNormSq_nonneg v)

lemma vecNormSq_eq_dot {d : ℕ} (v : Fin d → ℝ) : vecNormSq v = dotProduct v v := by
  unfold vecNormSq dotProduct
  exact Finset.sum_congr rfl fun k _ => by ring

lemma abs_dot_le_vecNorm_mul {d : ℕ} (u v : Fin d → ℝ) :
    |dotProduct u v| ≤ vecNorm u * vecNorm v := by
  have hcs : (∑ k : Fin d, u k * v k) ^ 2 ≤ (∑ k : Fin d, u k ^ 2) * (∑ k : Fin d, v k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsq : |dotProduct u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

lemma vecNorm_smul {d : ℕ} (c : ℝ) (v : Fin d → ℝ) :
    vecNorm (c • v) = |c| * vecNorm v := by
  unfold vecNorm vecNormSq
  have h : ∑ k : Fin d, (c * v k) ^ 2 = c ^ 2 * ∑ k : Fin d, (v k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  change Real.sqrt (∑ k : Fin d, (c * v k) ^ 2) = |c| * Real.sqrt (∑ k : Fin d, (v k) ^ 2)
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vecNorm_add_le {d : ℕ} (u v : Fin d → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hdot : dotProduct u v ≤ vecNorm u * vecNorm v :=
    (le_abs_self _).trans (abs_dot_le_vecNorm_mul u v)
  have hsq : vecNorm (u + v) ^ 2 ≤ (vecNorm u + vecNorm v) ^ 2 := by
    rw [vecNorm_sq]
    have heq : vecNormSq (u + v) = vecNormSq u + 2 * dotProduct u v + vecNormSq v := by
      unfold vecNormSq dotProduct
      simp only [Pi.add_apply]
      calc ∑ k : Fin d, (u k + v k) ^ 2
          = ∑ k : Fin d, (u k ^ 2 + 2 * (u k * v k) + v k ^ 2) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin d, u k ^ 2) + 2 * (∑ k : Fin d, u k * v k) + ∑ k : Fin d, v k ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [heq]
    nlinarith [vecNorm_sq u, vecNorm_sq v, hdot]
  exact le_of_sq_le_sq hsq (add_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v))

lemma vecNorm_sub_le {d : ℕ} (u v : Fin d → ℝ) :
    vecNorm (u - v) ≤ vecNorm u + vecNorm v := by
  have h : u - v = u + (-1 : ℝ) • v := by ext k; simp [sub_eq_add_neg]
  rw [h]
  calc vecNorm (u + (-1 : ℝ) • v)
      ≤ vecNorm u + vecNorm ((-1 : ℝ) • v) := vecNorm_add_le u _
    _ = vecNorm u + vecNorm v := by rw [vecNorm_smul]; norm_num

lemma vecNorm_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → Fin d → ℝ) :
    vecNorm (fun k => ∑ i ∈ s, f i k) ≤ ∑ i ∈ s, vecNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change Real.sqrt (∑ _k : Fin d, (0 : ℝ) ^ 2) ≤ 0
      simp
  | @insert a s ha ih =>
      have heq : (fun k => ∑ i ∈ insert a s, f i k) = f a + (fun k => ∑ i ∈ s, f i k) := by
        ext k; simp [Finset.sum_insert ha]
      rw [heq, Finset.sum_insert ha]
      exact (vecNorm_add_le _ _).trans (add_le_add (le_refl _) ih)

lemma sum_abs_le_sqrt_card_mul_vecNorm {n : ℕ} (v : Fin n → ℝ) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt n * vecNorm v := by
  have hcs : (∑ i : Fin n, (1 : ℝ) * |v i|) ^ 2 ≤
      (∑ _i : Fin n, (1 : ℝ) ^ 2) * (∑ i : Fin n, |v i| ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => 1) (fun i => |v i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsq : (∑ i : Fin n, |v i|) ^ 2 ≤ (Real.sqrt n * vecNorm v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (vecNorm_nonneg v))

lemma abs_mul_le_of_deriv_bound {σ σ' : ℝ → ℝ} {L₁ : ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z) (hb : ∀ z, |σ' z| ≤ L₁) (z₁ z₂ : ℝ) :
    |σ z₂ - σ z₁| ≤ L₁ * |z₂ - z₁| := by
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope σ σ' hlt
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      have heq : σ z₂ - σ z₁ = σ' ξ * (z₂ - z₁) := by
        have hne' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne'] at hξ; linarith
      rw [heq, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb ξ) (abs_nonneg _)
    · obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope σ σ' hgt
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      have heq : σ z₁ - σ z₂ = σ' ξ * (z₁ - z₂) := by
        have hne' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne'] at hξ; linarith
      rw [abs_sub_comm z₂ z₁, show |σ z₂ - σ z₁| = |σ z₁ - σ z₂| from abs_sub_comm _ _, heq,
        abs_mul]
      exact mul_le_mul_of_nonneg_right (hb ξ) (abs_nonneg _)

/-- Exact 1D MVT second-order linearization remainder:
`|σ(z₂) - σ(z₁) - σ'(z₁)(z₂ - z₁)| ≤ L₂ (z₂ - z₁)²` for any `L₂`-smooth `σ`. -/
theorem mvt_taylor1_remainder {σ σ' : ℝ → ℝ} {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|) (z₁ z₂ : ℝ) :
    |σ z₂ - σ z₁ - σ' z₁ * (z₂ - z₁)| ≤ L₂ * (z₂ - z₁) ^ 2 := by
  rcases eq_or_ne z₁ z₂ with rfl | hne
  · simp
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope σ σ' hlt
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      have heq : σ z₂ - σ z₁ = σ' ξ * (z₂ - z₁) := by
        have hne' : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hlt.ne'
        field_simp [hne'] at hξ; linarith
      rw [heq, show σ' ξ * (z₂ - z₁) - σ' z₁ * (z₂ - z₁) = (σ' ξ - σ' z₁) * (z₂ - z₁) by ring,
        abs_mul]
      have hdist : |ξ - z₁| ≤ |z₂ - z₁| := by
        rw [abs_of_pos (sub_pos.mpr hξ_mem.1), abs_of_pos (sub_pos.mpr hlt)]
        linarith [hξ_mem.2]
      calc |σ' ξ - σ' z₁| * |z₂ - z₁|
          ≤ (L₂ * |ξ - z₁|) * |z₂ - z₁| := mul_le_mul_of_nonneg_right (hlip ξ z₁) (abs_nonneg _)
        _ ≤ (L₂ * |z₂ - z₁|) * |z₂ - z₁| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hL₂) (abs_nonneg _)
        _ = L₂ * (z₂ - z₁) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope σ σ' hgt
        (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
      have heq : σ z₂ - σ z₁ = σ' ξ * (z₂ - z₁) := by
        have hne' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hgt.ne'
        field_simp [hne'] at hξ; linarith
      rw [heq, show σ' ξ * (z₂ - z₁) - σ' z₁ * (z₂ - z₁) = (σ' ξ - σ' z₁) * (z₂ - z₁) by ring,
        abs_mul]
      have hdist : |ξ - z₁| ≤ |z₂ - z₁| := by
        rw [abs_of_neg (sub_neg.mpr hξ_mem.2), abs_of_neg (sub_neg.mpr hgt)]
        linarith [hξ_mem.1]
      calc |σ' ξ - σ' z₁| * |z₂ - z₁|
          ≤ (L₂ * |ξ - z₁|) * |z₂ - z₁| := mul_le_mul_of_nonneg_right (hlip ξ z₁) (abs_nonneg _)
        _ ≤ (L₂ * |z₂ - z₁|) * |z₂ - z₁| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist hL₂) (abs_nonneg _)
        _ = L₂ * (z₂ - z₁) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Spectral contraction for real symmetric matrices:
if `Aᵀ = A`, `λ_lo ‖v‖² ≤ vᵀ A v ≤ λ_hi ‖v‖²`, `0 < η`, `η * λ_hi ≤ 1`, and `0 ≤ λ_lo`,
then `‖(I - η A) r‖₂ ≤ (1 - η * λ_lo) * ‖r‖₂`. -/
private lemma m33_orth_norm {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : Uᵀ * U = 1) (v : Fin n → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  calc dotProduct (U.mulVec v) (U.mulVec v)
      = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := by
          unfold dotProduct Matrix.mulVec
          trans ∑ j : Fin n, ∑ k : Fin n, (U j k * v k) * ∑ l : Fin n, U j l * v l
          · exact Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
          trans ∑ k : Fin n, ∑ j : Fin n, ∑ l : Fin n, v k * (U j k * (U j l * v l))
          · simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun l _ => by ring
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [dotProduct, Matrix.transpose_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = dotProduct v ((Uᵀ * U).mulVec v) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct v v := by rw [hU, Matrix.one_mulVec]

private lemma m33_orth_quad {n : ℕ} {A U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hU : Uᵀ * U = 1) (hspec : A = U * Matrix.diagonal d * Uᵀ) (i : Fin n) :
    dotProduct (U.mulVec (Pi.single i 1)) (A.mulVec (U.mulVec (Pi.single i 1))) = d i := by
  let e : Fin n → ℝ := Pi.single i 1
  have h1 : A.mulVec (U.mulVec e) = U.mulVec (d i • e) := by
    rw [hspec, Matrix.mulVec_mulVec,
      show (U * Matrix.diagonal d * Uᵀ) * U = U * Matrix.diagonal d * (Uᵀ * U) by
        simp [Matrix.mul_assoc],
      hU, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    congr 1; ext j
    by_cases h : j = i
    · subst h; simp [e, Matrix.mulVec_diagonal]
    · simp [e, Matrix.mulVec_diagonal, Pi.single_apply, h]
  change dotProduct (U.mulVec e) (A.mulVec (U.mulVec e)) = d i
  rw [h1, Matrix.mulVec_smul, dotProduct_smul, m33_orth_norm hU]
  simp [e, dotProduct, Pi.single_apply]

theorem symm_contraction_norm_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hSym : Aᵀ = A) {lamLo lamHi η : ℝ} (_hlo0 : 0 ≤ lamLo) (hη : 0 < η) (hηHi : η * lamHi ≤ 1)
    (hlo : ∀ v : Fin n → ℝ, lamLo * dotProduct v v ≤ dotProduct v (A.mulVec v))
    (hhi : ∀ v : Fin n → ℝ, dotProduct v (A.mulVec v) ≤ lamHi * dotProduct v v)
    (r : Fin n → ℝ) :
    vecNorm ((1 - η • A).mulVec r) ≤ (1 - η * lamLo) * vecNorm r := by
  obtain ⟨U, d, hU1, hU2, hspec⟩ := real_symm_spectral hSym
  set w : Fin n → ℝ := Uᵀ.mulVec r
  have hw_sq : dotProduct w w = dotProduct r r := m33_orth_norm (U := Uᵀ)
    (by simpa [Matrix.transpose_transpose] using hU1) r
  have hnorm_eq : vecNormSq ((1 - η • A).mulVec r) = ∑ i : Fin n, (1 - η * d i) ^ 2 * (w i) ^ 2 := by
    have hM : 1 - η • A = U * Matrix.diagonal (fun i => 1 - η * d i) * Uᵀ := by
      calc 1 - η • A = U * Uᵀ - η • (U * Matrix.diagonal d * Uᵀ) := by rw [hU1, hspec]
        _ = U * (1 - η • Matrix.diagonal d) * Uᵀ := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => 1 - η * d i) * Uᵀ := by
            congr 2; ext i j
            by_cases h : i = j <;> simp [Matrix.diagonal, h]
    rw [vecNormSq_eq_dot, hM]
    set z := Matrix.diagonal (fun i => 1 - η * d i) *ᵥ w
    have h1 : ((U * Matrix.diagonal (fun i => 1 - η * d i) * Uᵀ) *ᵥ r) = U *ᵥ z := by
      simp [z, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, m33_orth_norm hU2 z]
    simp only [z, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hd_bounds : ∀ i : Fin n, lamLo ≤ d i ∧ d i ≤ lamHi := by
    intro i
    let v : Fin n → ℝ := U *ᵥ Pi.single i 1
    have hv_norm : dotProduct v v = 1 := by
      dsimp only [v]; rw [m33_orth_norm hU2]; simp [dotProduct, Pi.single_apply]
    have hq : dotProduct v (A *ᵥ v) = d i := m33_orth_quad hU2 hspec i
    exact ⟨by have := hlo v; rw [hv_norm, hq, mul_one] at this; exact this,
           by have := hhi v; rw [hv_norm, hq, mul_one] at this; exact this⟩
  have hsq : vecNorm ((1 - η • A).mulVec r) ^ 2 ≤ ((1 - η * lamLo) * vecNorm r) ^ 2 := by
    rw [vecNorm_sq, hnorm_eq, mul_pow, vecNorm_sq, vecNormSq_eq_dot, ← hw_sq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hdi_lo, hdi_hi⟩ := hd_bounds i
    have h0 : 0 ≤ 1 - η * d i := by nlinarith [hη, hηHi, hdi_hi]
    have hle : 1 - η * d i ≤ 1 - η * lamLo := by nlinarith [hη, hdi_lo]
    have hsq_i : (1 - η * d i) ^ 2 ≤ (1 - η * lamLo) ^ 2 := by nlinarith [h0, hle]
    rw [← sq]
    exact mul_le_mul_of_nonneg_right hsq_i (sq_nonneg (w i))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vecNorm, vecNormSq]
  · have h1lo_nn' : 0 ≤ 1 - η * lamLo := by
      have h := hd_bounds ⟨0, hn⟩; nlinarith [h.1, h.2, hη, hηHi]
    exact le_of_sq_le_sq hsq (mul_nonneg h1lo_nn' (vecNorm_nonneg r))

/-! ### 1. Unconditional Finite-Width Smooth-Activation `NTK` Global Convergence -/

/-- Two-layer NTK-parameterized prediction `f_W(z) = (1/√N) ∑_j a_j σ(w_jᵀ z)`. -/
noncomputable def ntkPred {N d : ℕ} (a : Fin N → ℝ) (σ : ℝ → ℝ)
    (W : Fin N → Fin d → ℝ) (z : Fin d → ℝ) : ℝ :=
  (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j * σ (dotProduct (W j) z)

/-- Residual vector `r_i(W) = f_W(x_i) - y_i`. -/
noncomputable def ntkRes {N n d : ℕ} (a : Fin N → ℝ) (σ : ℝ → ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) : Fin n → ℝ :=
  fun i => ntkPred a σ W (x i) - y i

/-- Empirical NTK Gram matrix `K_{i,i'}(W) = (1/N) ∑_j σ'(w_jᵀ x_i) σ'(w_jᵀ x_{i'}) ⟨x_i, x_{i'}⟩`
(for unit-magnitude frozen readout `a_j² = 1`). -/
noncomputable def ntkGram {N n d : ℕ} (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' =>
    (N : ℝ)⁻¹ * ∑ j : Fin N, σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) *
      dotProduct (x i) (x i')

/-- One full-batch GD step on `½ ‖r(W)‖₂²` for the hidden weights `W` (frozen readout `a`). -/
noncomputable def ntkStep {N n d : ℕ} (η : ℝ) (a : Fin N → ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) :
    Fin N → Fin d → ℝ :=
  fun j k => W j k - η * ∑ i : Fin n,
    ntkRes a σ x y W i * ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W j) (x i)) * x i k)

/-- Exact entrywise gradient verification: `ntkStep` truly uses `∂_{W_{j,k}} (½ ‖r(W)‖₂²)`. -/
theorem hasDerivAt_ntkLoss_entry {N n d : ℕ} (a : Fin N → ℝ) {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (W : Fin N → Fin d → ℝ) (j₀ : Fin N) (k₀ : Fin d) :
    HasDerivAt
      (fun t : ℝ => (2 : ℝ)⁻¹ * vecNormSq (ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t))))
      (∑ i : Fin n, ntkRes a σ x y W i *
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀))
      (W j₀ k₀) := by
  have hpred : ∀ i : Fin n,
      HasDerivAt
        (fun t : ℝ => ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t)) i)
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀)
        (W j₀ k₀) := by
    intro i
    have hdot : HasDerivAt
        (fun t : ℝ => dotProduct (Function.update (W j₀) k₀ t) (x i))
        (x i k₀) (W j₀ k₀) := by
      unfold dotProduct
      have hs : HasDerivAt
          (fun t : ℝ => ∑ k : Fin d, Function.update (W j₀) k₀ t k * x i k)
          (∑ k : Fin d, if k = k₀ then x i k else 0) (W j₀ k₀) := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        by_cases hk : k = k₀
        · subst hk; simp only [Function.update_self, ite_true]
          exact ((hasDerivAt_id (W j₀ k)).mul_const (x i k)).congr_deriv (by ring)
        · simp only [Function.update_of_ne hk, hk, ite_false]
          exact hasDerivAt_const (W j₀ k₀) _
      simpa using hs
    have hcomp : HasDerivAt
        (fun t : ℝ => a j₀ * σ (dotProduct (Function.update (W j₀) k₀ t) (x i)))
        (a j₀ * (σ' (dotProduct (W j₀) (x i)) * x i k₀)) (W j₀ k₀) := by
      have h0 : dotProduct (Function.update (W j₀) k₀ (W j₀ k₀)) (x i) = dotProduct (W j₀) (x i) := by
        rw [Function.update_eq_self]
      have hd0 : HasDerivAt σ (σ' (dotProduct (W j₀) (x i)))
          (dotProduct (Function.update (W j₀) k₀ (W j₀ k₀)) (x i)) := by
        rw [h0]; exact hd _
      have hc := hd0.comp (W j₀ k₀) hdot
      exact (hc.const_mul (a j₀)).congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin N, a j * σ (dotProduct (Function.update W j₀ (Function.update (W j₀) k₀ t) j) (x i)))
        (a j₀ * (σ' (dotProduct (W j₀) (x i)) * x i k₀)) (W j₀ k₀) := by
      have hs : HasDerivAt
          (fun t : ℝ => ∑ j : Fin N, a j * σ (dotProduct (Function.update W j₀ (Function.update (W j₀) k₀ t) j) (x i)))
          (∑ j : Fin N, if j = j₀ then a j₀ * (σ' (dotProduct (W j₀) (x i)) * x i k₀) else 0)
          (W j₀ k₀) := by
        refine HasDerivAt.fun_sum fun j _ => ?_
        by_cases hj : j = j₀
        · subst hj; simpa [Function.update_self] using hcomp
        · simp only [Function.update_of_ne hj, hj, ite_false]
          exact hasDerivAt_const (W j₀ k₀) _
      simpa using hs
    unfold ntkRes ntkPred
    exact ((hsum.const_mul (Real.sqrt N)⁻¹).sub_const (y i)).congr_deriv (by ring)
  unfold vecNormSq
  have hsum_sq : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n,
        (ntkRes a σ x y (Function.update W j₀ (Function.update (W j₀) k₀ t)) i) ^ 2)
      (∑ i : Fin n, 2 * ntkRes a σ x y W i *
        ((Real.sqrt N)⁻¹ * a j₀ * σ' (dotProduct (W j₀) (x i)) * x i k₀))
      (W j₀ k₀) := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h0 : Function.update W j₀ (Function.update (W j₀) k₀ (W j₀ k₀)) = W := by
      rw [Function.update_eq_self, Function.update_eq_self]
    have hp := (hpred i).pow 2
    rw [h0] at hp
    exact hp.congr_deriv (by ring)
  refine (hsum_sq.const_mul (2 : ℝ)⁻¹).congr_deriv ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Symmetry of the empirical NTK Gram matrix. -/
lemma ntkGram_transpose {N n d : ℕ} (σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) :
    (ntkGram σ' x W)ᵀ = ntkGram σ' x W := by
  ext i i'
  simp only [Matrix.transpose_apply, ntkGram, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hd : dotProduct (x i') (x i) = dotProduct (x i) (x i') := dotProduct_comm _ _
  rw [hd]; ring

/-- Exact spectral upper bound and PSD nonnegativity for `ntkGram`:
`0 ≤ vᵀ K(W) v ≤ (n L₁² R²) ‖v‖₂²`. -/
theorem ntkGram_psd_and_upper {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ R : ℝ}
    (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W : Fin N → Fin d → ℝ) (v : Fin n → ℝ) :
    0 ≤ dotProduct v ((ntkGram σ' x W).mulVec v) ∧
    dotProduct v ((ntkGram σ' x W).mulVec v) ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v := by
  have hquad : dotProduct v ((ntkGram σ' x W).mulVec v) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, vecNormSq (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) := by
    unfold dotProduct Matrix.mulVec ntkGram vecNormSq
    simp only [Matrix.of_apply]
    have hexp : ∀ i i' : Fin n,
        v i * (((N : ℝ)⁻¹ * ∑ j : Fin N, σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) *
          ∑ k : Fin d, x i k * x i' k) * v i') =
        ∑ j : Fin N, ∑ k : Fin d,
          (N : ℝ)⁻¹ * ((v i * σ' (dotProduct (W j) (x i)) * x i k) *
            (v i' * σ' (dotProduct (W j) (x i')) * x i' k)) := fun i i' => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      set s := σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i'))
      have hre : ∀ (A : ℝ), v i * ((N : ℝ)⁻¹ * (s * A) * v i') = ((N : ℝ)⁻¹ * v i * v i' * s) * A :=
        fun A => by ring
      rw [hre, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    let f : Fin n → Fin n → Fin N → Fin d → ℝ := fun i i' j k =>
      (N : ℝ)⁻¹ * ((v i * σ' (dotProduct (W j) (x i)) * x i k) *
        (v i' * σ' (dotProduct (W j) (x i')) * x i' k))
    have hswap : ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin N, ∑ k : Fin d, f i i' j k =
        ∑ j : Fin N, ∑ k : Fin d, ∑ i : Fin n, ∑ i' : Fin n, f i i' j k := by
      calc ∑ i, ∑ i', ∑ j, ∑ k, f i i' j k
          = ∑ i, ∑ j, ∑ i', ∑ k, f i i' j k := Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ i', ∑ k, f i i' j k := Finset.sum_comm
        _ = ∑ j, ∑ i, ∑ k, ∑ i', f i i' j k :=
            Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, ∑ i', f i i' j k := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    calc ∑ i : Fin n, v i * ∑ i' : Fin n,
            ((N : ℝ)⁻¹ * ∑ j : Fin N, σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) *
              ∑ k : Fin d, x i k * x i' k) * v i'
        = ∑ i : Fin n, ∑ i' : Fin n, ∑ j : Fin N, ∑ k : Fin d, f i i' j k := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ => hexp i i'
      _ = ∑ j : Fin N, ∑ k : Fin d, ∑ i : Fin n, ∑ i' : Fin n, f i i' j k := hswap
      _ = (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin d,
            (∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) ^ 2 := by
            simp_rw [f, ← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
  rw [hquad]
  constructor
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
      (Finset.sum_nonneg fun j _ => vecNormSq_nonneg _)
  · have hterm : ∀ j : Fin N,
        vecNormSq (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) ≤
          (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v := by
      intro j
      have htri : vecNorm (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) ≤
          (L₁ * R) * ∑ i : Fin n, |v i| := by
        calc vecNorm (fun k => ∑ i : Fin n, (v i * σ' (dotProduct (W j) (x i))) • x i k)
            ≤ ∑ i : Fin n, vecNorm ((v i * σ' (dotProduct (W j) (x i))) • x i) :=
              vecNorm_sum_le Finset.univ (fun i => (v i * σ' (dotProduct (W j) (x i))) • x i)
          _ = ∑ i : Fin n, |v i| * |σ' (dotProduct (W j) (x i))| * vecNorm (x i) :=
              Finset.sum_congr rfl fun i _ => by rw [vecNorm_smul, abs_mul]
          _ ≤ ∑ i : Fin n, |v i| * L₁ * R := Finset.sum_le_sum fun i _ =>
              mul_le_mul (mul_le_mul_of_nonneg_left (hσ' _) (abs_nonneg _)) (hx i)
                (vecNorm_nonneg _) (mul_nonneg (abs_nonneg _) hL₁)
          _ = (L₁ * R) * ∑ i : Fin n, |v i| := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hl1 : ∑ i : Fin n, |v i| ≤ Real.sqrt n * vecNorm v := sum_abs_le_sqrt_card_mul_vecNorm v
      have hbd : vecNorm (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) ≤
          L₁ * R * Real.sqrt n * vecNorm v :=
        htri.trans (by
          have := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hL₁ hR)
          linarith)
      calc vecNormSq (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k)
          = vecNorm (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k) ^ 2 :=
              (vecNorm_sq _).symm
        _ ≤ (L₁ * R * Real.sqrt n * vecNorm v) ^ 2 :=
              pow_le_pow_left₀ (vecNorm_nonneg _) hbd 2
        _ = (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq,
                vecNormSq_eq_dot]; ring
    calc (N : ℝ)⁻¹ * ∑ j : Fin N,
            vecNormSq (fun k => ∑ i : Fin n, v i * σ' (dotProduct (W j) (x i)) * x i k)
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ((n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j)
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = (n : ℝ) * L₁ ^ 2 * R ^ 2 * dotProduct v v := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
            field_simp [hN_ne]

/-- Quadratic-form perturbation bound for the empirical NTK Gram matrix:
if `∀ j, ‖W j - W₀ j‖₂ ≤ D`, then `|vᵀ (K(W) - K(W₀)) v| ≤ (2 n L₁ L₂ R³ D) ‖v‖₂²`. -/
theorem ntkGram_perturbation_bound {N n d : ℕ} (hN : 0 < N) {σ' : ℝ → ℝ} {L₁ L₂ R D : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ a b, |σ' a - σ' b| ≤ L₂ * |a - b|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (W W₀ : Fin N → Fin d → ℝ) (hW : ∀ j, vecNorm (W j - W₀ j) ≤ D)
    (v : Fin n → ℝ) :
    |dotProduct v ((ntkGram σ' x W - ntkGram σ' x W₀).mulVec v)| ≤
      (2 * (n : ℝ) * L₁ * L₂ * R ^ 3 * D) * dotProduct v v := by
  have hentry : ∀ i i' : Fin n,
      |ntkGram σ' x W i i' - ntkGram σ' x W₀ i i'| ≤ 2 * L₁ * L₂ * R ^ 3 * D := by
    intro i i'
    have hdot_le : |dotProduct (x i) (x i')| ≤ R ^ 2 :=
      (abs_dot_le_vecNorm_mul _ _).trans (by
        calc vecNorm (x i) * vecNorm (x i') ≤ R * R :=
              mul_le_mul (hx i) (hx i') (vecNorm_nonneg _) hR
          _ = R ^ 2 := by ring)
    have hterm : ∀ j : Fin N,
        |σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) -
         σ' (dotProduct (W₀ j) (x i)) * σ' (dotProduct (W₀ j) (x i'))| ≤ 2 * L₁ * L₂ * R * D := by
      intro j
      set a1 := σ' (dotProduct (W j) (x i))
      set a0 := σ' (dotProduct (W₀ j) (x i))
      set b1 := σ' (dotProduct (W j) (x i'))
      set b0 := σ' (dotProduct (W₀ j) (x i'))
      have hda : |a1 - a0| ≤ L₂ * R * D := by
        have hd1 : |dotProduct (W j) (x i) - dotProduct (W₀ j) (x i)| ≤ D * R := by
          rw [show dotProduct (W j) (x i) - dotProduct (W₀ j) (x i) =
              dotProduct (W j - W₀ j) (x i) by
                unfold dotProduct; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring]
          exact (abs_dot_le_vecNorm_mul _ _).trans
            (mul_le_mul (hW j) (hx i) (vecNorm_nonneg _) hD)
        exact (hlip _ _).trans (by
          have := mul_le_mul_of_nonneg_left hd1 hL₂; linarith)
      have hdb : |b1 - b0| ≤ L₂ * R * D := by
        have hd2 : |dotProduct (W j) (x i') - dotProduct (W₀ j) (x i')| ≤ D * R := by
          rw [show dotProduct (W j) (x i') - dotProduct (W₀ j) (x i') =
              dotProduct (W j - W₀ j) (x i') by
                unfold dotProduct; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring]
          exact (abs_dot_le_vecNorm_mul _ _).trans
            (mul_le_mul (hW j) (hx i') (vecNorm_nonneg _) hD)
        exact (hlip _ _).trans (by
          have := mul_le_mul_of_nonneg_left hd2 hL₂; linarith)
      calc |a1 * b1 - a0 * b0|
          = |(a1 - a0) * b1 + a0 * (b1 - b0)| := by congr 1; ring
        _ ≤ |(a1 - a0) * b1| + |a0 * (b1 - b0)| := abs_add_le _ _
        _ = |a1 - a0| * |b1| + |a0| * |b1 - b0| := by rw [abs_mul, abs_mul]
        _ ≤ (L₂ * R * D) * L₁ + L₁ * (L₂ * R * D) := add_le_add
            (mul_le_mul hda (hσ' _) (abs_nonneg _) (by positivity))
            (mul_le_mul (hσ' _) hdb (abs_nonneg _) hL₁)
        _ = 2 * L₁ * L₂ * R * D := by ring
    unfold ntkGram
    simp only [Matrix.of_apply, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul, ← Finset.sum_mul]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), abs_mul]
    have hsum : |∑ j : Fin N, (σ' (dotProduct (W j) (x i)) * σ' (dotProduct (W j) (x i')) -
        σ' (dotProduct (W₀ j) (x i)) * σ' (dotProduct (W₀ j) (x i')))| ≤
        (N : ℝ) * (2 * L₁ * L₂ * R * D) := by
      calc |∑ j : Fin N, _| ≤ ∑ j : Fin N, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (2 * L₁ * L₂ * R * D) := Finset.sum_le_sum fun j _ => hterm j
        _ = (N : ℝ) * (2 * L₁ * L₂ * R * D) := by simp
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    calc (N : ℝ)⁻¹ * (|∑ j : Fin N, _| * |dotProduct (x i) (x i')|)
        ≤ (N : ℝ)⁻¹ * (((N : ℝ) * (2 * L₁ * L₂ * R * D)) * R ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsum hdot_le (abs_nonneg _) (by positivity))
              (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = 2 * L₁ * L₂ * R ^ 3 * D := by field_simp [hN_ne]
  set E := 2 * L₁ * L₂ * R ^ 3 * D
  have hE_nn : 0 ≤ E := by positivity
  calc |dotProduct v ((ntkGram σ' x W - ntkGram σ' x W₀).mulVec v)|
      = |∑ i : Fin n, ∑ i' : Fin n, v i * (ntkGram σ' x W i i' - ntkGram σ' x W₀ i i') * v i'| := by
          unfold dotProduct Matrix.mulVec
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          change v i * ∑ i' : Fin n, (ntkGram σ' x W i i' - ntkGram σ' x W₀ i i') * v i' = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ => by ring
    _ ≤ ∑ i : Fin n, ∑ i' : Fin n, |v i| * E * |v i'| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ => ?_))
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hentry i i') (abs_nonneg _)) (abs_nonneg _)
    _ = E * (∑ i : Fin n, |v i|) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i' _ => by ring
    _ ≤ E * (Real.sqrt n * vecNorm v) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (sum_abs_le_sqrt_card_mul_vecNorm v) 2) hE_nn
    _ = (2 * (n : ℝ) * L₁ * L₂ * R ^ 3 * D) * dotProduct v v := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), vecNorm_sq, vecNormSq_eq_dot]
          dsimp only [E]; ring

/-- Single-step weight drift bound under `ntkStep`:
`‖W' j - W j‖₂ ≤ (η L₁ R √n / √N) ‖r‖₂`. -/
theorem ntkStep_weight_drift {N n d : ℕ} {η L₁ R : ℝ}
    (hη : 0 ≤ η) (hL₁ : 0 ≤ L₁) (hR : 0 ≤ R)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} (hσ' : ∀ z, |σ' z| ≤ L₁)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W : Fin N → Fin d → ℝ) (j : Fin N) :
    vecNorm (ntkStep η a σ σ' x y W j - W j) ≤
      (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm (ntkRes a σ x y W) := by
  have ha_abs : |a j| = 1 := by
    have : |a j| ^ 2 = 1 := by rw [sq_abs]; exact ha j
    nlinarith [abs_nonneg (a j)]
  have hdiff : ntkStep η a σ σ' x y W j - W j =
      (-η) • (fun k => ∑ i : Fin n,
        (ntkRes a σ x y W i * ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W j) (x i)))) • x i k) := by
    ext k; simp only [ntkStep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel_left]
    rw [neg_mul]; congr 2; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff, vecNorm_smul, abs_neg, abs_of_nonneg hη]
  have hsum : vecNorm (fun k => ∑ i : Fin n,
      (ntkRes a σ x y W i * ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W j) (x i)))) • x i k) ≤
      ((Real.sqrt N)⁻¹ * L₁ * R) * ∑ i : Fin n, |ntkRes a σ x y W i| := by
    calc _ ≤ ∑ i : Fin n, vecNorm
            ((ntkRes a σ x y W i * ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W j) (x i)))) • x i) :=
          vecNorm_sum_le Finset.univ _
      _ = ∑ i : Fin n, |ntkRes a σ x y W i| * ((Real.sqrt N)⁻¹ * |σ' (dotProduct (W j) (x i))|) *
            vecNorm (x i) := Finset.sum_congr rfl fun i _ => by
          rw [vecNorm_smul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N)), ha_abs, mul_one]
      _ ≤ ∑ i : Fin n, |ntkRes a σ x y W i| * ((Real.sqrt N)⁻¹ * L₁) * R :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hσ' _) (inv_nonneg.mpr (Real.sqrt_nonneg N)))
              (abs_nonneg _)) (hx i) (vecNorm_nonneg _) (by positivity)
      _ = ((Real.sqrt N)⁻¹ * L₁ * R) * ∑ i : Fin n, |ntkRes a σ x y W i| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  calc η * vecNorm _
      ≤ η * (((Real.sqrt N)⁻¹ * L₁ * R) * (Real.sqrt n * vecNorm (ntkRes a σ x y W))) :=
          mul_le_mul_of_nonneg_left (hsum.trans
            (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_card_mul_vecNorm _) (by positivity))) hη
    _ = (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm (ntkRes a σ x y W) := by
          rw [div_eq_mul_inv]; ring

/-- **M33 Theorem 1 (Unconditional Finite-Width Smooth-Activation `NTK` Global Convergence)**:
**Du–Zhai–Póczos–Singh (2019)** — ZERO assumed empirical loss bounds!
If `λ_min(K(W₀)) ≥ λ₀ > 0`, `0 < η ≤ 1 / (n L₁² R²)`, and width `N` satisfies the two explicit
thresholds `hW1, hW2`, then for **ALL `t : ℕ` (to `t = ∞`)**:
1. Global exponential residual decay: `‖r(t)‖₂ ≤ (1 - η λ₀ / 4)^t ‖r(0)‖₂`;
2. Uniform-in-`t` weight freezing: `∀ j, ‖W_t j - W₀ j‖₂ ≤ 4 L₁ R √n ‖r(0)‖₂ / (λ₀ √N)`;
3. Uniform-in-`t` NTK freezing: `∀ v, |vᵀ (K(W_t) - K(W₀)) v| ≤ (λ₀ / 2) ‖v‖₂²`;
4. Permanent NTK positivity: `∀ v, (λ₀ / 2) ‖v‖₂² ≤ vᵀ K(W_t) v`. -/
theorem ntk_nonlinear_unconditional_global_exp_conv {N n d : ℕ} (hN : 0 < N) (hn : 0 < n)
    (a : Fin N → ℝ) (ha : ∀ j, (a j) ^ 2 = 1)
    {σ σ' : ℝ → ℝ} {L₁ L₂ R lam₀ η : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hR : 0 ≤ R) (hlam₀ : 0 < lam₀) (hη : 0 < η)
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ' : ∀ z, |σ' z| ≤ L₁) (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (W₀ : Fin N → Fin d → ℝ)
    (hη_ub : η * ((n : ℝ) * L₁ ^ 2 * R ^ 2) ≤ 1)
    (hK₀ : ∀ v : Fin n → ℝ, lam₀ * dotProduct v v ≤ dotProduct v ((ntkGram σ' x W₀).mulVec v))
    (hW1 : 2 * (n : ℝ) * L₁ * L₂ * R ^ 3 *
        (4 * L₁ * R * Real.sqrt n * vecNorm (ntkRes a σ x y W₀) / (lam₀ * Real.sqrt N)) ≤ lam₀ / 2)
    (hW2 : (η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
        vecNorm (ntkRes a σ x y W₀) ≤ lam₀ / 4) :
    let W : ℕ → Fin N → Fin d → ℝ := fun t => (ntkStep η a σ σ' x y)^[t] W₀
    let r₀ := vecNorm (ntkRes a σ x y W₀)
    let ρ := 1 - η * lam₀ / 4
    let Dmax := 4 * L₁ * R * Real.sqrt n * r₀ / (lam₀ * Real.sqrt N)
    ∀ t : ℕ,
      vecNorm (ntkRes a σ x y (W t)) ≤ ρ ^ t * r₀ ∧
      (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax) ∧
      (∀ v : Fin n → ℝ, |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
        (lam₀ / 2) * dotProduct v v) ∧
      (∀ v : Fin n → ℝ, (lam₀ / 2) * dotProduct v v ≤
        dotProduct v ((ntkGram σ' x (W t)).mulVec v)) := by
  intro W r₀ ρ Dmax
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hρ_nn : 0 ≤ ρ := by
    let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
    have he1 : dotProduct e e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hlo0 := hK₀ e; rw [he1, mul_one] at hlo0
    have hhi0 := (ntkGram_psd_and_upper hN hL₁ hR hσ' x hx W₀ e).2; rw [he1, mul_one] at hhi0
    have hle : lam₀ ≤ (n : ℝ) * L₁ ^ 2 * R ^ 2 := hlo0.trans hhi0
    dsimp only [ρ]; nlinarith [hη, hη_ub, hle]
  have hDmax_nn : 0 ≤ Dmax := by
    dsimp only [Dmax, r₀]
    exact div_nonneg (mul_nonneg (by positivity) (vecNorm_nonneg _)) (by positivity)
  -- Key inductive lemma with exact geometric partial sum `s * ∑_{k<t} ρ^k`
  have hind : ∀ t : ℕ,
      vecNorm (ntkRes a σ x y (W t)) ≤ ρ ^ t * r₀ ∧
      (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤
        Dmax * (1 - ρ ^ t)) := by
    intro t
    induction t with
    | zero =>
        simp [W, Dmax, r₀, vecNorm, vecNormSq]
    | succ t ih =>
        obtain ⟨hr_ih, hW_ih⟩ := ih
        have hWt_Dmax : ∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax := fun j =>
          (hW_ih j).trans (by
            have hpow : 0 ≤ ρ ^ t := pow_nonneg hρ_nn t
            nlinarith [hDmax_nn, hpow])
        have hK_pert : ∀ v : Fin n → ℝ,
            |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
              (lam₀ / 2) * dotProduct v v := fun v =>
          (ntkGram_perturbation_bound hN hL₁ hL₂ hR hDmax_nn hσ' hlip x hx (W t) W₀ hWt_Dmax v).trans
            (mul_le_mul_of_nonneg_right hW1 (by rw [← vecNormSq_eq_dot]; exact vecNormSq_nonneg v))
        have hK_lo : ∀ v : Fin n → ℝ,
            (lam₀ / 2) * dotProduct v v ≤ dotProduct v ((ntkGram σ' x (W t)).mulVec v) := by
          intro v
          have hp := (abs_le.mp (hK_pert v)).1
          have hsub : dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v) =
              dotProduct v ((ntkGram σ' x (W t)).mulVec v) -
              dotProduct v ((ntkGram σ' x W₀).mulVec v) := by
            rw [Matrix.sub_mulVec, dotProduct_sub]
          linarith [hK₀ v, hp, hsub]
        have hK_hi : ∀ v : Fin n → ℝ,
            dotProduct v ((ntkGram σ' x (W t)).mulVec v) ≤
              ((n : ℝ) * L₁ ^ 2 * R ^ 2) * dotProduct v v :=
          fun v => (ntkGram_psd_and_upper hN hL₁ hR hσ' x hx (W t) v).2
        have hstep_eq : W (t + 1) = ntkStep η a σ σ' x y (W t) := by
          simp [W, Function.iterate_succ_apply']
        set rt := ntkRes a σ x y (W t)
        set rem : Fin n → ℝ := fun i =>
          ntkRes a σ x y (W (t + 1)) i - ((1 - η • ntkGram σ' x (W t)).mulVec rt) i
        have hdecomp : ntkRes a σ x y (W (t + 1)) =
            (1 - η • ntkGram σ' x (W t)).mulVec rt + rem := by ext i; simp [rem]
        -- Step weight drift for each neuron j
        have hdw_j : ∀ j : Fin N,
            vecNorm (W (t + 1) j - W t j) ≤
              (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt := fun j => by
          rw [hstep_eq]; exact ntkStep_weight_drift hη.le hL₁ hR a ha hσ' x hx y (W t) j
        -- Bound Taylor remainder `rem` entrywise via 1D MVT
        have hrem_i : ∀ i : Fin n,
            |rem i| ≤ (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) / Real.sqrt N) * vecNorm rt ^ 2 := by
          intro i
          have hlin : ((1 - η • ntkGram σ' x (W t)).mulVec rt) i =
              rt i + (Real.sqrt N)⁻¹ * ∑ j : Fin N,
                a j * σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i) := by
            have hlin_j : ∀ j : Fin N,
                dotProduct (W (t + 1) j - W t j) (x i) =
                  -η * (Real.sqrt N)⁻¹ * a j *
                    ∑ i' : Fin n, rt i' * σ' (dotProduct (W t j) (x i')) * dotProduct (x i') (x i) := by
              intro j
              rw [hstep_eq]
              unfold dotProduct ntkStep
              simp only [Pi.sub_apply, sub_sub_cancel_left]
              calc ∑ k : Fin d, (-(η * ∑ i' : Fin n, rt i' *
                      ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W t j) (x i')) * x i' k))) * x i k
                  = -η * (Real.sqrt N)⁻¹ * a j *
                      ∑ i' : Fin n, rt i' * σ' (dotProduct (W t j) (x i')) *
                        ∑ k : Fin d, x i' k * x i k := by
                    have hlhs : ∑ k : Fin d, (-(η * ∑ i' : Fin n, rt i' *
                        ((Real.sqrt N)⁻¹ * a j * σ' (dotProduct (W t j) (x i')) * x i' k))) * x i k =
                        ∑ k : Fin d, ∑ i' : Fin n,
                          -η * (Real.sqrt N)⁻¹ * a j *
                            (rt i' * σ' (dotProduct (W t j) (x i')) * (x i' k * x i k)) := by
                      refine Finset.sum_congr rfl fun k _ => ?_
                      rw [neg_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
                      exact Finset.sum_congr rfl fun i' _ => by ring
                    rw [hlhs, Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl fun i' _ => ?_
                    rw [Finset.mul_sum, Finset.mul_sum]
                _ = _ := rfl
            have hsqN : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg N)
            have hmain : (Real.sqrt N)⁻¹ * ∑ j : Fin N,
                a j * σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i) =
                -(η * ∑ i' : Fin n, ((N : ℝ)⁻¹ * ∑ j : Fin N,
                  σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                    dotProduct (x i) (x i')) * rt i') := by
              have hlhs : (Real.sqrt N)⁻¹ * ∑ j : Fin N,
                  a j * σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i) =
                  ∑ j : Fin N, ∑ i' : Fin n,
                    -(η * (N : ℝ)⁻¹ * (σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                      dotProduct (x i) (x i') * rt i')) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hlin_j j]
                rw [show (Real.sqrt N)⁻¹ * (a j * σ' (dotProduct (W t j) (x i)) *
                    (-η * (Real.sqrt N)⁻¹ * a j *
                      ∑ i' : Fin n, rt i' * σ' (dotProduct (W t j) (x i')) * dotProduct (x i') (x i))) =
                    ((Real.sqrt N)⁻¹ * (a j * σ' (dotProduct (W t j) (x i)) *
                      (-η * (Real.sqrt N)⁻¹ * a j))) *
                      ∑ i' : Fin n, rt i' * σ' (dotProduct (W t j) (x i')) * dotProduct (x i') (x i) by ring]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i' _ => ?_
                have haj : a j ^ 2 = 1 := ha j
                have hdc : dotProduct (x i') (x i) = dotProduct (x i) (x i') := dotProduct_comm _ _
                have hinv : (Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹ = (N : ℝ)⁻¹ := by rw [← mul_inv, hsqN]
                rw [hdc]
                calc ((Real.sqrt N)⁻¹ * (a j * σ' (dotProduct (W t j) (x i)) *
                        (-η * (Real.sqrt N)⁻¹ * a j))) * (rt i' * σ' (dotProduct (W t j) (x i')) * dotProduct (x i) (x i'))
                    = -(η * ((Real.sqrt N)⁻¹ * (Real.sqrt N)⁻¹) * a j ^ 2 *
                        (σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                          dotProduct (x i) (x i') * rt i')) := by ring
                  _ = _ := by rw [hinv, haj]; ring
              rw [hlhs, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i' _ => ?_
              rw [Finset.sum_neg_distrib]
              congr 1
              rw [show η * (((N : ℝ)⁻¹ * ∑ j : Fin N,
                    σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                      dotProduct (x i) (x i')) * rt i') =
                  (η * (N : ℝ)⁻¹ * rt i') * ∑ j : Fin N,
                    σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                      dotProduct (x i) (x i') by ring, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
            have hlhs_eq : ((1 - η • ntkGram σ' x (W t)).mulVec rt) i =
                rt i - η * ∑ i' : Fin n, ((N : ℝ)⁻¹ * ∑ j : Fin N,
                  σ' (dotProduct (W t j) (x i)) * σ' (dotProduct (W t j) (x i')) *
                    dotProduct (x i) (x i')) * rt i' := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
              rfl
            rw [hlhs_eq]
            linarith [hmain]
          have hrem_eq : rem i = (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j *
              (σ (dotProduct (W (t + 1) j) (x i)) - σ (dotProduct (W t j) (x i)) -
                σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i)) := by
            dsimp only [rem]
            rw [hlin]
            have hres_diff : ntkRes a σ x y (W (t + 1)) i - rt i =
                (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j *
                  (σ (dotProduct (W (t + 1) j) (x i)) - σ (dotProduct (W t j) (x i))) := by
              unfold rt ntkRes ntkPred
              rw [sub_sub_sub_cancel_right, ← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ => by ring
            have hrew : (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j *
                (σ (dotProduct (W (t + 1) j) (x i)) - σ (dotProduct (W t j) (x i)) -
                  σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i)) =
                (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j *
                  (σ (dotProduct (W (t + 1) j) (x i)) - σ (dotProduct (W t j) (x i))) -
                (Real.sqrt N)⁻¹ * ∑ j : Fin N, a j *
                  σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i) := by
              rw [← mul_sub, ← Finset.sum_sub_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ => by ring
            linarith [hres_diff, hrew]
          rw [hrem_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg N))]
          have hterm_j : ∀ j : Fin N,
              |a j * (σ (dotProduct (W (t + 1) j) (x i)) - σ (dotProduct (W t j) (x i)) -
                σ' (dotProduct (W t j) (x i)) * dotProduct (W (t + 1) j - W t j) (x i))| ≤
              L₂ * R ^ 2 * ((η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt) ^ 2 := by
            intro j
            have haj : |a j| = 1 := by
              have : |a j| ^ 2 = 1 := by rw [sq_abs]; exact ha j
              nlinarith [abs_nonneg (a j)]
            have hd_eq : dotProduct (W (t + 1) j) (x i) - dotProduct (W t j) (x i) =
                dotProduct (W (t + 1) j - W t j) (x i) := by
              unfold dotProduct; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring
            rw [abs_mul, haj, one_mul, ← hd_eq]
            have hmvt := mvt_taylor1_remainder hL₂ hd hlip
              (dotProduct (W t j) (x i)) (dotProduct (W (t + 1) j) (x i))
            have hdz : |dotProduct (W (t + 1) j) (x i) - dotProduct (W t j) (x i)| ≤
                ((η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt) * R := by
              rw [hd_eq]
              exact (abs_dot_le_vecNorm_mul _ _).trans
                (mul_le_mul (hdw_j j) (hx i) (vecNorm_nonneg _) (mul_nonneg (by positivity) (vecNorm_nonneg rt)))
            have hdz_sq : (dotProduct (W (t + 1) j) (x i) - dotProduct (W t j) (x i)) ^ 2 ≤
                (((η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt) * R) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdz 2
            exact hmvt.trans (by
              have := mul_le_mul_of_nonneg_left hdz_sq hL₂; linarith)
          calc (Real.sqrt N)⁻¹ * |∑ j : Fin N, _|
              ≤ (Real.sqrt N)⁻¹ * ∑ j : Fin N, |_| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (Real.sqrt N)⁻¹ * ∑ _j : Fin N,
                  (L₂ * R ^ 2 * ((η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt) ^ 2) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm_j j) (by positivity)
            _ = (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) / Real.sqrt N) * vecNorm rt ^ 2 := by
                  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  have hsqN : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
                  have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
                  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
                  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hsqn, hsqN]
                  field_simp [hN_ne, hsqrtN_pos.ne']
        have hrem_norm : vecNorm rem ≤ (η * lam₀ / 4) * vecNorm rt := by
          have hsq : vecNorm rem ^ 2 ≤
              ((η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
                vecNorm rt ^ 2) ^ 2 := by
            rw [vecNorm_sq, vecNormSq]
            set c := (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) / Real.sqrt N) * vecNorm rt ^ 2
            have hc_nn : 0 ≤ c := by positivity
            calc ∑ i : Fin n, (rem i) ^ 2
                ≤ ∑ _i : Fin n, c ^ 2 := Finset.sum_le_sum fun i _ => by
                    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hrem_i i) 2
              _ = (n : ℝ) * c ^ 2 := by simp
              _ = (Real.sqrt n * c) ^ 2 := by rw [show (Real.sqrt n * c) ^ 2 = Real.sqrt n ^ 2 * c ^ 2 from mul_pow _ _ 2, Real.sq_sqrt (Nat.cast_nonneg n)]
              _ = ((η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
                    vecNorm rt ^ 2) ^ 2 := by
                    have hmul : (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
                        vecNorm rt ^ 2 = Real.sqrt n * c := by dsimp only [c]; ring
                    rw [hmul]
          have h1 : vecNorm rem ≤
              (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * vecNorm rt ^ 2 :=
            le_of_sq_le_sq hsq (by positivity)
          have hrt_le_r0 : vecNorm rt ≤ r₀ :=
            hr_ih.trans (by
              have hρ_le : ρ ≤ 1 := by dsimp only [ρ]; linarith [mul_pos hη hlam₀]
              have hp : ρ ^ t ≤ 1 := pow_le_one₀ hρ_nn hρ_le
              nlinarith [vecNorm_nonneg (ntkRes a σ x y W₀), hp])
          have h2 : (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
              vecNorm rt ≤ η * lam₀ / 4 := by
            calc _ ≤ (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * r₀ :=
                  mul_le_mul_of_nonneg_left hrt_le_r0 (by positivity)
              _ = η * ((η * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * r₀) := by ring
              _ ≤ η * (lam₀ / 4) := mul_le_mul_of_nonneg_left hW2 hη.le
              _ = η * lam₀ / 4 := by ring
          calc vecNorm rem
              ≤ ((η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) * vecNorm rt) *
                  vecNorm rt := by
                  have hsq' : (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
                      vecNorm rt * vecNorm rt =
                      (η ^ 2 * L₁ ^ 2 * L₂ * R ^ 4 * (n : ℝ) * Real.sqrt n / Real.sqrt N) *
                      vecNorm rt ^ 2 := by ring
                  linarith [h1, hsq']
            _ ≤ (η * lam₀ / 4) * vecNorm rt := mul_le_mul_of_nonneg_right h2 (vecNorm_nonneg rt)
        -- Combine contraction + Taylor remainder!
        have hcontr : vecNorm ((1 - η • ntkGram σ' x (W t)).mulVec rt) ≤
            (1 - η * (lam₀ / 2)) * vecNorm rt :=
          symm_contraction_norm_le (ntkGram σ' x (W t)) (ntkGram_transpose σ' x (W t))
            (by linarith) hη hη_ub hK_lo hK_hi rt
        have hr_succ : vecNorm (ntkRes a σ x y (W (t + 1))) ≤ ρ ^ (t + 1) * r₀ := by
          rw [hdecomp]
          calc vecNorm ((1 - η • ntkGram σ' x (W t)).mulVec rt + rem)
              ≤ vecNorm ((1 - η • ntkGram σ' x (W t)).mulVec rt) + vecNorm rem := vecNorm_add_le _ _
            _ ≤ (1 - η * (lam₀ / 2)) * vecNorm rt + (η * lam₀ / 4) * vecNorm rt :=
                add_le_add hcontr hrem_norm
            _ = ρ * vecNorm rt := by dsimp only [ρ]; ring
            _ ≤ ρ * (ρ ^ t * r₀) := mul_le_mul_of_nonneg_left hr_ih hρ_nn
            _ = ρ ^ (t + 1) * r₀ := by rw [pow_succ']; ring
        have hW_succ : ∀ j : Fin N, vecNorm (W (t + 1) j - W₀ j) ≤ Dmax * (1 - ρ ^ (t + 1)) := by
          intro j
          have htri : W (t + 1) j - W₀ j = (W t j - W₀ j) + (W (t + 1) j - W t j) := by
            ext k; simp [Pi.sub_apply, Pi.add_apply]
          rw [htri]
          have hinc : (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt ≤
              Dmax * (1 - ρ) * ρ ^ t := by
            have heq : Dmax * (1 - ρ) = η * L₁ * R * Real.sqrt n / Real.sqrt N * r₀ := by
              dsimp only [Dmax, ρ]
              field_simp [hlam₀.ne', hsqrtN_pos.ne']
              ring
            rw [heq]
            calc (η * L₁ * R * Real.sqrt n / Real.sqrt N) * vecNorm rt
                ≤ (η * L₁ * R * Real.sqrt n / Real.sqrt N) * (ρ ^ t * r₀) :=
                    mul_le_mul_of_nonneg_left hr_ih (by positivity)
              _ = η * L₁ * R * Real.sqrt n / Real.sqrt N * r₀ * ρ ^ t := by ring
          calc vecNorm ((W t j - W₀ j) + (W (t + 1) j - W t j))
              ≤ vecNorm (W t j - W₀ j) + vecNorm (W (t + 1) j - W t j) := vecNorm_add_le _ _
            _ ≤ Dmax * (1 - ρ ^ t) + Dmax * (1 - ρ) * ρ ^ t := add_le_add (hW_ih j) ((hdw_j j).trans hinc)
            _ = Dmax * (1 - ρ ^ (t + 1)) := by rw [pow_succ]; ring
        exact ⟨hr_succ, hW_succ⟩
  intro t
  obtain ⟨hr_t, hW_t⟩ := hind t
  have hWt_Dmax : ∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ Dmax := fun j =>
    (hW_t j).trans (by nlinarith [hDmax_nn, pow_nonneg hρ_nn t])
  have hKp : ∀ v : Fin n → ℝ,
      |dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v)| ≤
        (lam₀ / 2) * dotProduct v v := fun v =>
    (ntkGram_perturbation_bound hN hL₁ hL₂ hR hDmax_nn hσ' hlip x hx (W t) W₀ hWt_Dmax v).trans
      (mul_le_mul_of_nonneg_right hW1 (by rw [← vecNormSq_eq_dot]; exact vecNormSq_nonneg v))
  refine ⟨hr_t, hWt_Dmax, hKp, fun v => ?_⟩
  have hp := (abs_le.mp (hKp v)).1
  have hsub : dotProduct v ((ntkGram σ' x (W t) - ntkGram σ' x W₀).mulVec v) =
      dotProduct v ((ntkGram σ' x (W t)).mulVec v) - dotProduct v ((ntkGram σ' x W₀).mulVec v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith [hK₀ v, hp, hsub]

/-! ### 2. Nonlinear Multi-Step `μP` Replication Invariance & `W₁` Coupling Grönwall -/

/-- Two-layer nonlinear `μP` prediction `f(z) = (1/N) ∑_j a_j σ(w_jᵀ z)`. -/
noncomputable def mupNLPred {N d : ℕ} (σ : ℝ → ℝ)
    (st : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) (z : Fin d → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, st.1 j * σ (dotProduct (st.2 j) z)

/-- Nonlinear `μP` empirical feature kernel `K_H(i, i') = (1/N) ∑_j σ(w_jᵀ x_i) σ(w_jᵀ x_{i'})`. -/
noncomputable def mupNLFeatGram {N n d : ℕ} (σ : ℝ → ℝ) (x : Fin n → Fin d → ℝ)
    (W : Fin N → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i i' =>
    (N : ℝ)⁻¹ * ∑ j : Fin N, σ (dotProduct (W j) (x i)) * σ (dotProduct (W j) (x i'))

/-- One full-batch GD step of nonlinear `μP` (`η_a = η_W = N η`: `N` cancels per neuron!). -/
noncomputable def mupNLStep {N n d : ℕ} (η : ℝ) (σ σ' : ℝ → ℝ)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (st : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) :
    (Fin N → ℝ) × (Fin N → Fin d → ℝ) :=
  let r : Fin n → ℝ := fun i => mupNLPred σ st (x i) - y i
  (fun j => st.1 j - η * ∑ i : Fin n, r i * σ (dotProduct (st.2 j) (x i)),
   fun j k => st.2 j k - η * ∑ i : Fin n, r i * st.1 j * σ' (dotProduct (st.2 j) (x i)) * x i k)

/-- **M33 Theorem 2 (Exact Width-Replication Invariance for Nonlinear `μP` Across ALL `t : ℕ`)**:
For ANY finite width `N ≥ 1`, ANY replication factor `k ≥ 1`, and ANY nonlinear activation `σ`,
replicating each neuron `k` times (`(j) ↦ (j / k)`) yields **IDENTICAL** per-neuron trajectories,
predictions `f_t(z)`, and feature kernels `K_H(t)` for **ALL `t : ℕ`**! -/
theorem mup_nonlinear_replication_invariance {N k n d : ℕ} (hN : 0 < N) (hk : 0 < k)
    (η : ℝ) (σ σ' : ℝ → ℝ) (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (st₀ : (Fin N → ℝ) × (Fin N → Fin d → ℝ)) :
    let replIdx : Fin (N * k) → Fin N := fun j => ⟨j.val / k, Nat.div_lt_of_lt_mul (by linarith [j.isLt])⟩
    let repl : (Fin N → ℝ) × (Fin N → Fin d → ℝ) →
        (Fin (N * k) → ℝ) × (Fin (N * k) → Fin d → ℝ) :=
      fun st => (fun j => st.1 (replIdx j), fun j => st.2 (replIdx j))
    ∀ t : ℕ,
      (mupNLStep η σ σ' x y)^[t] (repl st₀) = repl ((mupNLStep η σ σ' x y)^[t] st₀) ∧
      (∀ z : Fin d → ℝ,
        mupNLPred σ ((mupNLStep η σ σ' x y)^[t] (repl st₀)) z =
          mupNLPred σ ((mupNLStep η σ σ' x y)^[t] st₀) z) ∧
      mupNLFeatGram σ x ((mupNLStep η σ σ' x y)^[t] (repl st₀)).2 =
        mupNLFeatGram σ x ((mupNLStep η σ σ' x y)^[t] st₀).2 := by
  intro replIdx repl
  have havg : ∀ (g : Fin N → ℝ),
      ((N * k : ℕ) : ℝ)⁻¹ * ∑ j : Fin (N * k), g (replIdx j) = (N : ℝ)⁻¹ * ∑ j : Fin N, g j := by
    intro g
    have hsum : ∑ j : Fin (N * k), g (replIdx j) = (k : ℝ) * ∑ j : Fin N, g j := by
      have hbij : ∑ j : Fin (N * k), g (replIdx j) =
          ∑ p : Fin N × Fin k, g p.1 := by
        refine Fintype.sum_equiv
          { toFun := fun j => (replIdx j, ⟨j.val % k, Nat.mod_lt _ hk⟩)
            invFun := fun p => ⟨p.1.val * k + p.2.val, by
              have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
            left_inv := fun j => Fin.ext (by
              dsimp only [replIdx]; have := Nat.div_add_mod j.val k; linarith)
            right_inv := fun p => Prod.ext
              (Fin.ext (by
                dsimp only [replIdx]
                rw [Nat.mul_comm p.1.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.isLt, add_zero]))
              (Fin.ext (by
                dsimp only
                rw [Nat.mul_comm p.1.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt])) }
          _ _ (fun j => rfl)
      rw [hbij, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [hsum, Nat.cast_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hN_ne, hk_ne]
  have hpred_eq : ∀ st z, mupNLPred σ (repl st) z = mupNLPred σ st z := fun st z => by
    unfold mupNLPred; exact havg (fun j => st.1 j * σ (dotProduct (st.2 j) z))
  have hcomm : ∀ st, mupNLStep η σ σ' x y (repl st) = repl (mupNLStep η σ σ' x y st) := by
    intro st
    ext j c
    · simp only [mupNLStep, repl, hpred_eq]
    · simp only [mupNLStep, repl, hpred_eq]
  have hind : ∀ t : ℕ, (mupNLStep η σ σ' x y)^[t] (repl st₀) =
      repl ((mupNLStep η σ σ' x y)^[t] st₀) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm]
  intro t
  refine ⟨hind t, fun z => by rw [hind t, hpred_eq], ?_⟩
  rw [hind t]
  ext i i'
  exact havg (fun j => σ (dotProduct ((((mupNLStep η σ σ' x y)^[t] st₀).2) j) (x i)) *
    σ (dotProduct ((((mupNLStep η σ σ' x y)^[t] st₀).2) j) (x i')))

/-- Discrete `W₁` transport distance between two finite-width neuron states under coupling `π`. -/
noncomputable def couplingDist {N₁ N₂ d : ℕ} (π : Fin N₁ → Fin N₂ → ℝ)
    (st₁ : (Fin N₁ → ℝ) × (Fin N₁ → Fin d → ℝ))
    (st₂ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ)) : ℝ :=
  ∑ j : Fin N₁, ∑ l : Fin N₂, π j l * (|st₁.1 j - st₂.1 l| + vecNorm (st₁.2 j - st₂.2 l))

/-- **M33 Theorem 3 (Nonlinear Multi-Step `μP` `W₁` Coupling Grönwall Stability)**:
For **ANY** two finite widths `N₁, N₂ ≥ 1`, **ANY** nonnegative coupling matrix `π` with uniform
marginals, and **ANY** bounded smooth activation `σ` (`|σ| ≤ B_σ, |σ'| ≤ L₁, L₂`-smooth),
if readouts remain bounded by `A` up to step `T`, then for ALL `t ≤ T`:
- `D_t ≤ (1 + η C)^t D_0 ≤ exp(η C t) D_0`,
- `|f¹_t(x_i) - f²_t(x_i)| ≤ max B_σ (A L₁ R) · exp(η C t) D_0`,
with explicit width-independent constant `C`! -/
theorem mup_nonlinear_w1_coupling_gronwall {N₁ N₂ n d T : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (π : Fin N₁ → Fin N₂ → ℝ)
    (hπ_nn : ∀ j l, 0 ≤ π j l)
    (hπ_l : ∀ j : Fin N₁, ∑ l : Fin N₂, π j l = (N₁ : ℝ)⁻¹)
    (hπ_r : ∀ l : Fin N₂, ∑ j : Fin N₁, π j l = (N₂ : ℝ)⁻¹)
    {η B_σ L₁ L₂ R Y A : ℝ}
    (hη : 0 ≤ η) (hB : 0 ≤ B_σ) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hR : 0 ≤ R) (hY : 0 ≤ Y) (hA : 0 ≤ A)
    {σ σ' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt σ (σ' z) z)
    (hσ_b : ∀ z, |σ z| ≤ B_σ) (hσ' : ∀ z, |σ' z| ≤ L₁)
    (hlip : ∀ z₁ z₂, |σ' z₁ - σ' z₂| ≤ L₂ * |z₁ - z₂|)
    (x : Fin n → Fin d → ℝ) (hx : ∀ i, vecNorm (x i) ≤ R)
    (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ Y)
    (st₁₀ : (Fin N₁ → ℝ) × (Fin N₁ → Fin d → ℝ))
    (st₂₀ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ))
    (hbd₁ : ∀ t < T, ∀ j : Fin N₁, |((mupNLStep η σ σ' x y)^[t] st₁₀).1 j| ≤ A)
    (hbd₂ : ∀ t < T, ∀ l : Fin N₂, |((mupNLStep η σ σ' x y)^[t] st₂₀).1 l| ≤ A) :
    let st₁ := fun t => (mupNLStep η σ σ' x y)^[t] st₁₀
    let st₂ := fun t => (mupNLStep η σ σ' x y)^[t] st₂₀
    let Kr := A * B_σ + Y
    let Mf := max B_σ (A * L₁ * R)
    let C := (n : ℝ) * ((B_σ + R * A * L₁) * Mf + max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂))
    ∀ t ≤ T,
      couplingDist π (st₁ t) (st₂ t) ≤ Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ ∧
      (t < T → ∀ i : Fin n,
        |mupNLPred σ (st₁ t) (x i) - mupNLPred σ (st₂ t) (x i)| ≤
          Mf * Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀) := by
  intro st₁ st₂ Kr Mf C
  have hKr_nn : 0 ≤ Kr := by dsimp only [Kr]; positivity
  have hMf_nn : 0 ≤ Mf := le_trans hB (le_max_left _ _)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hπ_tot : ∑ j : Fin N₁, ∑ l : Fin N₂, π j l = 1 := by
    simp_rw [hπ_l]; simp [Nat.cast_ne_zero.mpr hN₁.ne']
  have hpred_diff : ∀ s₁ s₂ (i : Fin n),
      (∀ j, |s₁.1 j| ≤ A) →
      |mupNLPred σ s₁ (x i) - mupNLPred σ s₂ (x i)| ≤ Mf * couplingDist π s₁ s₂ := by
    intro s₁ s₂ i hs₁
    have hdiff_eq : mupNLPred σ s₁ (x i) - mupNLPred σ s₂ (x i) =
        ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
          (s₁.1 j * σ (dotProduct (s₁.2 j) (x i)) - s₂.1 l * σ (dotProduct (s₂.2 l) (x i))) := by
      unfold mupNLPred
      have h1 : (N₁ : ℝ)⁻¹ * ∑ j : Fin N₁, s₁.1 j * σ (dotProduct (s₁.2 j) (x i)) =
          ∑ j : Fin N₁, ∑ l : Fin N₂, π j l * (s₁.1 j * σ (dotProduct (s₁.2 j) (x i))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hπ_l]
      have h2 : (N₂ : ℝ)⁻¹ * ∑ l : Fin N₂, s₂.1 l * σ (dotProduct (s₂.2 l) (x i)) =
          ∑ j : Fin N₁, ∑ l : Fin N₂, π j l * (s₂.1 l * σ (dotProduct (s₂.2 l) (x i))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul, hπ_r]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [hdiff_eq]
    calc |∑ j : Fin N₁, ∑ l : Fin N₂, _|
        ≤ ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
            |s₁.1 j * σ (dotProduct (s₁.2 j) (x i)) - s₂.1 l * σ (dotProduct (s₂.2 l) (x i))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [abs_mul, abs_of_nonneg (hπ_nn j l)]
      _ ≤ ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
            (Mf * (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l))) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left ?_ (hπ_nn j l)
          have hσ_lip : |σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i))| ≤
              L₁ * R * vecNorm (s₁.2 j - s₂.2 l) := by
            have hd_eq : dotProduct (s₁.2 j) (x i) - dotProduct (s₂.2 l) (x i) =
                dotProduct (s₁.2 j - s₂.2 l) (x i) := by
              unfold dotProduct; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring
            calc _ ≤ L₁ * |dotProduct (s₁.2 j) (x i) - dotProduct (s₂.2 l) (x i)| :=
                  abs_mul_le_of_deriv_bound hd hσ' _ _
              _ ≤ L₁ * (vecNorm (s₁.2 j - s₂.2 l) * R) := by
                  rw [hd_eq]; exact mul_le_mul_of_nonneg_left
                    ((abs_dot_le_vecNorm_mul _ _).trans
                      (mul_le_mul_of_nonneg_left (hx i) (vecNorm_nonneg _))) hL₁
              _ = L₁ * R * vecNorm (s₁.2 j - s₂.2 l) := by ring
          calc |s₁.1 j * σ (dotProduct (s₁.2 j) (x i)) - s₂.1 l * σ (dotProduct (s₂.2 l) (x i))|
              = |(s₁.1 j - s₂.1 l) * σ (dotProduct (s₂.2 l) (x i)) +
                  s₁.1 j * (σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i)))| := by
                congr 1; ring
            _ ≤ |s₁.1 j - s₂.1 l| * |σ (dotProduct (s₂.2 l) (x i))| +
                  |s₁.1 j| * |σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i))| := by
                refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
            _ ≤ |s₁.1 j - s₂.1 l| * B_σ + A * (L₁ * R * vecNorm (s₁.2 j - s₂.2 l)) :=
                add_le_add (mul_le_mul_of_nonneg_left (hσ_b _) (abs_nonneg _))
                  (mul_le_mul (hs₁ j) hσ_lip (abs_nonneg _) hA)
            _ ≤ Mf * (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l)) := by
                have h1 : B_σ ≤ Mf := le_max_left _ _
                have h2 : A * L₁ * R ≤ Mf := le_max_right _ _
                nlinarith [abs_nonneg (s₁.1 j - s₂.1 l), vecNorm_nonneg (s₁.2 j - s₂.2 l), h1, h2]
      _ = Mf * couplingDist π s₁ s₂ := by
          unfold couplingDist; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hres_bound : ∀ (s₂ : (Fin N₂ → ℝ) × (Fin N₂ → Fin d → ℝ)) (i : Fin n),
      (∀ l, |s₂.1 l| ≤ A) → |mupNLPred σ s₂ (x i) - y i| ≤ Kr := by
    intro s₂ i hs₂
    have hf : |mupNLPred σ s₂ (x i)| ≤ A * B_σ := by
      unfold mupNLPred
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N₂))]
      have hN₂_ne : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₂.ne'
      calc (N₂ : ℝ)⁻¹ * |∑ l : Fin N₂, s₂.1 l * σ (dotProduct (s₂.2 l) (x i))|
          ≤ (N₂ : ℝ)⁻¹ * ∑ l : Fin N₂, |s₂.1 l| * |σ (dotProduct (s₂.2 l) (x i))| :=
              mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun l _ => by rw [abs_mul])) (by positivity)
        _ ≤ (N₂ : ℝ)⁻¹ * ∑ _l : Fin N₂, (A * B_σ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
                mul_le_mul (hs₂ l) (hσ_b _) (abs_nonneg _) hA) (by positivity)
        _ = A * B_σ := by simp; field_simp [hN₂_ne]
    exact (abs_sub _ _).trans (add_le_add hf (hy i))
  have hstep_le : ∀ t < T,
      couplingDist π (st₁ (t + 1)) (st₂ (t + 1)) ≤ (1 + η * C) * couplingDist π (st₁ t) (st₂ t) := by
    intro t ht
    set s₁ := st₁ t
    set s₂ := st₂ t
    set D := couplingDist π s₁ s₂
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (hπ_nn j l) (add_nonneg (abs_nonneg _) (vecNorm_nonneg _))
    have hst1_eq : st₁ (t + 1) = mupNLStep η σ σ' x y s₁ := by simp [st₁, s₁, Function.iterate_succ_apply']
    have hst2_eq : st₂ (t + 1) = mupNLStep η σ σ' x y s₂ := by simp [st₂, s₂, Function.iterate_succ_apply']
    rw [hst1_eq, hst2_eq]
    have hpt : ∀ j l,
        |(mupNLStep η σ σ' x y s₁).1 j - (mupNLStep η σ σ' x y s₂).1 l| +
        vecNorm ((mupNLStep η σ σ' x y s₁).2 j - (mupNLStep η σ σ' x y s₂).2 l) ≤
        (η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D +
        (1 + η * (n : ℝ) * max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂)) *
          (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l)) := by
      intro j l
      set dw := vecNorm (s₁.2 j - s₂.2 l)
      set da := |s₁.1 j - s₂.1 l|
      have hdz : ∀ i : Fin n, |dotProduct (s₁.2 j) (x i) - dotProduct (s₂.2 l) (x i)| ≤ R * dw := by
        intro i
        have heq : dotProduct (s₁.2 j) (x i) - dotProduct (s₂.2 l) (x i) =
            dotProduct (s₁.2 j - s₂.2 l) (x i) := by
          unfold dotProduct; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply]; ring
        rw [heq]
        exact (abs_dot_le_vecNorm_mul _ _).trans (by
          calc dw * vecNorm (x i) ≤ dw * R := mul_le_mul_of_nonneg_left (hx i) (vecNorm_nonneg _)
            _ = R * dw := by ring)
      have ha_step : |(mupNLStep η σ σ' x y s₁).1 j - (mupNLStep η σ σ' x y s₂).1 l| ≤
          da + η * ((n : ℝ) * (B_σ * Mf * D + Kr * L₁ * R * dw)) := by
        dsimp only [mupNLStep]
        have hrew : (s₁.1 j - η * ∑ i : Fin n, (mupNLPred σ s₁ (x i) - y i) * σ (dotProduct (s₁.2 j) (x i))) -
            (s₂.1 l - η * ∑ i : Fin n, (mupNLPred σ s₂ (x i) - y i) * σ (dotProduct (s₂.2 l) (x i))) =
            (s₁.1 j - s₂.1 l) - η * ∑ i : Fin n,
              ((mupNLPred σ s₁ (x i) - y i) * σ (dotProduct (s₁.2 j) (x i)) -
               (mupNLPred σ s₂ (x i) - y i) * σ (dotProduct (s₂.2 l) (x i))) := by
          have hs := (Finset.sum_sub_distrib
            (s := Finset.univ)
            (f := fun i : Fin n => (mupNLPred σ s₁ (x i) - y i) * σ (dotProduct (s₁.2 j) (x i)))
            (g := fun i : Fin n => (mupNLPred σ s₂ (x i) - y i) * σ (dotProduct (s₂.2 l) (x i)))).symm
          linarith [congrArg (η * ·) hs]
        rw [hrew]
        refine (abs_sub _ _).trans (add_le_add (le_refl da) ?_)
        rw [abs_mul, abs_of_nonneg hη]
        refine mul_le_mul_of_nonneg_left ?_ hη
        calc |∑ i : Fin n, _| ≤ ∑ i : Fin n, |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, (B_σ * Mf * D + Kr * L₁ * R * dw) := Finset.sum_le_sum fun i _ => by
              set r1 := mupNLPred σ s₁ (x i) - y i
              set r2 := mupNLPred σ s₂ (x i) - y i
              have hdr : |r1 - r2| ≤ Mf * D := by
                rw [show r1 - r2 = mupNLPred σ s₁ (x i) - mupNLPred σ s₂ (x i) by dsimp only [r1, r2]; ring]
                exact hpred_diff s₁ s₂ i (hbd₁ t ht)
              have hr2 : |r2| ≤ Kr := hres_bound s₂ i (hbd₂ t ht)
              have hds : |σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i))| ≤ L₁ * R * dw :=
                (abs_mul_le_of_deriv_bound hd hσ' _ _).trans (by
                  have := mul_le_mul_of_nonneg_left (hdz i) hL₁; linarith)
              calc |r1 * σ (dotProduct (s₁.2 j) (x i)) - r2 * σ (dotProduct (s₂.2 l) (x i))|
                  = |(r1 - r2) * σ (dotProduct (s₁.2 j) (x i)) +
                      r2 * (σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i)))| := by
                    congr 1; ring
                _ ≤ |r1 - r2| * |σ (dotProduct (s₁.2 j) (x i))| +
                      |r2| * |σ (dotProduct (s₁.2 j) (x i)) - σ (dotProduct (s₂.2 l) (x i))| :=
                    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
                _ ≤ (Mf * D) * B_σ + Kr * (L₁ * R * dw) :=
                    add_le_add (mul_le_mul hdr (hσ_b _) (abs_nonneg _) (mul_nonneg hMf_nn hD_nn))
                      (mul_le_mul hr2 hds (abs_nonneg _) hKr_nn)
                _ = B_σ * Mf * D + Kr * L₁ * R * dw := by ring
          _ = (n : ℝ) * (B_σ * Mf * D + Kr * L₁ * R * dw) := by simp; ring
      have hw_step : vecNorm ((mupNLStep η σ σ' x y s₁).2 j - (mupNLStep η σ σ' x y s₂).2 l) ≤
          dw + η * ((n : ℝ) * (R * A * L₁ * Mf * D + R * Kr * L₁ * da + R ^ 2 * Kr * A * L₂ * dw)) := by
        dsimp only [mupNLStep]
        have hrew : ((fun k => s₁.2 j k - η * ∑ i : Fin n,
              (mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) * x i k) -
            (fun k => s₂.2 l k - η * ∑ i : Fin n,
              (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i)) * x i k)) =
            (s₁.2 j - s₂.2 l) + (-η) • (fun k => ∑ i : Fin n,
              ((mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) -
               (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i))) • x i k) := by
          ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hs := (Finset.sum_sub_distrib
            (s := Finset.univ)
            (f := fun i : Fin n => (mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) * x i k)
            (g := fun i : Fin n => (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i)) * x i k)).symm
          have hr : ∑ i : Fin n, ((mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) * x i k -
              (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i)) * x i k) =
              ∑ i : Fin n, ((mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) -
              (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i))) * x i k :=
            Finset.sum_congr rfl fun i _ => by ring
          linarith [congrArg (η * ·) (hs.trans hr)]
        rw [hrew]
        refine (vecNorm_add_le _ _).trans (add_le_add (le_refl dw) ?_)
        rw [vecNorm_smul, abs_neg, abs_of_nonneg hη]
        refine mul_le_mul_of_nonneg_left ?_ hη
        let termW : Fin n → Fin d → ℝ := fun i =>
          ((mupNLPred σ s₁ (x i) - y i) * s₁.1 j * σ' (dotProduct (s₁.2 j) (x i)) -
           (mupNLPred σ s₂ (x i) - y i) * s₂.1 l * σ' (dotProduct (s₂.2 l) (x i))) • x i
        calc vecNorm (fun k => ∑ i : Fin n, termW i k)
            ≤ ∑ i : Fin n, vecNorm (termW i) := vecNorm_sum_le Finset.univ termW
          _ ≤ ∑ _i : Fin n, (R * A * L₁ * Mf * D + R * Kr * L₁ * da + R ^ 2 * Kr * A * L₂ * dw) := by
              refine Finset.sum_le_sum fun i _ => ?_
              dsimp only [termW]; rw [vecNorm_smul]
              set r1 := mupNLPred σ s₁ (x i) - y i
              set r2 := mupNLPred σ s₂ (x i) - y i
              set g1 := σ' (dotProduct (s₁.2 j) (x i))
              set g2 := σ' (dotProduct (s₂.2 l) (x i))
              have hdr : |r1 - r2| ≤ Mf * D := by
                rw [show r1 - r2 = mupNLPred σ s₁ (x i) - mupNLPred σ s₂ (x i) by dsimp only [r1, r2]; ring]
                exact hpred_diff s₁ s₂ i (hbd₁ t ht)
              have hr2 : |r2| ≤ Kr := hres_bound s₂ i (hbd₂ t ht)
              have hdg : |g1 - g2| ≤ L₂ * R * dw :=
                (hlip _ _).trans (by have := mul_le_mul_of_nonneg_left (hdz i) hL₂; linarith)
              have hcoef : |r1 * s₁.1 j * g1 - r2 * s₂.1 l * g2| ≤
                  A * L₁ * Mf * D + Kr * L₁ * da + R * Kr * A * L₂ * dw := by
                calc |r1 * s₁.1 j * g1 - r2 * s₂.1 l * g2|
                    = |((r1 - r2) * s₁.1 j * g1 + r2 * (s₁.1 j - s₂.1 l) * g1) +
                        r2 * s₂.1 l * (g1 - g2)| := by congr 1; ring
                  _ ≤ |(r1 - r2) * s₁.1 j * g1| + |r2 * (s₁.1 j - s₂.1 l) * g1| +
                        |r2 * s₂.1 l * (g1 - g2)| :=
                      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
                  _ = |r1 - r2| * |s₁.1 j| * |g1| + |r2| * da * |g1| +
                        |r2| * |s₂.1 l| * |g1 - g2| := by
                      simp only [abs_mul, da]
                  _ ≤ (Mf * D) * A * L₁ + Kr * da * L₁ + Kr * A * (L₂ * R * dw) := by
                      have hda_nn : 0 ≤ da := abs_nonneg _
                      have ht1 : |r1 - r2| * |s₁.1 j| * |g1| ≤ (Mf * D) * A * L₁ :=
                        mul_le_mul (mul_le_mul hdr (hbd₁ t ht j) (abs_nonneg _) (mul_nonneg hMf_nn hD_nn))
                          (hσ' _) (abs_nonneg _) (mul_nonneg (mul_nonneg hMf_nn hD_nn) hA)
                      have ht2 : |r2| * da * |g1| ≤ Kr * da * L₁ :=
                        mul_le_mul (mul_le_mul_of_nonneg_right hr2 hda_nn)
                          (hσ' _) (abs_nonneg _) (mul_nonneg hKr_nn hda_nn)
                      have ht3 : |r2| * |s₂.1 l| * |g1 - g2| ≤ Kr * A * (L₂ * R * dw) :=
                        mul_le_mul (mul_le_mul hr2 (hbd₂ t ht l) (abs_nonneg _) hKr_nn)
                          hdg (abs_nonneg _) (mul_nonneg hKr_nn hA)
                      linarith [ht1, ht2, ht3]
                  _ = A * L₁ * Mf * D + Kr * L₁ * da + R * Kr * A * L₂ * dw := by ring
              calc |r1 * s₁.1 j * g1 - r2 * s₂.1 l * g2| * vecNorm (x i)
                  ≤ (A * L₁ * Mf * D + Kr * L₁ * da + R * Kr * A * L₂ * dw) * R :=
                    mul_le_mul hcoef (hx i) (vecNorm_nonneg _) (by have := abs_nonneg (s₁.1 j - s₂.1 l); have := vecNorm_nonneg (s₁.2 j - s₂.2 l); positivity)
                _ = R * A * L₁ * Mf * D + R * Kr * L₁ * da + R ^ 2 * Kr * A * L₂ * dw := by ring
          _ = (n : ℝ) * (R * A * L₁ * Mf * D + R * Kr * L₁ * da + R ^ 2 * Kr * A * L₂ * dw) := by simp; ring
      have hmax1 : R * Kr * L₁ ≤ max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂) := le_max_left _ _
      have hmax2 : Kr * L₁ * R + R ^ 2 * Kr * A * L₂ ≤
          max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂) := le_max_right _ _
      have hda_nn : 0 ≤ da := abs_nonneg _
      have hdw_nn : 0 ≤ dw := vecNorm_nonneg _
      have hηn : 0 ≤ η * (n : ℝ) := by positivity
      calc |(mupNLStep η σ σ' x y s₁).1 j - (mupNLStep η σ σ' x y s₂).1 l| +
              vecNorm ((mupNLStep η σ σ' x y s₁).2 j - (mupNLStep η σ σ' x y s₂).2 l)
          ≤ (η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D + (da + dw) +
              (η * (n : ℝ)) * ((R * Kr * L₁) * da + (Kr * L₁ * R + R ^ 2 * Kr * A * L₂) * dw) := by
              linarith [ha_step, hw_step]
        _ ≤ (η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D +
              (1 + η * (n : ℝ) * max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂)) * (da + dw) := by
              have h1 := mul_le_mul_of_nonneg_right hmax1 hda_nn
              have h2 := mul_le_mul_of_nonneg_right hmax2 hdw_nn
              have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hηn
              linarith [h3]
    unfold couplingDist
    calc ∑ j : Fin N₁, ∑ l : Fin N₂, π j l * _
        ≤ ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
            ((η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D +
             (1 + η * (n : ℝ) * max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂)) *
               (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l))) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hpt j l) (hπ_nn j l)
      _ = (η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D * (∑ j : Fin N₁, ∑ l : Fin N₂, π j l) +
          (1 + η * (n : ℝ) * max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂)) * D := by
          set β := (η * (n : ℝ) * (B_σ + R * A * L₁) * Mf) * D
          set α := 1 + η * (n : ℝ) * max (R * Kr * L₁) (Kr * L₁ * R + R ^ 2 * Kr * A * L₂)
          have hsum_split : ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
              (β + α * (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l))) =
              (∑ j : Fin N₁, ∑ l : Fin N₂, π j l * β) +
              (∑ j : Fin N₁, ∑ l : Fin N₂, π j l * (α * (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l)))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => by ring
          rw [hsum_split]
          congr 1
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          · rw [show D = ∑ j : Fin N₁, ∑ l : Fin N₂, π j l *
                (|s₁.1 j - s₂.1 l| + vecNorm (s₁.2 j - s₂.2 l)) from rfl, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = (1 + η * C) * D := by rw [hπ_tot]; dsimp only [C]; ring
  have hind : ∀ t ≤ T, couplingDist π (st₁ t) (st₂ t) ≤ Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ := by
    intro t
    induction t with
    | zero => intro _; simp [st₁, st₂]
    | succ t ih =>
        intro ht
        have hstep := hstep_le t (Nat.lt_of_succ_le ht)
        have h1 : 1 + η * C ≤ Real.exp (η * C) := by linarith [Real.add_one_le_exp (η * C)]
        have hD_nn : 0 ≤ couplingDist π (st₁ t) (st₂ t) :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
            mul_nonneg (hπ_nn j l) (add_nonneg (abs_nonneg _) (vecNorm_nonneg _))
        calc couplingDist π (st₁ (t + 1)) (st₂ (t + 1))
            ≤ (1 + η * C) * couplingDist π (st₁ t) (st₂ t) := hstep
          _ ≤ Real.exp (η * C) * (Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀) :=
              mul_le_mul h1 (ih (Nat.le_of_succ_le ht)) hD_nn (Real.exp_pos _).le
          _ = Real.exp (η * C * ((t + 1 : ℕ) : ℝ)) * couplingDist π st₁₀ st₂₀ := by
              rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  intro t ht
  refine ⟨hind t ht, fun hlt i => ?_⟩
  calc |mupNLPred σ (st₁ t) (x i) - mupNLPred σ (st₂ t) (x i)|
      ≤ Mf * couplingDist π (st₁ t) (st₂ t) := hpred_diff (st₁ t) (st₂ t) i (hbd₁ t hlt)
    _ ≤ Mf * (Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀) :=
        mul_le_mul_of_nonneg_left (hind t ht) hMf_nn
    _ = Mf * Real.exp (η * C * t) * couplingDist π st₁₀ st₂₀ := by ring

/-! ### 3. Concrete `tanh` `NTK` vs `μP` Separation Witness -/

/-- Exact `tanh` derivative `sech² z = (cosh z)⁻¹ ^ 2`, global bounds `|tanh| ≤ 1`, `|sech²| ≤ 1`,
and global `2`-Lipschitzness of `sech²`. -/
lemma tanh_smooth_bounds :
    (∀ z : ℝ, HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z) ∧
    (∀ z : ℝ, |Real.tanh z| ≤ 1) ∧
    (∀ z : ℝ, |(Real.cosh z)⁻¹ ^ 2| ≤ 1) ∧
    (∀ z₁ z₂ : ℝ, |(Real.cosh z₁)⁻¹ ^ 2 - (Real.cosh z₂)⁻¹ ^ 2| ≤ 2 * |z₁ - z₂|) := by
  have hcosh_ge : ∀ z : ℝ, 1 ≤ Real.cosh z := Real.one_le_cosh
  have hd : ∀ z : ℝ, HasDerivAt Real.tanh ((Real.cosh z)⁻¹ ^ 2) z := fun z => by
    have hc : Real.cosh z ≠ 0 := (by linarith [hcosh_ge z] : 0 < Real.cosh z).ne'
    have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [hfn]
    refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hc).congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq z
    field_simp [hc]; linarith [hid]
  have hsech_bd : ∀ z : ℝ, |(Real.cosh z)⁻¹ ^ 2| ≤ 1 := fun z => by
    have hp : 0 < (Real.cosh z)⁻¹ := inv_pos.mpr (by linarith [hcosh_ge z])
    have hle : (Real.cosh z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hcosh_ge z)
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hp, hle]
  have htanh_bd : ∀ z : ℝ, |Real.tanh z| ≤ 1 := fun z => by
    have hsq : Real.tanh z ^ 2 = 1 - (Real.cosh z)⁻¹ ^ 2 := by
      have hc : Real.cosh z ≠ 0 := (by linarith [hcosh_ge z] : 0 < Real.cosh z).ne'
      have hid := Real.cosh_sq_sub_sinh_sq z
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc]; linarith [hid]
    have hle : Real.tanh z ^ 2 ≤ 1 := by linarith [sq_nonneg (Real.cosh z)⁻¹]
    exact abs_le.mpr ⟨by nlinarith [hle], by nlinarith [hle]⟩
  have hd2 : ∀ z : ℝ, HasDerivAt (fun t : ℝ => (Real.cosh t)⁻¹ ^ 2)
      (-2 * Real.tanh z * (Real.cosh z)⁻¹ ^ 2) z := fun z => by
    have hc : Real.cosh z ≠ 0 := (by linarith [hcosh_ge z] : 0 < Real.cosh z).ne'
    have h1 := ((Real.hasDerivAt_cosh z).inv hc).pow 2
    refine h1.congr_deriv ?_
    change ↑2 * (Real.cosh z)⁻¹ ^ (2 - 1) * (-Real.sinh z / Real.cosh z ^ 2) = _
    rw [Real.tanh_eq_sinh_div_cosh]; norm_num; field_simp [hc]
  have hlip : ∀ z₁ z₂ : ℝ, |(Real.cosh z₁)⁻¹ ^ 2 - (Real.cosh z₂)⁻¹ ^ 2| ≤ 2 * |z₁ - z₂| := fun z₁ z₂ => by
    have hbd2 : ∀ z : ℝ, |-2 * Real.tanh z * (Real.cosh z)⁻¹ ^ 2| ≤ 2 := fun z => by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [htanh_bd z, hsech_bd z, abs_nonneg (Real.tanh z), abs_nonneg ((Real.cosh z)⁻¹ ^ 2)]
    have := abs_mul_le_of_deriv_bound hd2 hbd2 z₂ z₁
    simpa [abs_sub_comm] using this
  exact ⟨hd, htanh_bd, hsech_bd, hlip⟩

/-- **M33 Quantitative `tanh` `NTK` vs `μP` Separation Witness (`d = 1, n = 1, x = 1, y = 1, η = 1/2`)**:
1. **Unconditional `NTK`** (ALL widths `N ≥ 1024`, zero assumed loss bounds!):
   - `|r(t)| ≤ (7/8)^t` for ALL `t : ℕ` (exponential convergence to `0`);
   - `∀ j, |w_j(t) - w_j(0)| ≤ 4 / √N` uniformly for ALL `t : ℕ` (vanishing `O(1/√N)` feature change!);
2. **Nonlinear `μP`** (ALL widths `N ≥ 1`, `a_j(0) = 1, w_j(0) = 0, η = 1/2`):
   - Step 1 gives `w_j(1) = 1/2` and **feature kernel jump `K_H(1) - K_H(0) = tanh(1/2)² > 1/9`**
     independent of `N`! -/
theorem m33_ntk_vs_mup_tanh_witness :
    (∀ (N : ℕ), 1024 ≤ N →
      let W₀ : Fin N → Fin 1 → ℝ := fun _ _ => 0
      let a : Fin N → ℝ := fun _ => 1
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let W : ℕ → Fin N → Fin 1 → ℝ :=
        fun t => (ntkStep (1 / 2) a Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y)^[t] W₀
      ∀ t : ℕ,
        vecNorm (ntkRes a Real.tanh x y (W t)) ≤ (7 / 8 : ℝ) ^ t ∧
        (∀ j : Fin N, vecNorm (W t j - W₀ j) ≤ 4 / Real.sqrt N)) ∧
    (∀ (N : ℕ), 0 < N →
      let st₀ : (Fin N → ℝ) × (Fin N → Fin 1 → ℝ) := (fun _ => 1, fun _ _ => 0)
      let x : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
      let y : Fin 1 → ℝ := fun _ => 1
      let st₁ := mupNLStep (1 / 2) Real.tanh (fun z => (Real.cosh z)⁻¹ ^ 2) x y st₀
      (∀ j : Fin N, st₁.2 j 0 = 1 / 2) ∧
      mupNLFeatGram Real.tanh x st₀.2 0 0 = 0 ∧
      1 / 9 < mupNLFeatGram Real.tanh x st₁.2 0 0) := by
  obtain ⟨hd, _, hsech, hlip⟩ := tanh_smooth_bounds
  constructor
  · intro N hN1024 W₀ a x y W
    have hN : 0 < N := by omega
    have hsqrtN_ge : (32 : ℝ) ≤ Real.sqrt N := by
      rw [show (32 : ℝ) = Real.sqrt 1024 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hN1024)
    have hsqrtN_pos : 0 < Real.sqrt N := by linarith
    have hx : ∀ i : Fin 1, vecNorm (x i) ≤ 1 := fun i => by
      simp [vecNorm, vecNormSq, x]
    have hr₀ : vecNorm (ntkRes a Real.tanh x y W₀) = 1 := by
      simp [vecNorm, vecNormSq, ntkRes, ntkPred, W₀, a, x, y]
    have hK₀ : ∀ v : Fin 1 → ℝ, (1 : ℝ) * dotProduct v v ≤
        dotProduct v ((ntkGram (fun z => (Real.cosh z)⁻¹ ^ 2) x W₀).mulVec v) := by
      intro v
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      simp [ntkGram, W₀, x, dotProduct, Matrix.mulVec, hN_ne]
    have hW1 : 2 * (1 : ℝ) * 1 * 2 * 1 ^ 3 *
        (4 * 1 * 1 * Real.sqrt (1 : ℕ) * vecNorm (ntkRes a Real.tanh x y W₀) / (1 * Real.sqrt N)) ≤
        1 / 2 := by
      rw [hr₀]; simp only [Nat.cast_one, Real.sqrt_one, mul_one, one_pow, one_mul]
      rw [show 2 * 2 * (4 / Real.sqrt N) = 16 / Real.sqrt N by ring, div_le_iff₀ hsqrtN_pos]
      linarith
    have hW2 : ((1 / 2 : ℝ) * 1 ^ 2 * 2 * 1 ^ 4 * (1 : ℝ) * Real.sqrt (1 : ℕ) / Real.sqrt N) *
        vecNorm (ntkRes a Real.tanh x y W₀) ≤ 1 / 4 := by
      rw [hr₀]; simp only [Nat.cast_one, Real.sqrt_one, mul_one, one_pow]
      rw [show (1 / 2 : ℝ) * 2 / Real.sqrt N = 1 / Real.sqrt N by ring, div_le_iff₀ hsqrtN_pos]
      linarith
    have hconv := ntk_nonlinear_unconditional_global_exp_conv hN (by decide : 0 < 1) a (fun _ => by simp [a])
      (L₁ := 1) (L₂ := 2) (R := 1) (lam₀ := 1) (η := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hd hsech hlip x hx y W₀ (by norm_num) hK₀ (by simpa using hW1) (by simpa using hW2)
    intro t
    obtain ⟨h1, h2, _, _⟩ := hconv t
    rw [hr₀, mul_one, show (1 : ℝ) - 1 / 2 * 1 / 4 = 7 / 8 by norm_num] at h1
    rw [hr₀] at h2
    refine ⟨h1, fun j => ?_⟩
    have hj := h2 j
    rw [show 4 * 1 * 1 * Real.sqrt (1 : ℕ) * 1 / (1 * Real.sqrt N) = 4 / Real.sqrt N by simp] at hj
    exact hj
  · intro N hN st₀ x y st₁
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hw1 : ∀ j : Fin N, st₁.2 j 0 = 1 / 2 := fun j => by
      simp [st₁, mupNLStep, mupNLPred, st₀, x, y, dotProduct]
    have hK0 : mupNLFeatGram Real.tanh x st₀.2 0 0 = 0 := by
      simp [mupNLFeatGram, st₀, x, dotProduct]
    have htanh_lb : (1 / 3 : ℝ) < Real.tanh (1 / 2) := by
      have hexp_gt : (2 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos_e : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hpos_d : 0 < (Real.exp (1 / 2) + Real.exp (-(1 / 2))) / 2 := by positivity
      rw [lt_div_iff₀ (by positivity)]
      have hmul : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have hinv : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
      rw [hinv]
      have hne : Real.exp (1 / 2) ≠ 0 := hpos_e.ne'
      have hgt : 2 < Real.exp (1 / 2) ^ 2 := by rw [sq, hmul]; exact hexp_gt
      have hkey : (Real.exp (1 / 2) - (Real.exp (1 / 2))⁻¹) -
          (1 / 3 : ℝ) * (Real.exp (1 / 2) + (Real.exp (1 / 2))⁻¹) =
          (2 * Real.exp (1 / 2) ^ 2 - 4) / (3 * Real.exp (1 / 2)) := by
        field_simp [hne]; ring
      have hpos : 0 < (2 * Real.exp (1 / 2) ^ 2 - 4) / (3 * Real.exp (1 / 2)) :=
        div_pos (by linarith) (by positivity)
      linarith
    have hK1 : (1 / 9 : ℝ) < mupNLFeatGram Real.tanh x st₁.2 0 0 := by
      unfold mupNLFeatGram
      simp only [Matrix.of_apply]
      have hterm : ∀ j : Fin N, Real.tanh (dotProduct (st₁.2 j) (x 0)) *
          Real.tanh (dotProduct (st₁.2 j) (x 0)) = Real.tanh (1 / 2) ^ 2 := fun j => by
        simp [dotProduct, x, hw1 j, sq]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hN_ne]
      nlinarith [htanh_lb]
    exact ⟨hw1, hK0, hK1⟩

end TheoryLab.NNSubRiemannian.M33MuPNTK
