import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D58StaircaseAllKDiscreteGlobal

/-!
# D59 (`D-1` | `D38 × D41 × D50 × D58`):
# Exact All-`K` Closed-Form `K`-Staircase Hessian Eigensystem (`H(1) = Jᵀ J`),
# `κ = Θ(K²)` Spectral Law, Sharp Refutation of `K`-Independent `η₀` in `D58`,
# Explicit `R^K`-Free `O(1 / K²)` Local Nonlinear GD Convergence & Gauss–Newton Contrast

Audits and sharpens `D58.staircase_unit_gd_K_indep_rate` (whose tail contraction factor
`1 - η / 144` is `K`-independent in `η`, while `η₀` was left existential in `K`):

1. **Exact Prefix-Sum Jacobian & `H(1) = Jᵀ J` Factorization (`stairJ`, `stairJInv`,
   `stairHess1`, `stairLap1`)**:
   - `stairJ_mul_stairJInv`, `stairJInv_mul_stairJ`: exact inverse `J⁻¹ = I - S`.
   - `stairHess1_apply`: `(H(1))_{i, j} = K - max i j`.
   - `stairHess1_mul_stairLap1`, `stairLap1_mul_stairHess1`: exact inverse `L = J⁻¹ J⁻ᵀ`.
   - Exact calculus links to the true nonlinear `staircaseLoss` and `stairNegGrad` at `w = 1`:
     `hasDerivAt_prefixProdW_at_one`, `hasDerivAt_stairNegGrad_at_one`.

2. **Exact All-`K` Closed-Form Eigensystem & `κ = Θ(K²)` Law**:
   - `stairTheta K j := (2 * j + 1) * π / (2 * K + 1)`,
     `stairEigVec K j i := sin ((K - i) * stairTheta K j)`,
     `stairEigVal K j := (4 * sin (stairTheta K j / 2) ^ 2)⁻¹`.
   - `stairLap1_mulVec_eigVec`, `stairHess1_mulVec_eigVec`: exact eigenpairs for ALL `K ≥ 1`.
   - `stairEigVec_orth`: exact Dirichlet-kernel orthogonality
     `∑_i u_j(i) u_{j'}(i) = if j = j' then (2 * K + 1) / 4 else 0`.
   - `stairHess1_rayleigh_bounds`: full Parseval/Rayleigh characterization
     `λ_{K-1} ‖v‖₂² ≤ vᵀ H(1) v ≤ λ_0 ‖v‖₂²` for ALL `v : Fin K → ℝ`.
   - `stairHess1_spectral_sandwich`: exact `1 / 4 < λ_{K-1} ≤ 1`,
     `(2 * K + 1)² / π² ≤ λ_0 ≤ K * (K + 1) / 2`, Rayleigh lower `(K + 1) * (2 * K + 1) / 6 ≤ λ_0`,
     and `κ(H(1)) = λ_0 / λ_{K-1} ≥ (K + 1) * (2 * K + 1) / 6`.

3. **Sharp Refutation of `K`-Independent `η₀` in `D58`**:
   - `staircase_gd_step_increase_of_gt_crit`: for ALL `K ≥ 1` and ALL
     `η > 8 * sin²(π / (4 * K + 2))`, there exists `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`,
     `w₀ := 1 + ε • u_0` satisfies strict nonlinear loss increase
     `staircaseLoss 1 w₀ < staircaseLoss 1 (stairGDStep 1 η w₀)` AND strict distance increase
     `‖w₀ - 1‖₂² < ‖stairGDStep 1 η w₀ - 1‖₂²`.
   - `staircase_no_K_indep_eta_uniform`: NO fixed `η > 0` works uniformly across all `K ≥ 1`
     (explicit counterexample `K := ⌈3 / √η⌉₊ + 1`).
   - `staircase_d58_rate_is_O_inv_K_sq`: any `η₀` yielding non-increasing loss near `w = 1` obeys
     `η₀ ≤ 8 * sin²(π / (4 * K + 2)) ≤ 2 * π² / (2 * K + 1)²`, forcing `D58`'s per-step factor
     `1 - η₀ / 144 ≥ 1 - π² / (72 * (2 * K + 1)²)`.

4. **Explicit `R^K`-Free `O(1 / K²)` Local Nonlinear GD Convergence & Gauss–Newton Contrast**:
   - `staircase_unit_explicit_local_gd_conv`: for ALL `K ≥ 1`, ALL `w₀` with
     `staircaseLoss 1 w₀ ≤ 1 / (128 * K²)`, and ALL `0 < η ≤ 1 / (5 * K²)` (zero compactness,
     zero `R^K`!), discrete GD stays inside `{L ≤ 1 / (128 * K²)}` and satisfies
     `L(w_n) ≤ (1 - η / 10)^n L(w₀)` and `‖w_n - 1‖₂² ≤ 12 * (1 - η / 10)^n L(w₀)`.
   - `stairGNStep_linear_exact`: exact `H(1)⁻¹`-preconditioned step has linearized map
     `δ ↦ (1 - η) • δ` (`K`-independent `κ = 1`, exact 1-step solve at `η = 1`).

5. **Concrete Witness (`d59_staircase_spectral_witness`)**:
   - `K = 1` (`λ_0 = 1, κ = 1`), `K = 2` (`H(1) = ![![2,1],[1,1]]`, nonlinear increase at `η = 4/5`),
     `K = 4` (`κ > 28`, nonlinear increase at `η = 1/4`), `K = 10` (`λ_0 > 44`, `κ > 170`,
     `η₀ ≤ 1/19` forced vs `K = 1` allowing `η < 2`).
-/

open scoped BigOperators
open Filter Topology Set Matrix
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase
open TheoryLab.NNSubRiemannian.D50AllKStaircase
open TheoryLab.NNSubRiemannian.D58StaircaseDiscreteGlobal

namespace TheoryLab.NNSubRiemannian.D59StaircaseHessianSpectrum

/-! ### 1. Exact Prefix-Sum Jacobian, Inverse, Hessian & Laplacian -/

/-- Lower-triangular all-ones prefix-sum Jacobian `J` of `w ↦ p(w)` at `w = 1`. -/
def stairJ (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun m i => if i.val ≤ m.val then 1 else 0

/-- First-difference inverse `J⁻¹` of `stairJ K`. -/
def stairJInv (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  fun i j => if i = j then 1 else if j.val + 1 = i.val then -1 else 0

/-- Exact Gauss–Newton Hessian `H(1) = Jᵀ J` of `staircaseLoss (fun _ => 1)` at `w = 1`. -/
def stairHess1 (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  (stairJ K)ᵀ * stairJ K

/-- Exact inverse Hessian `L = H(1)⁻¹ = J⁻¹ J⁻ᵀ` (1D free-left, clamped-right Laplacian). -/
def stairLap1 (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  stairJInv K * (stairJInv K)ᵀ

/-- Exact right-hand side spectral angles `θ_j = (2 j + 1) π / (2 K + 1)`. -/
noncomputable def stairTheta (K : ℕ) (j : Fin K) : ℝ :=
  (2 * (j.val : ℝ) + 1) * Real.pi / (2 * (K : ℝ) + 1)

/-- Exact unnormalized orthogonal eigenvectors `u_j(i) = sin ((K - i) θ_j)` of `stairHess1 K`. -/
noncomputable def stairEigVec (K : ℕ) (j : Fin K) (i : Fin K) : ℝ :=
  Real.sin (((K - i.val : ℕ) : ℝ) * stairTheta K j)

/-- Exact eigenvalues `λ_j = (4 sin²(θ_j / 2))⁻¹` of `stairHess1 K`. -/
noncomputable def stairEigVal (K : ℕ) (j : Fin K) : ℝ :=
  (4 * Real.sin (stairTheta K j / 2) ^ 2)⁻¹

/-- Preconditioned / Gauss–Newton step using the exact inverse Hessian `stairLap1 K`. -/
def stairGNStep (K : ℕ) (η : ℝ) (w : Fin K → ℝ) : Fin K → ℝ :=
  w + η • (stairLap1 K).mulVec (stairNegGrad (fun _ => 1) w)

lemma stairJ_mulVec_apply (K : ℕ) (v : Fin K → ℝ) (m : Fin K) :
    (stairJ K).mulVec v m = ∑ i : Fin K, if i.val ≤ m.val then v i else 0 := by
  simp [Matrix.mulVec, dotProduct, stairJ]

lemma stairJInv_mulVec_apply (K : ℕ) (w : Fin K → ℝ) (i : Fin K) :
    (stairJInv K).mulVec w i = w i - if h : 0 < i.val then w ⟨i.val - 1, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, stairJInv]
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    let ip : Fin K := ⟨i.val - 1, by omega⟩
    have hne : ip ≠ i := fun h => by have := congr_arg Fin.val h; dsimp [ip] at this; omega
    have hsum : ∑ j : Fin K, (if i = j then (1 : ℝ) else if j.val + 1 = i.val then -1 else 0) * w j =
        ∑ j ∈ ({i, ip} : Finset (Fin K)),
          (if i = j then (1 : ℝ) else if j.val + 1 = i.val then -1 else 0) * w j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h1 : i ≠ j := Ne.symm hj.1
      have h2 : j.val + 1 ≠ i.val := fun heq => hj.2 (Fin.ext (by dsimp [ip]; omega))
      simp [h1, h2]
    rw [hsum, Finset.sum_pair hne.symm]
    have hcond : ip.val + 1 = i.val := by dsimp [ip]; omega
    simp [hne.symm, hcond]; ring
  · simp only [hi, ↓reduceDIte, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h1 : i ≠ j := Ne.symm hji
      have h2 : j.val + 1 ≠ i.val := by omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ i) h

lemma stairJInv_transpose_mulVec_apply (K : ℕ) (v : Fin K → ℝ) (i : Fin K) :
    (stairJInv K)ᵀ.mulVec v i = v i - if h : i.val + 1 < K then v ⟨i.val + 1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stairJInv]
  by_cases hi : i.val + 1 < K
  · simp only [hi, ↓reduceDIte]
    let inx : Fin K := ⟨i.val + 1, hi⟩
    have hne : inx ≠ i := fun h => by have := congr_arg Fin.val h; dsimp [inx] at this; omega
    have hsum : ∑ j : Fin K, (if j = i then (1 : ℝ) else if i.val + 1 = j.val then -1 else 0) * v j =
        ∑ j ∈ ({i, inx} : Finset (Fin K)),
          (if j = i then (1 : ℝ) else if i.val + 1 = j.val then -1 else 0) * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h2 : i.val + 1 ≠ j.val := fun heq => hj.2 (Fin.ext (by dsimp [inx]; omega))
      simp [hj.1, h2]
    rw [hsum, Finset.sum_pair hne.symm]
    have hcond : i.val + 1 = inx.val := rfl
    simp [hne, hcond]; ring
  · simp only [hi, ↓reduceDIte, sub_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h2 : i.val + 1 ≠ j.val := by omega
      simp [hji, h2]
    · intro h; exact absurd (Finset.mem_univ i) h

theorem stairJ_mul_stairJInv (K : ℕ) : stairJ K * stairJInv K = 1 := by
  ext m i
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : ∑ j : Fin K, stairJ K m j * stairJInv K j i =
      ((stairJInv K)ᵀ.mulVec (fun j => stairJ K m j)) i := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hrew, stairJInv_transpose_mulVec_apply]
  simp only [stairJ]
  by_cases hi : i.val + 1 < K
  · simp only [hi, ↓reduceDIte]
    by_cases h1 : i.val ≤ m.val
    · by_cases h2 : i.val + 1 ≤ m.val
      · have hne : m ≠ i := fun h => by subst h; omega
        simp [h1, h2, hne]
      · have heq : m = i := Fin.ext (by omega)
        subst heq; simp
    · have h2 : ¬ (i.val + 1 ≤ m.val) := by omega
      have hne : m ≠ i := fun h => by subst h; omega
      simp [h1, h2, hne]
  · simp only [hi, ↓reduceDIte, sub_zero]
    by_cases h1 : i.val ≤ m.val
    · have heq : m = i := Fin.ext (by omega)
      subst heq; simp
    · have hne : m ≠ i := fun h => by subst h; omega
      simp [h1, hne]

theorem stairJInv_mul_stairJ (K : ℕ) : stairJInv K * stairJ K = 1 := by
  ext i m
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hrew : ∑ j : Fin K, stairJInv K i j * stairJ K j m =
      ((stairJInv K).mulVec (fun j => stairJ K j m)) i := rfl
  rw [hrew, stairJInv_mulVec_apply]
  simp only [stairJ]
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte]
    by_cases h1 : m.val ≤ i.val
    · by_cases h2 : m.val ≤ i.val - 1
      · have hne : i ≠ m := fun h => by subst h; omega
        simp [h1, h2, hne]
      · have heq : i = m := Fin.ext (by omega)
        subst heq
        have hnot : ¬ (i.val ≤ i.val - 1) := by omega
        simp [hnot]
    · have h2 : ¬ (m.val ≤ i.val - 1) := by omega
      have hne : i ≠ m := fun h => by subst h; omega
      simp [h1, h2, hne]
  · simp only [hi, ↓reduceDIte, sub_zero]
    by_cases h1 : m.val ≤ i.val
    · have heq : i = m := Fin.ext (by omega)
      subst heq; simp
    · have hne : i ≠ m := fun h => by subst h; omega
      simp [h1, hne]

theorem stairHess1_mul_stairLap1 (K : ℕ) : stairHess1 K * stairLap1 K = 1 := by
  unfold stairHess1 stairLap1
  have h1 : (stairJ K)ᵀ * (stairJInv K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, stairJInv_mul_stairJ, Matrix.transpose_one]
  calc (stairJ K)ᵀ * stairJ K * (stairJInv K * (stairJInv K)ᵀ)
      = (stairJ K)ᵀ * (stairJ K * stairJInv K) * (stairJInv K)ᵀ := by simp only [Matrix.mul_assoc]
    _ = (stairJ K)ᵀ * 1 * (stairJInv K)ᵀ := by rw [stairJ_mul_stairJInv]
    _ = (stairJ K)ᵀ * (stairJInv K)ᵀ := by simp
    _ = 1 := h1

theorem stairLap1_mul_stairHess1 (K : ℕ) : stairLap1 K * stairHess1 K = 1 := by
  unfold stairHess1 stairLap1
  have h1 : (stairJInv K)ᵀ * (stairJ K)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, stairJ_mul_stairJInv, Matrix.transpose_one]
  calc stairJInv K * (stairJInv K)ᵀ * ((stairJ K)ᵀ * stairJ K)
      = stairJInv K * ((stairJInv K)ᵀ * (stairJ K)ᵀ) * stairJ K := by simp only [Matrix.mul_assoc]
    _ = stairJInv K * 1 * stairJ K := by rw [h1]
    _ = stairJInv K * stairJ K := by simp
    _ = 1 := stairJInv_mul_stairJ K

theorem stairHess1_apply (K : ℕ) (i j : Fin K) :
    stairHess1 K i j = ((K - max i.val j.val : ℕ) : ℝ) := by
  simp only [stairHess1, Matrix.mul_apply, Matrix.transpose_apply, stairJ]
  have hrew : ∑ m : Fin K, (if i.val ≤ m.val then (1 : ℝ) else 0) *
      (if j.val ≤ m.val then 1 else 0) =
      ∑ m ∈ Finset.univ.filter (fun m : Fin K => max i.val j.val ≤ m.val), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hi : i.val ≤ m.val <;> by_cases hj : j.val ≤ m.val <;> simp [hi, hj]
  rw [hrew, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hbij : (Finset.univ.filter (fun m : Fin K => max i.val j.val ≤ m.val)).card =
      (Finset.Ico (max i.val j.val) K).card :=
    Finset.card_bij (fun m _ => m.val)
      (fun m hm => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hm).2, m.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

lemma stairHess1_quad_eq_normSq_J (K : ℕ) (v : Fin K → ℝ) :
    dotProduct v ((stairHess1 K).mulVec v) = ∑ m : Fin K, ((stairJ K).mulVec v m) ^ 2 := by
  calc dotProduct v ((stairHess1 K).mulVec v)
      = dotProduct v ((stairJ K)ᵀ.mulVec ((stairJ K).mulVec v)) := by
          rw [stairHess1, Matrix.mulVec_mulVec]
    _ = dotProduct ((stairJ K).mulVec v) ((stairJ K).mulVec v) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = ∑ m : Fin K, ((stairJ K).mulVec v m) ^ 2 := by
          simp [dotProduct, sq]

/-! ### 2. Exact Calculus Links to Nonlinear `staircaseLoss` and `stairNegGrad` at `w = 1` -/

lemma prefixProdW_one {K : ℕ} (m : ℕ) : prefixProdW (fun _ : Fin K => (1 : ℝ)) m = 1 := by
  unfold prefixProdW; simp

lemma prodExcept_one {K : ℕ} (m : ℕ) (i : Fin K) : prodExcept (fun _ : Fin K => (1 : ℝ)) m i = 1 := by
  unfold prodExcept; simp

lemma stairNegGrad_unit_one {K : ℕ} (i : Fin K) :
    stairNegGrad (fun _ : Fin K => (1 : ℝ)) (fun _ : Fin K => (1 : ℝ)) i = 0 := by
  unfold stairNegGrad; simp [prefixProdW_one]

theorem hasDerivAt_prefixProdW_at_one {K : ℕ} (δ : Fin K → ℝ) (m : Fin K) :
    HasDerivAt (fun t : ℝ => prefixProdW (fun i => 1 + t * δ i) m.val)
      ((stairJ K).mulVec δ m) 0 := by
  have h := hasDerivAt_prefixProdW_line (fun _ => 1) δ m.val 0
  refine h.congr_deriv ?_
  rw [stairJ_mulVec_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ m.val
  · simp only [hi, ↓reduceIte, zero_smul, add_zero, prodExcept_one, mul_one]
  · simp [hi]

theorem hasDerivAt_stairNegGrad_at_one {K : ℕ} (δ : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun t : ℝ => stairNegGrad (fun _ => 1) (fun j => 1 + t * δ j) i)
      (- (stairHess1 K).mulVec δ i) 0 := by
  unfold stairNegGrad
  have hterm : ∀ m : Fin K,
      HasDerivAt (fun t : ℝ =>
        if i.val ≤ m.val then
          (1 - prefixProdW (fun j => 1 + t * δ j) m.val) *
            prodExcept (fun j => 1 + t * δ j) m.val i
        else 0)
        (if i.val ≤ m.val then - (stairJ K).mulVec δ m else 0) 0 := fun m => by
    by_cases him : i.val ≤ m.val
    · simp only [him, ↓reduceIte]
      have h1 : HasDerivAt (fun t : ℝ => 1 - prefixProdW (fun j => 1 + t * δ j) m.val)
          (- (stairJ K).mulVec δ m) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_prefixProdW_at_one δ m)).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun t : ℝ => prodExcept (fun j => 1 + t * δ j) m.val i)
          (∑ j ∈ Finset.univ.erase i,
            if j.val ≤ m.val ∧ j ≠ i then δ j else 0) 0 := by
        unfold prodExcept
        have hd := HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin K)))
          (f := fun j (t : ℝ) => if j.val ≤ m.val ∧ j ≠ i then 1 + t * δ j else 1)
          (f' := fun j => if j.val ≤ m.val ∧ j ≠ i then δ j else 0)
          (fun j _ => by
            by_cases hj : j.val ≤ m.val ∧ j ≠ i
            · have hf : (fun t : ℝ => if j.val ≤ m.val ∧ j ≠ i then 1 + t * δ j else 1) =
                  fun t : ℝ => 1 + t * δ j := funext fun _ => if_pos hj
              dsimp only; rw [hf, if_pos hj]
              exact (((hasDerivAt_id (0 : ℝ)).mul_const (δ j)).const_add 1).congr_deriv (by ring)
            · have hf : (fun t : ℝ => if j.val ≤ m.val ∧ j ≠ i then 1 + t * δ j else 1) =
                  fun _ : ℝ => (1 : ℝ) := funext fun _ => if_neg hj
              dsimp only; rw [hf, if_neg hj]
              exact hasDerivAt_const (0 : ℝ) (1 : ℝ))
        refine hd.congr_deriv ?_
        simp only [zero_mul, add_zero, ite_self, Finset.prod_const_one, smul_eq_mul, one_mul]
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]; simp
      have hval1 : 1 - prefixProdW (fun j => 1 + (0 : ℝ) * δ j) m.val = 0 := by
        simp [prefixProdW_one]
      have hval2 : prodExcept (fun j => 1 + (0 : ℝ) * δ j) m.val i = 1 := by
        simp [prodExcept_one]
      exact (h1.mul h2).congr_deriv (by rw [hval1, hval2]; ring)
    · simpa [him] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hterm m
  refine hs.congr_deriv ?_
  rw [stairHess1, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stairJ]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases him : i.val ≤ m.val <;> simp [him]

/-! ### 3. Exact All-`K` Closed-Form Eigensystem & `κ = Θ(K²)` Spectral Law -/

lemma stairTheta_half_bounds {K : ℕ} (j : Fin K) :
    0 < stairTheta K j / 2 ∧ stairTheta K j / 2 < Real.pi / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hj_lt : (j.val : ℝ) < (K : ℝ) := Nat.cast_lt.mpr j.isLt
  have hden : 0 < (2 * (K : ℝ) + 1) * 2 := by positivity
  unfold stairTheta
  constructor
  · rw [div_div]; positivity
  · rw [div_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith

lemma sin_stairTheta_half_pos {K : ℕ} (j : Fin K) : 0 < Real.sin (stairTheta K j / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (stairTheta_half_bounds j).1
    (lt_trans (stairTheta_half_bounds j).2 (by linarith [Real.pi_pos]))

lemma stairEigVal_pos {K : ℕ} (j : Fin K) : 0 < stairEigVal K j := by
  unfold stairEigVal
  have := sin_stairTheta_half_pos j
  positivity

private lemma sin_lap_identity (n θ : ℝ) :
    2 * Real.sin (n * θ) - Real.sin ((n - 1) * θ) - Real.sin ((n + 1) * θ) =
      4 * Real.sin (θ / 2) ^ 2 * Real.sin (n * θ) := by
  have h1 : Real.sin ((n - 1) * θ) = Real.sin (n * θ - θ) := by ring_nf
  have h2 : Real.sin ((n + 1) * θ) = Real.sin (n * θ + θ) := by ring_nf
  rw [h1, h2, Real.sin_sub, Real.sin_add]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  rw [hcos]; ring

theorem stairLap1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairLap1 K).mulVec (stairEigVec K j) =
      (4 * Real.sin (stairTheta K j / 2) ^ 2) • stairEigVec K j := by
  ext i
  rw [stairLap1, ← Matrix.mulVec_mulVec, stairJInv_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  set θ := stairTheta K j
  set f : ℝ → ℝ := fun n => Real.sin (n * θ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfK1 : f ((K : ℝ) + 1) = f (K : ℝ) := by
    dsimp only [f]
    have hang : ((K : ℝ) + 1) * θ = (Real.pi - (K : ℝ) * θ) + (j.val : ℤ) * (2 * Real.pi) := by
      dsimp only [θ, stairTheta]
      have hden : 2 * (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]; push_cast; ring
    rw [hang, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub]
  have hw : ∀ k : Fin K, (stairJInv K)ᵀ.mulVec (stairEigVec K j) k =
      f ((K : ℝ) - k.val) - f ((K : ℝ) - k.val - 1) := fun k => by
    rw [stairJInv_transpose_mulVec_apply]
    have heq_k : stairEigVec K j k = f ((K : ℝ) - k.val) := by
      unfold stairEigVec; dsimp only [f, θ]; rw [Nat.cast_sub k.isLt.le]
    rw [heq_k]
    by_cases hk : k.val + 1 < K
    · simp only [hk, ↓reduceDIte]
      have heq_k1 : stairEigVec K j ⟨k.val + 1, hk⟩ = f ((K : ℝ) - k.val - 1) := by
        unfold stairEigVec; dsimp only [f, θ]
        rw [show K - (k.val + 1) = K - k.val - 1 by omega,
          Nat.cast_sub (by omega : 1 ≤ K - k.val), Nat.cast_sub k.isLt.le, Nat.cast_one]
      rw [heq_k1]
    · simp only [hk, ↓reduceDIte, sub_zero]
      have hk_last : (K : ℝ) - k.val - 1 = 0 := by
        have : k.val + 1 = K := by omega
        have hc : (k.val : ℝ) + 1 = (K : ℝ) := by exact_mod_cast this
        linarith
      rw [hk_last, hf0, sub_zero]
  rw [hw i]
  have heq_i : stairEigVec K j i = f ((K : ℝ) - i.val) := by
    unfold stairEigVec; dsimp only [f, θ]; rw [Nat.cast_sub i.isLt.le]
  rw [heq_i]
  by_cases hi : 0 < i.val
  · simp only [hi, ↓reduceDIte, hw ⟨i.val - 1, by omega⟩]
    have hc1 : (K : ℝ) - ((⟨i.val - 1, by omega⟩ : Fin K).val : ℝ) = ((K : ℝ) - i.val) + 1 := by
      dsimp only; rw [Nat.cast_sub (by omega : 1 ≤ i.val), Nat.cast_one]; ring
    rw [hc1, show ((K : ℝ) - i.val) + 1 - 1 = (K : ℝ) - i.val by ring]
    have hid := sin_lap_identity ((K : ℝ) - i.val) θ
    dsimp only [f]; linarith
  · simp only [hi, ↓reduceDIte, sub_zero]
    have hi0 : (i.val : ℝ) = 0 := by
      have h0 : i.val = 0 := by omega
      exact_mod_cast h0
    rw [hi0, sub_zero]
    have hid := sin_lap_identity (K : ℝ) θ
    dsimp only [f] at hfK1 ⊢
    linarith

theorem stairHess1_mulVec_eigVec {K : ℕ} (j : Fin K) :
    (stairHess1 K).mulVec (stairEigVec K j) = stairEigVal K j • stairEigVec K j := by
  have h1 := congr_arg ((stairHess1 K).mulVec) (stairLap1_mulVec_eigVec j)
  rw [Matrix.mulVec_mulVec, stairHess1_mul_stairLap1, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
  have hpos : 0 < 4 * Real.sin (stairTheta K j / 2) ^ 2 := by
    have := sin_stairTheta_half_pos j; positivity
  unfold stairEigVal
  calc (stairHess1 K).mulVec (stairEigVec K j)
      = (4 * Real.sin (stairTheta K j / 2) ^ 2)⁻¹ •
          ((4 * Real.sin (stairTheta K j / 2) ^ 2) • (stairHess1 K).mulVec (stairEigVec K j)) := by
            rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    _ = (4 * Real.sin (stairTheta K j / 2) ^ 2)⁻¹ • stairEigVec K j := by rw [← h1]

private lemma sum_cos_dirichlet (K : ℕ) (c : ℝ) (hsin : Real.sin (c / 2) ≠ 0) :
    ∑ m ∈ Finset.range K, Real.cos (((m + 1 : ℕ) : ℝ) * c) =
      (Real.sin (((K : ℝ) + 1 / 2) * c) - Real.sin (c / 2)) / (2 * Real.sin (c / 2)) := by
  rw [eq_div_iff (mul_ne_zero (by norm_num) hsin)]
  induction K with
  | zero => simp [div_eq_inv_mul]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hstep : Real.cos (((n + 1 : ℕ) : ℝ) * c) * (2 * Real.sin (c / 2)) =
        Real.sin ((((n + 1 : ℕ) : ℝ) + 1 / 2) * c) - Real.sin (((n : ℝ) + 1 / 2) * c) := by
      have ha : (((n + 1 : ℕ) : ℝ) + 1 / 2) * c = ((n + 1 : ℕ) : ℝ) * c + c / 2 := by ring
      have hb : ((n : ℝ) + 1 / 2) * c = ((n + 1 : ℕ) : ℝ) * c - c / 2 := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
    rw [hstep]; ring

private lemma sum_cos_roots_eq_neg_half (K : ℕ) (r : ℤ)
    (hndvd : ¬ ((2 * (K : ℤ) + 1) ∣ r)) :
    ∑ m ∈ Finset.range K, Real.cos (((m + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * Real.pi / (2 * (K : ℝ) + 1))) =
      -(1 / 2 : ℝ) := by
  set c := 2 * (r : ℝ) * Real.pi / (2 * (K : ℝ) + 1)
  have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
  have hsin_ne : Real.sin (c / 2) ≠ 0 := by
    intro hz
    rw [Real.sin_eq_zero_iff] at hz
    obtain ⟨k, hk⟩ := hz
    have hhalf : c / 2 = (r : ℝ) * Real.pi / (2 * (K : ℝ) + 1) := by dsimp only [c]; ring
    rw [hhalf] at hk
    have heq_r : (r : ℝ) = (k : ℝ) * (2 * (K : ℝ) + 1) := by
      have := congr_arg (fun x => x * (2 * (K : ℝ) + 1) / Real.pi) hk
      dsimp only at this
      field_simp [hden, Real.pi_pos.ne'] at this
      linarith
    have heq_z : r = k * (2 * (K : ℤ) + 1) := by exact_mod_cast heq_r
    exact hndvd ⟨k, by linarith⟩
  rw [sum_cos_dirichlet K c hsin_ne]
  have hnum : Real.sin (((K : ℝ) + 1 / 2) * c) = 0 := by
    have : ((K : ℝ) + 1 / 2) * c = (r : ℝ) * Real.pi := by
      dsimp only [c]; field_simp [hden]
    rw [this, Real.sin_int_mul_pi]
  rw [hnum, zero_sub]
  field_simp [hsin_ne]

theorem stairEigVec_orth {K : ℕ} (j j' : Fin K) :
    ∑ i : Fin K, stairEigVec K j i * stairEigVec K j' i =
      if j = j' then (2 * (K : ℝ) + 1) / 4 else 0 := by
  have hprod : ∑ i : Fin K, stairEigVec K j i * stairEigVec K j' i =
      (1 / 2 : ℝ) * ∑ m ∈ Finset.range K,
        (Real.cos (((m + 1 : ℕ) : ℝ) * (stairTheta K j - stairTheta K j')) -
         Real.cos (((m + 1 : ℕ) : ℝ) * (stairTheta K j + stairTheta K j'))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => K - 1 - i.val)
      (fun i _ => Finset.mem_range.mpr (by dsimp only; omega))
      (fun i₁ _ i₂ _ h => Fin.ext (by dsimp only at h; omega))
      (fun m hm => ⟨⟨K - 1 - m, by rw [Finset.mem_range] at hm; omega⟩,
        Finset.mem_univ _, by rw [Finset.mem_range] at hm; dsimp only; omega⟩)
      (fun i _ => ?_)
    have hidx : K - 1 - i.val + 1 = K - i.val := by omega
    rw [hidx]; unfold stairEigVec
    have htrig : ∀ a b : ℝ, Real.sin a * Real.sin b =
        (1 / 2 : ℝ) * (Real.cos (a - b) - Real.cos (a + b)) := fun a b => by
      rw [Real.cos_sub, Real.cos_add]; ring
    rw [htrig,
      show ((K - i.val : ℕ) : ℝ) * stairTheta K j - ((K - i.val : ℕ) : ℝ) * stairTheta K j' =
        ((K - i.val : ℕ) : ℝ) * (stairTheta K j - stairTheta K j') by ring,
      show ((K - i.val : ℕ) : ℝ) * stairTheta K j + ((K - i.val : ℕ) : ℝ) * stairTheta K j' =
        ((K - i.val : ℕ) : ℝ) * (stairTheta K j + stairTheta K j') by ring]
  rw [hprod, Finset.sum_sub_distrib]
  have hsum_ang : stairTheta K j + stairTheta K j' =
      2 * (((j.val + j'.val + 1 : ℕ) : ℤ) : ℝ) * Real.pi / (2 * (K : ℝ) + 1) := by
    unfold stairTheta; push_cast; ring
  have hsum_ndvd : ¬ ((2 * (K : ℤ) + 1) ∣ ((j.val + j'.val + 1 : ℕ) : ℤ)) := by
    rintro ⟨q, hq⟩
    have h1 : (0 : ℤ) < (j.val + j'.val + 1 : ℕ) := by omega
    have h2 : ((j.val + j'.val + 1 : ℕ) : ℤ) < 2 * (K : ℤ) + 1 := by omega
    rcases (show q ≤ 0 ∨ 1 ≤ q by omega) with hq0 | hq1 <;> nlinarith
  have h2 : ∑ m ∈ Finset.range K,
      Real.cos (((m + 1 : ℕ) : ℝ) * (stairTheta K j + stairTheta K j')) = -(1 / 2 : ℝ) := by
    rw [hsum_ang]; exact sum_cos_roots_eq_neg_half K _ hsum_ndvd
  rw [h2]
  by_cases heq : j = j'
  · subst heq; simp only [↓reduceIte, sub_self, mul_zero, Real.cos_zero,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring
  · simp only [heq, ↓reduceIte]
    have hdiff_ang : stairTheta K j - stairTheta K j' =
        2 * (((j.val : ℤ) - (j'.val : ℤ)) : ℝ) * Real.pi / (2 * (K : ℝ) + 1) := by
      unfold stairTheta; push_cast; ring
    have hdiff_ndvd : ¬ ((2 * (K : ℤ) + 1) ∣ ((j.val : ℤ) - (j'.val : ℤ))) := by
      rintro ⟨q, hq⟩
      have hne_val : (j.val : ℤ) ≠ (j'.val : ℤ) := fun hv => heq (Fin.ext (by omega))
      have hlo : -(2 * (K : ℤ) + 1) < (j.val : ℤ) - (j'.val : ℤ) := by omega
      have hhi : (j.val : ℤ) - (j'.val : ℤ) < 2 * (K : ℤ) + 1 := by omega
      have : q = 0 := by nlinarith
      subst this; simp at hq; omega
    have h1 : ∑ m ∈ Finset.range K,
        Real.cos (((m + 1 : ℕ) : ℝ) * (stairTheta K j - stairTheta K j')) = -(1 / 2 : ℝ) := by
      have h0 := sum_cos_roots_eq_neg_half K ((j.val : ℤ) - (j'.val : ℤ)) hdiff_ndvd
      rw [show 2 * ((((j.val : ℤ) - (j'.val : ℤ) : ℤ) : ℝ)) * Real.pi / (2 * (K : ℝ) + 1) =
        stairTheta K j - stairTheta K j' by unfold stairTheta; push_cast; ring] at h0
      exact h0
    rw [h1]; ring

lemma stairEigVal_antitone {K : ℕ} : Antitone (stairEigVal K) := fun j₁ j₂ hle => by
  unfold stairEigVal
  have hs1 := sin_stairTheta_half_pos j₁
  have hb2 := stairTheta_half_bounds j₂
  have hθ : stairTheta K j₁ / 2 ≤ stairTheta K j₂ / 2 := by
    unfold stairTheta
    have hden : 0 < (2 * (K : ℝ) + 1) * 2 := by positivity
    rw [div_div, div_div]
    exact div_le_div_of_nonneg_right (by
      have : (j₁.val : ℝ) ≤ (j₂.val : ℝ) := Nat.cast_le.mpr (Fin.val_le_of_le hle)
      nlinarith [Real.pi_pos]) hden.le
  have hsin_le : Real.sin (stairTheta K j₁ / 2) ≤ Real.sin (stairTheta K j₂ / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [(stairTheta_half_bounds j₁).1, Real.pi_pos]) hb2.2.le hθ
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- **Full Parseval/Rayleigh Spectral Bounds for `stairHess1 K` (ALL `K ≥ 1`, ALL `v : ℝ^K`)**. -/
theorem stairHess1_rayleigh_bounds {K : ℕ} (hK : 0 < K) (v : Fin K → ℝ) :
    stairEigVal K ⟨K - 1, by omega⟩ * ∑ i : Fin K, v i ^ 2 ≤
      dotProduct v ((stairHess1 K).mulVec v) ∧
    dotProduct v ((stairHess1 K).mulVec v) ≤
      stairEigVal K ⟨0, hK⟩ * ∑ i : Fin K, v i ^ 2 := by
  set α := 2 / Real.sqrt (2 * (K : ℝ) + 1)
  have hα_sq : α ^ 2 = 4 / (2 * (K : ℝ) + 1) := by
    dsimp only [α]; rw [div_pow, Real.sq_sqrt (by positivity)]; norm_num
  let Q : Matrix (Fin K) (Fin K) ℝ := fun j i => α * stairEigVec K j i
  have hQQt : Q * Qᵀ = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h : ∑ i : Fin K, Q j i * Qᵀ i j' =
        α ^ 2 * ∑ i : Fin K, stairEigVec K j i * stairEigVec K j' i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [Q, Matrix.transpose_apply]; ring
    rw [h, stairEigVec_orth, hα_sq]
    by_cases heq : j = j'
    · subst heq; simp only [↓reduceIte]; field_simp [(by positivity : (2 * (K : ℝ) + 1) ≠ 0)]
    · simp [heq]
  have hQtQ : Qᵀ * Q = 1 := Matrix.mul_eq_one_comm.mp hQQt
  let c : Fin K → ℝ := Q.mulVec v
  have hv_eq : v = Qᵀ.mulVec c := by
    dsimp only [c]; rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hnorm_v : ∑ i : Fin K, v i ^ 2 = ∑ j : Fin K, c j ^ 2 := by
    have h := congr_arg (fun w => dotProduct w w) hv_eq
    have hr : dotProduct (Qᵀ.mulVec c) (Qᵀ.mulVec c) = dotProduct c c := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    dsimp only at h; rw [hr] at h; simpa [dotProduct, sq] using h
  have hHQ : stairHess1 K * Qᵀ = Qᵀ * Matrix.diagonal (stairEigVal K) := by
    ext i j
    have hcol : (stairHess1 K * Qᵀ) i j = α * (stairHess1 K).mulVec (stairEigVec K j) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [Q, Matrix.transpose_apply]; ring
    rw [hcol, stairHess1_mulVec_eigVec, Pi.smul_apply, smul_eq_mul,
      Matrix.mul_diagonal]
    dsimp only [Q, Matrix.transpose_apply]; ring
  have hquad_v : dotProduct v ((stairHess1 K).mulVec v) =
      ∑ j : Fin K, stairEigVal K j * c j ^ 2 := by
    calc dotProduct v ((stairHess1 K).mulVec v)
        = dotProduct (Qᵀ.mulVec c) ((stairHess1 K).mulVec (Qᵀ.mulVec c)) := by conv_lhs => rw [hv_eq]
      _ = dotProduct (Qᵀ.mulVec c) ((stairHess1 K * Qᵀ).mulVec c) := by
            congr 1; exact Matrix.mulVec_mulVec _ _ _
      _ = dotProduct (Qᵀ.mulVec c) (Qᵀ.mulVec ((Matrix.diagonal (stairEigVal K)).mulVec c)) := by
            congr 1; rw [hHQ]; exact (Matrix.mulVec_mulVec _ _ _).symm
      _ = dotProduct (Q.mulVec (Qᵀ.mulVec c)) ((Matrix.diagonal (stairEigVal K)).mulVec c) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = dotProduct c ((Matrix.diagonal (stairEigVal K)).mulVec c) := by
            congr 1; exact (Matrix.mulVec_mulVec _ _ _).trans (by rw [hQQt, Matrix.one_mulVec])
      _ = ∑ j : Fin K, stairEigVal K j * c j ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnorm_v, hquad_v, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (stairEigVal_antitone (by omega : j.val ≤ K - 1)) (sq_nonneg _)
  · exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (stairEigVal_antitone (Nat.zero_le j.val)) (sq_nonneg _)

private lemma sum_range_succ_sq_d59 (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_succ_id_d59 (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sq_sum_le_card_mul_sum_sq_d59 {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2 := fun x _ => by
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, (f x ^ 2 - 2 * f x * f y + f y ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ _y ∈ s, f x ^ 2) - (∑ y ∈ s, 2 * f x * f y) + ∑ y ∈ s, f y ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2
        = ∑ x ∈ s, ((s.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2) :=
          Finset.sum_congr rfl h1
      _ = (∑ x ∈ s, (s.card : ℝ) * f x ^ 2) - (∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y) +
          ∑ _x ∈ s, ∑ y ∈ s, f y ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = 2 * (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  linarith

private lemma one_sub_mul_le_pow_d59 {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 1 - ((k + 1 : ℕ) : ℝ) * x ≤ (1 - (k : ℝ) * x) * (1 - x) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (k : ℝ) * x ^ 2 by positivity]
    exact h2.trans h1

private lemma prefixProdW_step_eq_d59 {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (hi : 0 < i.val) :
    prefixProdW w i.val = prefixProdW w (i.val - 1) * w i := by
  unfold prefixProdW
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ i.val then w j else 1) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ i.val - 1 then w j else 1) (Finset.mem_univ i)]
  have h1 : (if i.val ≤ i.val then w i else 1) = w i := if_pos le_rfl
  have h2 : (if i.val ≤ i.val - 1 then w i else 1) = 1 := if_neg (by omega)
  rw [h1, h2, one_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j.val ≠ i.val := fun hv => (Finset.ne_of_mem_erase hj) (Fin.ext hv)
  by_cases hle : j.val ≤ i.val
  · have hle' : j.val ≤ i.val - 1 := by omega
    rw [if_pos hle, if_pos hle']
  · have hle' : ¬ (j.val ≤ i.val - 1) := by omega
    rw [if_neg hle, if_neg hle']

/-- **Exact Closed-Form `κ = Θ(K²)` Spectral Sandwich (`∀ K ≥ 1`)**. -/
theorem stairHess1_spectral_sandwich {K : ℕ} (hK : 0 < K) :
    let lamMin := stairEigVal K ⟨K - 1, by omega⟩
    let lamMax := stairEigVal K ⟨0, hK⟩
    lamMin = (4 * Real.cos (Real.pi / (2 * (K : ℝ) + 1)) ^ 2)⁻¹ ∧
    lamMax = (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ ∧
    1 / 4 < lamMin ∧ lamMin ≤ 1 ∧
    (2 * (K : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤ lamMax ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax ∧
    lamMax ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 ∧
    ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax / lamMin := by
  intro lamMin lamMax
  have hpi : 0 < Real.pi := Real.pi_pos
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hmin_eq : lamMin = (4 * Real.cos (Real.pi / (2 * (K : ℝ) + 1)) ^ 2)⁻¹ := by
    dsimp only [lamMin, stairEigVal, stairTheta]
    have hsub : (2 * ((K - 1 : ℕ) : ℝ) + 1) * Real.pi / (2 * (K : ℝ) + 1) / 2 =
        Real.pi / 2 - Real.pi / (2 * (K : ℝ) + 1) := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
      have hden : 2 * (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hsub, Real.sin_pi_div_two_sub]
  have hmax_eq : lamMax = (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ := by
    dsimp only [lamMax, stairEigVal, stairTheta]
    rw [show (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * (K : ℝ) + 1) / 2 =
        Real.pi / (4 * (K : ℝ) + 2) by push_cast; field_simp [(by positivity : (2 * (K : ℝ) + 1) ≠ 0)]; ring]
  have hcos_lt : Real.cos (Real.pi / (2 * (K : ℝ) + 1)) < 1 := by
    have hpos : 0 < Real.pi / (2 * (K : ℝ) + 1) := by positivity
    have hlt : Real.pi / (2 * (K : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_of_lt_of_le (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le hpos) (by simp)
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * (K : ℝ) + 1)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hpi (by positivity : (0 : ℝ) < 2 * K + 1)],
      by have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
         rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hpi, hK1]⟩
  have hmin_gt : 1 / 4 < lamMin := by
    rw [hmin_eq, one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)
  have hmin_le : lamMin ≤ 1 := by
    have hsin_ge : 1 / 2 ≤ Real.cos (Real.pi / (2 * (K : ℝ) + 1)) := by
      have hle : Real.pi / (2 * (K : ℝ) + 1) ≤ Real.pi / 3 :=
        div_le_div_of_nonneg_left hpi.le (by norm_num) (by linarith [show (1 : ℝ) ≤ K by exact_mod_cast hK])
      have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith : Real.pi / 3 ≤ Real.pi) hle
      rwa [Real.cos_pi_div_three] at hc
    rw [hmin_eq]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hmax_lo1 : (2 * (K : ℝ) + 1) ^ 2 / Real.pi ^ 2 ≤ lamMax := by
    rw [hmax_eq]
    have hsin_le : Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ≤ Real.pi / (4 * (K : ℝ) + 2) :=
      Real.sin_le (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi / (4 * (K : ℝ) + 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith)
    have hsq : 4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤ Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by
      have h := pow_le_pow_left₀ hsin_pos.le hsin_le 2
      have heq : 4 * (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 = Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by
        have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith
    have hinv := inv_anti₀ (by positivity : 0 < 4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2) hsq
    rwa [inv_div] at hinv
  have hmax_lo2 : ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax := by
    have hr := (stairHess1_rayleigh_bounds hK (fun _ => (1 : ℝ))).2
    rw [stairHess1_quad_eq_normSq_J] at hr
    have hnorm : ∑ _i : Fin K, (1 : ℝ) ^ 2 = (K : ℝ) := by simp
    have hsum_sq : ∑ m : Fin K, ((stairJ K).mulVec (fun _ => (1 : ℝ)) m) ^ 2 =
        (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 := by
      have hval : ∀ m : Fin K, (stairJ K).mulVec (fun _ => (1 : ℝ)) m = (m.val : ℝ) + 1 := fun m => by
        rw [stairJ_mulVec_apply]
        have hf : ∑ i : Fin K, (if i.val ≤ m.val then (1 : ℝ) else 0) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m.val), (1 : ℝ) := by
          rw [Finset.sum_filter]
        rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard : (Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)).card = m.val + 1 := by
          rw [show (Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)).card =
              (Finset.range (m.val + 1)).card from
            Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_range.mpr (by dsimp only; have := (Finset.mem_filter.mp hi).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by rw [Finset.mem_range] at hn; have := m.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [Finset.mem_range] at hn; omega⟩, rfl⟩)]
          exact Finset.card_range _
        rw [hcard]; push_cast; ring
      rw [Finset.sum_congr rfl fun m _ => by rw [hval m]]
      have hs : ∑ m : Fin K, ((m.val : ℝ) + 1) ^ 2 =
          ∑ n ∈ Finset.range K, ((n : ℝ) + 1) ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range]
      rw [hs, sum_range_succ_sq_d59]
    rw [hnorm, hsum_sq] at hr
    have := mul_le_mul_of_nonneg_right hr (inv_nonneg.mpr hKpos.le)
    have hl : (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 * (K : ℝ)⁻¹ =
        ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 := by field_simp [hKpos.ne']
    have hr' : lamMax * (K : ℝ) * (K : ℝ)⁻¹ = lamMax := by field_simp [hKpos.ne']
    linarith
  have hmax_hi : lamMax ≤ (K : ℝ) * ((K : ℝ) + 1) / 2 := by
    let u0 := stairEigVec K ⟨0, hK⟩
    have hnorm_pos : 0 < ∑ i : Fin K, u0 i ^ 2 := by
      have := stairEigVec_orth (K := K) ⟨0, hK⟩ ⟨0, hK⟩
      simp only [↓reduceIte] at this
      have hsq : ∑ i : Fin K, u0 i ^ 2 = (2 * (K : ℝ) + 1) / 4 := by
        simpa [u0, sq] using this
      rw [hsq]; positivity
    have hquad : dotProduct u0 ((stairHess1 K).mulVec u0) = lamMax * ∑ i : Fin K, u0 i ^ 2 := by
      rw [stairHess1_mulVec_eigVec, dotProduct_smul, smul_eq_mul]
      congr 1; simp only [dotProduct]
      exact Finset.sum_congr rfl fun _ _ => (sq _).symm
    have hcs : dotProduct u0 ((stairHess1 K).mulVec u0) ≤
        ((K : ℝ) * ((K : ℝ) + 1) / 2) * ∑ i : Fin K, u0 i ^ 2 := by
      rw [stairHess1_quad_eq_normSq_J]
      have hrow : ∀ m : Fin K, ((stairJ K).mulVec u0 m) ^ 2 ≤
          ((m.val : ℝ) + 1) * ∑ i : Fin K, u0 i ^ 2 := fun m => by
        rw [stairJ_mulVec_apply]
        have h1 := sq_sum_le_card_mul_sum_sq_d59 (Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)) u0
        rw [← Finset.sum_filter]
        have hcard : (Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)).card = m.val + 1 := by
          rw [show (Finset.univ.filter (fun i : Fin K => i.val ≤ m.val)).card =
              (Finset.range (m.val + 1)).card from
            Finset.card_bij (fun i _ => i.val)
              (fun i hi => Finset.mem_range.mpr (by dsimp only; have := (Finset.mem_filter.mp hi).2; omega))
              (fun _ _ _ _ h => Fin.ext h)
              (fun n hn => ⟨⟨n, by rw [Finset.mem_range] at hn; have := m.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [Finset.mem_range] at hn; omega⟩, rfl⟩)]
          exact Finset.card_range _
        have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m.val), u0 i ^ 2 ≤
            ∑ i : Fin K, u0 i ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m.val), u0 i) ^ 2
            ≤ ((m.val + 1 : ℕ) : ℝ) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val ≤ m.val), u0 i ^ 2 := by
                  rwa [hcard] at h1
          _ ≤ ((m.val : ℝ) + 1) * ∑ i : Fin K, u0 i ^ 2 := by
                push_cast; exact mul_le_mul_of_nonneg_left hsub (by positivity)
      calc ∑ m : Fin K, ((stairJ K).mulVec u0 m) ^ 2
          ≤ ∑ m : Fin K, ((m.val : ℝ) + 1) * ∑ i : Fin K, u0 i ^ 2 := Finset.sum_le_sum fun m _ => hrow m
        _ = (∑ m : Fin K, ((m.val : ℝ) + 1)) * ∑ i : Fin K, u0 i ^ 2 := (Finset.sum_mul _ _ _).symm
        _ = ((K : ℝ) * ((K : ℝ) + 1) / 2) * ∑ i : Fin K, u0 i ^ 2 := by
              congr 1; rw [Fin.sum_univ_eq_sum_range (fun n => (n : ℝ) + 1), sum_range_succ_id_d59]
    rw [hquad] at hcs
    exact le_of_mul_le_mul_right hcs hnorm_pos
  have hcond : ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) / 6 ≤ lamMax / lamMin := by
    rw [le_div_iff₀ (by linarith : 0 < lamMin)]
    exact le_trans (mul_le_mul_of_nonneg_left hmin_le (by positivity)) (by linarith)
  exact ⟨hmin_eq, hmax_eq, hmin_gt, hmin_le, hmax_lo1, hmax_lo2, hmax_hi, hcond⟩

/-! ### 4. Sharp Refutation of `K`-Independent `η₀` in `D58` -/

/-- **True Nonlinear Strict Loss & Distance Increase Above `8 sin²(π / (4K + 2))` (ALL `K ≥ 1`)**:
Whenever `η > 2 / λ_max = 8 sin²(π / (4K + 2))`, there exist points `w₀ = 1 + ε • u_0` arbitrarily
close to `1` (`∀ i, 0 < w₀ i`) where a single explicit GD step strictly INCREASES both
`staircaseLoss` AND squared distance `∑ (w_i - 1)²`! -/
theorem staircase_gd_step_increase_of_gt_crit {K : ℕ} (hK : 0 < K) {η : ℝ}
    (hη : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η) :
    let u0 := stairEigVec K ⟨0, hK⟩
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      let w₀ : Fin K → ℝ := fun i => 1 + ε * u0 i
      let w₁ : Fin K → ℝ := stairGDStep (fun _ => 1) η w₀
      (∀ i : Fin K, 0 < w₀ i) ∧
      staircaseLoss (fun _ => 1) w₀ < staircaseLoss (fun _ => 1) w₁ ∧
      ∑ i : Fin K, (w₀ i - 1) ^ 2 < ∑ i : Fin K, (w₁ i - 1) ^ 2 := by
  intro u0
  set lamMax := stairEigVal K ⟨0, hK⟩
  have hspec := stairHess1_spectral_sandwich hK
  have hlam_eq : lamMax = (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ := hspec.2.1
  have hlam_pos : 0 < lamMax := stairEigVal_pos ⟨0, hK⟩
  have hη_lam_gt : 2 < η * lamMax := by
    have hsin_pos : 0 < 4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 := by
      have := sin_stairTheta_half_pos (K := K) ⟨0, hK⟩
      have heq : stairTheta K ⟨0, hK⟩ / 2 = Real.pi / (4 * (K : ℝ) + 2) := by
        unfold stairTheta; push_cast; field_simp [(by positivity : (2 * (K : ℝ) + 1) ≠ 0)]; ring
      rw [heq] at this; positivity
    rw [hlam_eq]
    rw [show η * (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2)⁻¹ =
        η / (4 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2) by ring,
      lt_div_iff₀ hsin_pos]
    linarith
  have hfac_gt : 1 < (1 - η * lamMax) ^ 2 := by nlinarith
  have hnorm_u0 : ∑ i : Fin K, u0 i ^ 2 = (2 * (K : ℝ) + 1) / 4 := by
    have h := stairEigVec_orth (K := K) ⟨0, hK⟩ ⟨0, hK⟩
    simp only [↓reduceIte] at h
    simpa [u0, sq] using h
  have hnorm_u0_pos : 0 < ∑ i : Fin K, u0 i ^ 2 := by rw [hnorm_u0]; positivity
  have hJu0_sq : ∑ m : Fin K, ((stairJ K).mulVec u0 m) ^ 2 = lamMax * ∑ i : Fin K, u0 i ^ 2 := by
    rw [← stairHess1_quad_eq_normSq_J, stairHess1_mulVec_eigVec, dotProduct_smul, smul_eq_mul]
    congr 1; simp only [u0, dotProduct, sq]
  set Q := (1 / 2 : ℝ) * lamMax * ∑ i : Fin K, u0 i ^ 2
  have hQ_pos : 0 < Q := by positivity
  -- Slope limits for w₀ and w₁
  have hw1_deriv : ∀ i : Fin K,
      HasDerivAt (fun ε : ℝ => stairGDStep (fun _ => 1) η (fun j => 1 + ε * u0 j) i)
        ((1 - η * lamMax) * u0 i) 0 := fun i => by
    have h1 : HasDerivAt (fun ε : ℝ => 1 + ε * u0 i) (u0 i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (u0 i)).const_add 1 |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun ε : ℝ => η * stairNegGrad (fun _ => 1) (fun j => 1 + ε * u0 j) i)
        (η * (- (stairHess1 K).mulVec u0 i)) 0 :=
      (hasDerivAt_stairNegGrad_at_one u0 i).const_mul η
    refine (h1.add h2).congr_deriv ?_
    have heig : (stairHess1 K).mulVec u0 i = lamMax * u0 i := by
      have := congr_fun (stairHess1_mulVec_eigVec (K := K) ⟨0, hK⟩) i
      simpa [u0, lamMax, Pi.smul_apply, smul_eq_mul] using this
    rw [heig]; ring
  have hL0_lim : Tendsto (fun ε : ℝ => staircaseLoss (fun _ => 1) (fun i => 1 + ε * u0 i) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 Q) := by
    have hpm : ∀ m : Fin K,
        Tendsto (fun ε : ℝ => ((prefixProdW (fun i => 1 + ε * u0 i) m.val - 1) / ε) ^ 2)
          (𝓝[≠] 0) (𝓝 (((stairJ K).mulVec u0 m) ^ 2)) := fun m => by
      have ht := (hasDerivAt_prefixProdW_at_one u0 m).tendsto_slope_zero
      refine (ht.pow 2).congr fun ε => ?_
      simp [smul_eq_mul, div_eq_inv_mul, prefixProdW_one]
    have hs := (tendsto_finset_sum Finset.univ fun m _ => hpm m).const_mul (1 / 2 : ℝ)
    rw [hJu0_sq] at hs
    have hs' : Tendsto (fun ε : ℝ => (1 / 2 : ℝ) * ∑ m : Fin K,
        ((prefixProdW (fun i => 1 + ε * u0 i) m.val - 1) / ε) ^ 2) (𝓝[≠] 0) (𝓝 Q) := by
      simpa [Q, mul_assoc] using hs
    refine hs'.congr fun ε => ?_
    simp only [staircaseLoss]
    rw [mul_div_assoc, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun m _ => by rw [div_pow]
  have hL1_lim : Tendsto (fun ε : ℝ =>
      staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 - η * lamMax) ^ 2 * Q)) := by
    have hpm : ∀ m : Fin K,
        Tendsto (fun ε : ℝ =>
          ((prefixProdW (stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i)) m.val - 1) / ε) ^ 2)
          (𝓝[≠] 0) (𝓝 (((1 - η * lamMax) * (stairJ K).mulVec u0 m) ^ 2)) := fun m => by
      have hd : HasDerivAt
          (fun ε : ℝ => prefixProdW (stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i)) m.val)
          ((1 - η * lamMax) * (stairJ K).mulVec u0 m) 0 := by
        unfold prefixProdW
        have hp := HasDerivAt.fun_finset_prod (u := Finset.univ)
          (f := fun j (ε : ℝ) =>
            if j.val ≤ m.val then stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i) j else 1)
          (f' := fun j => if j.val ≤ m.val then (1 - η * lamMax) * u0 j else 0)
          (fun j _ => by
            by_cases hj : j.val ≤ m.val
            · simpa [hj] using hw1_deriv j
            · simpa [hj] using hasDerivAt_const (0 : ℝ) (1 : ℝ))
        refine hp.congr_deriv ?_
        have hstep0 : ∀ j : Fin K,
            stairGDStep (fun _ => 1) η (fun i => 1 + (0 : ℝ) * u0 i) j = 1 := fun j => by
          rw [stairGDStep_apply]; simp [stairNegGrad_unit_one]
        simp only [hstep0, ite_self, Finset.prod_const_one, smul_eq_mul, one_mul]
        rw [stairJ_mulVec_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by by_cases hj : j.val ≤ m.val <;> simp [hj]
      have ht := hd.tendsto_slope_zero
      refine (ht.pow 2).congr fun ε => ?_
      have hstep0 : prefixProdW (stairGDStep (fun _ => 1) η (fun i => 1 + (0 : ℝ) * u0 i)) m.val = 1 := by
        have hs0 : stairGDStep (fun _ => 1) η (fun i => 1 + (0 : ℝ) * u0 i) = fun _ => 1 :=
          funext fun j => by rw [stairGDStep_apply]; simp [stairNegGrad_unit_one]
        rw [hs0, prefixProdW_one]
      simp only [smul_eq_mul, inv_mul_eq_div, zero_add, hstep0]
    have hs := (tendsto_finset_sum Finset.univ fun m _ => hpm m).const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) * ∑ m : Fin K, ((1 - η * lamMax) * (stairJ K).mulVec u0 m) ^ 2 =
        (1 - η * lamMax) ^ 2 * Q := by
      have : ∑ m : Fin K, ((1 - η * lamMax) * (stairJ K).mulVec u0 m) ^ 2 =
          (1 - η * lamMax) ^ 2 * ∑ m : Fin K, ((stairJ K).mulVec u0 m) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      rw [this, hJu0_sq]; dsimp only [Q]; ring
    rw [hval] at hs
    refine hs.congr fun ε => ?_
    unfold staircaseLoss
    rw [mul_div_assoc, Finset.sum_div]
    congr 1; exact Finset.sum_congr rfl fun m _ => by rw [div_pow]
  have hD1_lim : Tendsto (fun ε : ℝ =>
      (∑ i : Fin K, (stairGDStep (fun _ => 1) η (fun j => 1 + ε * u0 j) i - 1) ^ 2) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 ((1 - η * lamMax) ^ 2 * ∑ i : Fin K, u0 i ^ 2)) := by
    have hterm : ∀ i : Fin K,
        Tendsto (fun ε : ℝ =>
          ((stairGDStep (fun _ => 1) η (fun j => 1 + ε * u0 j) i - 1) / ε) ^ 2)
          (𝓝[≠] 0) (𝓝 (((1 - η * lamMax) * u0 i) ^ 2)) := fun i => by
      have ht := (hw1_deriv i).tendsto_slope_zero
      refine (ht.pow 2).congr fun ε => ?_
      have h0 : stairGDStep (fun _ => 1) η (fun j => 1 + (0 : ℝ) * u0 j) i = 1 := by
        rw [stairGDStep_apply]; simp [stairNegGrad_unit_one]
      simp only [smul_eq_mul, inv_mul_eq_div, zero_add, h0]
    have hs := tendsto_finset_sum Finset.univ fun i _ => hterm i
    have hval : ∑ i : Fin K, ((1 - η * lamMax) * u0 i) ^ 2 =
        (1 - η * lamMax) ^ 2 * ∑ i : Fin K, u0 i ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hval] at hs
    refine hs.congr fun ε => ?_
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [div_pow]
  have hL_diff : Tendsto (fun ε : ℝ =>
      (staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i)) -
        staircaseLoss (fun _ => 1) (fun i => 1 + ε * u0 i)) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (((1 - η * lamMax) ^ 2 - 1) * Q)) := by
    have := hL1_lim.sub hL0_lim
    rw [show (1 - η * lamMax) ^ 2 * Q - Q = ((1 - η * lamMax) ^ 2 - 1) * Q by ring] at this
    exact this.congr fun ε => by ring
  have hD_diff : Tendsto (fun ε : ℝ =>
      ((∑ i : Fin K, (stairGDStep (fun _ => 1) η (fun j => 1 + ε * u0 j) i - 1) ^ 2) -
        ∑ i : Fin K, ((1 + ε * u0 i) - 1) ^ 2) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (((1 - η * lamMax) ^ 2 - 1) * ∑ i : Fin K, u0 i ^ 2)) := by
    have hD0_lim : Tendsto (fun ε : ℝ => (∑ i : Fin K, ((1 + ε * u0 i) - 1) ^ 2) / ε ^ 2)
        (𝓝[≠] 0) (𝓝 (∑ i : Fin K, u0 i ^ 2)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
        have h1 : ∑ i : Fin K, (1 + ε * u0 i - 1) ^ 2 = ε ^ 2 * ∑ i : Fin K, u0 i ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)])
    have := hD1_lim.sub hD0_lim
    rw [show (1 - η * lamMax) ^ 2 * ∑ i : Fin K, u0 i ^ 2 - ∑ i : Fin K, u0 i ^ 2 =
        ((1 - η * lamMax) ^ 2 - 1) * ∑ i : Fin K, u0 i ^ 2 by ring] at this
    exact this.congr fun ε => by ring
  have hpos_L : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      0 < (staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η (fun i => 1 + ε * u0 i)) -
        staircaseLoss (fun _ => 1) (fun i => 1 + ε * u0 i)) / ε ^ 2 :=
    hL_diff.eventually (lt_mem_nhds (mul_pos (by linarith) hQ_pos))
  have hpos_D : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      0 < ((∑ i : Fin K, (stairGDStep (fun _ => 1) η (fun j => 1 + ε * u0 j) i - 1) ^ 2) -
        ∑ i : Fin K, ((1 + ε * u0 i) - 1) ^ 2) / ε ^ 2 :=
    hD_diff.eventually (lt_mem_nhds (mul_pos (by linarith) hnorm_u0_pos))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hpos_L.and hpos_D))
  refine ⟨min (δ / 2) (1 / 2), lt_min (by positivity) (by norm_num), fun ε hε_pos hε_le => ?_⟩
  have hdist : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (hε_le.trans (min_le_left _ _)) (by linarith)
  have ⟨hL, hD⟩ := hδ hdist hε_pos.ne'
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hw0_pos : ∀ i : Fin K, 0 < 1 + ε * u0 i := fun i => by
    have hsu : -1 ≤ u0 i := Real.neg_one_le_sin _
    have hε_half : ε ≤ 1 / 2 := hε_le.trans (min_le_right _ _)
    nlinarith
  exact ⟨hw0_pos, by linarith [(div_pos_iff_of_pos_right hε2).mp hL],
    by linarith [(div_pos_iff_of_pos_right hε2).mp hD]⟩

/-- **Quantified `D58` Step-Size Ceiling (`η₀ = O(1 / K²)`)**:
Any step size `η₀` yielding non-increasing loss on every small neighborhood of `1` MUST obey
`η₀ ≤ 8 sin²(π / (4K + 2)) ≤ 2 π² / (2K + 1)²`, so `D58`'s per-step factor
`1 - η₀ / 144 ≥ 1 - π² / (72 (2K + 1)²)`. -/
theorem staircase_d58_rate_is_O_inv_K_sq {K : ℕ} (hK : 0 < K) {η₀ : ℝ}
    (hdec : ∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ,
      (∀ i : Fin K, |w i - 1| ≤ r) →
      staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η₀ w) ≤ staircaseLoss (fun _ => 1) w) :
    η₀ ≤ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ∧
    8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤ 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 ∧
    1 - Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) ≤ 1 - η₀ / 144 := by
  have hle1 : η₀ ≤ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 := by
    by_contra hgt; push_neg at hgt
    obtain ⟨r, hr_pos, hr⟩ := hdec
    obtain ⟨ε₀, hε₀_pos, hinc⟩ := staircase_gd_step_increase_of_gt_crit hK hgt
    set ε := min ε₀ r
    have hε_pos : 0 < ε := lt_min hε₀_pos hr_pos
    have hstrict := (hinc ε hε_pos (min_le_left _ _)).2.1
    have hbd : ∀ i : Fin K, |(1 + ε * stairEigVec K ⟨0, hK⟩ i) - 1| ≤ r := fun i => by
      rw [show 1 + ε * stairEigVec K ⟨0, hK⟩ i - 1 = ε * stairEigVec K ⟨0, hK⟩ i by ring,
        abs_mul, abs_of_pos hε_pos]
      exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hε_pos.le).trans
        (by rw [mul_one]; exact min_le_right _ _)
    exact not_lt_of_ge (hr _ hbd) hstrict
  have hle2 : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤
      2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by
    have hsin_le : Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ≤ Real.pi / (4 * (K : ℝ) + 2) :=
      Real.sin_le (by positivity)
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (4 * (K : ℝ) + 2)) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).le
    calc 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2
        ≤ 8 * (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 := by nlinarith
      _ = 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by
          have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hden]; ring
  have hrate : 1 - Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) ≤ 1 - η₀ / 144 := by
    have h := hle1.trans hle2
    have hdiv : η₀ / 144 ≤ Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) := by
      have hden : (2 * (K : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      calc η₀ / 144 ≤ (2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2) / 144 :=
              div_le_div_of_nonneg_right h (by norm_num)
        _ = Real.pi ^ 2 / (72 * (2 * (K : ℝ) + 1) ^ 2) := by field_simp [hden]; ring
    linarith
  exact ⟨hle1, hle2, hrate⟩

/-- **Impossibility of Any `K`-Independent Fixed Step Size `η > 0`**:
For every `η > 0`, there exists depth `K ≥ 1` where `η` exceeds `8 sin²(π / (4K + 2))` and
strictly increases `staircaseLoss` arbitrarily close to `w = 1`. -/
theorem staircase_no_K_indep_eta_uniform {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η ∧
      ¬ (∃ r : ℝ, 0 < r ∧ ∀ w : Fin K → ℝ, (∀ i : Fin K, |w i - 1| ≤ r) →
        staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η w) ≤
          staircaseLoss (fun _ => 1) w) := by
  let K : ℕ := ⌈3 / Real.sqrt η⌉₊ + 1
  have hK : 0 < K := Nat.succ_pos _
  have hK_ge : 3 / Real.sqrt η < (K : ℝ) := by
    dsimp only [K]; push_cast
    linarith [Nat.le_ceil (3 / Real.sqrt η)]
  have hcrit : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 < η := by
    have hsin_le : Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ≤ Real.pi / (4 * (K : ℝ) + 2) :=
      Real.sin_le (by positivity)
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (4 * (K : ℝ) + 2)) :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos])).le
    have h1 : 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 ≤
        2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by
      have hden : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      calc 8 * Real.sin (Real.pi / (4 * (K : ℝ) + 2)) ^ 2
          ≤ 8 * (Real.pi / (4 * (K : ℝ) + 2)) ^ 2 := by nlinarith
        _ = 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 := by field_simp [hden]; ring
    have h2 : 2 * Real.pi ^ 2 / (2 * (K : ℝ) + 1) ^ 2 < η := by
      rw [div_lt_iff₀ (by positivity)]
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      have hKs : 3 < (K : ℝ) * Real.sqrt η := (div_lt_iff₀ (Real.sqrt_pos.mpr hη)).mp hK_ge
      have hsq : 9 < (K : ℝ) ^ 2 * η := by
        have := pow_lt_pow_left₀ hKs (by norm_num) (by norm_num : 2 ≠ 0)
        rw [mul_pow, Real.sq_sqrt hη.le] at this; linarith
      have hpi2 : 2 * Real.pi ^ 2 < 32 := by nlinarith [Real.pi_pos]
      nlinarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨K, hK, hcrit, fun hdec => ?_⟩
  exact not_lt_of_ge (staircase_d58_rate_is_O_inv_K_sq hK hdec).1 hcrit

/-! ### 5. Explicit `R^K`-Free `O(1 / K²)` Local Nonlinear GD Convergence & Gauss–Newton Contrast -/

private lemma stair_prod_line_derivs {K : ℕ} (w d : Fin K → ℝ) (m : Fin K) (s : ℝ) :
    let ws : ℝ → Fin K → ℝ := fun τ i => w i + τ * d i
    HasDerivAt (fun τ => prefixProdW (ws τ) m.val)
      (∑ i : Fin K, if i.val ≤ m.val then prodExcept (ws s) m.val i * d i else 0) s ∧
    HasDerivAt (fun τ => ∑ i : Fin K, if i.val ≤ m.val then prodExcept (ws τ) m.val i * d i else 0)
      (∑ i : Fin K, if i.val ≤ m.val then
        (∑ j ∈ Finset.univ.erase i,
          if j.val ≤ m.val ∧ j ≠ i then
            (∏ k ∈ (Finset.univ.erase i).erase j,
              if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
          else 0) * d i else 0) s := by
  intro ws
  have hd1 : HasDerivAt (fun τ => prefixProdW (ws τ) m.val)
      (∑ i : Fin K, if i.val ≤ m.val then prodExcept (ws s) m.val i * d i else 0) s :=
    (hasDerivAt_prefixProdW_line w d m.val s).congr_deriv <|
      Finset.sum_congr rfl fun i _ => by
        by_cases hi : i.val ≤ m.val
        · rw [if_pos hi, if_pos hi]
          change d i * prodExcept (ws s) m.val i = prodExcept (ws s) m.val i * d i
          ring
        · rw [if_neg hi, if_neg hi]
  refine ⟨hd1, ?_⟩
  have hterm : ∀ i : Fin K,
      HasDerivAt (fun τ => if i.val ≤ m.val then prodExcept (ws τ) m.val i * d i else 0)
        (if i.val ≤ m.val then
          (∑ j ∈ Finset.univ.erase i,
            if j.val ≤ m.val ∧ j ≠ i then
              (∏ k ∈ (Finset.univ.erase i).erase j,
                if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
            else 0) * d i else 0) s := fun i => by
    by_cases him : i.val ≤ m.val
    · simp only [him, ↓reduceIte]
      have hpe : ∀ τ : ℝ, prodExcept (ws τ) m.val i =
          ∏ j ∈ Finset.univ.erase i, if j.val ≤ m.val ∧ j ≠ i then ws τ j else 1 := fun τ => by
        unfold prodExcept
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin K => if j.val ≤ m.val ∧ j ≠ i then ws τ j else 1) (Finset.mem_univ i)]
        simp
      have hd_pe := HasDerivAt.fun_finset_prod (u := Finset.univ.erase i)
        (f := fun j τ => if j.val ≤ m.val ∧ j ≠ i then ws τ j else 1)
        (f' := fun j => if j.val ≤ m.val ∧ j ≠ i then d j else 0)
        (fun j _ => by
          by_cases hj : j.val ≤ m.val ∧ j ≠ i
          · have hf : (fun τ : ℝ => if j.val ≤ m.val ∧ j ≠ i then ws τ j else 1) =
                fun τ : ℝ => w j + τ * d j := funext fun _ => if_pos hj
            dsimp only; rw [hf, if_pos hj]
            exact (((hasDerivAt_id s).mul_const (d j)).const_add (w j)).congr_deriv (by ring)
          · have hf : (fun τ : ℝ => if j.val ≤ m.val ∧ j ≠ i then ws τ j else 1) =
                fun _ : ℝ => (1 : ℝ) := funext fun _ => if_neg hj
            dsimp only; rw [hf, if_neg hj]
            exact hasDerivAt_const s (1 : ℝ))
      have hd_pe' : HasDerivAt (fun τ => prodExcept (ws τ) m.val i)
          (∑ j ∈ Finset.univ.erase i,
            if j.val ≤ m.val ∧ j ≠ i then
              (∏ k ∈ (Finset.univ.erase i).erase j,
                if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
            else 0) s :=
        (hd_pe.congr_of_eventuallyEq (Eventually.of_forall hpe)).congr_deriv <|
          Finset.sum_congr rfl fun j hj => by
            dsimp only
            by_cases hcond : j.val ≤ m.val ∧ j ≠ i
            · rw [if_pos hcond, if_pos hcond, smul_eq_mul]
              congr 1; apply Finset.prod_congr rfl; intro k hk
              have hkj : k ≠ j := Finset.ne_of_mem_erase hk
              simp [hkj]
            · rw [if_neg hcond, if_neg hcond, smul_eq_mul, mul_zero]
      exact hd_pe'.mul_const (d i)
    · simpa [him] using hasDerivAt_const s (0 : ℝ)
  exact HasDerivAt.fun_sum fun i _ => hterm i

set_option maxHeartbeats 800000 in
/-- **Explicit `R^K`-Free `O(1 / K²)` Local Nonlinear GD Convergence (ALL `K ≥ 1`)**:
Inside `{L(w) ≤ 1 / (128 K²)}`, for ALL `0 < η ≤ 1 / (5 K²)` (no compactness, no `R^K` factor!),
discrete fixed-step GD stays inside `{L ≤ 1 / (128 K²)}` and contracts geometrically:
`L(w_n) ≤ (1 - η / 10)^n L(w₀)` and `∑ (w_n i - 1)² ≤ 12 (1 - η / 10)^n L(w₀)`. -/
theorem staircase_unit_explicit_local_gd_conv {K : ℕ} (hK : 0 < K)
    {w₀ : Fin K → ℝ} (hw₀ : staircaseLoss (fun _ => 1) w₀ ≤ 1 / (128 * (K : ℝ) ^ 2))
    {η : ℝ} (hη0 : 0 < η) (hη_hi : η ≤ 1 / (5 * (K : ℝ) ^ 2)) :
    let wn := fun n : ℕ => (stairGDStep (fun _ => 1) η)^[n] w₀
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ 1 / (128 * (K : ℝ) ^ 2)) ∧
    (∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀) ∧
    (∀ n : ℕ, ∑ i : Fin K, (wn n i - 1) ^ 2 ≤ 12 * (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀) := by
  intro wn
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hbox_of_L : ∀ w : Fin K → ℝ, staircaseLoss (fun _ => 1) w ≤ 1 / (128 * (K : ℝ) ^ 2) →
      (∀ m : Fin K, |prefixProdW w m.val - 1| ≤ 1 / (8 * (K : ℝ))) ∧
      (∀ i : Fin K, 7 / 9 ≤ w i ∧ w i ≤ 9 / 7) ∧
      (∑ i : Fin K, (w i - 1) ^ 2 ≤ 12 * staircaseLoss (fun _ => 1) w) := by
    intro w hLw
    have hp_abs : ∀ m : Fin K, |prefixProdW w m.val - 1| ≤ 1 / (8 * (K : ℝ)) := fun m => by
      have h1 : (prefixProdW w m.val - 1) ^ 2 ≤ 2 * staircaseLoss (fun _ => 1) w := by
        unfold staircaseLoss
        have hs := Finset.single_le_sum (f := fun k : Fin K => (prefixProdW w k.val - 1) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
        linarith
      have h2 : (prefixProdW w m.val - 1) ^ 2 ≤ (1 / (8 * (K : ℝ))) ^ 2 := by
        have heq : 2 * (1 / (128 * (K : ℝ) ^ 2)) = (1 / (8 * (K : ℝ))) ^ 2 := by
          field_simp [hKpos.ne']; ring
        linarith
      rw [← sq_abs] at h2
      nlinarith [abs_nonneg (prefixProdW w m.val - 1), show (0 : ℝ) ≤ 1 / (8 * (K : ℝ)) by positivity]
    have hp_band : ∀ m : Fin K, 7 / 8 ≤ prefixProdW w m.val ∧ prefixProdW w m.val ≤ 9 / 8 := fun m => by
      have h := abs_le.mp (hp_abs m)
      have h8 : 1 / (8 * (K : ℝ)) ≤ 1 / 8 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact ⟨by linarith, by linarith⟩
    have hw_band : ∀ i : Fin K, 7 / 9 ≤ w i ∧ w i ≤ 9 / 7 := fun i => by
      by_cases hi : i.val = 0
      · have heq : prefixProdW w i.val = w i := by
          unfold prefixProdW
          rw [Finset.prod_eq_single i]
          · simp
          · intro j _ hji
            exact if_neg (fun hle => hji (Fin.ext (by omega)))
          · intro h; exact absurd (Finset.mem_univ i) h
        have hb := hp_band i; rw [heq] at hb; exact ⟨by linarith, by linarith⟩
      · let ip : Fin K := ⟨i.val - 1, by omega⟩
        have hstep : prefixProdW w i.val = prefixProdW w ip.val * w i := prefixProdW_step_eq_d59 w i (by omega)
        have hb := hp_band i; have hbp := hp_band ip
        have hw_eq : w i = prefixProdW w i.val / prefixProdW w ip.val := by
          field_simp [(by linarith : prefixProdW w ip.val ≠ 0)]; linarith
        rw [hw_eq]
        constructor
        · rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
        · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hw_err : ∑ i : Fin K, (w i - 1) ^ 2 ≤ 12 * staircaseLoss (fun _ => 1) w := by
      have hterm : ∀ i : Fin K, (w i - 1) ^ 2 ≤
          3 * (prefixProdW w i.val - 1) ^ 2 +
          (if h : 0 < i.val then 3 * (prefixProdW w (i.val - 1) - 1) ^ 2 else 0) := fun i => by
        by_cases hi : 0 < i.val
        · simp only [hi, ↓reduceDIte]
          let ip : Fin K := ⟨i.val - 1, by omega⟩
          have hstep : prefixProdW w i.val = prefixProdW w ip.val * w i := prefixProdW_step_eq_d59 w i hi
          have hbp := hp_band ip
          have hdiff : prefixProdW w ip.val * (w i - 1) =
              (prefixProdW w i.val - 1) - (prefixProdW w ip.val - 1) := by linarith
          have hsq : (prefixProdW w ip.val) ^ 2 * (w i - 1) ^ 2 ≤
              2 * (prefixProdW w i.val - 1) ^ 2 + 2 * (prefixProdW w ip.val - 1) ^ 2 := by
            have := congr_arg (· ^ 2) hdiff
            nlinarith [sq_nonneg ((prefixProdW w i.val - 1) + (prefixProdW w ip.val - 1))]
          have hp2 : (7 / 8 : ℝ) ^ 2 ≤ (prefixProdW w ip.val) ^ 2 := by nlinarith
          have hval : (w i - 1) ^ 2 ≤ 3 * (prefixProdW w i.val - 1) ^ 2 +
              3 * (prefixProdW w ip.val - 1) ^ 2 := by nlinarith [sq_nonneg (w i - 1)]
          exact hval
        · simp only [hi, ↓reduceDIte, add_zero]
          have heq : prefixProdW w i.val = w i := by
            unfold prefixProdW
            rw [Finset.prod_eq_single i]
            · simp
            · intro j _ hji
              exact if_neg (fun hle => hji (Fin.ext (by omega)))
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [heq]; nlinarith [sq_nonneg (w i - 1)]
      have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
      rw [Finset.sum_add_distrib] at hs
      have hshift : ∑ i : Fin K, (if h : 0 < i.val then 3 * (prefixProdW w (i.val - 1) - 1) ^ 2 else 0) ≤
          ∑ m : Fin K, 3 * (prefixProdW w m.val - 1) ^ 2 := by
        have hf : ∑ i : Fin K, (if h : 0 < i.val then 3 * (prefixProdW w (i.val - 1) - 1) ^ 2 else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin K => m.val + 1 < K),
              3 * (prefixProdW w m.val - 1) ^ 2 := by
          rw [show (∑ i : Fin K, if h : 0 < i.val then 3 * (prefixProdW w (i.val - 1) - 1) ^ 2 else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < i.val),
                3 * (prefixProdW w (i.val - 1) - 1) ^ 2 by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases hi : 0 < i.val <;> simp [hi]]
          refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by omega⟩)
            (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := (Finset.mem_filter.mp hi).2; dsimp only; omega⟩)
            (fun i₁ hi₁ i₂ hi₂ h => by
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              have hv := congr_arg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
            (fun m hm => ⟨⟨m.val + 1, (Finset.mem_filter.mp hm).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by dsimp only; omega)⟩)
            (fun _ _ => rfl)
        rw [hf]; exact Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      unfold staircaseLoss
      rw [← Finset.mul_sum] at hs hshift
      linarith
    exact ⟨hp_abs, hw_band, hw_err⟩
  have hstep : ∀ w : Fin K → ℝ, staircaseLoss (fun _ => 1) w ≤ 1 / (128 * (K : ℝ) ^ 2) →
      staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η w) ≤
        (1 - η / 10) * staircaseLoss (fun _ => 1) w := by
    intro w hLw
    obtain ⟨hp_abs, hw_band, _⟩ := hbox_of_L w hLw
    set g := stairNegGrad (fun _ => 1) w
    set gSq := ∑ i : Fin K, g i ^ 2
    have hg_abs : ∀ i : Fin K, |g i| ≤ 1 / 4 := fun i => by
      have hce := staircase_coord_energy_eq (fun _ => 1) w i
      have hsum_le : |∑ m : Fin K, if i.val ≤ m.val then (1 - prefixProdW w m.val) * prefixProdW w m.val else 0| ≤
          (9 / 8 : ℝ) * ∑ m : Fin K, |prefixProdW w m.val - 1| := by
        calc |∑ m : Fin K, if i.val ≤ m.val then (1 - prefixProdW w m.val) * prefixProdW w m.val else 0|
            ≤ ∑ m : Fin K, |if i.val ≤ m.val then (1 - prefixProdW w m.val) * prefixProdW w m.val else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin K, (9 / 8 : ℝ) * |prefixProdW w m.val - 1| :=
              Finset.sum_le_sum fun m _ => by
                split_ifs
                · rw [abs_mul, abs_sub_comm]
                  have hpm : |prefixProdW w m.val| ≤ 9 / 8 := by
                    have := abs_le.mp (hp_abs m)
                    have h8 : 1 / (8 * (K : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
                    exact abs_le.mpr ⟨by linarith, by linarith⟩
                  nlinarith [abs_nonneg (prefixProdW w m.val - 1)]
                · simp only [abs_zero]; positivity
          _ = (9 / 8 : ℝ) * ∑ m : Fin K, |prefixProdW w m.val - 1| := (Finset.mul_sum _ _ _).symm
      have hsum_p : ∑ m : Fin K, |prefixProdW w m.val - 1| ≤ 1 / 8 := by
        calc ∑ m : Fin K, |prefixProdW w m.val - 1|
            ≤ ∑ _m : Fin K, (1 / (8 * (K : ℝ))) := Finset.sum_le_sum fun m _ => hp_abs m
          _ = (K : ℝ) * (1 / (8 * (K : ℝ))) := by simp
          _ = 1 / 8 := by field_simp [hKpos.ne']
      have hwi_lo : 7 / 9 ≤ |w i| := by have := (hw_band i).1; rwa [abs_of_pos (by linarith)]
      have hwg : |w i| * |g i| ≤ (9 / 8) * (1 / 8) := by
        have := congr_arg abs hce
        rw [abs_mul] at this
        have : |w i * g i| = |w i| * |g i| := abs_mul _ _
        have hwg_eq : |w i| * |g i| = |∑ m : Fin K, if i.val ≤ m.val then
            (1 - prefixProdW w m.val) * prefixProdW w m.val else 0| := by
          rw [← this, hce]
        rw [hwg_eq]; linarith
      nlinarith [abs_nonneg (g i)]
    -- Along s ∈ [0, 1], ws s stays in [3/5, 5/3] and |p_m(ws s) - 1| ≤ 1/4
    let ws : ℝ → Fin K → ℝ := fun s i => w i + s * (η * g i)
    let d : Fin K → ℝ := fun i => η * g i
    have hd_abs : ∀ i : Fin K, |d i| ≤ 1 / (20 * (K : ℝ) ^ 2) := fun i => by
      dsimp only [d]; rw [abs_mul, abs_of_pos hη0]
      calc η * |g i| ≤ (1 / (5 * (K : ℝ) ^ 2)) * (1 / 4) :=
            mul_le_mul hη_hi (hg_abs i) (abs_nonneg _) (by positivity)
        _ = 1 / (20 * (K : ℝ) ^ 2) := by ring
    have hws_band : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i : Fin K, 7 / 10 ≤ ws s i ∧ ws s i ≤ 7 / 5 := fun s hs i => by
      have hsi : |s * d i| ≤ 1 / 20 := by
        rw [abs_mul, abs_of_nonneg hs.1]
        have h1 : 1 / (20 * (K : ℝ) ^ 2) ≤ 1 / 20 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
        calc s * |d i| ≤ 1 * (1 / 20) := mul_le_mul hs.2 ((hd_abs i).trans h1) (abs_nonneg _) (by norm_num)
          _ = 1 / 20 := one_mul _
      have := abs_le.mp hsi; have hb := hw_band i
      dsimp only [ws, d] at this ⊢; exact ⟨by linarith, by linarith⟩
    have hratio_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ m : Fin K,
        3 / 4 ≤ prefixProdW (ws s) m.val ∧ prefixProdW (ws s) m.val ≤ 5 / 4 := by
      intro s hs m
      -- Compare ws s j / w j ∈ [1 - 1/(14 K), 1 + 1/(14 K)]
      have hfac : ∀ j : Fin K, 1 - 1 / (14 * (K : ℝ)) ≤ ws s j / w j ∧
          ws s j / w j ≤ 1 + 1 / (14 * (K : ℝ)) := fun j => by
        have hwj := (hw_band j).1
        have hdj : |s * d j| ≤ 1 / (20 * (K : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hs.1]
          have h1 : 1 / (20 * (K : ℝ) ^ 2) ≤ 1 / (20 * (K : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          calc s * |d j| ≤ 1 * (1 / (20 * (K : ℝ))) := mul_le_mul hs.2 ((hd_abs j).trans h1) (abs_nonneg _) (by norm_num)
            _ = 1 / (20 * (K : ℝ)) := one_mul _
        have hq : |s * d j| / w j ≤ 1 / (14 * (K : ℝ)) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          have : |s * d j| * (14 * (K : ℝ)) ≤ (1 / (20 * (K : ℝ))) * (14 * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right hdj (by positivity)
          have heq : (1 / (20 * (K : ℝ))) * (14 * (K : ℝ)) = 7 / 10 := by field_simp [hKpos.ne']; ring
          linarith
        have hsub : ws s j / w j - 1 = s * d j / w j := by
          dsimp only [ws, d]; field_simp [(by linarith : w j ≠ 0)]; ring
        have habs : |ws s j / w j - 1| ≤ 1 / (14 * (K : ℝ)) := by
          rw [hsub, abs_div, abs_of_pos (by linarith : 0 < w j)]; exact hq
        have := abs_le.mp habs; exact ⟨by linarith, by linarith⟩
      have hprod_eq : prefixProdW (ws s) m.val =
          prefixProdW w m.val * ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) := by
        unfold prefixProdW; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hj : j.val ≤ m.val
        · simp only [hj, ↓reduceIte]; field_simp [(by linarith [(hw_band j).1] : w j ≠ 0)]
        · simp [hj]
      have hup : ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) ≤ 10 / 9 := by
        have h1 : ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) ≤
            (1 + 1 / (14 * (K : ℝ))) ^ K := by
          calc _ ≤ ∏ _j : Fin K, (1 + 1 / (14 * (K : ℝ))) := Finset.prod_le_prod
                (fun j _ => by split_ifs; exact le_trans (by linarith [show 1 / (14 * (K : ℝ)) ≤ 1 / 14 from div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)]) (hfac j).1; norm_num)
                (fun j _ => by split_ifs; exact (hfac j).2; linarith [show (0 : ℝ) ≤ 1 / (14 * (K : ℝ)) by positivity])
            _ = _ := by simp
        have h2 : (1 + 1 / (14 * (K : ℝ))) ^ K ≤ Real.exp (1 / 14) := by
          calc (1 + 1 / (14 * (K : ℝ))) ^ K
              ≤ (Real.exp (1 / (14 * (K : ℝ)))) ^ K := pow_le_pow_left₀ (by positivity)
                  (by linarith [Real.add_one_le_exp (1 / (14 * (K : ℝ)))]) K
            _ = Real.exp ((K : ℝ) * (1 / (14 * (K : ℝ)))) := by rw [← Real.exp_nat_mul]
            _ = Real.exp (1 / 14) := by congr 1; field_simp [hKpos.ne']
        have h3 : Real.exp (1 / 14) ≤ 10 / 9 := by
          have := Real.exp_bound (x := (1 / 14 : ℝ)) (by norm_num) (n := 2) (by norm_num)
          rw [abs_le] at this
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.factorial_succ, Nat.factorial_zero, pow_zero, pow_one, Nat.cast_one, Nat.cast_mul] at this
          norm_num at this; linarith
        linarith
      have h14_nn : (0 : ℝ) ≤ 1 / (14 * (K : ℝ)) := by positivity
      have h14_le : 1 / (14 * (K : ℝ)) ≤ 1 / 14 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hlo : 9 / 10 ≤ ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) := by
        have h1 : (1 - 1 / (14 * (K : ℝ))) ^ K ≤
            ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) := by
          calc _ = ∏ _j : Fin K, (1 - 1 / (14 * (K : ℝ))) := by simp
            _ ≤ _ := Finset.prod_le_prod
                (fun _ _ => by linarith)
                (fun j _ => by split_ifs; exact (hfac j).1; linarith)
        have h2 : 1 - (K : ℝ) * (1 / (14 * (K : ℝ))) ≤ (1 - 1 / (14 * (K : ℝ))) ^ K :=
          one_sub_mul_le_pow_d59 h14_nn (by linarith) K
        have h3 : (K : ℝ) * (1 / (14 * (K : ℝ))) = 1 / 14 := by field_simp [hKpos.ne']
        linarith
      have hpm0 := abs_le.mp (hp_abs m)
      have h8 : 1 / (8 * (K : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      rw [hprod_eq]
      set p0 := prefixProdW w m.val
      generalize hP_eq : ∏ j : Fin K, (if j.val ≤ m.val then ws s j / w j else 1) = P at hup hlo ⊢
      exact ⟨by nlinarith, by nlinarith⟩
    -- Now bound second derivative of φ(s) = staircaseLoss 1 (ws s) on [0, 1]
    let φ : ℝ → ℝ := fun s => staircaseLoss (fun _ => 1) (ws s)
    let p' : ℝ → Fin K → ℝ := fun s m => ∑ i : Fin K, if i.val ≤ m.val then prodExcept (ws s) m.val i * d i else 0
    let p'' : ℝ → Fin K → ℝ := fun s m =>
      ∑ i : Fin K, if i.val ≤ m.val then
        (∑ j ∈ Finset.univ.erase i,
          if j.val ≤ m.val ∧ j ≠ i then
            (∏ k ∈ (Finset.univ.erase i).erase j,
              if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
          else 0) * d i else 0
    let φ' : ℝ → ℝ := fun s => ∑ m : Fin K, (prefixProdW (ws s) m.val - 1) * p' s m
    let φ'' : ℝ → ℝ := fun s => ∑ m : Fin K, (p' s m ^ 2 + (prefixProdW (ws s) m.val - 1) * p'' s m)
    have hφ'_d : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s => by
      unfold φ staircaseLoss
      have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun m _ =>
        (((stair_prod_line_derivs w d m s).1.sub_const 1).pow 2)).const_mul (1 / 2 : ℝ)
      refine hs.congr_deriv ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by dsimp only [p']; ring
    have hφ''_d : ∀ s : ℝ, HasDerivAt φ' (φ'' s) s := fun s => by
      unfold φ'
      refine (HasDerivAt.fun_sum fun m _ =>
        ((stair_prod_line_derivs w d m s).1.sub_const 1).mul
          (stair_prod_line_derivs w d m s).2).congr_deriv ?_
      exact Finset.sum_congr rfl fun m _ => by dsimp only [p', p'']; ring
    have hφ''_bd : ∀ s ∈ Icc (0 : ℝ) 1, φ'' s ≤ 5 * (K : ℝ) ^ 2 * η ^ 2 * gSq := fun s hs => by
      have hws := hws_band s hs
      have hp := hratio_le s hs
      have hpe_bd : ∀ (m i : Fin K), i.val ≤ m.val → |prodExcept (ws s) m.val i| ≤ 2 := fun m i hi => by
        have heq : prefixProdW (ws s) m.val = ws s i * prodExcept (ws s) m.val i := by
          unfold prefixProdW prodExcept
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ m.val then ws s j else 1) (Finset.mem_univ i)]
          simp only [hi, ↓reduceIte]; congr 1
          rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ m.val ∧ j ≠ i then ws s j else 1) (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
          exact Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
        have hw_lo := (hws i).1
        have hp_hi := (hp m).2
        have hpe_nn : 0 ≤ prodExcept (ws s) m.val i :=
          prodExcept_nonneg_of_nonneg (fun j => by linarith [(hws j).1]) m.val i
        rw [abs_of_nonneg hpe_nn]; nlinarith
      have hpe2_bd : ∀ (m i j : Fin K), i.val ≤ m.val → j.val ≤ m.val → j ≠ i →
          |∏ k ∈ (Finset.univ.erase i).erase j,
            if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1| ≤ 3 := fun m i j hi hj hji => by
        have heq : prodExcept (ws s) m.val i = ws s j *
            ∏ k ∈ (Finset.univ.erase i).erase j,
              if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1 := by
          unfold prodExcept
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
          rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
          rw [if_pos ⟨hj, hji⟩]; congr 1
          exact Finset.prod_congr rfl fun k hk => by
            have hkj := Finset.ne_of_mem_erase hk
            have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [hki, hkj]
        have hp1 := hpe_bd m i hi
        have hnn : 0 ≤ ∏ k ∈ (Finset.univ.erase i).erase j,
            if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1 :=
          Finset.prod_nonneg fun k _ => by split_ifs; linarith [(hws k).1]; norm_num
        rw [abs_of_nonneg hnn]
        have hw_lo := (hws j).1
        have hp1_le : prodExcept (ws s) m.val i ≤ 2 := (le_abs_self _).trans hp1
        nlinarith
      have hterm_d : ∀ m : Fin K, p' s m ^ 2 ≤ 4 * (K : ℝ) * (η ^ 2 * gSq) := fun m => by
        have hcs := sq_sum_le_card_mul_sum_sq_d59 (Finset.univ : Finset (Fin K))
          (fun i => if i.val ≤ m.val then prodExcept (ws s) m.val i * d i else 0)
        rw [Finset.card_fin] at hcs
        have hs1 : ∑ i : Fin K, (if i.val ≤ m.val then prodExcept (ws s) m.val i * d i else 0) ^ 2 ≤
            4 * (η ^ 2 * gSq) := by
          have : 4 * (η ^ 2 * gSq) = ∑ i : Fin K, 4 * d i ^ 2 := by
            dsimp only [gSq, d]; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this]
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hi : i.val ≤ m.val
          · simp only [hi, ↓reduceIte, mul_pow]
            have hpe2 : prodExcept (ws s) m.val i ^ 2 ≤ 4 := by
              rw [← sq_abs]; nlinarith [hpe_bd m i hi, abs_nonneg (prodExcept (ws s) m.val i)]
            nlinarith [sq_nonneg (d i)]
          · simp only [hi, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]; positivity
        dsimp only [p']; nlinarith
      have hterm_d2 : ∀ m : Fin K, |p'' s m| ≤ 3 * (K : ℝ) * (η ^ 2 * gSq) := fun m => by
        have hsum_d_sq : ∑ i : Fin K, |d i| ≤ Real.sqrt ((K : ℝ) * (η ^ 2 * gSq)) := by
          have hcs := sq_sum_le_card_mul_sum_sq_d59 (Finset.univ : Finset (Fin K))
            (fun i => |d i|)
          rw [Finset.card_fin] at hcs
          have hsq_eq : ∑ i : Fin K, |d i| ^ 2 = η ^ 2 * gSq := by
            dsimp only [gSq, d]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [sq_abs]; ring
          rw [hsq_eq] at hcs
          exact Real.le_sqrt_of_sq_le hcs
        have h1 : |p'' s m| ≤ 3 * (∑ i : Fin K, |d i|) ^ 2 := by
          calc |p'' s m|
              ≤ ∑ i : Fin K, |if i.val ≤ m.val then
                  (∑ j ∈ Finset.univ.erase i,
                    if j.val ≤ m.val ∧ j ≠ i then
                      (∏ k ∈ (Finset.univ.erase i).erase j,
                        if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
                    else 0) * d i else 0| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin K, (3 * ∑ j : Fin K, |d j|) * |d i| :=
                Finset.sum_le_sum fun i _ => by
                  by_cases hi : i.val ≤ m.val
                  · simp only [hi, ↓reduceIte, abs_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                    calc |∑ j ∈ Finset.univ.erase i,
                            if j.val ≤ m.val ∧ j ≠ i then
                              (∏ k ∈ (Finset.univ.erase i).erase j,
                                if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
                            else 0|
                        ≤ ∑ j ∈ Finset.univ.erase i,
                            |if j.val ≤ m.val ∧ j ≠ i then
                              (∏ k ∈ (Finset.univ.erase i).erase j,
                                if k.val ≤ m.val ∧ k ≠ i ∧ k ≠ j then ws s k else 1) * d j
                            else 0| := Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ j ∈ Finset.univ.erase i, 3 * |d j| :=
                          Finset.sum_le_sum fun j _ => by
                            split_ifs with hj
                            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hpe2_bd m i j hi hj.1 hj.2) (abs_nonneg _)
                            · simp only [abs_zero]; positivity
                      _ ≤ ∑ j : Fin K, 3 * |d j| := Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
                      _ = 3 * ∑ j : Fin K, |d j| := (Finset.mul_sum _ _ _).symm
                  · simp only [hi, ↓reduceIte, abs_zero]; positivity
            _ = 3 * (∑ i : Fin K, |d i|) ^ 2 := by rw [← Finset.mul_sum]; ring
        have hsq : (∑ i : Fin K, |d i|) ^ 2 ≤ (K : ℝ) * (η ^ 2 * gSq) := by
          calc (∑ i : Fin K, |d i|) ^ 2
              ≤ (Real.sqrt ((K : ℝ) * (η ^ 2 * gSq))) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_d_sq 2
            _ = (K : ℝ) * (η ^ 2 * gSq) := Real.sq_sqrt (by positivity)
        linarith
      calc φ'' s
          ≤ ∑ m : Fin K, (p' s m ^ 2 + |prefixProdW (ws s) m.val - 1| * |p'' s m|) :=
            Finset.sum_le_sum fun m _ => by
              have h := le_abs_self ((prefixProdW (ws s) m.val - 1) * p'' s m)
              rw [abs_mul] at h; linarith
        _ ≤ ∑ _m : Fin K, (4 * (K : ℝ) * (η ^ 2 * gSq) + (1 / 4) * (3 * (K : ℝ) * (η ^ 2 * gSq))) :=
            Finset.sum_le_sum fun m _ => by
              have hp_d : |prefixProdW (ws s) m.val - 1| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(hp m).1], by linarith [(hp m).2]⟩
              nlinarith [hterm_d m, hterm_d2 m, abs_nonneg (p'' s m)]
        _ = (19 / 4 : ℝ) * (K : ℝ) ^ 2 * η ^ 2 * gSq := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
        _ ≤ 5 * (K : ℝ) ^ 2 * η ^ 2 * gSq := by nlinarith [show (0 : ℝ) ≤ (K : ℝ) ^ 2 * η ^ 2 * gSq by positivity]
    -- Apply MVT to ψ(s) = φ(s) - φ(0) - s φ'(0) - (5/2) K² η² gSq s²
    have hφ'0 : φ' 0 = -η * gSq := by
      have hd0 := hasDerivAt_staircaseLoss_line (fun _ => 1) w d 0
      have heq := (hφ'_d 0).unique (by simpa [φ, ws] using hd0)
      rw [heq]; dsimp only [d, g, gSq]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    set M := 5 * (K : ℝ) ^ 2 * η ^ 2 * gSq
    let ψ : ℝ → ℝ := fun s => φ s - φ 0 - s * φ' 0 - (M / 2) * s ^ 2
    let ψ' : ℝ → ℝ := fun s => φ' s - φ' 0 - M * s
    have hψ_d : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s => by
      dsimp only [ψ, ψ']
      exact (((hφ'_d s).sub_const (φ 0)).sub ((hasDerivAt_id s).mul_const (φ' 0))).sub
        (((hasDerivAt_pow 2 s).const_mul (M / 2))) |>.congr_deriv (by ring)
    have hψ'_anti : AntitoneOn ψ' (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ => (((hφ''_d s).sub_const _).sub ((hasDerivAt_id s).const_mul M)).continuousAt.continuousWithinAt)
        (fun s _ => (((hφ''_d s).sub_const _).sub ((hasDerivAt_id s).const_mul M)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have hsI := interior_subset hs
          have h : HasDerivAt (fun x => φ' x - φ' 0 - M * x) (φ'' s - M) s :=
            ((hφ''_d s).sub_const (φ' 0)).sub (((hasDerivAt_id s).const_mul M).congr_deriv (mul_one M))
          change deriv (fun x => φ' x - φ' 0 - M * x) s ≤ 0
          rw [h.deriv]; linarith [hφ''_bd s hsI])
    have hψ_anti : AntitoneOn ψ (Icc (0 : ℝ) 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (fun s _ => (hψ_d s).continuousAt.continuousWithinAt)
        (fun s _ => (hψ_d s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hψ_d s).deriv]
          have h := hψ'_anti ⟨le_rfl, by norm_num⟩ (interior_subset hs) (interior_subset hs).1
          dsimp only [ψ'] at h ⊢; linarith)
    have hdesc_raw : φ 1 ≤ φ 0 - η * gSq + (M / 2) := by
      have h := hψ_anti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
      dsimp only [ψ] at h; rw [hφ'0] at h; linarith
    have hdesc : φ 1 ≤ φ 0 - (η / 2) * gSq := by
      have hM_le : M ≤ η * gSq := by
        dsimp only [M]
        have h1 : 5 * (K : ℝ) ^ 2 * η ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hη_hi (by positivity : 0 ≤ 5 * (K : ℝ) ^ 2)
          have heq : 5 * (K : ℝ) ^ 2 * (1 / (5 * (K : ℝ) ^ 2)) = 1 := by field_simp [hKpos.ne']
          linarith
        nlinarith [show (0 : ℝ) ≤ η * gSq by positivity]
      linarith
    have hpl : (1 / 5 : ℝ) * staircaseLoss (fun _ => 1) w ≤ gSq := by
      have hp_lo : ∀ m : Fin K, (7 / 8 : ℝ) ≤ |prefixProdW w m.val| := fun m => by
        have := abs_le.mp (hp_abs m)
        have h8 : 1 / (8 * (K : ℝ)) ≤ 1 / 8 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        rw [abs_of_pos (by linarith)]; linarith
      have hw_hi : ∀ i : Fin K, |w i| ≤ 9 / 7 := fun i => by
        have := hw_band i; rw [abs_of_pos (by linarith)]; linarith
      have h := staircase_K_indep_pl_pos (fun _ => 1) w (B := 9 / 7) (c := 7 / 8)
        (by norm_num) (by norm_num) hw_hi hp_lo
      have hconst : (1 / 5 : ℝ) ≤ (7 / 8 : ℝ) ^ 2 / (2 * (9 / 7 : ℝ) ^ 2) := by norm_num
      have hLnn : 0 ≤ staircaseLoss (fun _ => 1) w := by
        unfold staircaseLoss; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      exact (mul_le_mul_of_nonneg_right hconst hLnn).trans h
    have hφ1_eq : φ 1 = staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η w) := by
      dsimp only [φ, ws, d]; congr 1; ext i; rw [stairGDStep_apply]; simp [g]
    have hφ0_eq : φ 0 = staircaseLoss (fun _ => 1) w := by
      dsimp only [φ, ws]; simp
    rw [hφ1_eq, hφ0_eq] at hdesc
    nlinarith
  have hρ_nn : 0 ≤ 1 - η / 10 := by
    have : η ≤ 1 / 5 := hη_hi.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith))
    linarith
  have hmain : ∀ n : ℕ, staircaseLoss (fun _ => 1) (wn n) ≤ (1 - η / 10) ^ n * staircaseLoss (fun _ => 1) w₀ ∧
      staircaseLoss (fun _ => 1) (wn n) ≤ 1 / (128 * (K : ℝ) ^ 2) := fun n => by
    induction n with
    | zero => exact ⟨by dsimp only [wn]; simp, by dsimp only [wn]; exact hw₀⟩
    | succ k ih =>
      have hnext : wn (k + 1) = stairGDStep (fun _ => 1) η (wn k) := by
        dsimp only [wn]; rw [Function.iterate_succ_apply']
      rw [hnext]
      have hs := hstep (wn k) ih.2
      have h1 : staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η (wn k)) ≤
          (1 - η / 10) ^ (k + 1) * staircaseLoss (fun _ => 1) w₀ := by
        calc _ ≤ (1 - η / 10) * staircaseLoss (fun _ => 1) (wn k) := hs
          _ ≤ (1 - η / 10) * ((1 - η / 10) ^ k * staircaseLoss (fun _ => 1) w₀) :=
              mul_le_mul_of_nonneg_left ih.1 hρ_nn
          _ = (1 - η / 10) ^ (k + 1) * staircaseLoss (fun _ => 1) w₀ := by rw [pow_succ']; ring
      have h2 : staircaseLoss (fun _ => 1) (stairGDStep (fun _ => 1) η (wn k)) ≤
          1 / (128 * (K : ℝ) ^ 2) := by
        calc _ ≤ (1 - η / 10) * staircaseLoss (fun _ => 1) (wn k) := hs
          _ ≤ 1 * staircaseLoss (fun _ => 1) (wn k) := mul_le_mul_of_nonneg_right (by linarith) (by unfold staircaseLoss; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          _ ≤ 1 / (128 * (K : ℝ) ^ 2) := by linarith [ih.2]
      exact ⟨h1, h2⟩
  exact ⟨fun n => (hmain n).2, fun n => (hmain n).1, fun n => by
    have hb := (hbox_of_L (wn n) (hmain n).2).2.2
    linarith [(hmain n).1]⟩

/-- **Exact `K`-Independent Preconditioned / Gauss–Newton Contrast (`κ = 1` vs `Θ(K²)`)**:
Replacing Euclidean GD by `stairGNStep` (`H(1)⁻¹`-preconditioned) yields the exact linearized
update `δ ↦ (1 - η) • δ` for ALL `K : ℕ` — exact 1-step solve at `η = 1` and `K`-independent
stability for all `0 < η < 2`! -/
theorem stairGNStep_linear_exact (K : ℕ) (η : ℝ) (δ : Fin K → ℝ) :
    (∀ i : Fin K,
      HasDerivAt (fun ε : ℝ => stairGNStep K η (fun j => 1 + ε * δ j) i) ((1 - η) * δ i) 0) ∧
    (∀ δ : Fin K → ℝ, δ - η • (stairLap1 K).mulVec ((stairHess1 K).mulVec δ) = (1 - η) • δ) := by
  constructor
  · intro i
    have h1 : HasDerivAt (fun ε : ℝ => 1 + ε * δ i) (δ i) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (δ i)).const_add 1 |>.congr_deriv (by ring)
    have h2 : HasDerivAt (fun ε : ℝ =>
        η * ∑ j : Fin K, stairLap1 K i j * stairNegGrad (fun _ => 1) (fun k => 1 + ε * δ k) j)
        (η * ∑ j : Fin K, stairLap1 K i j * (- (stairHess1 K).mulVec δ j)) 0 :=
      (HasDerivAt.fun_sum fun j _ =>
        (hasDerivAt_stairNegGrad_at_one δ j).const_mul (stairLap1 K i j)).const_mul η
    refine (h1.add h2).congr_deriv ?_
    have hinv : ∑ j : Fin K, stairLap1 K i j * ((stairHess1 K).mulVec δ j) = δ i := by
      have h := congr_fun (show (stairLap1 K).mulVec ((stairHess1 K).mulVec δ) = δ by
        rw [Matrix.mulVec_mulVec, stairLap1_mul_stairHess1, Matrix.one_mulVec]) i
      simpa [Matrix.mulVec, dotProduct] using h
    have hneg : ∑ j : Fin K, stairLap1 K i j * (- (stairHess1 K).mulVec δ j) = - δ i := by
      rw [← hinv, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hneg]; ring
  · intro d
    rw [Matrix.mulVec_mulVec, stairLap1_mul_stairHess1, Matrix.one_mulVec]
    ext i; simp [Pi.sub_apply, Pi.smul_apply]; ring

/-! ### 6. Concrete Spectral & Step-Size Separation Witness (`K = 1, 2, 4, 10`) -/

/-- **Concrete `D59` Witness (`K = 1, 2, 4, 10`)**:
1. `K = 1`: `λ_max = λ_min = 1`, `κ = 1`.
2. `K = 2`: exact `H(1) = ![![2, 1], [1, 1]]`, `η = 4 / 5` strictly increases `staircaseLoss`
   arbitrarily close to `(1, 1)`.
3. `K = 4`: `κ > 28`, `η = 1 / 4` strictly increases `staircaseLoss` arbitrarily close to `1`.
4. `K = 10`: `λ_max > 44`, `κ > 170`, forcing `η₀ ≤ 1 / 19` (a `> 38×` shrinkage vs `K = 1`!). -/
theorem d59_staircase_spectral_witness :
    (stairEigVal 1 ⟨0, by omega⟩ = 1) ∧
    (stairHess1 2 = ![![(2 : ℝ), 1], ![1, 1]]) ∧
    (8 * Real.sin (Real.pi / 10) ^ 2 < (4 / 5 : ℝ) ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        staircaseLoss (fun _ => 1) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i) <
          staircaseLoss (fun _ => 1)
            (stairGDStep (fun _ => 1) (4 / 5) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i))) ∧
    (28 < stairEigVal 4 ⟨0, by omega⟩ / stairEigVal 4 ⟨3, by omega⟩ ∧
      8 * Real.sin (Real.pi / 18) ^ 2 < (1 / 4 : ℝ)) ∧
    (44 < stairEigVal 10 ⟨0, by omega⟩ ∧
      170 < stairEigVal 10 ⟨0, by omega⟩ / stairEigVal 10 ⟨9, by omega⟩ ∧
      8 * Real.sin (Real.pi / 42) ^ 2 < 1 / 19) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hK1 : stairEigVal 1 ⟨0, by omega⟩ = 1 := by
    unfold stairEigVal stairTheta
    have : (2 * ((0 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1) / 2 = Real.pi / 6 := by
      push_cast; ring
    rw [this, Real.sin_pi_div_six]; norm_num
  have hH2 : stairHess1 2 = ![![(2 : ℝ), 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [stairHess1_apply]
  have hsin_le_pow : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi →
      8 * Real.sin x ^ 2 ≤ 8 * x ^ 2 := fun x hx0 hxp => by
    have hs := Real.sin_le hx0
    have hsnn := Real.sin_nonneg_of_nonneg_of_le_pi hx0 hxp
    nlinarith
  have h2_lt : 8 * Real.sin (Real.pi / 10) ^ 2 < (4 / 5 : ℝ) := by
    have h := hsin_le_pow (Real.pi / 10) (by positivity) (by linarith)
    nlinarith [Real.pi_pos]
  have h2_inc : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      staircaseLoss (fun _ => 1) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i) <
        staircaseLoss (fun _ => 1)
          (stairGDStep (fun _ => 1) (4 / 5) (fun i => 1 + ε * stairEigVec 2 ⟨0, by omega⟩ i)) := by
    have h2_lt' : 8 * Real.sin (Real.pi / (4 * ((2 : ℕ) : ℝ) + 2)) ^ 2 < 4 / 5 := by
      rw [show (4 * ((2 : ℕ) : ℝ) + 2) = 10 by norm_num]; exact h2_lt
    obtain ⟨ε₀, hε₀, h⟩ := staircase_gd_step_increase_of_gt_crit (K := 2) (by omega)
      (η := 4 / 5) h2_lt'
    exact ⟨ε₀, hε₀, fun ε h1 h2 => (h ε h1 h2).2.1⟩
  have h4_cond : 28 < stairEigVal 4 ⟨0, by omega⟩ / stairEigVal 4 ⟨3, by omega⟩ := by
    have hs := stairHess1_spectral_sandwich (K := 4) (by omega)
    have hmin_eq : stairEigVal 4 ⟨3, by omega⟩ = (4 * Real.cos (Real.pi / 9) ^ 2)⁻¹ := by
      have h := hs.1; rw [show (2 * ((4 : ℕ) : ℝ) + 1) = 9 by norm_num] at h; exact h
    have hmax_eq : stairEigVal 4 ⟨0, by omega⟩ = (4 * Real.sin (Real.pi / 18) ^ 2)⁻¹ := by
      have h := hs.2.1; rw [show (4 * ((4 : ℕ) : ℝ) + 2) = 18 by norm_num] at h; exact h
    have hsin_hi : Real.sin (Real.pi / 18) ≤ Real.pi / 18 := Real.sin_le (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi / 18) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hcos_lo : 1 - (Real.pi / 9) ^ 2 / 2 ≤ Real.cos (Real.pi / 9) := Real.one_sub_sq_div_two_le_cos
    have hcos_pos : 0 < Real.cos (Real.pi / 9) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hmax_eq, hmin_eq, show (4 * Real.sin (Real.pi / 18) ^ 2)⁻¹ / (4 * Real.cos (Real.pi / 9) ^ 2)⁻¹ = Real.cos (Real.pi / 9) ^ 2 / Real.sin (Real.pi / 18) ^ 2 by field_simp [hsin_pos.ne', hcos_pos.ne']]
    rw [lt_div_iff₀ (by positivity)]
    have hcos_num : (0.93 : ℝ) ≤ Real.cos (Real.pi / 9) := by nlinarith [hpi_hi, hpi_lo]
    have hsin_num : Real.sin (Real.pi / 18) ≤ (0.175 : ℝ) := by linarith [hpi_hi]
    have h1 : 28 * Real.sin (Real.pi / 18) ^ 2 ≤ 28 * (0.175 : ℝ) ^ 2 := by nlinarith
    have h2 : (0.93 : ℝ) ^ 2 ≤ Real.cos (Real.pi / 9) ^ 2 := by nlinarith
    linarith
  have h4_lt : 8 * Real.sin (Real.pi / 18) ^ 2 < (1 / 4 : ℝ) := by
    have h := hsin_le_pow (Real.pi / 18) (by positivity) (by linarith)
    nlinarith [Real.pi_pos]
  have h10_spec := stairHess1_spectral_sandwich (K := 10) (by omega)
  have h10_max : 44 < stairEigVal 10 ⟨0, by omega⟩ := by
    have h := h10_spec.2.2.2.2.1
    have hnum : (44 : ℝ) < (2 * ((10 : ℕ) : ℝ) + 1) ^ 2 / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have hpi2 : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith [hpi_lo, hpi_hi]
      have hsq : (2 * ((10 : ℕ) : ℝ) + 1) ^ 2 = 441 := by norm_num
      linarith
    linarith
  have h10_cond : 170 < stairEigVal 10 ⟨0, by omega⟩ / stairEigVal 10 ⟨9, by omega⟩ := by
    have hmin_eq : stairEigVal 10 ⟨9, by omega⟩ = (4 * Real.cos (Real.pi / 21) ^ 2)⁻¹ := by
      have h := h10_spec.1; rw [show (2 * ((10 : ℕ) : ℝ) + 1) = 21 by norm_num] at h; exact h
    have hmax_eq : stairEigVal 10 ⟨0, by omega⟩ = (4 * Real.sin (Real.pi / 42) ^ 2)⁻¹ := by
      have h := h10_spec.2.1; rw [show (4 * ((10 : ℕ) : ℝ) + 2) = 42 by norm_num] at h; exact h
    have hsin_hi : Real.sin (Real.pi / 42) ≤ Real.pi / 42 := Real.sin_le (by positivity)
    have hsin_pos : 0 < Real.sin (Real.pi / 42) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
    have hcos_lo : 1 - (Real.pi / 21) ^ 2 / 2 ≤ Real.cos (Real.pi / 21) := Real.one_sub_sq_div_two_le_cos
    have hcos_pos : 0 < Real.cos (Real.pi / 21) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    rw [hmax_eq, hmin_eq, show (4 * Real.sin (Real.pi / 42) ^ 2)⁻¹ / (4 * Real.cos (Real.pi / 21) ^ 2)⁻¹ = Real.cos (Real.pi / 21) ^ 2 / Real.sin (Real.pi / 42) ^ 2 by field_simp [hsin_pos.ne', hcos_pos.ne']]
    rw [lt_div_iff₀ (by positivity)]
    have hcos_num : (0.98 : ℝ) ≤ Real.cos (Real.pi / 21) := by nlinarith [hpi_hi, hpi_lo]
    have hsin_num : Real.sin (Real.pi / 42) ≤ (0.075 : ℝ) := by linarith [hpi_hi]
    have h1 : 170 * Real.sin (Real.pi / 42) ^ 2 ≤ 170 * (0.075 : ℝ) ^ 2 := by nlinarith
    have h2 : (0.98 : ℝ) ^ 2 ≤ Real.cos (Real.pi / 21) ^ 2 := by nlinarith
    linarith
  have h10_lt : 8 * Real.sin (Real.pi / 42) ^ 2 < 1 / 19 := by
    have h := hsin_le_pow (Real.pi / 42) (by positivity) (by linarith)
    nlinarith [Real.pi_pos]
  exact ⟨hK1, hH2, ⟨h2_lt, h2_inc⟩, ⟨h4_cond, h4_lt⟩, ⟨h10_max, h10_cond, h10_lt⟩⟩

end TheoryLab.NNSubRiemannian.D59StaircaseHessianSpectrum
