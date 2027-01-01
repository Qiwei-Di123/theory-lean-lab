import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M42MultiDimSobolevChinchillaAndReLUNTK

/-!
# M43 (`M-4` | `M32 × M42`):
# Exact Discrete 1D ReLU Neural-Net NTK `a = 4` Eigenvalue Law (`Θ(m^{-4})` via Courant–Fischer),
# First-Principles `Θ(t^{-(b-1)/4})` Scaling Law & 2× Heaviside-vs-ReLU Smoothness Separation

Closes the primary open gap left by `M42` in `FRAMEWORK.md` **`M-4`** (*"open: ReLU `a = 4`
eigenvalue asymptotic"*):

1. **Exact Clamped Boundary-Laplacian Isometry (`‖D² x‖₂² = ‖Dᵀ D x‖₂²` on `V₀`)**:
   - `diff_sq_sub_lap_sq_eq`: For ALL `N ≥ 1` and ALL `y : Fin N → ℝ`,
     `‖D y‖₂² - ‖Dᵀ y‖₂² = y₀² - y_{N-1}²`.
   - On the codimension-`≤ 2` subspace `V₀ = {x | (D x)₀ = 0 ∧ (D x)_{N-1} = 0}`:
     **`xᵀ ((D²)ᵀ D²) x = xᵀ (Dᵀ D)² x` identically!**

2. **Self-Contained Finite-Dimensional Courant–Fischer Min-Max / Max-Min Theorem**:
   - `sym_sorted_eigenbasis`: Ascending eigenvalues `σ₀ ≤ ⋯ ≤ σ_{N-1}` with orthonormal basis `b`
     via `Matrix.IsHermitian` + `Tuple.sort`.
   - `courant_fischer_le` & `courant_fischer_ge`: Subspace intersection bounds (`finrank ≥ k + 1`
     gives `σ_k ≤ M`; `finrank ≥ N - k` gives `L ≤ σ_k`).

3. **All-`N`, All-`m ∈ {1, ..., N}` Two-Sided `m^{-4}` ReLU NTK Eigenvalue Law & `M32` Scaling**:
   - `reluNormEig_two_sided`: For ALL `N ≥ 1` and ALL `1 ≤ m ≤ N`, the `(2N + 1)^{-4}`-normalized
     `m`-th largest eigenvalue `λ̃_m` of the discrete 1D ReLU NTK `R Rᵀ = ((D²)ᵀ D²)⁻¹` obeys:
     **`(10000 π⁴)⁻¹ m^{-4} ≤ λ̃_m ≤ 16 m^{-4}`** (zero asymptotic handwaving, exact constants!).
   - `relu_ntk_emergent_scaling`: Bridges directly into `M32.spectral_transfer_to_m04` to derive
     the **exact `a = 4` ReLU NTK neural scaling law `Θ(t^{-(b-1)/4})`** for ALL `b > 1`!
   - `relu_vs_heaviside_scaling_separation`: For ALL `b > 1`, ReLU's scaling exponent `(b - 1) / 4`
     is **strictly half** of `M42`'s Heaviside exponent `(b - 1) / 2`!

4. **Concrete Witness (`m43_relu_ntk_eigen_scaling_witness`)**:
   - `N = 4`: exact boundary identity on `y = ![0, 1, 2, 0]`, `N = 4` ReLU spectral band,
     and `b = 5`: exact scaling exponents `1` (ReLU, `a = 4`) vs `2` (Heaviside, `a = 2`).
-/

open scoped BigOperators Matrix
open TheoryLab.NNSubRiemannian.M32
open TheoryLab.NNSubRiemannian.M42ScalingAndNTK

namespace TheoryLab.NNSubRiemannian.M43ReLUNTKScaling

/-! ### 1. Exact Boundary Identity & Operator-Norm Envelopes -/

/-- Exact energy difference between `D y` and `Dᵀ y`: `‖D y‖₂² - ‖Dᵀ y‖₂² = y₀² - y_{N-1}²`. -/
lemma diff_norm_sq_eq_trans_add_boundary {N : ℕ} (hN : 1 ≤ N) (y : Fin N → ℝ) :
    dotProduct ((diffMat N).mulVec y) ((diffMat N).mulVec y) -
      dotProduct (((diffMat N)ᵀ).mulVec y) (((diffMat N)ᵀ).mulVec y) =
      y ⟨0, hN⟩ ^ 2 - y ⟨N - 1, by omega⟩ ^ 2 := by
  have hDv : ∀ i : Fin N, (diffMat N).mulVec y i =
      if h : i.val = 0 then y i else y i - y ⟨i.val - 1, by omega⟩ := fun i => by
    simp only [Matrix.mulVec, dotProduct, diffMat]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hi0, ↓reduceDIte]
      let ip : Fin N := ⟨i.val - 1, by omega⟩
      have hne : i ≠ ip := fun h => by have := congr_arg Fin.val h; dsimp only [ip] at this; omega
      have hEq : ip.val + 1 = i.val := by dsimp only [ip]; omega
      rw [Finset.sum_eq_add i ip hne]
      · simp [hne, hEq, ip]; ring
      · intro j _ ⟨hji, hjip⟩
        have hno : ¬ (j.val + 1 = i.val) := fun h => hjip (Fin.ext (by dsimp only [ip]; omega))
        rw [if_neg hji.symm, if_neg hno, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hDtv : ∀ i : Fin N, ((diffMat N)ᵀ).mulVec y i =
      if h : i.val + 1 = N then y i else y i - y ⟨i.val + 1, by omega⟩ := fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, diffMat]
    by_cases hl : i.val + 1 = N
    · simp only [hl, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hno : ¬ (i.val + 1 = j.val) := by omega
        rw [if_neg hji, if_neg hno, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hl, ↓reduceDIte]
      let inx : Fin N := ⟨i.val + 1, by omega⟩
      have hne : i ≠ inx := fun h => by have := congr_arg Fin.val h; dsimp only [inx] at this; omega
      rw [Finset.sum_eq_add i inx hne]
      · simp [hne.symm, inx]; ring
      · intro j _ ⟨hji, hjn⟩
        have hno : ¬ (i.val + 1 = j.val) := fun h => hjn (Fin.ext (by dsimp only [inx]; omega))
        simp [hji, hno]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : dotProduct ((diffMat N).mulVec y) ((diffMat N).mulVec y) =
      y ⟨0, hN⟩ ^ 2 + ∑ i : Fin (N - 1), (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2 := by
    simp only [dotProduct]
    have hrew : ∑ i : Fin N, (diffMat N).mulVec y i * (diffMat N).mulVec y i =
        ∑ i : Fin N, (if h : i.val = 0 then y i else y i - y ⟨i.val - 1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hDv i, sq]
    rw [hrew]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))]
    simp only [↓reduceDIte]
    congr 1
    refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
      have hne : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ h₁ i₂ h₂ h => by
        have n1 : i₁.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase h₁ (Fin.ext h0)
        have n2 : i₂.val ≠ 0 := fun h0 => Finset.ne_of_mem_erase h₂ (Fin.ext h0)
        have := congr_arg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
      (fun j _ => ⟨⟨j.val + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congr_arg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩,
        Fin.ext (by simp)⟩)
      (fun i hi => by
        have hne : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        simp only [hne, ↓reduceDIte]
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin N) = i := Fin.ext (by dsimp only; omega)
        simp [heq])
  have h2 : dotProduct (((diffMat N)ᵀ).mulVec y) (((diffMat N)ᵀ).mulVec y) =
      y ⟨N - 1, by omega⟩ ^ 2 + ∑ i : Fin (N - 1), (y ⟨i.val + 1, by omega⟩ - y ⟨i.val, by omega⟩) ^ 2 := by
    simp only [dotProduct]
    have hrew : ∑ i : Fin N, ((diffMat N)ᵀ).mulVec y i * ((diffMat N)ᵀ).mulVec y i =
        ∑ i : Fin N, (if h : i.val + 1 = N then y i else y i - y ⟨i.val + 1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [hDtv i, sq]
    rw [hrew]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨N - 1, by omega⟩ : Fin N))]
    simp only [show (N - 1) + 1 = N by omega, ↓reduceDIte]
    congr 1
    refine Finset.sum_bij (fun i hi => ⟨i.val, by
      have hne : i.val ≠ N - 1 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
      omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by
        have := congr_arg Fin.val h; dsimp only at this; omega, Finset.mem_univ _⟩,
        Fin.ext rfl⟩)
      (fun i hi => by
        have hne : i.val + 1 ≠ N := fun h => Finset.ne_of_mem_erase hi (Fin.ext (by dsimp only; have := i.isLt; omega))
        simp only [hne, ↓reduceDIte]; ring)
  rw [h1, h2]; ring

/-- Universal upper bound `‖D x‖₂² ≤ 4 ‖x‖₂²` and `‖D² x‖₂² ≤ 16 ‖x‖₂²`. -/
lemma diffMat_norm_sq_le_four {N : ℕ} (x : Fin N → ℝ) :
    dotProduct ((diffMat N).mulVec x) ((diffMat N).mulVec x) ≤ 4 * dotProduct x x := by
  have hterm : ∀ i : Fin N, ((diffMat N).mulVec x i) ^ 2 ≤
      2 * x i ^ 2 + (if h : 0 < i.val then 2 * x ⟨i.val - 1, by omega⟩ ^ 2 else 0) := fun i => by
    simp only [Matrix.mulVec, dotProduct, diffMat]
    by_cases hi0 : i.val = 0
    · simp only [hi0, lt_self_iff_false, ↓reduceDIte, add_zero]
      rw [Finset.sum_eq_single i]
      · simp; nlinarith [sq_nonneg (x i)]
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hipos : 0 < i.val := by omega
      simp only [hipos, ↓reduceDIte]
      let ip : Fin N := ⟨i.val - 1, by omega⟩
      have hne : i ≠ ip := fun h => by have := congr_arg Fin.val h; dsimp only [ip] at this; omega
      have hEq : ip.val + 1 = i.val := by dsimp only [ip]; omega
      rw [Finset.sum_eq_add i ip hne]
      · simp [hne, hEq, ip]; nlinarith [sq_nonneg (x i + x ip)]
      · intro j _ ⟨hji, hjip⟩
        have hno : ¬ (j.val + 1 = i.val) := fun h => hjip (Fin.ext (by dsimp only [ip]; omega))
        rw [if_neg hji.symm, if_neg hno, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hterm i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift : ∑ i : Fin N, (if h : 0 < i.val then 2 * x ⟨i.val - 1, by omega⟩ ^ 2 else 0) ≤
      2 * ∑ i : Fin N, x i ^ 2 := by
    rw [Finset.mul_sum]
    rw [show (∑ i : Fin N, if h : 0 < i.val then 2 * x ⟨i.val - 1, by omega⟩ ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => 0 < i.val),
          (if h : 0 < i.val then 2 * x ⟨i.val - 1, by omega⟩ ^ 2 else 0) by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : 0 < i.val <;> simp [h]]
    have heq : ∑ i ∈ Finset.univ.filter (fun i : Fin N => 0 < i.val),
        (if h : 0 < i.val then 2 * x ⟨i.val - 1, by omega⟩ ^ 2 else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val + 1 < N), 2 * x j ^ 2 :=
      Finset.sum_bij (fun i hi => ⟨i.val - 1, by omega⟩)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun i₁ h₁ i₂ h₂ h => by
          have p1 := (Finset.mem_filter.mp h₁).2; have p2 := (Finset.mem_filter.mp h₂).2
          have := congr_arg Fin.val h; dsimp only at this; exact Fin.ext (by omega))
        (fun j hj => ⟨⟨j.val + 1, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos j.val⟩, Fin.ext (by simp)⟩)
        (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
    rw [heq]
    exact Finset.sum_le_univ_sum_of_nonneg fun j => by positivity
  simp only [dotProduct, ← sq] at *; linarith

/-- Universal lower bound `‖x‖₂² ≤ (2 N + 1)⁴ ‖D² x‖₂²` via `x = R (D² x)` and `‖R‖_F² ≤ N⁴`. -/
lemma relu_inv_quad_ge_inv_quartic {N : ℕ} (x : Fin N → ℝ) :
    dotProduct x x ≤ ((2 * (N : ℝ) + 1) ^ 4) *
      dotProduct (((diffMat N * diffMat N)ᵀ * (diffMat N * diffMat N)).mulVec x) x := by
  set y : Fin N → ℝ := (diffMat N * diffMat N).mulVec x
  have hx : (reluMat N).mulVec y = x := by
    dsimp only [y]; rw [Matrix.mulVec_mulVec, (diffMat_sq_mul_reluMat N).1 |> Matrix.mul_eq_one_comm.mp, Matrix.one_mulVec]
  have hquad : dotProduct (((diffMat N * diffMat N)ᵀ * (diffMat N * diffMat N)).mulVec x) x =
      dotProduct y y := by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hquad]
  have hcs : dotProduct x x ≤ (∑ i : Fin N, ∑ j : Fin N, (reluMat N i j) ^ 2) * dotProduct y y := by
    rw [← hx]; simp only [dotProduct, Matrix.mulVec, ← sq]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => reluMat N i j) y
  have hfrob : ∑ i : Fin N, ∑ j : Fin N, (reluMat N i j) ^ 2 ≤ (N : ℝ) ^ 4 := by
    have hentry : ∀ i j : Fin N, (reluMat N i j) ^ 2 ≤ (N : ℝ) ^ 2 := fun i j => by
      unfold reluMat; split_ifs with h
      · have hle : ((i.val - j.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : i.val - j.val + 1 ≤ N)
        nlinarith [Nat.cast_nonneg (α := ℝ) (i.val - j.val + 1)]
      · simp
    calc ∑ i : Fin N, ∑ j : Fin N, (reluMat N i j) ^ 2
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, (N : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (N : ℝ) ^ 4 := by simp [Finset.sum_const]; ring
  have hN4 : (N : ℝ) ^ 4 ≤ (2 * (N : ℝ) + 1) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg N) (by linarith [Nat.cast_nonneg (α := ℝ) N]) 4
  exact hcs.trans (mul_le_mul_of_nonneg_right (hfrob.trans hN4) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

/-! ### 2. Self-Contained Courant–Fischer Min-Max / Max-Min Theorem -/

/-- Ascending eigenvalues `σ₀ ≤ ⋯ ≤ σ_{N-1}` and orthonormal eigenbasis `b` of a real symmetric matrix. -/
lemma sym_ascending_eigenbasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) :
    ∃ (σ : Fin N → ℝ) (b : Fin N → (Fin N → ℝ)),
      Monotone σ ∧
      (∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0) ∧
      (∀ i, A.mulVec (b i) = σ i • b i) ∧
      (∀ x : Fin N → ℝ, ∃ c : Fin N → ℝ,
        x = ∑ i : Fin N, c i • b i ∧
        dotProduct x x = ∑ i : Fin N, (c i) ^ 2 ∧
        dotProduct x (A.mulVec x) = ∑ i : Fin N, σ i * (c i) ^ 2) := by
  let p : Equiv.Perm (Fin N) := Tuple.sort hA.eigenvalues
  let σ : Fin N → ℝ := hA.eigenvalues ∘ p
  let b : Fin N → (Fin N → ℝ) := fun i j => hA.eigenvectorBasis (p i) j
  have horth : ∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0 := fun i j => by
    have h := hA.eigenvectorBasis.orthonormal
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (hA.eigenvectorBasis (p i)) (hA.eigenvectorBasis (p j)) =
        dotProduct (b i) (b j) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, b, dotProduct, mul_comm]
    rw [← hinner]
    by_cases hij : i = j
    · subst hij; simp [h.1]
    · simp [hij, h.2 (fun he => hij (p.injective he))]
  have heig : ∀ i, A.mulVec (b i) = σ i • b i := fun i => by
    have h := hA.mulVec_eigenvectorBasis (p i)
    ext j; exact congr_fun h j
  refine ⟨σ, b, Tuple.monotone_sort hA.eigenvalues, horth, heig, fun x => ?_⟩
  let c : Fin N → ℝ := fun i => dotProduct (b i) x
  let xe : EuclideanSpace ℝ (Fin N) := WithLp.equiv 2 (Fin N → ℝ) |>.symm x
  have hrep : x = ∑ i : Fin N, c i • b i := by
    have h := hA.eigenvectorBasis.sum_repr xe
    ext j
    have hj := congr_fun (congr_arg (WithLp.equiv 2 (Fin N → ℝ)) h) j
    have hsum : (∑ k : Fin N, (hA.eigenvectorBasis.repr xe k) • (hA.eigenvectorBasis k : Fin N → ℝ)) j = x j := by
      simpa [xe] using hj
    rw [← hsum]
    rw [show (∑ i : Fin N, c i • b i) j = ∑ i : Fin N, c i * b i j by simp [Finset.sum_apply]]
    have : ∑ k : Fin N, hA.eigenvectorBasis.repr xe k * hA.eigenvectorBasis k j =
        ∑ i : Fin N, hA.eigenvectorBasis.repr xe (p i) * b i j :=
      (Equiv.sum_comp p (fun k => hA.eigenvectorBasis.repr xe k * hA.eigenvectorBasis k j)).symm
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hsum ⊢
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : hA.eigenvectorBasis.repr xe (p i) = c i := by
      rw [hA.eigenvectorBasis.repr_apply_apply]
      simp [EuclideanSpace.inner_eq_star_dotProduct, c, b, xe, dotProduct, mul_comm]
    rw [hc]
  have hnorm : dotProduct x x = ∑ i : Fin N, (c i) ^ 2 := by
    conv_lhs => rw [hrep]
    simp only [dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i i]; simp [sq]
    · intro j _ hji; rw [horth j i]; simp [hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hquad : dotProduct x (A.mulVec x) = ∑ i : Fin N, σ i * (c i) ^ 2 := by
    conv_lhs => rw [hrep]
    rw [Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, heig, dotProduct_sum, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i i]; simp [sq]; ring
    · intro j _ hji; rw [horth j i]; simp [hji]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact ⟨c, hrep, hnorm, hquad⟩

lemma linIndep_of_orthonormal_dot {N : ℕ} {b : Fin N → (Fin N → ℝ)}
    (horth : ∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0) :
    LinearIndependent ℝ b := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congr_arg (fun v => dotProduct (b i) v) hc
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
  rw [Finset.sum_eq_single i] at h
  · rw [horth i i] at h; simpa using h
  · intro j _ hji; rw [horth i j]; simp [hji.symm]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

lemma exists_nonzero_mem_inf {N : ℕ} {S T : Submodule ℝ (Fin N → ℝ)}
    (hdim : N < Module.finrank ℝ S + Module.finrank ℝ T) :
    ∃ x ∈ S ⊓ T, x ≠ 0 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq S T
  have hsup : Module.finrank ℝ (S ⊔ T : Submodule ℝ (Fin N → ℝ)) ≤ N := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (S ⊔ T)
  have hpos : 0 < Module.finrank ℝ (S ⊓ T : Submodule ℝ (Fin N → ℝ)) := by omega
  have hne : (S ⊓ T : Submodule ℝ (Fin N → ℝ)) ≠ ⊥ := fun hbot => by
    rw [hbot, finrank_bot] at hpos; omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

lemma courant_fischer_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {σ : Fin N → ℝ}
    {b : Fin N → (Fin N → ℝ)} (hmono : Monotone σ)
    (horth : ∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0)
    (heig : ∀ i, A.mulVec (b i) = σ i • b i)
    (k : Fin N) {S : Submodule ℝ (Fin N → ℝ)} {M : ℝ}
    (hdim : k.val + 1 ≤ Module.finrank ℝ S)
    (hbd : ∀ x ∈ S, dotProduct x (A.mulVec x) ≤ M * dotProduct x x) :
    σ k ≤ M := by
  let idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N => k ≤ i
  let T : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (b '' (idx : Set (Fin N)))
  have hli := (linIndep_of_orthonormal_dot horth).comp (fun i : idx => i.val) Subtype.val_injective
  have hdimT : Module.finrank ℝ T = N - k.val := by
    have hT_eq : T = Submodule.span ℝ (Set.range (b ∘ fun i : idx => i.val)) := by
      dsimp only [T]; congr 1; ext v; simp
    rw [hT_eq, finrank_span_eq_card hli, Fintype.card_coe]
    have hcard : idx.card = N - k.val := by
      have : idx.card = (Finset.Ico k.val N).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩)
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, (Finset.mem_Ico.mp hm).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hm).1⟩, rfl⟩)
      simpa using this
    exact hcard
  obtain ⟨x, ⟨hxS, hxT⟩, hxne⟩ := exists_nonzero_mem_inf (S := S) (T := T) (by omega)
  have hT_eq : T = Submodule.span ℝ (Set.range (fun i : idx => b i.val)) := by
    dsimp only [T]; congr 1; ext v; simp
  rw [hT_eq] at hxT
  change x ∈ Submodule.span ℝ (Set.range (fun i : idx => b i.val)) at hxT
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxT
  obtain ⟨c, hc⟩ := hxT
  have hx_eq : x = ∑ i : idx, c i • b i.val := by
    rw [← hc]; simp [Finsupp.sum_fintype]
  have hxx : dotProduct x x = ∑ i : idx, (c i) ^ 2 := by
    rw [hx_eq]; simp only [dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.val i.val]; simp [sq]
    · intro j _ hji; rw [horth j.val i.val]; simp [fun h => hji (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hxAx : dotProduct x (A.mulVec x) = ∑ i : idx, σ i.val * (c i) ^ 2 := by
    rw [hx_eq, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, heig, dotProduct_sum, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.val i.val]; simp [sq]; ring
    · intro j _ hji; rw [horth j.val i.val]; simp [fun h => hji (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlow : σ k * dotProduct x x ≤ dotProduct x (A.mulVec x) := by
    rw [hxx, hxAx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmono (Finset.mem_filter.mp i.property).2) (sq_nonneg _)
  have hpos : 0 < dotProduct x x := by
    have : ∃ j, x j ≠ 0 := by by_contra h; push_neg at h; exact hxne (funext h)
    obtain ⟨j, hj⟩ := this
    have := Finset.single_le_sum (f := fun r : Fin N => x r * x r) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    have hpos_j : 0 < x j * x j := mul_self_pos.mpr hj
    simp only [dotProduct]; linarith
  nlinarith [hbd x hxS]

lemma courant_fischer_ge {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} {σ : Fin N → ℝ}
    {b : Fin N → (Fin N → ℝ)} (hmono : Monotone σ)
    (horth : ∀ i j, dotProduct (b i) (b j) = if i = j then 1 else 0)
    (heig : ∀ i, A.mulVec (b i) = σ i • b i)
    (k : Fin N) {S : Submodule ℝ (Fin N → ℝ)} {L : ℝ}
    (hdim : N - k.val ≤ Module.finrank ℝ S)
    (hbd : ∀ x ∈ S, L * dotProduct x x ≤ dotProduct x (A.mulVec x)) :
    L ≤ σ k := by
  let idx : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i ≤ k
  let T : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (b '' (idx : Set (Fin N)))
  have hli := (linIndep_of_orthonormal_dot horth).comp (fun i : idx => i.val) Subtype.val_injective
  have hdimT : Module.finrank ℝ T = k.val + 1 := by
    have hT_eq : T = Submodule.span ℝ (Set.range (b ∘ fun i : idx => i.val)) := by
      dsimp only [T]; congr 1; ext v; simp
    rw [hT_eq, finrank_span_eq_card hli, Fintype.card_coe]
    have hcard : idx.card = k.val + 1 := by
      have : idx.card = (Finset.range (k.val + 1)).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) k.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hm)⟩, rfl⟩)
      simpa using this
    exact hcard
  obtain ⟨x, ⟨hxS, hxT⟩, hxne⟩ := exists_nonzero_mem_inf (S := S) (T := T) (by omega)
  have hT_eq : T = Submodule.span ℝ (Set.range (fun i : idx => b i.val)) := by
    dsimp only [T]; congr 1; ext v; simp
  rw [hT_eq] at hxT
  change x ∈ Submodule.span ℝ (Set.range (fun i : idx => b i.val)) at hxT
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxT
  obtain ⟨c, hc⟩ := hxT
  have hx_eq : x = ∑ i : idx, c i • b i.val := by
    rw [← hc]; simp [Finsupp.sum_fintype]
  have hxx : dotProduct x x = ∑ i : idx, (c i) ^ 2 := by
    rw [hx_eq]; simp only [dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.val i.val]; simp [sq]
    · intro j _ hji; rw [horth j.val i.val]; simp [fun h => hji (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hxAx : dotProduct x (A.mulVec x) = ∑ i : idx, σ i.val * (c i) ^ 2 := by
    rw [hx_eq, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, heig, dotProduct_sum, sum_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [horth i.val i.val]; simp [sq]; ring
    · intro j _ hji; rw [horth j.val i.val]; simp [fun h => hji (Subtype.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hhi : dotProduct x (A.mulVec x) ≤ σ k * dotProduct x x := by
    rw [hxx, hxAx, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hmono (Finset.mem_filter.mp i.property).2) (sq_nonneg _)
  have hpos : 0 < dotProduct x x := by
    have : ∃ j, x j ≠ 0 := by by_contra h; push_neg at h; exact hxne (funext h)
    obtain ⟨j, hj⟩ := this
    have := Finset.single_le_sum (f := fun r : Fin N => x r * x r) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    have hpos_j : 0 < x j * x j := mul_self_pos.mpr hj
    simp only [dotProduct]; linarith
  nlinarith [hbd x hxS]

/-! ### 3. Exact All-`N`, All-`m` ReLU NTK `Θ(m^{-4})` Eigenvalue Law & `M32` Scaling -/

/-- Exact `finrank` loss of intersecting with the clamped boundary subspace `V₀` is at most `2`. -/
lemma finrank_inf_clamped_ge {N : ℕ} (hN : 1 ≤ N) (W : Submodule ℝ (Fin N → ℝ)) :
    let V0 : Submodule ℝ (Fin N → ℝ) :=
      { carrier := {x | (diffMat N).mulVec x ⟨0, hN⟩ = 0 ∧ (diffMat N).mulVec x ⟨N - 1, by omega⟩ = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by simp [Matrix.mulVec_add, ha.1, ha.2, hb.1, hb.2]
        smul_mem' := fun c {a} ha => by simp [Matrix.mulVec_smul, ha.1, ha.2] }
    Module.finrank ℝ W - 2 ≤ Module.finrank ℝ (W ⊓ V0 : Submodule ℝ (Fin N → ℝ)) := by
  intro V0
  let L : W →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun w => ((diffMat N).mulVec w.val ⟨0, hN⟩, (diffMat N).mulVec w.val ⟨N - 1, by omega⟩)
      map_add' := fun a b => by simp [Matrix.mulVec_add]
      map_smul' := fun c a => by simp [Matrix.mulVec_smul] }
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrng : Module.finrank ℝ (LinearMap.range L) ≤ 2 := by
    have := Submodule.finrank_le (LinearMap.range L)
    simpa [Module.finrank_prod] using this
  have hmap : Submodule.map W.subtype (LinearMap.ker L) = W ⊓ V0 := by
    ext x; constructor
    · rintro ⟨⟨w, hw⟩, hker, rfl⟩
      exact ⟨hw, congr_arg Prod.fst hker, congr_arg Prod.snd hker⟩
    · rintro ⟨hxW, hx0, hx1⟩
      exact ⟨⟨x, hxW⟩, Prod.ext hx0 hx1, rfl⟩
  have hker_eq : Module.finrank ℝ (LinearMap.ker L) = Module.finrank ℝ (W ⊓ V0 : Submodule ℝ (Fin N → ℝ)) := by
    rw [← hmap]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker L)))
  omega

set_option maxHeartbeats 800000 in
/-- **M43 Main Theorem 1 (Universal All-`N`, All-`m` ReLU NTK `Θ(m^{-4})` Eigenvalue Law)**:
For ALL `N ≥ 1`, there exist the exact ascending eigenvalues `0 < σ₀ ≤ ⋯ ≤ σ_{N-1}` of
`((D²)ᵀ D²)` — equivalently, exact descending eigenvalues `λ_m = σ_{m-1}⁻¹` of the discrete 1D
ReLU NTK `R Rᵀ` — such that the `(2N + 1)^{-4}`-normalized spectrum obeys:
**`(10000 π⁴)⁻¹ m^{-4} ≤ λ̃_m ≤ 16 m^{-4}`** for **ALL `1 ≤ m ≤ N`**! -/
theorem relu_ntk_exact_eigenvalue_band {N : ℕ} (hN : 1 ≤ N) :
    ∃ (lam : ℕ → ℝ) (u : Fin N → (Fin N → ℝ)),
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ k : Fin N, (reluMat N * (reluMat N)ᵀ).mulVec (u k) =
        ((2 * (N : ℝ) + 1) ^ 4 * lam (k.val + 1)) • u k) ∧
      (∀ k₁ k₂ : Fin N, k₁ ≤ k₂ → lam (k₂.val + 1) ≤ lam (k₁.val + 1)) ∧
      (∀ m ∈ Finset.Icc 1 N,
        (1 / (10000 * Real.pi ^ 4)) * (m : ℝ) ^ (-(4 : ℝ)) ≤ lam m ∧
        lam m ≤ 16 * (m : ℝ) ^ (-(4 : ℝ))) := by
  let A : Matrix (Fin N) (Fin N) ℝ := (diffMat N * diffMat N)ᵀ * (diffMat N * diffMat N)
  have hA : A.IsHermitian := by
    change Matrix.IsHermitian (((diffMat N * diffMat N)ᵀ * (diffMat N * diffMat N)))
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨σ, u, hσ_mono, hu_orth, hu_eig, _⟩ := sym_ascending_eigenbasis hA
  have hσ_pos : ∀ k : Fin N, 0 < σ k := fun k => by
    have hq := relu_inv_quad_ge_inv_quartic (u k)
    change dotProduct (u k) (u k) ≤ (2 * (N : ℝ) + 1) ^ 4 * dotProduct (A.mulVec (u k)) (u k) at hq
    rw [hu_eig k, smul_dotProduct, smul_eq_mul, hu_orth k k] at hq
    simp only [↓reduceIte, mul_one] at hq
    have hden : 0 < (2 * (N : ℝ) + 1) ^ 4 := by positivity
    nlinarith
  have hinv_AR := (diffMat_sq_mul_reluMat N).2
  have hR_eig : ∀ k : Fin N, (reluMat N * (reluMat N)ᵀ).mulVec (u k) = (σ k)⁻¹ • u k := fun k => by
    have h1 := congr_arg (reluMat N * (reluMat N)ᵀ).mulVec (hu_eig k)
    rw [Matrix.mulVec_mulVec, hinv_AR, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congr_arg ((σ k)⁻¹ • ·) h1
    simp only [smul_smul, inv_mul_cancel₀ (hσ_pos k).ne', one_smul] at h2
    exact h2.symm
  -- Orthonormal sine eigenbasis `v_j` of `Dᵀ D` from `M42.heaviside_ntk_exact_eig`!
  let μH : Fin N → ℝ := fun k => 4 * Real.sin ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) ^ 2
  let vH : Fin N → (Fin N → ℝ) := fun k j =>
    Real.sin (((j.val : ℝ) + 1) * ((2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1)))
  have hμH_pos : ∀ k : Fin N, 0 < μH k := fun k => by
    have h := (heaviside_ntk_exact_eig k).1
    have heq : (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1) / 2 =
        (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) := by rw [div_div]; congr 1; ring
    dsimp only [μH]; rwa [← heq]
  have hvH_eig : ∀ k : Fin N, ((diffMat N)ᵀ * diffMat N).mulVec (vH k) = μH k • vH k := fun k => by
    have h := (heaviside_ntk_exact_eig k).2.1
    have heq : (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1) / 2 =
        (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) := by rw [div_div]; congr 1; ring
    dsimp only [μH, vH]; rwa [← heq]
  have hvH_nz : ∀ k : Fin N, vH k ≠ 0 := fun k h0 => by
    have h1 : vH k ⟨0, hN⟩ = 0 := congr_fun h0 ⟨0, hN⟩
    dsimp only [vH] at h1
    have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    have hθ_pos : 0 < (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1) := by positivity
    have hθ_lt : (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (N : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ hden]
      have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      nlinarith [Real.pi_pos]
    have hsp := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    simp only [Nat.cast_zero, zero_add, one_mul] at h1
    linarith
  have hμH_strict : StrictMono μH := fun k₁ k₂ h12 => by
    dsimp only [μH]
    have hden : (0 : ℝ) < 2 * (2 * (N : ℝ) + 1) := by positivity
    have ha1 : 0 < (2 * (k₁.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) := by positivity
    have ha_lt : (2 * (k₁.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) <
        (2 * (k₂.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) :=
      div_lt_div_of_pos_right (by have : (k₁.val : ℝ) < (k₂.val : ℝ) := Nat.cast_lt.mpr h12; nlinarith [Real.pi_pos]) hden
    have ha2 : (2 * (k₂.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1)) < Real.pi / 2 := by
      rw [div_lt_iff₀ hden]
      have hk : (k₂.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k₂.isLt
      nlinarith [Real.pi_pos]
    have hs1 : 0 < Real.sin ((2 * (k₁.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) :=
      Real.sin_pos_of_pos_of_lt_pi ha1 (by linarith [Real.pi_pos])
    have hs_lt : Real.sin ((2 * (k₁.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) <
        Real.sin ((2 * (k₂.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))) :=
      Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ha_lt
    nlinarith
  have hvH_orth : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ → dotProduct (vH k₁) (vH k₂) = 0 := fun k₁ k₂ hne => by
    have hsymM : ((diffMat N)ᵀ * diffMat N)ᵀ = (diffMat N)ᵀ * diffMat N := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsym : dotProduct (vH k₁) (((diffMat N)ᵀ * diffMat N).mulVec (vH k₂)) =
        dotProduct (((diffMat N)ᵀ * diffMat N).mulVec (vH k₁)) (vH k₂) := by
      calc dotProduct (vH k₁) (((diffMat N)ᵀ * diffMat N).mulVec (vH k₂))
          = dotProduct (vH k₁) ((((diffMat N)ᵀ * diffMat N)ᵀ).mulVec (vH k₂)) := by rw [hsymM]
        _ = dotProduct (((diffMat N)ᵀ * diffMat N).mulVec (vH k₁)) (vH k₂) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hvH_eig k₁, hvH_eig k₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hsym
    have hμne : μH k₁ ≠ μH k₂ := hμH_strict.injective.ne hne
    have : (μH k₁ - μH k₂) * dotProduct (vH k₁) (vH k₂) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hμne)
  have hvH_li : LinearIndependent ℝ vH := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congr_arg (fun w => dotProduct (vH i) w) hc
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] at h
    rw [Finset.sum_eq_single i] at h
    · have hpos : 0 < dotProduct (vH i) (vH i) := by
        obtain ⟨j, hj⟩ : ∃ j, vH i j ≠ 0 := by by_contra hn; push_neg at hn; exact hvH_nz i (funext hn)
        have hle := Finset.single_le_sum (f := fun r : Fin N => vH i r * vH i r)
          (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
        simp only [dotProduct]; nlinarith [mul_self_pos.mpr hj]
      exact (mul_eq_zero.mp h).resolve_right hpos.ne'
    · intro j _ hji; rw [hvH_orth i j hji.symm, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hvH_sq_pos : ∀ k : Fin N, 0 < dotProduct (vH k) (vH k) := fun k => by
    obtain ⟨j, hj⟩ : ∃ j, vH k j ≠ 0 := by by_contra hn; push_neg at hn; exact hvH_nz k (funext hn)
    have hle := Finset.single_le_sum (f := fun r : Fin N => vH k r * vH k r)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    simp only [dotProduct]; nlinarith [mul_self_pos.mpr hj]
  -- Exact quadratic form equality on `V₀`: `xᵀ A x = xᵀ (Dᵀ D)² x`!
  have hA_eq_lap : ∀ x : Fin N → ℝ,
      (diffMat N).mulVec x ⟨0, hN⟩ = 0 →
      (diffMat N).mulVec x ⟨N - 1, by omega⟩ = 0 →
      dotProduct x (A.mulVec x) =
        dotProduct (((diffMat N)ᵀ * diffMat N).mulVec x) (((diffMat N)ᵀ * diffMat N).mulVec x) := by
    intro x h0 h1
    have hL : dotProduct x (A.mulVec x) =
        dotProduct ((diffMat N).mulVec ((diffMat N).mulVec x))
          ((diffMat N).mulVec ((diffMat N).mulVec x)) := by
      dsimp only [A]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        ← Matrix.mulVec_mulVec]
    have hR : dotProduct (((diffMat N)ᵀ * diffMat N).mulVec x) (((diffMat N)ᵀ * diffMat N).mulVec x) =
        dotProduct (((diffMat N)ᵀ).mulVec ((diffMat N).mulVec x))
          (((diffMat N)ᵀ).mulVec ((diffMat N).mulVec x)) := by
      rw [← Matrix.mulVec_mulVec]
    have hb := diff_norm_sq_eq_trans_add_boundary hN ((diffMat N).mulVec x)
    rw [h0, h1] at hb; linarith
  -- Modewise Jordan bounds on `μH k`!
  have hμH_band : ∀ k : Fin N,
      4 * (2 * (k.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ μH k ∧
      μH k ≤ Real.pi ^ 2 * (2 * (k.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := fun k => by
    have hden : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
    set θ : ℝ := (2 * (k.val : ℝ) + 1) * Real.pi / (2 * (2 * (N : ℝ) + 1))
    have hθ0 : 0 < θ := by dsimp only [θ]; positivity
    have hθhi : θ ≤ Real.pi / 2 := by
      dsimp only [θ]; rw [div_le_iff₀ (by positivity)]
      have hk : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      nlinarith [Real.pi_pos]
    have hlo : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin hθ0.le hθhi
    have hhi : Real.sin θ ≤ θ := Real.sin_le hθ0.le
    have hlo_eq : 2 / Real.pi * θ = (2 * (k.val : ℝ) + 1) / (2 * (N : ℝ) + 1) := by
      dsimp only [θ]; field_simp [Real.pi_pos.ne', hden.ne']
    rw [hlo_eq] at hlo
    have hs1 := pow_le_pow_left₀ (by positivity) hlo 2
    have hs2 := pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [Real.pi_pos])) hhi 2
    dsimp only [μH]
    constructor
    · rw [div_pow] at hs1
      have hm := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 4)
      calc 4 * (2 * (k.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2
          = 4 * ((2 * (k.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2) := by ring
        _ ≤ 4 * Real.sin θ ^ 2 := hm
    · have hθ2 : 4 * θ ^ 2 = Real.pi ^ 2 * (2 * (k.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := by
        dsimp only [θ]; field_simp [hden.ne']; ring
      linarith
  -- Clamped boundary subspace `V₀ = {x | (D x)₀ = 0 ∧ (D x)_{N-1} = 0}` matching `finrank_inf_clamped_ge`.
  let V0 : Submodule ℝ (Fin N → ℝ) :=
    { carrier := {x | (diffMat N).mulVec x ⟨0, hN⟩ = 0 ∧ (diffMat N).mulVec x ⟨N - 1, by omega⟩ = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp [Matrix.mulVec_add, ha.1, ha.2, hb.1, hb.2]
      smul_mem' := fun c {a} ha => by simp [Matrix.mulVec_smul, ha.1, ha.2] }
  -- Quadratic form diagonalization on `span(vH '' idx) ⊓ V₀`.
  have hspan_quad : ∀ (idx : Finset (Fin N)) (x : Fin N → ℝ),
      x ∈ (Submodule.span ℝ (vH '' (idx : Set (Fin N))) ⊓ V0 : Submodule ℝ (Fin N → ℝ)) →
      ∃ c : idx → ℝ,
        dotProduct x x = ∑ i : idx, (c i) ^ 2 * dotProduct (vH i.val) (vH i.val) ∧
        dotProduct x (A.mulVec x) =
          ∑ i : idx, (μH i.val) ^ 2 * (c i) ^ 2 * dotProduct (vH i.val) (vH i.val) := by
    intro idx x ⟨hxW, hx0, hx1⟩
    have hset : vH '' (idx : Set (Fin N)) = Set.range (fun j : idx => vH j.val) := by
      ext w; simp
    rw [hset] at hxW
    change x ∈ Submodule.span ℝ (Set.range (fun j : idx => vH j.val)) at hxW
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hxW
    obtain ⟨c, hc⟩ := hxW
    have hx_eq : x = ∑ i : idx, c i • vH i.val := by
      rw [← hc]; simp [Finsupp.sum_fintype]
    refine ⟨fun i => c i, ?_, ?_⟩
    · rw [hx_eq]
      simp only [dotProduct_sum, sum_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        rw [hvH_orth j.val i.val (fun h => hji (Subtype.ext h))]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hA_eq_lap x hx0 hx1, hx_eq, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, hvH_eig, smul_smul, dotProduct_sum, sum_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        rw [hvH_orth j.val i.val (fun h => hji (Subtype.ext h))]; ring
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Upper bound on `σ k`: `σ k ≤ 10000 π⁴ (k + 1)⁴ / (2 N + 1)⁴`!
  have hσ_hi : ∀ k : Fin N, σ k ≤ 10000 * Real.pi ^ 4 * ((k.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 := by
    intro k
    have hpi4 : (1 : ℝ) ≤ Real.pi ^ 4 := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      exact one_le_pow₀ this
    by_cases hfit : k.val + 2 < N
    · let idx : Finset (Fin N) := Finset.univ.filter fun j : Fin N => j.val ≤ k.val + 2
      let W : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (vH '' (idx : Set (Fin N)))
      have hliW := hvH_li.comp (fun j : idx => j.val) Subtype.val_injective
      have hdimW : Module.finrank ℝ W = k.val + 3 := by
        have hW_eq : W = Submodule.span ℝ (Set.range (vH ∘ fun j : idx => j.val)) := by
          dsimp only [W]; congr 1; ext w; simp
        rw [hW_eq, finrank_span_eq_card hliW, Fintype.card_coe]
        have hcard : idx.card = (Finset.range (k.val + 3)).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (by dsimp only; have := (Finset.mem_filter.mp hj).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hr; omega⟩, rfl⟩)
        simpa using hcard
      have hdimInf : k.val + 1 ≤ Module.finrank ℝ (W ⊓ V0 : Submodule ℝ (Fin N → ℝ)) := by
        have hloss := finrank_inf_clamped_ge hN W
        change Module.finrank ℝ W - 2 ≤ Module.finrank ℝ (W ⊓ V0 : Submodule ℝ (Fin N → ℝ)) at hloss
        omega
      let k2 : Fin N := ⟨k.val + 2, hfit⟩
      have hcf : σ k ≤ (μH k2) ^ 2 := courant_fischer_le hσ_mono hu_orth hu_eig k hdimInf fun x hx => by
        obtain ⟨c, hxx, hxAx⟩ := hspan_quad idx x hx
        rw [hxx, hxAx, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi_le : i.val ≤ k2 := (Finset.mem_filter.mp i.property).2
        have hμ_le : μH i.val ≤ μH k2 := hμH_strict.monotone hi_le
        have hμ_sq : (μH i.val) ^ 2 ≤ (μH k2) ^ 2 :=
          pow_le_pow_left₀ (hμH_pos i.val).le hμ_le 2
        have hnn : 0 ≤ (c i) ^ 2 * dotProduct (vH i.val) (vH i.val) :=
          mul_nonneg (sq_nonneg _) (hvH_sq_pos i.val).le
        calc (μH i.val) ^ 2 * (c i) ^ 2 * dotProduct (vH i.val) (vH i.val)
            = (μH i.val) ^ 2 * ((c i) ^ 2 * dotProduct (vH i.val) (vH i.val)) := by ring
          _ ≤ (μH k2) ^ 2 * ((c i) ^ 2 * dotProduct (vH i.val) (vH i.val)) :=
              mul_le_mul_of_nonneg_right hμ_sq hnn
      have hμ_hi := (hμH_band k2).2
      have hμ_sq_hi : (μH k2) ^ 2 ≤
          Real.pi ^ 4 * (2 * (k2.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 := by
        have hsq := pow_le_pow_left₀ (hμH_pos k2).le hμ_hi 2
        have hrew : (Real.pi ^ 2 * (2 * (k2.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2) ^ 2 =
            Real.pi ^ 4 * (2 * (k2.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        rwa [hrew] at hsq
      have hlin : 2 * (k2.val : ℝ) + 1 ≤ 5 * ((k.val : ℝ) + 1) := by
        have : 2 * k2.val + 1 ≤ 5 * (k.val + 1) := by dsimp only [k2]; omega
        exact_mod_cast this
      have hpow4 : (2 * (k2.val : ℝ) + 1) ^ 4 ≤ 625 * ((k.val : ℝ) + 1) ^ 4 := by
        calc (2 * (k2.val : ℝ) + 1) ^ 4 ≤ (5 * ((k.val : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hlin 4
          _ = 625 * ((k.val : ℝ) + 1) ^ 4 := by ring
      have hfinal : Real.pi ^ 4 * (2 * (k2.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 ≤
          10000 * Real.pi ^ 4 * ((k.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ Real.pi ^ 4 * ((k.val : ℝ) + 1) ^ 4 := by positivity
        nlinarith [pow_nonneg Real.pi_pos.le 4]
      exact hcf.trans (hμ_sq_hi.trans hfinal)
    · -- `N - 2 ≤ k.val + 1`: `σ k ≤ 16 ≤ 10000 π⁴ (k + 1)⁴ / (2 N + 1)⁴`!
      have h16 : σ k ≤ 16 := by
        have h1 := diffMat_norm_sq_le_four ((diffMat N).mulVec (u k))
        have h2 := diffMat_norm_sq_le_four (u k)
        have hq : dotProduct (u k) (A.mulVec (u k)) = σ k := by
          rw [hu_eig k, dotProduct_smul, smul_eq_mul, hu_orth k k]; simp
        have hL : dotProduct (u k) (A.mulVec (u k)) =
            dotProduct ((diffMat N).mulVec ((diffMat N).mulVec (u k)))
              ((diffMat N).mulVec ((diffMat N).mulVec (u k))) := by
          dsimp only [A]
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
            ← Matrix.mulVec_mulVec]
        have hu1 : dotProduct (u k) (u k) = 1 := by rw [hu_orth k k]; simp
        linarith
      have hratio : (2 * (N : ℝ) + 1) ≤ 5 * ((k.val : ℝ) + 1) := by
        have : 2 * N + 1 ≤ 5 * (k.val + 1) := by omega
        exact_mod_cast this
      have hr4 : (2 * (N : ℝ) + 1) ^ 4 ≤ 625 * ((k.val : ℝ) + 1) ^ 4 := by
        calc (2 * (N : ℝ) + 1) ^ 4 ≤ (5 * ((k.val : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hratio 4
          _ = 625 * ((k.val : ℝ) + 1) ^ 4 := by ring
      rw [le_div_iff₀ (by positivity)]
      calc σ k * (2 * (N : ℝ) + 1) ^ 4
          ≤ 16 * (625 * ((k.val : ℝ) + 1) ^ 4) :=
            mul_le_mul h16 hr4 (by positivity) (by norm_num)
        _ = 10000 * 1 * ((k.val : ℝ) + 1) ^ 4 := by ring
        _ ≤ 10000 * Real.pi ^ 4 * ((k.val : ℝ) + 1) ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  -- Lower bound on `σ k`: `(1/16) (k + 1)⁴ / (2 N + 1)⁴ ≤ σ k`!
  have hσ_lo : ∀ k : Fin N, (1 / 16 : ℝ) * ((k.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 ≤ σ k := by
    intro k
    by_cases hk2 : 2 ≤ k.val
    · let idx : Finset (Fin N) := Finset.univ.filter fun j : Fin N => k.val - 2 ≤ j.val
      let U : Submodule ℝ (Fin N → ℝ) := Submodule.span ℝ (vH '' (idx : Set (Fin N)))
      have hliU := hvH_li.comp (fun j : idx => j.val) Subtype.val_injective
      have hdimU : Module.finrank ℝ U = N - k.val + 2 := by
        have hU_eq : U = Submodule.span ℝ (Set.range (vH ∘ fun j : idx => j.val)) := by
          dsimp only [U]; congr 1; ext w; simp
        rw [hU_eq, finrank_span_eq_card hliU, Fintype.card_coe]
        have hcard : idx.card = (Finset.Ico (k.val - 2) N).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩, rfl⟩)
        have hico : (Finset.Ico (k.val - 2) N).card = N - k.val + 2 := by
          simp only [Nat.card_Ico]; omega
        rw [hcard, hico]
      have hdimInf : N - k.val ≤ Module.finrank ℝ (U ⊓ V0 : Submodule ℝ (Fin N → ℝ)) := by
        have hloss := finrank_inf_clamped_ge hN U
        change Module.finrank ℝ U - 2 ≤ Module.finrank ℝ (U ⊓ V0 : Submodule ℝ (Fin N → ℝ)) at hloss
        omega
      let k0 : Fin N := ⟨k.val - 2, by omega⟩
      have hcf : (μH k0) ^ 2 ≤ σ k := courant_fischer_ge hσ_mono hu_orth hu_eig k hdimInf fun x hx => by
        obtain ⟨c, hxx, hxAx⟩ := hspan_quad idx x hx
        rw [hxx, hxAx, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi_ge : k0 ≤ i.val := (Finset.mem_filter.mp i.property).2
        have hμ_ge : μH k0 ≤ μH i.val := hμH_strict.monotone hi_ge
        have hμ_sq : (μH k0) ^ 2 ≤ (μH i.val) ^ 2 :=
          pow_le_pow_left₀ (hμH_pos k0).le hμ_ge 2
        have hnn : 0 ≤ (c i) ^ 2 * dotProduct (vH i.val) (vH i.val) :=
          mul_nonneg (sq_nonneg _) (hvH_sq_pos i.val).le
        calc (μH k0) ^ 2 * ((c i) ^ 2 * dotProduct (vH i.val) (vH i.val))
            ≤ (μH i.val) ^ 2 * ((c i) ^ 2 * dotProduct (vH i.val) (vH i.val)) :=
              mul_le_mul_of_nonneg_right hμ_sq hnn
          _ = (μH i.val) ^ 2 * (c i) ^ 2 * dotProduct (vH i.val) (vH i.val) := by ring
      have hμ_lo := (hμH_band k0).1
      have hμ_sq_lo : 16 * (2 * (k0.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 ≤ (μH k0) ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) hμ_lo 2
        have hrew : (4 * (2 * (k0.val : ℝ) + 1) ^ 2 / (2 * (N : ℝ) + 1) ^ 2) ^ 2 =
            16 * (2 * (k0.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]; norm_num
        rwa [hrew] at hsq
      have hlin : (k.val : ℝ) + 1 ≤ 4 * (2 * (k0.val : ℝ) + 1) := by
        have : k.val + 1 ≤ 4 * (2 * k0.val + 1) := by dsimp only [k0]; omega
        exact_mod_cast this
      have hpow4 : ((k.val : ℝ) + 1) ^ 4 ≤ 256 * (2 * (k0.val : ℝ) + 1) ^ 4 := by
        calc ((k.val : ℝ) + 1) ^ 4 ≤ (4 * (2 * (k0.val : ℝ) + 1)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hlin 4
          _ = 256 * (2 * (k0.val : ℝ) + 1) ^ 4 := by ring
      have hstep : (1 / 16 : ℝ) * ((k.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 ≤
          16 * (2 * (k0.val : ℝ) + 1) ^ 4 / (2 * (N : ℝ) + 1) ^ 4 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact hstep.trans (hμ_sq_lo.trans hcf)
    · -- `k.val ∈ {0, 1}`: `σ k ≥ (2 N + 1)^{-4} ≥ (1/16) (k + 1)⁴ / (2 N + 1)⁴`!
      have hq := relu_inv_quad_ge_inv_quartic (u k)
      change dotProduct (u k) (u k) ≤ (2 * (N : ℝ) + 1) ^ 4 * dotProduct (A.mulVec (u k)) (u k) at hq
      rw [hu_eig k, smul_dotProduct, smul_eq_mul, hu_orth k k] at hq
      simp only [↓reduceIte, mul_one] at hq
      have hkle : (k.val : ℝ) + 1 ≤ 2 := by
        have : k.val + 1 ≤ 2 := by omega
        exact_mod_cast this
      have hk4 : ((k.val : ℝ) + 1) ^ 4 ≤ 16 := by
        calc ((k.val : ℝ) + 1) ^ 4 ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hkle 4
          _ = 16 := by norm_num
      rw [div_le_iff₀ (by positivity)]
      linarith
  let lam : ℕ → ℝ := fun m =>
    if h : 1 ≤ m ∧ m ≤ N then ((2 * (N : ℝ) + 1) ^ 4 * σ ⟨m - 1, by omega⟩)⁻¹ else 0
  refine ⟨lam, u, hu_orth, ?_, ?_, ?_⟩
  · intro k
    have hlam_k : lam (k.val + 1) = ((2 * (N : ℝ) + 1) ^ 4 * σ k)⁻¹ := by
      simp only [lam, show 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N by omega, and_self, ↓reduceDIte]
      rw [show (⟨k.val + 1 - 1, by omega⟩ : Fin N) = k from Fin.ext (by simp)]
    have hden_ne : (2 * (N : ℝ) + 1) ^ 4 ≠ 0 := by positivity
    have hmul : (2 * (N : ℝ) + 1) ^ 4 * lam (k.val + 1) = (σ k)⁻¹ := by
      rw [hlam_k]; field_simp [hden_ne, (hσ_pos k).ne']
    rw [hmul]; exact hR_eig k
  · intro k₁ k₂ h12
    have h1 : lam (k₁.val + 1) = ((2 * (N : ℝ) + 1) ^ 4 * σ k₁)⁻¹ := by
      simp only [lam, show 1 ≤ k₁.val + 1 ∧ k₁.val + 1 ≤ N by omega, and_self, ↓reduceDIte]
      rw [show (⟨k₁.val + 1 - 1, by omega⟩ : Fin N) = k₁ from Fin.ext (by simp)]
    have h2 : lam (k₂.val + 1) = ((2 * (N : ℝ) + 1) ^ 4 * σ k₂)⁻¹ := by
      simp only [lam, show 1 ≤ k₂.val + 1 ∧ k₂.val + 1 ≤ N by omega, and_self, ↓reduceDIte]
      rw [show (⟨k₂.val + 1 - 1, by omega⟩ : Fin N) = k₂ from Fin.ext (by simp)]
    rw [h1, h2]
    exact inv_anti₀ (mul_pos (by positivity) (hσ_pos k₁))
      (mul_le_mul_of_nonneg_left (hσ_mono h12) (by positivity))
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    let k : Fin N := ⟨m - 1, by omega⟩
    have hk_eq : (k.val : ℝ) + 1 = (m : ℝ) := by
      have : k.val + 1 = m := by dsimp only [k]; omega
      exact_mod_cast this
    have hlam_m : lam m = ((2 * (N : ℝ) + 1) ^ 4 * σ k)⁻¹ := by
      simp only [lam, hm1, hmN, and_self, ↓reduceDIte, k]
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm4_pos : 0 < (m : ℝ) ^ 4 := by positivity
    have hden_pos : 0 < (2 * (N : ℝ) + 1) ^ 4 := by positivity
    have hmp4 : (m : ℝ) ^ (-(4 : ℝ)) = ((m : ℝ) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hm_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hhi_k := hσ_hi k
    have hlo_k := hσ_lo k
    rw [hk_eq] at hhi_k hlo_k
    have hprod_hi : (2 * (N : ℝ) + 1) ^ 4 * σ k ≤ 10000 * Real.pi ^ 4 * (m : ℝ) ^ 4 := by
      have := (le_div_iff₀ hden_pos).mp hhi_k; linarith
    have hprod_lo : (1 / 16 : ℝ) * (m : ℝ) ^ 4 ≤ (2 * (N : ℝ) + 1) ^ 4 * σ k := by
      have := (div_le_iff₀ hden_pos).mp hlo_k; linarith
    have hpi4_pos : 0 < Real.pi ^ 4 := by positivity
    rw [hlam_m, hmp4]
    constructor
    · have hinv := inv_anti₀ (mul_pos hden_pos (hσ_pos k)) hprod_hi
      have heq : (10000 * Real.pi ^ 4 * (m : ℝ) ^ 4)⁻¹ =
          1 / (10000 * Real.pi ^ 4) * ((m : ℝ) ^ 4)⁻¹ := by
        field_simp [hpi4_pos.ne', hm4_pos.ne']
      linarith
    · have hinv := inv_anti₀ (by positivity : 0 < (1 / 16 : ℝ) * (m : ℝ) ^ 4) hprod_lo
      have heq : ((1 / 16 : ℝ) * (m : ℝ) ^ 4)⁻¹ = 16 * ((m : ℝ) ^ 4)⁻¹ := by
        field_simp [hm4_pos.ne']
      linarith

/-- **M43 Main Theorem 2 (First-Principles `a = 4` ReLU Neural-Net NTK Scaling Law `Θ(t^{-(b-1)/4})`)**:
Feeds `relu_ntk_exact_eigenvalue_band` directly into `M32.spectral_transfer_to_m04` for ALL `N ≥ 1`
and ALL source exponents `b > 1`! -/
theorem relu_ntk_emergent_scaling {N : ℕ} {b : ℝ} (hN : 1 ≤ N) (hb : 1 < b) :
    ∃ (lam : ℕ → ℝ) (u : Fin N → (Fin N → ℝ)),
      (∀ i j, dotProduct (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ k : Fin N, (reluMat N * (reluMat N)ᵀ).mulVec (u k) =
        ((2 * (N : ℝ) + 1) ^ 4 * lam (k.val + 1)) • u k) ∧
      let cSq : ℕ → ℝ := fun m => (m : ℝ) ^ (-b)
      let γ : ℝ := (b - 1) / 4
      let p : ℕ := Nat.ceil (b / 4)
      let c_lo : ℝ := (4 : ℝ) ^ (-b) * Real.exp (-2)
      let c_hi : ℝ := ((p.factorial : ℝ) / (2 : ℝ) ^ p) * (2 : ℝ) ^ ((p : ℝ) * 4 - b + 1) +
          (1 + 1 / (b - 1))
      let κ_lo : ℝ := 1 / (10000 * Real.pi ^ 4)
      let κ_hi : ℝ := 16
      (∀ m ∈ Finset.Icc 1 N, κ_lo * (m : ℝ) ^ (-(4 : ℝ)) ≤ lam m ∧ lam m ≤ κ_hi * (m : ℝ) ^ (-(4 : ℝ))) ∧
      (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_lo * t →
        generalSpectralLoss lam cSq N t ≤ c_hi * (κ_lo * t) ^ (-γ)) ∧
      (∀ t : ℝ, 0 ≤ t → 1 ≤ κ_hi * t → 2 * Nat.ceil ((κ_hi * t) ^ (1 / (4 : ℝ))) ≤ N →
        c_lo * (κ_hi * t) ^ (-γ) ≤ generalSpectralLoss lam cSq N t) := by
  obtain ⟨lam, u, hu_orth, hR_eig, _, hband⟩ := relu_ntk_exact_eigenvalue_band hN
  refine ⟨lam, u, hu_orth, hR_eig, ?_⟩
  intro cSq γ p c_lo c_hi κ_lo κ_hi
  have htr := spectral_transfer_to_m04 (a := 4) (b := b) (κ_lo := κ_lo) (κ_hi := κ_hi)
    (μ_lo := 1) (μ_hi := 1) (lam := lam) (cSq := cSq) (M := N)
    (by norm_num) hb (by dsimp only [κ_lo]; positivity) (by dsimp only [κ_hi]; norm_num)
    (by norm_num) (by norm_num)
    (fun m hm => (hband m hm).1) (fun m hm => (hband m hm).2)
    (fun m _ => by simp [cSq]) (fun m _ => by simp [cSq])
  refine ⟨hband, ?_, ?_⟩
  · intro t ht hkt
    simpa only [one_mul] using htr.1 t ht hkt
  · intro t ht hkt hM
    simpa only [one_mul] using htr.2 t ht hkt hM

/-- **M43 Theorem 3 (Exact 2× Heaviside-vs-ReLU Smoothness Scaling Separation)**:
For ALL source exponents `b > 1`, the ReLU NTK scaling exponent `(b - 1) / 4` (from `a = 4`)
is strictly positive and **strictly half** of `M42`'s Heaviside NTK exponent `(b - 1) / 2` (`a = 2`),
so for all `t > 1`, `t^{-(b-1)/2} < t^{-(b-1)/4}` (faster decay from rougher step-function kernel!). -/
theorem relu_vs_heaviside_scaling_separation {b t : ℝ} (hb : 1 < b) (ht : 1 < t) :
    let γ_relu : ℝ := (b - 1) / 4
    let γ_heav : ℝ := (b - 1) / 2
    0 < γ_relu ∧ γ_relu = γ_heav / 2 ∧ γ_relu < γ_heav ∧
      t ^ (-γ_heav) < t ^ (-γ_relu) := by
  intro γ_relu γ_heav
  have hpos : 0 < γ_relu := by dsimp only [γ_relu]; linarith
  have hhalf : γ_relu = γ_heav / 2 := by dsimp only [γ_relu, γ_heav]; ring
  have hlt : γ_relu < γ_heav := by dsimp only [γ_relu, γ_heav]; linarith
  exact ⟨hpos, hhalf, hlt, Real.rpow_lt_rpow_of_exponent_lt ht (by linarith)⟩

/-! ### 4. Concrete Witness -/

/-- **M43 Comprehensive Witness (`N = 4`, `b = 5`)**:
1. Exact clamped boundary energy identity on `N = 4`, `y = ![0, 1, 2, 0]`: `‖D y‖₂² = ‖Dᵀ y‖₂²`;
2. Exact `N = 4` ReLU NTK eigenvalue band at `m = 1` and `m = 4`:
   `(10000 π⁴)⁻¹ ≤ λ̃₁ ≤ 16` and `(2560000 π⁴)⁻¹ ≤ λ̃₄ ≤ 1/16`;
3. Exact `b = 5` smoothness separation between `M43` ReLU (`γ = 1`) and `M42` Heaviside (`γ = 2`). -/
theorem m43_relu_ntk_eigen_scaling_witness :
    (dotProduct ((diffMat 4).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))
      ((diffMat 4).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ)) =
      dotProduct (((diffMat 4)ᵀ).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))
        (((diffMat 4)ᵀ).mulVec (![0, 1, 2, 0] : Fin 4 → ℝ))) ∧
    (∃ lam : ℕ → ℝ,
      1 / (10000 * Real.pi ^ 4) ≤ lam 1 ∧ lam 1 ≤ 16 ∧
      1 / (2560000 * Real.pi ^ 4) ≤ lam 4 ∧ lam 4 ≤ 1 / 16) ∧
    (((5 : ℝ) - 1) / 4 = 1 ∧ ((5 : ℝ) - 1) / 2 = 2 ∧
      (1 : ℝ) < 2 ∧ (2 : ℝ) ^ (-(2 : ℝ)) < (2 : ℝ) ^ (-(1 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hb := diff_norm_sq_eq_trans_add_boundary (N := 4) (by norm_num) (![0, 1, 2, 0] : Fin 4 → ℝ)
    have h0 : (![0, 1, 2, 0] : Fin 4 → ℝ) ⟨0, by norm_num⟩ = 0 := rfl
    have h3 : (![0, 1, 2, 0] : Fin 4 → ℝ) ⟨4 - 1, by norm_num⟩ = 0 := rfl
    rw [h0, h3] at hb; linarith
  · obtain ⟨lam, _, _, _, _, hband⟩ := relu_ntk_exact_eigenvalue_band (N := 4) (by norm_num)
    have h1 := hband 1 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h4 := hband 4 (Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h4p : ((4 : ℕ) : ℝ) ^ (-(4 : ℝ)) = 1 / 256 := by
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h4p] at h4
    have h4lo : 1 / (2560000 * Real.pi ^ 4) = 1 / (10000 * Real.pi ^ 4) * (1 / 256) := by ring
    have h4hi : (16 : ℝ) * (1 / 256) = 1 / 16 := by norm_num
    exact ⟨lam, by simpa using h1.1, by simpa using h1.2,
      by rw [h4lo]; exact h4.1, by rw [← h4hi]; exact h4.2⟩
  · have hsep := relu_vs_heaviside_scaling_separation (b := 5) (t := 2) (by norm_num) (by norm_num)
    dsimp only at hsep
    have h2eq : ((5 : ℝ) - 1) / 2 = 2 := by norm_num
    have h1eq : ((5 : ℝ) - 1) / 4 = 1 := by norm_num
    rw [h2eq, h1eq] at hsep
    exact ⟨by norm_num, by norm_num, by norm_num, hsep.2.2.2⟩

end TheoryLab.NNSubRiemannian.M43ReLUNTKScaling
