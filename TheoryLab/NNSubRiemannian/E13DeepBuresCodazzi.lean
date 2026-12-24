import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.SubmersionBase
import TheoryLab.NNSubRiemannian.C06MirrorHessian
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.E12FactorizationMirrorTrichotomy

/-!
# E13: All-Depth `L ≥ 2` `SPD(2)` No-Mirror-Descent Theorem (Exact Codazzi Obstruction Formula)

Generalizes `E12`'s `L = 2` Bures-Wasserstein Codazzi obstruction to **every integer depth `L ≥ 2`**
(`L = m + 1`, symmetric balanced weights `W = ![S, ..., S]`, `Sᵀ = S`, `P = S^L ∈ SPD(2)`):

1. **Exact All-Depth `O(2)`-Equivariant Balanced NTK & Spectral Sums**:
   - `deepSymNTK L S U V := ∑_{k=0}^{L-1} ⟨U, (S²)^{L-1-k} V (S²)^k⟩_F`, proved equal to
     `E05.deepNTK2 ![S, ..., S] U V` for every `L = m + 1` and symmetric `S`.
   - `deepSymNTK_conj_orth`: exact `O(2)` equivariance
     `deepSymNTK L (R S Rᵀ) (R U Rᵀ) (R V Rᵀ) = deepSymNTK L S U V`.
   - `deepSymNTK_diag_matrix`: at `S = diag(g, h)` (`P = diag(a, b)` with `a = g^L, b = h^L`),
     the NTK matrix in the `sym2Mat` basis is diagonal `diag(L g^{2m}, L h^{2m}, K₂₂(g, h))`,
     where `K₂₂(g, h) = ∑_{r=0}^{m} g^{2r} h^{2(m-r)}`.
2. **Exact Core Polynomial Identities (`T(g, h) = ∑_{k=0}^{m-1} (k + 1) g^{2k} h^{2(m-1-k)}`)**:
   - `deep_diag_diff_factor`: `L g^{2m} - K₂₂(g, h) = (g² - h²) · T(g, h)`.
   - `deep_k22_geom_mul`: `(g² - h²) · K₂₂(g, h) = g^{2L} - h^{2L} = (a - b)(a + b)`.
   - `deep_k22_deriv_g`: `d/dt|_{t=0} K₂₂(g + t, h) = 2 g · T(g, h)`.
3. **Exact All-Depth First Derivatives via `O(2)` Rotation & Diagonal Curves**:
   - `deep_dK02_e2`: along `S(θ) = R(θ) diag(g, h) R(θ)ᵀ`, `P(θ) = S(θ)^L` has `z'(0) = √2 (a - b) e₂`,
     forcing `∂₂ K₀₂^{(L)}(a, b, 0) = (L g^{2m} - K₂₂(g, h)) / (a - b)` for `a ≠ b`!
   - `deep_dK22_e0`: along `S(t) = diag(g + t, h)`, `P(t) = S(t)^L` has `z'(0) = L g^{m} e₀`,
     forcing `∂₀ K₂₂^{(L)}(a, b, 0) = 2 T(g, h) / (L g^{m - 1})`!
4. **Universal All-Depth `L ≥ 2` Codazzi Obstruction & No-Mirror-Descent Theorem**:
   - `deep_codazzi_diag_exact`: for ANY `L = m + 1 ≥ 1`, ANY `g, h > 0` with `g ≠ h` (`a = g^L, b = h^L`),
     and ANY locally invertible `C¹` metric pair `(K, gMet)` realizing `deepSymNTK L`
     (`K (S^L) = deepSymNTK L S`):
     `∂₂ g₂₀ - ∂₀ g₂₂ = (a - b) · T(g, h) / (L g^{2m} K₂₂(g, h)²)`.
   - `deep_codazzi_diag_sign_and_nonzero`: for ALL `L ≥ 2` (`m ≥ 1`), `∂₂ g₂₀ - ∂₀ g₂₂ ≠ 0` whenever `g ≠ h`
     (strictly `> 0` for `g > h`, `< 0` for `g < h`), and equals `0` at `L = 1` (Euclidean metric)!
   - `deep_no_local_hessian_potential` & `deep_horizProj_lieBracket_ne_zero`: NO local `C³`
     mirror-descent potential `ψ` exists near ANY non-scalar diagonal `P = diag(g^L, h^L) ∈ SPD(2)`
     for ANY finite depth `L ≥ 2`, and `P_H[X_{e_j}, X_{e_k}] ≠ 0` by `C06`!
   - `deep_codazzi_l1_l2_l3_witness`: exact values at `g = 2, h = 1`:
     `L = 1 → 0`, `L = 2 → 3/200` (matching `E12`!), `L = 3 → 1/336`!
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. All-Depth Symmetric Balanced NTK, `O(2)` Equivariance & Spectral Sums -/

/-- All-depth `L = m + 1` symmetric balanced NTK bilinear form:
`deepSymNTK m S U V = ∑_{k=0}^{m} ⟨U, (S²)^{m - k} V (S²)^k⟩_F`. -/
def deepSymNTK (m : ℕ) (S U V : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ∑ k : Fin (m + 1), frobInner U ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val)

/-- Exact identification with `E05.deepNTK2` on symmetric balanced weights `W = ![S, ..., S]`. -/
theorem deepSymNTK_eq_deepNTK2 (m : ℕ) (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : Sᵀ = S)
    (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    let dims : ℕ → ℕ := fun _ => 2
    let W : DeepWeights (m + 1) dims ℝ := fun _ => S
    (∀ j : Fin m, deepImbalance W j = 0) ∧
    deepNTK2 W U V = deepSymNTK m S U V := by
  intro dims W
  have hbal : ∀ j : Fin m, deepImbalance W j = 0 := fun j => by
    change S * Sᵀ - Sᵀ * S = 0
    rw [hS, sub_self]
  refine ⟨hbal, ?_⟩
  rw [deepNTK2_balanced_eq (m := m) W hbal U V]
  unfold deepSymNTK
  have hGL : W ⟨m, Nat.lt_succ_self m⟩ * (W ⟨m, Nat.lt_succ_self m⟩)ᵀ = S * S := by
    change S * Sᵀ = S * S; rw [hS]
  have hGR : (W ⟨0, Nat.zero_lt_succ m⟩)ᵀ * W ⟨0, Nat.zero_lt_succ m⟩ = S * S := by
    change Sᵀ * S = S * S; rw [hS]
  rw [hGL, hGR]

private lemma mat_conj_orth_pow {R A : Matrix (Fin 2) (Fin 2) ℝ}
    (hRtR : Rᵀ * R = 1) (n : ℕ) :
    (R * A * Rᵀ) ^ n = R * A ^ n * Rᵀ := by
  induction n with
  | zero =>
      simp only [pow_zero, Matrix.mul_one]
      have hRRt : R * Rᵀ = 1 := Matrix.mul_eq_one_comm.mp hRtR
      exact hRRt.symm
  | succ n ih =>
      calc (R * A * Rᵀ) ^ (n + 1)
          = (R * A * Rᵀ) ^ n * (R * A * Rᵀ) := pow_succ _ n
        _ = (R * A ^ n * Rᵀ) * (R * A * Rᵀ) := by rw [ih]
        _ = R * (A ^ n * ((Rᵀ * R) * A)) * Rᵀ := by simp only [Matrix.mul_assoc]
        _ = R * (A ^ n * A) * Rᵀ := by rw [hRtR, Matrix.one_mul]
        _ = R * A ^ (n + 1) * Rᵀ := by rw [← pow_succ]

/-- Exact `O(2)` equivariance of `deepSymNTK` for every depth `L = m + 1`. -/
theorem deepSymNTK_conj_orth (m : ℕ) {R : Matrix (Fin 2) (Fin 2) ℝ}
    (hRtR : Rᵀ * R = 1) (S U V : Matrix (Fin 2) (Fin 2) ℝ) :
    deepSymNTK m (R * S * Rᵀ) (R * U * Rᵀ) (R * V * Rᵀ) = deepSymNTK m S U V := by
  unfold deepSymNTK
  have hS2 : (R * S * Rᵀ) * (R * S * Rᵀ) = R * (S * S) * Rᵀ := by
    calc (R * S * Rᵀ) * (R * S * Rᵀ)
        = R * (S * ((Rᵀ * R) * S)) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (S * S) * Rᵀ := by rw [hRtR, Matrix.one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hS2, mat_conj_orth_pow hRtR (m - k.val), mat_conj_orth_pow hRtR k.val]
  unfold frobInner
  have ht : (R * U * Rᵀ)ᵀ = R * Uᵀ * Rᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [ht]
  have hmid :
      (R * Uᵀ * Rᵀ) * ((R * (S * S) ^ (m - k.val) * Rᵀ) * (R * V * Rᵀ) *
          (R * (S * S) ^ k.val * Rᵀ)) =
        R * (Uᵀ * ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val)) * Rᵀ := by
    calc (R * Uᵀ * Rᵀ) * ((R * (S * S) ^ (m - k.val) * Rᵀ) * (R * V * Rᵀ) *
            (R * (S * S) ^ k.val * Rᵀ))
        = R * (Uᵀ * ((Rᵀ * R) * ((S * S) ^ (m - k.val) * ((Rᵀ * R) * (V * ((Rᵀ * R) *
            (S * S) ^ k.val)))))) * Rᵀ := by simp only [Matrix.mul_assoc]
      _ = R * (Uᵀ * ((S * S) ^ (m - k.val) * V * (S * S) ^ k.val)) * Rᵀ := by
            rw [hRtR]; simp only [Matrix.one_mul, Matrix.mul_assoc]
  rw [hmid, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRtR, Matrix.one_mul]

/-- Off-diagonal spectral sum `K₂₂(m, g, h) = ∑_{r=0}^{m} g^{2r} h^{2(m-r)}`. -/
def deepK22 (m : ℕ) (g h : ℝ) : ℝ :=
  ∑ r : Fin (m + 1), g ^ (2 * r.val) * h ^ (2 * (m - r.val))

/-- Auxiliary positive kernel `T(m, g, h) = ∑_{k=0}^{m-1} (k + 1) g^{2k} h^{2(m-1-k)}`. -/
def deepT (m : ℕ) (g h : ℝ) : ℝ :=
  ∑ k : Fin m, ((k.val + 1 : ℕ) : ℝ) * g ^ (2 * k.val) * h ^ (2 * (m - 1 - k.val))

lemma deepK22_pos (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : 0 < deepK22 m g h := by
  unfold deepK22
  exact Finset.sum_pos (fun r _ => mul_pos (pow_pos hg _) (pow_pos hh _)) Finset.univ_nonempty

lemma deepT_pos {m : ℕ} (hm : 1 ≤ m) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : 0 < deepT m g h := by
  unfold deepT
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun k _ => ?_) hne
  exact mul_pos (mul_pos (by positivity) (pow_pos hg _)) (pow_pos hh _)

private lemma e13_diag_pow (a b : ℝ) (n : ℕ) :
    (Matrix.of ![![a, 0], ![0, b]]) ^ n = Matrix.of ![![a ^ n, 0], ![0, b ^ n]] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

/-- Exact diagonal form of `deepSymNTK` in the `sym2Mat` orthonormal basis:
`K_{diag(g, h)}(u, v) = (L g^{2m}) u₀ v₀ + (L h^{2m}) u₁ v₁ + K₂₂(m, g, h) u₂ v₂`. -/
theorem deepSymNTK_diag_eq (m : ℕ) (g h : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, h]]
    deepSymNTK m S (sym2Mat u) (sym2Mat v) =
      ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * u 0 * v 0 +
      ((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * u 1 * v 1 +
      deepK22 m g h * u 2 * v 2 := by
  intro S
  have hS2 : S * S = Matrix.of ![![g ^ 2, 0], ![0, h ^ 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hterm : ∀ k : Fin (m + 1),
      frobInner (sym2Mat u) ((S * S) ^ (m - k.val) * sym2Mat v * (S * S) ^ k.val) =
        g ^ (2 * m) * u 0 * v 0 + h ^ (2 * m) * u 1 * v 1 +
          (g ^ (2 * (m - k.val)) * h ^ (2 * k.val) +
            h ^ (2 * (m - k.val)) * g ^ (2 * k.val)) / 2 * u 2 * v 2 := by
    intro k
    rw [hS2, e13_diag_pow, e13_diag_pow]
    have hdiag_conj : ∀ (c1 c2 d1 d2 : ℝ),
        Matrix.of ![![c1, 0], ![0, c2]] * sym2Mat v * Matrix.of ![![d1, 0], ![0, d2]] =
          Matrix.of ![![c1 * d1 * v 0, c1 * d2 * (v 2 / Real.sqrt 2)],
                      ![c2 * d1 * (v 2 / Real.sqrt 2), c2 * d2 * v 1]] := by
      intro c1 c2 d1 d2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hdiag_conj]
    have hg_add : (g ^ 2) ^ (m - k.val) * (g ^ 2) ^ k.val = g ^ (2 * m) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have hh_add : (h ^ 2) ^ (m - k.val) * (h ^ 2) ^ k.val = h ^ (2 * m) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    rw [hg_add, hh_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    unfold frobInner
    rw [sym2Mat_transpose, Matrix.trace_fin_two]
    simp only [sym2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs0]
    rw [hs2]
    ring
  unfold deepSymNTK
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hrev :
      ∑ k : Fin (m + 1), g ^ (2 * (m - k.val)) * h ^ (2 * k.val) = deepK22 m g h := by
    unfold deepK22
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have h1 : m + 1 - (k.val + 1) = m - k.val := by omega
    have h2 : m - (m - k.val) = k.val := by omega
    rw [h1, h2]
  have hfwd :
      ∑ k : Fin (m + 1), h ^ (2 * (m - k.val)) * g ^ (2 * k.val) = deepK22 m g h := by
    unfold deepK22
    refine Finset.sum_congr rfl fun k _ => by ring
  have hmid :
      (∑ k : Fin (m + 1),
          (g ^ (2 * (m - k.val)) * h ^ (2 * k.val) +
            h ^ (2 * (m - k.val)) * g ^ (2 * k.val)) / 2 * u 2 * v 2) =
        deepK22 m g h * u 2 * v 2 := by
    have hs :
        (∑ k : Fin (m + 1),
          (g ^ (2 * (m - k.val)) * h ^ (2 * k.val) +
            h ^ (2 * (m - k.val)) * g ^ (2 * k.val))) = 2 * deepK22 m g h := by
      rw [Finset.sum_add_distrib, hrev, hfwd]; ring
    calc ∑ k : Fin (m + 1),
          (g ^ (2 * (m - k.val)) * h ^ (2 * k.val) +
            h ^ (2 * (m - k.val)) * g ^ (2 * k.val)) / 2 * u 2 * v 2
        = ((∑ k : Fin (m + 1),
            (g ^ (2 * (m - k.val)) * h ^ (2 * k.val) +
              h ^ (2 * (m - k.val)) * g ^ (2 * k.val))) / 2) * u 2 * v 2 := by
            simp_rw [div_eq_mul_inv]
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = deepK22 m g h * u 2 * v 2 := by rw [hs]; ring
  rw [hmid]
  ring

/-! ### 2. Core Polynomial Factorization Identities (`T(m, g, h)` Factors Everything!) -/

/-- Geometric product identity: `(g² - h²) · K₂₂(m, g, h) = g^{2(m+1)} - h^{2(m+1)}`. -/
theorem deep_k22_geom_mul (m : ℕ) (g h : ℝ) :
    (g ^ 2 - h ^ 2) * deepK22 m g h = g ^ (2 * (m + 1)) - h ^ (2 * (m + 1)) := by
  induction m with
  | zero =>
      simp [deepK22]
  | succ m ih =>
      have hrec : deepK22 (m + 1) g h = h ^ 2 * deepK22 m g h + g ^ (2 * (m + 1)) := by
        unfold deepK22
        rw [Fin.sum_univ_castSucc]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Fin.val_castSucc]
          have he : 2 * (m + 1 - r.val) = 2 + 2 * (m - r.val) := by omega
          rw [he, pow_add]; ring
        · simp
      rw [hrec]
      calc (g ^ 2 - h ^ 2) * (h ^ 2 * deepK22 m g h + g ^ (2 * (m + 1)))
          = h ^ 2 * ((g ^ 2 - h ^ 2) * deepK22 m g h) + (g ^ 2 - h ^ 2) * g ^ (2 * (m + 1)) := by
              ring
        _ = h ^ 2 * (g ^ (2 * (m + 1)) - h ^ (2 * (m + 1))) +
              (g ^ 2 - h ^ 2) * g ^ (2 * (m + 1)) := by rw [ih]
        _ = g ^ (2 * (m + 1 + 1)) - h ^ (2 * (m + 1 + 1)) := by
              rw [show 2 * (m + 1 + 1) = 2 + 2 * (m + 1) by omega, pow_add g, pow_add h]; ring

/-- Key factorization identity: `(m + 1) g^{2m} - K₂₂(m, g, h) = (g² - h²) · T(m, g, h)`. -/
theorem deep_diag_diff_factor (m : ℕ) (g h : ℝ) :
    ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h = (g ^ 2 - h ^ 2) * deepT m g h := by
  induction m with
  | zero =>
      simp [deepK22, deepT]
  | succ m ih =>
      have hK_rec : deepK22 (m + 1) g h = h ^ 2 * deepK22 m g h + g ^ (2 * (m + 1)) := by
        unfold deepK22
        rw [Fin.sum_univ_castSucc]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Fin.val_castSucc]
          have he : 2 * (m + 1 - r.val) = 2 + 2 * (m - r.val) := by omega
          rw [he, pow_add]; ring
        · simp
      have hT_rec :
          deepT (m + 1) g h = h ^ 2 * deepT m g h + ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) := by
        unfold deepT
        rw [Fin.sum_univ_castSucc]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Fin.val_castSucc]
          have he : 2 * (m + 1 - 1 - k.val) = 2 + 2 * (m - 1 - k.val) := by omega
          rw [he, pow_add]; ring
        · simp
      rw [hK_rec, hT_rec]
      have hLHS :
          ((m + 1 + 1 : ℕ) : ℝ) * g ^ (2 * (m + 1)) -
              (h ^ 2 * deepK22 m g h + g ^ (2 * (m + 1))) =
            ((m + 1 : ℕ) : ℝ) * g ^ (2 * (m + 1)) - h ^ 2 * deepK22 m g h := by
        push_cast; ring
      have hsplit :
          ((m + 1 : ℕ) : ℝ) * g ^ (2 * (m + 1)) - h ^ 2 * deepK22 m g h =
            h ^ 2 * (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h) +
              (g ^ 2 - h ^ 2) * (((m + 1 : ℕ) : ℝ) * g ^ (2 * m)) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add g]; ring
      rw [hLHS, hsplit, ih]; ring

/-- Exact derivative of `K₂₂(m, g, h)` with respect to `g`:
`d/dg K₂₂(m, g, h) = 2 g · T(m, g, h)`. -/
theorem hasDerivAt_deepK22_g (m : ℕ) (g h : ℝ) :
    HasDerivAt (fun x : ℝ => deepK22 m x h) (2 * g * deepT m g h) g := by
  unfold deepK22
  have hsum : HasDerivAt
      (∑ r : Fin (m + 1), fun x : ℝ => x ^ (2 * r.val) * h ^ (2 * (m - r.val)))
      (∑ r : Fin (m + 1), ((2 * r.val : ℕ) : ℝ) * g ^ (2 * r.val - 1) * h ^ (2 * (m - r.val))) g :=
    HasDerivAt.sum (u := Finset.univ) fun r _ =>
      (hasDerivAt_pow (2 * r.val) g).mul_const (h ^ (2 * (m - r.val)))
  have hsum' : HasDerivAt (fun x : ℝ => ∑ r : Fin (m + 1), x ^ (2 * r.val) * h ^ (2 * (m - r.val)))
      (∑ r : Fin (m + 1), ((2 * r.val : ℕ) : ℝ) * g ^ (2 * r.val - 1) * h ^ (2 * (m - r.val))) g :=
    hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
      simp [Finset.sum_apply])
  refine hsum'.congr_deriv ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, mul_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ]
  unfold deepT
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he1 : 2 * (k.val + 1) - 1 = 1 + 2 * k.val := by omega
  have he2 : m - (k.val + 1) = m - 1 - k.val := by omega
  rw [he1, he2, pow_add g 1 (2 * k.val), pow_one]
  push_cast
  ring

/-! ### 3. Universal All-Depth `L ≥ 2` Codazzi Obstruction & No-Mirror-Descent Theorem -/

/-- Rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]] ∈ SO(2)`. -/
private noncomputable def rot2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

private lemma rot2_orth (θ : ℝ) : (rot2 θ)ᵀ * rot2 θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.sin_sq_add_cos_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma rot2_zero : rot2 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2]

/-- Entrywise derivative of `R(θ) diag(a, b) R(θ)ᵀ` in `sym2Mat` coordinates at `θ = 0`:
`z'(0) = (0, 0, √2 (a - b)) = (√2 (a - b)) • stdE 2`. -/
private lemma hasDerivAt_rot2_diag_coords (a b : ℝ) :
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
      WithLp.toLp 2
        ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
          a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
          Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ]
    γ 0 = WithLp.toLp 2 ![a, b, 0] ∧
    HasDerivAt γ ((Real.sqrt 2 * (a - b)) • stdE 2) 0 ∧
    (∀ θ : ℝ, sym2Mat (γ θ) = rot2 θ * Matrix.of ![![a, 0], ![0, b]] * (rot2 θ)ᵀ) := by
  intro γ
  have h0 : γ 0 = WithLp.toLp 2 ![a, b, 0] := by
    ext i; fin_cases i <;> simp [γ]
  have hmat : ∀ θ : ℝ, sym2Mat (γ θ) = rot2 θ * Matrix.of ![![a, 0], ![0, b]] * (rot2 θ)ᵀ := by
    intro θ
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    ext i j
    fin_cases i <;> fin_cases j
    · simp [sym2Mat, γ, rot2, Matrix.mul_apply, Fin.sum_univ_two]; ring
    · simp [sym2Mat, γ, rot2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs0]; ring
    · simp [sym2Mat, γ, rot2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hs0]; ring
    · simp [sym2Mat, γ, rot2, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hcos := Real.hasDerivAt_cos (0 : ℝ)
  have hsin := Real.hasDerivAt_sin (0 : ℝ)
  have hc0 : HasDerivAt (fun θ => a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) 0 0 :=
    (((hcos.pow 2).const_mul a).add ((hsin.pow 2).const_mul b)).congr_deriv (by simp)
  have hc1 : HasDerivAt (fun θ => a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2) 0 0 :=
    (((hsin.pow 2).const_mul a).add ((hcos.pow 2).const_mul b)).congr_deriv (by simp)
  have hc2 : HasDerivAt (fun θ => Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ)
      (Real.sqrt 2 * (a - b)) 0 :=
    ((hsin.const_mul (Real.sqrt 2 * (a - b))).mul hcos).congr_deriv (by simp)
  have hpi : HasDerivAt (fun θ : ℝ =>
      ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
        a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
        Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ])
      ![0, 0, Real.sqrt 2 * (a - b)] 0 := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hder : HasDerivAt γ ((Real.sqrt 2 * (a - b)) • stdE 2) 0 :=
    (toE.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_deriv (by
      ext i; fin_cases i <;> simp [toE, stdE])
  exact ⟨h0, hder, hmat⟩

private lemma rot2_mul_sym2 (θ x w t : ℝ) :
    rot2 θ * Matrix.of ![![x, w], ![w, t]] * (rot2 θ)ᵀ =
      Matrix.of
        ![![Real.cos θ ^ 2 * x - 2 * Real.sin θ * Real.cos θ * w + Real.sin θ ^ 2 * t,
            Real.sin θ * Real.cos θ * (x - t) + (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w],
          ![Real.sin θ * Real.cos θ * (x - t) + (Real.cos θ ^ 2 - Real.sin θ ^ 2) * w,
            Real.sin θ ^ 2 * x + 2 * Real.sin θ * Real.cos θ * w + Real.cos θ ^ 2 * t]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]; ring
  · simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]; ring
  · simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]; ring
  · simp [rot2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]; ring

/-- Exact directional derivative `∂₂ K₀₂^{(L)}(diag(g^L, h^L)) = ((m+1) g^{2m} - K₂₂) / (g^L - h^L)`
obtained via pure `O(2)` rotation equivariance (zero `L`-th root differentiation!). -/
theorem deep_dK02_e2 (m : ℕ) {g h : ℝ} (hne : g ^ (m + 1) ≠ h ^ (m + 1))
    {K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : DifferentiableAt ℝ (fun z => K z 0 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    fderiv ℝ (fun z => K z 0 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) (stdE 2) =
      (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h) / (g ^ (m + 1) - h ^ (m + 1)) := by
  set a := g ^ (m + 1)
  set b := h ^ (m + 1)
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
  rcases hasDerivAt_rot2_diag_coords a b with ⟨hγ0, hγ_der, hγ_mat⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
    WithLp.toLp 2
      ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
        a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
        Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ]
  have hLHS : HasDerivAt (fun θ => K (γ θ) 0 2)
      (Real.sqrt 2 * (a - b) * fderiv ℝ (fun z => K z 0 2) y (stdE 2)) 0 := by
    have hγ0' : γ 0 = y := by ext i; fin_cases i <;> simp [γ, y]
    have hf : HasFDerivAt (fun z => K z 0 2) (fderiv ℝ (fun z => K z 0 2) y) (γ 0) := by
      rw [hγ0']; exact hK_diff.hasFDerivAt
    have hc := hf.comp_hasDerivAt 0 hγ_der
    simpa only [map_smul, smul_eq_mul] using hc
  have hRHS : HasDerivAt (fun θ => K (γ θ) 0 2)
      (Real.sqrt 2 * (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h)) 0 := by
    have hcos := Real.hasDerivAt_cos (0 : ℝ)
    have hsin := Real.hasDerivAt_sin (0 : ℝ)
    have hf : HasDerivAt
        (fun θ =>
          ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * Real.cos θ ^ 2 *
            (Real.sqrt 2 * Real.sin θ * Real.cos θ) +
          ((m + 1 : ℕ) : ℝ) * h ^ (2 * m) * Real.sin θ ^ 2 *
            (-Real.sqrt 2 * Real.sin θ * Real.cos θ) +
          deepK22 m g h * (-Real.sqrt 2 * Real.sin θ * Real.cos θ) *
            (Real.cos θ ^ 2 - Real.sin θ ^ 2))
        (Real.sqrt 2 * (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) - deepK22 m g h)) 0 := by
      have ht1 := ((hcos.pow 2).const_mul (((m + 1 : ℕ) : ℝ) * g ^ (2 * m))).mul
        ((hsin.const_mul (Real.sqrt 2)).mul hcos)
      have ht2 := ((hsin.pow 2).const_mul (((m + 1 : ℕ) : ℝ) * h ^ (2 * m))).mul
        ((hsin.const_mul (-Real.sqrt 2)).mul hcos)
      have ht3 := (((hsin.const_mul (-Real.sqrt 2)).mul hcos).const_mul (deepK22 m g h)).mul
        ((hcos.pow 2).sub (hsin.pow 2))
      exact ((ht1.add ht2).add ht3).congr_deriv (by simp; ring)
    refine hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
    set Sθ := rot2 θ * Matrix.of ![![g, 0], ![0, h]] * (rot2 θ)ᵀ
    have hSθ_sym : Sθᵀ = Sθ := by
      simp only [Sθ, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hD : (Matrix.of ![![g, 0], ![0, h]])ᵀ = Matrix.of ![![g, 0], ![0, h]] := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hD, Matrix.mul_assoc]
    have hSθ_pow : Sθ ^ (m + 1) = sym2Mat (γ θ) := by
      rw [mat_conj_orth_pow (rot2_orth θ) (m + 1), e13_diag_pow]
      exact (hγ_mat θ).symm
    have heval := hK_eq Sθ (γ θ) hSθ_sym hSθ_pow (stdE 0) (stdE 2)
    have hdot : dotProduct (stdE 0) ((K (γ θ)).mulVec (stdE 2)) = K (γ θ) 0 2 := by
      simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot] at heval
    let uθ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![Real.cos θ ^ 2, Real.sin θ ^ 2, -Real.sqrt 2 * Real.sin θ * Real.cos θ]
    let vθ : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2
        ![Real.sqrt 2 * Real.sin θ * Real.cos θ,
          -Real.sqrt 2 * Real.sin θ * Real.cos θ,
          Real.cos θ ^ 2 - Real.sin θ ^ 2]
    have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    have hneg_cancel : (-Real.sqrt 2 * Real.sin θ * Real.cos θ) / Real.sqrt 2 =
        -(Real.sin θ * Real.cos θ) := by
      calc (-Real.sqrt 2 * Real.sin θ * Real.cos θ) / Real.sqrt 2
          = (Real.sqrt 2 * (-(Real.sin θ * Real.cos θ))) / Real.sqrt 2 := by ring
        _ = -(Real.sin θ * Real.cos θ) := mul_div_cancel_left₀ _ hs0
    have hu0 : uθ 0 = Real.cos θ ^ 2 := rfl
    have hu1 : uθ 1 = Real.sin θ ^ 2 := rfl
    have hu2 : uθ 2 = -Real.sqrt 2 * Real.sin θ * Real.cos θ := rfl
    have hu_mat : sym2Mat uθ =
        Matrix.of ![![Real.cos θ ^ 2, -(Real.sin θ * Real.cos θ)],
                    ![-(Real.sin θ * Real.cos θ), Real.sin θ ^ 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, hu0, hu1, hu2, hneg_cancel]
    have hstd0 : sym2Mat (stdE 0) = Matrix.of ![![1, 0], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
    have hu_conj : rot2 θ * sym2Mat uθ * (rot2 θ)ᵀ = sym2Mat (stdE 0) := by
      rw [hu_mat, rot2_mul_sym2, hstd0]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero]
        calc _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by ring
          _ = 1 := by rw [hsc, one_pow]
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.head_cons]; ring
    have hv0 : vθ 0 = Real.sqrt 2 * Real.sin θ * Real.cos θ := rfl
    have hv1 : vθ 1 = -Real.sqrt 2 * Real.sin θ * Real.cos θ := rfl
    have hv2 : vθ 2 = Real.cos θ ^ 2 - Real.sin θ ^ 2 := rfl
    have hpos_inv : Real.sqrt 2 * Real.sin θ * Real.cos θ =
        (Real.sqrt 2)⁻¹ * (2 * Real.sin θ * Real.cos θ) := by
      calc Real.sqrt 2 * Real.sin θ * Real.cos θ
          = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 ^ 2 * Real.sin θ * Real.cos θ) := by
              rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
        _ = (Real.sqrt 2)⁻¹ * (2 * Real.sin θ * Real.cos θ) := by rw [hs2]
    have hneg_inv : -Real.sqrt 2 * Real.sin θ * Real.cos θ =
        (Real.sqrt 2)⁻¹ * -(2 * Real.sin θ * Real.cos θ) := by
      calc -Real.sqrt 2 * Real.sin θ * Real.cos θ
          = -(Real.sqrt 2 * Real.sin θ * Real.cos θ) := by ring
        _ = (Real.sqrt 2)⁻¹ * -(2 * Real.sin θ * Real.cos θ) := by rw [hpos_inv]; ring
    have hv_mat : sym2Mat vθ = (Real.sqrt 2)⁻¹ •
        Matrix.of ![![2 * Real.sin θ * Real.cos θ, Real.cos θ ^ 2 - Real.sin θ ^ 2],
                    ![Real.cos θ ^ 2 - Real.sin θ ^ 2, -(2 * Real.sin θ * Real.cos θ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sym2Mat, hv0, hv1, hv2, hpos_inv, hneg_inv, div_eq_inv_mul]
    have hstd2 : sym2Mat (stdE 2) =
        Matrix.of ![![0, (Real.sqrt 2)⁻¹], ![(Real.sqrt 2)⁻¹, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, stdE]
    have hv_conj : rot2 θ * sym2Mat vθ * (rot2 θ)ᵀ = sym2Mat (stdE 2) := by
      rw [hv_mat, Matrix.mul_smul, Matrix.smul_mul, rot2_mul_sym2, hstd2]
      ext i j; fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero]; ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        calc _ = (Real.sqrt 2)⁻¹ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by ring
          _ = (Real.sqrt 2)⁻¹ := by rw [hsc, one_pow, mul_one]
      · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        calc _ = (Real.sqrt 2)⁻¹ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) ^ 2 := by ring
          _ = (Real.sqrt 2)⁻¹ := by rw [hsc, one_pow, mul_one]
      · simp only [Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons]; ring
    rw [heval, ← hu_conj, ← hv_conj,
        deepSymNTK_conj_orth m (rot2_orth θ) _ _ _,
        deepSymNTK_diag_eq m g h uθ vθ]
    simp only [hu0, hu1, hu2, hv0, hv1, hv2]
    ring
  have heq := hLHS.unique hRHS
  have hs0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hsub]
  apply mul_left_cancel₀ hs0
  linarith

/-- Exact directional derivative `∂₀ K₂₂^{(L)}(diag(g^L, h^L)) = 2 T(m, g, h) / (L g^{m - 1})`. -/
theorem deep_dK22_e0 (m : ℕ) {g h : ℝ} (hg : 0 < g)
    {K : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : DifferentiableAt ℝ (fun z => K z 2 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    fderiv ℝ (fun z => K z 2 2) (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) (stdE 0) =
      2 * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (m - 1)) := by
  set y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => WithLp.toLp 2 ![(g + t) ^ (m + 1), h ^ (m + 1), 0]
  have hγ0 : γ 0 = y := by ext i; fin_cases i <;> simp [γ, y]
  have hγ_der : HasDerivAt γ ((((m + 1 : ℕ) : ℝ) * g ^ m) • stdE 0) 0 := by
    have hpow : HasDerivAt (fun t : ℝ => (g + t) ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * g ^ m) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => g + t) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add g).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      have h := hlin.pow (m + 1)
      have hval : (fun t : ℝ => (g + t) ^ (m + 1)) = (fun t : ℝ => g + t) ^ (m + 1) := rfl
      rw [hval]
      exact h.congr_deriv (by simp)
    have hpi : HasDerivAt (fun t : ℝ => ![(g + t) ^ (m + 1), h ^ (m + 1), 0])
        ![((m + 1 : ℕ) : ℝ) * g ^ m, 0, 0] 0 := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · exact hpow
      · exact hasDerivAt_const 0 _
      · exact hasDerivAt_const 0 _
    let toE : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    exact (toE.hasFDerivAt.comp_hasDerivAt 0 hpi).congr_deriv (by
      ext i; fin_cases i <;> simp [toE, stdE])
  have hLHS : HasDerivAt (fun t => K (γ t) 2 2)
      (((m + 1 : ℕ) : ℝ) * g ^ m * fderiv ℝ (fun z => K z 2 2) y (stdE 0)) 0 := by
    have hf : HasFDerivAt (fun z => K z 2 2) (fderiv ℝ (fun z => K z 2 2) y) (γ 0) := by
      rw [hγ0]; exact hK_diff.hasFDerivAt
    simpa only [map_smul, smul_eq_mul] using hf.comp_hasDerivAt 0 hγ_der
  have hK22_eq : ∀ t : ℝ, K (γ t) 2 2 = deepK22 m (g + t) h := by
    intro t
    set St : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g + t, 0], ![0, h]]
    have hSt_sym : Stᵀ = St := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hSt_pow : St ^ (m + 1) = sym2Mat (γ t) := by
      rw [e13_diag_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, γ]
    have heval := hK_eq St (γ t) hSt_sym hSt_pow (stdE 2) (stdE 2)
    have hdot : dotProduct (stdE 2) ((K (γ t)).mulVec (stdE 2)) = K (γ t) 2 2 := by
      simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot, deepSymNTK_diag_eq m (g + t) h (stdE 2) (stdE 2)] at heval
    simpa [stdE] using heval
  have hRHS : HasDerivAt (fun t => K (γ t) 2 2) (2 * g * deepT m g h) 0 := by
    have hshift : HasDerivAt (fun t : ℝ => deepK22 m (g + t) h) (2 * g * deepT m g h) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => g + t) 1 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add g).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => rfl)
      have houter : HasDerivAt (fun x : ℝ => deepK22 m x h) (2 * g * deepT m g h)
          ((fun t : ℝ => g + t) 0) := by
        simpa only [add_zero] using hasDerivAt_deepK22_g m g h
      exact (houter.comp 0 hlin).congr_deriv (mul_one _)
    exact hshift.congr_of_eventuallyEq (Filter.Eventually.of_forall hK22_eq)
  have heq := hLHS.unique hRHS
  have hL0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hg0 : g ≠ 0 := ne_of_gt hg
  cases m with
  | zero =>
      simp [deepT] at heq ⊢
      exact heq
  | succ m' =>
      have hgm_eq : g ^ (m' + 1) = g ^ m' * g := pow_succ g m'
      simp only [Nat.add_sub_cancel] at heq ⊢
      rw [hgm_eq] at heq
      rw [eq_div_iff (mul_ne_zero hL0 (ne_of_gt (pow_pos hg m')))]
      apply mul_left_cancel₀ hg0
      linarith

/-- **Universal All-Depth `L = m + 1` Codazzi Obstruction Formula on `SPD(2)`**:
For ANY depth `L = m + 1 ≥ 1`, ANY `g, h > 0` with `g^L ≠ h^L` (`a = g^L, b = h^L`), and ANY
locally inverse pair `(K, gMet)` with `K(S^L) = deepSymNTK m S`:
`∂₂ g₂₀ - ∂₀ g₂₂ = (a - b) · T(m, g, h) / ((m + 1) · g^{2m} · K₂₂(m, g, h)²)`. -/
theorem deep_codazzi_diag_exact (m : ℕ) {g h : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hne : g ^ (m + 1) ≠ h ^ (m + 1))
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hgK : ∀ᶠ z in nhds (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]), gMet z * K z = 1)
    (hKg : K (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) *
      gMet (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, 0]
    fderiv ℝ (fun z => gMet z 2 0) y (stdE 2) - fderiv ℝ (fun z => gMet z 2 2) y (stdE 0) =
      (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2) := by
  intro a b y
  set K00 := ((m + 1 : ℕ) : ℝ) * g ^ (2 * m)
  set K11 := ((m + 1 : ℕ) : ℝ) * h ^ (2 * m)
  set K22 := deepK22 m g h
  have hK00_pos : 0 < K00 := mul_pos (by positivity) (pow_pos hg _)
  have hK11_pos : 0 < K11 := mul_pos (by positivity) (pow_pos hh _)
  have hK22_pos : 0 < K22 := deepK22_pos m hg hh
  have hKy_entry : ∀ r s : Fin 3,
      K y r s = match r, s with
        | 0, 0 => K00 | 1, 1 => K11 | 2, 2 => K22 | _, _ => 0 := by
    intro r s
    set S0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![g, 0], ![0, h]]
    have hS0_sym : S0ᵀ = S0 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hS0_pow : S0 ^ (m + 1) = sym2Mat y := by
      rw [e13_diag_pow]; ext i j; fin_cases i <;> fin_cases j <;> simp [sym2Mat, y, a, b]
    have hev := hK_eq S0 y hS0_sym hS0_pow (stdE r) (stdE s)
    have hdot : dotProduct (stdE r) ((K y).mulVec (stdE s)) = K y r s := by
      simp [dotProduct, Matrix.mulVec, stdE]
    rw [hdot, deepSymNTK_diag_eq m g h (stdE r) (stdE s)] at hev
    fin_cases r <;> fin_cases s <;> simpa [stdE, K00, K11, K22] using hev
  have hgy_entry : ∀ r s : Fin 3,
      gMet y r s = match r, s with
        | 0, 0 => K00⁻¹ | 1, 1 => K11⁻¹ | 2, 2 => K22⁻¹ | _, _ => 0 := by
    intro r s
    have hm : (K y * gMet y) r s = (1 : Matrix (Fin 3) (Fin 3) ℝ) r s :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M r s) hKg
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hKy_entry, Matrix.one_apply] at hm
    fin_cases r <;> fin_cases s <;>
      simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, zero_mul, add_zero, zero_add] at hm
    · exact eq_inv_of_mul_eq_one_right hm
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK00_pos)
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK00_pos)
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK11_pos)
    · exact eq_inv_of_mul_eq_one_right hm
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK11_pos)
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK22_pos)
    · exact (mul_eq_zero.mp hm).resolve_left (ne_of_gt hK22_pos)
    · exact eq_inv_of_mul_eq_one_right hm
  have hd1 : ∑ u : Fin 3, ∑ v : Fin 3,
      gMet y 2 u * fderiv ℝ (fun z => K z u v) y (stdE 2) * gMet y v 0 =
        -fderiv ℝ (fun z => gMet z 2 0) y (stdE 2) :=
    sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK hKg 2 2 0
  have hd2 : ∑ u : Fin 3, ∑ v : Fin 3,
      gMet y 2 u * fderiv ℝ (fun z => K z u v) y (stdE 0) * gMet y v 2 =
        -fderiv ℝ (fun z => gMet z 2 2) y (stdE 0) :=
    sum_g_deriv_K_g_eq_neg_deriv_g hK_diff hg_diff hgK hKg 2 0 2
  simp only [Fin.sum_univ_three, hgy_entry, mul_zero, zero_mul, add_zero, zero_add] at hd1 hd2
  have hK02_d := deep_dK02_e2 m hne (hK_diff 0 2) hK_eq
  have hK22_d := deep_dK22_e0 m hg (hK_diff 2 2) hK_eq
  have hK20_d : fderiv ℝ (fun z => K z 2 0) y (stdE 2) =
      (K00 - K22) / (a - b) := by
    have hK_sym_ev : ∀ θ : ℝ,
        let γ := fun θ : ℝ => WithLp.toLp 2
          ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
            a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
            Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ]
        K (γ θ) 2 0 = K (γ θ) 0 2 := by
      intro θ γ
      set Sθ := rot2 θ * Matrix.of ![![g, 0], ![0, h]] * (rot2 θ)ᵀ
      have hSθ_sym : Sθᵀ = Sθ := by
        simp only [Sθ, Matrix.transpose_mul, Matrix.transpose_transpose]
        have hD : (Matrix.of ![![g, 0], ![0, h]])ᵀ = Matrix.of ![![g, 0], ![0, h]] := by
          ext i j; fin_cases i <;> fin_cases j <;> rfl
        rw [hD, Matrix.mul_assoc]
      have hSθ_pow : Sθ ^ (m + 1) = sym2Mat (γ θ) := by
        rw [mat_conj_orth_pow (rot2_orth θ) (m + 1), e13_diag_pow]
        exact ((hasDerivAt_rot2_diag_coords a b).2.2 θ).symm
      have h1 := hK_eq Sθ (γ θ) hSθ_sym hSθ_pow (stdE 2) (stdE 0)
      have h2 := hK_eq Sθ (γ θ) hSθ_sym hSθ_pow (stdE 0) (stdE 2)
      have hd1' : dotProduct (stdE 2) ((K (γ θ)).mulVec (stdE 0)) = K (γ θ) 2 0 := by
        simp [dotProduct, Matrix.mulVec, stdE]
      have hd2' : dotProduct (stdE 0) ((K (γ θ)).mulVec (stdE 2)) = K (γ θ) 0 2 := by
        simp [dotProduct, Matrix.mulVec, stdE]
      rw [hd1'] at h1; rw [hd2'] at h2
      rw [h1, h2]
      unfold deepSymNTK
      trans ∑ k : Fin (m + 1),
          frobInner (sym2Mat (stdE 0))
            ((Sθ * Sθ) ^ k.val * sym2Mat (stdE 2) * (Sθ * Sθ) ^ (m - k.val))
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hsym_f : ∀ (A B U V : Matrix (Fin 2) (Fin 2) ℝ),
            Aᵀ = A → Bᵀ = B → Uᵀ = U → Vᵀ = V →
            frobInner U (A * V * B) = frobInner V (B * U * A) := by
          intro A B U V hA hB hU hV
          unfold frobInner
          rw [hU, hV]
          calc Matrix.trace (U * (A * V * B))
              = Matrix.trace ((U * A) * (V * B)) := by simp only [Matrix.mul_assoc]
            _ = Matrix.trace ((V * B) * (U * A)) := Matrix.trace_mul_comm _ _
            _ = Matrix.trace (V * (B * U * A)) := by simp only [Matrix.mul_assoc]
        have hS2_sym : (Sθ * Sθ)ᵀ = Sθ * Sθ := by rw [Matrix.transpose_mul, hSθ_sym]
        have hp_sym : ∀ n : ℕ, ((Sθ * Sθ) ^ n)ᵀ = (Sθ * Sθ) ^ n := fun n => by
          rw [Matrix.transpose_pow, hS2_sym]
        exact hsym_f ((Sθ * Sθ) ^ (m - k.val)) ((Sθ * Sθ) ^ k.val)
          (sym2Mat (stdE 2)) (sym2Mat (stdE 0)) (hp_sym _) (hp_sym _)
          (sym2Mat_transpose _) (sym2Mat_transpose _)
      · refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
        simp only [Fin.revPerm_apply, Fin.val_rev]
        have h1' : m + 1 - (k.val + 1) = m - k.val := by omega
        have h2' : m - (m - k.val) = k.val := by omega
        rw [h1', h2']
    rcases hasDerivAt_rot2_diag_coords a b with ⟨_, hγ_der, _⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
      WithLp.toLp 2
        ![a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2,
          a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2,
          Real.sqrt 2 * (a - b) * Real.sin θ * Real.cos θ]
    have hγ0' : γ 0 = y := by ext i; fin_cases i <;> simp [γ, y]
    have hL20 : HasDerivAt (fun θ => K (γ θ) 2 0)
        (Real.sqrt 2 * (a - b) * fderiv ℝ (fun z => K z 2 0) y (stdE 2)) 0 := by
      have hf : HasFDerivAt (fun z => K z 2 0) (fderiv ℝ (fun z => K z 2 0) y) (γ 0) := by
        rw [hγ0']; exact (hK_diff 2 0).hasFDerivAt
      simpa only [map_smul, smul_eq_mul] using hf.comp_hasDerivAt 0 hγ_der
    have hL02 : HasDerivAt (fun θ => K (γ θ) 0 2)
        (Real.sqrt 2 * (a - b) * fderiv ℝ (fun z => K z 0 2) y (stdE 2)) 0 := by
      have hf : HasFDerivAt (fun z => K z 0 2) (fderiv ℝ (fun z => K z 0 2) y) (γ 0) := by
        rw [hγ0']; exact (hK_diff 0 2).hasFDerivAt
      simpa only [map_smul, smul_eq_mul] using hf.comp_hasDerivAt 0 hγ_der
    have heq_f : fderiv ℝ (fun z => K z 2 0) y (stdE 2) =
        fderiv ℝ (fun z => K z 0 2) y (stdE 2) := by
      have huniq := hL20.unique (hL02.congr_of_eventuallyEq
        (Filter.Eventually.of_forall hK_sym_ev))
      have hfac : Real.sqrt 2 * (a - b) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))) (sub_ne_zero.mpr hne)
      exact mul_left_cancel₀ hfac huniq
    rw [heq_f, hK02_d]
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hne
  have hL_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hfact := deep_diag_diff_factor m g h
  have hgeom := deep_k22_geom_mul m g h
  have hK00_sub : K00 - K22 = (g ^ 2 - h ^ 2) * deepT m g h := hfact
  have hgeom_ab : (g ^ 2 - h ^ 2) * K22 = (a - b) * (a + b) := by
    have : g ^ (2 * (m + 1)) - h ^ (2 * (m + 1)) = (a - b) * (a + b) := by
      have hga : g ^ (2 * (m + 1)) = a ^ 2 := by rw [show a = g ^ (m + 1) from rfl, ← pow_mul]; congr 1; ring
      have hhb : h ^ (2 * (m + 1)) = b ^ 2 := by rw [show b = h ^ (m + 1) from rfl, ← pow_mul]; congr 1; ring
      rw [hga, hhb]; ring
    exact hgeom.trans this
  have hdg20 : fderiv ℝ (fun z => gMet z 2 0) y (stdE 2) =
      -(K22⁻¹ * ((K00 - K22) / (a - b)) * K00⁻¹) := by
    rw [hK20_d] at hd1; linarith
  have hdg22 : fderiv ℝ (fun z => gMet z 2 2) y (stdE 0) =
      -(K22⁻¹ * (2 * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (m - 1))) * K22⁻¹) := by
    rw [hK22_d] at hd2; linarith
  cases m with
  | zero =>
      simp [hdg20, hdg22, K00, K22, deepK22, deepT]
  | succ m' =>
      have hK00_gm : K00 = ((m' + 1 + 1 : ℕ) : ℝ) * g ^ m' * a := by
        rw [show K00 = ((m' + 1 + 1 : ℕ) : ℝ) * g ^ (2 * (m' + 1)) from rfl]
        have hga : g ^ m' * a = g ^ (2 * (m' + 1)) := by
          rw [show a = g ^ (m' + 1 + 1) from rfl, ← pow_add]
          congr 1; omega
        rw [← hga]; ring
      have hK00_ne : K00 ≠ 0 := ne_of_gt hK00_pos
      have hK22_ne : K22 ≠ 0 := ne_of_gt hK22_pos
      have hgm1_ne : g ^ m' ≠ 0 := ne_of_gt (pow_pos hg m')
      have ha_ne : a ≠ 0 := ne_of_gt (pow_pos hg (m' + 1 + 1))
      have hterm1 : -(K22⁻¹ * ((K00 - K22) / (a - b)) * K00⁻¹) =
          -((a + b) * deepT (m' + 1) g h) / (K00 * K22 ^ 2) := by
        have hnum : K22 * (K00 - K22) = (a - b) * (a + b) * deepT (m' + 1) g h := by
          rw [hK00_sub]
          calc K22 * ((g ^ 2 - h ^ 2) * deepT (m' + 1) g h)
              = ((g ^ 2 - h ^ 2) * K22) * deepT (m' + 1) g h := by ring
            _ = (a - b) * (a + b) * deepT (m' + 1) g h := by rw [hgeom_ab]
        field_simp [hK00_ne, hK22_ne, hsub_ne]
        linear_combination -hnum
      have hterm2 : -(K22⁻¹ * (2 * deepT (m' + 1) g h / (((m' + 1 + 1 : ℕ) : ℝ) * g ^ m')) * K22⁻¹) =
          -(2 * a * deepT (m' + 1) g h) / (K00 * K22 ^ 2) := by
        rw [hK00_gm]
        field_simp [hL_ne, hgm1_ne, ha_ne, hK22_ne]
      simp only [Nat.add_sub_cancel] at hdg22
      rw [hdg20, hdg22, hterm1, hterm2, ← sub_div]
      congr 1
      ring

/-- **Sharp Non-Vanishing for ALL Depths `L ≥ 2`**:
For ANY `m ≥ 1` (`L = m + 1 ≥ 2`) and ANY `g, h > 0` with `g ≠ h`, the Codazzi obstruction is
strictly nonzero (`> 0` for `g > h`, `< 0` for `g < h`), and vanishes identically at `L = 1`! -/
theorem deep_codazzi_diag_sign_and_nonzero {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let a := g ^ (m + 1)
    let b := h ^ (m + 1)
    let obs := (a - b) * deepT m g h / (((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2)
    obs ≠ 0 ∧ (h < g → 0 < obs) ∧ (g < h → obs < 0) := by
  intro a b obs
  have hT : 0 < deepT m g h := deepT_pos hm hg hh
  have hden : 0 < ((m + 1 : ℕ) : ℝ) * g ^ (2 * m) * (deepK22 m g h) ^ 2 :=
    mul_pos (mul_pos (by positivity) (pow_pos hg _)) (sq_pos_of_pos (deepK22_pos m hg hh))
  have hgt : h < g → 0 < obs := fun hlt =>
    div_pos (mul_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt (le_of_lt hh) (Nat.succ_ne_zero m))) hT) hden
  have hlt : g < h → obs < 0 := fun hlt' =>
    div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos
        (sub_neg.mpr (pow_lt_pow_left₀ hlt' (le_of_lt hg) (Nat.succ_ne_zero m))) hT) hden
  refine ⟨?_, hgt, hlt⟩
  rcases lt_or_gt_of_ne hne with h1 | h2
  · exact ne_of_lt (hlt h1)
  · exact ne_of_gt (hgt h2)

/-- **All-Depth `L ≥ 2` No Local `C³` Mirror-Descent Potential on `SPD(2)`**:
For ANY finite depth `L = m + 1 ≥ 2`, NO `C³` scalar potential `ψ` satisfies `gMet = ∇² ψ` in any
neighborhood of ANY non-scalar diagonal `P = diag(g^L, h^L) ∈ SPD(2)` (`g, h > 0, g ≠ h`)! -/
theorem deep_no_local_hessian_potential {m : ℕ} (hm : 1 ≤ m) {g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s)
      (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]))
    (hgK : ∀ᶠ z in nhds (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]), gMet z * K z = 1)
    (hKg : K (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) *
      gMet (WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0]
    ¬ ∃ ψ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffAt ℝ 3 ψ y ∧
        ∀ᶠ z in nhds y, ∀ i j : Fin 3,
          gMet z i j = inner ℝ (stdE j) (fderiv ℝ (gradient ψ) z (stdE i)) := by
  intro y ⟨ψ, hψ, heq⟩
  have hpow_ne : g ^ (m + 1) ≠ h ^ (m + 1) := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ne_of_lt (pow_lt_pow_left₀ h1 (le_of_lt hg) (Nat.succ_ne_zero m))
    · exact ne_of_gt (pow_lt_pow_left₀ h2 (le_of_lt hh) (Nat.succ_ne_zero m))
  have hcod := hessian_satisfies_codazzi hψ 2 0 2
  dsimp only at hcod
  have h20 : (fun z => gMet z 2 0) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 0) (fderiv ℝ (gradient ψ) z (stdE 2)) :=
    heq.mono fun z hz => hz 2 0
  have h22 : (fun z => gMet z 2 2) =ᶠ[nhds y]
      fun z => inner ℝ (stdE 2) (fderiv ℝ (gradient ψ) z (stdE 2)) :=
    heq.mono fun z hz => hz 2 2
  rw [← h20.fderiv_eq, ← h22.fderiv_eq] at hcod
  have hdiff := deep_codazzi_diag_exact m hg hh hpow_ne hK_diff hg_diff hgK hKg hK_eq
  dsimp only at hdiff
  have hnz := (deep_codazzi_diag_sign_and_nonzero hm hg hh hne).1
  exact hnz (by linarith)

/-- **All-Depth `L ≥ 2` Non-Vanishing Horizontal Lie Bracket via `C06`**:
For ANY closed `C²` realization `Φ : E → ℝ³` hitting `P = diag(g^L, h^L)` (`g ≠ h`, `L ≥ 2`) whose
NTK matches `deepSymNTK m`, the horizontal distribution is strictly non-integrable. -/
theorem deep_horizProj_lieBracket_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h)
    {Φ : E → EuclideanSpace ℝ (Fin 3)} {θ : E}
    {K gMet : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ θ)
    (hθ : Φ θ = WithLp.toLp 2 ![g ^ (m + 1), h ^ (m + 1), 0])
    (hclosed : ∀ᶠ x in nhds θ, ∀ r s : Fin 3, ntk2 Φ x (stdE r) (stdE s) = K (Φ x) r s)
    (hK_diff : ∀ r s, DifferentiableAt ℝ (fun z => K z r s) (Φ θ))
    (hg_diff : ∀ r s, DifferentiableAt ℝ (fun z => gMet z r s) (Φ θ))
    (hgK : ∀ᶠ z in nhds (Φ θ), gMet z * K z = 1)
    (hKg : K (Φ θ) * gMet (Φ θ) = 1)
    (hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ (m + 1) = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((K z).mulVec v) = deepSymNTK m S (sym2Mat u) (sym2Mat v)) :
    ¬ ∀ j k : Fin 3,
      horizProj Φ θ (lieBracket (horizField Φ (stdE j)) (horizField Φ (stdE k)) θ) = 0 := by
  intro hall
  have hpow_ne : g ^ (m + 1) ≠ h ^ (m + 1) := by
    rcases lt_or_gt_of_ne hne with h1 | h2
    · exact ne_of_lt (pow_lt_pow_left₀ h1 (le_of_lt hg) (Nat.succ_ne_zero m))
    · exact ne_of_gt (pow_lt_pow_left₀ h2 (le_of_lt hh) (Nat.succ_ne_zero m))
  have hcod := (horizProj_lieBracket_eq_zero_iff_codazzi hΦ hK_diff hg_diff hclosed hgK hKg).mp hall
  have h202 := hcod 2 0 2
  rw [hθ] at h202 hK_diff hg_diff hgK hKg
  have hdiff := deep_codazzi_diag_exact m hg hh hpow_ne hK_diff hg_diff hgK hKg hK_eq
  dsimp only at hdiff
  have hnz := (deep_codazzi_diag_sign_and_nonzero hm hg hh hne).1
  exact hnz (by linarith)

/-- **Exact Depth-Comparison Witness at `g = 2, h = 1`**:
- `L = 1` (`m = 0`): Codazzi obstruction = `0` (Euclidean metric IS exact Hessian);
- `L = 2` (`m = 1`): Codazzi obstruction = `3 / 200` (exact match to `E12` at `a = 4, b = 1`!);
- `L = 3` (`m = 2`): Codazzi obstruction = `1 / 336` (at `a = 8, b = 1`!). -/
theorem deep_codazzi_l1_l2_l3_witness :
    let obs (m : ℕ) :=
      ((2 : ℝ) ^ (m + 1) - (1 : ℝ) ^ (m + 1)) * deepT m 2 1 /
        (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) * (deepK22 m 2 1) ^ 2)
    obs 0 = 0 ∧ obs 1 = (3 : ℝ) / 200 ∧ obs 2 = (1 : ℝ) / 336 := by
  intro obs
  refine ⟨?_, ?_, ?_⟩
  · simp [obs, deepT]
  · simp [obs, deepT, deepK22, Fin.sum_univ_two]; norm_num
  · simp [obs, deepT, deepK22, Fin.sum_univ_two, Fin.sum_univ_three]; norm_num

private def e13CoordProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma e13_diff_bwK (z : EuclideanSpace ℝ (Fin 3)) (r s : Fin 3) :
    DifferentiableAt ℝ (fun y => bwK y r s) z := by
  fin_cases r <;> fin_cases s
  · exact (e13CoordProj 0).differentiableAt.const_mul 2
  · exact differentiableAt_const 0
  · exact (e13CoordProj 2).differentiableAt
  · exact differentiableAt_const 0
  · exact (e13CoordProj 1).differentiableAt.const_mul 2
  · exact (e13CoordProj 2).differentiableAt
  · exact (e13CoordProj 2).differentiableAt
  · exact (e13CoordProj 2).differentiableAt
  · exact (e13CoordProj 0).differentiableAt.add (e13CoordProj 1).differentiableAt

private lemma e13_diff_bwG {z : EuclideanSpace ℝ (Fin 3)} (hz : isSPD2 z) (r s : Fin 3) :
    DifferentiableAt ℝ (fun y => bwG y r s) z := by
  rcases hz with ⟨h0, h1, hΔ0⟩
  have hden : 2 * (z 0 + z 1) * (2 * z 0 * z 1 - z 2 ^ 2) ≠ 0 :=
    ne_of_gt (mul_pos (mul_pos (by norm_num) (add_pos h0 h1)) hΔ0)
  have hc0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0) z :=
    (e13CoordProj 0).differentiableAt
  have hc1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 1) z :=
    (e13CoordProj 1).differentiableAt
  have hc2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 2) z :=
    (e13CoordProj 2).differentiableAt
  have hT : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y 0 + y 1) z := hc0.add hc1
  have hΔ : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) => 2 * y 0 * y 1 - y 2 ^ 2) z :=
    ((hc0.const_mul 2).mul hc1).sub (hc2.pow 2)
  have hDinv : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (2 * (y 0 + y 1) * (2 * y 0 * y 1 - y 2 ^ 2))⁻¹) z :=
    ((hT.const_mul 2).mul hΔ).inv hden
  have hdiv : ∀ (f : EuclideanSpace ℝ (Fin 3) → ℝ), DifferentiableAt ℝ f z →
      DifferentiableAt ℝ
        (fun y => f y / (2 * (y 0 + y 1) * (2 * y 0 * y 1 - y 2 ^ 2))) z :=
    fun _ hf => (hf.mul hDinv).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => (div_eq_mul_inv _ _).symm)
  fin_cases r <;> fin_cases s
  · exact hdiv (fun y => 2 * y 1 * (y 0 + y 1) - y 2 ^ 2)
      (((hc1.const_mul 2).mul hT).sub (hc2.pow 2))
  · exact hdiv (fun y => y 2 ^ 2) (hc2.pow 2)
  · exact hdiv (fun y => -(2 * y 1 * y 2)) (((hc1.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => y 2 ^ 2) (hc2.pow 2)
  · exact hdiv (fun y => 2 * y 0 * (y 0 + y 1) - y 2 ^ 2)
      (((hc0.const_mul 2).mul hT).sub (hc2.pow 2))
  · exact hdiv (fun y => -(2 * y 0 * y 2)) (((hc0.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => -(2 * y 1 * y 2)) (((hc1.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => -(2 * y 0 * y 2)) (((hc0.const_mul 2).mul hc2).neg)
  · exact hdiv (fun y => 4 * y 0 * y 1) ((hc0.const_mul 4).mul hc1)

/-- **Non-Vacuity & `E12` Consistency at `L = 2` (`m = 1`)**:
`E12`'s `(bwK, bwG)` satisfies every hypothesis of `deep_codazzi_diag_exact` at `m = 1`,
reproducing `E12.bwG_codazzi_diag_exact` identically for all `g, h > 0` with `g ≠ h`. -/
theorem e13_l2_matches_bw_nonvacuity {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (hne : g ≠ h) :
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![g ^ 2, h ^ 2, 0]
    fderiv ℝ (fun z => bwG z 2 0) y (stdE 2) - fderiv ℝ (fun z => bwG z 2 2) y (stdE 0) =
      (g ^ 2 - h ^ 2) / (2 * g ^ 2 * (g ^ 2 + h ^ 2) ^ 2) := by
  intro y
  have hy : isSPD2 y := ⟨pow_pos hg 2, pow_pos hh 2, by
    simp [y]; nlinarith [mul_pos (pow_pos hg 2) (pow_pos hh 2)]⟩
  have hpow_ne : g ^ 2 ≠ h ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt hg) (by decide))
    · exact ne_of_gt (pow_lt_pow_left₀ hgt (le_of_lt hh) (by decide))
  have hK_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℝ, ∀ z : EuclideanSpace ℝ (Fin 3),
      Sᵀ = S → S ^ 2 = sym2Mat z →
      ∀ u v : EuclideanSpace ℝ (Fin 3),
        dotProduct u ((bwK z).mulVec v) = deepSymNTK 1 S (sym2Mat u) (sym2Mat v) := by
    intro S z hS hP u v
    have h1 := (bwK_eq_deepNTK2_balanced S hS z u v (by rwa [sq] at hP)).2
    have h2 := (deepSymNTK_eq_deepNTK2 1 S hS (sym2Mat u) (sym2Mat v)).2
    have hW : (![S, S] : DeepWeights 2 (fun _ => 2) ℝ) = fun _ => S := by
      funext i; fin_cases i <;> rfl
    rw [hW] at h1
    exact h1.symm.trans h2
  have hres := deep_codazzi_diag_exact 1 hg hh hpow_ne
    (e13_diff_bwK y) (e13_diff_bwG hy)
    (Filter.eventually_of_mem (isOpen_isSPD2.mem_nhds hy) fun z hz => bwG_mul_bwK_eq_one hz)
    (bwK_mul_bwG_eq_one hy) hK_eq
  dsimp only at hres
  rw [hres]
  simp [deepT, deepK22, Fin.sum_univ_two]
  ring

end TheoryLab.NNSubRiemannian
