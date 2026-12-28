import Mathlib
import TheoryLab.NNSubRiemannian.A45ApproximationBarronAndYarotsky

/-!
# O54 (`O-18` | NEW Level-2 Frontier: Conjugate Gradient & `A45` Chebyshev Rate, Randomized Kaczmarz & Alternating Projections, Huber / Median / Geometric-Median Breakdown & Blackwell Approachability / Regret Matching)

Opens brand-new Level-2 frontier **`O-18`** (**242nd Lean file**, completing the **Tier-18 quartet
`{M-18, A-18, D-18, O-18}`**!), uniting four pillars of numerical linear algebra, iterative
projection methods, robust statistics, and game-theoretic online learning:

1. **Hestenes–Stiefel Conjugate Gradient, Krylov Optimality & `A45.chebPoly` Sharp Rate
   (`conjugate_gradient_krylov_and_chebyshev`)**:
   - Exact residual orthogonality `⟪r_i, r_j⟫ = 0`, `A`-conjugacy `⟪p_i, A p_j⟫ = 0`, and
     residual-direction orthogonality `⟪r_i, p_j⟫ = 0` for all `j < i` (with safe absorbing
     stop at `r_k = 0`).
   - Exact polynomial representation `r_k = p_{r,k}(A) r₀`, `x_k - x* = p_{r,k}(A) (x₀ - x*)`
     with `deg(p_{r,k}) = k` while `r_k ≠ 0` and `p_{r,k}(0) = 1`.
   - Exact `A`-norm Krylov optimality: `‖x_k - x*‖_A ≤ ‖q(A)(x₀ - x*)‖_A` for every real
     polynomial `q` with `deg(q) ≤ k` and `q(0) = 1`.
   - Exact finite termination in `≤ |distinct eigenvalues of A|` steps (and hence `≤ n` steps).
   - Cross-pillar bridge importing **`A45.chebPoly`**: sharp Chebyshev convergence rate
     `‖x_t - x*‖_A ≤ 2 * ((√κ - 1) / (√κ + 1))^t * ‖x₀ - x*‖_A` for all `t : ℕ` and
     spectrum `λ_i ∈ [lam_min, λ_max]` (`0 < lam_min ≤ λ_max`, `κ = λ_max / lam_min`).

2. **Strohmer–Vershynin Randomized Kaczmarz & Von Neumann Alternating Projections
   (`randomized_kaczmarz_and_alt_proj`)**:
   - Exact Pythagorean Kaczmarz step identity
     `‖kaczStep i x - x*‖₂² = ‖x - x*‖₂² - (⟪A_i, x - x*⟫)² / ‖A_i‖₂²`,
     row-space invariance, and full `T`-step expected linear convergence
     `𝔼[‖x_T - x*‖₂²] ≤ (1 - lam_min / ‖A‖_F²)^T * ‖x₀ - x*‖₂²` (with `0 ≤ 1 - lam_min / ‖A‖_F²`).
   - Von Neumann alternating projections in **ANY real inner product space `E`** with sharp
     Friedrichs-angle contraction `‖(P_N ∘ P_M)^[t] x - P_{M ∩ N} x‖ ≤ c_F^(2t - 1) * ‖x - P_{M ∩ N} x‖`
     for all `t ≥ 1` (and `c_F^(2t)` when starting in `M`).

3. **Huber Loss `C¹` Regularity, Finite-Sample Breakdown (Mean vs. Median) & Geometric Median
   (`huber_median_and_geometric_median_breakdown`)**:
   - Huber loss `huber δ t`: exact `HasDerivAt` everywhere (including knots `±δ`), global
     convexity, `δ`-Lipschitz, `1`-smoothness of `huberGrad δ`, bounded influence `≤ δ`,
     exact quadratic agreement on `[-δ, δ]`, and `huber δ t = 0 ↔ t = 0`.
   - Finite-sample breakdown: sample mean breaks down with **1** corrupted point (`1/n`);
     sample median always exists, stays in `[-R, R]` whenever `< (n + 1)/2` points are corrupted,
     and can be pushed arbitrarily high (`> M`) once `⌊(n + 1)/2⌋` points are corrupted.
   - Geometric median outlier resilience in **ANY real inner product space `E`** (in fact any
     normed space, no smoothness needed): when `2 |G| > n` and `∀ i ∈ G, ‖x_i - c‖ ≤ R`, every
     minimizer `m` of `∑ ‖z - x_i‖` satisfies `‖m - c‖ ≤ (2 |G| / (2 |G| - n)) * R`.

4. **Blackwell Approachability & Hart–Mas-Colell Regret Matching
   (`blackwell_approachability_and_regret_matching`)**:
   - General `D / √T` Blackwell approachability in **ANY real inner product space `E`**:
     both for any closed convex set `S` (given `‖v_t - s‖ ≤ D`) and for any convex cone `S`
     (given `‖v_t‖ ≤ D`), both achieving sharp constant `1` (`dist(m_T, S) ≤ D / √T`).
   - Hart–Mas-Colell Regret Matching over `Fin d` (`d ≥ 1`) with losses in `[0, L]`:
     direct corollary of cone Blackwell approachability on `(-∞, 0]^d`, proving average
     external regret `≤ L * √(d / T)` for all `T ≥ 1` and all actions `i*`.

5. **Concrete Witnesses (`kaczmarz_cg_huber_blackwell_o54_witness`)**:
   - `2 × 2` SPD `diag(1, 4)` (`κ = 4`): exact `x_2 = (1, 1)` and Chebyshev bound `2/3` at `t = 1`
     strictly dominating actual ratio `√(36 / 325)`.
   - `2 × 2` `I₂` Kaczmarz rate `1/2` and `2D` lines at angle `π/3` attaining exact equality
     `‖(P_N ∘ P_M)^[t] (1, 0)‖ = (1/2)^(2t - 1)`.
   - `huber 1` knot derivative `1` at `t = 1`, `n = 3` mean vs median breakdown (`1` vs `2`
     corrupted points), and `n = 3, |G| = 2, R = 1` geometric median radius `≤ 4`.
   - `d = 2, L = 1, T = 100` Regret Matching bound `√2 / 10`.
-/

namespace TheoryLab.NNSubRiemannian.O54

open scoped BigOperators RealInnerProductSpace Matrix
open Polynomial

/-! ## Section 1: Conjugate Gradient, Krylov Optimality & `A45.chebPoly` Rate -/

/-- The `A`-inner product `⟨u, A v⟩`. -/
def aInner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) : ℝ :=
  dotProduct u (A.mulVec v)

/-- The `A`-norm squared `⟨u, A u⟩`. -/
def aNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  dotProduct u (A.mulVec u)

/-- Full state of Hestenes–Stiefel Conjugate Gradient including exact Krylov polynomials. -/
structure CGState (n : ℕ) where
  x : Fin n → ℝ
  r : Fin n → ℝ
  p : Fin n → ℝ
  pr : Polynomial ℝ
  pp : Polynomial ℝ

/-- One step of Hestenes–Stiefel Conjugate Gradient with an absorbing stop at `r = 0`. -/
noncomputable def cgStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : CGState n) : CGState n :=
  if s.r = 0 then s
  else
    let α := dotProduct s.r s.r / aInner A s.p s.p
    let x' := s.x + α • s.p
    let r' := s.r - α • A.mulVec s.p
    let pr' := s.pr - Polynomial.C α * Polynomial.X * s.pp
    let β := dotProduct r' r' / dotProduct s.r s.r
    let p' := if r' = 0 then 0 else r' + β • s.p
    let pp' := if r' = 0 then 0 else pr' + Polynomial.C β * s.pp
    ⟨x', r', p', pr', pp'⟩

/-- `k`-th iterate of Hestenes–Stiefel Conjugate Gradient starting from `(x₀, r₀, r₀)`. -/
noncomputable def cgIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : Fin n → ℝ) :
    ℕ → CGState n
  | 0 => let r₀ := b - A.mulVec x₀; ⟨x₀, r₀, r₀, 1, 1⟩
  | k + 1 => cgStep A (cgIter A b x₀ k)

private lemma dotProduct_mulVec_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (u v : Fin n → ℝ) :
    dotProduct (A.mulVec u) v = dotProduct u (A.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congrFun (congrFun hAsym.eq i) j
  simp only [Matrix.transpose_apply] at hij
  rw [hij]; ring

private lemma aInner_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (u v : Fin n → ℝ) :
    aInner A u v = aInner A v u := by
  unfold aInner
  rw [dotProduct_comm, dotProduct_mulVec_symm hAsym]

private lemma dotProduct_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hnn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnn ?_
  intro heq
  apply hv
  ext i
  have hsum : ∑ j : Fin n, v j * v j = 0 := heq.symm
  have hterm : v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hterm

private lemma aNormSq_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hApd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < aNormSq A v) (v : Fin n → ℝ) :
    0 ≤ aNormSq A v := by
  by_cases hv : v = 0
  · subst hv; simp [aNormSq]
  · exact (hApd v hv).le

private lemma aeval_mulVec_eq_mulVec_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Polynomial ℝ) (v : Fin n → ℝ) :
    (Polynomial.aeval A p).mulVec (A.mulVec v) =
      (Polynomial.aeval A (Polynomial.X * p)).mulVec v := by
  have hcomm : Polynomial.aeval A p * A = A * Polynomial.aeval A p := by
    calc Polynomial.aeval A p * A
        = Polynomial.aeval A p * Polynomial.aeval A Polynomial.X := by rw [Polynomial.aeval_X]
      _ = Polynomial.aeval A (p * Polynomial.X) := (map_mul _ _ _).symm
      _ = Polynomial.aeval A (Polynomial.X * p) := by rw [mul_comm p Polynomial.X]
      _ = Polynomial.aeval A Polynomial.X * Polynomial.aeval A p := map_mul _ _ _
      _ = A * Polynomial.aeval A p := by rw [Polynomial.aeval_X]
  rw [map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]

private lemma aeval_mulVec_X_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Polynomial ℝ) (v : Fin n → ℝ) :
    A.mulVec ((Polynomial.aeval A p).mulVec v) =
      (Polynomial.aeval A (Polynomial.X * p)).mulVec v := by
  rw [map_mul, Polynomial.aeval_X, Matrix.mulVec_mulVec]

private lemma aeval_mulVec_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p q : Polynomial ℝ) (v : Fin n → ℝ) :
    (Polynomial.aeval A (p - q)).mulVec v =
      (Polynomial.aeval A p).mulVec v - (Polynomial.aeval A q).mulVec v := by
  rw [map_sub, Matrix.sub_mulVec]

private lemma aeval_mulVec_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p q : Polynomial ℝ) (v : Fin n → ℝ) :
    (Polynomial.aeval A (p + q)).mulVec v =
      (Polynomial.aeval A p).mulVec v + (Polynomial.aeval A q).mulVec v := by
  rw [map_add, Matrix.add_mulVec]

private lemma aeval_mulVec_C_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (p : Polynomial ℝ) (v : Fin n → ℝ) :
    (Polynomial.aeval A (Polynomial.C c * p)).mulVec v =
      c • (Polynomial.aeval A p).mulVec v := by
  rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.smul_mulVec]

private lemma aeval_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (p : Polynomial ℝ) :
    (Polynomial.aeval A p).IsSymm := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    refine Matrix.IsSymm.smul ?_ c
    induction k with
    | zero => simpa using Matrix.isSymm_one
    | succ k ih =>
      unfold Matrix.IsSymm
      rw [pow_succ', Matrix.transpose_mul, hAsym.eq, ih.eq]
      exact (Commute.pow_self A k).eq

private lemma aeval_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hAh : A.IsHermitian)
    (p : Polynomial ℝ) :
    Polynomial.aeval A p =
      hAh.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => p.eval (hAh.eigenvalues i)) *
        hAh.eigenvectorUnitary.valᵀ := by
  set U : Matrix (Fin n) (Fin n) ℝ := hAh.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hAh.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.prop
  have hU2 : U * Uᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff.mp hAh.eigenvectorUnitary.prop
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    have hs := hAh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    change A = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ at hs
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hs
  have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, mul_one, hU2]
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
          = U * (Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ k) * Matrix.diagonal lam) * Uᵀ := by
            rw [hU1, mul_one]
        _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * Uᵀ := by
            rw [Matrix.diagonal_mul_diagonal]
            simp only [pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have hdiag : Matrix.diagonal (fun i => (p + q).eval (lam i)) =
        Matrix.diagonal (fun i => p.eval (lam i)) + Matrix.diagonal (fun i => q.eval (lam i)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow]
    have hdiag : Matrix.diagonal (fun i => (monomial k c).eval (lam i)) =
        c • Matrix.diagonal (fun i => lam i ^ k) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Polynomial.eval_monomial]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- Core induction invariant bundle for Hestenes–Stiefel CG. -/
private structure CGInv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ xstar : Fin n → ℝ)
    (k : ℕ) : Prop where
  res_eq : ∀ i ≤ k, (cgIter A b x₀ i).r = b - A.mulVec (cgIter A b x₀ i).x
  poly_deg : ∀ i ≤ k, (cgIter A b x₀ i).pr.eval 0 = 1 ∧
    (cgIter A b x₀ i).pr.natDegree ≤ i ∧ (cgIter A b x₀ i).pp.natDegree ≤ i
  pr_exact : ∀ i ≤ k, (cgIter A b x₀ i).r ≠ 0 →
    (cgIter A b x₀ i).pr.natDegree = i ∧ (cgIter A b x₀ i).pr.coeff i ≠ 0 ∧
    (cgIter A b x₀ i).pp.natDegree = i ∧ (cgIter A b x₀ i).pp.coeff i ≠ 0
  r_poly : ∀ i ≤ k, (cgIter A b x₀ i).r =
    (Polynomial.aeval A (cgIter A b x₀ i).pr).mulVec (b - A.mulVec x₀)
  p_poly : ∀ i ≤ k, (cgIter A b x₀ i).p =
    (Polynomial.aeval A (cgIter A b x₀ i).pp).mulVec (b - A.mulVec x₀)
  e_poly : ∀ i ≤ k, (cgIter A b x₀ i).x - xstar =
    (Polynomial.aeval A (cgIter A b x₀ i).pr).mulVec (x₀ - xstar)
  stop_step : ∀ i < k, (cgIter A b x₀ i).r = 0 →
    cgIter A b x₀ (i + 1) = cgIter A b x₀ i
  res_zero_p_zero : ∀ i ≤ k, (cgIter A b x₀ i).r = 0 → (cgIter A b x₀ i).p = 0
  mono_nz : ∀ j i, j ≤ i → i ≤ k → (cgIter A b x₀ i).r ≠ 0 → (cgIter A b x₀ j).r ≠ 0
  rp_self : ∀ i ≤ k,
    dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ i).p =
      dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ i).r
  orth_rr : ∀ j i, j < i → i ≤ k →
    dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).r = 0
  orth_rp : ∀ j i, j < i → i ≤ k →
    dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).p = 0
  conj_pp : ∀ j i, j < i → i ≤ k →
    aInner A (cgIter A b x₀ i).p (cgIter A b x₀ j).p = 0

private lemma cg_invariants {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsym : A.IsSymm) (hApd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < aNormSq A v)
    (b x₀ xstar : Fin n → ℝ) (hxstar : A.mulVec xstar = b) (k : ℕ) :
    CGInv A b x₀ xstar k := by
  set r₀ := b - A.mulVec x₀
  have hr₀_eq : r₀ = -A.mulVec (x₀ - xstar) := by
    simp only [r₀, Matrix.mulVec_sub, hxstar]; abel
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := (by omega); rfl
    · intro i hi; obtain rfl : i = 0 := (by omega); simp [cgIter]
    · intro i hi _; obtain rfl : i = 0 := (by omega); simp [cgIter]
    · intro i hi; obtain rfl : i = 0 := (by omega); simp [cgIter, r₀]
    · intro i hi; obtain rfl : i = 0 := (by omega); simp [cgIter, r₀]
    · intro i hi; obtain rfl : i = 0 := (by omega); simp [cgIter]
    · intro i hi; omega
    · intro i hi hr; obtain rfl : i = 0 := (by omega); exact hr
    · intro j i hji hi hr; obtain rfl : i = 0 := (by omega); obtain rfl : j = 0 := (by omega); exact hr
    · intro i hi; obtain rfl : i = 0 := (by omega); rfl
    · intro j i hji hi; omega
    · intro j i hji hi; omega
    · intro j i hji hi; omega
  | succ k ih =>
    set s := cgIter A b x₀ k
    have hstop : s.r = 0 → cgIter A b x₀ (k + 1) = s := fun h0 => by
      simp [cgIter, cgStep, s, h0]
    have hmono : ∀ j i, j ≤ i → i ≤ k + 1 → (cgIter A b x₀ i).r ≠ 0 →
        (cgIter A b x₀ j).r ≠ 0 := by
      intro j i hji hi hri
      by_cases hik : i ≤ k
      · exact ih.mono_nz j i hji hik hri
      · obtain rfl : i = k + 1 := by omega
        by_cases hjk : j = k + 1
        · subst hjk; exact hri
        · have hsk : s.r ≠ 0 := fun h0 => hri (by rw [hstop h0]; exact h0)
          exact ih.mono_nz j k (by omega) le_rfl hsk
    by_cases hsr : s.r = 0
    · have hnext : cgIter A b x₀ (k + 1) = s := hstop hsr
      have hpk0 : s.p = 0 := ih.res_zero_p_zero k le_rfl hsr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmono, ?_, ?_, ?_, ?_⟩
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.res_eq i hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact ih.res_eq k le_rfl
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.poly_deg i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]
          have h := ih.poly_deg k le_rfl
          exact ⟨h.1, h.2.1.trans (Nat.le_succ k), h.2.2.trans (Nat.le_succ k)⟩
      · intro i hi hri; by_cases hik : i ≤ k
        · exact ih.pr_exact i hik hri
        · obtain rfl : i = k + 1 := (by omega); exfalso; rw [hnext] at hri; exact hri hsr
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.r_poly i hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact ih.r_poly k le_rfl
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.p_poly i hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact ih.p_poly k le_rfl
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.e_poly i hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact ih.e_poly k le_rfl
      · intro i hi h0; by_cases hik : i < k
        · exact ih.stop_step i hik h0
        · obtain rfl : i = k := (by omega); exact hnext
      · intro i hi h0; by_cases hik : i ≤ k
        · exact ih.res_zero_p_zero i hik h0
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact hpk0
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.rp_self i hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext]; exact ih.rp_self k le_rfl
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.orth_rr j i hji hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext, hsr, zero_dotProduct]
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.orth_rp j i hji hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext, hsr, zero_dotProduct]
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.conj_pp j i hji hik
        · obtain rfl : i = k + 1 := (by omega); rw [hnext, hpk0]; simp [aInner]
    · -- Non-zero residual step: `s.r ≠ 0`
      have hrr_pos : 0 < dotProduct s.r s.r := dotProduct_self_pos hsr
      have hsp_ne : s.p ≠ 0 := fun h0 => by
        have := ih.rp_self k le_rfl
        rw [h0, dotProduct_zero] at this
        linarith
      have hpAp_pos : 0 < aInner A s.p s.p := hApd s.p hsp_ne
      set α := dotProduct s.r s.r / aInner A s.p s.p with hα_def
      have hα_pos : 0 < α := div_pos hrr_pos hpAp_pos
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      set x' := s.x + α • s.p
      set r' := s.r - α • A.mulVec s.p
      set pr' := s.pr - Polynomial.C α * Polynomial.X * s.pp
      set β := dotProduct r' r' / dotProduct s.r s.r with hβ_def
      set p' := if r' = 0 then (0 : Fin n → ℝ) else r' + β • s.p
      set pp' := if r' = 0 then (0 : Polynomial ℝ) else pr' + Polynomial.C β * s.pp
      have hnext : cgIter A b x₀ (k + 1) = ⟨x', r', p', pr', pp'⟩ := by
        simp [cgIter, cgStep, s, hsr, α, x', r', pr', β, p', pp', aInner]
      have hpr'_deg : pr'.natDegree = k + 1 ∧ pr'.coeff (k + 1) ≠ 0 := by
        obtain ⟨hpr_d, hpr_c, hpp_d, hpp_c⟩ := ih.pr_exact k le_rfl hsr
        change s.pr.natDegree = k at hpr_d
        change s.pr.coeff k ≠ 0 at hpr_c
        change s.pp.natDegree = k at hpp_d
        change s.pp.coeff k ≠ 0 at hpp_c
        have hterm_c : (Polynomial.C α * Polynomial.X * s.pp).coeff (k + 1) = α * s.pp.coeff k := by
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
        have hterm_ne : (Polynomial.C α * Polynomial.X * s.pp).coeff (k + 1) ≠ 0 := by
          rw [hterm_c]; exact mul_ne_zero hα_ne hpp_c
        have hpr_c' : s.pr.coeff (k + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hcoeff_ne : pr'.coeff (k + 1) ≠ 0 := by
          simp only [pr', Polynomial.coeff_sub, hpr_c', zero_sub, neg_ne_zero]; exact hterm_ne
        have hle : pr'.natDegree ≤ k + 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) ?_)
          calc (Polynomial.C α * Polynomial.X * s.pp).natDegree
              ≤ (Polynomial.C α * Polynomial.X).natDegree + s.pp.natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ (Polynomial.C α).natDegree + Polynomial.X.natDegree + k := by
                have := Polynomial.natDegree_mul_le (p := Polynomial.C α) (q := Polynomial.X)
                omega
            _ ≤ 0 + 1 + k := by
                have h1 := Polynomial.natDegree_C α
                have h2 := Polynomial.natDegree_X_le (R := ℝ)
                omega
            _ = k + 1 := by omega
        exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne), hcoeff_ne⟩
      have horth_rp_k : dotProduct r' s.p = 0 := by
        simp only [r', sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [ih.rp_self k le_rfl, dotProduct_mulVec_symm hAsym s.p s.p]
        change dotProduct s.r s.r - α * aInner A s.p s.p = 0
        rw [hα_def, div_mul_cancel₀ _ (ne_of_gt hpAp_pos), sub_self]
      have horth_rp_lt : ∀ j < k, dotProduct r' (cgIter A b x₀ j).p = 0 := by
        intro j hj
        simp only [r', sub_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [ih.orth_rp j k hj le_rfl, dotProduct_mulVec_symm hAsym s.p (cgIter A b x₀ j).p]
        change 0 - α * aInner A s.p (cgIter A b x₀ j).p = 0
        rw [ih.conj_pp j k hj le_rfl, mul_zero, sub_zero]
      have horth_rp_all : ∀ j ≤ k, dotProduct r' (cgIter A b x₀ j).p = 0 := fun j hj => by
        by_cases hjk : j < k
        · exact horth_rp_lt j hjk
        · obtain rfl : j = k := (by omega); exact horth_rp_k
      have horth_rr_all : ∀ j ≤ k, dotProduct r' (cgIter A b x₀ j).r = 0 := by
        intro j hj
        cases j with
        | zero =>
          have h0 : (cgIter A b x₀ 0).r = (cgIter A b x₀ 0).p := rfl
          rw [h0]; exact horth_rp_all 0 (Nat.zero_le k)
        | succ j =>
          have hj_nz : (cgIter A b x₀ j).r ≠ 0 :=
            ih.mono_nz j k (by omega) le_rfl hsr
          have hj1_nz : (cgIter A b x₀ (j + 1)).r ≠ 0 :=
            ih.mono_nz (j + 1) k (by omega) le_rfl hsr
          have hstep : cgIter A b x₀ (j + 1) = cgStep A (cgIter A b x₀ j) := rfl
          have hp_rel : (cgIter A b x₀ (j + 1)).p =
              (cgIter A b x₀ (j + 1)).r +
                (dotProduct (cgIter A b x₀ (j + 1)).r (cgIter A b x₀ (j + 1)).r /
                  dotProduct (cgIter A b x₀ j).r (cgIter A b x₀ j).r) •
                (cgIter A b x₀ j).p := by
            rw [hstep] at hj1_nz ⊢
            unfold cgStep at hj1_nz ⊢
            simp only [hj_nz, ↓reduceIte] at hj1_nz ⊢
            simp only [hj1_nz, ↓reduceIte]
          have h1 := horth_rp_all (j + 1) hj
          have h2 := horth_rp_all j (by omega)
          rw [hp_rel, dotProduct_add, dotProduct_smul, smul_eq_mul, h2, mul_zero, add_zero] at h1
          exact h1
      have hAp_rel : ∀ j < k,
          let αj := dotProduct (cgIter A b x₀ j).r (cgIter A b x₀ j).r /
            aInner A (cgIter A b x₀ j).p (cgIter A b x₀ j).p
          A.mulVec (cgIter A b x₀ j).p =
            αj⁻¹ • ((cgIter A b x₀ j).r - (cgIter A b x₀ (j + 1)).r) := by
        intro j hj
        have hj_nz : (cgIter A b x₀ j).r ≠ 0 := ih.mono_nz j k hj.le le_rfl hsr
        have hj_p_ne : (cgIter A b x₀ j).p ≠ 0 := fun h0 => by
          have := ih.rp_self j hj.le; rw [h0, dotProduct_zero] at this
          linarith [dotProduct_self_pos hj_nz]
        have hαj_ne : dotProduct (cgIter A b x₀ j).r (cgIter A b x₀ j).r /
            aInner A (cgIter A b x₀ j).p (cgIter A b x₀ j).p ≠ 0 :=
          ne_of_gt (div_pos (dotProduct_self_pos hj_nz) (hApd _ hj_p_ne))
        have hr_step : (cgIter A b x₀ (j + 1)).r =
            (cgIter A b x₀ j).r -
              (dotProduct (cgIter A b x₀ j).r (cgIter A b x₀ j).r /
                aInner A (cgIter A b x₀ j).p (cgIter A b x₀ j).p) •
              A.mulVec (cgIter A b x₀ j).p := by
          change (cgStep A (cgIter A b x₀ j)).r = _
          simp [cgStep, hj_nz]
        dsimp only; rw [hr_step, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hαj_ne, one_smul]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmono, ?_, ?_, ?_, ?_⟩
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.res_eq i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [x', r']
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, ih.res_eq k le_rfl]
          abel
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.poly_deg i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [pr', pp']
          refine ⟨?_, hpr'_deg.1.le, ?_⟩
          · simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, sub_zero]; exact (ih.poly_deg k le_rfl).1
          · by_cases hr0 : r' = 0
            · simp [hr0]
            · simp only [hr0, ↓reduceIte]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le hpr'_deg.1.le ?_)
              calc (Polynomial.C β * s.pp).natDegree
                  ≤ (Polynomial.C β).natDegree + s.pp.natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + k := by
                    have h1 := Polynomial.natDegree_C β
                    have h2 : s.pp.natDegree ≤ k := (ih.poly_deg k le_rfl).2.2
                    omega
                _ ≤ k + 1 := by omega
      · intro i hi hri; by_cases hik : i ≤ k
        · exact ih.pr_exact i hik hri
        · obtain rfl : i = k + 1 := by omega
          rw [hnext] at hri ⊢
          have hr'ne : r' ≠ 0 := hri
          refine ⟨hpr'_deg.1, hpr'_deg.2, ?_⟩
          dsimp only [pp']
          simp only [hr'ne, ↓reduceIte]
          have hβpp_d : (Polynomial.C β * s.pp).natDegree ≤ k := by
            calc (Polynomial.C β * s.pp).natDegree
                ≤ (Polynomial.C β).natDegree + s.pp.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + k := by
                  have h1 := Polynomial.natDegree_C β
                  have h2 : s.pp.natDegree ≤ k := (ih.poly_deg k le_rfl).2.2
                  omega
              _ = k := zero_add k
          have hβpp_c : (Polynomial.C β * s.pp).coeff (k + 1) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have hcoeff_ne : (pr' + Polynomial.C β * s.pp).coeff (k + 1) ≠ 0 := by
            rw [Polynomial.coeff_add, hβpp_c, add_zero]; exact hpr'_deg.2
          have hle : (pr' + Polynomial.C β * s.pp).natDegree ≤ k + 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le hpr'_deg.1.le (by omega))
          exact ⟨le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hcoeff_ne), hcoeff_ne⟩
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.r_poly i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [r', pr']
          rw [aeval_mulVec_sub, mul_assoc (Polynomial.C α), aeval_mulVec_C_mul, ← aeval_mulVec_X_mul,
            ← ih.r_poly k le_rfl, ← ih.p_poly k le_rfl]
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.p_poly i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [p', pp']
          by_cases hr0 : r' = 0
          · simp [hr0]
          · simp only [hr0, ↓reduceIte]
            rw [aeval_mulVec_add, aeval_mulVec_C_mul, ← ih.p_poly k le_rfl]
            congr 1
            dsimp only [r', pr']
            rw [aeval_mulVec_sub, mul_assoc (Polynomial.C α), aeval_mulVec_C_mul, ← aeval_mulVec_X_mul,
              ← ih.r_poly k le_rfl, ← ih.p_poly k le_rfl]
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.e_poly i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [x', pr']
          have hr₀_eq' : -A.mulVec (x₀ - xstar) = b - A.mulVec x₀ := hr₀_eq.symm
          have hterm : (Polynomial.aeval A (Polynomial.X * s.pp)).mulVec (x₀ - xstar) =
              -((Polynomial.aeval A s.pp).mulVec (b - A.mulVec x₀)) := by
            rw [← aeval_mulVec_eq_mulVec_aeval, show A.mulVec (x₀ - xstar) = -(b - A.mulVec x₀) by rw [← hr₀_eq', neg_neg], Matrix.mulVec_neg]
          rw [aeval_mulVec_sub, mul_assoc (Polynomial.C α), aeval_mulVec_C_mul, hterm, smul_neg, sub_neg_eq_add, ← ih.p_poly k le_rfl, ← ih.e_poly k le_rfl]
          abel
      · intro i hi h0; by_cases hik : i < k
        · exact ih.stop_step i hik h0
        · obtain rfl : i = k := (by omega); exact absurd h0 hsr
      · intro i hi h0; by_cases hik : i ≤ k
        · exact ih.res_zero_p_zero i hik h0
        · obtain rfl : i = k + 1 := by omega
          rw [hnext] at h0 ⊢; dsimp only at h0 ⊢; simp [p', h0]
      · intro i hi; by_cases hik : i ≤ k
        · exact ih.rp_self i hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [p']
          by_cases hr0 : r' = 0
          · simp [hr0]
          · simp only [hr0, ↓reduceIte, dotProduct_add, dotProduct_smul, smul_eq_mul,
              horth_rp_k, mul_zero, add_zero]
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.orth_rr j i hji hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; exact horth_rr_all j (by omega)
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.orth_rp j i hji hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; exact horth_rp_all j (by omega)
      · intro j i hji hi; by_cases hik : i ≤ k
        · exact ih.conj_pp j i hji hik
        · obtain rfl : i = k + 1 := by omega
          rw [hnext]; dsimp only [p']
          by_cases hr0 : r' = 0
          · simp [hr0, aInner]
          · simp only [hr0, ↓reduceIte]
            by_cases hjk : j < k
            · unfold aInner
              rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
              have hpp0 : dotProduct s.p (A.mulVec (cgIter A b x₀ j).p) = 0 :=
                ih.conj_pp j k hjk le_rfl
              rw [hpp0, mul_zero, add_zero, hAp_rel j hjk, dotProduct_smul, smul_eq_mul,
                dotProduct_sub, horth_rr_all j (by omega), horth_rr_all (j + 1) (by omega),
                sub_self, mul_zero]
            · have hjk_eq : j = k := by omega
              rw [hjk_eq]
              unfold aInner
              rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
              have hα_rel : A.mulVec s.p = α⁻¹ • (s.r - r') := by
                change A.mulVec s.p = α⁻¹ • (s.r - (s.r - α • A.mulVec s.p))
                rw [sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
              rw [hα_rel, dotProduct_smul, smul_eq_mul, dotProduct_sub,
                horth_rr_all k le_rfl, zero_sub, mul_neg]
              rw [← hα_rel, hβ_def]
              have htmp : dotProduct s.p (A.mulVec s.p) = aInner A s.p s.p := rfl
              rw [htmp, hα_def]
              field_simp [ne_of_gt hrr_pos, ne_of_gt hpAp_pos]
              ring

private lemma chebPoly_eval_cos (n : ℕ) (θ : ℝ) :
    (A45.chebPoly n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A45.chebPoly]
    | 1 => simp [A45.chebPoly]
    | k + 2 =>
      simp only [A45.chebPoly, eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have h1 : ((k + 2 : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : ((k : ℕ) : ℝ) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring

private lemma chebPoly_eval_cosh_param (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (A45.chebPoly n).eval ((c + c⁻¹) / 2) = (c ^ n + (c⁻¹) ^ n) / 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A45.chebPoly]
    | 1 => simp [A45.chebPoly]
    | k + 2 =>
      simp only [A45.chebPoly, eval_sub, eval_mul, eval_ofNat, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hc1 : c ^ (k + 1) * c = c ^ (k + 2) := (pow_succ c (k + 1)).symm
      have hc2 : (c⁻¹) ^ (k + 1) * c⁻¹ = (c⁻¹) ^ (k + 2) := (pow_succ c⁻¹ (k + 1)).symm
      have hc3 : c ^ (k + 1) * c⁻¹ = c ^ k := by rw [pow_succ, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      have hc4 : (c⁻¹) ^ (k + 1) * c = (c⁻¹) ^ k := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      linear_combination (hc1 + hc2 + hc3 + hc4) / 2

private lemma chebPoly_natDegree_le (n : ℕ) : (A45.chebPoly n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [A45.chebPoly]
    | 1 => simp [A45.chebPoly]
    | k + 2 =>
      change (2 * X * A45.chebPoly (k + 1) - A45.chebPoly k).natDegree ≤ k + 2
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ((ih k (by omega)).trans (by omega)))
      calc (2 * X * A45.chebPoly (k + 1)).natDegree
          ≤ (2 * X).natDegree + (A45.chebPoly (k + 1)).natDegree := Polynomial.natDegree_mul_le
        _ ≤ ((2 : Polynomial ℝ).natDegree + X.natDegree) + (k + 1) := by
            have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℝ)) (q := X)
            have := ih (k + 1) (by omega)
            omega
        _ ≤ (0 + 1) + (k + 1) := by
            have h2 : (2 : Polynomial ℝ).natDegree = 0 := by
              change ((2 : ℕ) : Polynomial ℝ).natDegree = 0
              exact Polynomial.natDegree_natCast 2
            have hX := Polynomial.natDegree_X_le (R := ℝ)
            omega
        _ = k + 2 := by omega

private lemma poly_expand_in_triangular' {k : ℕ} (P : ℕ → Polynomial ℝ)
    (hdeg : ∀ j < k, (P j).natDegree = j ∧ (P j).coeff j ≠ 0)
    (q : Polynomial ℝ) (hq : q.natDegree < k) :
    ∃ c : Fin k → ℝ, q = ∑ j : Fin k, Polynomial.C (c j) * P j := by
  suffices h : ∀ d : ℕ, d < k → ∀ q : Polynomial ℝ, q.natDegree ≤ d →
      ∃ c : Fin k → ℝ, (∀ j : Fin k, d < j.val → c j = 0) ∧
        q = ∑ j : Fin k, Polynomial.C (c j) * P j by
    obtain ⟨c, _, hc⟩ := h q.natDegree hq q le_rfl
    exact ⟨c, hc⟩
  intro d
  induction d with
  | zero =>
    intro h0 q hqd
    refine ⟨fun j => if j.val = 0 then q.coeff 0 / (P 0).coeff 0 else 0, ?_, ?_⟩
    · intro j hj; have : j.val ≠ 0 := (by omega); simp [this]
    · rw [Finset.sum_eq_single ⟨0, h0⟩]
      · simp only [↓reduceIte]
        have hq_eq : q = Polynomial.C (q.coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (by omega)
        have hP_eq : P 0 = Polynomial.C ((P 0).coeff 0) :=
          Polynomial.eq_C_of_natDegree_eq_zero (hdeg 0 h0).1
        calc q = Polynomial.C (q.coeff 0) := hq_eq
          _ = Polynomial.C (q.coeff 0 / (P 0).coeff 0 * (P 0).coeff 0) := by
              rw [div_mul_cancel₀ _ (hdeg 0 h0).2]
          _ = Polynomial.C (q.coeff 0 / (P 0).coeff 0) * Polynomial.C ((P 0).coeff 0) := Polynomial.C_mul
          _ = Polynomial.C (q.coeff 0 / (P 0).coeff 0) * P 0 := by rw [← hP_eq]
      · intro j _ hj; have : j.val ≠ 0 := fun h => hj (Fin.ext h); simp [this]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  | succ d ih =>
    intro hdk q hqd
    set α := q.coeff (d + 1) / (P (d + 1)).coeff (d + 1)
    set q' := q - Polynomial.C α * P (d + 1)
    have hq'_deg : q'.natDegree ≤ d := by
      have hP_d : (P (d + 1)).natDegree = d + 1 := (hdeg (d + 1) hdk).1
      have hP_c : (P (d + 1)).coeff (d + 1) ≠ 0 := (hdeg (d + 1) hdk).2
      have hle : q'.natDegree ≤ d + 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (max_le hqd ((Polynomial.natDegree_C_mul_le α (P (d + 1))).trans hP_d.le))
      by_contra hgt
      have heq : q'.natDegree = d + 1 := by omega
      have hne0 : q' ≠ 0 := fun hz => by rw [hz, Polynomial.natDegree_zero] at heq; omega
      have hlc : q'.coeff (d + 1) ≠ 0 := by
        rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hne0
      apply hlc
      simp only [q', Polynomial.coeff_sub, Polynomial.coeff_C_mul, α,
        div_mul_cancel₀ _ hP_c, sub_self]
    obtain ⟨c, hcz, hc⟩ := ih (by omega) q' hq'_deg
    refine ⟨fun j => if j.val = d + 1 then α else c j, ?_, ?_⟩
    · intro j hj; have hne : j.val ≠ d + 1 := by omega
      simp only [hne, ↓reduceIte]; exact hcz j (by omega)
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d + 1, hdk⟩ : Fin k))]
      have hrest : ∑ x ∈ Finset.univ.erase (⟨d + 1, hdk⟩ : Fin k),
            Polynomial.C (if x.val = d + 1 then α else c x) * P x =
          ∑ x ∈ Finset.univ.erase (⟨d + 1, hdk⟩ : Fin k),
            Polynomial.C (c x) * P x :=
        Finset.sum_congr rfl fun x hx => by
          have : x.val ≠ d + 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
          simp [this]
      have hval : (⟨d + 1, hdk⟩ : Fin k).val = d + 1 := rfl
      rw [hrest]; dsimp only; rw [if_pos hval]
      have hc0 : c ⟨d + 1, hdk⟩ = 0 := hcz ⟨d + 1, hdk⟩ (by omega)
      have hsum_c : ∑ x ∈ Finset.univ.erase (⟨d + 1, hdk⟩ : Fin k),
            Polynomial.C (c x) * P x = ∑ x : Fin k, Polynomial.C (c x) * P x := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨d + 1, hdk⟩ : Fin k)), hc0,
          Polynomial.C_0, zero_mul, zero_add]
      rw [hsum_c, ← hc]; simp only [q']; ring

/-- **Theorem 1: Hestenes–Stiefel CG Orthogonality, Krylov Optimality, Finite Termination &
`A45.chebPoly` Sharp Chebyshev Rate.** -/
theorem conjugate_gradient_krylov_and_chebyshev {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAsym : A.IsSymm)
    (hApd : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < aNormSq A v)
    (b x₀ xstar : Fin n → ℝ) (hxstar : A.mulVec xstar = b) :
    let hAh : A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hAsym
    -- (1) Exact residual orthogonality and `A`-conjugacy
    (∀ j i, j < i →
      dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).r = 0 ∧
      dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).p = 0 ∧
      aInner A (cgIter A b x₀ i).p (cgIter A b x₀ j).p = 0) ∧
    -- (2) Exact `A`-norm Krylov optimality over all `q` with `deg q ≤ k` and `q(0) = 1`
    (∀ k : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ k → q.eval 0 = 1 →
      aNormSq A ((cgIter A b x₀ k).x - xstar) ≤
        aNormSq A ((Polynomial.aeval A q).mulVec (x₀ - xstar))) ∧
    -- (3) Exact finite termination in `≤ |distinct eigenvalues of A|` steps (and hence `≤ n` steps)
    ((cgIter A b x₀ (Finset.univ.image hAh.eigenvalues).card).x = xstar ∧
      (cgIter A b x₀ n).x = xstar) ∧
    -- (4) Cross-pillar `A45.chebPoly` sharp Chebyshev convergence rate
    (∀ (lam_min lam_max : ℝ), 0 < lam_min → lam_min ≤ lam_max →
      (∀ i : Fin n, hAh.eigenvalues i ∈ Set.Icc lam_min lam_max) →
      ∀ t : ℕ,
        let κ := lam_max / lam_min
        Real.sqrt (aNormSq A ((cgIter A b x₀ t).x - xstar)) ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ t *
            Real.sqrt (aNormSq A (x₀ - xstar))) := by
  intro hAh
  have hinv : ∀ k, CGInv A b x₀ xstar k := cg_invariants hAsym hApd b x₀ xstar hxstar
  -- (1) Orthogonality & A-conjugacy
  have h1 : ∀ j i, j < i →
      dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).r = 0 ∧
      dotProduct (cgIter A b x₀ i).r (cgIter A b x₀ j).p = 0 ∧
      aInner A (cgIter A b x₀ i).p (cgIter A b x₀ j).p = 0 := fun j i hji =>
    ⟨(hinv i).orth_rr j i hji le_rfl,
     (hinv i).orth_rp j i hji le_rfl,
     (hinv i).conj_pp j i hji le_rfl⟩
  -- (2) Krylov optimality
  have h2 : ∀ k : ℕ, ∀ q : Polynomial ℝ, q.natDegree ≤ k → q.eval 0 = 1 →
      aNormSq A ((cgIter A b x₀ k).x - xstar) ≤
        aNormSq A ((Polynomial.aeval A q).mulVec (x₀ - xstar)) := by
    intro k q hq_deg hq0
    set e₀ := x₀ - xstar
    set r₀ := b - A.mulVec x₀
    have hek_eq := (hinv k).e_poly k le_rfl
    by_cases hrk : (cgIter A b x₀ k).r = 0
    · have hAek : A.mulVec ((cgIter A b x₀ k).x - xstar) = 0 := by
        have hres := (hinv k).res_eq k le_rfl
        rw [hrk] at hres
        rw [Matrix.mulVec_sub, hxstar]
        have : b - A.mulVec (cgIter A b x₀ k).x = 0 := hres.symm
        exact sub_eq_zero.mpr (sub_eq_zero.mp this).symm
      have hzero : aNormSq A ((cgIter A b x₀ k).x - xstar) = 0 := by
        simp [aNormSq, hAek]
      rw [hzero]; exact aNormSq_nonneg hApd _
    · cases k with
      | zero =>
        have hq_eq : q = 1 := by
          have := Polynomial.eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
          have hc0 : q.coeff 0 = 1 := by simpa [Polynomial.eval_C] using (congrArg (Polynomial.eval 0) this).symm.trans hq0
          rw [this, hc0, Polynomial.C_1]
        rw [hq_eq, map_one, Matrix.one_mulVec]; rfl
      | succ m =>
        set pk := (cgIter A b x₀ (m + 1)).pr
        have hpk_eval : pk.eval 0 = 1 := ((hinv (m + 1)).poly_deg (m + 1) le_rfl).1
        have hpk_deg : pk.natDegree ≤ m + 1 := ((hinv (m + 1)).poly_deg (m + 1) le_rfl).2.1
        set diff := q - pk
        have hdiff0 : diff.coeff 0 = 0 := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp [diff, hq0, hpk_eval]
        obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.mpr hdiff0
        have hs_deg : s.natDegree < m + 1 := by
          by_cases hs0 : s = 0
          · subst hs0; simp
          · have hdiff_ne : diff ≠ 0 := by
              rw [hs]; exact mul_ne_zero Polynomial.X_ne_zero hs0
            have hdiff_deg : diff.natDegree ≤ m + 1 :=
              (Polynomial.natDegree_sub_le _ _).trans (max_le hq_deg hpk_deg)
            rw [hs, Polynomial.natDegree_X_mul hs0] at hdiff_deg
            omega
        obtain ⟨c, hc⟩ := poly_expand_in_triangular' (fun j => (cgIter A b x₀ j).pr)
          (fun j hj => by
            have hrj := (hinv (m + 1)).mono_nz j (m + 1) hj.le le_rfl hrk
            have hp := (hinv (m + 1)).pr_exact j hj.le hrj
            exact ⟨hp.1, hp.2.1⟩) s hs_deg
        have hdiff_vec : (Polynomial.aeval A q).mulVec e₀ -
            ((cgIter A b x₀ (m + 1)).x - xstar) =
            -(Polynomial.aeval A s).mulVec r₀ := by
          rw [hek_eq, ← aeval_mulVec_sub]
          change (Polynomial.aeval A diff).mulVec e₀ = _
          rw [hs, ← aeval_mulVec_eq_mulVec_aeval]
          have hr₀_eq : r₀ = -A.mulVec e₀ := by
            simp only [r₀, e₀, Matrix.mulVec_sub, hxstar]; abel
          rw [hr₀_eq, Matrix.mulVec_neg, neg_neg]
        have horth_sr : dotProduct (cgIter A b x₀ (m + 1)).r
            ((Polynomial.aeval A s).mulVec r₀) = 0 := by
          rw [hc, map_sum, Matrix.sum_mulVec, dotProduct_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [aeval_mulVec_C_mul, ← (hinv (m + 1)).r_poly j.val j.isLt.le,
            dotProduct_smul, smul_eq_mul, (hinv (m + 1)).orth_rr j.val (m + 1) j.isLt le_rfl,
            mul_zero]
        have hAek : A.mulVec ((cgIter A b x₀ (m + 1)).x - xstar) =
            -(cgIter A b x₀ (m + 1)).r := by
          rw [(hinv (m + 1)).res_eq (m + 1) le_rfl, Matrix.mulVec_sub, hxstar]; abel
        set ek := (cgIter A b x₀ (m + 1)).x - xstar
        set w := -(Polynomial.aeval A s).mulVec r₀
        have hq_eq_add : (Polynomial.aeval A q).mulVec e₀ = ek + w := by
          have := hdiff_vec; dsimp only [ek, w] at this ⊢; exact eq_add_of_sub_eq' this
        have hcross : aInner A ek w = 0 := by
          rw [aInner_symm hAsym, aInner, hAek, dotProduct_neg, neg_dotProduct, neg_neg,
            dotProduct_comm, horth_sr]
        have hpyth : aNormSq A (ek + w) = aNormSq A ek + aNormSq A w := by
          unfold aNormSq
          rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
          have h1c : dotProduct ek (A.mulVec w) = 0 := hcross
          have h2c : dotProduct w (A.mulVec ek) = 0 := by
            rw [← aInner, aInner_symm hAsym]; exact hcross
          linarith
        rw [hq_eq_add, hpyth]
        linarith [aNormSq_nonneg hApd w]
  -- Spectral positive eigenvalues
  set U : Matrix (Fin n) (Fin n) ℝ := hAh.eigenvectorUnitary.val
  set lam : Fin n → ℝ := hAh.eigenvalues
  have hU1 : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.mem_unitaryGroup_iff'.mp hAh.eigenvectorUnitary.prop
  have hlam_pos : ∀ i : Fin n, 0 < lam i := by
    intro i
    let vi : Fin n → ℝ := U.mulVec (Pi.single i 1)
    have hvi_ne : vi ≠ 0 := by
      intro h0
      have : (Uᵀ * U).mulVec (Pi.single i 1) = 0 := by
        rw [← Matrix.mulVec_mulVec]; change Uᵀ.mulVec vi = 0; rw [h0, Matrix.mulVec_zero]
      rw [hU1, Matrix.one_mulVec] at this
      have := congrFun this i; simp at this
    have hdot_Ut : ∀ x y : Fin n → ℝ, dotProduct (U.mulVec x) y = dotProduct x (Uᵀ.mulVec y) := by
      intro x y
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hquad : aNormSq A vi = lam i := by
      have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
        simpa [Polynomial.aeval_X] using aeval_spectral hAh Polynomial.X
      have hstep : A * U = U * Matrix.diagonal lam := by
        rw [hspec, Matrix.mul_assoc, Matrix.mul_assoc, hU1, mul_one]
      have hAv : A.mulVec vi = U.mulVec ((Matrix.diagonal lam).mulVec (Pi.single i 1)) := by
        change A.mulVec (U.mulVec (Pi.single i 1)) = _
        rw [Matrix.mulVec_mulVec, hstep, ← Matrix.mulVec_mulVec]
      unfold aNormSq
      calc dotProduct vi (A.mulVec vi)
          = dotProduct (U.mulVec (Pi.single i 1))
              (U.mulVec ((Matrix.diagonal lam).mulVec (Pi.single i 1))) := by rw [hAv]
        _ = dotProduct (Pi.single i 1)
              (Uᵀ.mulVec (U.mulVec ((Matrix.diagonal lam).mulVec (Pi.single i 1)))) := hdot_Ut _ _
        _ = dotProduct (Pi.single i 1)
              ((Uᵀ * U).mulVec ((Matrix.diagonal lam).mulVec (Pi.single i 1))) := by
            rw [Matrix.mulVec_mulVec]
        _ = dotProduct (Pi.single i 1) ((Matrix.diagonal lam).mulVec (Pi.single i 1)) := by
            rw [hU1, Matrix.one_mulVec]
        _ = lam i := by simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
    rw [← hquad]; exact hApd vi hvi_ne
  -- Helper: spectral formula for `aNormSq A ((aeval A q) *ᵥ v)`
  have hspec_norm : ∀ (q : Polynomial ℝ) (v : Fin n → ℝ),
      aNormSq A ((Polynomial.aeval A q).mulVec v) =
        ∑ i : Fin n, lam i * (q.eval (lam i)) ^ 2 * (Uᵀ.mulVec v i) ^ 2 := by
    intro q v
    have hdot_Ut : ∀ x y : Fin n → ℝ, dotProduct (U.mulVec x) y = dotProduct x (Uᵀ.mulVec y) := by
      intro x y
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hdot_Ut' : ∀ x y : Fin n → ℝ, dotProduct x (U.mulVec y) = dotProduct (Uᵀ.mulVec x) y := by
      intro x y; rw [dotProduct_comm, hdot_Ut, dotProduct_comm]
    have hA : A = U * Matrix.diagonal lam * Uᵀ := by
      simpa [Polynomial.aeval_X] using aeval_spectral hAh Polynomial.X
    have hq : Polynomial.aeval A q =
        U * Matrix.diagonal (fun i => q.eval (lam i)) * Uᵀ := aeval_spectral hAh q
    set M := Polynomial.aeval A q
    have hmat : M * A * M = U * Matrix.diagonal (fun i => lam i * (q.eval (lam i)) ^ 2) * Uᵀ := by
      have h1m : M * A = U * Matrix.diagonal (fun i => q.eval (lam i) * lam i) * Uᵀ := by
        rw [hq, hA]
        calc (U * Matrix.diagonal (fun i => q.eval (lam i)) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
            = U * (Matrix.diagonal (fun i => q.eval (lam i)) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
              simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => q.eval (lam i) * lam i) * Uᵀ := by
              rw [hU1, mul_one, Matrix.diagonal_mul_diagonal]
      rw [h1m, hq]
      calc (U * Matrix.diagonal (fun i => q.eval (lam i) * lam i) * Uᵀ) *
              (U * Matrix.diagonal (fun i => q.eval (lam i)) * Uᵀ)
          = U * (Matrix.diagonal (fun i => q.eval (lam i) * lam i) * (Uᵀ * U) *
              Matrix.diagonal (fun i => q.eval (lam i))) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i * (q.eval (lam i)) ^ 2) * Uᵀ := by
            rw [hU1, mul_one, Matrix.diagonal_mul_diagonal]
            have hdg : Matrix.diagonal (fun i => q.eval (lam i) * lam i * q.eval (lam i)) =
                Matrix.diagonal (fun i => lam i * (q.eval (lam i)) ^ 2) := by
              congr 1; ext i; ring
            rw [hdg]
    have hsymM : M.IsSymm := aeval_symm hAsym q
    unfold aNormSq
    calc dotProduct (M.mulVec v) (A.mulVec (M.mulVec v))
        = dotProduct v (M.mulVec (A.mulVec (M.mulVec v))) := dotProduct_mulVec_symm hsymM _ _
      _ = dotProduct v ((M * A * M).mulVec v) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = dotProduct v (U.mulVec ((Matrix.diagonal (fun i => lam i * (q.eval (lam i)) ^ 2)).mulVec
            (Uᵀ.mulVec v))) := by
          rw [hmat, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (Uᵀ.mulVec v)
            ((Matrix.diagonal (fun i => lam i * (q.eval (lam i)) ^ 2)).mulVec (Uᵀ.mulVec v)) :=
          hdot_Ut' _ _
      _ = ∑ i : Fin n, lam i * (q.eval (lam i)) ^ 2 * (Uᵀ.mulVec v i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ => by ring
  -- (3) Exact finite termination in `≤ |distinct eigenvalues|` steps and `≤ n` steps
  have hterm : ∀ m : ℕ, (Finset.univ.image lam).card ≤ m → (cgIter A b x₀ m).x = xstar := by
    intro m hm
    set evs := Finset.univ.image lam
    let q : Polynomial ℝ := ∏ μ ∈ evs, (1 - Polynomial.C μ⁻¹ * Polynomial.X)
    have hq0 : q.eval 0 = 1 := by
      simp [q, Polynomial.eval_prod]
    have hq_deg : q.natDegree ≤ evs.card := by
      calc (∏ μ ∈ evs, (1 - Polynomial.C μ⁻¹ * Polynomial.X)).natDegree
          ≤ ∑ μ ∈ evs, (1 - Polynomial.C μ⁻¹ * Polynomial.X).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _μ ∈ evs, 1 := Finset.sum_le_sum fun μ _ => by
            refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_C_mul_le μ⁻¹ Polynomial.X).trans Polynomial.natDegree_X_le
        _ = evs.card := by simp
    have hq_zero : ∀ i : Fin n, q.eval (lam i) = 0 := by
      intro i
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem lam (Finset.mem_univ i)) ?_
      simp [inv_mul_cancel₀ (ne_of_gt (hlam_pos i))]
    have hopt := h2 m q (hq_deg.trans hm) hq0
    have hzero : aNormSq A ((Polynomial.aeval A q).mulVec (x₀ - xstar)) = 0 := by
      rw [hspec_norm]
      refine Finset.sum_eq_zero fun i _ => by simp [hq_zero i]
    rw [hzero] at hopt
    by_contra hne
    have hdiff_ne : (cgIter A b x₀ m).x - xstar ≠ 0 := sub_ne_zero.mpr hne
    linarith [hApd _ hdiff_ne]
  have hcard_le : (Finset.univ.image lam).card ≤ n :=
    (Finset.card_image_le).trans (by simp)
  -- (4) Cross-pillar `A45.chebPoly` Chebyshev convergence rate
  have h4 : ∀ (lam_min lam_max : ℝ), 0 < lam_min → lam_min ≤ lam_max →
      (∀ i : Fin n, lam i ∈ Set.Icc lam_min lam_max) →
      ∀ t : ℕ,
        let κ := lam_max / lam_min
        Real.sqrt (aNormSq A ((cgIter A b x₀ t).x - xstar)) ≤
          2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ t *
            Real.sqrt (aNormSq A (x₀ - xstar)) := by
    intro lam_min lam_max hmin_pos hle hspec_in t
    set κ := lam_max / lam_min
    set c := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    have hκ_ge1 : 1 ≤ κ := (one_le_div hmin_pos).mpr hle
    have hsq_ge1 : 1 ≤ Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hκ_ge1
    have hc_nn : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hnorm0_nn : 0 ≤ aNormSq A (x₀ - xstar) := aNormSq_nonneg hApd _
    have hnormt_nn : 0 ≤ aNormSq A ((cgIter A b x₀ t).x - xstar) := aNormSq_nonneg hApd _
    have hsq_bound : ∀ q : Polynomial ℝ, q.natDegree ≤ t → q.eval 0 = 1 →
        (∀ i : Fin n, |q.eval (lam i)| ≤ 2 * c ^ t) →
        Real.sqrt (aNormSq A ((cgIter A b x₀ t).x - xstar)) ≤
          2 * c ^ t * Real.sqrt (aNormSq A (x₀ - xstar)) := by
      intro q hqd hq0 hqb
      have hopt := h2 t q hqd hq0
      have hle_sum : aNormSq A ((Polynomial.aeval A q).mulVec (x₀ - xstar)) ≤
          (2 * c ^ t) ^ 2 * aNormSq A (x₀ - xstar) := by
        rw [hspec_norm q (x₀ - xstar)]
        have h0eq : aNormSq A (x₀ - xstar) =
            ∑ i : Fin n, lam i * (Uᵀ.mulVec (x₀ - xstar) i) ^ 2 := by
          simpa using hspec_norm 1 (x₀ - xstar)
        rw [h0eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hq2 : (q.eval (lam i)) ^ 2 ≤ (2 * c ^ t) ^ 2 := by
          have := sq_le_sq' (by linarith [neg_abs_le (q.eval (lam i)), hqb i])
            (le_trans (le_abs_self _) (hqb i))
          exact this
        have hfnn : 0 ≤ lam i * (Uᵀ.mulVec (x₀ - xstar) i) ^ 2 :=
          mul_nonneg (hlam_pos i).le (sq_nonneg _)
        nlinarith
      calc Real.sqrt (aNormSq A ((cgIter A b x₀ t).x - xstar))
          ≤ Real.sqrt ((2 * c ^ t) ^ 2 * aNormSq A (x₀ - xstar)) :=
            Real.sqrt_le_sqrt (hopt.trans hle_sum)
        _ = 2 * c ^ t * Real.sqrt (aNormSq A (x₀ - xstar)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [cgIter, pow_zero, mul_one]
      linarith [Real.sqrt_nonneg (aNormSq A (x₀ - xstar))]
    · by_cases heq : lam_min = lam_max
      · let q : Polynomial ℝ := 1 - Polynomial.C lam_min⁻¹ * Polynomial.X
        refine hsq_bound q ?_ (by simp [q]) ?_
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            (Polynomial.natDegree_X_le.trans (by omega))
        · intro i
          have hli : lam i = lam_min := le_antisymm (heq ▸ (hspec_in i).2) (hspec_in i).1
          simp only [q, hli, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, inv_mul_cancel₀ (ne_of_gt hmin_pos),
            sub_self, abs_zero]
          positivity
      · have hlt : lam_min < lam_max := lt_of_le_of_ne hle heq
        have hκ_gt1 : 1 < κ := (one_lt_div hmin_pos).mpr hlt
        have hsq_gt1 : 1 < Real.sqrt κ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ_gt1
        have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
        have hc_lt1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        set mid := (lam_max + lam_min) / 2
        set rad := (lam_max - lam_min) / 2
        have hrad_pos : 0 < rad := by dsimp only [rad]; linarith
        set w := mid / rad
        have hw_eq : w = (c + c⁻¹) / 2 := by
          have hsk2 : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (zero_le_one.trans hκ_ge1)
          have hs_ne : Real.sqrt κ - 1 ≠ 0 := by linarith
          have hs_p_ne : Real.sqrt κ + 1 ≠ 0 := by linarith
          have hm_ne : lam_max - lam_min ≠ 0 := by linarith
          dsimp only [w, mid, rad, c]
          field_simp [hs_ne, hs_p_ne, hm_ne, ne_of_gt hmin_pos]
          ring_nf; rw [hsk2]; dsimp only [κ]
          field_simp [ne_of_gt hmin_pos]; ring
        have hTw_eq : (A45.chebPoly t).eval w = (c ^ t + (c⁻¹) ^ t) / 2 := by
          rw [hw_eq]; exact chebPoly_eval_cosh_param t (ne_of_gt hc_pos)
        have hTw_ge : (c⁻¹) ^ t / 2 ≤ (A45.chebPoly t).eval w := by
          rw [hTw_eq]; linarith [pow_nonneg hc_pos.le t]
        have hTw_pos : 0 < (A45.chebPoly t).eval w :=
          lt_of_lt_of_le (by positivity) hTw_ge
        have hinv_Tw : 1 / (A45.chebPoly t).eval w ≤ 2 * c ^ t := by
          have hct_pos : 0 < c ^ t := pow_pos hc_pos t
          rw [div_le_iff₀ hTw_pos]
          calc (1 : ℝ) = (2 * c ^ t) * ((c⁻¹) ^ t / 2) := by
                rw [inv_pow]; field_simp [ne_of_gt hct_pos]
            _ ≤ (2 * c ^ t) * (A45.chebPoly t).eval w :=
                mul_le_mul_of_nonneg_left hTw_ge (by positivity)
        let lin : Polynomial ℝ := Polynomial.C (1 / rad) * (Polynomial.C mid - Polynomial.X)
        let q : Polynomial ℝ := Polynomial.C (1 / (A45.chebPoly t).eval w) *
          (A45.chebPoly t).comp lin
        refine hsq_bound q ?_ ?_ ?_
        · calc q.natDegree
              ≤ ((A45.chebPoly t).comp lin).natDegree := Polynomial.natDegree_C_mul_le _ _
            _ ≤ (A45.chebPoly t).natDegree * lin.natDegree := Polynomial.natDegree_comp_le
            _ ≤ t * 1 := Nat.mul_le_mul (chebPoly_natDegree_le t) <| by
                refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
                exact (Polynomial.natDegree_sub_le _ _).trans
                  (max_le (by simp) Polynomial.natDegree_X_le)
            _ = t := mul_one t
        · simp only [q, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_sub, Polynomial.eval_X, sub_zero, one_div_mul_eq_div]
          exact one_div_mul_cancel (ne_of_gt hTw_pos) |> fun h => by
            rwa [one_div_mul_eq_div] at h
        · intro i
          set u := (mid - lam i) / rad
          have hu_abs : |u| ≤ 1 := by
            rw [abs_le]
            have hi := hspec_in i
            constructor
            · dsimp only [u]; rw [le_div_iff₀ hrad_pos]; dsimp only [mid, rad]; linarith [hi.2]
            · dsimp only [u]; rw [div_le_iff₀ hrad_pos]; dsimp only [mid, rad]; linarith [hi.1]
          have hTu_abs : |(A45.chebPoly t).eval u| ≤ 1 := by
            have hcos : Real.cos (Real.arccos u) = u :=
              Real.cos_arccos (abs_le.mp hu_abs).1 (abs_le.mp hu_abs).2
            rw [← hcos, chebPoly_eval_cos]
            exact Real.abs_cos_le_one _
          have heval : q.eval (lam i) =
              (1 / (A45.chebPoly t).eval w) * (A45.chebPoly t).eval u := by
            simp only [q, lin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
              Polynomial.eval_sub, Polynomial.eval_X, one_div_mul_eq_div, u]
          rw [heval, abs_mul, abs_of_pos (div_pos one_pos hTw_pos)]
          calc (1 / (A45.chebPoly t).eval w) * |(A45.chebPoly t).eval u|
              ≤ (1 / (A45.chebPoly t).eval w) * 1 :=
                mul_le_mul_of_nonneg_left hTu_abs (div_nonneg zero_le_one hTw_pos.le)
            _ ≤ 2 * c ^ t := by linarith
  exact ⟨h1, h2, ⟨hterm _ le_rfl, hterm n hcard_le⟩, h4⟩

/-! ## Section 2: Randomized Kaczmarz & Von Neumann Alternating Projections -/

/-- One Kaczmarz projection step onto `{x | ⟨A_i, x⟩ = b_i}`. -/
noncomputable def kaczStep {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : Fin n → ℝ) : Fin n → ℝ :=
  x + ((b i - dotProduct (A i) x) / dotProduct (A i) (A i)) • A i

/-- Exact `T`-step expected squared error of Randomized Kaczmarz under row-norm sampling. -/
noncomputable def rkExpect {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ)
    (p : Fin m → ℝ) (xstar : Fin n → ℝ) : ℕ → (Fin n → ℝ) → ℝ
  | 0, x => dotProduct (x - xstar) (x - xstar)
  | T + 1, x => ∑ i : Fin m, p i * rkExpect A b p xstar T (kaczStep A b i x)

/-- **Theorem 2: Strohmer–Vershynin Randomized Kaczmarz & Von Neumann Alternating Projections
(Sharp Friedrichs Angle `c_F^(2t - 1)` in ANY Real Inner Product Space `E`).** -/
theorem randomized_kaczmarz_and_alt_proj :
    -- (1) Strohmer–Vershynin (2009) Randomized Kaczmarz
    (∀ {m n : ℕ} (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (xstar x₀ : Fin n → ℝ) (lam_min : ℝ),
      0 < m →
      (∀ i : Fin m, 0 < dotProduct (A i) (A i)) →
      (∀ i : Fin m, dotProduct (A i) xstar = b i) →
      let rowSpace := Submodule.span ℝ (Set.range A);
      let frobSq := ∑ i : Fin m, dotProduct (A i) (A i);
      let p : Fin m → ℝ := fun i => dotProduct (A i) (A i) / frobSq;
      x₀ - xstar ∈ rowSpace →
      0 ≤ lam_min →
      (∀ v ∈ rowSpace, lam_min * dotProduct v v ≤ ∑ i : Fin m, (dotProduct (A i) v) ^ 2) →
      -- Exact 1-step Pythagorean drop
      (∀ i : Fin m, ∀ x : Fin n → ℝ,
        dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) =
          dotProduct (x - xstar) (x - xstar) -
            (dotProduct (A i) (x - xstar)) ^ 2 / dotProduct (A i) (A i)) ∧
      -- Nonnegative contraction factor `0 ≤ 1 - lam_min / ‖A‖_F²`
      0 ≤ 1 - lam_min / frobSq ∧
      -- Full `T`-step expected linear convergence
      (∀ T : ℕ, rkExpect A b p xstar T x₀ ≤
        (1 - lam_min / frobSq) ^ T * dotProduct (x₀ - xstar) (x₀ - xstar))) ∧
    -- (2) Von Neumann Alternating Projections with sharp Friedrichs angle `c_F^(2t - 1)`
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (M N : Submodule ℝ E) (PM PN PI : E →ₗ[ℝ] E) (cF : ℝ),
      (∀ x, PM x ∈ M ∧ ∀ y ∈ M, ⟪x - PM x, y⟫ = 0) →
      (∀ x, PN x ∈ N ∧ ∀ y ∈ N, ⟪x - PN x, y⟫ = 0) →
      (∀ x, PI x ∈ M ⊓ N ∧ ∀ y ∈ M ⊓ N, ⟪x - PI x, y⟫ = 0) →
      0 ≤ cF → cF ≤ 1 →
      (∀ u ∈ M, ∀ v ∈ N, PI u = 0 → PI v = 0 → |⟪u, v⟫| ≤ cF * ‖u‖ * ‖v‖) →
      (∀ x : E, ∀ t : ℕ, 1 ≤ t →
        ‖(PN ∘ PM)^[t] x - PI x‖ ≤ cF ^ (2 * t - 1) * ‖x - PI x‖) ∧
      (∀ u ∈ M, ∀ t : ℕ,
        ‖(PM ∘ PN)^[t] u - PI u‖ ≤ cF ^ (2 * t) * ‖u - PI u‖)) := by
  constructor
  · intro m n A b xstar x₀ lam_min hm hrow hxstar rowSpace frobSq p hmem0 hlam_nn hlam
    have hfrob_pos : 0 < frobSq :=
      Finset.sum_pos (fun i _ => hrow i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hpyth : ∀ i : Fin m, ∀ x : Fin n → ℝ,
        dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) =
          dotProduct (x - xstar) (x - xstar) -
            (dotProduct (A i) (x - xstar)) ^ 2 / dotProduct (A i) (A i) := by
      intro i x
      set d := x - xstar
      set ri := dotProduct (A i) d
      set ni := dotProduct (A i) (A i)
      have hdiff : kaczStep A b i x - xstar = d - (ri / ni) • A i := by
        have hbi : b i - dotProduct (A i) x = -ri := by
          simp only [ri, d, ← hxstar, dotProduct_sub]; ring
        simp only [kaczStep, hbi, neg_div, neg_smul, d]
        abel
      have hni_ne : ni ≠ 0 := ne_of_gt (hrow i)
      have hcomm : dotProduct d (A i) = ri := dotProduct_comm d (A i)
      rw [hdiff]
      calc dotProduct (d - (ri / ni) • A i) (d - (ri / ni) • A i)
          = dotProduct d (d - (ri / ni) • A i) -
              dotProduct ((ri / ni) • A i) (d - (ri / ni) • A i) := sub_dotProduct _ _ _
        _ = (dotProduct d d - (ri / ni) * dotProduct d (A i)) -
              ((ri / ni) * (dotProduct (A i) d - (ri / ni) * dotProduct (A i) (A i))) := by
            simp only [dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
        _ = dotProduct d d - ri ^ 2 / ni := by
            rw [hcomm]; change dotProduct d d - ri / ni * ri - ri / ni * (ri - ri / ni * ni) = _
            field_simp [hni_ne]; ring
    have hfactor_nn : 0 ≤ 1 - lam_min / frobSq := by
      have hi0 : (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ := rfl
      have hv_mem : A ⟨0, hm⟩ ∈ rowSpace := Submodule.subset_span ⟨⟨0, hm⟩, rfl⟩
      have hv_pos : 0 < dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) := hrow ⟨0, hm⟩
      have hcs : ∀ i : Fin m,
          (dotProduct (A i) (A ⟨0, hm⟩)) ^ 2 ≤
            dotProduct (A i) (A i) * dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) := by
        intro i
        have hquad : ∀ s : ℝ, 0 ≤ dotProduct (A i - s • A ⟨0, hm⟩) (A i - s • A ⟨0, hm⟩) :=
          fun s => Finset.sum_nonneg fun j _ => mul_self_nonneg _
        have hs := hquad (dotProduct (A i) (A ⟨0, hm⟩) / dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩))
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm (A ⟨0, hm⟩) (A i)] at hs
        have hne := ne_of_gt hv_pos
        have hmul := mul_nonneg hs hv_pos.le
        have : (dotProduct (A i) (A i) -
            dotProduct (A i) (A ⟨0, hm⟩) / dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) *
              dotProduct (A i) (A ⟨0, hm⟩) -
            (dotProduct (A i) (A ⟨0, hm⟩) / dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) *
              dotProduct (A i) (A ⟨0, hm⟩) -
              dotProduct (A i) (A ⟨0, hm⟩) / dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) *
                (dotProduct (A i) (A ⟨0, hm⟩) / dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) *
                  dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩)))) *
            dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) =
            dotProduct (A i) (A i) * dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) -
              (dotProduct (A i) (A ⟨0, hm⟩)) ^ 2 := by
          field_simp [hne]; ring
        linarith
      have h1 := hlam (A ⟨0, hm⟩) hv_mem
      have h2 : ∑ i : Fin m, (dotProduct (A i) (A ⟨0, hm⟩)) ^ 2 ≤
          frobSq * dotProduct (A ⟨0, hm⟩) (A ⟨0, hm⟩) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => hcs i
      have hlam_le : lam_min ≤ frobSq := by nlinarith
      have : lam_min / frobSq ≤ 1 := (div_le_one hfrob_pos).mpr hlam_le
      linarith
    have hstep_mem : ∀ i : Fin m, ∀ x, x - xstar ∈ rowSpace →
        kaczStep A b i x - xstar ∈ rowSpace := by
      intro i x hx
      have : kaczStep A b i x - xstar =
          (x - xstar) + ((b i - dotProduct (A i) x) / dotProduct (A i) (A i)) • A i := by
        simp [kaczStep]; abel
      rw [this]
      exact rowSpace.add_mem hx (rowSpace.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
    have hT : ∀ T : ℕ, ∀ x, x - xstar ∈ rowSpace →
        rkExpect A b p xstar T x ≤
          (1 - lam_min / frobSq) ^ T * dotProduct (x - xstar) (x - xstar) := by
      intro T
      induction T with
      | zero => intro x _; simp [rkExpect]
      | succ T ih =>
        intro x hx
        simp only [rkExpect]
        calc ∑ i : Fin m, p i * rkExpect A b p xstar T (kaczStep A b i x)
            ≤ ∑ i : Fin m, p i * ((1 - lam_min / frobSq) ^ T *
                dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar)) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (ih _ (hstep_mem i x hx)) (div_nonneg (hrow i).le hfrob_pos.le)
          _ = (1 - lam_min / frobSq) ^ T *
                ∑ i : Fin m, p i *
                  dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ ≤ (1 - lam_min / frobSq) ^ T *
                ((1 - lam_min / frobSq) * dotProduct (x - xstar) (x - xstar)) := by
              refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hfactor_nn T)
              have hsum_p : ∑ i : Fin m, p i = 1 := by
                simp only [p, ← Finset.sum_div]; exact div_self (ne_of_gt hfrob_pos)
              have heval : ∑ i : Fin m, p i *
                  dotProduct (kaczStep A b i x - xstar) (kaczStep A b i x - xstar) =
                  dotProduct (x - xstar) (x - xstar) -
                    (∑ i : Fin m, (dotProduct (A i) (x - xstar)) ^ 2) / frobSq := by
                simp_rw [hpyth]
                calc ∑ i : Fin m, p i *
                        (dotProduct (x - xstar) (x - xstar) -
                          (dotProduct (A i) (x - xstar)) ^ 2 / dotProduct (A i) (A i))
                    = (∑ i : Fin m, p i) * dotProduct (x - xstar) (x - xstar) -
                        ∑ i : Fin m, (dotProduct (A i) (x - xstar)) ^ 2 / frobSq := by
                      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun i _ => ?_
                      dsimp only [p]
                      have hne := ne_of_gt (hrow i)
                      field_simp [hne, ne_of_gt hfrob_pos]
                  _ = dotProduct (x - xstar) (x - xstar) -
                        (∑ i : Fin m, (dotProduct (A i) (x - xstar)) ^ 2) / frobSq := by
                      rw [hsum_p, one_mul, Finset.sum_div]
              rw [heval]
              have hdiv := div_le_div_of_nonneg_right (hlam (x - xstar) hx) hfrob_pos.le
              rw [mul_div_right_comm] at hdiv
              linarith
          _ = (1 - lam_min / frobSq) ^ (T + 1) * dotProduct (x - xstar) (x - xstar) := by
              rw [pow_succ]; ring
    exact ⟨hpyth, hfactor_nn, fun T => hT T x₀ hmem0⟩
  · -- Von Neumann alternating projections
    intro E _ _ M N PM PN PI cF hPM hPN hPI hcF_nn hcF_le hF
    have horth_uniq : ∀ (K : Submodule ℝ E) (P : E →ₗ[ℝ] E),
        (∀ x, P x ∈ K ∧ ∀ y ∈ K, ⟪x - P x, y⟫ = 0) →
        (∀ y ∈ K, P y = y) ∧
        (∀ x, ‖P x‖ ≤ ‖x‖) := by
      intro K P hP
      constructor
      · intro y hy
        have h0 := (hP y).2 (y - P y) (K.sub_mem hy (hP y).1)
        have : ‖y - P y‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]; exact h0
        exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp this))).symm
      · intro x
        have hpyth : ‖x‖ ^ 2 = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 := by
          have hx : x = (x - P x) + P x := (sub_add_cancel x (P x)).symm
          conv_lhs => rw [hx]
          rw [norm_add_sq_real, (hP x).2 (P x) (hP x).1]; ring
        have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x - P x‖]
        nlinarith [norm_nonneg (P x), norm_nonneg x]
    have hPM_fix := (horth_uniq M PM hPM).1
    have hPN_fix := (horth_uniq N PN hPN).1
    have hPI_fix := (horth_uniq (M ⊓ N) PI hPI).1
    have hPM_norm := (horth_uniq M PM hPM).2
    have hPN_norm := (horth_uniq N PN hPN).2
    have hPI_zero_PM : ∀ x, PI (PM x) = PI x := by
      intro x
      have h0 : ∀ y ∈ M ⊓ N, ⟪PM x - PI x, y⟫ = 0 := fun y hy => by
        have h1 := (hPM x).2 y hy.1
        have h2 := (hPI x).2 y hy
        have heq : PM x - PI x = (x - PI x) - (x - PM x) := by abel
        rw [heq, inner_sub_left, h2, h1, sub_self]
      have hmem : PI x ∈ M ⊓ N := (hPI x).1
      have hdiff : ⟪PI (PM x) - PI x, PI (PM x) - PI x⟫ = 0 := by
        have hsub : PI (PM x) - PI x ∈ M ⊓ N := (M ⊓ N).sub_mem (hPI (PM x)).1 hmem
        have h1 := (hPI (PM x)).2 _ hsub
        have h2 := h0 _ hsub
        have : PI (PM x) - PI x = (PM x - PI x) - (PM x - PI (PM x)) := by abel
        conv_lhs => arg 2; rw [this]
        rw [inner_sub_left, h2, h1, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)
    have hPI_zero_PN : ∀ x, PI (PN x) = PI x := by
      intro x
      have h0 : ∀ y ∈ M ⊓ N, ⟪PN x - PI x, y⟫ = 0 := fun y hy => by
        have h1 := (hPN x).2 y hy.2
        have h2 := (hPI x).2 y hy
        have heq : PN x - PI x = (x - PI x) - (x - PN x) := by abel
        rw [heq, inner_sub_left, h2, h1, sub_self]
      have hdiff : ⟪PI (PN x) - PI x, PI (PN x) - PI x⟫ = 0 := by
        have hsub : PI (PN x) - PI x ∈ M ⊓ N := (M ⊓ N).sub_mem (hPI (PN x)).1 (hPI x).1
        have h1 := (hPI (PN x)).2 _ hsub
        have h2 := h0 _ hsub
        have : PI (PN x) - PI x = (PN x - PI x) - (PN x - PI (PN x)) := by abel
        conv_lhs => arg 2; rw [this]
        rw [inner_sub_left, h2, h1, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)
    have hPM_PI : ∀ x, PM (PI x) = PI x := fun x => hPM_fix _ (hPI x).1.1
    have hPN_PI : ∀ x, PN (PI x) = PI x := fun x => hPN_fix _ (hPI x).1.2
    have hPI_idem : ∀ x, PI (PI x) = PI x := fun x => hPI_fix _ (hPI x).1
    have hPM_sub : ∀ x, PM x - PI x = PM (x - PI x) := fun x => by
      rw [map_sub, hPM_PI]
    have hPN_sub : ∀ x, PN x - PI x = PN (x - PI x) := fun x => by
      rw [map_sub, hPN_PI]
    have hPI_sub : ∀ x, PI (x - PI x) = 0 := fun x => by
      rw [map_sub, hPI_idem, sub_self]
    have hcontract_M : ∀ u ∈ M, PI u = 0 → ‖PN u‖ ≤ cF * ‖u‖ := by
      intro u hu hPIu
      have hPNu_mem : PN u ∈ N := (hPN u).1
      have hPNu_PI : PI (PN u) = 0 := by rw [hPI_zero_PN, hPIu]
      have hsq : ‖PN u‖ ^ 2 = ⟪u, PN u⟫ := by
        have h0 := (hPN u).2 (PN u) hPNu_mem
        rw [inner_sub_left] at h0
        rw [← real_inner_self_eq_norm_sq]; linarith
      have habs : ⟪u, PN u⟫ ≤ cF * ‖u‖ * ‖PN u‖ :=
        (le_abs_self _).trans (hF u hu (PN u) hPNu_mem hPIu hPNu_PI)
      by_cases h0 : ‖PN u‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖PN u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hcontract_N : ∀ v ∈ N, PI v = 0 → ‖PM v‖ ≤ cF * ‖v‖ := by
      intro v hv hPIv
      have hPMv_mem : PM v ∈ M := (hPM v).1
      have hPMv_PI : PI (PM v) = 0 := by rw [hPI_zero_PM, hPIv]
      have hsq : ‖PM v‖ ^ 2 = ⟪PM v, v⟫ := by
        have h0 := (hPM v).2 (PM v) hPMv_mem
        rw [inner_sub_left] at h0
        have hcomm : ⟪v, PM v⟫ = ⟪PM v, v⟫ := real_inner_comm _ _
        rw [← real_inner_self_eq_norm_sq]; linarith
      have habs : ⟪PM v, v⟫ ≤ cF * ‖PM v‖ * ‖v‖ :=
        (le_abs_self _).trans (hF (PM v) hPMv_mem v hv hPMv_PI hPIv)
      by_cases h0 : ‖PM v‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖PM v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    have hiter_PI : ∀ x t, PI ((PN ∘ PM)^[t] x) = PI x := by
      intro x t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', Function.comp_apply, hPI_zero_PN, hPI_zero_PM, ih]
    have hiter_N : ∀ x t, 1 ≤ t → (PN ∘ PM)^[t] x - PI x ∈ N := by
      intro x t ht
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
      rw [Function.iterate_succ_apply', Function.comp_apply]
      exact N.sub_mem (hPN _).1 (hPI x).1.2
    have h1 : ∀ x : E, ∀ t : ℕ, 1 ≤ t →
        ‖(PN ∘ PM)^[t] x - PI x‖ ≤ cF ^ (2 * t - 1) * ‖x - PI x‖ := by
      intro x t ht
      induction t with
      | zero => omega
      | succ s ih =>
        cases s with
        | zero =>
          rw [show (2 * (0 + 1) - 1 : ℕ) = 1 by norm_num, pow_one]
          change ‖PN (PM x) - PI x‖ ≤ cF * ‖x - PI x‖
          have h1eq : PN (PM x) - PI x = PN (PM (x - PI x)) := by
            rw [← hPI_zero_PM x, hPN_sub, hPI_zero_PM x, hPM_sub]
          have h1PI : PI (PM (x - PI x)) = 0 := by rw [hPI_zero_PM, hPI_sub]
          rw [h1eq]
          calc ‖PN (PM (x - PI x))‖
              ≤ cF * ‖PM (x - PI x)‖ := hcontract_M _ (hPM _).1 h1PI
            _ ≤ cF * ‖x - PI x‖ := mul_le_mul_of_nonneg_left (hPM_norm _) hcF_nn
        | succ r =>
          set y := (PN ∘ PM)^[r + 1] x
          have hPIy : PI y = PI x := hiter_PI x (r + 1)
          have hstep_eq : (PN ∘ PM)^[r + 2] x - PI x = PN (PM (y - PI y)) := by
            rw [Function.iterate_succ_apply', Function.comp_apply, ← hPIy]
            change PN (PM y) - PI y = PN (PM (y - PI y))
            rw [← hPI_zero_PM y, hPN_sub, hPI_zero_PM y, hPM_sub]
          rw [hstep_eq]
          have hy_N : y - PI y ∈ N := by rw [hPIy]; exact hiter_N x (r + 1) (by omega)
          have hPM_PI0 : PI (PM (y - PI y)) = 0 := by rw [hPI_zero_PM, hPI_sub]
          calc ‖PN (PM (y - PI y))‖
              ≤ cF * ‖PM (y - PI y)‖ := hcontract_M _ (hPM _).1 hPM_PI0
            _ ≤ cF * (cF * ‖y - PI y‖) :=
                mul_le_mul_of_nonneg_left (hcontract_N _ hy_N (hPI_sub y)) hcF_nn
            _ = cF ^ 2 * ‖y - PI x‖ := by rw [hPIy]; ring
            _ ≤ cF ^ 2 * (cF ^ (2 * (r + 1) - 1) * ‖x - PI x‖) :=
                mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg cF)
            _ = cF ^ (2 * (r + 2) - 1) * ‖x - PI x‖ := by
                rw [← mul_assoc, ← pow_add]
                congr 2; omega
    have hiter_M : ∀ u ∈ M, ∀ t : ℕ, (PM ∘ PN)^[t] u ∈ M ∧ PI ((PM ∘ PN)^[t] u) = PI u := by
      intro u hu t; induction t with
      | zero => exact ⟨hu, rfl⟩
      | succ s ih =>
        rw [Function.iterate_succ_apply', Function.comp_apply]
        exact ⟨(hPM _).1, by rw [hPI_zero_PM, hPI_zero_PN, ih.2]⟩
    have h2 : ∀ u ∈ M, ∀ t : ℕ,
        ‖(PM ∘ PN)^[t] u - PI u‖ ≤ cF ^ (2 * t) * ‖u - PI u‖ := by
      intro u hu t; induction t with
      | zero => simp
      | succ s ih =>
        set y := (PM ∘ PN)^[s] u
        obtain ⟨hyM, hyPI⟩ := hiter_M u hu s
        have hstep : (PM ∘ PN)^[s + 1] u - PI u = PM (PN (y - PI y)) := by
          rw [Function.iterate_succ_apply', Function.comp_apply, ← hyPI]
          change PM (PN y) - PI y = PM (PN (y - PI y))
          rw [← hPI_zero_PN y, hPM_sub, hPI_zero_PN y, hPN_sub]
        rw [hstep]
        calc ‖PM (PN (y - PI y))‖
            ≤ cF * ‖PN (y - PI y)‖ :=
              hcontract_N _ (hPN _).1 (by rw [hPI_zero_PN, hPI_sub])
          _ ≤ cF * (cF * ‖y - PI y‖) :=
              mul_le_mul_of_nonneg_left (hcontract_M _ (M.sub_mem hyM (hPI y).1.1) (hPI_sub y)) hcF_nn
          _ = cF ^ 2 * ‖y - PI u‖ := by rw [hyPI]; ring
          _ ≤ cF ^ 2 * (cF ^ (2 * s) * ‖u - PI u‖) := mul_le_mul_of_nonneg_left ih (sq_nonneg cF)
          _ = cF ^ (2 * (s + 1)) * ‖u - PI u‖ := by rw [← mul_assoc, ← pow_add]; congr 2; omega
    exact ⟨h1, h2⟩

/-! ## Section 3: Huber Loss `C¹` Regularity, Breakdown Points & Geometric Median -/

/-- Huber loss with threshold `δ > 0`. -/
noncomputable def huber (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then t ^ 2 / 2 else δ * (|t| - δ / 2)

/-- Huber influence / derivative `clip(t, -δ, δ)`. -/
def huberGrad (δ t : ℝ) : ℝ :=
  max (-δ) (min δ t)

/-- Finite-sample median predicate (valid for all `n ≥ 1`, odd or even). -/
def IsSampleMedian {n : ℕ} (x : Fin n → ℝ) (m : ℝ) : Prop :=
  2 * (Finset.univ.filter fun i => x i < m).card ≤ n ∧
  2 * (Finset.univ.filter fun i => m < x i).card ≤ n

private lemma list_filter_length_eq_fin_card {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hsplit : (Finset.univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i) = true).card =
        (if p a = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin t.length => p (t.get i) = true).card := by
      rw [Fin.univ_succ, Finset.filter_cons]
      have hmap : (Finset.univ.map (Fin.succEmb t.length)).filter
            (fun i : Fin (t.length + 1) => p ((a :: t).get i) = true) =
          (Finset.univ.filter fun i : Fin t.length => p (t.get i) = true).map
            (Fin.succEmb t.length) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, hj, rfl⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, hj⟩
      change (if p a = true then Finset.cons 0 _ _ else _).card = _
      by_cases hpa : p a = true
      · rw [if_pos hpa, Finset.card_cons, hmap, Finset.card_map]; simp [hpa, add_comm]
      · rw [if_neg hpa, hmap, Finset.card_map]; simp [hpa]
    rw [List.filter_cons, hsplit]
    cases h : p a <;> simp [h, ih, add_comm]

private lemma exists_sample_median {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ m : ℝ, IsSampleMedian x m := by
  let sorted := (Finset.univ.val.map x).sort (· ≤ ·)
  have hlen : sorted.length = n := by
    simp [sorted]
  let idx : Fin sorted.length := ⟨n / 2, by omega⟩
  let m := sorted.get idx
  refine ⟨m, ?_, ?_⟩
  · have hlt_count : (Finset.univ.filter fun i => x i < m).card ≤ n / 2 := by
      have hcard_eq : (Finset.univ.filter fun i => x i < m).card =
          (sorted.filter (fun t => decide (t < m))).length := by
        have hperm : List.Perm sorted (Finset.univ.val.map x).toList := by
          rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
          exact Multiset.sort_eq _ _
        have hf := (hperm.filter (fun t => decide (t < m))).length_eq
        rw [hf]
        have : ((Finset.univ.val.map x).toList.filter (fun t => decide (t < m))).length =
            ((Finset.univ.val.map x).filter (fun t => t < m)).card := by
          rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.coe_toList]
        rw [this, Multiset.filter_map, Multiset.card_map]
        rfl
      rw [hcard_eq]
      have hsorted := (Finset.univ.val.map x).pairwise_sort (· ≤ ·)
      have hsub : ∀ i : Fin sorted.length, n / 2 ≤ i.val → ¬(sorted.get i < m) := by
        intro i hi hlt
        by_cases heq : n / 2 = i.val
        · have heq' : idx = i := Fin.ext heq
          rw [← heq'] at hlt; exact lt_irrefl m hlt
        · have hle : m ≤ sorted.get i :=
            (List.pairwise_iff_get.mp hsorted) idx i (by show n / 2 < i.val; omega)
          linarith
      have hcard_fin : (Finset.univ.filter fun i : Fin sorted.length => sorted.get i < m).card ≤
          (Finset.univ.filter fun i : Fin sorted.length => i.val < n / 2).card :=
        Finset.card_le_card fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hge; exact hsub i (by omega) hi.2
      have hfin_lt : (Finset.univ.filter fun i : Fin sorted.length => i.val < n / 2).card =
          n / 2 := by
        have : (Finset.univ.filter fun i : Fin sorted.length => i.val < n / 2) =
            (Finset.range (n / 2)).attach.image fun k => ⟨k.val, by
              have := Finset.mem_range.mp k.prop; omega⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, hi, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact hk
        rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      calc (sorted.filter (fun t => decide (t < m))).length
          ≤ (Finset.univ.filter fun i : Fin sorted.length => sorted.get i < m).card := by
            -- prove directly via Finset bijection
            have heq_list : (sorted.filter (fun t => decide (t < m))).length =
                (Finset.univ.filter fun i : Fin sorted.length => sorted.get i < m).card := by
              rw [list_filter_length_eq_fin_card]
              congr 1; ext i; simp
            exact heq_list.le
        _ ≤ n / 2 := hcard_fin.trans hfin_lt.le
    omega
  · have hgt_count : (Finset.univ.filter fun i => m < x i).card ≤ n - (n / 2 + 1) := by
      have hcard_eq : (Finset.univ.filter fun i => m < x i).card =
          (sorted.filter (fun t => decide (m < t))).length := by
        have hperm : List.Perm sorted (Finset.univ.val.map x).toList := by
          rw [← Multiset.coe_eq_coe, Multiset.coe_toList]
          exact Multiset.sort_eq _ _
        have hf := (hperm.filter (fun t => decide (m < t))).length_eq
        rw [hf]
        have : ((Finset.univ.val.map x).toList.filter (fun t => decide (m < t))).length =
            ((Finset.univ.val.map x).filter (fun t => m < t)).card := by
          rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.coe_toList]
        rw [this, Multiset.filter_map, Multiset.card_map]; rfl
      rw [hcard_eq]
      have hsorted := (Finset.univ.val.map x).pairwise_sort (· ≤ ·)
      have hheq : (sorted.filter (fun t => decide (m < t))).length =
          (Finset.univ.filter fun i : Fin sorted.length => m < sorted.get i).card := by
        rw [list_filter_length_eq_fin_card]
        congr 1; ext i; simp
      rw [hheq]
      have hcard_fin : (Finset.univ.filter fun i : Fin sorted.length => m < sorted.get i).card ≤
          (Finset.univ.filter fun i : Fin sorted.length => n / 2 < i.val).card :=
        Finset.card_le_card fun i hi => by
          rw [Finset.mem_filter] at hi ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hle
          by_cases heq : i.val = n / 2
          · exact lt_irrefl m (by simpa [m, idx, show i = idx from Fin.ext heq] using hi.2)
          · have hord : sorted.get i ≤ m :=
              (List.pairwise_iff_get.mp hsorted) i idx (by show i.val < n / 2; omega)
            linarith [hi.2]
      have hfin_gt : (Finset.univ.filter fun i : Fin sorted.length => n / 2 < i.val).card =
          n - (n / 2 + 1) := by
        have hcomp : (Finset.univ.filter fun i : Fin sorted.length => n / 2 < i.val).card +
            (Finset.univ.filter fun i : Fin sorted.length => i.val ≤ n / 2).card = n := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun i : Fin sorted.length => n / 2 < i.val)
          simpa [hlen, not_lt] using this
        have hle_card : (Finset.univ.filter fun i : Fin sorted.length => i.val ≤ n / 2).card =
            n / 2 + 1 := by
          have : (Finset.univ.filter fun i : Fin sorted.length => i.val ≤ n / 2) =
              (Finset.range (n / 2 + 1)).attach.image fun k => ⟨k.val, by
                have := Finset.mem_range.mp k.prop; omega⟩ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hi; exact ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩
            · rintro ⟨k, hk, rfl⟩; exact Nat.le_of_lt_succ hk
          rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
            Finset.card_attach, Finset.card_range]
        omega
      exact hcard_fin.trans hfin_gt.le
    omega

/-- **Theorem 3: Huber Loss `C¹` Regularity, Finite-Sample Breakdown (Mean `1/n` vs. Median
`⌊(n+1)/2⌋/n`) & Geometric Median Outlier Resilience in ANY Normed Space.** -/
theorem huber_median_and_geometric_median_breakdown :
    -- (1) Huber loss `C¹` properties (including knots `±δ`)
    (∀ {δ : ℝ}, 0 < δ →
      (∀ t : ℝ, HasDerivAt (huber δ) (huberGrad δ t) t) ∧
      ConvexOn ℝ Set.univ (huber δ) ∧
      (∀ s t : ℝ, |huber δ s - huber δ t| ≤ δ * |s - t|) ∧
      (∀ s t : ℝ, |huberGrad δ s - huberGrad δ t| ≤ |s - t|) ∧
      (∀ t : ℝ, |huberGrad δ t| ≤ δ) ∧
      (∀ t : ℝ, 0 ≤ huber δ t ∧ (huber δ t = 0 ↔ t = 0))) ∧
    -- (2) Mean breaks down with `1` corrupted point (`1/n`)
    (∀ {n : ℕ}, 0 < n → ∀ (x : Fin n → ℝ) (i₀ : Fin n) (M : ℝ),
      ∃ x' : Fin n → ℝ, (∀ i, i ≠ i₀ → x' i = x i) ∧
        M < |(∑ i : Fin n, x' i) / (n : ℝ)|) ∧
    -- (3) Sample median exists, resists `< (n+1)/2` outliers, and breaks at `(n+1)/2` outliers
    (∀ {n : ℕ}, 0 < n →
      (∀ x : Fin n → ℝ, ∃ m, IsSampleMedian x m) ∧
      (∀ (x x' : Fin n → ℝ) (G : Finset (Fin n)) (R : ℝ),
        0 ≤ R → (∀ i ∈ G, |x i| ≤ R) → (∀ i ∈ G, x' i = x i) →
        n - G.card < (n + 1) / 2 →
        ∀ m, IsSampleMedian x' m → |m| ≤ R) ∧
      (∀ (x : Fin n → ℝ) (M : ℝ), ∃ (x' : Fin n → ℝ) (G : Finset (Fin n)),
        n - G.card = (n + 1) / 2 ∧ (∀ i ∈ G, x' i = x i) ∧
        ∃ m, IsSampleMedian x' m ∧ M < m)) ∧
    -- (4) Geometric median outlier resilience in ANY real normed space (incl. any inner product space)
    (∀ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      {n : ℕ} (x : Fin n → E) (G : Finset (Fin n)) (c m : E) (R : ℝ),
      0 ≤ R → n < 2 * G.card →
      (∀ i ∈ G, ‖x i - c‖ ≤ R) →
      (∑ i : Fin n, ‖m - x i‖ ≤ ∑ i : Fin n, ‖c - x i‖) →
      ‖m - c‖ ≤ (2 * (G.card : ℝ) / (2 * (G.card : ℝ) - (n : ℝ))) * R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ hδ
    have hgrad_bound : ∀ t, |huberGrad δ t| ≤ δ := fun t => by
      simp only [huberGrad, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    have hgrad_mono : Monotone (huberGrad δ) := fun s t hst =>
      max_le_max_left _ (min_le_min_left _ hst)
    have hgrad_lip : ∀ s t, |huberGrad δ s - huberGrad δ t| ≤ |s - t| := fun s t => by
      simp only [huberGrad]
      have hmin_lip : ∀ a b : ℝ, |min δ a - min δ b| ≤ |a - b| := fun a b => by
        cases le_total δ a <;> cases le_total δ b <;>
          simp only [min_eq_left, min_eq_right, *] <;>
          rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (a - b), neg_abs_le (a - b)]
      have hmax_lip : ∀ a b : ℝ, |max (-δ) a - max (-δ) b| ≤ |a - b| := fun a b => by
        cases le_total (-δ) a <;> cases le_total (-δ) b <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (a - b), neg_abs_le (a - b)]
      exact (hmax_lip _ _).trans (hmin_lip s t)
    have hderiv : ∀ t : ℝ, HasDerivAt (huber δ) (huberGrad δ t) t := by
      intro t
      by_cases hlt : |t| < δ
      · have hgrad_eq : huberGrad δ t = t := by
          obtain ⟨h1, h2⟩ := abs_lt.mp hlt
          simp [huberGrad, min_eq_right h2.le, max_eq_right h1.le]
        rw [hgrad_eq]
        have hloc : huber δ =ᶠ[nhds t] (fun u => u ^ 2 / 2) := by
          filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hlt] with u hu
          simp [huber, hu.le]
        have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          simpa [pow_one] using this
        exact hd.congr_of_eventuallyEq hloc
      · by_cases hgt : δ < t
        · have hgrad_eq : huberGrad δ t = δ := by
            simp [huberGrad, min_eq_left hgt.le, max_eq_right (by linarith : -δ ≤ δ)]
          rw [hgrad_eq]
          have hloc : huber δ =ᶠ[nhds t] (fun u => δ * (u - δ / 2)) := by
            filter_upwards [isOpen_lt continuous_const continuous_id |>.mem_nhds hgt] with u hu
            dsimp only [id] at hu
            have hup : 0 < u := lt_trans hδ hu
            simp [huber, abs_of_pos hup, not_le.mpr hu]
          have hd : HasDerivAt (fun u : ℝ => δ * (u - δ / 2)) δ t := by
            have := ((hasDerivAt_id t).sub_const (δ / 2)).const_mul δ
            simpa using this
          exact hd.congr_of_eventuallyEq hloc
        · by_cases hltm : t < -δ
          · have hgrad_eq : huberGrad δ t = -δ := by
              simp [huberGrad, min_eq_right (by linarith : t ≤ δ), max_eq_left hltm.le]
            rw [hgrad_eq]
            have hloc : huber δ =ᶠ[nhds t] (fun u => δ * (-u - δ / 2)) := by
              filter_upwards [isOpen_lt continuous_id continuous_const |>.mem_nhds hltm] with u hu
              dsimp only [id] at hu
              have hun : u < 0 := by linarith
              simp [huber, abs_of_neg hun, not_le.mpr (by linarith : δ < -u)]
            have hd : HasDerivAt (fun u : ℝ => δ * (-u - δ / 2)) (-δ) t := by
              have := ((hasDerivAt_id t).neg.sub_const (δ / 2)).const_mul δ
              simpa using this
            exact hd.congr_of_eventuallyEq hloc
          · -- Knots `t = δ` or `t = -δ`: match left & right derivatives!
            have habs_eq : |t| = δ := by
              rw [not_lt] at hlt hgt hltm
              rcases le_or_gt 0 t with h0 | h0
              · rw [abs_of_nonneg h0] at hlt ⊢; linarith
              · rw [abs_of_neg h0] at hlt ⊢; linarith
            rcases eq_or_eq_neg_of_abs_eq habs_eq with ht_eq | ht_eq
            · rw [ht_eq]
              have hgrad_eq : huberGrad δ δ = δ := by
                simp [huberGrad, max_eq_right (by linarith : -δ ≤ δ)]
              rw [hgrad_eq]
              have hleft' : HasDerivWithinAt (huber δ) δ (Set.Icc 0 δ) δ := by
                have hd : HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) δ (Set.Icc 0 δ) δ := by
                  simpa [pow_one] using ((hasDerivAt_pow 2 δ).div_const 2).hasDerivWithinAt
                exact hd.congr (fun u hu => by simp [huber, abs_of_nonneg hu.1, hu.2])
                  (by simp [huber, abs_of_pos hδ])
              have hright' : HasDerivWithinAt (huber δ) δ (Set.Ici δ) δ := by
                have hd : HasDerivWithinAt (fun u : ℝ => δ * (u - δ / 2)) δ (Set.Ici δ) δ := by
                  simpa using (((hasDerivAt_id δ).sub_const (δ / 2)).const_mul δ).hasDerivWithinAt
                refine hd.congr (fun u hu => ?_) (by simp [huber, abs_of_pos hδ]; ring)
                simp only [Set.mem_Ici] at hu
                rcases eq_or_lt_of_le hu with rfl | hult
                · simp [huber, abs_of_pos hδ]; ring
                · simp [huber, abs_of_pos (lt_trans hδ hult), not_le.mpr hult]
              have hunion : HasDerivWithinAt (huber δ) δ (Set.Icc 0 δ ∪ Set.Ici δ) δ :=
                hleft'.union hright'
              have hnhds : Set.Icc 0 δ ∪ Set.Ici δ ∈ nhds δ := by
                refine Filter.mem_of_superset (isOpen_lt continuous_const continuous_id |>.mem_nhds hδ) ?_
                intro u hu
                simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
                rcases le_total u δ with hle | hge
                · left; exact ⟨hu.le, hle⟩
                · right; exact hge
              exact hunion.hasDerivAt hnhds
            · rw [ht_eq]
              have hgrad_eq : huberGrad δ (-δ) = -δ := by
                simp [huberGrad, min_eq_right (by linarith : -δ ≤ δ)]
              rw [hgrad_eq]
              have hleft' : HasDerivWithinAt (huber δ) (-δ) (Set.Iic (-δ)) (-δ) := by
                have hd : HasDerivWithinAt (fun u : ℝ => δ * (-u - δ / 2)) (-δ)
                    (Set.Iic (-δ)) (-δ) := by
                  simpa using (((hasDerivAt_id (-δ)).neg.sub_const (δ / 2)).const_mul δ).hasDerivWithinAt
                refine hd.congr (fun u hu => ?_)
                  (by simp [huber, abs_of_neg (neg_lt_zero.mpr hδ)]; ring)
                simp only [Set.mem_Iic] at hu
                rcases eq_or_lt_of_le hu with rfl | hult
                · simp [huber, abs_of_neg (neg_lt_zero.mpr hδ)]; ring
                · have hun : u < 0 := by linarith
                  simp [huber, abs_of_neg hun, not_le.mpr (by linarith : δ < -u)]
              have hright' : HasDerivWithinAt (huber δ) (-δ) (Set.Icc (-δ) 0) (-δ) := by
                have hd : HasDerivWithinAt (fun u : ℝ => u ^ 2 / 2) (-δ) (Set.Icc (-δ) 0) (-δ) := by
                  convert ((hasDerivAt_pow 2 (-δ)).div_const 2).hasDerivWithinAt (s := Set.Icc (-δ) 0) using 1; ring
                exact hd.congr (fun u hu => by
                  simp [huber, abs_of_nonpos hu.2, neg_le.mp hu.1])
                  (by simp [huber, abs_of_neg (neg_lt_zero.mpr hδ)])
              have hunion : HasDerivWithinAt (huber δ) (-δ) (Set.Iic (-δ) ∪ Set.Icc (-δ) 0) (-δ) :=
                hleft'.union hright'
              have hnhds : Set.Iic (-δ) ∪ Set.Icc (-δ) 0 ∈ nhds (-δ) := by
                refine Filter.mem_of_superset
                  (isOpen_lt continuous_id continuous_const |>.mem_nhds (neg_lt_zero.mpr hδ)) ?_
                intro u hu
                simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
                rcases le_total u (-δ) with hle | hge
                · left; exact hle
                · right; exact ⟨hge, hu.le⟩
              exact hunion.hasDerivAt hnhds
    have hconv : ConvexOn ℝ Set.univ (huber δ) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      have hseg : ∀ u v c d : ℝ, u ≤ v → 0 ≤ c → 0 ≤ d → c + d = 1 →
          huber δ (c * u + d * v) ≤ c * huber δ u + d * huber δ v := by
        intro u v c d huv hc hd hcd
        set z := c * u + d * v
        by_cases hc0 : c = 0
        · subst hc0; have hd1 : d = 1 := by linarith
          simp [z, hd1]
        by_cases hd0 : d = 0
        · subst hd0; have hc1 : c = 1 := by linarith
          simp [z, hc1]
        by_cases heq : u = v
        · subst heq
          have : c * u + d * u = u := by linear_combination u * hcd
          simp [z, this]; linear_combination huber δ u * hcd.symm
        have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
        have hdp : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
        have hlt : u < v := lt_of_le_of_ne huv heq
        have hvu_pos : 0 < v - u := sub_pos.mpr hlt
        have hzu_eq : z - u = d * (v - u) := by dsimp only [z]; linear_combination u * hcd
        have hvz_eq : v - z = c * (v - u) := by dsimp only [z]; linear_combination -v * hcd
        have hzu_pos : 0 < z - u := by rw [hzu_eq]; exact mul_pos hdp hvu_pos
        have hvz_pos : 0 < v - z := by rw [hvz_eq]; exact mul_pos hcp hvu_pos
        have huz : u < z := by linarith
        have hzy : z < v := by linarith
        have hcont : Continuous (huber δ) := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
        have hdiff : ∀ t, DifferentiableAt ℝ (huber δ) t := fun t => (hderiv t).differentiableAt
        obtain ⟨c₁, hc₁, hs₁⟩ := exists_deriv_eq_slope (huber δ) huz hcont.continuousOn
          (fun t _ => (hdiff t).differentiableWithinAt)
        obtain ⟨c₂, hc₂, hs₂⟩ := exists_deriv_eq_slope (huber δ) hzy hcont.continuousOn
          (fun t _ => (hdiff t).differentiableWithinAt)
        rw [(hderiv c₁).deriv] at hs₁
        rw [(hderiv c₂).deriv] at hs₂
        have hslope_le : (huber δ z - huber δ u) / (z - u) ≤ (huber δ v - huber δ z) / (v - z) := by
          rw [← hs₁, ← hs₂]; exact hgrad_mono (hc₁.2.le.trans hc₂.1.le)
        rw [hzu_eq, hvz_eq, div_le_div_iff₀ (mul_pos hdp hvu_pos) (mul_pos hcp hvu_pos)] at hslope_le
        have hscaled : (v - u) * (huber δ z - (c * huber δ u + d * huber δ v)) =
            (huber δ z - huber δ u) * (c * (v - u)) -
              (huber δ v - huber δ z) * (d * (v - u)) := by
          linear_combination -(v - u) * huber δ z * hcd
        nlinarith
      rcases le_total x y with hxy | hyx
      · simpa [smul_eq_mul] using hseg x y a b hxy ha hb hab
      · simpa [smul_eq_mul, add_comm] using hseg y x b a hyx hb ha (by linarith)
    have hlip : ∀ s t : ℝ, |huber δ s - huber δ t| ≤ δ * |s - t| := by
      intro s t
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := huber δ) (f' := huberGrad δ) (s := Set.univ) (C := δ)
        (fun x _ => (hderiv x).hasDerivWithinAt)
        (fun x _ => by simpa [Real.norm_eq_abs] using hgrad_bound x)
        convex_univ (Set.mem_univ t) (Set.mem_univ s)
      simpa [Real.norm_eq_abs] using this
    have hnn_iff : ∀ t : ℝ, 0 ≤ huber δ t ∧ (huber δ t = 0 ↔ t = 0) := by
      intro t
      by_cases h : |t| ≤ δ
      · simp only [huber, h, ↓reduceIte]
        exact ⟨by positivity, by constructor <;> intro hz <;> nlinarith⟩
      · have hgt : δ < |t| := not_le.mp h
        simp only [huber, h, ↓reduceIte]
        have hpos : 0 < δ * (|t| - δ / 2) := mul_pos hδ (by linarith)
        have hne : t ≠ 0 := by intro hz; rw [hz, abs_zero] at hgt; linarith
        exact ⟨hpos.le, ⟨fun hz => absurd hz hpos.ne', fun hz => absurd hz hne⟩⟩
    exact ⟨hderiv, hconv, hlip, hgrad_lip, hgrad_bound, hnn_iff⟩
  · -- Sample mean breakdown at `1` point
    intro n hn x i₀ M
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set S := ∑ i ∈ Finset.univ.erase i₀, x i
    let v := (n : ℝ) * (|M| + 1) - S
    refine ⟨fun i => if i = i₀ then v else x i, fun i hi => by simp [hi], ?_⟩
    have hsum : ∑ i : Fin n, (if i = i₀ then v else x i) = v + S := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp only [↓reduceIte]
      congr 1; exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
    rw [hsum, show v + S = (n : ℝ) * (|M| + 1) by dsimp only [v]; ring,
      mul_div_cancel_left₀ _ (ne_of_gt hn_pos), abs_of_pos (by positivity)]
    linarith [le_abs_self M]
  · -- Sample median existence, resilience `< (n+1)/2`, and breakdown at `(n+1)/2`
    intro n hn
    refine ⟨exists_sample_median hn, ?_, ?_⟩
    · intro x x' G R _ hR hagree hk m hm
      have hG2 : n < 2 * G.card := by
        have hle : G.card ≤ n := (Finset.card_le_univ G).trans (by simp)
        omega
      rw [abs_le]; constructor
      · by_contra hlt; push_neg at hlt
        have hsub : G ⊆ Finset.univ.filter (fun i => m < x' i) := fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hagree i hi]; linarith [(abs_le.mp (hR i hi)).1]
        have hle_d := Finset.card_le_card hsub
        have := hm.2
        omega
      · by_contra hgt; push_neg at hgt
        have hsub : G ⊆ Finset.univ.filter (fun i => x' i < m) := fun i hi => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          rw [hagree i hi]; linarith [(abs_le.mp (hR i hi)).2]
        have hle_d := Finset.card_le_card hsub
        have := hm.1
        omega
    · intro x M
      let k := (n + 1) / 2
      let B : Finset (Fin n) := Finset.univ.filter fun i => i.val < k
      let G : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i.val
      have hBcard : B.card = k := by
        have : B = (Finset.range k).attach.image fun j => ⟨j.val, by
            have := Finset.mem_range.mp j.prop; omega⟩ := by
          ext i; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i.val, hi, rfl⟩
          · rintro ⟨j, hj, rfl⟩; exact hj
        rw [this, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      have hGcard : G.card = n - k := by
        have hsum : B.card + G.card = n := by
          have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
            (p := fun i : Fin n => i.val < k)
          simpa [B, G, not_lt] using this
        omega
      let v := max (M + 1) ((∑ i : Fin n, |x i|) + 1)
      let x' : Fin n → ℝ := fun i => if i.val < k then v else x i
      refine ⟨x', G, by omega, fun i hi => by
        have : ¬(i.val < k) := by rw [Finset.mem_filter] at hi; omega
        simp [x', this], v, ?_, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
      refine ⟨?_, ?_⟩
      · have hsub : (Finset.univ.filter fun i => x' i < v) ⊆ G := fun i hi => by
          rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hlt; push_neg at hlt
          have hxi : x' i = v := by simp [x', hlt]
          linarith [hi.2]
        have := Finset.card_le_card hsub
        omega
      · have hemp : (Finset.univ.filter fun i => v < x' i) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_lt]
          by_cases hlt : i.val < k
          · simp [x', hlt]
          · simp only [x', hlt, ↓reduceIte]
            have hle_sum : x i ≤ ∑ j : Fin n, |x j| :=
              (le_abs_self (x i)).trans
                (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i))
            linarith [le_max_right (M + 1) ((∑ j : Fin n, |x j|) + 1)]
        simp [hemp]
  · -- Geometric median outlier resilience
    intro E _ _ n x G c m R _ hmaj hR hmin
    have hgood : ∀ i ∈ G, ‖m - c‖ - 2 * R ≤ ‖m - x i‖ - ‖c - x i‖ := by
      intro i hi
      have h1 : ‖m - c‖ - ‖x i - c‖ ≤ ‖m - x i‖ := by
        have := norm_sub_le (m - x i) (c - x i)
        have heq : (m - x i) - (c - x i) = m - c := by abel
        rw [heq] at this
        have hsym : ‖c - x i‖ = ‖x i - c‖ := norm_sub_rev c (x i)
        linarith
      have h2 : ‖c - x i‖ ≤ R := by rw [norm_sub_rev]; exact hR i hi
      linarith [hR i hi]
    have hbad : ∀ i ∈ Gᶜ, -‖m - c‖ ≤ ‖m - x i‖ - ‖c - x i‖ := by
      intro i _
      have := norm_sub_le (m - x i) (m - c)
      have heq : (m - x i) - (m - c) = c - x i := by abel
      rw [heq] at this; linarith
    have hsum_le : ∑ i : Fin n, (‖m - x i‖ - ‖c - x i‖) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsplit : ∑ i : Fin n, (‖m - x i‖ - ‖c - x i‖) =
        ∑ i ∈ G, (‖m - x i‖ - ‖c - x i‖) + ∑ i ∈ Gᶜ, (‖m - x i‖ - ‖c - x i‖) :=
      (Finset.sum_add_sum_compl G _).symm
    have hlb : (G.card : ℝ) * (‖m - c‖ - 2 * R) + (Gᶜ.card : ℝ) * (-‖m - c‖) ≤ 0 := by
      calc (G.card : ℝ) * (‖m - c‖ - 2 * R) + (Gᶜ.card : ℝ) * (-‖m - c‖)
          = ∑ _i ∈ G, (‖m - c‖ - 2 * R) + ∑ _i ∈ Gᶜ, (-‖m - c‖) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        _ ≤ ∑ i ∈ G, (‖m - x i‖ - ‖c - x i‖) + ∑ i ∈ Gᶜ, (‖m - x i‖ - ‖c - x i‖) :=
            add_le_add (Finset.sum_le_sum hgood) (Finset.sum_le_sum hbad)
        _ ≤ 0 := by rw [← hsplit]; exact hsum_le
    have hGc : (Gᶜ.card : ℝ) = (n : ℝ) - (G.card : ℝ) := by
      have : G.card + Gᶜ.card = n := by simpa using Finset.card_add_card_compl G
      have : (G.card : ℝ) + (Gᶜ.card : ℝ) = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hGc] at hlb
    have hden : (0 : ℝ) < 2 * (G.card : ℝ) - (n : ℝ) := by
      have : (n : ℝ) < 2 * (G.card : ℝ) := by exact_mod_cast hmaj
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    nlinarith

/-! ## Section 4: Blackwell Approachability & Hart–Mas-Colell Regret Matching -/

/-- One-step projection distance inequality derived from the projection variational inequality. -/
private lemma proj_dist_sq_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} {proj : E → E}
    (hVI : ∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0)
    (z : E) {s : E} (hs : s ∈ S) :
    ‖z - proj z‖ ^ 2 ≤ ‖z - s‖ ^ 2 := by
  have heq : z - s = (z - proj z) + (proj z - s) := by abel
  rw [heq, norm_add_sq_real]
  have hcross : 0 ≤ -⟪z - proj z, s - proj z⟫ := neg_nonneg.mpr ((hVI z).2 s hs)
  have hflip : ⟪z - proj z, proj z - s⟫ = -⟪z - proj z, s - proj z⟫ := by
    rw [show proj z - s = -(s - proj z) by abel, inner_neg_right]
  rw [hflip]
  linarith [sq_nonneg ‖proj z - s‖]

/-- **Theorem 4: General Blackwell Approachability (`D / √T` in ANY Real Inner Product Space `E`)
& Hart–Mas-Colell Regret Matching (`L √(d / T)` External Regret).** -/
theorem blackwell_approachability_and_regret_matching :
    -- (1) General bounded convex-set Blackwell approachability (`D / √T`)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ∀ s ∈ S, ‖v t - s‖ ≤ D) →
      (∀ t : ℕ, 1 ≤ t →
        let m_t := (t : ℝ)⁻¹ • ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪m_t - proj m_t, v t⟫ ≤ ⟪m_t - proj m_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    -- (2) Sharp convex-cone Blackwell approachability (`D / √T` with `‖v_t‖ ≤ D`)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (S : Set E) (proj : E → E) (v : ℕ → E) (D : ℝ),
      (0 : E) ∈ S →
      (∀ s ∈ S, ∀ c : ℝ, 0 ≤ c → c • s ∈ S) →
      (∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0) →
      0 ≤ D →
      (∀ t : ℕ, ‖v t‖ ≤ D) →
      (∀ t : ℕ,
        let S_t := ∑ r ∈ Finset.range t, v r
        ∃ s_t ∈ S, ⟪S_t - proj S_t, v t⟫ ≤ ⟪S_t - proj S_t, s_t⟫) →
      ∀ T : ℕ, 1 ≤ T →
        let m_T := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
        ‖m_T - proj m_T‖ ≤ D / Real.sqrt (T : ℝ)) ∧
    -- (3) Hart–Mas-Colell Regret Matching `L √(d / T)` external regret on `(-∞, 0]^d`
    (∀ {d : ℕ} (hd : 0 < d) (ℓ : ℕ → Fin d → ℝ) (p : ℕ → Fin d → ℝ) (L : ℝ),
      0 ≤ L →
      (∀ t i, 0 ≤ ℓ t i ∧ ℓ t i ≤ L) →
      (∀ t, (∀ i, 0 ≤ p t i) ∧ (∑ i : Fin d, p t i = 1) ∧
        (let R : Fin d → ℝ := fun i =>
          max 0 (∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i))
         0 < ∑ i : Fin d, R i → ∀ i, p t i = R i / ∑ j : Fin d, R j)) →
      ∀ T : ℕ, 1 ≤ T → ∀ iStar : Fin d,
        ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
          ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ) ≤
            L * Real.sqrt ((d : ℝ) / (T : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) General convex-set Blackwell approachability
    intro E _ _ S proj v D hVI hD hdiam hblack T hT
    let sumV : ℕ → E := fun t => ∑ r ∈ Finset.range t, v r
    let avgV : ℕ → E := fun t => (t : ℝ)⁻¹ • sumV t
    have hrec : ∀ t : ℕ, 1 ≤ t →
        ‖sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV (t + 1))‖ ^ 2 ≤
          ‖sumV t - (t : ℝ) • proj (avgV t)‖ ^ 2 + D ^ 2 := by
      intro t ht
      have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
      have ht1_pos : (0 : ℝ) < (t + 1 : ℕ) := by positivity
      have hmin : ‖avgV (t + 1) - proj (avgV (t + 1))‖ ^ 2 ≤
          ‖avgV (t + 1) - proj (avgV t)‖ ^ 2 :=
        proj_dist_sq_le hVI (avgV (t + 1)) (hVI (avgV t)).1
      have hscale : ‖sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV (t + 1))‖ ^ 2 ≤
          ‖sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV t)‖ ^ 2 := by
        have h1 : sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV (t + 1)) =
            ((t + 1 : ℕ) : ℝ) • (avgV (t + 1) - proj (avgV (t + 1))) := by
          simp only [avgV, smul_sub, smul_smul]; rw [mul_inv_cancel₀ (ne_of_gt ht1_pos), one_smul]
        have h2 : sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV t) =
            ((t + 1 : ℕ) : ℝ) • (avgV (t + 1) - proj (avgV t)) := by
          simp only [avgV, smul_sub, smul_smul]; rw [mul_inv_cancel₀ (ne_of_gt ht1_pos), one_smul]
        rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg ht1_pos.le, mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
      obtain ⟨s_t, hs_t, hbt⟩ := hblack t ht
      have hvi_t : ⟪avgV t - proj (avgV t), s_t - proj (avgV t)⟫ ≤ 0 := (hVI (avgV t)).2 s_t hs_t
      have hinner_avg : ⟪avgV t - proj (avgV t), v t - proj (avgV t)⟫ ≤ 0 := by
        rw [inner_sub_right] at hvi_t ⊢; linarith
      have hinner : ⟪sumV t - (t : ℝ) • proj (avgV t), v t - proj (avgV t)⟫ ≤ 0 := by
        have heq : sumV t - (t : ℝ) • proj (avgV t) = (t : ℝ) • (avgV t - proj (avgV t)) := by
          simp [avgV, smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos)]
        rw [heq, real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le hinner_avg
      have hsplit : sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV t) =
          (sumV t - (t : ℝ) • proj (avgV t)) + (v t - proj (avgV t)) := by
        simp only [sumV, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      have hstep : ‖sumV (t + 1) - ((t + 1 : ℕ) : ℝ) • proj (avgV t)‖ ^ 2 ≤
          ‖sumV t - (t : ℝ) • proj (avgV t)‖ ^ 2 + D ^ 2 := by
        rw [hsplit, norm_add_sq_real]
        have hbn : ‖v t - proj (avgV t)‖ ^ 2 ≤ D ^ 2 := by
          nlinarith [hdiam t (proj (avgV t)) (hVI (avgV t)).1, norm_nonneg (v t - proj (avgV t))]
        linarith
      exact hscale.trans hstep
    have hind : ∀ t : ℕ, 1 ≤ t →
        ‖sumV t - (t : ℝ) • proj (avgV t)‖ ^ 2 ≤ (t : ℝ) * D ^ 2 := by
      intro t ht
      induction t with
      | zero => omega
      | succ s ih =>
        cases s with
        | zero =>
          simp only [Nat.reduceAdd, Nat.cast_one, one_mul, one_smul]
          have hsum1 : sumV 1 = v 0 := by simp [sumV]
          have havg1 : avgV 1 = v 0 := by simp [avgV, sumV]
          rw [hsum1, havg1]
          nlinarith [hdiam 0 (proj (v 0)) (hVI (v 0)).1, norm_nonneg (v 0 - proj (v 0))]
        | succ r =>
          have hr1 := hrec (r + 1) (by omega)
          have hih := ih (by omega)
          push_cast at hr1 hih ⊢; linarith
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hsq : ‖avgV T - proj (avgV T)‖ ^ 2 ≤ D ^ 2 / (T : ℝ) := by
      have h1 : sumV T - (T : ℝ) • proj (avgV T) = (T : ℝ) • (avgV T - proj (avgV T)) := by
        simp [avgV, smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hT_pos)]
      have hb := hind T hT
      rw [h1, norm_smul, Real.norm_of_nonneg hT_pos.le, mul_pow] at hb
      rw [le_div_iff₀ hT_pos]
      nlinarith
    calc ‖avgV T - proj (avgV T)‖
        = Real.sqrt (‖avgV T - proj (avgV T)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D ^ 2 / (T : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = D / Real.sqrt (T : ℝ) := by rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD]
  · -- (2) Sharp convex-cone Blackwell approachability
    intro E _ _ S proj v D h0S hcone hVI hD hnorm hblack T hT
    let sumV : ℕ → E := fun t => ∑ r ∈ Finset.range t, v r
    have hcone_orth : ∀ z : E, ⟪z - proj z, proj z⟫ = 0 := fun z => by
      have h1 := (hVI z).2 0 h0S
      have h2 := (hVI z).2 ((2 : ℝ) • proj z) (hcone (proj z) (hVI z).1 2 (by norm_num))
      rw [zero_sub, inner_neg_right] at h1
      rw [show (2 : ℝ) • proj z - proj z = proj z by module] at h2
      linarith
    have hind : ∀ t : ℕ, ‖sumV t - proj (sumV t)‖ ^ 2 ≤ (t : ℝ) * D ^ 2 := by
      intro t
      induction t with
      | zero =>
        have hsum0 : sumV 0 = 0 := by simp [sumV]
        have hproj0 : proj 0 = 0 := by
          have h0 := hcone_orth 0; rw [zero_sub, inner_neg_left] at h0
          have h0' : ⟪proj 0, proj 0⟫ = 0 := by linarith
          exact inner_self_eq_zero.mp h0'
        simp [hsum0, hproj0]
      | succ t ih =>
        have hmin : ‖sumV (t + 1) - proj (sumV (t + 1))‖ ^ 2 ≤
            ‖sumV (t + 1) - proj (sumV t)‖ ^ 2 :=
          proj_dist_sq_le hVI (sumV (t + 1)) (hVI (sumV t)).1
        obtain ⟨s_t, hs_t, hbt⟩ := hblack t
        have hvi_s : ⟪sumV t - proj (sumV t), s_t⟫ ≤ 0 := by
          have := (hVI (sumV t)).2 s_t hs_t
          rw [inner_sub_right, hcone_orth (sumV t), sub_zero] at this; exact this
        have hsplit : sumV (t + 1) - proj (sumV t) = (sumV t - proj (sumV t)) + v t := by
          simp [sumV, Finset.sum_range_succ]; abel
        rw [hsplit, norm_add_sq_real] at hmin
        have hv2 : ‖v t‖ ^ 2 ≤ D ^ 2 := by nlinarith [hnorm t, norm_nonneg (v t)]
        push_cast; linarith
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have hproj_scale : (T : ℝ) • proj ((T : ℝ)⁻¹ • sumV T) = proj (sumV T) := by
      -- For any cone `S`, `proj(c • z) = c • proj z` for `c > 0`
      set c := (T : ℝ)⁻¹
      have hc_pos : 0 < c := inv_pos.mpr hT_pos
      have hmem1 : c • proj (sumV T) ∈ S := hcone _ (hVI (sumV T)).1 c hc_pos.le
      have hmem2 : (T : ℝ) • proj (c • sumV T) ∈ S := hcone _ (hVI (c • sumV T)).1 (T : ℝ) hT_pos.le
      have h1 := proj_dist_sq_le hVI (c • sumV T) hmem1
      have h2 := proj_dist_sq_le hVI (sumV T) hmem2
      have hnorm_eq : ‖c • sumV T - c • proj (sumV T)‖ ^ 2 =
          c ^ 2 * ‖sumV T - proj (sumV T)‖ ^ 2 := by
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
      have hnorm_eq2 : ‖c • sumV T - proj (c • sumV T)‖ ^ 2 =
          c ^ 2 * ‖sumV T - (T : ℝ) • proj (c • sumV T)‖ ^ 2 := by
        have : c • sumV T - proj (c • sumV T) = c • (sumV T - (T : ℝ) • proj (c • sumV T)) := by
          rw [smul_sub, smul_smul, show c * (T : ℝ) = 1 from inv_mul_cancel₀ (ne_of_gt hT_pos), one_smul]
        rw [this, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow]
      have hdist_eq : ‖sumV T - (T : ℝ) • proj (c • sumV T)‖ ^ 2 =
          ‖sumV T - proj (sumV T)‖ ^ 2 := by
        have hle1 : ‖sumV T - (T : ℝ) • proj (c • sumV T)‖ ^ 2 ≤ ‖sumV T - proj (sumV T)‖ ^ 2 := by
          rw [hnorm_eq, hnorm_eq2] at h1
          exact le_of_mul_le_mul_left h1 (pow_pos hc_pos 2)
        exact le_antisymm hle1 h2
      have hvi_eq : ⟪sumV T - proj (sumV T), (T : ℝ) • proj (c • sumV T) - proj (sumV T)⟫ ≤ 0 :=
        (hVI (sumV T)).2 _ hmem2
      have hpyth : ‖sumV T - (T : ℝ) • proj (c • sumV T)‖ ^ 2 =
          ‖sumV T - proj (sumV T)‖ ^ 2 +
            2 * ⟪sumV T - proj (sumV T), proj (sumV T) - (T : ℝ) • proj (c • sumV T)⟫ +
            ‖proj (sumV T) - (T : ℝ) • proj (c • sumV T)‖ ^ 2 := by
        have : sumV T - (T : ℝ) • proj (c • sumV T) =
            (sumV T - proj (sumV T)) + (proj (sumV T) - (T : ℝ) • proj (c • sumV T)) := by abel
        rw [this, norm_add_sq_real]
      have hflip : ⟪sumV T - proj (sumV T), proj (sumV T) - (T : ℝ) • proj (c • sumV T)⟫ =
          -⟪sumV T - proj (sumV T), (T : ℝ) • proj (c • sumV T) - proj (sumV T)⟫ := by
        rw [show proj (sumV T) - (T : ℝ) • proj (c • sumV T) =
          -((T : ℝ) • proj (c • sumV T) - proj (sumV T)) by abel, inner_neg_right]
      have hzero : ‖proj (sumV T) - (T : ℝ) • proj (c • sumV T)‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖proj (sumV T) - (T : ℝ) • proj (c • sumV T)‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))).symm
    have hsq : ‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖ ^ 2 ≤ D ^ 2 / (T : ℝ) := by
      have heq : (T : ℝ) • ((T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)) =
          sumV T - proj (sumV T) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ (ne_of_gt hT_pos), one_smul, hproj_scale]
      have hb := hind T
      rw [← heq, norm_smul, Real.norm_of_nonneg hT_pos.le, mul_pow] at hb
      rw [le_div_iff₀ hT_pos]; nlinarith
    calc ‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖
        = Real.sqrt (‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (D ^ 2 / (T : ℝ)) := Real.sqrt_le_sqrt hsq
      _ = D / Real.sqrt (T : ℝ) := by rw [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD]
  · -- (3) Hart–Mas-Colell Regret Matching (direct corollary on `(-∞, 0]^d`!)
    intro d hd ℓ p L hL hℓ hp T hT iStar
    let S : Set (EuclideanSpace ℝ (Fin d)) := {z | ∀ i, z i ≤ 0}
    let proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z => (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => min (z i) 0
    let v : ℕ → EuclideanSpace ℝ (Fin d) := fun t =>
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => (∑ j : Fin d, p t j * ℓ t j) - ℓ t i
    have hcone : ∀ s ∈ S, ∀ c : ℝ, 0 ≤ c → c • s ∈ S := fun s hs c hc i =>
      mul_nonpos_of_nonneg_of_nonpos hc (hs i)
    have hVI : ∀ z, proj z ∈ S ∧ ∀ s ∈ S, ⟪z - proj z, s - proj z⟫ ≤ 0 := fun z => by
      refine ⟨fun i => min_le_right _ _, fun s hs => ?_⟩
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      refine Finset.sum_nonpos fun i _ => ?_
      change (s i - min (z i) 0) * (z i - min (z i) 0) ≤ 0
      rcases le_total (z i) 0 with hzi | hzi
      · simp [min_eq_left hzi]
      · rw [min_eq_right hzi, sub_zero, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (hs i) hzi
    have hnorm : ∀ t, ‖v t‖ ≤ L * Real.sqrt (d : ℝ) := fun t => by
      have hsq : ‖v t‖ ^ 2 ≤ (L * Real.sqrt (d : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ i : Fin d, ‖(v t) i‖ ^ 2
            ≤ ∑ _i : Fin d, L ^ 2 := Finset.sum_le_sum fun i _ => by
              have havg_nn : 0 ≤ ∑ j : Fin d, p t j * ℓ t j :=
                Finset.sum_nonneg fun j _ => mul_nonneg ((hp t).1 j) (hℓ t j).1
              have havg_le : ∑ j : Fin d, p t j * ℓ t j ≤ L := by
                calc ∑ j : Fin d, p t j * ℓ t j
                    ≤ ∑ j : Fin d, p t j * L :=
                      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hℓ t j).2 ((hp t).1 j)
                  _ = (∑ j : Fin d, p t j) * L := (Finset.sum_mul _ _ _).symm
                  _ = L := by rw [(hp t).2.1, one_mul]
              have habs : |(v t) i| ≤ L := by
                change |(∑ j : Fin d, p t j * ℓ t j) - ℓ t i| ≤ L
                rw [abs_le]; constructor <;> linarith [(hℓ t i).1, (hℓ t i).2]
              simpa [Real.norm_eq_abs, sq_abs] using
                (sq_le_sq' (by linarith [neg_abs_le ((v t) i)]) (le_trans (le_abs_self _) habs))
          _ = L ^ 2 * (d : ℝ) := by simp [mul_comm]
      nlinarith [norm_nonneg (v t), mul_nonneg hL (Real.sqrt_nonneg (d : ℝ))]
    have hblack : ∀ t, ∃ s_t ∈ S,
        ⟪(∑ r ∈ Finset.range t, v r) - proj (∑ r ∈ Finset.range t, v r), v t⟫ ≤
          ⟪(∑ r ∈ Finset.range t, v r) - proj (∑ r ∈ Finset.range t, v r), s_t⟫ := by
      intro t
      refine ⟨0, fun _ => le_rfl, ?_⟩
      rw [inner_zero_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      let R : Fin d → ℝ := fun i =>
        max 0 (∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i))
      have hcoord : ∀ i : Fin d,
          ((∑ r ∈ Finset.range t, v r) - proj (∑ r ∈ Finset.range t, v r)) i = R i := by
        intro i
        change (∑ r ∈ Finset.range t, v r) i - min ((∑ r ∈ Finset.range t, v r) i) 0 = R i
        have hsumi : (∑ r ∈ Finset.range t, v r) i =
            ∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i) := by
          simp [v]
        rw [hsumi]
        dsimp only [R]
        rcases le_total (∑ r ∈ Finset.range t, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r i)) 0 with h | h
        · rw [min_eq_left h, max_eq_left h, sub_self]
        · rw [min_eq_right h, max_eq_right h, sub_zero]
      have hsum_eq : ∑ i : Fin d, (v t) i *
          ((∑ r ∈ Finset.range t, v r) - proj (∑ r ∈ Finset.range t, v r)) i =
          ∑ i : Fin d, R i * ((∑ j : Fin d, p t j * ℓ t j) - ℓ t i) :=
        Finset.sum_congr rfl fun i _ => by rw [hcoord i]; change ((∑ j : Fin d, p t j * ℓ t j) - ℓ t i) * R i = _; ring
      rw [hsum_eq]
      have hR_nn : ∀ i, 0 ≤ R i := fun i => le_max_left _ _
      by_cases hpos : 0 < ∑ i : Fin d, R i
      · have hpm := (hp t).2.2 hpos
        have hterm : ∑ i : Fin d, R i * ((∑ j : Fin d, p t j * ℓ t j) - ℓ t i) =
            (∑ j : Fin d, R j) *
              ∑ i : Fin d, p t i * ((∑ j : Fin d, p t j * ℓ t j) - ℓ t i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, hpm i, mul_div_cancel₀ _ (ne_of_gt hpos)]
        rw [hterm]
        have hzero : ∑ i : Fin d, p t i * ((∑ j : Fin d, p t j * ℓ t j) - ℓ t i) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp t).2.1, one_mul,
            sub_self]
        rw [hzero, mul_zero]
      · have hR0 : ∀ i, R i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hR_nn j)).mp
            (le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun j _ => hR_nn j)) i (Finset.mem_univ i)
        simp [hR0]
    -- Apply our cone Blackwell theorem directly!
    have hbw : ‖(T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r -
        proj ((T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r)‖ ≤
        L * Real.sqrt (d : ℝ) / Real.sqrt (T : ℝ) := by
      let sumV : ℕ → EuclideanSpace ℝ (Fin d) := fun t => ∑ r ∈ Finset.range t, v r
      -- Reuse Theorem 4(2) inductively? Wait: directly invoke a 10-line cone proof avoids circularity!
      have hind : ∀ t : ℕ, ‖sumV t - proj (sumV t)‖ ^ 2 ≤
          (t : ℝ) * (L * Real.sqrt (d : ℝ)) ^ 2 := by
        intro t; induction t with
        | zero =>
          have h0 : sumV 0 - proj (sumV 0) = 0 := by ext i; simp [sumV, proj]
          simp [h0]
        | succ t ih =>
          have hmin := proj_dist_sq_le hVI (sumV (t + 1)) (hVI (sumV t)).1
          obtain ⟨s_t, hs_t, hbt⟩ := hblack t
          have h0_orth : ⟪sumV t - proj (sumV t), proj (sumV t)⟫ = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, star_trivial]
            refine Finset.sum_eq_zero fun i _ => ?_
            change min ((sumV t) i) 0 * ((sumV t) i - min ((sumV t) i) 0) = 0
            rcases le_total ((sumV t) i) 0 with h | h <;> simp [h]
          have hvi_s : ⟪sumV t - proj (sumV t), s_t⟫ ≤ 0 := by
            have := (hVI (sumV t)).2 s_t hs_t
            rw [inner_sub_right, h0_orth, sub_zero] at this; exact this
          have hsplit : sumV (t + 1) - proj (sumV t) = (sumV t - proj (sumV t)) + v t := by
            simp [sumV, Finset.sum_range_succ]; abel
          rw [hsplit, norm_add_sq_real] at hmin
          have hv2 : ‖v t‖ ^ 2 ≤ (L * Real.sqrt (d : ℝ)) ^ 2 := by
            nlinarith [hnorm t, norm_nonneg (v t), mul_nonneg hL (Real.sqrt_nonneg (d : ℝ))]
          push_cast; linarith
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      have hscale : (T : ℝ) • ((T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)) =
          sumV T - proj (sumV T) := by
        ext i
        change (T : ℝ) * ((T : ℝ)⁻¹ * (sumV T) i - min ((T : ℝ)⁻¹ * (sumV T) i) 0) =
          (sumV T) i - min ((sumV T) i) 0
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hT_pos), one_mul]
        congr 1
        rcases le_total ((sumV T) i) 0 with h | h
        · rw [min_eq_left (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hT_pos).le h),
            min_eq_left h, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hT_pos), one_mul]
        · rw [min_eq_right (mul_nonneg (inv_pos.mpr hT_pos).le h), min_eq_right h, mul_zero]
      have hsq : ‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖ ^ 2 ≤
          (L * Real.sqrt (d : ℝ)) ^ 2 / (T : ℝ) := by
        have hb := hind T
        rw [← hscale, norm_smul, Real.norm_of_nonneg hT_pos.le, mul_pow] at hb
        rw [le_div_iff₀ hT_pos]; nlinarith
      calc ‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖
          = Real.sqrt (‖(T : ℝ)⁻¹ • sumV T - proj ((T : ℝ)⁻¹ • sumV T)‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt ((L * Real.sqrt (d : ℝ)) ^ 2 / (T : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = L * Real.sqrt (d : ℝ) / Real.sqrt (T : ℝ) := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    set mT := (T : ℝ)⁻¹ • ∑ r ∈ Finset.range T, v r
    have hcoord_le : ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
        ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ) ≤ (mT - proj mT) iStar := by
      have hmTi : mT iStar = ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
          ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ) := by
        have h1 : mT iStar = (T : ℝ)⁻¹ * (∑ r ∈ Finset.range T, (v r) iStar) := by simp [mT]
        rw [h1]
        change (T : ℝ)⁻¹ * (∑ r ∈ Finset.range T, ((∑ j : Fin d, p r j * ℓ r j) - ℓ r iStar)) = _
        rw [Finset.sum_sub_distrib, inv_mul_eq_div]
      rw [← hmTi]
      change mT iStar ≤ mT iStar - min (mT iStar) 0
      linarith [min_le_right (mT iStar) 0]
    have hle_norm : (mT - proj mT) iStar ≤ ‖mT - proj mT‖ := by
      have hsq : ((mT - proj mT) iStar) ^ 2 ≤ ‖mT - proj mT‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun i => ‖(mT - proj mT) i‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ iStar)
      nlinarith [norm_nonneg (mT - proj mT)]
    calc ((∑ r ∈ Finset.range T, ∑ j : Fin d, p r j * ℓ r j) -
            ∑ r ∈ Finset.range T, ℓ r iStar) / (T : ℝ)
        ≤ (mT - proj mT) iStar := hcoord_le
      _ ≤ ‖mT - proj mT‖ := hle_norm
      _ ≤ L * Real.sqrt (d : ℝ) / Real.sqrt (T : ℝ) := hbw
      _ = L * Real.sqrt ((d : ℝ) / (T : ℝ)) := by rw [mul_div_assoc, Real.sqrt_div (Nat.cast_nonneg d)]

/-! ## Section 5: Concrete Witnesses (`O54`) -/

/-- **Theorem 5: Concrete Witnesses for `O54` (`CG`, `Kaczmarz`, `Alt-Proj`, `Huber`, `Median`,
`Geometric Median`, & `Regret Matching`).** -/
theorem kaczmarz_cg_huber_blackwell_o54_witness :
    -- (1) `2 × 2` SPD `diag(1, 4)` (`κ = 4`): CG exact in 2 steps & Chebyshev `2/3` at `t = 1`
    (let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
     let b : Fin 2 → ℝ := ![1, 4]
     let xstar : Fin 2 → ℝ := ![1, 1]
     (cgIter A b 0 2).x = xstar ∧
     2 * ((Real.sqrt (4 / 1) - 1) / (Real.sqrt (4 / 1) + 1)) ^ 1 = (2 : ℝ) / 3 ∧
     Real.sqrt (aNormSq A ((cgIter A b 0 1).x - xstar)) <
       (2 / 3) * Real.sqrt (aNormSq A (0 - xstar))) ∧
    -- (2) `2 × 2` `I₂` Kaczmarz rate `1/2` & exact `π/3` Friedrichs-angle equality `(1/2)^(2t-1)`
    (let A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
     (∀ T : ℕ, rkExpect A ![1, 1] (fun _ => 1 / 2) ![1, 1] T 0 ≤ (1 / 2 : ℝ) ^ T * 2) ∧
     (∀ t : ℕ, 1 ≤ t →
       let M : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]}
       let N : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
         Submodule.span ℝ {(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]}
       let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
       let eN : EuclideanSpace ℝ (Fin 2) :=
         (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]
       let PM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
         { toFun := fun x => ⟪x, e1⟫ • e1
           map_add' := fun x y => by rw [inner_add_left, add_smul]
           map_smul' := fun c x => by simp [real_inner_smul_left, mul_smul] }
       let PN : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
         { toFun := fun x => ⟪x, eN⟫ • eN
           map_add' := fun x y => by rw [inner_add_left, add_smul]
           map_smul' := fun c x => by simp [real_inner_smul_left, mul_smul] }
       ‖(PN ∘ PM)^[t] e1‖ = (1 / 2 : ℝ) ^ (2 * t - 1))) ∧
    -- (3) Huber `δ = 1` knot derivative `1` at `t = 1`, `n = 3` median resilience & geom-median `≤ 4`
    (huber 1 1 = 1 / 2 ∧ huber 1 3 = 5 / 2 ∧ HasDerivAt (huber 1) 1 1 ∧
      IsSampleMedian ![0, 0, 1000] 0 ∧ IsSampleMedian ![0, 1000, 1000] 1000 ∧
      (2 * (2 : ℝ) / (2 * 2 - 3)) * 1 = 4) ∧
    -- (4) Regret Matching `d = 2, L = 1, T = 100`: bound `√2 / 10`
    ((1 : ℝ) * Real.sqrt ((2 : ℝ) / 100) = Real.sqrt 2 / 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) CG witness
    set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    set b : Fin 2 → ℝ := ![1, 4]
    set xstar : Fin 2 → ℝ := ![1, 1]
    have hAsym : A.IsSymm := Matrix.isSymm_diagonal _
    have hApd : ∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < aNormSq A v := fun v hv => by
      have hpos : 0 < dotProduct v v := dotProduct_self_pos hv
      simp only [aNormSq, A, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hpos ⊢
      nlinarith
    have hxstar : A.mulVec xstar = b := by
      ext i; fin_cases i <;> simp [A, b, xstar, Matrix.mulVec_diagonal]
    have hcg := conjugate_gradient_krylov_and_chebyshev hAsym hApd b 0 xstar hxstar
    refine ⟨hcg.2.2.1.2, ?_, ?_⟩
    · norm_num
    · have h0 : aNormSq A (0 - xstar) = 5 := by
        simp [aNormSq, A, xstar, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        norm_num
      have hx1 : (cgIter A b 0 1).x = ![17 / 65, 68 / 65] := by
        have hstep : cgIter A b 0 1 = cgStep A (cgIter A b 0 0) := rfl
        have hr0 : (cgIter A b 0 0).r = b := by simp [cgIter, b]
        have hr0_ne : (cgIter A b 0 0).r ≠ 0 := fun hz => by
          have := congrFun hz 0; simp [hr0, b] at this
        have hα : dotProduct (cgIter A b 0 0).r (cgIter A b 0 0).r /
            aInner A (cgIter A b 0 0).p (cgIter A b 0 0).p = 17 / 65 := by
          simp [cgIter, b, A, aInner, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
          norm_num
        rw [hstep, cgStep, if_neg hr0_ne]
        dsimp only
        rw [hα]
        ext i; fin_cases i <;> simp [cgIter, b] <;> norm_num
      have h1 : aNormSq A ((cgIter A b 0 1).x - xstar) = 36 / 65 := by
        rw [hx1]
        simp [aNormSq, A, xstar, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        norm_num
      rw [h0, h1]
      have hsq : 36 / 65 < ((2 / 3 : ℝ) * Real.sqrt 5) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]; norm_num
      calc Real.sqrt (36 / 65)
          < Real.sqrt (((2 / 3 : ℝ) * Real.sqrt 5) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
        _ = (2 / 3) * Real.sqrt 5 := Real.sqrt_sq (by positivity)
  · -- (2) Kaczmarz & exact `π/3` alternating projection equality
    constructor
    · intro T
      set A : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0
      have h := (randomized_kaczmarz_and_alt_proj.1 A ![1, 1] ![1, 1] 0 1 (by norm_num)
        (fun i => by fin_cases i <;> simp [A, dotProduct])
        (fun i => by fin_cases i <;> simp [A, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one])
        (by
          have h0 : A 0 = ![1, 0] := by ext j; fin_cases j <;> simp [A]
          have h1 : A 1 = ![0, 1] := by ext j; fin_cases j <;> simp [A]
          have : (0 : Fin 2 → ℝ) - ![1, 1] = (-1 : ℝ) • A 0 + (-1 : ℝ) • A 1 := by
            ext j; fin_cases j <;> simp [h0, h1]
          rw [this]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (by norm_num)
        (fun v _ => by simp [A, dotProduct]; ring_nf; linarith)).2.2 T
      have hprob : (fun i : Fin 2 => dotProduct (A i) (A i) /
          ∑ j : Fin 2, dotProduct (A j) (A j)) = fun _ => 1 / 2 := by
        ext i; fin_cases i <;> simp [A, dotProduct]
      have hfrob : ∑ j : Fin 2, dotProduct (A j) (A j) = 2 := by
        simp [A, dotProduct]
      have hd0 : dotProduct ((0 : Fin 2 → ℝ) - ![1, 1]) (0 - ![1, 1]) = 2 := by
        simp [dotProduct, Fin.sum_univ_two]; norm_num
      have hrew : rkExpect A ![1, 1] (fun i : Fin 2 => dotProduct (A i) (A i) /
          ∑ j : Fin 2, dotProduct (A j) (A j)) ![1, 1] T 0 =
          rkExpect A ![1, 1] (fun _ => 1 / 2) ![1, 1] T 0 := by rw [hprob]
      rw [hrew, hfrob, hd0] at h
      norm_num at h
      exact h
    · intro t ht
      let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
      let eN : EuclideanSpace ℝ (Fin 2) :=
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, Real.sqrt 3 / 2]
      let PM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun x => ⟪x, e1⟫ • e1
          map_add' := fun x y => by rw [inner_add_left, add_smul]
          map_smul' := fun c x => by simp [real_inner_smul_left, mul_smul] }
      let PN : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun x => ⟪x, eN⟫ • eN
          map_add' := fun x y => by rw [inner_add_left, add_smul]
          map_smul' := fun c x => by simp [real_inner_smul_left, mul_smul] }
      have he1_norm : ‖e1‖ = 1 := by
        have hsq : ‖e1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [e1, Fin.sum_univ_two]
        nlinarith [norm_nonneg e1]
      have heN_norm : ‖eN‖ = 1 := by
        have hsq : ‖eN‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [eN, Fin.sum_univ_two]
          rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        nlinarith [norm_nonneg eN]
      have hinner1N : ⟪e1, eN⟫ = 1 / 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [e1, eN, dotProduct, Fin.sum_univ_two]
      have hinnerN1 : ⟪eN, e1⟫ = 1 / 2 := by rw [real_inner_comm, hinner1N]
      have he1_self : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm, one_pow]
      have heN_self : ⟪eN, eN⟫ = 1 := by rw [real_inner_self_eq_norm_sq, heN_norm, one_pow]
      have hiter : ∀ s : ℕ, (PN ∘ PM)^[s + 1] e1 = ((1 / 2 : ℝ) ^ (2 * s + 1)) • eN := by
        intro s; induction s with
        | zero =>
          change ⟪⟪e1, e1⟫ • e1, eN⟫ • eN = ((1 / 2 : ℝ) ^ 1) • eN
          rw [he1_self, one_smul, hinner1N, pow_one]
        | succ s ih =>
          rw [Function.iterate_succ_apply', Function.comp_apply, ih]
          change ⟪⟪((1 / 2 : ℝ) ^ (2 * s + 1)) • eN, e1⟫ • e1, eN⟫ • eN = _
          rw [real_inner_smul_left, real_inner_smul_left, hinnerN1, hinner1N]
          ring_nf
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht)
      dsimp only
      rw [show (PN ∘ PM)^[s + 1] e1 = ((1 / 2 : ℝ) ^ (2 * s + 1)) • eN from hiter s,
        norm_smul, Real.norm_of_nonneg (by positivity), heN_norm, mul_one]
      congr 1; omega
  · -- (3) Huber, Median & Geometric Median witnesses
    have hhub := huber_median_and_geometric_median_breakdown.1 (δ := 1) one_pos
    have hd1 : HasDerivAt (huber 1) 1 1 := by
      have := hhub.1 1; simpa [huberGrad] using this
    refine ⟨by norm_num [huber], by norm_num [huber], hd1, ?_, ?_, by norm_num⟩
    · constructor
      · have : (Finset.univ.filter fun i : Fin 3 => (![0, 0, 1000] : Fin 3 → ℝ) i < 0) = ∅ := by
          ext i; fin_cases i <;> simp
        simp [this]
      · have : (Finset.univ.filter fun i : Fin 3 => 0 < (![0, 0, 1000] : Fin 3 → ℝ) i) = {2} := by
          ext i; fin_cases i <;> simp
        simp [this]
    · constructor
      · have : (Finset.univ.filter fun i : Fin 3 => (![0, 1000, 1000] : Fin 3 → ℝ) i < 1000) = {0} := by
          ext i; fin_cases i <;> simp
        simp [this]
      · have : (Finset.univ.filter fun i : Fin 3 => 1000 < (![0, 1000, 1000] : Fin 3 → ℝ) i) = ∅ := by
          ext i; fin_cases i <;> simp
        simp [this]
  · -- (4) Regret Matching numerical bound
    rw [one_mul, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]

end TheoryLab.NNSubRiemannian.O54
