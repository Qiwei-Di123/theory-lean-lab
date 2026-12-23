import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.C01MatrixFactorization

/-!
# C02: Matrix Factorization `Φ(W₁, W₂) = W₂ W₁` — Exact Lyapunov Holonomy Equation

Formalizes Conjecture **C02** from `topics/01_nn_subriemannian/CONJECTURES.md`:
1. Defines the horizontal Lie bracket `[X_U, X_V] = D(X_V)[X_U] - D(X_U)[X_V]` and verifies
   via `HasDerivAt` that its components are `(W₁ (Uᵀ V - Vᵀ U), (V Uᵀ - U Vᵀ) W₂)`
   (`hasDerivAt_horizStep1_comp`, `hasDerivAt_horizStep2_comp`, `horizLieBracket1_skew_factor`,
   `horizLieBracket2_skew_factor`).
2. Defines the infinitesimal `GL(r)` gauge action `Z_M = (-M W₁, W₂ M)`, the Gram sum
   `G = W₁ W₁ᵀ + W₂ᵀ W₂`, matrix commutator `[A, B] = AB - BA`, anticommutator `{A, B} = AB + BA`,
   and symmetric / skew-symmetric decomposition `M = M_s + M_a`.
3. Proves the **unconditional** moment-map / Sylvester equation
   `M G₁ + G₂ M = W₂ᵀ A₂ W₂ - W₁ A₁ W₁ᵀ` for any `M` such that `[X_U, X_V] - Z_M` is orthogonal
   to the gauge space `𝒢_θ` (`sylvester_of_orth_gauge`), and splits it into exact symmetric and
   skew-symmetric equations:
   - `{M_s, G} = [C, M_a]` (`lyapunov_of_sylvester_skew`)
   - `{M_a, G} + [M_s, C] = 2 (W₂ᵀ A₂ W₂ - W₁ A₁ W₁ᵀ)` (`skew_eq_of_sylvester_skew`).
   Also proves directly that `D C[Z_M] = -{M_s, G} + [C, M_a]` (`imbalance_tangent_deriv_gauge`).
4. Proves the **balanced specialization** (`C = c • I_r`):
   - Unconditionally: `M_s W₁ = 0 ∧ W₂ M_s = 0` (`balanced_symPart_gaugeVec_eq_zero`), so
     `Z_M = Z_{M_a}` always stays inside skew-symmetric `O(r)` gauge symmetry.
   - If `c ≠ 0`: `M_s = 0` automatically with no rank assumption (`balanced_symPart_eq_zero_of_ne_zero`).
   - If `IsUnit G` (in particular if `IsUnit G₁` or `IsUnit G₂`): `M_s = 0` (`balanced_symPart_eq_zero_of_isUnit_gramSum`).
5. Under the **full-rank regularity hypothesis** `IsUnit (W₁ * W₁ᵀ) ∧ IsUnit (W₂ᵀ * W₂)`:
   - Proves `𝒢_θ = V_θ = ker DΦ` (`gauge_eq_ker_dRealize_of_fullRank`),
   - Proves existence and uniqueness of `M` and explicit `Q` giving the exact orthogonal
     decomposition `[X_U, X_V] = Z_M + X_Q` (`exists_unique_vertical_gauge_of_fullRank`),
   - Proves that this unique `M` satisfies `{M_s, G} = [C, M_a]` and `C = c • I_r → M_s = 0`
     (`lyapunov_and_balanced_of_fullRank`).
6. Exhibits two explicit `2×2` witnesses:
   - `unbalanced_holonomy_non_skew_witness`: unbalanced full-rank `W₁, W₂` with `M_s ≠ 0`
     satisfying `{M_s, G} = [C, M_a]`.
   - `rank_deficient_non_gauge_counterexample`: rank-deficient `W₁ = E₀₀, W₂ = E₀₁` where
     `[X_U, X_V] ∈ V_θ = H_θ⊥` yet `¬ ∃ M, Z_M = [X_U, X_V]` (proving the full-rank
     regularity condition is genuinely necessary).
-/

open scoped Matrix

namespace TheoryLab.NNSubRiemannian

/-- Matrix commutator `[A, B] = A B - B A`. -/
def comm {r R : Type*} [Fintype r] [CommRing R] (A B : Matrix r r R) : Matrix r r R :=
  A * B - B * A

/-- Matrix anticommutator `{A, B} = A B + B A`. -/
def anticomm {r R : Type*} [Fintype r] [CommRing R] (A B : Matrix r r R) : Matrix r r R :=
  A * B + B * A

/-- Symmetric part `M_s = (M + Mᵀ) / 2`. -/
noncomputable def symPart {r : Type*} (M : Matrix r r ℝ) : Matrix r r ℝ :=
  (2⁻¹ : ℝ) • (M + Mᵀ)

/-- Skew-symmetric part `M_a = (M - Mᵀ) / 2`. -/
noncomputable def skewPart {r : Type*} (M : Matrix r r ℝ) : Matrix r r ℝ :=
  (2⁻¹ : ℝ) • (M - Mᵀ)

/-- Gram sum `G = W₁ W₁ᵀ + W₂ᵀ W₂`. -/
def gramSum {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) : Matrix r r R :=
  W₁ * W₁ᵀ + W₂ᵀ * W₂

/-- First component of the infinitesimal `GL(r)` gauge vector `Z_M = (-M W₁, W₂ M)`. -/
def gaugeVec1 {d_in r R : Type*} [Fintype r] [CommRing R]
    (W₁ : Matrix r d_in R) (M : Matrix r r R) : Matrix r d_in R :=
  -(M * W₁)

/-- Second component of the infinitesimal `GL(r)` gauge vector `Z_M = (-M W₁, W₂ M)`. -/
def gaugeVec2 {r d_out R : Type*} [Fintype r] [CommRing R]
    (W₂ : Matrix d_out r R) (M : Matrix r r R) : Matrix d_out r R :=
  W₂ * M

/-- First skew factor `A₁ = Uᵀ V - Vᵀ U` of the horizontal Lie bracket `[X_U, X_V]`. -/
def bracketFactor1 {d_in d_out R : Type*} [Fintype d_out] [CommRing R]
    (U V : Matrix d_out d_in R) : Matrix d_in d_in R :=
  Uᵀ * V - Vᵀ * U

/-- Second skew factor `A₂ = V Uᵀ - U Vᵀ` of the horizontal Lie bracket `[X_U, X_V]`. -/
def bracketFactor2 {d_in d_out R : Type*} [Fintype d_in] [CommRing R]
    (U V : Matrix d_out d_in R) : Matrix d_out d_out R :=
  V * Uᵀ - U * Vᵀ

/-- First component of the horizontal Lie bracket `[X_U, X_V] = D(X_V)[X_U] - D(X_U)[X_V]`. -/
def horizLieBracket1 {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (U V : Matrix d_out d_in R) : Matrix r d_in R :=
  W₁ * bracketFactor1 U V

/-- Second component of the horizontal Lie bracket `[X_U, X_V] = D(X_V)[X_U] - D(X_U)[X_V]`. -/
def horizLieBracket2 {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₂ : Matrix d_out r R) (U V : Matrix d_out d_in R) : Matrix d_out r R :=
  bracketFactor2 U V * W₂

/-- The RHS skew matrix `B = W₂ᵀ A₂ W₂ - W₁ A₁ W₁ᵀ` appearing in the vertical Sylvester equation. -/
def bracketMoment {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U V : Matrix d_out d_in R) : Matrix r r R :=
  W₂ᵀ * bracketFactor2 U V * W₂ - W₁ * bracketFactor1 U V * W₁ᵀ

/-- The Sylvester linear operator `M ↦ M G₁ + G₂ M`. -/
def sylvesterMap {r : Type*} [Fintype r] (G₁ G₂ : Matrix r r ℝ) :
    Matrix r r ℝ →ₗ[ℝ] Matrix r r ℝ where
  toFun M := M * G₁ + G₂ * M
  map_add' _ _ := by simp only [add_mul, mul_add]; abel
  map_smul' _ _ := by simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, RingHom.id_apply]

/-! ### Basic symmetry and decomposition lemmas -/

lemma symPart_transpose {r : Type*} (M : Matrix r r ℝ) : (symPart M)ᵀ = symPart M := by
  simp only [symPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose,
    add_comm]

lemma skewPart_transpose {r : Type*} (M : Matrix r r ℝ) : (skewPart M)ᵀ = -skewPart M := by
  simp only [skewPart, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose,
    ← smul_neg, neg_sub]

lemma symPart_add_skewPart {r : Type*} (M : Matrix r r ℝ) : symPart M + skewPart M = M := by
  ext i j
  simp only [symPart, skewPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

lemma gramSum_transpose {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) :
    (gramSum W₁ W₂)ᵀ = gramSum W₁ W₂ := by
  simp only [gramSum, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma bracketFactor1_transpose {d_in d_out R : Type*} [Fintype d_out] [CommRing R]
    (U V : Matrix d_out d_in R) :
    (bracketFactor1 U V)ᵀ = -bracketFactor1 U V := by
  simp only [bracketFactor1, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, neg_sub]

lemma bracketFactor2_transpose {d_in d_out R : Type*} [Fintype d_in] [CommRing R]
    (U V : Matrix d_out d_in R) :
    (bracketFactor2 U V)ᵀ = -bracketFactor2 U V := by
  simp only [bracketFactor2, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, neg_sub]

lemma bracketMoment_transpose {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (U V : Matrix d_out d_in R) :
    (bracketMoment W₁ W₂ U V)ᵀ = -bracketMoment W₁ W₂ U V := by
  simp only [bracketMoment, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    bracketFactor1_transpose, bracketFactor2_transpose, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, neg_sub]
  abel

/-! ### Calculus verification of the horizontal Lie bracket -/

/-- Directional derivative of `X_V`'s first component along a curve with velocity `X_U`. -/
theorem hasDerivAt_horizStep1_comp
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₂ : ∀ i j, HasDerivAt (fun τ => W₂ τ i j) (horizStep2 (W₁ t) U i j) t)
    (i : r) (j : d_in) :
    HasDerivAt (fun τ => horizStep1 (W₂ τ) V i j) ((W₁ t * (Uᵀ * V)) i j) t := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_out)) fun k _ =>
    (hW₂ k i).mul_const (V k j)
  refine hsum.congr_deriv ?_
  simp only [horizStep2, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ k : d_out, (∑ l : d_in, U k l * W₁ t i l) * V k j
      = ∑ k : d_out, ∑ l : d_in, W₁ t i l * (U k l * V k j) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : d_in, ∑ k : d_out, W₁ t i l * (U k l * V k j) := Finset.sum_comm
    _ = ∑ l : d_in, W₁ t i l * ∑ k : d_out, U k l * V k j := by
          refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum ..).symm

/-- Directional derivative of `X_V`'s second component along a curve with velocity `X_U`. -/
theorem hasDerivAt_horizStep2_comp
    {d_in r d_out : Type*} [Fintype d_in] [Fintype d_out]
    (W₁ : ℝ → Matrix r d_in ℝ) (W₂ : ℝ → Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (t : ℝ)
    (hW₁ : ∀ i j, HasDerivAt (fun τ => W₁ τ i j) (horizStep1 (W₂ t) U i j) t)
    (i : d_out) (j : r) :
    HasDerivAt (fun τ => horizStep2 (W₁ τ) V i j) (((V * Uᵀ) * W₂ t) i j) t := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset d_in)) fun k _ =>
    (hW₁ j k).const_mul (V i k)
  refine hsum.congr_deriv ?_
  simp only [horizStep1, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ k : d_in, V i k * ∑ l : d_out, W₂ t l j * U l k
      = ∑ k : d_in, ∑ l : d_out, V i k * U l k * W₂ t l j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = ∑ l : d_out, ∑ k : d_in, V i k * U l k * W₂ t l j := Finset.sum_comm
    _ = ∑ l : d_out, (∑ k : d_in, V i k * U l k) * W₂ t l j := by
          refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul ..).symm

/-- The Lie bracket difference `D(X_V)[X_U] - D(X_U)[X_V]` equals `(horizLieBracket1, horizLieBracket2)`. -/
theorem horizLieBracket_eq_diff
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (U V : Matrix d_out d_in R) :
    (W₁ * (Uᵀ * V) - W₁ * (Vᵀ * U) = horizLieBracket1 W₁ U V) ∧
    ((V * Uᵀ) * W₂ - (U * Vᵀ) * W₂ = horizLieBracket2 W₂ U V) := by
  constructor
  · simp only [horizLieBracket1, bracketFactor1, Matrix.mul_sub]
  · simp only [horizLieBracket2, bracketFactor2, Matrix.sub_mul]

/-! ### Gauge vector, orthogonality, and exact Lyapunov equation -/

/-- Every infinitesimal `GL(r)` gauge vector `Z_M = (-M W₁, W₂ M)` lies in `ker DΦ`. -/
theorem gaugeVec_mem_ker_dRealize
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (M : Matrix r r R) :
    dRealize W₁ W₂ (gaugeVec1 W₁ M) (gaugeVec2 W₂ M) = 0 := by
  simp only [dRealize, gaugeVec1, gaugeVec2, Matrix.mul_neg, Matrix.mul_assoc, neg_add_cancel]

/-- Exact Frobenius pairing `⟨Z_N, [X_U, X_V]⟩_F = tr(Nᵀ (W₂ᵀ A₂ W₂ - W₁ A₁ W₁ᵀ))`. -/
theorem gaugeVec_frobInner_horizLieBracket
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R)
    (U V : Matrix d_out d_in R) (N : Matrix r r R) :
    frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V) +
      frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V) =
    Matrix.trace (Nᵀ * bracketMoment W₁ W₂ U V) := by
  unfold frobInner gaugeVec1 gaugeVec2 horizLieBracket1 horizLieBracket2 bracketMoment
  rw [Matrix.mul_sub, Matrix.trace_sub]
  have h1 : Matrix.trace ((-(N * W₁))ᵀ * (W₁ * bracketFactor1 U V)) =
      -Matrix.trace (Nᵀ * (W₁ * bracketFactor1 U V * W₁ᵀ)) := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg, Matrix.transpose_mul]
    congr 1
    rw [show W₁ᵀ * Nᵀ * (W₁ * bracketFactor1 U V) = W₁ᵀ * (Nᵀ * (W₁ * bracketFactor1 U V)) by
      simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace ((W₂ * N)ᵀ * (bracketFactor2 U V * W₂)) =
      Matrix.trace (Nᵀ * (W₂ᵀ * bracketFactor2 U V * W₂)) := by
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h1, h2]
  ring

/-- Exact Frobenius pairing `⟨Z_N, Z_M⟩_F = tr(Nᵀ (M G₁ + G₂ M))`. -/
theorem gaugeVec_frobInner_gaugeVec
    {d_in r d_out R : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [CommRing R]
    (W₁ : Matrix r d_in R) (W₂ : Matrix d_out r R) (N M : Matrix r r R) :
    frobInner (gaugeVec1 W₁ N) (gaugeVec1 W₁ M) +
      frobInner (gaugeVec2 W₂ N) (gaugeVec2 W₂ M) =
    Matrix.trace (Nᵀ * (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M)) := by
  unfold frobInner gaugeVec1 gaugeVec2
  rw [Matrix.mul_add, Matrix.trace_add]
  congr 1
  · rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_mul]
    rw [show W₁ᵀ * Nᵀ * (M * W₁) = W₁ᵀ * (Nᵀ * (M * W₁)) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  · simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Frobenius self-inner product equals the sum of squared entries. -/
lemma frobInner_self_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobInner A A = ∑ i : n, ∑ j : m, A j i * A j i := by
  simp only [frobInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

/-- Over `ℝ`, `⟨A, A⟩_F = 0` implies `A = 0`. -/
lemma eq_zero_of_frobInner_self_eq_zero {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (h : frobInner A A = 0) : A = 0 := by
  rw [frobInner_self_eq_sum_sq] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_self_nonneg (A j i)).mp h
  ext j i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (A k i)).mp
    (h1 i (Finset.mem_univ i))
  exact mul_self_eq_zero.mp (h2 j (Finset.mem_univ j))

/-- A matrix `A` satisfying `tr(Nᵀ A) = 0` for all `N` must vanish. -/
lemma eq_zero_of_trace_transpose_mul_eq_zero {r : Type*} [Fintype r]
    {A : Matrix r r ℝ} (h : ∀ N : Matrix r r ℝ, Matrix.trace (Nᵀ * A) = 0) : A = 0 :=
  eq_zero_of_frobInner_self_eq_zero (h A)

/-- For any `M` such that `[X_U, X_V] - Z_M` is orthogonal to every gauge vector `Z_N`,
`M` satisfies the exact Sylvester equation `M (W₁ W₁ᵀ) + (W₂ᵀ W₂) M = W₂ᵀ A₂ W₂ - W₁ A₁ W₁ᵀ`.
No rank assumption is required. -/
theorem sylvester_of_orth_gauge
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (M : Matrix r r ℝ)
    (horth : ∀ N : Matrix r r ℝ,
      frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V - gaugeVec1 W₁ M) +
      frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V - gaugeVec2 W₂ M) = 0) :
    M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = bracketMoment W₁ W₂ U V := by
  have hdiff : bracketMoment W₁ W₂ U V - (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M) = 0 := by
    apply eq_zero_of_trace_transpose_mul_eq_zero
    intro N
    have hN := horth N
    have hsplit :
        frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V - gaugeVec1 W₁ M) +
        frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V - gaugeVec2 W₂ M) =
        (frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V) +
         frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V)) -
        (frobInner (gaugeVec1 W₁ N) (gaugeVec1 W₁ M) +
         frobInner (gaugeVec2 W₂ N) (gaugeVec2 W₂ M)) := by
      simp only [frobInner, Matrix.mul_sub, Matrix.trace_sub]
      ring
    rw [hsplit, gaugeVec_frobInner_horizLieBracket, gaugeVec_frobInner_gaugeVec,
      ← Matrix.trace_sub, ← Matrix.mul_sub] at hN
    exact hN
  exact (sub_eq_zero.mp hdiff).symm

/-- Exact symmetric/skew-symmetric decomposition of the Sylvester operator:
`2 (M G₁ + G₂ M) = ({M_s, G} - [C, M_a]) + ({M_a, G} + [M_s, C])`. -/
lemma sylvester_two_mul_decomp
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) (M : Matrix r r ℝ) :
    (2 : ℝ) • (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M) =
      (anticomm (symPart M) (gramSum W₁ W₂) - comm (imbalance W₁ W₂) (skewPart M)) +
      (anticomm (skewPart M) (gramSum W₁ W₂) + comm (symPart M) (imbalance W₁ W₂)) := by
  have hM : M = symPart M + skewPart M := (symPart_add_skewPart M).symm
  have hG1 : (2 : ℝ) • (W₁ * W₁ᵀ) = gramSum W₁ W₂ + imbalance W₁ W₂ := by
    simp only [gramSum, imbalance, two_smul]; abel
  have hG2 : (2 : ℝ) • (W₂ᵀ * W₂) = gramSum W₁ W₂ - imbalance W₁ W₂ := by
    simp only [gramSum, imbalance, two_smul]; abel
  calc (2 : ℝ) • (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M)
      = M * ((2 : ℝ) • (W₁ * W₁ᵀ)) + ((2 : ℝ) • (W₂ᵀ * W₂)) * M := by
          simp only [smul_add, Matrix.mul_smul, Matrix.smul_mul]
    _ = (symPart M + skewPart M) * (gramSum W₁ W₂ + imbalance W₁ W₂) +
        (gramSum W₁ W₂ - imbalance W₁ W₂) * (symPart M + skewPart M) := by
          rw [hG1, hG2, ← hM]
    _ = (anticomm (symPart M) (gramSum W₁ W₂) - comm (imbalance W₁ W₂) (skewPart M)) +
        (anticomm (skewPart M) (gramSum W₁ W₂) + comm (symPart M) (imbalance W₁ W₂)) := by
          simp only [anticomm, comm, add_mul, mul_add, sub_mul]
          abel

/-- Exact Lyapunov equation `{M_s, W₁ W₁ᵀ + W₂ᵀ W₂} = [C, M_a]` derived from the symmetric part
of `M G₁ + G₂ M = B` whenever `B` is skew-symmetric. -/
theorem lyapunov_of_sylvester_skew
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M B : Matrix r r ℝ)
    (hB : Bᵀ = -B)
    (hS : M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = B) :
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M) := by
  have h2 := sylvester_two_mul_decomp W₁ W₂ M
  rw [hS] at h2
  have h2t := congrArg Matrix.transpose h2
  have hsym1 : (anticomm (symPart M) (gramSum W₁ W₂))ᵀ = anticomm (symPart M) (gramSum W₁ W₂) := by
    simp only [anticomm, Matrix.transpose_add, Matrix.transpose_mul, symPart_transpose,
      gramSum_transpose, add_comm]
  have hsym2 : (comm (imbalance W₁ W₂) (skewPart M))ᵀ = comm (imbalance W₁ W₂) (skewPart M) := by
    simp only [comm, Matrix.transpose_sub, Matrix.transpose_mul, imbalance_transpose,
      skewPart_transpose, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hskew1 : (anticomm (skewPart M) (gramSum W₁ W₂))ᵀ = -anticomm (skewPart M) (gramSum W₁ W₂) := by
    simp only [anticomm, Matrix.transpose_add, Matrix.transpose_mul, skewPart_transpose,
      gramSum_transpose, Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hskew2 : (comm (symPart M) (imbalance W₁ W₂))ᵀ = -comm (symPart M) (imbalance W₁ W₂) := by
    simp only [comm, Matrix.transpose_sub, Matrix.transpose_mul, symPart_transpose,
      imbalance_transpose, neg_sub]
  rw [Matrix.transpose_smul, hB, smul_neg, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_add, hsym1, hsym2, hskew1, hskew2] at h2t
  have hadd : (2 : ℝ) • (anticomm (symPart M) (gramSum W₁ W₂) -
      comm (imbalance W₁ W₂) (skewPart M)) = 0 := by
    have := congrArg₂ (· + ·) h2 h2t
    simp only [add_neg_cancel] at this
    calc (2 : ℝ) • (anticomm (symPart M) (gramSum W₁ W₂) -
            comm (imbalance W₁ W₂) (skewPart M))
        = (anticomm (symPart M) (gramSum W₁ W₂) - comm (imbalance W₁ W₂) (skewPart M) +
            (anticomm (skewPart M) (gramSum W₁ W₂) + comm (symPart M) (imbalance W₁ W₂))) +
          (anticomm (symPart M) (gramSum W₁ W₂) - comm (imbalance W₁ W₂) (skewPart M) +
            (-anticomm (skewPart M) (gramSum W₁ W₂) + -comm (symPart M) (imbalance W₁ W₂))) := by
            rw [two_smul]; abel
      _ = 0 := this.symm
  have hsub := (smul_eq_zero.mp hadd).resolve_left (by norm_num)
  exact sub_eq_zero.mp hsub

/-- Skew-symmetric part of the Sylvester equation: `{M_a, G} + [M_s, C] = 2 B`. -/
theorem skew_eq_of_sylvester_skew
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M B : Matrix r r ℝ)
    (hB : Bᵀ = -B)
    (hS : M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = B) :
    anticomm (skewPart M) (gramSum W₁ W₂) + comm (symPart M) (imbalance W₁ W₂) = (2 : ℝ) • B := by
  have hlyap := lyapunov_of_sylvester_skew W₁ W₂ M B hB hS
  have h2 := sylvester_two_mul_decomp W₁ W₂ M
  rw [hS, hlyap, sub_self, zero_add] at h2
  exact h2.symm

/-- Direct check that the tangent derivative of the imbalance matrix `C` along a gauge vector
`Z_M = (-M W₁, W₂ M)` is `-{M_s, G} + [C, M_a]` (connecting C01 directly to C02). -/
theorem imbalance_tangent_deriv_gauge
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ) (M : Matrix r r ℝ) :
    (gaugeVec1 W₁ M * W₁ᵀ + W₁ * (gaugeVec1 W₁ M)ᵀ) -
      ((gaugeVec2 W₂ M)ᵀ * W₂ + W₂ᵀ * gaugeVec2 W₂ M) =
    -anticomm (symPart M) (gramSum W₁ W₂) + comm (imbalance W₁ W₂) (skewPart M) := by
  set Ms := symPart M
  set Ma := skewPart M
  have hM : M = Ms + Ma := (symPart_add_skewPart M).symm
  have hMt : Mᵀ = Ms - Ma := by
    calc Mᵀ = (Ms + Ma)ᵀ := by rw [← hM]
      _ = Ms - Ma := by
          rw [Matrix.transpose_add, symPart_transpose, skewPart_transpose, sub_eq_add_neg]
  simp only [gaugeVec1, gaugeVec2, Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg,
    Matrix.transpose_mul, Matrix.mul_assoc]
  rw [hMt, hM]
  simp only [anticomm, comm, gramSum, imbalance, add_mul, mul_add, sub_mul, mul_sub]
  abel

/-! ### Balanced specialization (`C = c • I_r`) -/

/-- Fundamental energy identity for any symmetric matrix `S`:
`tr(S {S, G}) = 2 (‖S W₁‖_F² + ‖W₂ S‖_F²)`. -/
lemma trace_sym_anticomm_gramSum
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (S : Matrix r r ℝ) (hS : Sᵀ = S) :
    Matrix.trace (S * anticomm S (gramSum W₁ W₂)) =
      (2 : ℝ) * (frobInner (S * W₁) (S * W₁) + frobInner (W₂ * S) (W₂ * S)) := by
  have ht : Matrix.trace (S * (gramSum W₁ W₂ * S)) = Matrix.trace (S * (S * gramSum W₁ W₂)) := by
    rw [Matrix.trace_mul_comm S (gramSum W₁ W₂ * S), Matrix.mul_assoc,
      Matrix.trace_mul_comm (gramSum W₁ W₂) (S * S), Matrix.mul_assoc]
  have h1 : frobInner (S * W₁) (S * W₁) = Matrix.trace (S * (S * (W₁ * W₁ᵀ))) := by
    unfold frobInner
    rw [Matrix.transpose_mul, hS]
    rw [show W₁ᵀ * S * (S * W₁) = W₁ᵀ * (S * (S * W₁)) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h2 : frobInner (W₂ * S) (W₂ * S) = Matrix.trace (S * (S * (W₂ᵀ * W₂))) := by
    unfold frobInner
    rw [Matrix.transpose_mul, hS]
    rw [Matrix.trace_mul_comm (S * W₂ᵀ) (W₂ * S)]
    rw [show W₂ * S * (S * W₂ᵀ) = W₂ * ((S * S) * W₂ᵀ) by simp only [Matrix.mul_assoc]]
    rw [show (W₂ * ((S * S) * W₂ᵀ)) = (W₂ * (S * S)) * W₂ᵀ by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm (W₂ * (S * S)) W₂ᵀ]
    rw [show W₂ᵀ * (W₂ * (S * S)) = (W₂ᵀ * W₂) * (S * S) by simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm (W₂ᵀ * W₂) (S * S)]
    simp only [Matrix.mul_assoc]
  calc Matrix.trace (S * anticomm S (gramSum W₁ W₂))
      = Matrix.trace (S * (S * gramSum W₁ W₂)) + Matrix.trace (S * (gramSum W₁ W₂ * S)) := by
          simp only [anticomm, Matrix.mul_add, Matrix.trace_add]
    _ = 2 * Matrix.trace (S * (S * gramSum W₁ W₂)) := by rw [ht]; ring
    _ = 2 * (Matrix.trace (S * (S * (W₁ * W₁ᵀ))) + Matrix.trace (S * (S * (W₂ᵀ * W₂)))) := by
          simp only [gramSum, Matrix.mul_add, Matrix.trace_add]
    _ = 2 * (frobInner (S * W₁) (S * W₁) + frobInner (W₂ * S) (W₂ * S)) := by
          rw [h1, h2]

/-- In the balanced regime `C = c • I_r`, **unconditionally** (even when rank-deficient or `c = 0`),
the symmetric part `M_s` annihilates both `W₁` and `W₂`, so `Z_{M_s} = 0` and `Z_M = Z_{M_a}`
stays strictly inside skew-symmetric `O(r)` gauge symmetry. -/
theorem balanced_symPart_gaugeVec_eq_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M * W₁ = 0 ∧ W₂ * symPart M = 0 := by
  have hcomm0 : comm (imbalance W₁ W₂) (skewPart M) = 0 := by
    simp only [comm, hbal, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      sub_self]
  rw [hcomm0] at hlyap
  have htr : Matrix.trace (symPart M * anticomm (symPart M) (gramSum W₁ W₂)) = 0 := by
    rw [hlyap, Matrix.mul_zero, Matrix.trace_zero]
  rw [trace_sym_anticomm_gramSum W₁ W₂ (symPart M) (symPart_transpose M)] at htr
  have hsum0 : frobInner (symPart M * W₁) (symPart M * W₁) +
      frobInner (W₂ * symPart M) (W₂ * symPart M) = 0 := by
    have : (2 : ℝ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htr).resolve_left this
  have hnn1 : 0 ≤ frobInner (symPart M * W₁) (symPart M * W₁) := by
    rw [frobInner_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hnn2 : 0 ≤ frobInner (W₂ * symPart M) (W₂ * symPart M) := by
    rw [frobInner_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  constructor
  · exact eq_zero_of_frobInner_self_eq_zero (by linarith)
  · exact eq_zero_of_frobInner_self_eq_zero (by linarith)

/-- Corollary: in the balanced regime `C = c • I_r`, `Z_M = Z_{M_a}` unconditionally. -/
theorem balanced_gaugeVec_eq_skewPart
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    gaugeVec1 W₁ M = gaugeVec1 W₁ (skewPart M) ∧
    gaugeVec2 W₂ M = gaugeVec2 W₂ (skewPart M) := by
  obtain ⟨h1, h2⟩ := balanced_symPart_gaugeVec_eq_zero W₁ W₂ M c hbal hlyap
  have hM : M = symPart M + skewPart M := (symPart_add_skewPart M).symm
  constructor
  · calc gaugeVec1 W₁ M = gaugeVec1 W₁ (symPart M + skewPart M) := congrArg _ hM
      _ = gaugeVec1 W₁ (skewPart M) := by simp only [gaugeVec1, add_mul, h1, zero_add]
  · calc gaugeVec2 W₂ M = gaugeVec2 W₂ (symPart M + skewPart M) := congrArg _ hM
      _ = gaugeVec2 W₂ (skewPart M) := by simp only [gaugeVec2, mul_add, h2, zero_add]

/-- When `C = c • I_r` with `c ≠ 0`, `M_s = 0` strictly with **no** extra rank assumption. -/
theorem balanced_symPart_eq_zero_of_ne_zero
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ) (hc : c ≠ 0)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M = 0 := by
  obtain ⟨h1, h2⟩ := balanced_symPart_gaugeVec_eq_zero W₁ W₂ M c hbal hlyap
  have h2t : symPart M * W₂ᵀ = 0 := by
    have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, symPart_transpose] at this
  have hC : symPart M * imbalance W₁ W₂ = 0 := by
    simp only [imbalance, Matrix.mul_sub]
    rw [← Matrix.mul_assoc, h1, Matrix.zero_mul, ← Matrix.mul_assoc, h2t, Matrix.zero_mul, sub_self]
  rw [hbal, Matrix.mul_smul, Matrix.mul_one] at hC
  exact (smul_eq_zero.mp hC).resolve_left hc

/-- When `C = c • I_r` and the Gram sum `G = W₁ W₁ᵀ + W₂ᵀ W₂` is invertible, `M_s = 0` strictly. -/
theorem balanced_symPart_eq_zero_of_isUnit_gramSum
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (M : Matrix r r ℝ) (c : ℝ)
    (hbal : imbalance W₁ W₂ = c • (1 : Matrix r r ℝ))
    (hG : IsUnit (gramSum W₁ W₂))
    (hlyap : anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M)) :
    symPart M = 0 := by
  obtain ⟨h1, h2⟩ := balanced_symPart_gaugeVec_eq_zero W₁ W₂ M c hbal hlyap
  have h2t : symPart M * W₂ᵀ = 0 := by
    have := congrArg Matrix.transpose h2
    rwa [Matrix.transpose_mul, Matrix.transpose_zero, symPart_transpose] at this
  have hmul : symPart M * gramSum W₁ W₂ = 0 := by
    simp only [gramSum, Matrix.mul_add]
    rw [← Matrix.mul_assoc, h1, Matrix.zero_mul, ← Matrix.mul_assoc, h2t, Matrix.zero_mul, add_zero]
  have hdet : IsUnit (gramSum W₁ W₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hG
  calc symPart M
      = symPart M * (gramSum W₁ W₂ * (gramSum W₁ W₂)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (symPart M * gramSum W₁ W₂) * (gramSum W₁ W₂)⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, Matrix.zero_mul]

/-! ### Full-rank regularity: `𝒢_θ = V_θ`, existence/uniqueness of `P_V[X_U, X_V] = Z_M` -/

/-- Injectivity of the Sylvester operator `M ↦ M (W₁ W₁ᵀ) + (W₂ᵀ W₂) M` when `W₁ W₁ᵀ` is invertible. -/
theorem sylvesterMap_injective_of_isUnit_gram1
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) :
    Function.Injective (sylvesterMap (W₁ * W₁ᵀ) (W₂ᵀ * W₂)) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  have htr : Matrix.trace (Mᵀ * (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M)) = 0 := by
    change Matrix.trace (Mᵀ * sylvesterMap (W₁ * W₁ᵀ) (W₂ᵀ * W₂) M) = 0
    rw [hM, Matrix.mul_zero, Matrix.trace_zero]
  rw [← gaugeVec_frobInner_gaugeVec] at htr
  have hnn1 : 0 ≤ frobInner (gaugeVec1 W₁ M) (gaugeVec1 W₁ M) := by
    rw [frobInner_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hnn2 : 0 ≤ frobInner (gaugeVec2 W₂ M) (gaugeVec2 W₂ M) := by
    rw [frobInner_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : gaugeVec1 W₁ M = 0 := eq_zero_of_frobInner_self_eq_zero (by linarith)
  have hMW₁ : M * W₁ = 0 := by simpa only [gaugeVec1, neg_eq_zero] using h1
  have hMG₁ : M * (W₁ * W₁ᵀ) = 0 := by rw [← Matrix.mul_assoc, hMW₁, Matrix.zero_mul]
  have hdet₁ : IsUnit (W₁ * W₁ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG₁
  calc M = M * ((W₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_one]
    _ = (M * (W₁ * W₁ᵀ)) * (W₁ * W₁ᵀ)⁻¹ := (Matrix.mul_assoc M (W₁ * W₁ᵀ) _).symm
    _ = 0 := by rw [hMG₁, Matrix.zero_mul]

/-- When `W₁ W₁ᵀ` and `W₂ᵀ W₂` are both invertible (full rank `r`), the infinitesimal gauge
space `𝒢_θ = {Z_M}` equals the full vertical space `V_θ = ker DΦ`, with unique `M`. -/
theorem gauge_eq_ker_dRealize_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) (hG₂ : IsUnit (W₂ᵀ * W₂))
    (v₁ : Matrix r d_in ℝ) (v₂ : Matrix d_out r ℝ)
    (hv : dRealize W₁ W₂ v₁ v₂ = 0) :
    ∃! M : Matrix r r ℝ, v₁ = gaugeVec1 W₁ M ∧ v₂ = gaugeVec2 W₂ M := by
  have hdet₁ : IsUnit (W₁ * W₁ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG₁
  have hdet₂ : IsUnit (W₂ᵀ * W₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hG₂
  let M : Matrix r r ℝ := -(v₁ * W₁ᵀ * (W₁ * W₁ᵀ)⁻¹)
  have hker : W₂ * v₁ + v₂ * W₁ = 0 := hv
  refine ⟨M, ?_, ?_⟩
  · have hr₁_W₁ : (v₁ - gaugeVec1 W₁ M) * W₁ᵀ = 0 := by
      simp only [gaugeVec1, M, sub_neg_eq_add, Matrix.neg_mul, Matrix.add_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdet₁, Matrix.mul_one, add_neg_cancel]
    have hr_ker : W₂ * (v₁ - gaugeVec1 W₁ M) + (v₂ - gaugeVec2 W₂ M) * W₁ = 0 := by
      have hgm := gaugeVec_mem_ker_dRealize W₁ W₂ M
      unfold dRealize at hgm
      calc W₂ * (v₁ - gaugeVec1 W₁ M) + (v₂ - gaugeVec2 W₂ M) * W₁
          = (W₂ * v₁ + v₂ * W₁) - (W₂ * gaugeVec1 W₁ M + gaugeVec2 W₂ M * W₁) := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
        _ = 0 - 0 := by rw [hker, hgm]
        _ = 0 := sub_self 0
    have hr₂ : v₂ - gaugeVec2 W₂ M = 0 := by
      have hm := congrArg (fun X => X * W₁ᵀ) hr_ker
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.mul_assoc] at hm
      rw [hr₁_W₁, Matrix.mul_zero, zero_add] at hm
      calc v₂ - gaugeVec2 W₂ M
          = (v₂ - gaugeVec2 W₂ M) * ((W₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_one]
        _ = ((v₂ - gaugeVec2 W₂ M) * (W₁ * W₁ᵀ)) * (W₁ * W₁ᵀ)⁻¹ :=
              (Matrix.mul_assoc (v₂ - gaugeVec2 W₂ M) (W₁ * W₁ᵀ) _).symm
        _ = 0 := by rw [hm, Matrix.zero_mul]
    have hr₁ : v₁ - gaugeVec1 W₁ M = 0 := by
      rw [hr₂, Matrix.zero_mul, add_zero] at hr_ker
      have hm := congrArg (fun X => W₂ᵀ * X) hr_ker
      simp only [Matrix.mul_zero, ← Matrix.mul_assoc] at hm
      calc v₁ - gaugeVec1 W₁ M
          = ((W₂ᵀ * W₂)⁻¹ * (W₂ᵀ * W₂)) * (v₁ - gaugeVec1 W₁ M) := by
              rw [Matrix.nonsing_inv_mul _ hdet₂, Matrix.one_mul]
        _ = (W₂ᵀ * W₂)⁻¹ * ((W₂ᵀ * W₂) * (v₁ - gaugeVec1 W₁ M)) := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hm, Matrix.mul_zero]
    exact ⟨sub_eq_zero.mp hr₁, sub_eq_zero.mp hr₂⟩
  · intro M' ⟨hM'₁, _⟩
    have hmul : M' * (W₁ * W₁ᵀ) = -(v₁ * W₁ᵀ) := by
      simp only [gaugeVec1] at hM'₁
      rw [hM'₁, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    calc M' = M' * ((W₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hdet₁, Matrix.mul_one]
      _ = (M' * (W₁ * W₁ᵀ)) * (W₁ * W₁ᵀ)⁻¹ := (Matrix.mul_assoc M' (W₁ * W₁ᵀ) _).symm
      _ = M := by rw [hmul, Matrix.neg_mul]

/-- Under full rank (`W₁ W₁ᵀ` and `W₂ᵀ W₂` invertible), the horizontal Lie bracket admits a
**unique** orthogonal decomposition `[X_U, X_V] = Z_M + X_Q` with `Z_M ∈ V_θ = ker DΦ` and
`X_Q ∈ H_θ = im DΦ*`, and `M` solves both the Sylvester equation and the exact Lyapunov equation
`{M_s, W₁ W₁ᵀ + W₂ᵀ W₂} = [C, M_a]`. -/
theorem exists_unique_vertical_gauge_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ)
    (hG₁ : IsUnit (W₁ * W₁ᵀ)) (hG₂ : IsUnit (W₂ᵀ * W₂)) :
    ∃! M : Matrix r r ℝ,
      ∃ Q : Matrix d_out d_in ℝ,
        horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q ∧
        horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q := by
  have hdet₁ : IsUnit (W₁ * W₁ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hG₁
  have hdet₂ : IsUnit (W₂ᵀ * W₂).det := (Matrix.isUnit_iff_isUnit_det _).mp hG₂
  have hinj := sylvesterMap_injective_of_isUnit_gram1 W₁ W₂ hG₁
  have hsurj : Function.Surjective (sylvesterMap (W₁ * W₁ᵀ) (W₂ᵀ * W₂)) :=
    (LinearMap.injective_iff_surjective).mp hinj
  obtain ⟨M, hM⟩ := hsurj (bracketMoment W₁ W₂ U V)
  change M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M = bracketMoment W₁ W₂ U V at hM
  let r₁ : Matrix r d_in ℝ := horizLieBracket1 W₁ U V - gaugeVec1 W₁ M
  let r₂ : Matrix d_out r ℝ := horizLieBracket2 W₂ U V - gaugeVec2 W₂ M
  have hr_orth : W₂ᵀ * r₂ = r₁ * W₁ᵀ := by
    have : W₂ᵀ * r₂ - r₁ * W₁ᵀ =
        bracketMoment W₁ W₂ U V - (M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M) := by
      simp only [r₁, r₂, horizLieBracket1, horizLieBracket2, gaugeVec1, gaugeVec2, bracketMoment,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    rw [hM, sub_self] at this
    exact sub_eq_zero.mp this
  let Q : Matrix d_out d_in ℝ :=
    W₂ * (W₂ᵀ * W₂)⁻¹ * r₁ + r₂ * (W₁ * W₁ᵀ)⁻¹ * W₁ -
      W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁
  have hQ₁ : horizStep1 W₂ Q = r₁ := by
    simp only [horizStep1, Q, Matrix.mul_sub, Matrix.mul_add]
    have ht1 : W₂ᵀ * (W₂ * (W₂ᵀ * W₂)⁻¹ * r₁) = r₁ := by
      calc W₂ᵀ * (W₂ * (W₂ᵀ * W₂)⁻¹ * r₁)
          = ((W₂ᵀ * W₂) * (W₂ᵀ * W₂)⁻¹) * r₁ := by simp only [Matrix.mul_assoc]
        _ = r₁ := by rw [Matrix.mul_nonsing_inv _ hdet₂, Matrix.one_mul]
    have ht2 : W₂ᵀ * (r₂ * (W₁ * W₁ᵀ)⁻¹ * W₁) = (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ := by
      calc W₂ᵀ * (r₂ * (W₁ * W₁ᵀ)⁻¹ * W₁)
          = (W₂ᵀ * r₂) * (W₁ * W₁ᵀ)⁻¹ * W₁ := by simp only [Matrix.mul_assoc]
        _ = (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ := by rw [hr_orth]
    have ht3 : W₂ᵀ * (W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁) =
        (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ := by
      calc W₂ᵀ * (W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁)
          = ((W₂ᵀ * W₂) * (W₂ᵀ * W₂)⁻¹) * ((r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁) := by
              simp only [Matrix.mul_assoc]
        _ = (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ := by rw [Matrix.mul_nonsing_inv _ hdet₂, Matrix.one_mul]
    rw [ht1, ht2, ht3, add_sub_cancel_right]
  have hQ₂ : horizStep2 W₁ Q = r₂ := by
    simp only [horizStep2, Q, Matrix.sub_mul, Matrix.add_mul]
    have ht1 : W₂ * (W₂ᵀ * W₂)⁻¹ * r₁ * W₁ᵀ = W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) := by
      simp only [Matrix.mul_assoc]
    have ht2 : r₂ * (W₁ * W₁ᵀ)⁻¹ * W₁ * W₁ᵀ = r₂ := by
      calc r₂ * (W₁ * W₁ᵀ)⁻¹ * W₁ * W₁ᵀ
          = r₂ * ((W₁ * W₁ᵀ)⁻¹ * (W₁ * W₁ᵀ)) := by simp only [Matrix.mul_assoc]
        _ = r₂ := by rw [Matrix.nonsing_inv_mul _ hdet₁, Matrix.mul_one]
    have ht3 : W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ * W₁ᵀ =
        W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) := by
      calc W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * (W₁ * W₁ᵀ)⁻¹ * W₁ * W₁ᵀ
          = W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) * ((W₁ * W₁ᵀ)⁻¹ * (W₁ * W₁ᵀ)) := by
              simp only [Matrix.mul_assoc]
        _ = W₂ * (W₂ᵀ * W₂)⁻¹ * (r₁ * W₁ᵀ) := by rw [Matrix.nonsing_inv_mul _ hdet₁, Matrix.mul_one]
    rw [ht1, ht2, ht3]
    abel
  refine ⟨M, ⟨Q, ?_, ?_⟩, ?_⟩
  · rw [hQ₁]; simp only [r₁, add_sub_cancel]
  · rw [hQ₂]; simp only [r₂, add_sub_cancel]
  · intro M' ⟨Q', h1', h2'⟩
    apply hinj
    have horth' : ∀ N : Matrix r r ℝ,
        frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V - gaugeVec1 W₁ M') +
        frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V - gaugeVec2 W₂ M') = 0 := by
      intro N
      have hs1 : horizLieBracket1 W₁ U V - gaugeVec1 W₁ M' = horizStep1 W₂ Q' := by
        rw [h1', add_sub_cancel_left]
      have hs2 : horizLieBracket2 W₂ U V - gaugeVec2 W₂ M' = horizStep2 W₁ Q' := by
        rw [h2', add_sub_cancel_left]
      rw [hs1, hs2]
      have hadj := realize_adjoint W₁ W₂ Q' (gaugeVec1 W₁ N) (gaugeVec2 W₂ N)
      rw [gaugeVec_mem_ker_dRealize] at hadj
      simp only [frobInner, Matrix.mul_zero, Matrix.trace_zero] at hadj
      have hsym1 : frobInner (gaugeVec1 W₁ N) (horizStep1 W₂ Q') =
          frobInner (horizStep1 W₂ Q') (gaugeVec1 W₁ N) := by
        unfold frobInner
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      have hsym2 : frobInner (gaugeVec2 W₂ N) (horizStep2 W₁ Q') =
          frobInner (horizStep2 W₁ Q') (gaugeVec2 W₂ N) := by
        unfold frobInner
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
      rw [hsym1, hsym2]
      exact hadj.symm
    have hS' := sylvester_of_orth_gauge W₁ W₂ U V M' horth'
    change M' * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M' = M * (W₁ * W₁ᵀ) + (W₂ᵀ * W₂) * M
    rw [hS', hM]

/-- Full-rank main theorem combining orthogonal projection `P_V[X_U, X_V] = Z_M`, the exact
Lyapunov equation `{M_s, W₁ W₁ᵀ + W₂ᵀ W₂} = [C, M_a]`, and the balanced `O(r)` specialization
`C = c • I_r → M_s = 0`. -/
theorem lyapunov_and_balanced_of_fullRank
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out] [DecidableEq r]
    (W₁ : Matrix r d_in ℝ) (W₂ : Matrix d_out r ℝ)
    (U V : Matrix d_out d_in ℝ) (M : Matrix r r ℝ) (Q : Matrix d_out d_in ℝ)
    (h1 : horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q)
    (h2 : horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q) :
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M) ∧
    (∀ c : ℝ, imbalance W₁ W₂ = c • (1 : Matrix r r ℝ) →
      IsUnit (gramSum W₁ W₂) → symPart M = 0) := by
  have horth : ∀ N : Matrix r r ℝ,
      frobInner (gaugeVec1 W₁ N) (horizLieBracket1 W₁ U V - gaugeVec1 W₁ M) +
      frobInner (gaugeVec2 W₂ N) (horizLieBracket2 W₂ U V - gaugeVec2 W₂ M) = 0 := by
    intro N
    rw [show horizLieBracket1 W₁ U V - gaugeVec1 W₁ M = horizStep1 W₂ Q by rw [h1, add_sub_cancel_left]]
    rw [show horizLieBracket2 W₂ U V - gaugeVec2 W₂ M = horizStep2 W₁ Q by rw [h2, add_sub_cancel_left]]
    have hadj := realize_adjoint W₁ W₂ Q (gaugeVec1 W₁ N) (gaugeVec2 W₂ N)
    rw [gaugeVec_mem_ker_dRealize] at hadj
    simp only [frobInner, Matrix.mul_zero, Matrix.trace_zero] at hadj
    have hsym1 : frobInner (gaugeVec1 W₁ N) (horizStep1 W₂ Q) =
        frobInner (horizStep1 W₂ Q) (gaugeVec1 W₁ N) := by
      unfold frobInner
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hsym2 : frobInner (gaugeVec2 W₂ N) (horizStep2 W₁ Q) =
        frobInner (horizStep2 W₁ Q) (gaugeVec2 W₂ N) := by
      unfold frobInner
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [hsym1, hsym2]
    exact hadj.symm
  have hS := sylvester_of_orth_gauge W₁ W₂ U V M horth
  have hlyap := lyapunov_of_sylvester_skew W₁ W₂ M (bracketMoment W₁ W₂ U V)
    (bracketMoment_transpose W₁ W₂ U V) hS
  exact ⟨hlyap, fun c hbal hG => balanced_symPart_eq_zero_of_isUnit_gramSum W₁ W₂ M c hbal hG hlyap⟩

/-! ### Explicit `2×2` witness & rank-deficient counterexample -/

/-- Explicit `2×2` unbalanced full-rank witness where `[X_U, X_V] = Z_M + X_Q`,
`{M_s, G} = [C, M_a]`, and `M_s ≠ 0` (holonomy exits `O(2)` into non-orthogonal `GL(2)`). -/
theorem unbalanced_holonomy_non_skew_witness :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![2 / 5, 0]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1 / 5, 0]]
    horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q ∧
    horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q ∧
    anticomm (symPart M) (gramSum W₁ W₂) = comm (imbalance W₁ W₂) (skewPart M) ∧
    symPart M ≠ 0 := by
  intro W₁ W₂ U V M Q
  have h1 : horizLieBracket1 W₁ U V = gaugeVec1 W₁ M + horizStep1 W₂ Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W₁, W₂, U, V, M, Q, horizLieBracket1, bracketFactor1, gaugeVec1, horizStep1,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  have h2 : horizLieBracket2 W₂ U V = gaugeVec2 W₂ M + horizStep2 W₁ Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W₁, W₂, U, V, M, Q, horizLieBracket2, bracketFactor2, gaugeVec2, horizStep2,
        Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte] <;>
      norm_num
  have hlyap := (lyapunov_and_balanced_of_fullRank W₁ W₂ U V M Q h1 h2).1
  have hne : symPart M ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp only [M, symPart, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.zero_apply, Matrix.of_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Fin.isValue] at h01
    norm_num at h01
  exact ⟨h1, h2, hlyap, hne⟩

/-- Explicit `2×2` rank-deficient counterexample showing why full rank is required for
`P_V[X_U, X_V] ∈ 𝒢_θ`: here `[X_U, X_V]` is purely vertical (`∈ ker DΦ` and `⊥ H_θ`)
yet cannot be written as `Z_M = (-M W₁, W₂ M)` for any `M`. -/
theorem rank_deficient_non_gauge_counterexample :
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1]]
    dRealize W₁ W₂ (horizLieBracket1 W₁ U V) (horizLieBracket2 W₂ U V) = 0 ∧
    (∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
      frobInner (horizStep1 W₂ Q) (horizLieBracket1 W₁ U V) +
      frobInner (horizStep2 W₁ Q) (horizLieBracket2 W₂ U V) = 0) ∧
    (¬ ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      horizLieBracket1 W₁ U V = gaugeVec1 W₁ M ∧
      horizLieBracket2 W₂ U V = gaugeVec2 W₂ M) := by
  intro W₁ W₂ U V
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [W₁, W₂, U, V, dRealize, horizLieBracket1, horizLieBracket2,
        bracketFactor1, bracketFactor2, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.zero_apply, Matrix.of_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue] <;>
      norm_num
  · intro Q
    simp only [W₁, W₂, U, V, frobInner, horizStep1, horizStep2, horizLieBracket1,
      horizLieBracket2, bracketFactor1, bracketFactor2, Matrix.trace, Matrix.diag,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue]
    ring
  · rintro ⟨M, h1, _⟩
    have h01 := congrFun (congrFun h1 0) 1
    simp only [W₁, U, V, horizLieBracket1, bracketFactor1, gaugeVec1, Matrix.neg_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.isValue] at h01
    norm_num at h01

end TheoryLab.NNSubRiemannian
