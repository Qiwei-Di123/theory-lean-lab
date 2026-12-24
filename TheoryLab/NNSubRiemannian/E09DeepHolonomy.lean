import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import TheoryLab.NNSubRiemannian.E05DeepLinear
import TheoryLab.NNSubRiemannian.C02LyapunovHolonomy

/-!
# E09: Arbitrary-Depth `L`-Layer Linear Holonomy — Moment-Map Adjoint, Tridiagonal Lyapunov System & Pure `∏ O(d_j)` Balanced Gauge Theorem

Unifies **C02** (`L = 2` Lyapunov / `O(r)` gauge holonomy) and **E05** (arbitrary depth `L = m + 1`,
arbitrary rectangular widths `dims : ℕ → ℕ`):

1. **Universal Moment-Map Adjoint Identity (any `m : ℕ`, any `dims`, any `CommRing R`)**:
   - Internal gauge tuple `GaugeTuple m dims R` with `M j : Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R`.
   - Boundary-zeroed gauge vector `(Z_M)_k = W_k M_{k-1} - M_k W_k` (`M_{-1} = M_m = 0`), defined
     cast-free via `Fin.cases` and `Fin.lastCases`, agreeing identically with C02 at `m = 1`.
   - `deepGaugeVec_mem_ker_dRealize` (`DΦ[Z_M] = 0`) and `deepGaugeVec_frobInner_horizStep` (`⟨Z_M, X_Q⟩_F = 0`).
   - `moment_map_adjoint_identity`: for ANY tangent `Z` and symmetric `M` (`∀ j, (M j)ᵀ = M j`),
     `∑ j, ⟨M_j, D C_j[Z]⟩_F = -2 ⟨Z_M, Z⟩_F`.
   - `deepDImbalance_skew_gauge`: for skew-symmetric `M_a`, `D C_j[Z_{M_a}] = [C_j, M_{a,j}]`.
2. **Exact Coupled Tridiagonal `L`-Layer Lyapunov Equation & Energy Identity**:
   - `deepDImbalance_gauge_lyapunov`: for any `M` and `j : Fin m`,
     `D C_j[Z_M] = -{M_{j,s}, G_j} + [C_j, M_{j,a}] + 2 (W_j M_{j-1,s} W_jᵀ + W_{j+1}ᵀ M_{j+1,s} W_{j+1})`.
   - `deep_lyapunov_energy_identity`:
     `∑ j, ⟨M_{j,s}, D C_j[Z_M]⟩_F = -2 ‖Z_{M_s}‖_F² + ∑ j, ⟨M_{j,s}, [C_j, M_{j,a}]⟩_F`.
3. **Explicit Calculus Lie Bracket `[X_U, X_V]` & Balanced `∏ O(d_{j+1})` Holonomy Theorem**:
   - Explicit Leibniz derivatives `prefixProdDeriv`, `suffixProdDeriv`, `deepHorizStepDeriv`,
     verified via `HasDerivAt` (`hasDerivAt_deepHorizStep_entry`), and `deepHorizLieBracket`.
   - `deepDImbalance_horizLieBracket_eq_zero`: `D C_j[[X_U, X_V]] = 0` unconditionally for all `m, dims, W, U, V`.
   - `balanced_deep_gaugeVec_symPart_eq_zero`: with **zero full-rank assumption**, if `C_j = c_j I`
     and `D C_j[Z_M] = 0` for all `j`, then `Z_{M_s} = 0` and `Z_M = Z_{M_a}` (pure `∏ O(d_{j+1})`).
   - Strict `M_{j,s} = 0` under one-sided full rank (`balanced_deep_symPart_eq_zero_of_leftFullRank` /
     `rightFullRank`), plus a sharp `L = 4` counterexample (`l4_nonzero_balanced_sym_kernel_counterexample`)
     showing that unlike C02 (`L = 2`), `∀ j, c_j ≠ 0` alone does NOT force `M_{j,s} = 0` at `L ≥ 4`!
4. **Full-Rank `𝒢_θ = V_θ`, Universal Orthogonal Decomposition & Full-Rank Holonomy Theorem**:
   - `exists_unique_orth_decomp_deep`: with NO rank assumption, every `Z` splits uniquely as `v + X_Q`
     with `v ∈ ker DΦ` and `X_Q ∈ im DΦ*`.
   - `deepGauge_eq_ker_dRealize_of_fullRank`, `exists_unique_vertical_gauge_deep_of_fullRank`,
     and `deep_lyapunov_and_balanced_of_fullRank`.
5. **Exact `L = 3` Full-Rank `2×2` Witnesses**:
   - `deep3_balanced_nonscalar_holonomy_witness`: `W_k = diag(2,1)`, pure-integer `M₀ = M₁ ∈ so(2)`.
   - `deep3_balanced_distinct_O2_witness`: `W_k = diag(2,1)`, `M₀ ≠ M₁ ∈ so(2)` (genuine `O(2) × O(2)`).
   - `deep3_balanced_nonzero_scalar_witness`: `W₀ = 2I₂, W₁ = W₂ = I₂` (`C₀ = 3I₂, C₁ = 0`), pure skew.
   - `deep3_unbalanced_propagates_holonomy_witness`: `W₀ = diag(2,1), W₁ = W₂ = I₂` (`C₀ = diag(3,0), C₁ = 0`),
     showing imbalance at boundary 0 propagates across balanced boundary 1 so BOTH `M_{0,s} ≠ 0` and `M_{1,s} ≠ 0`.
-/

open scoped Matrix BigOperators

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Gauge Vectors, Imbalance Differential & Universal Moment-Map Adjoint Identity -/

/-- Tuple of internal `GL(d_{j+1})` gauge matrices for depth `L = m + 1`. -/
abbrev GaugeTuple (m : ℕ) (dims : ℕ → ℕ) (R : Type*) :=
  (j : Fin m) → Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R

/-- Global Frobenius inner product on `DeepWeights L dims R`. -/
def deepFrobInner {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (A B : DeepWeights L dims R) : R :=
  ∑ k : Fin L, frobInner (A k) (B k)

lemma frobInner_symm {p q : Type*} [Fintype p] [Fintype q] {R : Type*} [CommRing R]
    (A B : Matrix p q R) : frobInner A B = frobInner B A := by
  unfold frobInner
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]

lemma deepFrobInner_symm {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (A B : DeepWeights L dims R) : deepFrobInner A B = deepFrobInner B A :=
  Finset.sum_congr rfl fun k _ => frobInner_symm (A k) (B k)

lemma deepFrobInner_self_eq_zero {L : ℕ} {dims : ℕ → ℕ} {A : DeepWeights L dims ℝ}
    (h : deepFrobInner A A = 0) : A = 0 := by
  have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
    rw [frobInner_self_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _).mp h
  funext k
  exact eq_zero_of_frobInner_self_eq_zero (hk k (Finset.mem_univ k))

/-- Left-side gauge matrix `M_{k-1}` acting on `W_k` from the right (`0` at `k = 0`). -/
def deepGaugeLeft {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (k : Fin (m + 1)) :
    Matrix (Fin (dims k.val)) (Fin (dims k.val)) R :=
  Fin.cases (motive := fun k : Fin (m + 1) => Matrix (Fin (dims k.val)) (Fin (dims k.val)) R)
    0 (fun j => M j) k

/-- Right-side gauge matrix `M_k` acting on `W_k` from the left (`0` at `k = m`). -/
def deepGaugeRight {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (k : Fin (m + 1)) :
    Matrix (Fin (dims (k.val + 1))) (Fin (dims (k.val + 1))) R :=
  Fin.lastCases
    (motive := fun k : Fin (m + 1) =>
      Matrix (Fin (dims (k.val + 1))) (Fin (dims (k.val + 1))) R)
    0 (fun j => M j) k

@[simp] lemma deepGaugeLeft_zero {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) : deepGaugeLeft M 0 = 0 := rfl

@[simp] lemma deepGaugeLeft_succ {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (j : Fin m) : deepGaugeLeft M j.succ = M j := rfl

@[simp] lemma deepGaugeLeft_mk_zero {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (h : 0 < m + 1) : deepGaugeLeft M ⟨0, h⟩ = 0 := rfl

@[simp] lemma deepGaugeLeft_mk_succ {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (j : Fin m) :
    deepGaugeLeft M ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = M j := rfl

@[simp] lemma deepGaugeRight_last {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) : deepGaugeRight M (Fin.last m) = 0 := by
  simp [deepGaugeRight]

@[simp] lemma deepGaugeRight_castSucc {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (j : Fin m) : deepGaugeRight M j.castSucc = M j := by
  simp [deepGaugeRight]

@[simp] lemma deepGaugeRight_mk_last {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (h : m < m + 1) : deepGaugeRight M ⟨m, h⟩ = 0 := by
  change deepGaugeRight M (Fin.last m) = 0
  simp

@[simp] lemma deepGaugeRight_mk_castSucc {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (M : GaugeTuple m dims R) (j : Fin m) :
    deepGaugeRight M ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = M j := by
  change deepGaugeRight M j.castSucc = M j
  simp

/-- Infinitesimal `∏ GL(d_{j+1})` gauge vector `(Z_M)_k = W_k M_{k-1} - M_k W_k`. -/
def deepGaugeVec {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R) :
    DeepWeights (m + 1) dims R :=
  fun k => W k * deepGaugeLeft M k - deepGaugeRight M k * W k

lemma deepGaugeVec_add {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M N : GaugeTuple m dims R) :
    deepGaugeVec W (M + N) = deepGaugeVec W M + deepGaugeVec W N := by
  funext k
  have hL : deepGaugeLeft (M + N) k = deepGaugeLeft M k + deepGaugeLeft N k := by
    refine Fin.cases ?_ ?_ k <;> simp
  have hR : deepGaugeRight (M + N) k = deepGaugeRight M k + deepGaugeRight N k := by
    refine Fin.lastCases ?_ ?_ k <;> simp
  change W k * deepGaugeLeft (M + N) k - deepGaugeRight (M + N) k * W k =
    (W k * deepGaugeLeft M k - deepGaugeRight M k * W k) +
    (W k * deepGaugeLeft N k - deepGaugeRight N k * W k)
  rw [hL, hR, Matrix.mul_add, Matrix.add_mul]
  abel

lemma deepGaugeVec_sub {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M N : GaugeTuple m dims R) :
    deepGaugeVec W (M - N) = deepGaugeVec W M - deepGaugeVec W N := by
  funext k
  have hL : deepGaugeLeft (M - N) k = deepGaugeLeft M k - deepGaugeLeft N k := by
    refine Fin.cases ?_ ?_ k <;> simp
  have hR : deepGaugeRight (M - N) k = deepGaugeRight M k - deepGaugeRight N k := by
    refine Fin.lastCases ?_ ?_ k <;> simp
  change W k * deepGaugeLeft (M - N) k - deepGaugeRight (M - N) k * W k =
    (W k * deepGaugeLeft M k - deepGaugeRight M k * W k) -
    (W k * deepGaugeLeft N k - deepGaugeRight N k * W k)
  rw [hL, hR, Matrix.mul_sub, Matrix.sub_mul]
  abel

/-- Compatibility check: at `L = 2` (`m = 1`), `deepGaugeVec` equals C02's `(gaugeVec1, gaugeVec2)`. -/
theorem deepGaugeVec_eq_C02 {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 2 dims R) (M : GaugeTuple 1 dims R) :
    deepGaugeVec W M ⟨0, by decide⟩ = gaugeVec1 (W ⟨0, by decide⟩) (M ⟨0, by decide⟩) ∧
    deepGaugeVec W M ⟨1, by decide⟩ = gaugeVec2 (W ⟨1, by decide⟩) (M ⟨0, by decide⟩) := by
  constructor
  · unfold deepGaugeVec gaugeVec1
    have h0r : deepGaugeRight M ⟨0, by decide⟩ = M ⟨0, by decide⟩ :=
      deepGaugeRight_mk_castSucc M ⟨0, by decide⟩
    rw [deepGaugeLeft_mk_zero, h0r, Matrix.mul_zero, zero_sub]
  · unfold deepGaugeVec gaugeVec2
    have h1l : deepGaugeLeft M ⟨1, by decide⟩ = M ⟨0, by decide⟩ :=
      deepGaugeLeft_mk_succ M ⟨0, by decide⟩
    rw [h1l, deepGaugeRight_mk_last, Matrix.zero_mul, sub_zero]

/-- Differential of the `j`-th adjacent imbalance `C_j = W_j W_jᵀ - W_{j+1}ᵀ W_{j+1}` along `Z`. -/
def deepDImbalance {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W Z : DeepWeights (m + 1) dims R) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R :=
  (Z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
    W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (Z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
  ((Z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
    (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * Z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

lemma deepDImbalance_add {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W Z₁ Z₂ : DeepWeights (m + 1) dims R) (j : Fin m) :
    deepDImbalance W (Z₁ + Z₂) j = deepDImbalance W Z₁ j + deepDImbalance W Z₂ j := by
  unfold deepDImbalance
  simp only [Pi.add_apply, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  abel

lemma deepDImbalance_sub {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W Z₁ Z₂ : DeepWeights (m + 1) dims R) (j : Fin m) :
    deepDImbalance W (Z₁ - Z₂) j = deepDImbalance W Z₁ j - deepDImbalance W Z₂ j := by
  unfold deepDImbalance
  simp only [Pi.sub_apply, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  abel

/-- Adjacent Gram sum `G_j = W_j W_jᵀ + W_{j+1}ᵀ W_{j+1}` at internal boundary `j : Fin m`. -/
def deepGramSum {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R :=
  W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
    (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

lemma deepGramSum_transpose {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (j : Fin m) :
    (deepGramSum W j)ᵀ = deepGramSum W j := by
  unfold deepGramSum
  simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Every infinitesimal gauge vector `Z_M` lies in `ker DΦ` for arbitrary depth `L = m + 1`
and arbitrary rectangular widths `dims` over any `CommRing R`. -/
theorem deepGaugeVec_mem_ker_dRealize
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R) :
    deepDRealize W (deepGaugeVec W M) = 0 := by
  unfold deepDRealize deepGaugeVec
  have hsplit :
      (∑ k : Fin (m + 1),
        suffixProd W (k.val + 1) k.isLt *
          (W k * deepGaugeLeft M k - deepGaugeRight M k * W k) *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) =
      (∑ k : Fin (m + 1),
        suffixProd W (k.val + 1) k.isLt * W k * deepGaugeLeft M k *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) -
      (∑ k : Fin (m + 1),
        suffixProd W (k.val + 1) k.isLt * deepGaugeRight M k * W k *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hsplit]
  have hA :
      (∑ k : Fin (m + 1),
        suffixProd W (k.val + 1) k.isLt * W k * deepGaugeLeft M k *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) =
      ∑ j : Fin m,
        suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) * M j *
          prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) := by
    rw [Fin.sum_univ_succ]
    simp only [deepGaugeLeft_zero, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs := suffixProd_step W (j.val + 1) (Nat.succ_lt_succ j.isLt)
    have hsucc : j.succ = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := rfl
    rw [hsucc, deepGaugeLeft_mk_succ, ← hs]
  have hB :
      (∑ k : Fin (m + 1),
        suffixProd W (k.val + 1) k.isLt * deepGaugeRight M k * W k *
          prefixProd W k.val (Nat.le_of_lt k.isLt)) =
      ∑ j : Fin m,
        suffixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) * M j *
          prefixProd W (j.val + 1) (Nat.lt_succ_of_lt j.isLt) := by
    rw [Fin.sum_univ_castSucc]
    simp only [deepGaugeRight_last, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp := prefixProd_succ W j.val (Nat.lt_succ_of_lt j.isLt)
    have hcs : j.castSucc = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl
    rw [hcs, deepGaugeRight_mk_castSucc, Matrix.mul_assoc, Matrix.mul_assoc, ← hp,
      ← Matrix.mul_assoc]
  rw [hA, hB, sub_self]

/-- Every infinitesimal gauge vector `Z_M` is Frobenius-orthogonal to every horizontal vector `X_Q`. -/
theorem deepGaugeVec_frobInner_horizStep
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) R) :
    deepFrobInner (deepGaugeVec W M) (deepHorizStep W Q) = 0 := by
  rw [deepFrobInner_symm]
  unfold deepFrobInner
  rw [← deepRealize_adjoint, deepGaugeVec_mem_ker_dRealize]
  simp [frobInner]

/-- **Universal Moment-Map Adjoint Identity** (any depth `L = m + 1`, any rectangular widths `dims`,
any `CommRing R`): for ANY tangent vector `Z` and ANY symmetric gauge tuple `M` (`M_jᵀ = M_j`),
`∑_{j=0}^{m-1} ⟨M_j, D C_j[Z]⟩_F = -2 ⟨Z_M, Z⟩_F`. -/
theorem moment_map_adjoint_identity
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W Z : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (hMsym : ∀ j : Fin m, (M j)ᵀ = M j) :
    ∑ j : Fin m, frobInner (M j) (deepDImbalance W Z j) =
      -(2 : R) * deepFrobInner (deepGaugeVec W M) Z := by
  have hterm : ∀ j : Fin m,
      frobInner (M j) (deepDImbalance W Z j) =
        2 * frobInner (M j * W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (Z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
        2 * frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * M j)
              (Z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
    intro j
    let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hM := hMsym j
    have h1a : frobInner (M j) (Z j0 * (W j0)ᵀ) = frobInner (M j * W j0) (Z j0) := by
      unfold frobInner
      rw [hM, Matrix.transpose_mul, hM]
      calc Matrix.trace (M j * (Z j0 * (W j0)ᵀ))
          = Matrix.trace ((M j * Z j0) * (W j0)ᵀ) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((W j0)ᵀ * (M j * Z j0)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((W j0)ᵀ * M j) * Z j0) := by rw [← Matrix.mul_assoc]
    have h1b : frobInner (M j) (W j0 * (Z j0)ᵀ) = frobInner (M j * W j0) (Z j0) := by
      unfold frobInner
      rw [hM, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hM]
      calc Matrix.trace ((Z j0 * (W j0)ᵀ) * M j)
          = Matrix.trace (M j * (Z j0 * (W j0)ᵀ)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((M j * Z j0) * (W j0)ᵀ) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((W j0)ᵀ * (M j * Z j0)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace (((W j0)ᵀ * M j) * Z j0) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((M j * W j0)ᵀ * Z j0) := by rw [Matrix.transpose_mul, hM]
    have h2a : frobInner (M j) ((W j1)ᵀ * Z j1) = frobInner (W j1 * M j) (Z j1) := by
      unfold frobInner
      rw [hM, Matrix.transpose_mul, hM, Matrix.mul_assoc]
    have h2b : frobInner (M j) ((Z j1)ᵀ * W j1) = frobInner (W j1 * M j) (Z j1) := by
      unfold frobInner
      rw [hM, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hM]
      calc Matrix.trace (((W j1)ᵀ * Z j1) * M j)
          = Matrix.trace (M j * ((W j1)ᵀ * Z j1)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((M j * (W j1)ᵀ) * Z j1) := by rw [← Matrix.mul_assoc]
        _ = Matrix.trace ((W j1 * M j)ᵀ * Z j1) := by rw [Matrix.transpose_mul, hM]
    unfold deepDImbalance
    change frobInner (M j) ((Z j0 * (W j0)ᵀ + W j0 * (Z j0)ᵀ) - ((Z j1)ᵀ * W j1 + (W j1)ᵀ * Z j1)) = _
    simp only [frobInner, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add] at h1a h1b h2a h2b ⊢
    rw [h1a, h1b, h2a, h2b]
    ring
  calc ∑ j : Fin m, frobInner (M j) (deepDImbalance W Z j)
      = 2 * (∑ j : Fin m, frobInner (M j * W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (Z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) -
        2 * (∑ j : Fin m, frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * M j)
              (Z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)) := by
          simp_rw [hterm]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 2 * (∑ k : Fin (m + 1), frobInner (deepGaugeRight M k * W k) (Z k)) -
        2 * (∑ k : Fin (m + 1), frobInner (W k * deepGaugeLeft M k) (Z k)) := by
          have hR : (∑ k : Fin (m + 1), frobInner (deepGaugeRight M k * W k) (Z k)) =
              ∑ j : Fin m, frobInner (M j * W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
                (Z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
            rw [Fin.sum_univ_castSucc]
            simp only [deepGaugeRight_last, Matrix.zero_mul, frobInner, Matrix.transpose_zero,
              Matrix.trace_zero, add_zero]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcs : j.castSucc = ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := rfl
            rw [hcs, deepGaugeRight_mk_castSucc]
          have hL : (∑ k : Fin (m + 1), frobInner (W k * deepGaugeLeft M k) (Z k)) =
              ∑ j : Fin m, frobInner (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ * M j)
                (Z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
            rw [Fin.sum_univ_succ]
            simp only [deepGaugeLeft_zero, Matrix.mul_zero, frobInner, Matrix.transpose_zero,
              Matrix.zero_mul, Matrix.trace_zero, zero_add]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsc : j.succ = ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ := rfl
            rw [hsc, deepGaugeLeft_mk_succ]
          rw [hR, hL]
    _ = -(2 : R) * deepFrobInner (deepGaugeVec W M) Z := by
          unfold deepFrobInner deepGaugeVec frobInner
          have hsub :
              (∑ k : Fin (m + 1),
                Matrix.trace ((W k * deepGaugeLeft M k - deepGaugeRight M k * W k)ᵀ * Z k)) =
              (∑ k : Fin (m + 1), Matrix.trace ((W k * deepGaugeLeft M k)ᵀ * Z k)) -
              (∑ k : Fin (m + 1), Matrix.trace ((deepGaugeRight M k * W k)ᵀ * Z k)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
          rw [hsub]
          ring

/-- Along a pure skew-symmetric gauge vector `Z_{M_a}`, `D C_j[Z_{M_a}] = [C_j, M_{a,j}]`. -/
theorem deepDImbalance_skew_gauge
    {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights (m + 1) dims R) (M : GaugeTuple m dims R)
    (hskew : ∀ j : Fin m, (M j)ᵀ = -M j) (j : Fin m) :
    deepDImbalance W (deepGaugeVec W M) j = comm (deepImbalance W j) (M j) := by
  let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hLt : (deepGaugeLeft M j0)ᵀ = -deepGaugeLeft M j0 := by
    refine Fin.cases (by simp) (fun i => by simp [hskew i]) j0
  have hRt : (deepGaugeRight M j1)ᵀ = -deepGaugeRight M j1 := by
    refine Fin.lastCases (by simp) (fun i => by simp [hskew i]) j1
  unfold deepDImbalance deepGaugeVec deepImbalance comm
  change ((W j0 * deepGaugeLeft M j0 - deepGaugeRight M j0 * W j0) * (W j0)ᵀ +
            W j0 * (W j0 * deepGaugeLeft M j0 - deepGaugeRight M j0 * W j0)ᵀ) -
          ((W j1 * deepGaugeLeft M j1 - deepGaugeRight M j1 * W j1)ᵀ * W j1 +
            (W j1)ᵀ * (W j1 * deepGaugeLeft M j1 - deepGaugeRight M j1 * W j1)) =
        (W j0 * (W j0)ᵀ - (W j1)ᵀ * W j1) * M j - M j * (W j0 * (W j0)ᵀ - (W j1)ᵀ * W j1)
  have hR0 : deepGaugeRight M j0 = M j := deepGaugeRight_mk_castSucc M j
  have hL1 : deepGaugeLeft M j1 = M j := deepGaugeLeft_mk_succ M j
  rw [hR0, hL1]
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, hLt, hRt, hskew j,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  abel

/-! ### 2. Exact Coupled Tridiagonal `L`-Layer Lyapunov Equation & Energy Identity -/

/-- Symmetric part tuple `(M_s)_j = (M_j + M_jᵀ) / 2`. -/
noncomputable def gaugeSymPart {m : ℕ} {dims : ℕ → ℕ} (M : GaugeTuple m dims ℝ) :
    GaugeTuple m dims ℝ :=
  fun j => symPart (M j)

/-- Skew-symmetric part tuple `(M_a)_j = (M_j - M_jᵀ) / 2`. -/
noncomputable def gaugeSkewPart {m : ℕ} {dims : ℕ → ℕ} (M : GaugeTuple m dims ℝ) :
    GaugeTuple m dims ℝ :=
  fun j => skewPart (M j)

lemma gaugeSymPart_add_gaugeSkewPart {m : ℕ} {dims : ℕ → ℕ} (M : GaugeTuple m dims ℝ) :
    gaugeSymPart M + gaugeSkewPart M = M := by
  funext j
  exact symPart_add_skewPart (M j)

lemma gaugeSymPart_transpose {m : ℕ} {dims : ℕ → ℕ} (M : GaugeTuple m dims ℝ) (j : Fin m) :
    (gaugeSymPart M j)ᵀ = gaugeSymPart M j :=
  symPart_transpose (M j)

lemma gaugeSkewPart_transpose {m : ℕ} {dims : ℕ → ℕ} (M : GaugeTuple m dims ℝ) (j : Fin m) :
    (gaugeSkewPart M j)ᵀ = -gaugeSkewPart M j :=
  skewPart_transpose (M j)

/-- Lower off-diagonal tridiagonal coupling `W_j M_{j-1,s} W_jᵀ` (`0` at `j = 0`). -/
noncomputable def deepSymPrev {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) ℝ :=
  W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
    deepGaugeLeft (gaugeSymPart M) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ *
    (W ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ

/-- Upper off-diagonal tridiagonal coupling `W_{j+1}ᵀ M_{j+1,s} W_{j+1}` (`0` at `j = m - 1`). -/
noncomputable def deepSymNext {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) ℝ :=
  (W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ *
    deepGaugeRight (gaugeSymPart M) ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ *
    W ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- **Exact Coupled Tridiagonal `L`-Layer Lyapunov Equation**:
`D C_j[Z_M] = -{M_{j,s}, G_j} + [C_j, M_{j,a}] + 2 (W_j M_{j-1,s} W_jᵀ + W_{j+1}ᵀ M_{j+1,s} W_{j+1})`. -/
theorem deepDImbalance_gauge_lyapunov
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) (j : Fin m) :
    deepDImbalance W (deepGaugeVec W M) j =
      -anticomm (gaugeSymPart M j) (deepGramSum W j) +
      comm (deepImbalance W j) (gaugeSkewPart M j) +
      (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j) := by
  have hM : M = gaugeSymPart M + gaugeSkewPart M := (gaugeSymPart_add_gaugeSkewPart M).symm
  have hsym : deepDImbalance W (deepGaugeVec W (gaugeSymPart M)) j =
      -anticomm (gaugeSymPart M j) (deepGramSum W j) +
      (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j) := by
    let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    have hLt : (deepGaugeLeft (gaugeSymPart M) j0)ᵀ =
        deepGaugeLeft (gaugeSymPart M) j0 := by
      refine Fin.cases (by simp) (fun i => by simp [gaugeSymPart_transpose M i]) j0
    have hRt : (deepGaugeRight (gaugeSymPart M) j1)ᵀ =
        deepGaugeRight (gaugeSymPart M) j1 := by
      refine Fin.lastCases (by simp) (fun i => by simp [gaugeSymPart_transpose M i]) j1
    unfold deepDImbalance deepGaugeVec anticomm deepGramSum deepSymPrev deepSymNext
    change ((W j0 * deepGaugeLeft (gaugeSymPart M) j0 -
              deepGaugeRight (gaugeSymPart M) j0 * W j0) * (W j0)ᵀ +
            W j0 * (W j0 * deepGaugeLeft (gaugeSymPart M) j0 -
              deepGaugeRight (gaugeSymPart M) j0 * W j0)ᵀ) -
          ((W j1 * deepGaugeLeft (gaugeSymPart M) j1 -
              deepGaugeRight (gaugeSymPart M) j1 * W j1)ᵀ * W j1 +
            (W j1)ᵀ * (W j1 * deepGaugeLeft (gaugeSymPart M) j1 -
              deepGaugeRight (gaugeSymPart M) j1 * W j1)) = _
    have hR0 : deepGaugeRight (gaugeSymPart M) j0 = gaugeSymPart M j :=
      deepGaugeRight_mk_castSucc (gaugeSymPart M) j
    have hL1 : deepGaugeLeft (gaugeSymPart M) j1 = gaugeSymPart M j :=
      deepGaugeLeft_mk_succ (gaugeSymPart M) j
    rw [hR0, hL1]
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, hLt, hRt, gaugeSymPart_transpose M j,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, two_smul]
    abel
  have hskew := deepDImbalance_skew_gauge W (gaugeSkewPart M) (gaugeSkewPart_transpose M) j
  have hlin : deepDImbalance W (deepGaugeVec W M) j =
      deepDImbalance W (deepGaugeVec W (gaugeSymPart M)) j +
      deepDImbalance W (deepGaugeVec W (gaugeSkewPart M)) j := by
    conv_lhs => rw [hM]
    rw [deepGaugeVec_add, deepDImbalance_add]
  rw [hlin, hsym, hskew]
  abel

/-- Reduction check: at `L = 2` (`m = 1`), the tridiagonal off-diagonal terms vanish and
`deepDImbalance_gauge_lyapunov` reproduces C02's `-{M_s, G} + [C, M_a]` identically. -/
theorem deepDImbalance_gauge_lyapunov_eq_C02
    {dims : ℕ → ℕ} (W : DeepWeights 2 dims ℝ) (M : GaugeTuple 1 dims ℝ) :
    deepSymPrev W M ⟨0, by decide⟩ = 0 ∧
    deepSymNext W M ⟨0, by decide⟩ = 0 ∧
    deepDImbalance W (deepGaugeVec W M) ⟨0, by decide⟩ =
      -anticomm (symPart (M ⟨0, by decide⟩)) (gramSum (W ⟨0, by decide⟩) (W ⟨1, by decide⟩)) +
      comm (imbalance (W ⟨0, by decide⟩) (W ⟨1, by decide⟩)) (skewPart (M ⟨0, by decide⟩)) := by
  have hp : deepSymPrev W M ⟨0, by decide⟩ = 0 := by
    unfold deepSymPrev
    rw [deepGaugeLeft_mk_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hn : deepSymNext W M ⟨0, by decide⟩ = 0 := by
    unfold deepSymNext
    rw [deepGaugeRight_mk_last, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨hp, hn, ?_⟩
  rw [deepDImbalance_gauge_lyapunov W M ⟨0, by decide⟩, hp, hn, add_zero, smul_zero, add_zero]
  rfl

/-- **Exact `L`-Layer Lyapunov Energy Identity**:
`∑_j ⟨M_{j,s}, D C_j[Z_M]⟩_F = -2 ‖Z_{M_s}‖_F² + ∑_j ⟨M_{j,s}, [C_j, M_{j,a}]⟩_F`. -/
theorem deep_lyapunov_energy_identity
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ) :
    ∑ j : Fin m, frobInner (gaugeSymPart M j) (deepDImbalance W (deepGaugeVec W M) j) =
      -(2 : ℝ) * deepFrobInner (deepGaugeVec W (gaugeSymPart M))
          (deepGaugeVec W (gaugeSymPart M)) +
      ∑ j : Fin m, frobInner (gaugeSymPart M j) (comm (deepImbalance W j) (gaugeSkewPart M j)) := by
  have hM : M = gaugeSymPart M + gaugeSkewPart M := (gaugeSymPart_add_gaugeSkewPart M).symm
  have hsplit : ∀ j : Fin m,
      frobInner (gaugeSymPart M j) (deepDImbalance W (deepGaugeVec W M) j) =
      frobInner (gaugeSymPart M j) (deepDImbalance W (deepGaugeVec W (gaugeSymPart M)) j) +
      frobInner (gaugeSymPart M j) (comm (deepImbalance W j) (gaugeSkewPart M j)) := by
    intro j
    have hd : deepDImbalance W (deepGaugeVec W M) j =
        deepDImbalance W (deepGaugeVec W (gaugeSymPart M)) j +
        comm (deepImbalance W j) (gaugeSkewPart M j) := by
      conv_lhs => rw [hM]
      rw [deepGaugeVec_add, deepDImbalance_add,
        deepDImbalance_skew_gauge W (gaugeSkewPart M) (gaugeSkewPart_transpose M) j]
    rw [hd]
    simp only [frobInner, Matrix.mul_add, Matrix.trace_add]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  rw [moment_map_adjoint_identity W (deepGaugeVec W (gaugeSymPart M)) (gaugeSymPart M)
    (gaugeSymPart_transpose M)]

/-! ### 3. Explicit Calculus Lie Bracket `[X_U, X_V]` & Balanced `∏ O(d_{j+1})` Holonomy Theorem -/

/-- Directional derivative of `prefixProd W i` along `dW`. -/
def prefixProdDeriv {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R) : (i : ℕ) → i ≤ L → Matrix (Fin (dims i)) (Fin (dims 0)) R
  | 0, _ => 0
  | i + 1, hi =>
      dW ⟨i, hi⟩ * prefixProd W i (Nat.le_of_lt hi) +
        W ⟨i, hi⟩ * prefixProdDeriv W dW i (Nat.le_of_lt hi)

/-- Directional derivative of `suffixProd W i` along `dW`. -/
def suffixProdDeriv {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R) (i : ℕ) (_hi : i ≤ L) :
    Matrix (Fin (dims L)) (Fin (dims i)) R :=
  if h : i < L then
    suffixProdDeriv W dW (i + 1) h * W ⟨i, h⟩ + suffixProd W (i + 1) h * dW ⟨i, h⟩
  else 0
termination_by L - i

lemma suffixProdDeriv_self {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R) :
    suffixProdDeriv W dW L (le_refl L) = 0 := by
  rw [suffixProdDeriv]; simp

lemma suffixProdDeriv_step {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R) (i : ℕ) (hi : i < L) :
    suffixProdDeriv W dW i (Nat.le_of_lt hi) =
      suffixProdDeriv W dW (i + 1) hi * W ⟨i, hi⟩ + suffixProd W (i + 1) hi * dW ⟨i, hi⟩ := by
  rw [suffixProdDeriv, dif_pos hi]

/-- Explicit directional derivative `D(X_U)(W)[dW]`. -/
def deepHorizStepDeriv {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W dW : DeepWeights L dims R)
    (U : Matrix (Fin (dims L)) (Fin (dims 0)) R) : DeepWeights L dims R :=
  fun k =>
    (suffixProdDeriv W dW (k.val + 1) k.isLt)ᵀ * U *
        (prefixProd W k.val (Nat.le_of_lt k.isLt))ᵀ +
      (suffixProd W (k.val + 1) k.isLt)ᵀ * U *
        (prefixProdDeriv W dW k.val (Nat.le_of_lt k.isLt))ᵀ

/-- Explicit horizontal Lie bracket `[X_U, X_V] = D(X_V)[X_U] - D(X_U)[X_V]`. -/
def deepHorizLieBracket {L : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights L dims R)
    (U V : Matrix (Fin (dims L)) (Fin (dims 0)) R) : DeepWeights L dims R :=
  deepHorizStepDeriv W (deepHorizStep W U) V - deepHorizStepDeriv W (deepHorizStep W V) U

private lemma hasDerivAt_prefixProd_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t) :
    ∀ (i : ℕ) (hi : i ≤ L) (a : Fin (dims i)) (b : Fin (dims 0)),
      HasDerivAt (fun τ => prefixProd (W τ) i hi a b) (prefixProdDeriv (W t) dW i hi a b) t
  | 0, _, a, b => by
      simpa [prefixProd, prefixProdDeriv] using hasDerivAt_const t ((1 : Matrix _ _ ℝ) a b)
  | i + 1, hi, a, b => by
      have ih := hasDerivAt_prefixProd_entry W dW t hW i (Nat.le_of_lt hi)
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims i)))) fun c _ =>
        (hW ⟨i, hi⟩ a c).mul (ih c b)
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only
        rw [prefixProd_succ (W τ) i hi, Matrix.mul_apply]
        simp only [Pi.mul_apply]
      · simp only [prefixProdDeriv, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

private lemma hasDerivAt_suffixProd_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t) :
    ∀ (d i : ℕ) (h : i + d = L) (a : Fin (dims L)) (b : Fin (dims i)),
      HasDerivAt (fun τ => suffixProd (W τ) i (by omega) a b)
        (suffixProdDeriv (W t) dW i (by omega) a b) t
  | 0, i, h, a, b => by
      have hi : i = L := by omega
      subst hi
      have hconst : ∀ τ, suffixProd (W τ) i (le_refl i) a b =
          (1 : Matrix (Fin (dims i)) (Fin (dims i)) ℝ) a b := fun τ =>
        congrArg (fun M : Matrix _ _ ℝ => M a b) (suffixProd_self (W τ))
      rw [suffixProdDeriv_self]
      simpa only [Matrix.zero_apply] using
        (hasDerivAt_const t ((1 : Matrix (Fin (dims i)) (Fin (dims i)) ℝ) a b)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hconst)
  | d + 1, i, h, a, b => by
      have hlt : i < L := by omega
      have ih := hasDerivAt_suffixProd_entry W dW t hW d (i + 1) (by omega)
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (i + 1))))) fun c _ =>
        (ih a c).mul (hW ⟨i, hlt⟩ c b)
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only
        rw [suffixProd_step (W τ) i hlt, Matrix.mul_apply]
        simp only [Pi.mul_apply]
      · rw [suffixProdDeriv_step (W t) dW i hlt]
        simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]

/-- Calculus verification that `deepHorizStepDeriv` is the exact entrywise derivative of
`deepHorizStep` along any curve `τ ↦ W τ` with velocity `dW` at `t`. -/
theorem hasDerivAt_deepHorizStep_entry
    {L : ℕ} {dims : ℕ → ℕ}
    (W : ℝ → DeepWeights L dims ℝ) (dW : DeepWeights L dims ℝ) (t : ℝ)
    (hW : ∀ k a b, HasDerivAt (fun τ => W τ k a b) (dW k a b) t)
    (U : Matrix (Fin (dims L)) (Fin (dims 0)) ℝ)
    (k : Fin L) (a : Fin (dims (k.val + 1))) (b : Fin (dims k.val)) :
    HasDerivAt (fun τ => deepHorizStep (W τ) U k a b)
      (deepHorizStepDeriv (W t) dW U k a b) t := by
  have hS : ∀ x y, HasDerivAt (fun τ => suffixProd (W τ) (k.val + 1) k.isLt x y)
      (suffixProdDeriv (W t) dW (k.val + 1) k.isLt x y) t :=
    hasDerivAt_suffixProd_entry W dW t hW (L - (k.val + 1)) (k.val + 1) (by omega)
  have hP : ∀ x y, HasDerivAt (fun τ => prefixProd (W τ) k.val (Nat.le_of_lt k.isLt) x y)
      (prefixProdDeriv (W t) dW k.val (Nat.le_of_lt k.isLt) x y) t :=
    hasDerivAt_prefixProd_entry W dW t hW k.val (Nat.le_of_lt k.isLt)
  have hSU : ∀ c, HasDerivAt
      (fun τ => ((suffixProd (W τ) (k.val + 1) k.isLt)ᵀ * U) a c)
      (((suffixProdDeriv (W t) dW (k.val + 1) k.isLt)ᵀ * U) a c) t := by
    intro c
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims L)))) fun r _ =>
      (hS r a).mul_const (U r c)
    refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims 0)))) fun c _ =>
    (hSU c).mul (hP b c)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
  · dsimp only
    simp only [deepHorizStep, Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
  · simp only [deepHorizStepDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_add_distrib]

/-- Symmetric bilinear second variation of `C_j`. -/
private def deepBilinImbalance {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (A B : DeepWeights (m + 1) dims R) (j : Fin m) :
    Matrix (Fin (dims (j.val + 1))) (Fin (dims (j.val + 1))) R :=
  (B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ +
    A ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ * (B ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)ᵀ) -
  ((B ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ +
    (A ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)ᵀ * B ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private lemma deepBilinImbalance_symm {m : ℕ} {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (A B : DeepWeights (m + 1) dims R) (j : Fin m) :
    deepBilinImbalance A B j = deepBilinImbalance B A j := by
  unfold deepBilinImbalance
  abel

/-- For every depth `L = m + 1`, widths `dims`, weights `W`, and costates `U, V`,
the horizontal Lie bracket `[X_U, X_V]` is tangent to all `L - 1` imbalance level sets:
`D C_j[[X_U, X_V]] = 0`. -/
theorem deepDImbalance_horizLieBracket_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ) (j : Fin m) :
    deepDImbalance W (deepHorizLieBracket W U V) j = 0 := by
  let j0 : Fin (m + 1) := ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
  let j1 : Fin (m + 1) := ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
  have hcomp : ∀ (P Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
      (a b : Fin (dims (j.val + 1))),
      deepBilinImbalance (deepHorizStep W P) (deepHorizStep W Q) j a b +
      deepDImbalance W (deepHorizStepDeriv W (deepHorizStep W P) Q) j a b = 0 := by
    intro P Q a b
    let γ : ℝ → DeepWeights (m + 1) dims ℝ := fun τ => W + τ • deepHorizStep W P
    have hγ0 : γ 0 = W := by simp [γ]
    have hγ : ∀ k x y, HasDerivAt (fun τ => γ τ k x y) (deepHorizStep W P k x y) 0 := by
      intro k x y
      have := (hasDerivAt_id (0 : ℝ)).mul_const (deepHorizStep W P k x y)
      simpa [γ, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul] using this.const_add (W k x y)
    have hY : ∀ k x y, HasDerivAt (fun τ => deepHorizStep (γ τ) Q k x y)
        (deepHorizStepDeriv W (deepHorizStep W P) Q k x y) 0 := by
      intro k x y
      simpa [hγ0] using hasDerivAt_deepHorizStep_entry γ (deepHorizStep W P) 0 hγ Q k x y
    let A := deepHorizStep W P
    let B := deepHorizStep W Q
    let dB := deepHorizStepDeriv W A Q
    have hterm1 : HasDerivAt (fun τ => (deepHorizStep (γ τ) Q j0 * (γ τ j0)ᵀ) a b)
        ((dB j0 * (W j0)ᵀ + B j0 * (A j0)ᵀ) a b) 0 := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.val)))) fun c _ =>
        (hY j0 a c).mul (hγ j0 b c)
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only; simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
      · simp only [dB, B, A, hγ0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [Pi.mul_apply]
    have hterm2 : HasDerivAt (fun τ => (γ τ j0 * (deepHorizStep (γ τ) Q j0)ᵀ) a b)
        ((A j0 * (B j0)ᵀ + W j0 * (dB j0)ᵀ) a b) 0 := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims j.val)))) fun c _ =>
        (hγ j0 a c).mul (hY j0 b c)
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only; simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
      · simp only [dB, B, A, hγ0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [Pi.mul_apply]
    have hterm3 : HasDerivAt (fun τ => ((deepHorizStep (γ τ) Q j1)ᵀ * γ τ j1) a b)
        (((dB j1)ᵀ * W j1 + (B j1)ᵀ * A j1) a b) 0 := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (j.val + 1 + 1)))))
        fun c _ => (hY j1 c a).mul (hγ j1 c b)
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only; simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
      · simp only [dB, B, A, hγ0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [Pi.mul_apply]
    have hterm4 : HasDerivAt (fun τ => ((γ τ j1)ᵀ * deepHorizStep (γ τ) Q j1) a b)
        (((A j1)ᵀ * B j1 + (W j1)ᵀ * dB j1) a b) 0 := by
      have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (dims (j.val + 1 + 1)))))
        fun c _ => (hγ j1 c a).mul (hY j1 c b)
      refine (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_)).congr_deriv ?_
      · dsimp only; simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.mul_apply]
        exact Finset.sum_congr rfl fun _ _ => rfl
      · simp only [dB, B, A, hγ0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [Pi.mul_apply]
    have hdiff := (hterm1.add hterm2).sub (hterm3.add hterm4)
    have hzero : ∀ τ, deepDImbalance (γ τ) (deepHorizStep (γ τ) Q) j a b = 0 := by
      intro τ
      have h0 := congrArg (fun M : Matrix _ _ ℝ => M a b)
        (deepImbalance_tangent_deriv_eq_zero (γ τ) Q j)
      simpa only [deepDImbalance, Matrix.zero_apply] using h0
    have huniq := hdiff.unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => by
          simpa only [deepDImbalance, j0, j1, Matrix.sub_apply, Matrix.add_apply] using hzero τ))
    change ((dB j0 * (W j0)ᵀ + B j0 * (A j0)ᵀ) a b + (A j0 * (B j0)ᵀ + W j0 * (dB j0)ᵀ) a b) -
        (((dB j1)ᵀ * W j1 + (B j1)ᵀ * A j1) a b + ((A j1)ᵀ * B j1 + (W j1)ᵀ * dB j1) a b) = 0
      at huniq
    change ((B j0 * (A j0)ᵀ + A j0 * (B j0)ᵀ) - ((B j1)ᵀ * A j1 + (A j1)ᵀ * B j1)) a b +
        ((dB j0 * (W j0)ᵀ + W j0 * (dB j0)ᵀ) - ((dB j1)ᵀ * W j1 + (W j1)ᵀ * dB j1)) a b = 0
    simp only [Matrix.sub_apply, Matrix.add_apply] at huniq ⊢
    linarith
  ext a b
  have h1 := hcomp U V a b
  have h2 := hcomp V U a b
  have hsym := congrFun (congrFun
    (deepBilinImbalance_symm (deepHorizStep W U) (deepHorizStep W V) j) a) b
  have hsub := congrFun (congrFun (deepDImbalance_sub W
    (deepHorizStepDeriv W (deepHorizStep W U) V)
    (deepHorizStepDeriv W (deepHorizStep W V) U) j) a) b
  unfold deepHorizLieBracket
  rw [hsub, Matrix.sub_apply, Matrix.zero_apply]
  rw [hsym] at h1
  linarith

/-- Whenever `[X_U, X_V] = v + X_Q`, the vertical component `v` preserves all imbalances
(`D C_j[v] = 0`). -/
theorem deepDImbalance_vertPart_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (v : DeepWeights (m + 1) dims ℝ)
    (hdecomp : deepHorizLieBracket W U V = v + deepHorizStep W Q) (j : Fin m) :
    deepDImbalance W v j = 0 := by
  have hv : v = deepHorizLieBracket W U V - deepHorizStep W Q := by
    rw [hdecomp, add_sub_cancel_right]
  rw [hv, deepDImbalance_sub, deepDImbalance_horizLieBracket_eq_zero]
  have hq : deepDImbalance W (deepHorizStep W Q) j = 0 :=
    deepImbalance_tangent_deriv_eq_zero W Q j
  rw [hq, sub_self]

/-- **Balanced `∏ O(d_{j+1})` Holonomy Theorem (ZERO full-rank assumption!)**:
If every internal boundary is balanced (`C_j = c_j I`) and `D C_j[Z_M] = 0` for all `j`,
then `Z_{M_s} = 0` identically, so `Z_M = Z_{M_a}` stays strictly inside skew-symmetric
`∏_{j=0}^{m-1} O(d_{j+1})` gauge symmetry! -/
theorem balanced_deep_gaugeVec_symPart_eq_zero
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    deepGaugeVec W (gaugeSymPart M) = 0 ∧
    deepGaugeVec W M = deepGaugeVec W (gaugeSkewPart M) := by
  have hE := deep_lyapunov_energy_identity W M
  have hlhs : ∑ j : Fin m, frobInner (gaugeSymPart M j) (deepDImbalance W (deepGaugeVec W M) j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hDC j, frobInner]
  have hcomm : ∑ j : Fin m,
      frobInner (gaugeSymPart M j) (comm (deepImbalance W j) (gaugeSkewPart M j)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hc0 : comm (deepImbalance W j) (gaugeSkewPart M j) = 0 := by
        simp [comm, hbal j]
      simp [hc0, frobInner]
  rw [hlhs, hcomm, add_zero] at hE
  have hnorm0 : deepFrobInner (deepGaugeVec W (gaugeSymPart M))
      (deepGaugeVec W (gaugeSymPart M)) = 0 := by linarith
  have hz0 : deepGaugeVec W (gaugeSymPart M) = 0 := deepFrobInner_self_eq_zero hnorm0
  refine ⟨hz0, ?_⟩
  conv_lhs => rw [(gaugeSymPart_add_gaugeSkewPart M).symm]
  rw [deepGaugeVec_add, hz0, zero_add]

/-- Injectivity of `M ↦ Z_M` when layers `0, …, m - 1` have full row rank (`IsUnit (W_k W_kᵀ)`). -/
theorem deepGaugeVec_injective_of_leftFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (M : GaugeTuple m dims ℝ) (hZ : deepGaugeVec W M = 0) : M = 0 := by
  have haux : ∀ (i : ℕ) (hi : i < m), M ⟨i, hi⟩ = 0 := by
    intro i
    induction i with
    | zero =>
        intro hi
        let k0 : Fin (m + 1) := ⟨0, Nat.lt_succ_of_lt hi⟩
        have hk : W k0 * deepGaugeLeft M k0 - deepGaugeRight M k0 * W k0 = 0 := congrFun hZ k0
        have hR0 : deepGaugeRight M k0 = M ⟨0, hi⟩ := deepGaugeRight_mk_castSucc M ⟨0, hi⟩
        rw [deepGaugeLeft_mk_zero, hR0, Matrix.mul_zero, zero_sub, neg_eq_zero] at hk
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hL k0 hi)
        calc M ⟨0, hi⟩
            = M ⟨0, hi⟩ * ((W k0 * (W k0)ᵀ) * (W k0 * (W k0)ᵀ)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (M ⟨0, hi⟩ * W k0) * (W k0)ᵀ * (W k0 * (W k0)ᵀ)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hk, Matrix.zero_mul, Matrix.zero_mul]
    | succ i ih =>
        intro hi
        have hprev : M ⟨i, Nat.lt_of_succ_lt hi⟩ = 0 := ih (Nat.lt_of_succ_lt hi)
        let ki : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_lt hi⟩
        have hk : W ki * deepGaugeLeft M ki - deepGaugeRight M ki * W ki = 0 := congrFun hZ ki
        have hLi : deepGaugeLeft M ki = M ⟨i, Nat.lt_of_succ_lt hi⟩ :=
          deepGaugeLeft_mk_succ M ⟨i, Nat.lt_of_succ_lt hi⟩
        have hRi : deepGaugeRight M ki = M ⟨i + 1, hi⟩ :=
          deepGaugeRight_mk_castSucc M ⟨i + 1, hi⟩
        rw [hLi, hRi, hprev, Matrix.mul_zero, zero_sub, neg_eq_zero] at hk
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hL ki hi)
        calc M ⟨i + 1, hi⟩
            = M ⟨i + 1, hi⟩ * ((W ki * (W ki)ᵀ) * (W ki * (W ki)ᵀ)⁻¹) := by
                rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
          _ = (M ⟨i + 1, hi⟩ * W ki) * (W ki)ᵀ * (W ki * (W ki)ᵀ)⁻¹ := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hk, Matrix.zero_mul, Matrix.zero_mul]
  funext j
  exact haux j.val j.isLt

/-- Injectivity of `M ↦ Z_M` when layers `1, …, m` have full column rank (`IsUnit (W_kᵀ W_k)`). -/
theorem deepGaugeVec_injective_of_rightFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (M : GaugeTuple m dims ℝ) (hZ : deepGaugeVec W M = 0) : M = 0 := by
  have haux : ∀ (d i : ℕ) (h : i + d + 1 = m), M ⟨i, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero =>
        intro i h
        have hi : i < m := by omega
        have him : i + 1 = m := by omega
        let ki : Fin (m + 1) := ⟨i + 1, by omega⟩
        have hk : W ki * deepGaugeLeft M ki - deepGaugeRight M ki * W ki = 0 := congrFun hZ ki
        have hLi : deepGaugeLeft M ki = M ⟨i, hi⟩ := deepGaugeLeft_mk_succ M ⟨i, hi⟩
        have hRi : deepGaugeRight M ki = 0 := by
          have : ki = Fin.last m := Fin.ext (by simp [ki, him])
          rw [this, deepGaugeRight_last]
        rw [hLi, hRi, Matrix.zero_mul, sub_zero] at hk
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hR ki (Nat.succ_pos i))
        calc M ⟨i, hi⟩
            = (((W ki)ᵀ * W ki)⁻¹ * ((W ki)ᵀ * W ki)) * M ⟨i, hi⟩ := by
                rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
          _ = ((W ki)ᵀ * W ki)⁻¹ * ((W ki)ᵀ * (W ki * M ⟨i, hi⟩)) := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hk, Matrix.mul_zero, Matrix.mul_zero]
    | succ d ih =>
        intro i h
        have hi : i < m := by omega
        have hi1 : i + 1 < m := by omega
        have hnext : M ⟨i + 1, hi1⟩ = 0 := ih (i + 1) (by omega)
        let ki : Fin (m + 1) := ⟨i + 1, by omega⟩
        have hk : W ki * deepGaugeLeft M ki - deepGaugeRight M ki * W ki = 0 := congrFun hZ ki
        have hLi : deepGaugeLeft M ki = M ⟨i, hi⟩ := deepGaugeLeft_mk_succ M ⟨i, hi⟩
        have hRi : deepGaugeRight M ki = M ⟨i + 1, hi1⟩ :=
          deepGaugeRight_mk_castSucc M ⟨i + 1, hi1⟩
        rw [hLi, hRi, hnext, Matrix.zero_mul, sub_zero] at hk
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hR ki (Nat.succ_pos i))
        calc M ⟨i, hi⟩
            = (((W ki)ᵀ * W ki)⁻¹ * ((W ki)ᵀ * W ki)) * M ⟨i, hi⟩ := by
                rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
          _ = ((W ki)ᵀ * W ki)⁻¹ * ((W ki)ᵀ * (W ki * M ⟨i, hi⟩)) := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hk, Matrix.mul_zero, Matrix.mul_zero]
  funext j
  exact haux (m - 1 - j.val) j.val (by omega)

/-- Under left full rank (`∀ k < m, IsUnit (W_k W_kᵀ)`), balanced boundaries force `M_{j,s} = 0`. -/
theorem balanced_deep_symPart_eq_zero_of_leftFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    gaugeSymPart M = 0 :=
  deepGaugeVec_injective_of_leftFullRank W hL (gaugeSymPart M)
    (balanced_deep_gaugeVec_symPart_eq_zero W M c hbal hDC).1

/-- Under right full rank (`∀ k > 0, IsUnit (W_kᵀ W_k)`), balanced boundaries force `M_{j,s} = 0`. -/
theorem balanced_deep_symPart_eq_zero_of_rightFullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (M : GaugeTuple m dims ℝ)
    (c : Fin m → ℝ)
    (hbal : ∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) :
    gaugeSymPart M = 0 :=
  deepGaugeVec_injective_of_rightFullRank W hR (gaugeSymPart M)
    (balanced_deep_gaugeVec_symPart_eq_zero W M c hbal hDC).1

/-- Sharp depth separation (`L = 4` vs. C02's `L = 2`): with `W = (0, I, 0, I)`, ALL three
imbalance scalars are nonzero (`c = (-1, 1, -1)`), yet a nonzero symmetric gauge tuple
`M = (I, I, 0)` satisfies `Z_M = 0` and `D C_j[Z_M] = 0`! Thus unlike `L = 2`, `∀ j, c_j ≠ 0`
alone does NOT force `M_{j,s} = 0` at `L ≥ 4` (only `Z_{M_s} = 0` holds unconditionally). -/
theorem l4_nonzero_balanced_sym_kernel_counterexample :
    let dims : ℕ → ℕ := fun _ => 1
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : DeepWeights 4 dims ℝ := ![0, I1, 0, I1]
    let c : Fin 3 → ℝ := ![-1, 1, -1]
    let M : GaugeTuple 3 dims ℝ := ![I1, I1, 0]
    (∀ j : Fin 3, c j ≠ 0) ∧
    (∀ j : Fin 3, deepImbalance W j = c j • I1) ∧
    deepGaugeVec W M = 0 ∧
    (∀ j : Fin 3, deepDImbalance W (deepGaugeVec W M) j = 0) ∧
    gaugeSymPart M ≠ 0 := by
  intro dims I1 W c M
  have hZ : deepGaugeVec W M = 0 := by
    funext k; ext x y
    fin_cases k
    · change deepGaugeVec W M ⟨0, by decide⟩ x y = 0
      fin_cases x; fin_cases y
      simp [W, M, I1, deepGaugeVec, deepGaugeLeft_mk_zero, deepGaugeRight_mk_castSucc]
    · change deepGaugeVec W M ⟨1, by decide⟩ x y = 0
      fin_cases x; fin_cases y
      unfold deepGaugeVec
      have hL1 : deepGaugeLeft M ⟨1, by decide⟩ = M ⟨0, by decide⟩ :=
        deepGaugeLeft_mk_succ M ⟨0, by decide⟩
      have hR1 : deepGaugeRight M ⟨1, by decide⟩ = M ⟨1, by decide⟩ :=
        deepGaugeRight_mk_castSucc M ⟨1, by decide⟩
      rw [hL1, hR1]
      simp [W, M, I1]
    · change deepGaugeVec W M ⟨2, by decide⟩ x y = 0
      fin_cases x; fin_cases y
      simp [W, M, I1, deepGaugeVec, deepGaugeLeft_mk_succ, deepGaugeRight_mk_castSucc]
    · change deepGaugeVec W M ⟨3, by decide⟩ x y = 0
      fin_cases x; fin_cases y
      unfold deepGaugeVec
      have hL3 : deepGaugeLeft M ⟨3, by decide⟩ = M ⟨2, by decide⟩ :=
        deepGaugeLeft_mk_succ M ⟨2, by decide⟩
      have hR3 : deepGaugeRight M ⟨3, by decide⟩ = 0 :=
        deepGaugeRight_mk_last M (by decide)
      rw [hL3, hR3]
      simp [W, M, I1]
  refine ⟨?_, ?_, hZ, ?_, ?_⟩
  · intro j; fin_cases j <;> norm_num [c]
  · intro j; ext a b; fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [W, c, I1, deepImbalance]
  · intro j; ext a b
    simp [hZ, deepDImbalance]
  · intro h0
    have h00 := congrFun (congrFun (congrFun h0 0) 0) 0
    simp [M, I1, gaugeSymPart, symPart] at h00

/-! ### 4. Full-Rank `𝒢_θ = V_θ`, Universal Orthogonal Decomposition & Full-Rank Holonomy -/

/-- Recursive right inverse `P_k⁺` of `prefixProd W k` under `hL`. -/
private noncomputable def prefixRightInv {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) : (i : ℕ) → i ≤ m → Matrix (Fin (dims 0)) (Fin (dims i)) ℝ
  | 0, _ => 1
  | i + 1, hi =>
      prefixRightInv W i (Nat.le_of_succ_le hi) *
        ((W ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩)ᵀ *
          (W ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ *
            (W ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩)ᵀ)⁻¹)

private lemma prefixProd_mul_rightInv {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ)) :
    ∀ (i : ℕ) (hi : i ≤ m),
      prefixProd W i (Nat.le_succ_of_le hi) * prefixRightInv W i hi = 1
  | 0, _ => by simp [prefixProd, prefixRightInv]
  | i + 1, hi => by
      have ih := prefixProd_mul_rightInv W hL i (Nat.le_of_succ_le hi)
      have hlt : i < m := hi
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hL ⟨i, Nat.lt_succ_of_lt hlt⟩ hlt)
      rw [prefixProd_succ W i (Nat.lt_succ_of_lt hlt), prefixRightInv]
      calc W ⟨i, Nat.lt_succ_of_lt hlt⟩ *
              prefixProd W i (Nat.le_of_lt (Nat.lt_succ_of_lt hlt)) *
              (prefixRightInv W i (Nat.le_of_succ_le hi) *
                ((W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ *
                  (W ⟨i, Nat.lt_succ_of_lt hlt⟩ * (W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ)⁻¹))
          = W ⟨i, Nat.lt_succ_of_lt hlt⟩ *
              (prefixProd W i (Nat.le_succ_of_le (Nat.le_of_succ_le hi)) *
                prefixRightInv W i (Nat.le_of_succ_le hi)) *
              ((W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ *
                (W ⟨i, Nat.lt_succ_of_lt hlt⟩ * (W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = (W ⟨i, Nat.lt_succ_of_lt hlt⟩ * (W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ) *
              (W ⟨i, Nat.lt_succ_of_lt hlt⟩ * (W ⟨i, Nat.lt_succ_of_lt hlt⟩)ᵀ)⁻¹ := by
              rw [ih, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := Matrix.mul_nonsing_inv _ hdet

private lemma prefixProd_mul_rightInv_gt {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ)) :
    ∀ (i k : ℕ) (hik : i < k) (hk : k ≤ m),
      ∃ T : Matrix (Fin (dims (i + 1))) (Fin (dims k)) ℝ,
        prefixProd W i (by omega) * prefixRightInv W k hk =
          (W ⟨i, by omega⟩)ᵀ * T
  | i, 0, hik, _ => by omega
  | i, k + 1, hik, hk => by
      by_cases heq : i = k
      · subst heq
        refine ⟨(W ⟨i, Nat.lt_succ_of_lt hk⟩ * (W ⟨i, Nat.lt_succ_of_lt hk⟩)ᵀ)⁻¹, ?_⟩
        rw [prefixRightInv, ← Matrix.mul_assoc,
          prefixProd_mul_rightInv W hL i (Nat.le_of_succ_le hk), Matrix.one_mul]
      · have hlt : i < k := by omega
        rcases prefixProd_mul_rightInv_gt W hL i k hlt (Nat.le_of_succ_le hk) with ⟨T, hT⟩
        refine ⟨T * ((W ⟨k, Nat.lt_succ_of_lt hk⟩)ᵀ *
          (W ⟨k, Nat.lt_succ_of_lt hk⟩ * (W ⟨k, Nat.lt_succ_of_lt hk⟩)ᵀ)⁻¹), ?_⟩
        rw [prefixRightInv, ← Matrix.mul_assoc, hT, Matrix.mul_assoc]

/-- Recursive left inverse `S_i⁺` of `suffixProd W i` (for `1 ≤ i ≤ m + 1`) under `hR`. -/
private noncomputable def suffixLeftInv {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ) (i : ℕ) (hi1 : 1 ≤ i) (_hi2 : i ≤ m + 1) :
    Matrix (Fin (dims i)) (Fin (dims (m + 1))) ℝ :=
  if h : i < m + 1 then
    (((W ⟨i, h⟩)ᵀ * W ⟨i, h⟩)⁻¹ * (W ⟨i, h⟩)ᵀ) *
      suffixLeftInv W (i + 1) (by omega) h
  else
    Matrix.of fun a b => if a.val = b.val then 1 else 0
termination_by m + 1 - i

private lemma suffixLeftInv_mul_suffixProd {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k)) :
    ∀ (d i : ℕ) (hi1 : 1 ≤ i) (h : i + d = m + 1),
      suffixLeftInv W i hi1 (by omega) * suffixProd W i (by omega) = 1
  | 0, i, hi1, h => by
      have hi : i = m + 1 := by omega
      subst hi
      rw [suffixLeftInv, dif_neg (Nat.lt_irrefl _), suffixProd_self, Matrix.mul_one]
      ext a b; simp [Matrix.of_apply, Matrix.one_apply, Fin.ext_iff]
  | d + 1, i, hi1, h => by
      have hlt : i < m + 1 := by omega
      have ih := suffixLeftInv_mul_suffixProd W hR d (i + 1) (by omega) (by omega)
      have hpos : 0 < (⟨i, hlt⟩ : Fin (m + 1)).val := Nat.lt_of_lt_of_le Nat.zero_lt_one hi1
      have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hR ⟨i, hlt⟩ hpos)
      rw [suffixLeftInv, dif_pos hlt, suffixProd_step W i hlt]
      calc (((W ⟨i, hlt⟩)ᵀ * W ⟨i, hlt⟩)⁻¹ * (W ⟨i, hlt⟩)ᵀ) *
              suffixLeftInv W (i + 1) (by omega) hlt *
              (suffixProd W (i + 1) hlt * W ⟨i, hlt⟩)
          = (((W ⟨i, hlt⟩)ᵀ * W ⟨i, hlt⟩)⁻¹ * (W ⟨i, hlt⟩)ᵀ) *
              (suffixLeftInv W (i + 1) (by omega) hlt * suffixProd W (i + 1) hlt) *
              W ⟨i, hlt⟩ := by simp only [Matrix.mul_assoc]
        _ = ((W ⟨i, hlt⟩)ᵀ * W ⟨i, hlt⟩)⁻¹ * ((W ⟨i, hlt⟩)ᵀ * W ⟨i, hlt⟩) := by
              rw [ih, Matrix.mul_one, Matrix.mul_assoc]
        _ = 1 := Matrix.nonsing_inv_mul _ hdet

/-- Forward-recursive gauge matrix `M_i` killing `r_i W_iᵀ = 0` for all `i < m`. -/
private noncomputable def gaugeElim {m : ℕ} {dims : ℕ → ℕ}
    (W v : DeepWeights (m + 1) dims ℝ) :
    (i : ℕ) → i < m → Matrix (Fin (dims (i + 1))) (Fin (dims (i + 1))) ℝ
  | 0, hi =>
      -(v ⟨0, Nat.lt_succ_of_lt hi⟩) * (W ⟨0, Nat.lt_succ_of_lt hi⟩)ᵀ *
        (W ⟨0, Nat.lt_succ_of_lt hi⟩ * (W ⟨0, Nat.lt_succ_of_lt hi⟩)ᵀ)⁻¹
  | i + 1, hi =>
      (W ⟨i + 1, Nat.lt_succ_of_lt hi⟩ * gaugeElim W v i (Nat.lt_of_succ_lt hi) -
        v ⟨i + 1, Nat.lt_succ_of_lt hi⟩) *
        (W ⟨i + 1, Nat.lt_succ_of_lt hi⟩)ᵀ *
        (W ⟨i + 1, Nat.lt_succ_of_lt hi⟩ * (W ⟨i + 1, Nat.lt_succ_of_lt hi⟩)ᵀ)⁻¹

/-- **Full-Rank Gauge Completeness (`𝒢_θ = V_θ = ker DΦ`) at Arbitrary Depth `L = m + 1`**:
Whenever `W_0, …, W_{m-1}` have full row rank (`hL`) and `W_1, …, W_m` have full column rank (`hR`),
every vertical vector `v ∈ ker DΦ` is uniquely an infinitesimal gauge vector `Z_M`. -/
theorem deepGauge_eq_ker_dRealize_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k))
    (v : DeepWeights (m + 1) dims ℝ) (hv : deepDRealize W v = 0) :
    ∃! M : GaugeTuple m dims ℝ, v = deepGaugeVec W M := by
  let M : GaugeTuple m dims ℝ := fun j => gaugeElim W v j.val j.isLt
  let r : DeepWeights (m + 1) dims ℝ := v - deepGaugeVec W M
  have hr_orth : ∀ (i : ℕ) (hi : i < m),
      r ⟨i, Nat.lt_succ_of_lt hi⟩ * (W ⟨i, Nat.lt_succ_of_lt hi⟩)ᵀ = 0 := by
    intro i hi
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hL ⟨i, Nat.lt_succ_of_lt hi⟩ hi)
    cases i with
    | zero =>
        let k0 : Fin (m + 1) := ⟨0, Nat.lt_succ_of_lt hi⟩
        have hM0 : M ⟨0, hi⟩ = -(v k0) * (W k0)ᵀ * (W k0 * (W k0)ᵀ)⁻¹ := rfl
        have hR0 : deepGaugeRight M k0 = M ⟨0, hi⟩ := deepGaugeRight_mk_castSucc M ⟨0, hi⟩
        have hrv : r k0 = v k0 + M ⟨0, hi⟩ * W k0 := by
          change v k0 - (W k0 * deepGaugeLeft M k0 - deepGaugeRight M k0 * W k0) = _
          rw [deepGaugeLeft_mk_zero, hR0, Matrix.mul_zero, zero_sub, sub_neg_eq_add]
        calc r k0 * (W k0)ᵀ
            = v k0 * (W k0)ᵀ + (M ⟨0, hi⟩ * W k0) * (W k0)ᵀ := by rw [hrv, Matrix.add_mul]
          _ = v k0 * (W k0)ᵀ + (-(v k0) * (W k0)ᵀ) * ((W k0 * (W k0)ᵀ)⁻¹ * (W k0 * (W k0)ᵀ)) := by
                rw [hM0]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.neg_mul, add_neg_cancel]
    | succ i =>
        let ki : Fin (m + 1) := ⟨i + 1, Nat.lt_succ_of_lt hi⟩
        let prev : Matrix (Fin (dims (i + 1))) (Fin (dims (i + 1))) ℝ :=
          M ⟨i, Nat.lt_of_succ_lt hi⟩
        have hMi : M ⟨i + 1, hi⟩ =
            (W ki * prev - v ki) * (W ki)ᵀ * (W ki * (W ki)ᵀ)⁻¹ := rfl
        have hLi : deepGaugeLeft M ki = prev := deepGaugeLeft_mk_succ M ⟨i, Nat.lt_of_succ_lt hi⟩
        have hRi : deepGaugeRight M ki = M ⟨i + 1, hi⟩ := deepGaugeRight_mk_castSucc M ⟨i + 1, hi⟩
        have hrv : r ki = -(W ki * prev - v ki) + M ⟨i + 1, hi⟩ * W ki := by
          change v ki - (W ki * deepGaugeLeft M ki - deepGaugeRight M ki * W ki) = _
          rw [hLi, hRi]
          abel
        calc r ki * (W ki)ᵀ
            = -(W ki * prev - v ki) * (W ki)ᵀ + (M ⟨i + 1, hi⟩ * W ki) * (W ki)ᵀ := by
                rw [hrv, Matrix.add_mul]
          _ = -(W ki * prev - v ki) * (W ki)ᵀ +
                ((W ki * prev - v ki) * (W ki)ᵀ) * ((W ki * (W ki)ᵀ)⁻¹ * (W ki * (W ki)ᵀ)) := by
                rw [hMi]; simp only [Matrix.mul_assoc]
          _ = 0 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, Matrix.neg_mul, neg_add_cancel]
  have hker_r : deepDRealize W r = 0 := by
    have hlin : deepDRealize W r = deepDRealize W v - deepDRealize W (deepGaugeVec W M) := by
      unfold deepDRealize r
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
    rw [hlin, hv, deepGaugeVec_mem_ker_dRealize, sub_self]
  have hr_zero : ∀ (d k : ℕ) (hkm : k ≤ m) (_hd : m - k ≤ d), r ⟨k, Nat.lt_succ_of_le hkm⟩ = 0 := by
    intro d
    induction d with
    | zero =>
        intro k hkm hd
        have hk : k = m := by omega
        have hmul := congrArg (fun A => A * prefixRightInv W k hkm) hker_r
        simp only [deepDRealize, Matrix.sum_mul, Matrix.zero_mul] at hmul
        have hsingle : ∀ i : Fin (m + 1), i ≠ ⟨k, Nat.lt_succ_of_le hkm⟩ →
            suffixProd W (i.val + 1) i.isLt * r i *
              prefixProd W i.val (Nat.le_of_lt i.isLt) * prefixRightInv W k hkm = 0 := by
          intro i hne
          have hilt : i.val < k := by
            have : i.val ≠ k := fun he => hne (Fin.ext he)
            omega
          rcases prefixProd_mul_rightInv_gt W hL i.val k hilt hkm with ⟨T, hT⟩
          rw [Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt * r i), hT]
          rw [← Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt * r i),
            Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt)]
          rw [hr_orth i.val (by omega), Matrix.mul_zero, Matrix.zero_mul]
        rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hkm⟩ (fun i _ hne => hsingle i hne)
          (fun h => (h (Finset.mem_univ _)).elim)] at hmul
        have hSr : suffixProd W (k + 1) (Nat.lt_succ_of_le hkm) * r ⟨k, Nat.lt_succ_of_le hkm⟩ = 0 := by
          simpa only [Matrix.mul_assoc, prefixProd_mul_rightInv W hL k hkm, Matrix.mul_one] using hmul
        have hleft := suffixLeftInv_mul_suffixProd W hR (m - k) (k + 1) (by omega) (by omega)
        calc r ⟨k, Nat.lt_succ_of_le hkm⟩
            = (suffixLeftInv W (k + 1) (by omega) (Nat.lt_succ_of_le hkm) *
                suffixProd W (k + 1) (Nat.lt_succ_of_le hkm)) * r ⟨k, Nat.lt_succ_of_le hkm⟩ := by
                rw [hleft, Matrix.one_mul]
          _ = suffixLeftInv W (k + 1) (by omega) (Nat.lt_succ_of_le hkm) *
                (suffixProd W (k + 1) (Nat.lt_succ_of_le hkm) * r ⟨k, Nat.lt_succ_of_le hkm⟩) := by
                rw [Matrix.mul_assoc]
          _ = 0 := by rw [hSr, Matrix.mul_zero]
    | succ d ih =>
        intro k hkm hd
        have hmul := congrArg (fun A => A * prefixRightInv W k hkm) hker_r
        simp only [deepDRealize, Matrix.sum_mul, Matrix.zero_mul] at hmul
        have hsingle : ∀ i : Fin (m + 1), i ≠ ⟨k, Nat.lt_succ_of_le hkm⟩ →
            suffixProd W (i.val + 1) i.isLt * r i *
              prefixProd W i.val (Nat.le_of_lt i.isLt) * prefixRightInv W k hkm = 0 := by
          intro i hne
          have hne_v : i.val ≠ k := fun he => hne (Fin.ext he)
          by_cases hlt : i.val < k
          · rcases prefixProd_mul_rightInv_gt W hL i.val k hlt hkm with ⟨T, hT⟩
            rw [Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt * r i), hT]
            rw [← Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt * r i),
              Matrix.mul_assoc (suffixProd W (i.val + 1) i.isLt)]
            rw [hr_orth i.val (by omega), Matrix.mul_zero, Matrix.zero_mul]
          · have hri : r i = 0 := ih i.val (by omega) (by omega)
            rw [hri, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
        rw [Finset.sum_eq_single ⟨k, Nat.lt_succ_of_le hkm⟩ (fun i _ hne => hsingle i hne)
          (fun h => (h (Finset.mem_univ _)).elim)] at hmul
        have hSr : suffixProd W (k + 1) (Nat.lt_succ_of_le hkm) * r ⟨k, Nat.lt_succ_of_le hkm⟩ = 0 := by
          simpa only [Matrix.mul_assoc, prefixProd_mul_rightInv W hL k hkm, Matrix.mul_one] using hmul
        have hleft := suffixLeftInv_mul_suffixProd W hR (m - k) (k + 1) (by omega) (by omega)
        calc r ⟨k, Nat.lt_succ_of_le hkm⟩
            = (suffixLeftInv W (k + 1) (by omega) (Nat.lt_succ_of_le hkm) *
                suffixProd W (k + 1) (Nat.lt_succ_of_le hkm)) * r ⟨k, Nat.lt_succ_of_le hkm⟩ := by
                rw [hleft, Matrix.one_mul]
          _ = suffixLeftInv W (k + 1) (by omega) (Nat.lt_succ_of_le hkm) *
                (suffixProd W (k + 1) (Nat.lt_succ_of_le hkm) * r ⟨k, Nat.lt_succ_of_le hkm⟩) := by
                rw [Matrix.mul_assoc]
          _ = 0 := by rw [hSr, Matrix.mul_zero]
  have hr_all : r = 0 := by
    funext k
    exact hr_zero m k.val (by omega) (by omega)
  refine ⟨M, sub_eq_zero.mp hr_all, ?_⟩
  intro M' hM'
  have hdiff : deepGaugeVec W (M' - M) = 0 := by
    rw [deepGaugeVec_sub, ← hM', ← sub_eq_zero.mp hr_all, sub_self]
  exact sub_eq_zero.mp (deepGaugeVec_injective_of_leftFullRank W hL (M' - M) hdiff)

/-- Universal orthogonal decomposition on `DeepWeights (m + 1) dims ℝ` with NO rank assumption:
every tangent vector `Z` decomposes uniquely as `v + X_Q` with `v ∈ ker DΦ` and `X_Q ∈ im DΦ*`. -/
theorem exists_unique_orth_decomp_deep
    {m : ℕ} {dims : ℕ → ℕ}
    (W Z : DeepWeights (m + 1) dims ℝ) :
    ∃! v : DeepWeights (m + 1) dims ℝ,
      deepDRealize W v = 0 ∧
      ∃ Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ, Z = v + deepHorizStep W Q := by
  let ι := Σ k : Fin (m + 1), Fin (dims (k.val + 1)) × Fin (dims k.val)
  let toE : DeepWeights (m + 1) dims ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun A => WithLp.toLp 2 fun ⟨k, a, b⟩ => A k a b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinner : ∀ A B : DeepWeights (m + 1) dims ℝ,
      inner ℝ (toE A) (toE B) = deepFrobInner A B := by
    intro A B
    simp only [toE, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, Fintype.sum_sigma, Fintype.sum_prod_type, deepFrobInner, frobInner,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  let Hmap : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun Q => toE (deepHorizStep W Q)
      map_add' := fun U V => by
        ext ⟨k, a, b⟩
        simp only [toE, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, deepHorizStep,
          Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun c U => by
        ext ⟨k, a, b⟩
        simp only [toE, LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, deepHorizStep,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, RingHom.id_apply] }
  let Hsub : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.range Hmap
  let hE : EuclideanSpace ℝ ι := Hsub.starProjection (toE Z)
  have hhE_mem : hE ∈ Hsub := Submodule.starProjection_apply_mem Hsub (toE Z)
  obtain ⟨Q, hQ⟩ := hhE_mem
  have hv_orth : ∀ Q' : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ,
      inner ℝ (toE Z - hE) (Hmap Q') = 0 := by
    intro Q'
    have hmem : toE Z - hE ∈ Submodule.orthogonal Hsub := Submodule.sub_starProjection_mem_orthogonal (toE Z)
    rw [real_inner_comm]
    exact hmem (Hmap Q') ⟨Q', rfl⟩
  let v : DeepWeights (m + 1) dims ℝ := Z - deepHorizStep W Q
  have htoEv : toE v = toE Z - hE := by
    ext ⟨k, a, b⟩
    change Z k a b - deepHorizStep W Q k a b = Z k a b - hE ⟨k, a, b⟩
    have := congrArg (fun x : EuclideanSpace ℝ ι => x ⟨k, a, b⟩) hQ
    change deepHorizStep W Q k a b = hE ⟨k, a, b⟩ at this
    rw [this]
  have hv_ker : deepDRealize W v = 0 := by
    have h0 := hv_orth (deepDRealize W v)
    rw [← htoEv] at h0
    change inner ℝ (toE v) (toE (deepHorizStep W (deepDRealize W v))) = 0 at h0
    rw [hinner, deepFrobInner_symm] at h0
    change ∑ k, frobInner (deepHorizStep W (deepDRealize W v) k) (v k) = 0 at h0
    rw [← deepRealize_adjoint] at h0
    exact eq_zero_of_frobInner_self_eq_zero h0
  refine ⟨v, ⟨hv_ker, Q, (sub_add_cancel Z (deepHorizStep W Q)).symm⟩, ?_⟩
  intro v' ⟨hv', Q', hvh'⟩
  have hdiff : v' - v = deepHorizStep W (Q - Q') := by
    have h1 : v' + deepHorizStep W Q' = v + deepHorizStep W Q := by
      rw [← hvh']; exact (sub_add_cancel Z (deepHorizStep W Q)).symm
    funext k
    have hk := congrFun h1 k
    have hsubQ : deepHorizStep W (Q - Q') k = deepHorizStep W Q k - deepHorizStep W Q' k := by
      unfold deepHorizStep; simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [Pi.sub_apply, hsubQ]
    calc v' k - v k = (v' k + deepHorizStep W Q' k) - v k - deepHorizStep W Q' k := by abel
      _ = (v k + deepHorizStep W Q k) - v k - deepHorizStep W Q' k := by
            rw [Pi.add_apply, Pi.add_apply] at hk; rw [hk]
      _ = deepHorizStep W Q k - deepHorizStep W Q' k := by abel
  have hker_diff : deepDRealize W (v' - v) = 0 := by
    have hlin : deepDRealize W (v' - v) = deepDRealize W v' - deepDRealize W v := by
      unfold deepDRealize
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]
    rw [hlin, hv', hv_ker, sub_self]
  have hself : deepFrobInner (v' - v) (v' - v) = 0 := calc
    deepFrobInner (v' - v) (v' - v)
        = deepFrobInner (deepHorizStep W (Q - Q')) (v' - v) := by rw [hdiff]
    _ = frobInner (Q - Q') (deepDRealize W (v' - v)) :=
          (deepRealize_adjoint W (v' - v) (Q - Q')).symm
    _ = 0 := by rw [hker_diff]; simp [frobInner]
  exact sub_eq_zero.mp (deepFrobInner_self_eq_zero hself)

/-- **Full-Rank Orthogonal Splitting of Any Tangent Vector**:
Under `hL` (`W_0, …, W_{m-1}` full row rank) and `hR` (`W_1, …, W_m` full column rank),
every `Z` decomposes as `Z = Z_M + X_Q` for a **unique** internal gauge tuple `M`. -/
theorem exists_unique_vertical_gauge_deep_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W Z : DeepWeights (m + 1) dims ℝ)
    (hL : ∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ))
    (hR : ∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k)) :
    ∃! M : GaugeTuple m dims ℝ,
      ∃ Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ,
        Z = deepGaugeVec W M + deepHorizStep W Q := by
  obtain ⟨v, ⟨hv, Q, hZ⟩, hv_uniq⟩ := exists_unique_orth_decomp_deep W Z
  obtain ⟨M, hM, _⟩ := deepGauge_eq_ker_dRealize_of_fullRank W hL hR v hv
  refine ⟨M, ⟨Q, hM ▸ hZ⟩, ?_⟩
  intro M' ⟨Q', hZ'⟩
  have hv' : deepGaugeVec W M' = v :=
    hv_uniq (deepGaugeVec W M') ⟨deepGaugeVec_mem_ker_dRealize W M', Q', hZ'⟩
  have hdiff : deepGaugeVec W (M' - M) = 0 := by
    rw [deepGaugeVec_sub, hv', hM, sub_self]
  exact sub_eq_zero.mp (deepGaugeVec_injective_of_leftFullRank W hL (M' - M) hdiff)

/-- **Full-Rank `L`-Layer Holonomy Main Theorem**:
Given any orthogonal decomposition `[X_U, X_V] = Z_M + X_Q`:
1. `Z_M` preserves every adjacent imbalance (`D C_j[Z_M] = 0`);
2. `M = M_s + M_a` solves the exact coupled tridiagonal Lyapunov system
   `{M_{j,s}, G_j} = [C_j, M_{j,a}] + 2 (W_j M_{j-1,s} W_jᵀ + W_{j+1}ᵀ M_{j+1,s} W_{j+1})`;
3. Whenever all internal boundaries are balanced (`C_j = c_j I`), `Z_{M_s} = 0` and
   `Z_M = Z_{M_a}` unconditionally (pure `∏ O(d_{j+1})` gauge holonomy), and under
   one-sided full rank `hL` (or `hR`), `M_{j,s} = 0` strictly for every `j`. -/
theorem deep_lyapunov_and_balanced_of_fullRank
    {m : ℕ} {dims : ℕ → ℕ}
    (W : DeepWeights (m + 1) dims ℝ)
    (U V Q : Matrix (Fin (dims (m + 1))) (Fin (dims 0)) ℝ)
    (M : GaugeTuple m dims ℝ)
    (hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q) :
    (∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0) ∧
    (∀ j : Fin m,
      anticomm (gaugeSymPart M j) (deepGramSum W j) =
        comm (deepImbalance W j) (gaugeSkewPart M j) +
        (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)) ∧
    (∀ c : Fin m → ℝ,
      (∀ j : Fin m, deepImbalance W j = c j • (1 : Matrix (Fin (dims (j.val + 1))) _ ℝ)) →
      deepGaugeVec W (gaugeSymPart M) = 0 ∧
      deepGaugeVec W M = deepGaugeVec W (gaugeSkewPart M) ∧
      ((∀ k : Fin (m + 1), k.val < m → IsUnit (W k * (W k)ᵀ)) → gaugeSymPart M = 0) ∧
      ((∀ k : Fin (m + 1), 0 < k.val → IsUnit ((W k)ᵀ * W k)) → gaugeSymPart M = 0)) := by
  have hDC : ∀ j : Fin m, deepDImbalance W (deepGaugeVec W M) j = 0 :=
    deepDImbalance_vertPart_eq_zero W U V Q (deepGaugeVec W M) hdecomp
  refine ⟨hDC, ?_, ?_⟩
  · intro j
    have hL := deepDImbalance_gauge_lyapunov W M j
    rw [hDC j] at hL
    calc anticomm (gaugeSymPart M j) (deepGramSum W j)
        = anticomm (gaugeSymPart M j) (deepGramSum W j) +
            (-anticomm (gaugeSymPart M j) (deepGramSum W j) +
              comm (deepImbalance W j) (gaugeSkewPart M j) +
              (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)) := by
            rw [← hL, add_zero]
      _ = comm (deepImbalance W j) (gaugeSkewPart M j) +
            (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j) := by abel
  · intro c hbal
    obtain ⟨hz, hskew⟩ := balanced_deep_gaugeVec_symPart_eq_zero W M c hbal hDC
    exact ⟨hz, hskew,
      fun hL => balanced_deep_symPart_eq_zero_of_leftFullRank W M c hbal hL hDC,
      fun hR => balanced_deep_symPart_eq_zero_of_rightFullRank W M c hbal hR hDC⟩

/-! ### 5. Exact `L = 3` Full-Rank `2×2` Witnesses -/

private lemma deepHorizLieBracket_L3_eq
    {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R)
    (U V : Matrix (Fin (dims 3)) (Fin (dims 0)) R) :
    let k0 : Fin 3 := ⟨0, by decide⟩
    let k1 : Fin 3 := ⟨1, by decide⟩
    let k2 : Fin 3 := ⟨2, by decide⟩
    let dW_U := deepHorizStep W U
    let dW_V := deepHorizStep W V
    (deepHorizLieBracket W U V k0 =
      (dW_U k2 * W k1 + W k2 * dW_U k1)ᵀ * V - (dW_V k2 * W k1 + W k2 * dW_V k1)ᵀ * U) ∧
    (deepHorizLieBracket W U V k1 =
      ((dW_U k2)ᵀ * V * (W k0)ᵀ + (W k2)ᵀ * V * (dW_U k0)ᵀ) -
      ((dW_V k2)ᵀ * U * (W k0)ᵀ + (W k2)ᵀ * U * (dW_V k0)ᵀ)) ∧
    (deepHorizLieBracket W U V k2 =
      V * (dW_U k1 * W k0 + W k1 * dW_U k0)ᵀ - U * (dW_V k1 * W k0 + W k1 * dW_V k0)ᵀ) := by
  intro k0 k1 k2 dW_U dW_V
  have hs3 : ∀ (dW : DeepWeights 3 dims R), suffixProdDeriv W dW 3 (le_refl 3) = 0 :=
    fun dW => suffixProdDeriv_self W dW
  have hs2 : ∀ (dW : DeepWeights 3 dims R),
      suffixProdDeriv W dW 2 (by decide) = dW k2 := by
    intro dW
    rw [suffixProdDeriv_step W dW 2 (by decide), hs3, suffixProd_self]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, k2]
  have hs1 : ∀ (dW : DeepWeights 3 dims R),
      suffixProdDeriv W dW 1 (by decide) = dW k2 * W k1 + W k2 * dW k1 := by
    intro dW
    rw [suffixProdDeriv_step W dW 1 (by decide), hs2, suffixProd_step W 2 (by decide),
      suffixProd_self, Matrix.one_mul]
  have hp2 : ∀ (dW : DeepWeights 3 dims R),
      prefixProdDeriv W dW 2 (by decide) = dW k1 * W k0 + W k1 * dW k0 := by
    intro dW
    simp only [prefixProdDeriv, prefixProd, Matrix.mul_zero, add_zero, Matrix.mul_one, k0, k1]
  have hs2_val : suffixProd W 2 (by decide) = W k2 := by
    rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]
  have hs3_val : suffixProd W 3 (le_refl 3) = 1 := suffixProd_self W
  refine ⟨?_, ?_, ?_⟩
  · change (suffixProdDeriv W dW_U 1 (by decide))ᵀ * V * (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * V * (prefixProdDeriv W dW_U 0 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ +
      (suffixProd W 1 (by decide))ᵀ * U * (prefixProdDeriv W dW_V 0 (by decide))ᵀ) = _
    rw [hs1, hs1]
    simp only [prefixProd, prefixProdDeriv, Matrix.transpose_zero, Matrix.mul_zero, add_zero,
      Matrix.transpose_one, Matrix.mul_one]
  · change (suffixProdDeriv W dW_U 2 (by decide))ᵀ * V * (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * V * (prefixProdDeriv W dW_U 1 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ +
      (suffixProd W 2 (by decide))ᵀ * U * (prefixProdDeriv W dW_V 1 (by decide))ᵀ) = _
    rw [hs2, hs2, hs2_val]
    simp only [prefixProd, prefixProdDeriv, Matrix.mul_zero, add_zero, Matrix.mul_one, k0]
  · change (suffixProdDeriv W dW_U 3 (le_refl 3))ᵀ * V * (prefixProd W 2 (by decide))ᵀ +
      (suffixProd W 3 (le_refl 3))ᵀ * V * (prefixProdDeriv W dW_U 2 (by decide))ᵀ -
      ((suffixProdDeriv W dW_V 3 (le_refl 3))ᵀ * U * (prefixProd W 2 (by decide))ᵀ +
      (suffixProd W 3 (le_refl 3))ᵀ * U * (prefixProdDeriv W dW_V 2 (by decide))ᵀ) = _
    rw [hs3, hs3, hs3_val, hp2, hp2]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, zero_add, Matrix.transpose_one,
      Matrix.one_mul]

private lemma deepHorizStep_L3_eq
    {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R)
    (U : Matrix (Fin (dims 3)) (Fin (dims 0)) R) :
    let k0 : Fin 3 := ⟨0, by decide⟩
    let k1 : Fin 3 := ⟨1, by decide⟩
    let k2 : Fin 3 := ⟨2, by decide⟩
    deepHorizStep W U k0 = (W k2 * W k1)ᵀ * U ∧
    deepHorizStep W U k1 = (W k2)ᵀ * U * (W k0)ᵀ ∧
    deepHorizStep W U k2 = U * (W k1 * W k0)ᵀ := by
  intro k0 k1 k2
  have hs2 : suffixProd W 2 (by decide) = W k2 := by
    rw [suffixProd_step W 2 (by decide), suffixProd_self, Matrix.one_mul]
  have hs1 : suffixProd W 1 (by decide) = W k2 * W k1 := by
    rw [suffixProd_step W 1 (by decide), hs2]
  refine ⟨?_, ?_, ?_⟩
  · change (suffixProd W 1 (by decide))ᵀ * U * (prefixProd W 0 (by decide))ᵀ = _
    rw [hs1]; simp only [prefixProd, Matrix.transpose_one, Matrix.mul_one]
  · change (suffixProd W 2 (by decide))ᵀ * U * (prefixProd W 1 (by decide))ᵀ = _
    rw [hs2]; simp only [prefixProd, Matrix.mul_one, k0]
  · change (suffixProd W 3 (le_refl 3))ᵀ * U * (prefixProd W 2 (by decide))ᵀ = _
    rw [suffixProd_self]; simp only [prefixProd, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, k0, k1]

private lemma deepGaugeVec_L3_eq
    {dims : ℕ → ℕ} {R : Type*} [CommRing R]
    (W : DeepWeights 3 dims R) (M : GaugeTuple 2 dims R) :
    let k0 : Fin 3 := ⟨0, by decide⟩
    let k1 : Fin 3 := ⟨1, by decide⟩
    let k2 : Fin 3 := ⟨2, by decide⟩
    let j0 : Fin 2 := ⟨0, by decide⟩
    let j1 : Fin 2 := ⟨1, by decide⟩
    deepGaugeVec W M k0 = -(M j0 * W k0) ∧
    deepGaugeVec W M k1 = W k1 * M j0 - M j1 * W k1 ∧
    deepGaugeVec W M k2 = W k2 * M j1 := by
  intro k0 k1 k2 j0 j1
  refine ⟨?_, ?_, ?_⟩
  · have hL : deepGaugeLeft M k0 = 0 := deepGaugeLeft_mk_zero M (Nat.zero_lt_succ 2)
    have hR : deepGaugeRight M k0 = M j0 := deepGaugeRight_mk_castSucc M j0
    change W k0 * deepGaugeLeft M k0 - deepGaugeRight M k0 * W k0 = _
    rw [hL, hR, Matrix.mul_zero, zero_sub]
  · have hL : deepGaugeLeft M k1 = M j0 := deepGaugeLeft_mk_succ M j0
    have hR : deepGaugeRight M k1 = M j1 := deepGaugeRight_mk_castSucc M j1
    change W k1 * deepGaugeLeft M k1 - deepGaugeRight M k1 * W k1 = _
    rw [hL, hR]
  · have hL : deepGaugeLeft M k2 = M j1 := deepGaugeLeft_mk_succ M j1
    have hR : deepGaugeRight M k2 = 0 := deepGaugeRight_mk_last M (Nat.lt_succ_self 2)
    change W k2 * deepGaugeLeft M k2 - deepGaugeRight M k2 * W k2 = _
    rw [hL, hR, Matrix.zero_mul, sub_zero]

private lemma mat2_mul (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl)

private lemma mat2_transpose (a b c d : ℝ) :
    (Matrix.of ![![a, b], ![c, d]])ᵀ = Matrix.of ![![a, c], ![b, d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_add (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] + Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a + e, b + f], ![c + g, d + h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_sub (a b c d e f g h : ℝ) :
    Matrix.of ![![a, b], ![c, d]] - Matrix.of ![![e, f], ![g, h]] =
    Matrix.of ![![a - e, b - f], ![c - g, d - h]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_neg (a b c d : ℝ) :
    -(Matrix.of ![![a, b], ![c, d]]) = Matrix.of ![![-a, -b], ![-c, -d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_smul (s a b c d : ℝ) :
    s • Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![s * a, s * b], ![s * c, s * d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, 0], ![0, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_zero :
    (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![0, 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mat2_of_eq (a b c d a' b' c' d' : ℝ)
    (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') :
    Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![a', b'], ![c', d']] := by
  subst h1; subst h2; subst h3; subst h4; rfl

private lemma isUnit_2x2_of_det_ne_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det ≠ 0) :
    IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)

/-- **Witness 1 (Balanced Non-Scalar, Pure-Integer `so(2) × so(2)` Holonomy)**:
`W₀ = W₁ = W₂ = diag(2, 1)` (full rank, distinct singular values, `C₀ = C₁ = 0`),
`U = E₀₀, V = E₀₁ + E₁₀`. All three bracket components are nonzero, the unique vertical gauge is
purely skew-symmetric (`M₀ = M₁ = [[0,-4],[4,0]]`, `M_{0,s} = M_{1,s} = 0`), and `Q = [[0,3],[3,0]]`. -/
theorem deep3_balanced_nonscalar_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4, 0]], Matrix.of ![![0, -4], ![4, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3], ![3, 0]]
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    (deepHorizLieBracket W U V ⟨0, by decide⟩ ≠ 0 ∧
      deepHorizLieBracket W U V ⟨1, by decide⟩ ≠ 0 ∧
      deepHorizLieBracket W U V ⟨2, by decide⟩ ≠ 0) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    (gaugeSkewPart M 0 ≠ 0 ∧ gaugeSkewPart M 1 ≠ 0) := by
  intro dims D W U V M Q
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = D := rfl
  have hW2 : W ⟨2, by decide⟩ = D := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -4], ![4, 0]] := rfl
  have hM1 : M ⟨1, by decide⟩ = Matrix.of ![![0, -4], ![4, 0]] := rfl
  have hbal : ∀ j : Fin 2, deepImbalance W j = 0 := by
    intro j; fin_cases j <;>
      (change D * Dᵀ - Dᵀ * D = 0
       dsimp only [D]
       simp only [mat2_transpose, mat2_mul, mat2_sub, mat2_zero]
       exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hbr := deepHorizLieBracket_L3_eq W U V
  have hXU := deepHorizStep_L3_eq W U
  have hXV := deepHorizStep_L3_eq W V
  have hXQ := deepHorizStep_L3_eq W Q
  have hZ := deepGaugeVec_L3_eq W M
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hZ.1, hXQ.1, hW0, hW1, hW2, hM0]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hZ.2.1, hXQ.2.1, hW0, hW1, hW2, hM0, hM1]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨2, by decide⟩ =
        deepGaugeVec W M ⟨2, by decide⟩ + deepHorizStep W Q ⟨2, by decide⟩
      rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hZ.2.2, hXQ.2.2, hW0, hW1, hW2, hM1]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : ∀ k : Fin 3, k.val < 2 → IsUnit (W k * (W k)ᵀ) := by
    intro k _; apply isUnit_2x2_of_det_ne_zero
    fin_cases k <;>
      (change (D * Dᵀ).det ≠ 0; dsimp only [D]
       simp only [mat2_transpose, mat2_mul, Matrix.det_fin_two, Matrix.of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
       norm_num)
  have hsym0 : gaugeSymPart M = 0 :=
    ((deep_lyapunov_and_balanced_of_fullRank W U V Q M hdecomp).2.2 (fun _ => 0)
      (fun j => by simp [hbal j])).2.2.1 hL
  refine ⟨hbal, ⟨?_, ?_, ?_⟩, hdecomp, hsym0, ?_, ?_⟩
  · intro h0
    rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hW1, hW2] at h0
    dsimp only [D, U, V] at h0
    simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_zero] at h0
    have h01 := congrFun (congrFun h0 0) 1
    change (Matrix.of ![![_, _], ![_, _]]) 0 1 = _ at h01
    norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
  · intro h0
    rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hW0, hW1, hW2] at h0
    dsimp only [D, U, V] at h0
    simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_zero] at h0
    have h01 := congrFun (congrFun h0 0) 1
    change (Matrix.of ![![_, _], ![_, _]]) 0 1 = _ at h01
    norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
  · intro h0
    rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hW0, hW1, hW2] at h0
    dsimp only [D, U, V] at h0
    simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_zero] at h0
    have h10 := congrFun (congrFun h0 1) 0
    change (Matrix.of ![![_, _], ![_, _]]) 1 0 = _ at h10
    norm_num [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h10
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [M, gaugeSkewPart, skewPart] at h01; norm_num at h01
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [M, gaugeSkewPart, skewPart] at h01; norm_num at h01

/-- **Witness 2 (Balanced Genuine `O(2) × O(2)` Holonomy with `M₀ ≠ M₁`)**:
`W₀ = W₁ = W₂ = diag(2, 1)`, `U = E₀₀, V = E₀₁`: produces distinct pure-skew rotations
`M₀ = [[0, -16/7], [16/7, 0]] ≠ M₁ = [[0, -12/7], [12/7, 0]]` with `M_{0,s} = M_{1,s} = 0`. -/
theorem deep3_balanced_distinct_O2_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let W : DeepWeights 3 dims ℝ := ![D, D, D]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -16 / 7], ![16 / 7, 0]], Matrix.of ![![0, -12 / 7], ![12 / 7, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 24 / 7], ![-3 / 7, 0]]
    (∀ j : Fin 2, deepImbalance W j = 0) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    M 0 ≠ M 1 := by
  intro dims D W U V M Q
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = D := rfl
  have hW2 : W ⟨2, by decide⟩ = D := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -16 / 7], ![16 / 7, 0]] := rfl
  have hM1 : M ⟨1, by decide⟩ = Matrix.of ![![0, -12 / 7], ![12 / 7, 0]] := rfl
  have hbal : ∀ j : Fin 2, deepImbalance W j = 0 := by
    intro j; fin_cases j <;>
      (change D * Dᵀ - Dᵀ * D = 0
       dsimp only [D]
       simp only [mat2_transpose, mat2_mul, mat2_sub, mat2_zero]
       exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hbr := deepHorizLieBracket_L3_eq W U V
  have hXU := deepHorizStep_L3_eq W U
  have hXV := deepHorizStep_L3_eq W V
  have hXQ := deepHorizStep_L3_eq W Q
  have hZ := deepGaugeVec_L3_eq W M
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hZ.1, hXQ.1, hW0, hW1, hW2, hM0]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hZ.2.1, hXQ.2.1, hW0, hW1, hW2, hM0, hM1]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨2, by decide⟩ =
        deepGaugeVec W M ⟨2, by decide⟩ + deepHorizStep W Q ⟨2, by decide⟩
      rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hZ.2.2, hXQ.2.2, hW0, hW1, hW2, hM1]
      dsimp only [D, U, V, Q]
      simp only [mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : ∀ k : Fin 3, k.val < 2 → IsUnit (W k * (W k)ᵀ) := by
    intro k _; apply isUnit_2x2_of_det_ne_zero
    fin_cases k <;>
      (change (D * Dᵀ).det ≠ 0; dsimp only [D]
       simp only [mat2_transpose, mat2_mul, Matrix.det_fin_two, Matrix.of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
       norm_num)
  have hsym0 : gaugeSymPart M = 0 :=
    ((deep_lyapunov_and_balanced_of_fullRank W U V Q M hdecomp).2.2 (fun _ => 0)
      (fun j => by simp [hbal j])).2.2.1 hL
  refine ⟨hbal, hdecomp, hsym0, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [M] at h01

/-- **Witness 3 (Balanced Nonzero Scalar Imbalance `C₀ = 3 I₂, C₁ = 0`)**:
`W₀ = 2 I₂, W₁ = W₂ = I₂`, `U = E₀₀, V = E₀₁`: pure skew holonomy
`M₀ = [[0,-4/3],[4/3,0]], M₁ = [[0,-8/3],[8/3,0]]` with `M_{0,s} = M_{1,s} = 0`. -/
theorem deep3_balanced_nonzero_scalar_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![(2 : ℝ) • I2, I2, I2]
    let c : Fin 2 → ℝ := ![3, 0]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4 / 3], ![4 / 3, 0]], Matrix.of ![![0, -8 / 3], ![8 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 4 / 3], ![-4 / 3, 0]]
    (∀ j : Fin 2, deepImbalance W j = c j • I2) ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    gaugeSymPart M = 0 ∧
    M 0 ≠ M 1 := by
  intro dims I2 W c U V M Q
  have hW0 : W ⟨0, by decide⟩ = (2 : ℝ) • I2 := rfl
  have hW1 : W ⟨1, by decide⟩ = I2 := rfl
  have hW2 : W ⟨2, by decide⟩ = I2 := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -4 / 3], ![4 / 3, 0]] := rfl
  have hM1 : M ⟨1, by decide⟩ = Matrix.of ![![0, -8 / 3], ![8 / 3, 0]] := rfl
  have hbal : ∀ j : Fin 2, deepImbalance W j = c j • I2 := by
    intro j; fin_cases j
    · change ((2 : ℝ) • I2) * ((2 : ℝ) • I2)ᵀ - I2ᵀ * I2 = (3 : ℝ) • I2
      dsimp only [I2]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, mat2_sub]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change I2 * I2ᵀ - I2ᵀ * I2 = (0 : ℝ) • I2
      dsimp only [I2]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, mat2_sub]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbr := deepHorizLieBracket_L3_eq W U V
  have hXU := deepHorizStep_L3_eq W U
  have hXV := deepHorizStep_L3_eq W V
  have hXQ := deepHorizStep_L3_eq W Q
  have hZ := deepGaugeVec_L3_eq W M
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hZ.1, hXQ.1, hW0, hW1, hW2, hM0]
      dsimp only [I2, U, V, Q]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hZ.2.1, hXQ.2.1, hW0, hW1, hW2, hM0, hM1]
      dsimp only [I2, U, V, Q]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨2, by decide⟩ =
        deepGaugeVec W M ⟨2, by decide⟩ + deepHorizStep W Q ⟨2, by decide⟩
      rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hZ.2.2, hXQ.2.2, hW0, hW1, hW2, hM1]
      dsimp only [I2, U, V, Q]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hL : ∀ k : Fin 3, k.val < 2 → IsUnit (W k * (W k)ᵀ) := by
    intro k _; apply isUnit_2x2_of_det_ne_zero
    fin_cases k
    · change (((2 : ℝ) • I2) * ((2 : ℝ) • I2)ᵀ).det ≠ 0; dsimp only [I2]
      simp only [mat2_one, mat2_smul, mat2_transpose, mat2_mul, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num
    · change (I2 * I2ᵀ).det ≠ 0; dsimp only [I2]
      simp only [mat2_one, mat2_transpose, mat2_mul, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num
    · change (I2 * I2ᵀ).det ≠ 0; dsimp only [I2]
      simp only [mat2_one, mat2_transpose, mat2_mul, Matrix.det_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      norm_num
  have hsym0 : gaugeSymPart M = 0 :=
    ((deep_lyapunov_and_balanced_of_fullRank W U V Q M hdecomp).2.2 c hbal).2.2.1 hL
  refine ⟨hbal, hdecomp, hsym0, ?_⟩
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp [M] at h01

/-- **Witness 4 (Unbalanced Tridiagonal Propagation Across a Balanced Boundary)**:
`W₀ = diag(2, 1), W₁ = W₂ = I₂`: boundary 0 is unbalanced (`C₀ = diag(3, 0)`), while boundary 1
is **perfectly balanced (`C₁ = 0`)**. Yet the coupled tridiagonal Lyapunov equation propagates
the imbalance into boundary 1, forcing **both** `M_{0,s} = [[0,-4/3],[-4/3,0]] ≠ 0` AND
`M_{1,s} = [[0,-2/3],[-2/3,0]] ≠ 0`! -/
theorem deep3_unbalanced_propagates_holonomy_witness :
    let dims : ℕ → ℕ := fun _ => 2
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let W : DeepWeights 3 dims ℝ := ![D, I2, I2]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let M : GaugeTuple 2 dims ℝ :=
      ![Matrix.of ![![0, -4], ![4 / 3, 0]], Matrix.of ![![0, -5], ![11 / 3, 0]]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![2 / 3, 0]]
    deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] ∧
    deepImbalance W 1 = 0 ∧
    deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q ∧
    (∀ j : Fin 2,
      anticomm (gaugeSymPart M j) (deepGramSum W j) =
        comm (deepImbalance W j) (gaugeSkewPart M j) +
        (2 : ℝ) • (deepSymPrev W M j + deepSymNext W M j)) ∧
    gaugeSymPart M 0 ≠ 0 ∧
    gaugeSymPart M 1 ≠ 0 := by
  intro dims D I2 W U V M Q
  have hW0 : W ⟨0, by decide⟩ = D := rfl
  have hW1 : W ⟨1, by decide⟩ = I2 := rfl
  have hW2 : W ⟨2, by decide⟩ = I2 := rfl
  have hM0 : M ⟨0, by decide⟩ = Matrix.of ![![0, -4], ![4 / 3, 0]] := rfl
  have hM1 : M ⟨1, by decide⟩ = Matrix.of ![![0, -5], ![11 / 3, 0]] := rfl
  have hC0 : deepImbalance W 0 = Matrix.of ![![3, 0], ![0, 0]] := by
    change D * Dᵀ - I2ᵀ * I2 = Matrix.of ![![3, 0], ![0, 0]]
    dsimp only [D, I2]
    simp only [mat2_one, mat2_transpose, mat2_mul, mat2_sub]
    exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hC1 : deepImbalance W 1 = 0 := by
    change I2 * I2ᵀ - I2ᵀ * I2 = 0
    dsimp only [I2]
    simp only [mat2_one, mat2_transpose, mat2_mul, mat2_sub, mat2_zero]
    exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbr := deepHorizLieBracket_L3_eq W U V
  have hXU := deepHorizStep_L3_eq W U
  have hXV := deepHorizStep_L3_eq W V
  have hXQ := deepHorizStep_L3_eq W Q
  have hZ := deepGaugeVec_L3_eq W M
  have hdecomp : deepHorizLieBracket W U V = deepGaugeVec W M + deepHorizStep W Q := by
    funext k; fin_cases k
    · change deepHorizLieBracket W U V ⟨0, by decide⟩ =
        deepGaugeVec W M ⟨0, by decide⟩ + deepHorizStep W Q ⟨0, by decide⟩
      rw [hbr.1, hXU.2.1, hXU.2.2, hXV.2.1, hXV.2.2, hZ.1, hXQ.1, hW0, hW1, hW2, hM0]
      dsimp only [D, I2, U, V, Q]
      simp only [mat2_one, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨1, by decide⟩ =
        deepGaugeVec W M ⟨1, by decide⟩ + deepHorizStep W Q ⟨1, by decide⟩
      rw [hbr.2.1, hXU.1, hXU.2.2, hXV.1, hXV.2.2, hZ.2.1, hXQ.2.1, hW0, hW1, hW2, hM0, hM1]
      dsimp only [D, I2, U, V, Q]
      simp only [mat2_one, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · change deepHorizLieBracket W U V ⟨2, by decide⟩ =
        deepGaugeVec W M ⟨2, by decide⟩ + deepHorizStep W Q ⟨2, by decide⟩
      rw [hbr.2.2, hXU.1, hXU.2.1, hXV.1, hXV.2.1, hZ.2.2, hXQ.2.2, hW0, hW1, hW2, hM1]
      dsimp only [D, I2, U, V, Q]
      simp only [mat2_one, mat2_transpose, mat2_mul, mat2_add, mat2_sub, mat2_neg]
      exact mat2_of_eq _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlyap := (deep_lyapunov_and_balanced_of_fullRank W U V Q M hdecomp).2.1
  refine ⟨hC0, hC1, hdecomp, hlyap, ?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [M, gaugeSymPart, symPart] at h01; norm_num at h01
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [M, gaugeSymPart, symPart] at h01; norm_num at h01

end TheoryLab.NNSubRiemannian
