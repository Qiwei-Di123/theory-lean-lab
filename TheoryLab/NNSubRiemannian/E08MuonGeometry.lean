import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TheoryLab.NNSubRiemannian.C01MatrixFactorization
import TheoryLab.NNSubRiemannian.E04WeightDecayAndEps
import TheoryLab.NNSubRiemannian.E07OptimizerEquilibrium

/-!
# E08: Exact Discrete Muon Geometry — Spectral-Norm `1/λ` Envelope, Anisotropic & 2-Step Balance Breaking, and 3-Way Optimizer Scaling Law

Formalizes Tier-2 exploration **E08** from `topics/01_nn_subriemannian/CONJECTURES.md`, resolving
E07's isotropy and single-step caveats for discrete Muon and completing the `SGDW` /
`Normalized-SGDW` / `Muon` equilibrium trichotomy:

1. **Universal Spectral-Norm `1/λ` Envelope & Asymptotic Imbalance Cap (Arbitrary Rectangular `m × n`)**:
   - `SpecLe M c`: Euclidean operator-norm bound `‖M‖_op ≤ c` expressed directly via
     `0 ≤ c ∧ ∀ v, ‖Mv‖₂² ≤ c² ‖v‖₂²` (with `specLe_iff_sqrt`, `specLe_add`, `specLe_smul`,
     `specLe_transpose`, `specLe_of_orth_right`, `specLe_of_orth_left`, `specLe_of_isPolarDecomp`).
   - `specLe_muon_step`, `specLe_muon_envelope`, `specLe_muon_invariant_ball`, and
     `specLe_muon_asymptotic`: for ANY update `W_{k+1} = (1 - ηλ) W_k + η P_k` with `‖P_k‖_op ≤ 1`
     and `0 < η, 0 < lam, ηλ ≤ 1`,
     `‖W_n‖_op ≤ 1/λ + (1 - ηλ)^n (‖W_0‖_op - 1/λ) → 1/λ`.
   - `frobNorm`, `frobNorm_muon_envelope`: Frobenius envelope `‖W_n‖_F ≤ α/λ + (1 - ηλ)^n(‖W_0‖_F - α/λ)`
     whenever `‖P_k‖_F ≤ α`.
   - `muon_factorized_imbalance_asymptotic_cap`: even when Muon breaks exact balance `C = 0`,
     decoupled WD forces `|vᵀ C_n v| ≤ (1/λ² + ε) ‖v‖₂²` eventually for all `v`.
2. **Aligned `1/λ` vs. Orthogonal-Tangent `√(η/λ)` Muon Dichotomy & 3-Way Scaling Law**:
   - `muon_aligned_exact` & `muon_aligned_spec_exact`: aligned `W_0 = r₀ Q, P_k = Q` achieves the
     `1/λ` envelope with equality (`s_n - 1/λ = (1 - ηλ)^n (r₀ - 1/λ) → 1/λ`, independent of `η` and `c`).
   - `muon_tangent_frob_step` & `muon_tangent_frob_convergence`: orthogonal-tangent square Muon
     (`⟨W, P⟩_F = 0, Pᵀ P = I_r`) satisfies `‖W'‖_F² = (1 - ηλ)² ‖W‖_F² + η² r`, converging to
     `√(η r / (λ(2 - ηλ)))` (reusing E07's `normSgdw_global_convergence`).
   - `three_way_optimizer_scaling_comparison`: exact closed-form comparison of `SGDW`
     (`(ηc/(λ(2-ηλ)))^{1/4}`), `Normalized-SGDW / Tangent Muon` (`(ηr/(λ(2-ηλ)))^{1/2}`), and
     `Aligned Muon` (`1/λ`), plus exact `κ^{1/4}` / `κ^{1/2}` / `κ^0` learning-rate scaling laws.
3. **Exact `O(η²)` Cancellation & Non-Isotropic Symmetric Sufficient Condition**:
   - `muon_imbalance_exact_decomp`: for ANY square `W₁, W₂` and ANY `P₁ P₁ᵀ = I, P₂ᵀ P₂ = I`, the
     `O(η²)` term vanishes identically, leaving pure `O(η(1 - ηλ))` cross drift.
   - `muon_eta_lam_one_preserves_balance`: at `ηλ = 1`, `C' = 0` unconditionally for ALL square `W₁, W₂`.
   - `isPolarDecomp_transpose` & `muon_polar_symm_preserves_balance`: for any (possibly anisotropic)
     SPD `W₁ = W₂ = S` and symmetric invertible `U = Uᵀ`, `P₂ = P₁ᵀ` and `C' = 0` to all orders.
   - `muon_symm_anisotropic_2x2_witness`: concrete `W₁ = W₂ = diag(3, 1)`, `U = [[2, 1], [1, 2]]`.
4. **Sharp Anisotropic & 2-Step Balance-Breaking Counterexamples (Pure Integer `2×2`, Zero Sqrts!)**:
   - `muon_anisotropic_breaks_balance_2x2`: `W₁ = W₂ = diag(a, b)` (`a, b > 0`), `U = [[0,-1],[1,0]]`
     gives unique polar factors `P₁ = P₂ = U`, exact `C' = 2η(1-ηλ)(a-b)[[0,1],[1,0]] ≠ 0` (when
     `a ≠ b, η ≠ 0, ηλ ≠ 1`), and continuous-time derivative `Ċ(0) = 2(a-b)[[0,1],[1,0]] ≠ 0`.
   - `muon_2step_breaks_balance_from_isotropic_2x2`: starting **isotropic & balanced**
     `W₁⁽⁰⁾ = 2 I₂, W₂⁽⁰⁾ = 2 diag(1, -1)`, Step 1 (`η=1, λ=0, U₁=[[0,-1],[1,0]]`) preserves `C₁ = 0`
     yet splits singular values (`3` and `1`), and Step 2 (`U₂ = [[0,1],[1,0]]`, ANY `η, λ`) has
     unique polar factors `P₁=[[0,1],[-1,0]], P₂=[[0,1],[1,0]]` and yields exact
     `C₂ = 4η(1-ηλ)[[-1,0],[0,1]] ≠ 0` whenever `η(1-ηλ) ≠ 0`!
-/

open scoped BigOperators Matrix
open Filter Topology

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Universal Spectral-Norm `1/λ` Envelope & Asymptotic Imbalance Cap -/

section SpectralEnvelope

/-- Euclidean dot-product Cauchy–Schwarz inequality. -/
lemma dotProduct_sq_le {n : Type*} [Fintype n] (x y : n → ℝ) :
    (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := by
  simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) :
    0 ≤ dotProduct x x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma dotProduct_mulVec_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (w : m → ℝ) (v : n → ℝ) :
    dotProduct w (M.mulVec v) = dotProduct (Mᵀ.mulVec w) v := by
  rw [Matrix.dotProduct_mulVec]
  congr 1
  ext i
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- Spectral (Euclidean operator) norm bound `‖M‖_op ≤ c`, stated in quadratic form to stay
independent of operator-norm wrapper instances. -/
def SpecLe {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ v : n → ℝ, dotProduct (M.mulVec v) (M.mulVec v) ≤ c ^ 2 * dotProduct v v

/-- Equivalence between `SpecLe M c` and the standard Euclidean norm form `‖Mv‖₂ ≤ c ‖v‖₂`. -/
theorem specLe_iff_sqrt {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (c : ℝ) :
    SpecLe M c ↔ 0 ≤ c ∧ ∀ v : n → ℝ,
      Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v)) ≤ c * Real.sqrt (dotProduct v v) := by
  constructor
  · rintro ⟨hc, hM⟩
    refine ⟨hc, fun v => ?_⟩
    have hv_nn : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
    have hsq : c * Real.sqrt (dotProduct v v) = Real.sqrt (c ^ 2 * dotProduct v v) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
    rw [hsq]
    exact Real.sqrt_le_sqrt (hM v)
  · rintro ⟨hc, hM⟩
    refine ⟨hc, fun v => ?_⟩
    have h1 := hM v
    have hx_nn : 0 ≤ dotProduct (M.mulVec v) (M.mulVec v) := dotProduct_self_nonneg _
    have hv_nn : 0 ≤ dotProduct v v := dotProduct_self_nonneg v
    have hrhs_nn : 0 ≤ c * Real.sqrt (dotProduct v v) := mul_nonneg hc (Real.sqrt_nonneg _)
    have hsq : (Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v))) ^ 2 ≤
        (c * Real.sqrt (dotProduct v v)) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (dotProduct (M.mulVec v) (M.mulVec v))]
    rw [Real.sq_sqrt hx_nn, mul_pow, Real.sq_sqrt hv_nn] at hsq
    exact hsq

lemma specLe_mono {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {a b : ℝ}
    (hM : SpecLe M a) (hab : a ≤ b) : SpecLe M b := by
  refine ⟨le_trans hM.1 hab, fun v => ?_⟩
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [hM.1]
  exact le_trans (hM.2 v) (mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg v))

lemma specLe_smul {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {c : ℝ}
    (s : ℝ) (hM : SpecLe M c) : SpecLe (s • M) (|s| * c) := by
  refine ⟨mul_nonneg (abs_nonneg s) hM.1, fun v => ?_⟩
  rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have heq : (|s| * c) ^ 2 = s ^ 2 * c ^ 2 := by rw [mul_pow, sq_abs]
  rw [heq, mul_assoc]
  have h := mul_le_mul_of_nonneg_left (hM.2 v) (sq_nonneg s)
  linarith

lemma specLe_add {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m n ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A + B) (a + b) := by
  refine ⟨add_nonneg hA.1 hB.1, fun v => ?_⟩
  set x := A.mulVec v
  set y := B.mulVec v
  have hxx : dotProduct x x ≤ a ^ 2 * dotProduct v v := hA.2 v
  have hyy : dotProduct y y ≤ b ^ 2 * dotProduct v v := hB.2 v
  have hcs : (dotProduct x y) ^ 2 ≤ (a * b * dotProduct v v) ^ 2 := by
    calc (dotProduct x y) ^ 2
        ≤ dotProduct x x * dotProduct y y := dotProduct_sq_le x y
      _ ≤ (a ^ 2 * dotProduct v v) * (b ^ 2 * dotProduct v v) :=
          mul_le_mul hxx hyy (dotProduct_self_nonneg y)
            (mul_nonneg (sq_nonneg a) (dotProduct_self_nonneg v))
      _ = (a * b * dotProduct v v) ^ 2 := by ring
  have hxy : dotProduct x y ≤ a * b * dotProduct v v := by
    have hrhs_nn : 0 ≤ a * b * dotProduct v v :=
      mul_nonneg (mul_nonneg hA.1 hB.1) (dotProduct_self_nonneg v)
    by_cases hneg : dotProduct x y ≤ 0
    · linarith
    · push_neg at hneg; nlinarith
  have hexp : dotProduct ((A + B).mulVec v) ((A + B).mulVec v) =
      dotProduct x x + 2 * dotProduct x y + dotProduct y y := by
    rw [Matrix.add_mulVec, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y x]
    ring
  rw [hexp]
  nlinarith

/-- Transpose preserves the spectral-norm bound: `‖M‖_op ≤ c → ‖Mᵀ‖_op ≤ c`. -/
lemma specLe_transpose {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {c : ℝ}
    (hM : SpecLe M c) : SpecLe Mᵀ c := by
  refine ⟨hM.1, fun w => ?_⟩
  set u := Mᵀ.mulVec w
  have hdu : dotProduct u u = dotProduct w (M.mulVec u) :=
    (dotProduct_mulVec_transpose M w u).symm
  have hcs : (dotProduct u u) ^ 2 ≤ (c ^ 2 * dotProduct w w) * dotProduct u u := by
    calc (dotProduct u u) ^ 2
        = (dotProduct w (M.mulVec u)) ^ 2 := by rw [hdu]
      _ ≤ dotProduct w w * dotProduct (M.mulVec u) (M.mulVec u) := dotProduct_sq_le _ _
      _ ≤ dotProduct w w * (c ^ 2 * dotProduct u u) :=
          mul_le_mul_of_nonneg_left (hM.2 u) (dotProduct_self_nonneg w)
      _ = (c ^ 2 * dotProduct w w) * dotProduct u u := by ring
  have hu_nn : 0 ≤ dotProduct u u := dotProduct_self_nonneg u
  by_cases hu0 : dotProduct u u = 0
  · rw [hu0]; exact mul_nonneg (sq_nonneg c) (dotProduct_self_nonneg w)
  · have hu_pos : 0 < dotProduct u u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
    nlinarith

/-- Any left-orthogonal (tall/square) matrix `Pᵀ P = I` satisfies `‖P‖_op ≤ 1`. -/
lemma specLe_of_orth_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m n ℝ} (hP : Pᵀ * P = 1) : SpecLe P 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have h : dotProduct (P.mulVec v) (P.mulVec v) = dotProduct v v := by
    rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  rw [h]; simp

/-- Any right-orthogonal (wide/square) matrix `P Pᵀ = I` satisfies `‖P‖_op ≤ 1`. -/
lemma specLe_of_orth_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P : Matrix m n ℝ} (hP : P * Pᵀ = 1) : SpecLe P 1 := by
  have hT : SpecLe Pᵀ 1 := specLe_of_orth_left (by simpa [Matrix.transpose_transpose] using hP)
  simpa [Matrix.transpose_transpose] using specLe_transpose hT

/-- Any polar factor from E07's `IsPolarDecomp` satisfies `SpecLe P 1`. -/
lemma specLe_of_isPolarDecomp {r : Type*} [Fintype r] [DecidableEq r]
    {A P S : Matrix r r ℝ} (h : IsPolarDecomp A P S) : SpecLe P 1 :=
  specLe_of_orth_left h.2.1

/-- One-step spectral-norm contraction for discrete MuonWD `W' = (1 - ηλ) W + η P`. -/
theorem specLe_muon_step {m n : Type*} [Fintype m] [Fintype n]
    {W P : Matrix m n ℝ} {s η lam : ℝ}
    (hη : 0 ≤ η) (hηlam : η * lam ≤ 1)
    (hW : SpecLe W s) (hP : SpecLe P 1) :
    SpecLe ((1 - η * lam) • W + η • P) ((1 - η * lam) * s + η) := by
  have h1 := specLe_smul (1 - η * lam) hW
  rw [abs_of_nonneg (by linarith)] at h1
  have h2 := specLe_smul η hP
  rw [abs_of_nonneg hη, mul_one] at h2
  exact specLe_add h1 h2

/-- **Universal Spectral-Norm `1/λ` Envelope for Discrete MuonWD (Arbitrary Rectangular `m × n`)**:
for any sequence `W_{k+1} = (1 - ηλ) W_k + η P_k` with `‖P_k‖_op ≤ 1` and `0 < η, 0 < lam, ηλ ≤ 1`,
`‖W_n‖_op ≤ 1/λ + (1 - ηλ)^n (s₀ - 1/λ)`. -/
theorem specLe_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (1 / lam + (1 - η * lam) ^ k * (s₀ - 1 / lam)) := by
  intro k
  induction k with
  | zero =>
    simpa only [pow_zero, one_mul, add_sub_cancel] using hW₀
  | succ k ih =>
    rw [hstep k]
    have hs := specLe_muon_step hη.le hηlam ih (hP k)
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have heq : (1 - η * lam) * (1 / lam + (1 - η * lam) ^ k * (s₀ - 1 / lam)) + η =
        1 / lam + (1 - η * lam) ^ (k + 1) * (s₀ - 1 / lam) := by
      have hterm : (1 - η * lam) * (1 / lam) + η = 1 / lam := by
        rw [sub_mul, one_mul, show η * lam * (1 / lam) = η * (lam / lam) by ring,
          div_self hlam_ne, mul_one, sub_add_cancel]
      calc (1 - η * lam) * (1 / lam + (1 - η * lam) ^ k * (s₀ - 1 / lam)) + η
          = ((1 - η * lam) * (1 / lam) + η) +
              (1 - η * lam) * ((1 - η * lam) ^ k * (s₀ - 1 / lam)) := by ring
        _ = 1 / lam + (1 - η * lam) ^ (k + 1) * (s₀ - 1 / lam) := by rw [hterm]; ring
    simpa only [heq] using hs

/-- Invariant spectral-norm ball: `‖W_0‖_op ≤ 1/λ` implies `‖W_n‖_op ≤ 1/λ` for all `n`. -/
theorem specLe_muon_invariant_ball {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) (1 / lam))
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, SpecLe (W k) (1 / lam) := by
  intro k
  have h := specLe_muon_envelope W P hη hlam hηlam hW₀ hP hstep k
  simpa only [sub_self, mul_zero, add_zero] using h

/-- Asymptotic `1/λ` spectral-norm cap for ANY initialization `W_0`. -/
theorem specLe_muon_asymptotic {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {s₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₀ : SpecLe (W 0) s₀)
    (hP : ∀ k, SpecLe (P k) 1)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → SpecLe (W k) (1 / lam + ε) := by
  intro ε hε
  have ha_nn : 0 ≤ 1 - η * lam := by linarith
  have ha_lt : 1 - η * lam < 1 := by nlinarith
  have ht : Tendsto (fun k : ℕ => (1 - η * lam) ^ k * (s₀ - 1 / lam)) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha_nn ha_lt).mul_const (s₀ - 1 / lam)
  rcases Metric.tendsto_atTop.mp ht ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have henv := specLe_muon_envelope W P hη hlam hηlam hW₀ hP hstep k
  have hclose : (1 - η * lam) ^ k * (s₀ - 1 / lam) < ε := by
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  exact specLe_mono henv (by linarith)

/-- Frobenius norm `‖A‖_F = √⟨A, A⟩_F` built on C01's `frobInner`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (frobInner A A)

lemma frobInner_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobInner A B = ∑ p : m × n, A p.1 p.2 * B p.1 p.2 := by
  unfold frobInner
  rw [Matrix.trace, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]

lemma frobInner_self_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun p _ => mul_self_nonneg (A p.1 p.2)

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A := Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frobNorm A) ^ 2 = frobInner A A :=
  Real.sq_sqrt (frobInner_self_nonneg A)

lemma frobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (s : ℝ) (A : Matrix m n ℝ) :
    frobNorm (s • A) = |s| * frobNorm A := by
  unfold frobNorm
  have heq : frobInner (s • A) (s • A) = s ^ 2 * frobInner A A := by
    simp only [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs]

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : (frobInner A B) ^ 2 ≤ frobInner A A * frobInner B B := by
    rw [frobInner_eq_sum A B, frobInner_eq_sum A A, frobInner_eq_sum B B]
    simpa only [sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (m × n))
        (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  have hab : frobInner A B ≤ frobNorm A * frobNorm B := by
    have hsq : (frobInner A B) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]; exact hcs
    have hrhs_nn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    by_cases hneg : frobInner A B ≤ 0
    · linarith
    · push_neg at hneg; nlinarith
  have hexp : frobInner (A + B) (A + B) = frobInner A A + 2 * frobInner A B + frobInner B B := by
    simp only [frobInner_eq_sum, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hsq_le : (frobNorm (A + B)) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, hexp, add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  nlinarith [frobNorm_nonneg (A + B), frobNorm_nonneg A, frobNorm_nonneg B]

/-- Frobenius-norm envelope for any bounded-step update `W_{k+1} = (1 - ηλ) W_k + η P_k` with
`‖P_k‖_F ≤ α` (e.g., `α = √r` for orthogonal `r × r` or semi-orthogonal Muon steps). -/
theorem frobNorm_muon_envelope {m n : Type*} [Fintype m] [Fintype n]
    (W P : ℕ → Matrix m n ℝ) {α η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hP : ∀ k, frobNorm (P k) ≤ α)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    ∀ k : ℕ, frobNorm (W k) ≤ α / lam + (1 - η * lam) ^ k * (frobNorm (W 0) - α / lam) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hstep k]
    have htri := frobNorm_add_le ((1 - η * lam) • W k) (η • P k)
    rw [frobNorm_smul, frobNorm_smul, abs_of_nonneg (by linarith), abs_of_nonneg hη.le] at htri
    have h1 : (1 - η * lam) * frobNorm (W k) ≤
        (1 - η * lam) * (α / lam + (1 - η * lam) ^ k * (frobNorm (W 0) - α / lam)) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h2 : η * frobNorm (P k) ≤ η * α := mul_le_mul_of_nonneg_left (hP k) hη.le
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hterm : (1 - η * lam) * (α / lam) + η * α = α / lam := by
      have hc : (η * lam) * (α / lam) = η * α := by
        rw [show (η * lam) * (α / lam) = (η * α) * (lam / lam) by ring, div_self hlam_ne, mul_one]
      rw [sub_mul, one_mul, hc]
      ring
    calc frobNorm ((1 - η * lam) • W k + η • P k)
        ≤ (1 - η * lam) * frobNorm (W k) + η * frobNorm (P k) := htri
      _ ≤ (1 - η * lam) * (α / lam + (1 - η * lam) ^ k * (frobNorm (W 0) - α / lam)) + η * α :=
          add_le_add h1 h2
      _ = ((1 - η * lam) * (α / lam) + η * α) +
            (1 - η * lam) ^ (k + 1) * (frobNorm (W 0) - α / lam) := by ring
      _ = α / lam + (1 - η * lam) ^ (k + 1) * (frobNorm (W 0) - α / lam) := by rw [hterm]

/-- **Universal Asymptotic Imbalance Cap for Factorized MuonWD**:
even though Muon breaks exact balance `C = 0` on anisotropic factors, decoupled WD forces both
`W₁ W₁ᵀ` and `W₂ᵀ W₂` into `[0, 1/λ²]`, capping the quadratic form of `C_n = W₁ W₁ᵀ - W₂ᵀ W₂`
by `1/λ² + ε` asymptotically for arbitrary rectangular dimensions. -/
theorem muon_factorized_imbalance_asymptotic_cap
    {d_in r d_out : Type*} [Fintype d_in] [Fintype r] [Fintype d_out]
    (W₁ P₁ : ℕ → Matrix r d_in ℝ) (W₂ P₂ : ℕ → Matrix d_out r ℝ)
    {s₁ s₂ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam ≤ 1)
    (hW₁₀ : SpecLe (W₁ 0) s₁) (hW₂₀ : SpecLe (W₂ 0) s₂)
    (hP₁ : ∀ k, SpecLe (P₁ k) 1) (hP₂ : ∀ k, SpecLe (P₂ k) 1)
    (hstep₁ : ∀ k, W₁ (k + 1) = (1 - η * lam) • W₁ k + η • P₁ k)
    (hstep₂ : ∀ k, W₂ (k + 1) = (1 - η * lam) • W₂ k + η • P₂ k) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ v : r → ℝ,
      |dotProduct v ((imbalance (W₁ k) (W₂ k)).mulVec v)| ≤ (1 / lam ^ 2 + ε) * dotProduct v v := by
  intro ε hε
  have h2lam_pos : 0 < 2 / lam + 1 := add_pos (div_pos (by norm_num) hlam) one_pos
  let δ : ℝ := min 1 (ε / (2 / lam + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε h2lam_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_bound : (1 / lam + δ) ^ 2 ≤ 1 / lam ^ 2 + ε := by
    have hmul : δ * (2 / lam + 1) ≤ ε := by
      have hle : δ ≤ ε / (2 / lam + 1) := min_le_right _ _
      calc δ * (2 / lam + 1) ≤ (ε / (2 / lam + 1)) * (2 / lam + 1) :=
            mul_le_mul_of_nonneg_right hle h2lam_pos.le
        _ = ε := div_mul_cancel₀ ε h2lam_pos.ne'
    have hsq1 : (1 / lam) ^ 2 = 1 / lam ^ 2 := by rw [div_pow, one_pow]
    have hδsq : δ ^ 2 ≤ δ := by nlinarith
    have h2 : 2 * (1 / lam) * δ = (2 / lam) * δ := by ring
    nlinarith
  rcases specLe_muon_asymptotic W₁ P₁ hη hlam hηlam hW₁₀ hP₁ hstep₁ δ hδ_pos with ⟨N₁, hN₁⟩
  rcases specLe_muon_asymptotic W₂ P₂ hη hlam hηlam hW₂₀ hP₂ hstep₂ δ hδ_pos with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun k hk v => ?_⟩
  have h1T : SpecLe (W₁ k)ᵀ (1 / lam + δ) :=
    specLe_transpose (hN₁ k (le_trans (le_max_left _ _) hk))
  have h2 : SpecLe (W₂ k) (1 / lam + δ) :=
    hN₂ k (le_trans (le_max_right _ _) hk)
  have hA_eq : dotProduct v ((W₁ k * (W₁ k)ᵀ).mulVec v) =
      dotProduct ((W₁ k)ᵀ.mulVec v) ((W₁ k)ᵀ.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
  have hB_eq : dotProduct v (((W₂ k)ᵀ * W₂ k).mulVec v) =
      dotProduct ((W₂ k).mulVec v) ((W₂ k).mulVec v) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    simp only [Matrix.transpose_transpose]
  have hA_nn : 0 ≤ dotProduct v ((W₁ k * (W₁ k)ᵀ).mulVec v) := by
    rw [hA_eq]; exact dotProduct_self_nonneg _
  have hB_nn : 0 ≤ dotProduct v (((W₂ k)ᵀ * W₂ k).mulVec v) := by
    rw [hB_eq]; exact dotProduct_self_nonneg _
  have hA_le : dotProduct v ((W₁ k * (W₁ k)ᵀ).mulVec v) ≤ (1 / lam ^ 2 + ε) * dotProduct v v := by
    rw [hA_eq]
    exact le_trans (h1T.2 v) (mul_le_mul_of_nonneg_right hδ_bound (dotProduct_self_nonneg v))
  have hB_le : dotProduct v (((W₂ k)ᵀ * W₂ k).mulVec v) ≤ (1 / lam ^ 2 + ε) * dotProduct v v := by
    rw [hB_eq]
    exact le_trans (h2.2 v) (mul_le_mul_of_nonneg_right hδ_bound (dotProduct_self_nonneg v))
  have hdiff : dotProduct v ((imbalance (W₁ k) (W₂ k)).mulVec v) =
      dotProduct v ((W₁ k * (W₁ k)ᵀ).mulVec v) - dotProduct v (((W₂ k)ᵀ * W₂ k).mulVec v) := by
    simp only [imbalance, Matrix.sub_mulVec, dotProduct_sub]
  rw [hdiff, abs_le]
  constructor <;> linarith

end SpectralEnvelope

/-! ### 2. Aligned `1/λ` vs. Orthogonal-Tangent `√(η/λ)` Dichotomy & 3-Way Optimizer Scaling Law -/

section OptimizerScalingTrichotomy

/-- Scalar recurrence for aligned MuonWD: `s_{k+1} = (1 - ηλ) s_k + η`. -/
def alignedMuonScalar (η lam r₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | k + 1 => (1 - η * lam) * alignedMuonScalar η lam r₀ k + η

/-- Exact closed-form convergence of aligned MuonWD `W_k = s_k Q` to `(1/λ) Q`
(independent of both learning rate `η` and curvature `c`). -/
theorem muon_aligned_exact {m n : Type*} (Q : Matrix m n ℝ) {r₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    let s := alignedMuonScalar η lam r₀
    let W : ℕ → Matrix m n ℝ := fun k => s k • Q
    (∀ k, W (k + 1) = (1 - η * lam) • W k + η • Q) ∧
    (∀ k, s k - 1 / lam = (1 - η * lam) ^ k * (r₀ - 1 / lam)) ∧
    Tendsto s atTop (nhds (1 / lam)) := by
  intro s W
  have hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • Q := by
    intro k
    change ((1 - η * lam) * s k + η) • Q = (1 - η * lam) • (s k • Q) + η • Q
    rw [add_smul, mul_smul]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hclosed : ∀ k, s k - 1 / lam = (1 - η * lam) ^ k * (r₀ - 1 / lam) := by
    intro k
    induction k with
    | zero => simp [s, alignedMuonScalar]
    | succ k ih =>
      change (1 - η * lam) * s k + η - 1 / lam = (1 - η * lam) ^ (k + 1) * (r₀ - 1 / lam)
      have hfix : (1 - η * lam) * (1 / lam) + η = 1 / lam := by
        rw [sub_mul, one_mul, show η * lam * (1 / lam) = η * (lam / lam) by ring,
          div_self hlam_ne, mul_one, sub_add_cancel]
      calc (1 - η * lam) * s k + η - 1 / lam
          = (1 - η * lam) * (s k - 1 / lam) := by linarith [hfix]
        _ = (1 - η * lam) * ((1 - η * lam) ^ k * (r₀ - 1 / lam)) := by rw [ih]
        _ = (1 - η * lam) ^ (k + 1) * (r₀ - 1 / lam) := by ring
  have habs_lt : |1 - η * lam| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith
  have ht : Tendsto s atTop (nhds (1 / lam)) := by
    have h0 : Tendsto (fun k : ℕ => (1 - η * lam) ^ k * (r₀ - 1 / lam)) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs_lt).mul_const (r₀ - 1 / lam)
    have h1 := h0.add_const (1 / lam)
    simp only [zero_add] at h1
    exact h1.congr fun k => by linarith [hclosed k]
  exact ⟨hstep, hclosed, ht⟩

/-- Tightness of the `1/λ` spectral-norm envelope: when `Qᵀ Q = I`, every vector is scaled by
`|s_k| → 1/λ` exactly! -/
theorem muon_aligned_spec_exact {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) {r₀ η lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2) :
    let s := alignedMuonScalar η lam r₀
    let W : ℕ → Matrix m n ℝ := fun k => s k • Q
    (∀ k, ∀ v : n → ℝ, dotProduct ((W k).mulVec v) ((W k).mulVec v) = (s k) ^ 2 * dotProduct v v) ∧
    Tendsto (fun k => |s k|) atTop (nhds (1 / lam)) := by
  intro s W
  have hnorm : ∀ k, ∀ v : n → ℝ,
      dotProduct ((W k).mulVec v) ((W k).mulVec v) = (s k) ^ 2 * dotProduct v v := by
    intro k v
    dsimp only [W]
    rw [Matrix.smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    ring
  have ht := (muon_aligned_exact Q (r₀ := r₀) hη hlam hηlam).2.2
  have habs := ht.abs
  rw [abs_of_pos (div_pos one_pos hlam)] at habs
  exact ⟨hnorm, habs⟩

/-- Exact one-step Frobenius-norm recursion for orthogonal-tangent Muon (`⟨W, P⟩_F = 0`, `Pᵀ P = I_r`). -/
theorem muon_tangent_frob_step {r : Type*} [Fintype r] [DecidableEq r]
    (W P : Matrix r r ℝ) (η lam : ℝ)
    (hP : Pᵀ * P = 1) (horth : frobInner W P = 0) :
    frobInner ((1 - η * lam) • W + η • P) ((1 - η * lam) • W + η • P) =
      (1 - η * lam) ^ 2 * frobInner W W + η ^ 2 * (Fintype.card r : ℝ) := by
  have hP_sq : frobInner P P = (Fintype.card r : ℝ) := by
    unfold frobInner
    rw [hP, Matrix.trace_one]
  have hcomm : frobInner P W = frobInner W P := by
    simp only [frobInner_eq_sum]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hexp : frobInner ((1 - η * lam) • W + η • P) ((1 - η * lam) • W + η • P) =
      (1 - η * lam) ^ 2 * frobInner W W +
        2 * η * (1 - η * lam) * frobInner W P +
        η ^ 2 * frobInner P P := by
    simp only [frobInner_eq_sum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  rw [hexp, horth, hP_sq]
  ring

/-- Global convergence of orthogonal-tangent square Muon to the `√(η r / (λ(2 - ηλ)))`
Frobenius equilibrium (reusing E07's `normSgdw_global_convergence`). -/
theorem muon_tangent_frob_convergence {r : Type*} [Fintype r] [DecidableEq r]
    (W P : ℕ → Matrix r r ℝ) {η lam : ℝ}
    (hr : 0 < Fintype.card r)
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hP : ∀ k, (P k)ᵀ * P k = 1)
    (horth : ∀ k, frobInner (W k) (P k) = 0)
    (hstep : ∀ k, W (k + 1) = (1 - η * lam) • W k + η • P k) :
    let uStar := (normEqRadius η lam (Real.sqrt (Fintype.card r : ℝ))) ^ 2
    (∀ k, frobInner (W k) (W k) - uStar =
      (1 - η * lam) ^ (2 * k) * (frobInner (W 0) (W 0) - uStar)) ∧
    Tendsto (fun k => frobNorm (W k)) atTop
      (nhds (Real.sqrt (η * (Fintype.card r : ℝ) / (lam * (2 - η * lam))))) := by
  intro uStar
  have hrec : ∀ k, frobInner (W k) (W k) =
      normSgdwIter ((1 - η * lam) ^ 2) (η ^ 2 * (Real.sqrt (Fintype.card r : ℝ)) ^ 2)
        (frobInner (W 0) (W 0)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep k, muon_tangent_frob_step (W k) (P k) η lam (hP k) (horth k), ih,
        Real.sq_sqrt (Nat.cast_nonneg _)]
      rfl
  have hα : 0 < Real.sqrt (Fintype.card r : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr)
  have hconv := normSgdw_global_convergence hη hlam hηlam hα (frobInner_self_nonneg (W 0))
  have hexact : ∀ k, frobInner (W k) (W k) - uStar =
      (1 - η * lam) ^ (2 * k) * (frobInner (W 0) (W 0) - uStar) := by
    intro k; rw [hrec k]; exact hconv.2.1 k
  have ht : Tendsto (fun k => frobNorm (W k)) atTop
      (nhds (Real.sqrt (η * (Fintype.card r : ℝ) / (lam * (2 - η * lam))))) := by
    have hspec := normSgdw_unit_rms_specialization (d := Fintype.card r) hη hlam hηlam
    rw [← hspec]
    exact hconv.2.2.2.congr fun k => by simp only [frobNorm, hrec k]
  exact ⟨hexact, ht⟩

/-- **Three-Way Optimizer Equilibrium Scaling Law**:
summarizes the exact closed-form radii and pure learning-rate scaling exponents
(`1/4` for SGDW, `1/2` for Normalized-SGDW / Tangent Muon, `0` for Aligned Muon) in the
canonical `ηλ → 0⁺` asymptotic forms `(ηc/λ)^{1/4}`, `√(ηr/λ)`, and `1/λ`. -/
theorem three_way_optimizer_scaling_comparison {η lam c r κ : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hηlam : η * lam < 2)
    (hc : 0 < c) (hr : 0 < r) (hκ : 0 < κ) :
    rotEqRadius η lam c = (η * c / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 4) ∧
    normEqRadius η lam (Real.sqrt r) = (η * r / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 2) ∧
    (κ * η * c / lam) ^ ((1 : ℝ) / 4) = κ ^ ((1 : ℝ) / 4) * (η * c / lam) ^ ((1 : ℝ) / 4) ∧
    (κ * η * r / lam) ^ ((1 : ℝ) / 2) = κ ^ ((1 : ℝ) / 2) * (η * r / lam) ^ ((1 : ℝ) / 2) ∧
    (1 / lam : ℝ) = κ ^ (0 : ℝ) * (1 / lam) := by
  have hden : 0 < lam * (2 - η * lam) := mul_pos hlam (by linarith)
  have h1 : rotEqRadius η lam c = (η * c / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 4) :=
    rotEqRadius_eq_rpow (div_pos (mul_pos hη hc) hden).le
  have h2 : normEqRadius η lam (Real.sqrt r) = (η * r / (lam * (2 - η * lam))) ^ ((1 : ℝ) / 2) := by
    unfold normEqRadius
    rw [← Real.sqrt_mul hr.le, Real.sqrt_eq_rpow]
    congr 1; ring
  have h3 : (κ * η * c / lam) ^ ((1 : ℝ) / 4) =
      κ ^ ((1 : ℝ) / 4) * (η * c / lam) ^ ((1 : ℝ) / 4) := by
    rw [show κ * η * c / lam = κ * (η * c / lam) by ring]
    exact Real.mul_rpow hκ.le (div_pos (mul_pos hη hc) hlam).le
  have h4 : (κ * η * r / lam) ^ ((1 : ℝ) / 2) =
      κ ^ ((1 : ℝ) / 2) * (η * r / lam) ^ ((1 : ℝ) / 2) := by
    rw [show κ * η * r / lam = κ * (η * r / lam) by ring]
    exact Real.mul_rpow hκ.le (div_pos (mul_pos hη hr) hlam).le
  have h5 : (1 / lam : ℝ) = κ ^ (0 : ℝ) * (1 / lam) := by simp
  exact ⟨h1, h2, h3, h4, h5⟩

end OptimizerScalingTrichotomy

/-! ### 3. Exact `O(η²)` Cancellation & Non-Isotropic Symmetric Sufficient Condition -/

section MuonImbalanceStructure

/-- **Exact `O(η²)` Cancellation Theorem**:
for ANY square `W₁, W₂`, ANY orthogonal `P₁, P₂` (`P₁ P₁ᵀ = I`, `P₂ᵀ P₂ = I`), and ANY `η, lam : ℝ`,
the `O(η²)` imbalance contribution vanishes identically (`P₁ P₁ᵀ - P₂ᵀ P₂ = 0`), leaving only the
`O(η(1 - ηλ))` cross drift. -/
theorem muon_imbalance_exact_decomp {r : Type*} [Fintype r] [DecidableEq r]
    (W₁ W₂ P₁ P₂ : Matrix r r ℝ) (η lam : ℝ)
    (hP₁ : P₁ * P₁ᵀ = 1) (hP₂ : P₂ᵀ * P₂ = 1) :
    let W₁' := (1 - η * lam) • W₁ + η • P₁
    let W₂' := (1 - η * lam) • W₂ + η • P₂
    imbalance W₁' W₂' =
      (1 - η * lam) ^ 2 • imbalance W₁ W₂ +
        (η * (1 - η * lam)) • ((P₁ * W₁ᵀ + W₁ * P₁ᵀ) - (P₂ᵀ * W₂ + W₂ᵀ * P₂)) := by
  intro W₁' W₂'
  simp only [W₁', W₂', imbalance, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP₁, hP₂]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Sharp corollary: at `ηλ = 1`, one discrete square Muon step yields `C' = 0` unconditionally
for ALL square `W₁, W₂` (even unbalanced and anisotropic!). -/
theorem muon_eta_lam_one_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    (W₁ W₂ P₁ P₂ : Matrix r r ℝ) {η lam : ℝ}
    (h1 : η * lam = 1) (hP₁ : P₁ * P₁ᵀ = 1) (hP₂ : P₂ᵀ * P₂ = 1) :
    imbalance ((1 - η * lam) • W₁ + η • P₁) ((1 - η * lam) • W₂ + η • P₂) = 0 := by
  rw [muon_imbalance_exact_decomp W₁ W₂ P₁ P₂ η lam hP₁ hP₂, h1]
  simp

/-- Transpose of a right polar decomposition: `A = P S` implies `Aᵀ = Pᵀ (P S Pᵀ)`. -/
lemma isPolarDecomp_transpose {r : Type*} [Fintype r] [DecidableEq r]
    {A P S : Matrix r r ℝ} (h : IsPolarDecomp A P S) :
    IsPolarDecomp Aᵀ Pᵀ (P * S * Pᵀ) := by
  refine ⟨by simpa [Matrix.transpose_transpose] using h.2.1,
    by simpa [Matrix.transpose_transpose] using h.1,
    isSPD_conj_orth h.2.2.1 h.1 h.2.1, ?_⟩
  rw [h.2.2.2, Matrix.transpose_mul, h.2.2.1.1]
  calc S * Pᵀ = (Pᵀ * P) * S * Pᵀ := by rw [h.2.1, Matrix.one_mul]
    _ = Pᵀ * (P * S * Pᵀ) := by simp only [Matrix.mul_assoc]

/-- **Non-Isotropic Sufficient Condition for Muon Polar Balance Preservation**:
if `W₁ = W₂ = S` is any (possibly anisotropic!) SPD matrix and `U = Uᵀ` is symmetric invertible,
then `G₂ = G₁ᵀ`, so `P₂ = P₁ᵀ` and `C' = 0` to ALL orders in `η, lam`. -/
theorem muon_polar_symm_preserves_balance {r : Type*} [Fintype r] [DecidableEq r]
    {S U : Matrix r r ℝ} (hS : IsSPD S) (hU_sym : Uᵀ = U) (hU : IsUnit U) (η lam : ℝ) :
    ∃ P₁ S₁ P₂ S₂ : Matrix r r ℝ,
      IsPolarDecomp (horizStep1 S U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 S U) P₂ S₂ ∧
      P₂ = P₁ᵀ ∧
      imbalance S S = 0 ∧
      imbalance ((1 - η * lam) • S + η • P₁) ((1 - η * lam) • S + η • P₂) = 0 := by
  have hS_u : IsUnit S := isSPD_isUnit hS
  have hG₁_u : IsUnit (horizStep1 S U) := by
    have hST : IsUnit Sᵀ := by rw [hS.1]; exact hS_u
    exact hST.mul hU
  rcases exists_isPolarDecomp hG₁_u with ⟨P₁, S₁, hpol₁⟩
  have hG₂_eq : horizStep2 S U = (horizStep1 S U)ᵀ := by
    simp only [horizStep1, horizStep2, Matrix.transpose_mul, Matrix.transpose_transpose, hU_sym, hS.1]
  have hpol₂ : IsPolarDecomp (horizStep2 S U) P₁ᵀ (P₁ * S₁ * P₁ᵀ) := by
    rw [hG₂_eq]; exact isPolarDecomp_transpose hpol₁
  have hinit : imbalance S S = 0 := by simp [imbalance, hS.1]
  have hfinal : imbalance ((1 - η * lam) • S + η • P₁) ((1 - η * lam) • S + η • P₁ᵀ) = 0 := by
    rw [muon_imbalance_exact_decomp S S P₁ P₁ᵀ η lam hpol₁.1
      (by simpa [Matrix.transpose_transpose] using hpol₁.1), hinit]
    simp only [smul_zero, zero_add, Matrix.transpose_transpose, hS.1]
    simp [sub_self]
  exact ⟨P₁, S₁, P₁ᵀ, P₁ * S₁ * P₁ᵀ, hpol₁, hpol₂, rfl, hinit, hfinal⟩

/-- Concrete anisotropic `2×2` symmetric positive witness:
`W₁ = W₂ = diag(3, 1)` (distinct singular values `3 ≠ 1`), symmetric non-diagonal
`U = [[2, 1], [1, 2]]` (`det U = 3 ≠ 0`), preserving `C' = 0` for all `η, lam : ℝ`. -/
theorem muon_symm_anisotropic_2x2_witness (η lam : ℝ) :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 1 else 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else 1
    ∃ P₁ S₁ P₂ S₂ : Matrix (Fin 2) (Fin 2) ℝ,
      IsPolarDecomp (horizStep1 S U) P₁ S₁ ∧
      IsPolarDecomp (horizStep2 S U) P₂ S₂ ∧
      P₂ = P₁ᵀ ∧
      imbalance S S = 0 ∧
      imbalance ((1 - η * lam) • S + η • P₁) ((1 - η * lam) • S + η • P₂) = 0 := by
  intro S U
  have hS_sym : Sᵀ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS_spd : IsSPD S := by
    refine ⟨hS_sym, fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    apply hv; ext i; fin_cases i <;> assumption
  have hU_sym : Uᵀ = U := by ext i j; fin_cases i <;> fin_cases j <;> simp [U]
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr (by
    rw [Matrix.det_fin_two]; simp [U]; norm_num))
  exact muon_polar_symm_preserves_balance hS_spd hU_sym hU η lam

end MuonImbalanceStructure

/-! ### 4. Sharp Anisotropic & 2-Step Balance-Breaking Counterexamples (Pure Integer `2×2`) -/

section MuonBalanceBreakingCounterexamples

/-- **Anisotropic Muon Balance-Breaking Theorem (Pure `2×2`, Zero Sqrts!)**:
for ANY diagonal balanced pair `W₁ = W₂ = diag(a, b)` with `a > 0, b > 0` and `90°` rotation
costate `U = J = [[0, -1], [1, 0]]`, the UNIQUE polar factors are `P₁ = P₂ = J`, giving exact
imbalance `C' = 2 η (1 - ηλ) (a - b) [[0, 1], [1, 0]]` — strictly nonzero whenever
`a ≠ b, η ≠ 0, ηλ ≠ 1` (and continuous-time derivative `Ċ(0) = 2(a - b)[[0, 1], [1, 0]] ≠ 0`). -/
theorem muon_anisotropic_breaks_balance_2x2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 1 then b else 0
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let Eoff : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else 1
    let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then b else if i = 1 ∧ j = 1 then a else 0
    let Cdot := (J * Dᵀ + D * Jᵀ) - (Jᵀ * D + Dᵀ * J)
    imbalance D D = 0 ∧
    IsPolarDecomp (horizStep1 D J) J S₁ ∧
    IsPolarDecomp (horizStep2 D J) J D ∧
    Cdot = (2 * (a - b)) • Eoff ∧
    (∀ η lam : ℝ,
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) =
        (2 * η * (1 - η * lam) * (a - b)) • Eoff) ∧
    (a ≠ b → ∀ η lam : ℝ, η ≠ 0 → η * lam ≠ 1 →
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) ≠ 0) := by
  intro D J Eoff S₁ Cdot
  have hJ1 : J * Jᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hJ2 : Jᵀ * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_spd : IsSPD D := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [D], fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, D]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := by
      have h0 : 0 ≤ a * (v 0 * v 0) := mul_nonneg ha.le (mul_self_nonneg _)
      have h1 : 0 ≤ b * (v 1 * v 1) := mul_nonneg hb.le (mul_self_nonneg _)
      have hm : a * (v 0 * v 0) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha.ne')
    have hv1 : v 1 = 0 := by
      have h0 : 0 ≤ a * (v 0 * v 0) := mul_nonneg ha.le (mul_self_nonneg _)
      have h1 : 0 ≤ b * (v 1 * v 1) := mul_nonneg hb.le (mul_self_nonneg _)
      have hm : b * (v 1 * v 1) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hb.ne')
    apply hv; ext i; fin_cases i <;> assumption
  have hS₁_spd : IsSPD S₁ := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁], fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₁]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := by
      have h0 : 0 ≤ b * (v 0 * v 0) := mul_nonneg hb.le (mul_self_nonneg _)
      have h1 : 0 ≤ a * (v 1 * v 1) := mul_nonneg ha.le (mul_self_nonneg _)
      have hm : b * (v 0 * v 0) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hb.ne')
    have hv1 : v 1 = 0 := by
      have h0 : 0 ≤ b * (v 0 * v 0) := mul_nonneg hb.le (mul_self_nonneg _)
      have h1 : 0 ≤ a * (v 1 * v 1) := mul_nonneg ha.le (mul_self_nonneg _)
      have hm : a * (v 1 * v 1) = 0 := by linarith
      exact mul_self_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha.ne')
    apply hv; ext i; fin_cases i <;> assumption
  have hpol₁ : IsPolarDecomp (horizStep1 D J) J S₁ :=
    ⟨hJ1, hJ2, hS₁_spd, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [horizStep1, D, J, S₁, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hpol₂ : IsPolarDecomp (horizStep2 D J) J D :=
    ⟨hJ1, hJ2, hD_spd, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [horizStep2, D, J, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hinit : imbalance D D = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [imbalance, D, Matrix.mul_apply, Fin.sum_univ_two]
  have hCdot : Cdot = (2 * (a - b)) • Eoff := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Cdot, D, J, Eoff, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hstep : ∀ η lam : ℝ,
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) =
        (2 * η * (1 - η * lam) * (a - b)) • Eoff := by
    intro η lam
    rw [muon_imbalance_exact_decomp D D J J η lam hJ1 hJ2, hinit]
    simp only [smul_zero, zero_add]
    change (η * (1 - η * lam)) • Cdot = _
    rw [hCdot, smul_smul]
    congr 1; ring
  have hne : a ≠ b → ∀ η lam : ℝ, η ≠ 0 → η * lam ≠ 1 →
      imbalance ((1 - η * lam) • D + η • J) ((1 - η * lam) • D + η • J) ≠ 0 := by
    intro hab η lam hη h1 heq
    rw [hstep η lam] at heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) heq
    have hval : 2 * η * (1 - η * lam) * (a - b) = 0 := by
      simpa only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Eoff, Matrix.of_apply,
        show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, mul_one] using h01
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    have h1m : 1 - η * lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    have hnz : 2 * η * (1 - η * lam) * (a - b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hη) h1m) hsub
    exact hnz hval
  exact ⟨hinit, hpol₁, hpol₂, hCdot, hstep, hne⟩

/-- **2-Step Muon Balance-Breaking Counterexample from an Isotropic Balanced Start (Pure Integer `2×2`)**:
E07 proved one discrete Muon step preserves `C₁ = 0` from any isotropic balanced state
`W₁⁽⁰⁾ = r₀ Q₁, W₂⁽⁰⁾ = r₀ Q₂`. Here we prove this CANNOT iterate to Step 2:
starting from isotropic balanced `W₁⁽⁰⁾ = 2 I₂`, `W₂⁽⁰⁾ = 2 diag(1, -1)` (`W₁ W₁ᵀ = W₂ᵀ W₂ = 4 I₂`):
- **Step 1** (`η₁ = 1, λ₁ = 0, U₁ = [[0,-1],[1,0]]`): unique polar factors yield
  `W₁⁽¹⁾ = [[2,-1],[-1,2]]`, `W₂⁽¹⁾ = [[2,-1],[1,-2]]`, keeping `C₁ = 0` yet breaking isotropy
  (`(W₁⁽¹⁾ W₁⁽¹⁾ᵀ)₀₁ = -4 ≠ 0`, singular values `3` and `1`);
- **Step 2** (`U₂ = [[0,1],[1,0]]`, arbitrary `η₂, λ₂ : ℝ`): unique polar factors
  `P₁⁽¹⁾ = [[0,1],[-1,0]]` (`S₁ = [[2,1],[1,2]]` SPD) and `P₂⁽¹⁾ = [[0,1],[1,0]]`
  (`S₂ = [[2,-1],[-1,2]]` SPD) yield exact imbalance `C₂ = 4 η₂ (1 - η₂ λ₂) diag(-1, 1) ≠ 0`
  whenever `η₂ ≠ 0` and `η₂ λ₂ ≠ 1` (at `η₂ = 1, λ₂ = 0`: `C₂ = diag(-4, 4)`). -/
theorem muon_2step_breaks_balance_from_isotropic_2x2 :
    let Q₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
    let W₁₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₁
    let W₂₀ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • Q₂
    let U₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let P₁₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else -1
    let P₂₀ : Matrix (Fin 2) (Fin 2) ℝ := U₁
    let W₁₁ : Matrix (Fin 2) (Fin 2) ℝ := W₁₀ + P₁₀
    let W₂₁ : Matrix (Fin 2) (Fin 2) ℝ := W₂₀ + P₂₀
    let U₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 0 else 1
    let P₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
    let P₂₁ : Matrix (Fin 2) (Fin 2) ℝ := U₂
    let S₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else 1
    let S₂₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = j then 2 else -1
    let Ebal : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 ∧ j = 0 then -1 else if i = 1 ∧ j = 1 then 1 else 0
    (W₁₀ * W₁₀ᵀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      W₂₀ᵀ * W₂₀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      imbalance W₁₀ W₂₀ = 0) ∧
    (IsPolarDecomp (horizStep1 W₂₀ U₁) P₁₀ ((2 : ℝ) • 1) ∧
      IsPolarDecomp (horizStep2 W₁₀ U₁) P₂₀ ((2 : ℝ) • 1) ∧
      imbalance W₁₁ W₂₁ = 0 ∧
      (W₁₁ * W₁₁ᵀ) 0 1 = -4) ∧
    (IsPolarDecomp (horizStep1 W₂₁ U₂) P₁₁ S₁₁ ∧
      IsPolarDecomp (horizStep2 W₁₁ U₂) P₂₁ S₂₁ ∧
      (∀ η₂ lam₂ : ℝ,
        imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) =
          (4 * η₂ * (1 - η₂ * lam₂)) • Ebal) ∧
      (∀ η₂ lam₂ : ℝ, η₂ ≠ 0 → η₂ * lam₂ ≠ 1 →
        imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) ≠ 0)) := by
  intro Q₁ Q₂ W₁₀ W₂₀ U₁ P₁₀ P₂₀ W₁₁ W₂₁ U₂ P₁₁ P₂₁ S₁₁ S₂₁ Ebal
  have htwo_spd : IsSPD ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine ⟨by simp, fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    apply hv; ext i; fin_cases i <;> assumption
  have hS₁₁_spd : IsSPD S₁₁ := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S₁₁], fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₁₁]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0 + v 1), mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0 + v 1), mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    apply hv; ext i; fin_cases i <;> assumption
  have hS₂₁_spd : IsSPD S₂₁ := by
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S₂₁], fun v hv => ?_⟩
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, S₂₁]
    by_contra h
    push_neg at h
    have hv0 : v 0 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0 - v 1), mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    have hv1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith [mul_self_nonneg (v 0 - v 1), mul_self_nonneg (v 0), mul_self_nonneg (v 1)])
    apply hv; ext i; fin_cases i <;> assumption
  have hW₁₀_G : W₁₀ * W₁₀ᵀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W₁₀, Q₁, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hW₂₀_G : W₂₀ᵀ * W₂₀ = (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W₂₀, Q₂, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC0 : imbalance W₁₀ W₂₀ = 0 := by rw [imbalance, hW₁₀_G, hW₂₀_G, sub_self]
  have hpol10 : IsPolarDecomp (horizStep1 W₂₀ U₁) P₁₀ ((2 : ℝ) • 1) :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P₁₀, Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [P₁₀, Matrix.mul_apply, Fin.sum_univ_two],
     htwo_spd,
     by ext i j; fin_cases i <;> fin_cases j <;>
       simp [horizStep1, W₂₀, Q₂, U₁, P₁₀, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hpol20 : IsPolarDecomp (horizStep2 W₁₀ U₁) P₂₀ ((2 : ℝ) • 1) :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [P₂₀, U₁, Matrix.mul_apply, Fin.sum_univ_two],
     by ext i j; fin_cases i <;> fin_cases j <;> simp [P₂₀, U₁, Matrix.mul_apply, Fin.sum_univ_two],
     htwo_spd,
     by ext i j; fin_cases i <;> fin_cases j <;>
       simp [horizStep2, W₁₀, Q₁, U₁, P₂₀, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hC1 : imbalance W₁₁ W₂₁ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [imbalance, W₁₁, W₂₁, W₁₀, W₂₀, Q₁, Q₂, P₁₀, P₂₀, U₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have haniso : (W₁₁ * W₁₁ᵀ) 0 1 = -4 := by
    simp [W₁₁, W₁₀, Q₁, P₁₀, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP₁₁_1 : P₁₁ * P₁₁ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₁₁_2 : P₁₁ᵀ * P₁₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₁₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₂₁_1 : P₂₁ * P₂₁ᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂₁, U₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hP₂₁_2 : P₂₁ᵀ * P₂₁ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P₂₁, U₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hpol11 : IsPolarDecomp (horizStep1 W₂₁ U₂) P₁₁ S₁₁ :=
    ⟨hP₁₁_1, hP₁₁_2, hS₁₁_spd, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [horizStep1, W₂₁, W₂₀, Q₂, P₂₀, U₁, U₂, P₁₁, S₁₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num⟩
  have hpol21 : IsPolarDecomp (horizStep2 W₁₁ U₂) P₂₁ S₂₁ :=
    ⟨hP₂₁_1, hP₂₁_2, hS₂₁_spd, by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [horizStep2, W₁₁, W₁₀, Q₁, P₁₀, U₂, P₂₁, S₂₁, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num⟩
  have hC2_eq : ∀ η₂ lam₂ : ℝ,
      imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) =
        (4 * η₂ * (1 - η₂ * lam₂)) • Ebal := by
    intro η₂ lam₂
    rw [muon_imbalance_exact_decomp W₁₁ W₂₁ P₁₁ P₂₁ η₂ lam₂ hP₁₁_1 hP₂₁_2, hC1]
    simp only [smul_zero, zero_add]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W₁₁, W₂₁, W₁₀, W₂₀, Q₁, Q₂, P₁₀, P₂₀, U₁, P₁₁, P₂₁, U₂, Ebal,
        Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hC2_ne : ∀ η₂ lam₂ : ℝ, η₂ ≠ 0 → η₂ * lam₂ ≠ 1 →
      imbalance ((1 - η₂ * lam₂) • W₁₁ + η₂ • P₁₁) ((1 - η₂ * lam₂) • W₂₁ + η₂ • P₂₁) ≠ 0 := by
    intro η₂ lam₂ hη₂ h1 heq
    rw [hC2_eq η₂ lam₂] at heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
    have hval : 4 * η₂ * (1 - η₂ * lam₂) = 0 := by
      simpa only [Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, Ebal, Matrix.of_apply,
        ↓reduceIte, mul_neg, mul_one, neg_eq_zero, and_self] using h00
    have h1m : 1 - η₂ * lam₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    exact mul_ne_zero (mul_ne_zero (by norm_num) hη₂) h1m hval
  exact ⟨⟨hW₁₀_G, hW₂₀_G, hC0⟩, ⟨hpol10, hpol20, hC1, haniso⟩,
    ⟨hpol11, hpol21, hC2_eq, hC2_ne⟩⟩

end MuonBalanceBreakingCounterexamples

end TheoryLab.NNSubRiemannian
