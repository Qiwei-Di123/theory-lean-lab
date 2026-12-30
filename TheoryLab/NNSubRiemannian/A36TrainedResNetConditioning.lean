import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.A03DeepResidualChains
import TheoryLab.NNSubRiemannian.E08MuonGeometry

/-!
# A36 (`A-3` | `A03 × A06 × E05 × E08`):
# Trained Deep Residual Stack Signal & Gradient Conditioning Along Gradient Flow and Finite-Step GD

Advances `FRAMEWORK.md` **`A-3`** (*"open: trained residual stack signal & gradient conditioning
along optimization trajectories"*), directly reusing `A03` (`resWeights`, `resRealize`,
`resHorizStep`, `resImbalance`, `resImbalance_const_of_horizFlow_open`), `E05`
(`prefixProd_gram_right_balanced`, `suffixProd_gram_left_balanced`, `hasDerivAt_deepRealize_entry`),
and `E08` (`SpecLe`, `specLe_iff_sqrt`, `specLe_add`, `specLe_smul`, `specLe_transpose`, `frobNorm`):

1. **Operator-Norm & Product-Perturbation Calculus (`specLe_mul`, `prod_sub_one_specLe`,
   `prefixProd_first_order_frob_le`, `prefixProd_first_order_spec_le`)**:
   Submultiplicativity with both `SpecLe` and `frobNorm`, two-sided bounds from `SpecLe (A - 1) ε`,
   uniform residual-stack perturbation bounds, and an inductive 2nd-order product Taylor remainder
   bound `(i² / 2) * (a + b)^i * b * f` (no factorials or binomial sums).
2. **Continuous-Time Balanced Conditioning (`resFlow_balanced_conditioning`)**:
   Along ANY continuous gradient flow of `R_L(α, W) = (I + α W_{L-1}) ⋯ (I + α W_0)` initialized
   at `W(t₀) = 0` (arbitrary `L = m + 1`, arbitrary `d`, arbitrary `α ∈ ℝ`, arbitrary time-varying
   costate `U(t)`, zero small-`δ` assumption), exact shifted-balance conservation forces every
   intermediate forward stack `P_ℓ(t)` and backward Jacobian `S_ℓ(t)ᵀ` to obey the exact power-law
   spectral transfer `c_lo^{ℓ/L} ‖v‖ ≤ ‖P_ℓ(t) v‖ ≤ c_hi^{ℓ/L} ‖v‖` and
   `c_lo^{(L-ℓ)/L} ‖v‖ ≤ ‖S_ℓ(t)ᵀ v‖ ≤ c_hi^{(L-ℓ)/L} ‖v‖`.
3. **End-to-End Finite-Step GD Convergence & Uniform-in-Depth Conditioning
   (`hasDerivAt_resLoss_entry`, `resGD_scaling_invariance`,
   `resGD_uniform_depth_convergence_and_conditioning`)**:
   For ANY depth `L ≥ 1`, width `d`, branch scale `α > 0`, arbitrary (possibly non-normal,
   non-commuting!) target `Y` with `SpecLe (Y - 1) δ` (`0 ≤ δ ≤ 1/40`), and normalized step size
   `0 < s ≤ 1/2` with `η = s / (L * α²)`, proves for ALL steps `t : ℕ` from `W⁽⁰⁾ = 0`:
   - Linear convergence in BOTH `SpecLe` and `frobNorm` at depth-independent rate `(1 - s / 2)^t`;
   - Exact parameter-norm scaling `SpecLe (W_k⁽ᵗ⁾) (1 / (16 * L * α))`;
   - Uniform-in-depth forward signal and backward Jacobian conditioning in `[14/15, 16/15]`
     (condition number `≤ 8/7`) at EVERY layer `ℓ ≤ L` and EVERY step `t`;
   - Uniform-in-depth layer-gradient norm balance `‖G_{k₁}‖_F² ≤ (8/7)⁴ ‖G_{k₂}‖_F²`.
4. **Nonlinear Residual Stack Conditioning (`nonlinearRes_signal_and_jacobian_conditioning`,
   `tanhRes_signal_and_jacobian_conditioning`) & Unscaled Failure Separation
   (`resGD_unscaled_alpha_one_explosion`)**:
   Extends uniform forward signal and exact `HasFDerivAt` backward/forward Jacobian conditioning
   to nonlinear `L`-layer stacks `h_{ℓ+1} = h_ℓ + α W_ℓ σ(h_ℓ)` (specialized to `σ = Real.tanh`),
   and proves that fixed-step `α = 1, η = s` explodes after 1 step as `(1 + s δ)^L → ∞` while
   `α = 1/L, η = s L` converges linearly with `[14/15, 16/15]` conditioning for ALL `L ≥ 1`.
5. **Concrete Non-Commuting `2 × 2` Witness (`a36_trained_resnet_witness`)**:
   Non-normal target `Y = I₂ + (1/40) E₀₁` producing genuinely asymmetric, non-commuting layer
   weights `W₀⁽²⁾ ≠ W₁⁽²⁾` (`W₀⁽²⁾ W₁⁽²⁾ ≠ W₁⁽²⁾ W₀⁽²⁾`) from `W⁽⁰⁾ = 0`, full `L = 100`
   separation (`α = 1` error `> 1` vs `α = 1/100` linear contraction `(3/4)^t`), and a `tanh`
   nonlinear residual stack check.
-/

open scoped Matrix BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.A36

/-! ### 1. Operator-Norm, Frobenius & Product-Perturbation Calculus -/

lemma specLe_zero {m n : Type*} [Fintype m] [Fintype n] :
    SpecLe (0 : Matrix m n ℝ) 0 := by
  refine ⟨le_rfl, fun v => ?_⟩
  simp [Matrix.zero_mulVec]

lemma specLe_one {n : Type*} [Fintype n] [DecidableEq n] :
    SpecLe (1 : Matrix n n ℝ) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  simp [Matrix.one_mulVec]

lemma specLe_neg {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {c : ℝ}
    (hM : SpecLe M c) : SpecLe (-M) c := by
  simpa using specLe_smul (-1 : ℝ) hM

lemma specLe_sub {m n : Type*} [Fintype m] [Fintype n] {A B : Matrix m n ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A - B) (a + b) := by
  rw [sub_eq_add_neg]
  exact specLe_add hA (specLe_neg hB)

lemma specLe_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {B : Matrix n p ℝ} {a b : ℝ}
    (hA : SpecLe A a) (hB : SpecLe B b) : SpecLe (A * B) (a * b) := by
  refine ⟨mul_nonneg hA.1 hB.1, fun v => ?_⟩
  calc dotProduct ((A * B).mulVec v) ((A * B).mulVec v)
      = dotProduct (A.mulVec (B.mulVec v)) (A.mulVec (B.mulVec v)) := by
          rw [← Matrix.mulVec_mulVec]
    _ ≤ a ^ 2 * dotProduct (B.mulVec v) (B.mulVec v) := hA.2 _
    _ ≤ a ^ 2 * (b ^ 2 * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (hB.2 v) (sq_nonneg a)
    _ = (a * b) ^ 2 * dotProduct v v := by ring

lemma specLe_sum {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n ℝ) (c : ι → ℝ)
    (h : ∀ i ∈ s, SpecLe (A i) (c i)) :
    SpecLe (∑ i ∈ s, A i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specLe_zero
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact specLe_add (h a (Finset.mem_insert_self a t))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma frobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobNorm (0 : Matrix m n ℝ) = 0 := by
  unfold frobNorm
  simp [frobInner_eq_sum]

lemma frobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm (-A) = frobNorm A := by
  simpa using frobNorm_smul (-1 : ℝ) A

lemma frobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [frobInner_eq_sum, frobInner_eq_sum]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl

lemma frobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcs : (frobInner A B) ^ 2 ≤ frobInner A A * frobInner B B := by
    rw [frobInner_eq_sum, frobInner_eq_sum, frobInner_eq_sum]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun p : m × n => A p.1 p.2) (fun p : m × n => B p.1 p.2)
  have hAB : frobInner A B ≤ frobNorm A * frobNorm B := by
    have hnn : 0 ≤ frobNorm A * frobNorm B := mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    have hsq : (frobNorm A * frobNorm B) ^ 2 = frobInner A A * frobInner B B := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
    nlinarith [sq_nonneg (frobInner A B - frobNorm A * frobNorm B)]
  have hexp : frobInner (A + B) (A + B) =
      frobInner A A + 2 * frobInner A B + frobInner B B := by
    simp only [frobInner_eq_sum, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hsq : (frobNorm (A + B)) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [frobNorm_sq, hexp]
    have ha := frobNorm_sq A
    have hb := frobNorm_sq B
    nlinarith
  have hrhs : 0 ≤ frobNorm A + frobNorm B := add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
  nlinarith [frobNorm_nonneg (A + B)]

lemma frobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

lemma frobNorm_sum_le {m n ι : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (A : ι → Matrix m n ℝ) :
    frobNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, frobNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      linarith [frobNorm_add_le (A a) (∑ x ∈ t, A x), ih]

lemma frobInner_mul_left_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {a : ℝ} (hA : SpecLe A a) (B : Matrix n p ℝ) :
    frobInner (A * B) (A * B) ≤ a ^ 2 * frobInner B B := by
  have hrew : ∀ (M : Matrix m p ℝ), frobInner M M =
      ∑ j : p, dotProduct (fun i => M i j) (fun i => M i j) := fun M => by
    rw [frobInner_eq_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
  have hrewB : frobInner B B =
      ∑ j : p, dotProduct (fun i => B i j) (fun i => B i j) := by
    rw [frobInner_eq_sum, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
  rw [hrew, hrewB, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcol : (fun i => (A * B) i j) = A.mulVec (fun i => B i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol]
  exact hA.2 _

lemma frobNorm_mul_left_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : Matrix m n ℝ} {a : ℝ} (hA : SpecLe A a) (B : Matrix n p ℝ) :
    frobNorm (A * B) ≤ a * frobNorm B := by
  have hsq : (frobNorm (A * B)) ^ 2 ≤ (a * frobNorm B) ^ 2 := by
    rw [frobNorm_sq, mul_pow, frobNorm_sq]
    exact frobInner_mul_left_le hA B
  nlinarith [frobNorm_nonneg (A * B), mul_nonneg hA.1 (frobNorm_nonneg B)]

lemma frobNorm_mul_right_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) {B : Matrix n p ℝ} {b : ℝ} (hB : SpecLe B b) :
    frobNorm (A * B) ≤ b * frobNorm A := by
  have h := frobNorm_mul_left_le (specLe_transpose hB) Aᵀ
  rw [← Matrix.transpose_mul, frobNorm_transpose, frobNorm_transpose] at h
  exact h

lemma specLe_of_frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    SpecLe A (frobNorm A) := by
  refine ⟨frobNorm_nonneg A, fun v => ?_⟩
  rw [frobNorm_sq, frobInner_eq_sum, Fintype.sum_prod_type]
  calc dotProduct (A.mulVec v) (A.mulVec v)
      = ∑ i : m, (∑ j : n, A i j * v j) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, sq]
    _ ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * (∑ j : n, v j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) v
    _ = (∑ i : m, ∑ j : n, A i j * A i j) * dotProduct v v := by
          rw [← Finset.sum_mul]
          simp [dotProduct, sq]

lemma specLe_two_sided_of_sub_one {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {ε : ℝ} (hε : SpecLe (A - 1) ε) (v : n → ℝ) :
    (1 - ε) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) ∧
    Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) ≤ (1 + ε) * Real.sqrt (dotProduct v v) := by
  have hnorm_add : ∀ x y : n → ℝ,
      Real.sqrt (dotProduct (x + y) (x + y)) ≤
        Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y) := fun x y => by
    have hcs : (dotProduct x y) ^ 2 ≤ dotProduct x x * dotProduct y y := dotProduct_sq_le x y
    have hx_nn := dotProduct_self_nonneg x
    have hy_nn := dotProduct_self_nonneg y
    have hxy : dotProduct x y ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
      have hsq : (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
          dotProduct x x * dotProduct y y := by
        rw [mul_pow, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (dotProduct x x)) (Real.sqrt_nonneg (dotProduct y y))]
    have hexp : dotProduct (x + y) (x + y) =
        dotProduct x x + 2 * dotProduct x y + dotProduct y y := by
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y x]; ring
    have hsq : (Real.sqrt (dotProduct (x + y) (x + y))) ^ 2 ≤
        (Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y)) ^ 2 := by
      rw [Real.sq_sqrt (dotProduct_self_nonneg _), hexp, add_sq, Real.sq_sqrt hx_nn, Real.sq_sqrt hy_nn]
      linarith
    nlinarith [Real.sqrt_nonneg (dotProduct (x + y) (x + y)),
      Real.sqrt_nonneg (dotProduct x x), Real.sqrt_nonneg (dotProduct y y)]
  have hdiff := (specLe_iff_sqrt (A - 1) ε).mp hε |>.2 v
  have hneg : Real.sqrt (dotProduct ((1 - A).mulVec v) ((1 - A).mulVec v)) ≤
      ε * Real.sqrt (dotProduct v v) := by
    have h1 := ((specLe_iff_sqrt (-(A - 1)) ε).mp (specLe_neg hε)).2 v
    simpa [neg_sub] using h1
  constructor
  · have htri : Real.sqrt (dotProduct v v) ≤
        Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) +
        Real.sqrt (dotProduct ((1 - A).mulVec v) ((1 - A).mulVec v)) := by
      have hsplit : v = A.mulVec v + (1 - A).mulVec v := by
        rw [← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
      simpa only [← hsplit] using hnorm_add (A.mulVec v) ((1 - A).mulVec v)
    linarith
  · have htri : Real.sqrt (dotProduct (A.mulVec v) (A.mulVec v)) ≤
        Real.sqrt (dotProduct v v) +
        Real.sqrt (dotProduct ((A - 1).mulVec v) ((A - 1).mulVec v)) := by
      have hsplit : A.mulVec v = v + (A - 1).mulVec v := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      rw [hsplit]
      exact hnorm_add v ((A - 1).mulVec v)
    linarith

lemma specLe_prefixProd {L d : ℕ} (A : Fin L → Matrix (Fin d) (Fin d) ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ k, SpecLe (A k) a) :
    ∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L := L) (dims := fun _ => d) A i hi) (a ^ i)
  | 0, _ => by simpa [prefixProd_zero] using specLe_one
  | i + 1, hi => by
      rw [prefixProd_succ, pow_succ']
      exact specLe_mul (hA ⟨i, hi⟩) (specLe_prefixProd A ha hA i (Nat.le_of_lt hi))

lemma specLe_suffixProd {L d : ℕ} (A : Fin L → Matrix (Fin d) (Fin d) ℝ) {a : ℝ}
    (ha : 0 ≤ a) (hA : ∀ k, SpecLe (A k) a) (i : ℕ) (hi : i ≤ L) :
    SpecLe (suffixProd (L := L) (dims := fun _ => d) A i hi) (a ^ (L - i)) := by
  induction hn : L - i generalizing i with
  | zero =>
      have heq : i = L := by omega
      subst heq
      simpa [suffixProd_self] using specLe_one
  | succ k ih =>
      have hlt : i < L := by omega
      rw [suffixProd_step (L := L) (dims := fun _ => d) A i hlt, pow_succ]
      exact specLe_mul (ih (i + 1) hlt (by omega)) (hA ⟨i, hlt⟩)

/-- Exact prefix perturbation bound for ANY residual chain `∏ (I + B_k)`. -/
theorem prod_sub_one_specLe {L d : ℕ} (B : Fin L → Matrix (Fin d) (Fin d) ℝ) {b : ℝ}
    (_hb : 0 ≤ b) (hB : ∀ k, SpecLe (B k) b) :
    (∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) i hi - 1)
        ((1 + b) ^ i - 1)) ∧
    (∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (suffixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) i hi - 1)
        ((1 + b) ^ (L - i) - 1)) := by
  constructor
  · intro i hi
    induction i with
    | zero => simpa [prefixProd_zero] using specLe_zero
    | succ i ih =>
        have hi0 : i ≤ L := Nat.le_of_lt hi
        have hstep : prefixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) (i + 1) hi - 1 =
            (1 + B ⟨i, hi⟩) * (prefixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) i hi0 - 1) +
            B ⟨i, hi⟩ := by
          rw [prefixProd_succ, Matrix.mul_sub, Matrix.mul_one]; abel
        rw [hstep]
        have h1B : SpecLe (1 + B ⟨i, hi⟩) (1 + b) := specLe_add specLe_one (hB ⟨i, hi⟩)
        have hm := specLe_add (specLe_mul h1B (ih hi0)) (hB ⟨i, hi⟩)
        exact specLe_mono hm (by rw [pow_succ']; ring_nf; linarith)
  · intro i hi
    induction hn : L - i generalizing i with
    | zero =>
        have heq : i = L := by omega
        subst heq
        simpa [suffixProd_self] using specLe_zero
    | succ k ih =>
        have hlt : i < L := by omega
        have hstep : suffixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) i hi - 1 =
            (suffixProd (L := L) (dims := fun _ => d) (fun k => 1 + B k) (i + 1) hlt - 1) *
              (1 + B ⟨i, hlt⟩) + B ⟨i, hlt⟩ := by
          rw [suffixProd_step (fun k => 1 + B k) i hlt, Matrix.sub_mul, Matrix.one_mul]; abel
        rw [hstep]
        have h1B : SpecLe (1 + B ⟨i, hlt⟩) (1 + b) := specLe_add specLe_one (hB ⟨i, hlt⟩)
        have hm := specLe_add (specLe_mul (ih (i + 1) hlt (by omega)) h1B) (hB ⟨i, hlt⟩)
        exact specLe_mono hm (by rw [pow_succ]; ring_nf; linarith)

/-- Elementary exponential upper bound `exp x ≤ 1 + x + x²` for `0 ≤ x ≤ 1`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := (abs_le.mp (Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0])
    (n := 2) (by norm_num))).2
  simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hx0] at hb
  nlinarith

/-- Recursive first-order linearization of a matrix product `∏ (A_k + Δ_k)`. -/
def partialLinear {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (i : ℕ) → i ≤ L → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => 0
  | i + 1, hi =>
      A ⟨i, hi⟩ * partialLinear A Δ i (Nat.le_of_lt hi) +
        Δ ⟨i, hi⟩ * prefixProd (L := L) (dims := fun _ => d) A i (Nat.le_of_lt hi)

/-- Exact suffix-lifted identity linking `partialLinear` to `deepDRealize`. -/
lemma partialLinear_lift_eq {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∀ (i : ℕ) (hi : i ≤ L),
      suffixProd (L := L) (dims := fun _ => d) A i hi * partialLinear A Δ i hi =
        ∑ k : Fin L, if k.val < i then
          suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt * Δ k *
            prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
        else 0
  | 0, _ => by simp [partialLinear]
  | i + 1, hi => by
      have hi0 : i ≤ L := Nat.le_of_lt hi
      rw [partialLinear, Matrix.mul_add, ← Matrix.mul_assoc,
        ← suffixProd_step (L := L) (dims := fun _ => d) A i hi,
        partialLinear_lift_eq A Δ i hi0]
      let j : Fin L := ⟨i, hi⟩
      have hterm : suffixProd (L := L) (dims := fun _ => d) A (i + 1) hi *
          (Δ j * prefixProd (L := L) (dims := fun _ => d) A i hi0) =
          ∑ k : Fin L, if k = j then
            suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt * Δ k *
              prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
          else 0 := by
        simp [j, Matrix.mul_assoc]
      rw [hterm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj; simp [j]
      · have hne : k.val ≠ i := fun h => hkj (Fin.ext h)
        by_cases hlt : k.val < i
        · have hlt' : k.val < i + 1 := Nat.lt_succ_of_lt hlt
          simp [hkj, hlt, hlt']
        · have hlt' : ¬ k.val < i + 1 := by omega
          simp [hkj, hlt, hlt']

lemma partialLinear_top_eq_deepDRealize {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    partialLinear A Δ L le_rfl = deepDRealize (L := L) (dims := fun _ => d) A Δ := by
  have h := partialLinear_lift_eq A Δ L le_rfl
  rw [suffixProd_self, Matrix.one_mul] at h
  rw [h, deepDRealize]
  exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]

/-- Inductive 1st- and 2nd-order product perturbation bounds in Frobenius norm. -/
theorem prefixProd_taylor_frob_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b f : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hA : ∀ k, SpecLe (A k) a) (hΔs : ∀ k, SpecLe (Δ k) b) (hΔf : ∀ k, frobNorm (Δ k) ≤ f) :
    ∀ (i : ℕ) (hi : i ≤ L),
      frobNorm (prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi -
        prefixProd (L := L) (dims := fun _ => d) A i hi) ≤
        (i : ℝ) * (a + b) ^ (i - 1) * f ∧
      frobNorm (prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi -
        prefixProd (L := L) (dims := fun _ => d) A i hi - partialLinear A Δ i hi) ≤
        ((i : ℝ) ^ 2 / 2) * (a + b) ^ i * b * f
  | 0, _ => by simp [prefixProd_zero, partialLinear, frobNorm_zero]
  | i + 1, hi => by
      have hi0 : i ≤ L := Nat.le_of_lt hi
      have ⟨ih1, ih2⟩ := prefixProd_taylor_frob_le A Δ ha hb hf hA hΔs hΔf i hi0
      set P' := prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi0
      set P := prefixProd (L := L) (dims := fun _ => d) A i hi0
      set D := partialLinear A Δ i hi0
      have hAj : SpecLe (A ⟨i, hi⟩) a := hA ⟨i, hi⟩
      have hΔj : SpecLe (Δ ⟨i, hi⟩) b := hΔs ⟨i, hi⟩
      have hADj : SpecLe (A ⟨i, hi⟩ + Δ ⟨i, hi⟩) (a + b) := specLe_add hAj hΔj
      have hab1 : 1 ≤ a + b := by linarith
      have hab_nn : 0 ≤ a + b := by linarith
      have ha_nn : 0 ≤ a := by linarith
      have hP : SpecLe P (a ^ i) := specLe_prefixProd A ha_nn hA i hi0
      have hstep1 : prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) (i + 1) hi -
          prefixProd (L := L) (dims := fun _ => d) A (i + 1) hi =
          (A ⟨i, hi⟩ + Δ ⟨i, hi⟩) * (P' - P) + Δ ⟨i, hi⟩ * P := by
        rw [prefixProd_succ, prefixProd_succ]
        simp only [P', P, Matrix.mul_sub, Matrix.add_mul]; abel
      have hstep2 : prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) (i + 1) hi -
          prefixProd (L := L) (dims := fun _ => d) A (i + 1) hi - partialLinear A Δ (i + 1) hi =
          A ⟨i, hi⟩ * (P' - P - D) + Δ ⟨i, hi⟩ * (P' - P) := by
        rw [prefixProd_succ, prefixProd_succ, partialLinear]
        simp only [P', P, D, Matrix.mul_sub, Matrix.add_mul]; abel
      constructor
      · rw [hstep1]
        have ht1 : frobNorm ((A ⟨i, hi⟩ + Δ ⟨i, hi⟩) * (P' - P)) ≤
            (a + b) * ((i : ℝ) * (a + b) ^ (i - 1) * f) :=
          le_trans (frobNorm_mul_left_le hADj _) (mul_le_mul_of_nonneg_left ih1 hab_nn)
        have ht2 : frobNorm (Δ ⟨i, hi⟩ * P) ≤ a ^ i * f := by
          calc frobNorm (Δ ⟨i, hi⟩ * P) ≤ a ^ i * frobNorm (Δ ⟨i, hi⟩) :=
                frobNorm_mul_right_le _ hP
            _ ≤ a ^ i * f := mul_le_mul_of_nonneg_left (hΔf ⟨i, hi⟩) (pow_nonneg ha_nn i)
        have htri := le_trans (frobNorm_add_le _ _) (add_le_add ht1 ht2)
        have hpow_a : a ^ i ≤ (a + b) ^ i := pow_le_pow_left₀ ha_nn (by linarith) i
        cases i with
        | zero => simp at htri ⊢; linarith
        | succ k =>
            have hsimp : (a + b) * (((k + 1 : ℕ) : ℝ) * (a + b) ^ k * f) =
                ((k + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * f := by rw [pow_succ']; ring
            calc frobNorm ((A ⟨k + 1, hi⟩ + Δ ⟨k + 1, hi⟩) * (P' - P) + Δ ⟨k + 1, hi⟩ * P)
                ≤ ((k + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * f + a ^ (k + 1) * f := by
                    simpa only [Nat.add_sub_cancel, hsimp] using htri
              _ ≤ ((k + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * f + (a + b) ^ (k + 1) * f := by
                    linarith [mul_le_mul_of_nonneg_right hpow_a hf]
              _ = ((k + 1 + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * f := by push_cast; ring
      · rw [hstep2]
        have ht1 : frobNorm (A ⟨i, hi⟩ * (P' - P - D)) ≤
            a * (((i : ℝ) ^ 2 / 2) * (a + b) ^ i * b * f) :=
          le_trans (frobNorm_mul_left_le hAj _) (mul_le_mul_of_nonneg_left ih2 ha_nn)
        have ht2 : frobNorm (Δ ⟨i, hi⟩ * (P' - P)) ≤
            b * ((i : ℝ) * (a + b) ^ (i - 1) * f) :=
          le_trans (frobNorm_mul_left_le hΔj _) (mul_le_mul_of_nonneg_left ih1 hb)
        have htri := le_trans (frobNorm_add_le _ _) (add_le_add ht1 ht2)
        have h1 : a * (a + b) ^ i ≤ (a + b) ^ (i + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hab_nn i)
        have h2 : (a + b) ^ (i - 1) ≤ (a + b) ^ (i + 1) :=
          pow_le_pow_right₀ hab1 (by omega)
        have hc1 : a * (((i : ℝ) ^ 2 / 2) * (a + b) ^ i * b * f) ≤
            ((i : ℝ) ^ 2 / 2) * (a + b) ^ (i + 1) * b * f := by
          have := mul_le_mul_of_nonneg_right h1
            (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (i : ℝ) ^ 2 / 2) hb) hf)
          linarith
        have hc2 : b * ((i : ℝ) * (a + b) ^ (i - 1) * f) ≤
            (i : ℝ) * (a + b) ^ (i + 1) * b * f := by
          have := mul_le_mul_of_nonneg_right h2
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hb) hf)
          linarith
        have hc3 : (((i : ℝ) ^ 2 / 2) + (i : ℝ)) * ((a + b) ^ (i + 1) * b * f) ≤
            (((i + 1 : ℕ) : ℝ) ^ 2 / 2) * ((a + b) ^ (i + 1) * b * f) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (mul_nonneg (pow_nonneg hab_nn _) hb) hf)
          push_cast; nlinarith
        linarith

/-- Inductive 1st- and 2nd-order product perturbation bounds in spectral norm `SpecLe`. -/
theorem prefixProd_taylor_spec_le {L d : ℕ} (A Δ : Fin L → Matrix (Fin d) (Fin d) ℝ)
    {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ k, SpecLe (A k) a) (hΔ : ∀ k, SpecLe (Δ k) b) :
    ∀ (i : ℕ) (hi : i ≤ L),
      SpecLe (prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi -
        prefixProd (L := L) (dims := fun _ => d) A i hi)
        ((i : ℝ) * (a + b) ^ (i - 1) * b) ∧
      SpecLe (prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi -
        prefixProd (L := L) (dims := fun _ => d) A i hi - partialLinear A Δ i hi)
        (((i : ℝ) ^ 2 / 2) * (a + b) ^ i * b * b)
  | 0, _ => by simp [prefixProd_zero, partialLinear, specLe_zero]
  | i + 1, hi => by
      have hi0 : i ≤ L := Nat.le_of_lt hi
      have ⟨ih1, ih2⟩ := prefixProd_taylor_spec_le A Δ ha hb hA hΔ i hi0
      set P' := prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) i hi0
      set P := prefixProd (L := L) (dims := fun _ => d) A i hi0
      set D := partialLinear A Δ i hi0
      have hAj : SpecLe (A ⟨i, hi⟩) a := hA ⟨i, hi⟩
      have hΔj : SpecLe (Δ ⟨i, hi⟩) b := hΔ ⟨i, hi⟩
      have hADj : SpecLe (A ⟨i, hi⟩ + Δ ⟨i, hi⟩) (a + b) := specLe_add hAj hΔj
      have hab1 : 1 ≤ a + b := by linarith
      have hab_nn : 0 ≤ a + b := by linarith
      have ha_nn : 0 ≤ a := by linarith
      have hP : SpecLe P (a ^ i) := specLe_prefixProd A ha_nn hA i hi0
      have hstep1 : prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) (i + 1) hi -
          prefixProd (L := L) (dims := fun _ => d) A (i + 1) hi =
          (A ⟨i, hi⟩ + Δ ⟨i, hi⟩) * (P' - P) + Δ ⟨i, hi⟩ * P := by
        rw [prefixProd_succ, prefixProd_succ]
        simp only [P', P, Matrix.mul_sub, Matrix.add_mul]; abel
      have hstep2 : prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) (i + 1) hi -
          prefixProd (L := L) (dims := fun _ => d) A (i + 1) hi - partialLinear A Δ (i + 1) hi =
          A ⟨i, hi⟩ * (P' - P - D) + Δ ⟨i, hi⟩ * (P' - P) := by
        rw [prefixProd_succ, prefixProd_succ, partialLinear]
        simp only [P', P, D, Matrix.mul_sub, Matrix.add_mul]; abel
      constructor
      · rw [hstep1]
        refine specLe_mono (specLe_add (specLe_mul hADj ih1) (specLe_mul hΔj hP)) ?_
        have hpow_a : a ^ i ≤ (a + b) ^ i := pow_le_pow_left₀ ha_nn (by linarith) i
        cases i with
        | zero => simp
        | succ k =>
            have hsimp : (a + b) * (((k + 1 : ℕ) : ℝ) * (a + b) ^ k * b) =
                ((k + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * b := by rw [pow_succ']; ring
            calc (a + b) * (((k + 1 : ℕ) : ℝ) * (a + b) ^ k * b) + b * a ^ (k + 1)
                ≤ ((k + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * b + b * (a + b) ^ (k + 1) := by
                    rw [hsimp]; linarith [mul_le_mul_of_nonneg_left hpow_a hb]
              _ = ((k + 1 + 1 : ℕ) : ℝ) * (a + b) ^ (k + 1) * b := by push_cast; ring
      · rw [hstep2]
        refine specLe_mono (specLe_add (specLe_mul hAj ih2) (specLe_mul hΔj ih1)) ?_
        have h1 : a * (a + b) ^ i ≤ (a + b) ^ (i + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hab_nn i)
        have h2 : (a + b) ^ (i - 1) ≤ (a + b) ^ (i + 1) :=
          pow_le_pow_right₀ hab1 (by omega)
        have hc1 : a * (((i : ℝ) ^ 2 / 2) * (a + b) ^ i * b * b) ≤
            ((i : ℝ) ^ 2 / 2) * (a + b) ^ (i + 1) * b * b := by
          have := mul_le_mul_of_nonneg_right h1
            (mul_nonneg (mul_nonneg (by positivity : 0 ≤ (i : ℝ) ^ 2 / 2) hb) hb)
          linarith
        have hc2 : b * ((i : ℝ) * (a + b) ^ (i - 1) * b) ≤
            (i : ℝ) * (a + b) ^ (i + 1) * b * b := by
          have := mul_le_mul_of_nonneg_right h2
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg i) hb) hb)
          linarith
        have hc3 : (((i : ℝ) ^ 2 / 2) + (i : ℝ)) * ((a + b) ^ (i + 1) * b * b) ≤
            (((i + 1 : ℕ) : ℝ) ^ 2 / 2) * ((a + b) ^ (i + 1) * b * b) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (mul_nonneg (pow_nonneg hab_nn _) hb) hb)
          push_cast; nlinarith
        linarith

/-! ### 2. Continuous-Time Balanced Spectral Conditioning Along ANY Gradient Flow -/

private lemma pow_diag_conj_orth {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) :
    ∀ k : ℕ, (U * Matrix.diagonal lam * Uᵀ) ^ k =
      U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ
  | 0 => by
      simp only [pow_zero]
      have hd : Matrix.diagonal (fun _ : Fin d => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [hd, Matrix.mul_one, hU1]
  | k + 1 => by
      rw [pow_succ, pow_diag_conj_orth U lam hU1 hU2 k]
      calc (U * Matrix.diagonal (fun i => lam i ^ k) * Uᵀ) * (U * Matrix.diagonal lam * Uᵀ)
          = U * Matrix.diagonal (fun i => lam i ^ k) * (Uᵀ * U) * Matrix.diagonal lam * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ k) * Matrix.diagonal lam) * Uᵀ := by
              rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * Uᵀ := by
              rw [Matrix.diagonal_mul_diagonal]
              simp only [pow_succ]

private lemma psd_pow_rayleigh_transfer {d L : ℕ} (hL : 0 < L)
    (G : Matrix (Fin d) (Fin d) ℝ) (hGs : Gᵀ = G) (hGpsd : ∀ v, 0 ≤ dotProduct v (G.mulVec v))
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hGL : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤ dotProduct v ((G ^ L).mulVec v) ∧
      dotProduct v ((G ^ L).mulVec v) ≤ cHi ^ 2 * dotProduct v v)
    (ℓ : ℕ) (v : Fin d → ℝ) :
    cLo ^ (2 * (ℓ : ℝ) / (L : ℝ)) * dotProduct v v ≤ dotProduct v ((G ^ ℓ).mulVec v) ∧
    dotProduct v ((G ^ ℓ).mulVec v) ≤ cHi ^ (2 * (ℓ : ℝ) / (L : ℝ)) * dotProduct v v := by
  rcases real_symm_spectral hGs with ⟨U, lam, hU1, hU2, hspec⟩
  have hquad : ∀ k : ℕ, ∀ x : Fin d → ℝ,
      dotProduct x ((G ^ k).mulVec x) =
        ∑ i : Fin d, lam i ^ k * (Uᵀ.mulVec x i) ^ 2 := fun k x => by
    rw [hspec, pow_diag_conj_orth U lam hU1 hU2 k,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
    simp [Matrix.mulVec_diagonal, dotProduct, sq, mul_left_comm]
  have hlam_nn : ∀ i : Fin d, 0 ≤ lam i := fun i => by
    let u : Fin d → ℝ := fun j => U j i
    have hUu : Uᵀ.mulVec u = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, u, eq_comm] using h
    have h1 := hGpsd u
    have hq := hquad 1 u
    simp only [pow_one, hUu, Pi.single_apply] at hq
    rw [hq] at h1
    simpa using h1
  have hlam_bounds : ∀ i : Fin d,
      cLo ^ (2 * (ℓ : ℝ) / (L : ℝ)) ≤ lam i ^ ℓ ∧ lam i ^ ℓ ≤ cHi ^ (2 * (ℓ : ℝ) / (L : ℝ)) := by
    intro i
    let u : Fin d → ℝ := fun j => U j i
    have hUu : Uᵀ.mulVec u = Pi.single i 1 := by
      ext j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, u, eq_comm] using h
    have hunorm : dotProduct u u = 1 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u] using h
    have ⟨hlo_i, hhi_i⟩ := hGL u
    have hqL := hquad L u
    rw [hUu] at hqL
    have hqL' : dotProduct u ((G ^ L).mulVec u) = lam i ^ L := by
      rw [hqL]; simp [Pi.single_apply]
    rw [hqL', hunorm, mul_one] at hlo_i; rw [hqL', hunorm, mul_one] at hhi_i
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hα_nn : 0 ≤ (ℓ : ℝ) / (L : ℝ) := div_nonneg (Nat.cast_nonneg ℓ) hLpos.le
    have hlam_pow_rpow : (lam i ^ L) ^ ((ℓ : ℝ) / (L : ℝ)) = lam i ^ ℓ := by
      rw [← Real.rpow_natCast (lam i) L, ← Real.rpow_mul (hlam_nn i)]
      have hc : (L : ℝ) * ((ℓ : ℝ) / (L : ℝ)) = (ℓ : ℝ) := mul_div_cancel₀ _ hLpos.ne'
      rw [hc, Real.rpow_natCast]
    have hc_pow : ∀ c : ℝ, 0 < c → (c ^ 2) ^ ((ℓ : ℝ) / (L : ℝ)) = c ^ (2 * (ℓ : ℝ) / (L : ℝ)) :=
      fun c hc => by
        rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
        congr 1; push_cast; ring
    constructor
    · rw [← hc_pow cLo hcLo, ← hlam_pow_rpow]
      exact Real.rpow_le_rpow (sq_nonneg cLo) hlo_i hα_nn
    · rw [← hc_pow cHi (lt_of_lt_of_le hcLo hcHi), ← hlam_pow_rpow]
      exact Real.rpow_le_rpow (pow_nonneg (hlam_nn i) L) hhi_i hα_nn
  have hw_norm : ∑ i : Fin d, (Uᵀ.mulVec v i) ^ 2 = dotProduct v v := by
    have h : dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) = dotProduct v v := by
      rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hU1,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using h
  rw [hquad ℓ v, ← hw_norm, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hlam_bounds i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hlam_bounds i).2 (sq_nonneg _)

/-- For any square real matrix `R`, two-sided singular-value bounds transfer verbatim to `Rᵀ`. -/
lemma sq_transpose_rayleigh_transfer {d : ℕ} (R : Matrix (Fin d) (Fin d) ℝ)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hR : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤ dotProduct (R.mulVec v) (R.mulVec v) ∧
      dotProduct (R.mulVec v) (R.mulVec v) ≤ cHi ^ 2 * dotProduct v v)
    (v : Fin d → ℝ) :
    cLo ^ 2 * dotProduct v v ≤ dotProduct (Rᵀ.mulVec v) (Rᵀ.mulVec v) ∧
    dotProduct (Rᵀ.mulVec v) (Rᵀ.mulVec v) ≤ cHi ^ 2 * dotProduct v v := by
  have hup : SpecLe Rᵀ cHi :=
    specLe_transpose ⟨lt_of_lt_of_le hcLo hcHi |>.le, fun x => (hR x).2⟩
  refine ⟨?_, hup.2 v⟩
  have hR_inj : Function.Injective R.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 := (hR x).1
    change R.mulVec x = 0 at hx
    rw [hx, dotProduct_zero] at h0
    have hx0 : dotProduct x x = 0 :=
      le_antisymm (by nlinarith [sq_pos_of_pos hcLo]) (dotProduct_self_nonneg x)
    ext i
    have hi : x i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (x j))).mp hx0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hR_surj : Function.Surjective R.mulVecLin :=
    LinearMap.injective_iff_surjective.mp hR_inj
  have hRt_inj : ∀ u : Fin d → ℝ, Rᵀ.mulVec u = 0 → u = 0 := by
    intro u hu
    rcases hR_surj u with ⟨x, hx⟩
    change R.mulVec x = u at hx
    have hu0 : dotProduct u u = 0 := by
      calc dotProduct u u = dotProduct u (R.mulVec x) := by rw [hx]
        _ = dotProduct (Rᵀ.mulVec u) x := dotProduct_mulVec_transpose R u x
        _ = 0 := by rw [hu, zero_dotProduct]
    ext i
    have hi : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp hu0 i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  have hRRs : (R * Rᵀ)ᵀ = R * Rᵀ := by simp [Matrix.transpose_mul]
  rcases real_symm_spectral hRRs with ⟨U, lam, hU1, hU2, hspec⟩
  have hlam_ge : ∀ i : Fin d, cLo ^ 2 ≤ lam i := by
    intro i
    let u : Fin d → ℝ := fun j => U j i
    have hunorm : dotProduct u u = 1 := by
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hU2
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, u] using h
    have hu_ne : u ≠ 0 := by intro h; rw [h, dotProduct_zero] at hunorm; norm_num at hunorm
    have heig : (R * Rᵀ).mulVec u = lam i • u := by
      have hmul : (R * Rᵀ) * U = U * Matrix.diagonal lam := by
        calc (R * Rᵀ) * U = (U * Matrix.diagonal lam * Uᵀ) * U := congrArg (· * U) hspec
          _ = U * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
          _ = U * Matrix.diagonal lam := by rw [hU2, Matrix.mul_one]
      ext j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hmul
      simpa [Matrix.mulVec, Matrix.mul_apply, Matrix.diagonal_apply, dotProduct, u, mul_comm] using h
    let w : Fin d → ℝ := Rᵀ.mulVec u
    have hw_ne : w ≠ 0 := fun hw => hu_ne (hRt_inj u hw)
    have hw_pos : 0 < dotProduct w w := by
      by_contra hnp
      push_neg at hnp
      have hw0 : dotProduct w w = 0 := le_antisymm hnp (dotProduct_self_nonneg w)
      apply hw_ne; ext j
      have hj : w j * w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (w k))).mp hw0 j (Finset.mem_univ j)
      exact mul_self_eq_zero.mp hj
    have hRw : R.mulVec w = lam i • u := by
      simpa only [w, Matrix.mulVec_mulVec] using heig
    have hlower := (hR w).1
    have hRw_sq : dotProduct (R.mulVec w) (R.mulVec w) = lam i * dotProduct w w := by
      calc dotProduct (R.mulVec w) (R.mulVec w)
          = dotProduct (lam i • u) (R.mulVec w) := by rw [hRw]
        _ = lam i * dotProduct u (R.mulVec w) := by rw [smul_dotProduct, smul_eq_mul]
        _ = lam i * dotProduct (Rᵀ.mulVec u) w := by rw [dotProduct_mulVec_transpose]
        _ = lam i * dotProduct w w := rfl
    rw [hRw_sq] at hlower
    nlinarith
  have hq : dotProduct (Rᵀ.mulVec v) (Rᵀ.mulVec v) =
      ∑ i : Fin d, lam i * (Uᵀ.mulVec v i) ^ 2 := by
    calc dotProduct (Rᵀ.mulVec v) (Rᵀ.mulVec v)
        = dotProduct v (R.mulVec (Rᵀ.mulVec v)) := by
            rw [dotProduct_mulVec_transpose R v (Rᵀ.mulVec v)]
      _ = dotProduct v ((R * Rᵀ).mulVec v) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct v ((U * Matrix.diagonal lam * Uᵀ).mulVec v) := by
            exact congrArg (fun M => dotProduct v (M.mulVec v)) hspec
      _ = ∑ i : Fin d, lam i * (Uᵀ.mulVec v i) ^ 2 := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_transpose]
            simp [Matrix.mulVec_diagonal, dotProduct, sq, mul_left_comm]
  have hw_norm : ∑ i : Fin d, (Uᵀ.mulVec v i) ^ 2 = dotProduct v v := by
    have h : dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v) = dotProduct v v := by
      rw [dotProduct_mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec, hU1,
        Matrix.one_mulVec]
    simpa [dotProduct, sq] using h
  rw [hq, ← hw_norm, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (hlam_ge i) (sq_nonneg _)

/-- **A36 Theorem 2 (Continuous-Time Balanced Spectral Conditioning Along ANY Gradient Flow)**:
Along ANY continuous residual gradient flow `Ẇ_k = resHorizStep α (W t) (U t) k` initialized at
`W t₀ = 0` on an open preconnected interval `s ⊆ ℝ` (arbitrary depth `L = m + 1`, arbitrary width
`d`, arbitrary `α ∈ ℝ`, arbitrary time-varying costate `U(t)`, NO small-`δ` assumption):
1. All `m` shifted residual imbalances remain identically zero: `resImbalance α (W t) j = 0`;
2. If the end-to-end trained operator `R_L(t)` has singular values in `[cLo, cHi]` (`0 < cLo ≤ cHi`),
   then EVERY intermediate forward stack `P_ℓ(t)` (`0 ≤ ℓ ≤ L`) has singular values in
   `[cLo^{ℓ/L}, cHi^{ℓ/L}]`, and EVERY intermediate backward Jacobian `S_ℓ(t)ᵀ` has singular values
   in `[cLo^{(L-ℓ)/L}, cHi^{(L-ℓ)/L}]`! -/
theorem resFlow_balanced_conditioning {m d : ℕ} (α : ℝ)
    {s : Set ℝ} (hs : IsOpen s) (hs' : IsPreconnected s)
    (W : ℝ → Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (U : ℝ → Matrix (Fin d) (Fin d) ℝ)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (hinit : W t₀ = 0)
    (hflow : ∀ τ ∈ s, ∀ k a b,
      HasDerivAt (fun r => W r k a b) (resHorizStep α (W τ) (U τ) k a b) τ)
    {cLo cHi : ℝ} (hcLo : 0 < cLo) (hcHi : cLo ≤ cHi)
    (hR : ∀ v : Fin d → ℝ,
      cLo ^ 2 * dotProduct v v ≤
        dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ∧
      dotProduct ((resRealize α (W t)).mulVec v) ((resRealize α (W t)).mulVec v) ≤
        cHi ^ 2 * dotProduct v v) :
    (∀ j : Fin m, resImbalance α (W t) j = 0) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m + 1) (v : Fin d → ℝ),
      cLo ^ (2 * (ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v ≤
        dotProduct ((prefixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
          ((prefixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v) ∧
      dotProduct ((prefixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
          ((prefixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v) ≤
        cHi ^ (2 * (ℓ : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ m + 1) (v : Fin d → ℝ),
      cLo ^ (2 * ((m + 1 - ℓ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v ≤
        dotProduct ((suffixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec v)
          ((suffixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec v) ∧
      dotProduct ((suffixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec v)
          ((suffixProd (L := m + 1) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec v) ≤
        cHi ^ (2 * ((m + 1 - ℓ : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * dotProduct v v) := by
  have hbal : ∀ j : Fin m, resImbalance α (W t) j = 0 := fun j => by
    rw [resImbalance_const_of_horizFlow_open α hs hs' W U hflow j ht ht₀, hinit]
    unfold resImbalance deepImbalance
    rw [resWeights_zero]
    simp
  set A : DeepWeights (m + 1) (fun _ => d) ℝ := resWeights α (W t)
  have hR_eq_P : resRealize α (W t) = prefixProd (L := m + 1) (dims := fun _ => d) A (m + 1) le_rfl := by
    exact (prefixProd_last (L := m + 1) (dims := fun _ => d) A).symm
  have hR_eq_S : resRealize α (W t) = suffixProd (L := m + 1) (dims := fun _ => d) A 0 (Nat.zero_le _) :=
    rfl
  have hqtm : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ),
      dotProduct x ((Mᵀ * M).mulVec x) = dotProduct (M.mulVec x) (M.mulVec x) := fun M x => by
    calc dotProduct x ((Mᵀ * M).mulVec x)
        = dotProduct (Mᵀ.mulVec (M.mulVec x)) x := by
            rw [← Matrix.mulVec_mulVec, dotProduct_comm]
      _ = dotProduct (M.mulVec x) (M.mulVec x) := (dotProduct_mulVec_transpose M (M.mulVec x) x).symm
  have hqmt : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ),
      dotProduct x ((M * Mᵀ).mulVec x) = dotProduct (Mᵀ.mulVec x) (Mᵀ.mulVec x) := fun M x => by
    simpa only [Matrix.transpose_transpose] using hqtm Mᵀ x
  refine ⟨hbal, ?_, ?_⟩
  · intro ℓ hℓ v
    cases ℓ with
    | zero =>
        simp [prefixProd_zero, Matrix.one_mulVec]
    | succ k =>
        have hk : k < m + 1 := Nat.lt_of_succ_le hℓ
        set gramR : Matrix (Fin d) (Fin d) ℝ :=
          (A ⟨0, Nat.zero_lt_succ m⟩)ᵀ * A ⟨0, Nat.zero_lt_succ m⟩
        have hGRs : gramRᵀ = gramR := by simp [gramR, Matrix.transpose_mul]
        have hGRpsd : ∀ x, 0 ≤ dotProduct x (gramR.mulVec x) := fun x => by
          rw [hqtm]; exact dotProduct_self_nonneg _
        have hGR_pow : gramR ^ (m + 1) = (resRealize α (W t))ᵀ * resRealize α (W t) := by
          rw [hR_eq_P, ← prefixProd_gram_right_balanced A hbal m (Nat.lt_succ_self m)]
        have hGRL : ∀ x,
            cLo ^ 2 * dotProduct x x ≤ dotProduct x ((gramR ^ (m + 1)).mulVec x) ∧
            dotProduct x ((gramR ^ (m + 1)).mulVec x) ≤ cHi ^ 2 * dotProduct x x := fun x => by
          rw [hGR_pow, hqtm]; exact hR x
        have hPk : dotProduct ((prefixProd A (k + 1) hℓ).mulVec v)
            ((prefixProd A (k + 1) hℓ).mulVec v) = dotProduct v ((gramR ^ (k + 1)).mulVec v) := by
          rw [← prefixProd_gram_right_balanced A hbal k hk, hqtm]
        rw [hPk]
        exact psd_pow_rayleigh_transfer (Nat.zero_lt_succ m) gramR hGRs hGRpsd hcLo hcHi hGRL (k + 1) v
  · intro ℓ hℓ v
    by_cases htop : ℓ = m + 1
    · subst htop
      simp [suffixProd_self, Matrix.one_mulVec]
    · have hℓlt : ℓ < m + 1 := Nat.lt_of_le_of_ne hℓ htop
      set gramL : Matrix (Fin d) (Fin d) ℝ :=
        A ⟨m, Nat.lt_succ_self m⟩ * (A ⟨m, Nat.lt_succ_self m⟩)ᵀ
      have hGLs : gramLᵀ = gramL := by simp [gramL, Matrix.transpose_mul]
      have hGLpsd : ∀ x, 0 ≤ dotProduct x (gramL.mulVec x) := fun x => by
        rw [hqmt]; exact dotProduct_self_nonneg _
      have hGL_pow : gramL ^ (m + 1) = resRealize α (W t) * (resRealize α (W t))ᵀ := by
        have h0 := suffixProd_gram_left_balanced A hbal 0 (Nat.zero_lt_succ m)
        simp only [Nat.sub_zero] at h0
        rw [hR_eq_S, ← h0]
      have hGLL : ∀ x,
          cLo ^ 2 * dotProduct x x ≤ dotProduct x ((gramL ^ (m + 1)).mulVec x) ∧
          dotProduct x ((gramL ^ (m + 1)).mulVec x) ≤ cHi ^ 2 * dotProduct x x := fun x => by
        rw [hGL_pow, hqmt]
        exact sq_transpose_rayleigh_transfer (resRealize α (W t)) hcLo hcHi hR x
      have hSk : dotProduct ((suffixProd A ℓ hℓ)ᵀ.mulVec v)
          ((suffixProd A ℓ hℓ)ᵀ.mulVec v) = dotProduct v ((gramL ^ (m + 1 - ℓ)).mulVec v) := by
        rw [← suffixProd_gram_left_balanced A hbal ℓ hℓlt, hqmt]
      rw [hSk]
      exact psd_pow_rayleigh_transfer (Nat.zero_lt_succ m) gramL hGLs hGLpsd hcLo hcHi hGLL
        (m + 1 - ℓ) v

/-! ### 3. Finite-Step Gradient Descent on Non-Commuting `L`-Layer Linear ResNets -/

/-- Squared-loss objective `L(W) = (1/2) ‖R_L(α, W) - Y‖_F²`. -/
noncomputable def resLoss {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobInner (resRealize α W - Y) (resRealize α W - Y)

/-- Exact Frobenius gradient `∇_{W_k} L(W) = α S_{k+1}ᵀ (R_L(α, W) - Y) P_kᵀ`. -/
def resGrad {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) : Fin L → Matrix (Fin d) (Fin d) ℝ :=
  resHorizStep α W (resRealize α W - Y)

/-- Exact verification that `resGrad` gives the entrywise partial derivative of `resLoss`. -/
theorem hasDerivAt_resLoss_entry {L d : ℕ} (α : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (k₀ : Fin L) (a₀ b₀ : Fin d) :
    HasDerivAt (fun τ : ℝ => resLoss α Y (fun k =>
        if k = k₀ then W k + τ • Matrix.single a₀ b₀ (1 : ℝ) else W k))
      (resGrad α Y W k₀ a₀ b₀) 0 := by
  let Wτ : ℝ → Fin L → Matrix (Fin d) (Fin d) ℝ :=
    fun τ k => if k = k₀ then W k + τ • Matrix.single a₀ b₀ (1 : ℝ) else W k
  let δW : Fin L → Matrix (Fin d) (Fin d) ℝ :=
    fun k => if k = k₀ then Matrix.single a₀ b₀ (1 : ℝ) else 0
  have hA : ∀ k a b, HasDerivAt (fun τ => resWeights α (Wτ τ) k a b) (α * δW k a b) 0 := by
    intro k a b
    by_cases hk : k = k₀
    · subst hk
      simp only [Wτ, δW, if_true, resWeights, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : HasDerivAt (fun τ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) a b +
          α * (W k a b + τ * Matrix.single a₀ b₀ (1 : ℝ) a b))
          (α * Matrix.single a₀ b₀ (1 : ℝ) a b) 0 := by
        have ht := (((hasDerivAt_id (0 : ℝ)).mul_const (Matrix.single a₀ b₀ (1 : ℝ) a b)).const_add
          (W k a b)).const_mul α |>.const_add ((1 : Matrix (Fin d) (Fin d) ℝ) a b)
        exact ht.congr_deriv (by ring)
      exact h1
    · simp only [Wτ, δW, if_neg hk, resWeights, Matrix.zero_apply, mul_zero]
      exact hasDerivAt_const (0 : ℝ) _
  have hR : ∀ a b, HasDerivAt (fun τ => resRealize α (Wτ τ) a b)
      (resDRealize α W δW a b) 0 := fun a b => by
    have h := hasDerivAt_deepRealize_entry (fun τ => resWeights α (Wτ τ))
      (fun k => α • δW k) 0 (fun k x y => by simpa [smul_eq_mul] using hA k x y) a b
    have h0 : Wτ 0 = W := by funext k; simp [Wτ]
    rw [h0] at h
    refine h.congr_deriv ?_
    unfold resDRealize deepDRealize
    simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
      Finset.mul_sum, smul_eq_mul]
  have hsum : HasDerivAt (fun τ => (1 / 2 : ℝ) *
      ∑ p : Fin d × Fin d, (resRealize α (Wτ τ) p.1 p.2 - Y p.1 p.2) *
        (resRealize α (Wτ τ) p.1 p.2 - Y p.1 p.2))
      ((1 / 2 : ℝ) * ∑ p : Fin d × Fin d,
        (resDRealize α W δW p.1 p.2 * (resRealize α W p.1 p.2 - Y p.1 p.2) +
          (resRealize α W p.1 p.2 - Y p.1 p.2) * resDRealize α W δW p.1 p.2)) 0 := by
    have hs := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d × Fin d))) fun p _ => by
      have hp := (hR p.1 p.2).sub_const (Y p.1 p.2)
      have h0 : Wτ 0 = W := by funext k; simp [Wτ]
      simpa only [h0, Matrix.sub_apply] using hp.mul hp
    exact hs.const_mul (1 / 2 : ℝ)
  have heq_fn : (fun τ => resLoss α Y (Wτ τ)) =
      fun τ => (1 / 2 : ℝ) * ∑ p : Fin d × Fin d,
        (resRealize α (Wτ τ) p.1 p.2 - Y p.1 p.2) * (resRealize α (Wτ τ) p.1 p.2 - Y p.1 p.2) := by
    funext τ; unfold resLoss; rw [frobInner_eq_sum]; rfl
  rw [heq_fn]
  refine hsum.congr_deriv ?_
  have hinner : (1 / 2 : ℝ) * ∑ p : Fin d × Fin d,
      (resDRealize α W δW p.1 p.2 * (resRealize α W p.1 p.2 - Y p.1 p.2) +
        (resRealize α W p.1 p.2 - Y p.1 p.2) * resDRealize α W δW p.1 p.2) =
      frobInner (resRealize α W - Y) (resDRealize α W δW) := by
    rw [frobInner_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.sub_apply]; ring
  rw [hinner, resRealize_adjoint α W δW (resRealize α W - Y)]
  calc ∑ k : Fin L, frobInner (resGrad α Y W k) (δW k)
      = frobInner (resGrad α Y W k₀) (Matrix.single a₀ b₀ (1 : ℝ)) := by
          rw [Finset.sum_eq_single k₀]
          · simp [δW]
          · intro k _ hk; simp [δW, hk, frobInner_eq_sum]
          · intro h; exact (h (Finset.mem_univ k₀)).elim
    _ = resGrad α Y W k₀ a₀ b₀ := by
          rw [frobInner_eq_sum]
          rw [Finset.sum_eq_single (a₀, b₀)]
          · simp [Matrix.single]
          · intro p _ hp
            have : ¬ (a₀ = p.1 ∧ b₀ = p.2) := fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)
            simp [Matrix.single, this]
          · intro h; exact (h (Finset.mem_univ (a₀, b₀))).elim

/-- One discrete full-batch gradient descent step for the linear ResNet. -/
def resGDStep {L d : ℕ} (α η : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) : Fin L → Matrix (Fin d) (Fin d) ℝ :=
  fun k => W k - η • resGrad α Y W k

/-- Full-batch gradient descent trajectory starting from zero residual weights `W⁽⁰⁾ = 0`. -/
def resGDTraj {L d : ℕ} (α η : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) (t : ℕ) :
    Fin L → Matrix (Fin d) (Fin d) ℝ :=
  (resGDStep α η Y)^[t] 0

/-- **A36 Theorem 3a (Exact Branch-Scale Trajectory Invariance)**:
Under normalized learning rate `η = s / (L * α²)`, the shifted layer matrices `A_k⁽ᵗ⁾ = I + α W_k⁽ᵗ⁾`
are identically invariant across ALL nonzero branch scales `α₁, α₂ ≠ 0`! -/
theorem resGD_scaling_invariance {L d : ℕ} (hL : 0 < L)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (s : ℝ) (Y : Matrix (Fin d) (Fin d) ℝ) :
    ∀ t : ℕ,
      resWeights α₁ (resGDTraj (L := L) α₁ (s / ((L : ℝ) * α₁ ^ 2)) Y t) =
      resWeights α₂ (resGDTraj (L := L) α₂ (s / ((L : ℝ) * α₂ ^ 2)) Y t)
  | 0 => by simp [resGDTraj, resWeights_zero]
  | t + 1 => by
      have ih := resGD_scaling_invariance hL hα₁ hα₂ s Y t
      have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      have hstep : ∀ {α : ℝ} (hα : α ≠ 0) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) (k : Fin L),
          resWeights α (resGDStep α (s / ((L : ℝ) * α ^ 2)) Y W) k =
            resWeights α W k - (s / (L : ℝ)) •
              deepHorizStep (resWeights α W) (deepRealize (resWeights α W) - Y) k := by
        intro α hα W k
        simp only [resWeights, resGDStep, resGrad, resHorizStep, resRealize]
        rw [smul_sub, smul_smul, smul_smul]
        have hc : α * (s / ((L : ℝ) * α ^ 2)) * α = s / (L : ℝ) := by
          field_simp [hLne, hα]
        rw [hc, add_sub_assoc]
      have htraj : ∀ (α η : ℝ), resGDTraj (L := L) α η Y (t + 1) =
          resGDStep α η Y (resGDTraj α η Y t) := fun α η => by
        simp [resGDTraj, Function.iterate_succ_apply']
      funext k
      rw [htraj, htraj, hstep hα₁, hstep hα₂, ih]

set_option maxHeartbeats 800000 in
/-- **A36 Theorem 3b (End-to-End Finite-Step GD Convergence & Uniform-in-Depth Conditioning)**:
For ALL depths `L ≥ 1`, ALL widths `d : ℕ`, ALL branch scales `α > 0`, ALL (possibly non-normal,
non-commuting!) targets `Y` with `SpecLe (Y - 1) δ` (`0 ≤ δ ≤ 1/40`), and ALL normalized step sizes
`0 < s ≤ 1/2` with `η = s / (L * α²)`, full-batch GD from `W⁽⁰⁾ = 0` achieves for EVERY step `t : ℕ`:
1. Depth-independent linear convergence in `SpecLe` and `frobNorm` at rate `(1 - s / 2)^t`;
2. Exact parameter-norm scaling `SpecLe (W_k⁽ᵗ⁾) (1 / (16 * L * α))`;
3. Uniform-in-depth forward signal conditioning `(14/15) ‖v‖₂ ≤ ‖P_ℓ v‖₂ ≤ (16/15) ‖v‖₂`;
4. Uniform-in-depth backward Jacobian conditioning `(14/15) ‖g‖₂ ≤ ‖S_ℓᵀ g‖₂ ≤ (16/15) ‖g‖₂`;
5. Uniform-in-depth layer-gradient norm balance `‖G_{k₁}‖_F² ≤ (8/7)⁴ ‖G_{k₂}‖_F²`. -/
theorem resGD_uniform_depth_convergence_and_conditioning {L d : ℕ} (hL : 0 < L)
    {α δ s : ℝ} (hα : 0 < α) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hs0 : 0 < s) (hs : s ≤ 1 / 2)
    (Y : Matrix (Fin d) (Fin d) ℝ) (hY : SpecLe (Y - 1) δ) :
    let η := s / ((L : ℝ) * α ^ 2)
    let W := resGDTraj (L := L) α η Y
    ∀ t : ℕ,
      SpecLe (resRealize α (W t) - Y) ((1 - s / 2) ^ t * δ) ∧
      frobNorm (resRealize α (W t) - Y) ≤ (1 - s / 2) ^ t * frobNorm (1 - Y) ∧
      (∀ k : Fin L, SpecLe (W t k) (1 / (16 * (L : ℝ) * α))) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : Fin d → ℝ),
        (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤
          Real.sqrt (dotProduct ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
            ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)) ∧
        Real.sqrt (dotProduct ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
            ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)) ≤
          (16 / 15 : ℝ) * Real.sqrt (dotProduct v v)) ∧
      (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (g : Fin d → ℝ),
        (14 / 15 : ℝ) * Real.sqrt (dotProduct g g) ≤
          Real.sqrt (dotProduct ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)
            ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)) ∧
        Real.sqrt (dotProduct ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)
            ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)) ≤
          (16 / 15 : ℝ) * Real.sqrt (dotProduct g g)) ∧
      (∀ k₁ k₂ : Fin L,
        frobInner (resGrad α Y (W t) k₁) (resGrad α Y (W t) k₁) ≤
          (8 / 7 : ℝ) ^ 4 * frobInner (resGrad α Y (W t) k₂) (resGrad α Y (W t) k₂)) := by
  intro η W
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  set r : ℝ := 1 / 16
  set ε : ℝ := 1 / 15
  set ρ : ℝ := 1 - s / 2
  have hρ0 : 0 < ρ := by dsimp only [ρ]; linarith
  have hρ1 : ρ ≤ 1 := by dsimp only [ρ]; linarith
  have hexp_r : (1 + r / (L : ℝ)) ^ L ≤ 1 + ε := by
    have h1 : 1 + r / (L : ℝ) ≤ Real.exp (r / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (r / (L : ℝ))]
    calc (1 + r / (L : ℝ)) ^ L ≤ (Real.exp (r / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp ((L : ℝ) * (r / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp r := by congr 1; field_simp [hLne]
      _ ≤ 1 + r + r ^ 2 := exp_le_one_add_add_sq (by norm_num [r]) (by norm_num [r])
      _ ≤ 1 + ε := by norm_num [r, ε]
  have hpow_le : ∀ i : ℕ, i ≤ L → (1 + r / (L : ℝ)) ^ i ≤ 1 + ε := fun i hi =>
    le_trans (pow_le_pow_right₀ (by linarith [div_nonneg (by norm_num [r] : 0 ≤ r) hLpos.le]) hi) hexp_r
  -- Core induction carrying the sharp telescoping weight bound `(1 - ρ^t) * r / L`.
  have hind : ∀ t : ℕ,
      SpecLe (resRealize α (W t) - Y) (ρ ^ t * δ) ∧
      frobNorm (resRealize α (W t) - Y) ≤ ρ ^ t * frobNorm (1 - Y) ∧
      (∀ k : Fin L, SpecLe (α • W t k) ((1 - ρ ^ t) * r / (L : ℝ))) := by
    intro t
    induction t with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · have h0 : resRealize α (W 0) - Y = -(Y - 1) := by
            simp [W, resGDTraj, resRealize_zero_eq_one, neg_sub]
          rw [h0, pow_zero, one_mul]
          exact specLe_neg hY
        · simp [W, resGDTraj, resRealize_zero_eq_one]
        · intro k; simp [W, resGDTraj, specLe_zero]
    | succ t ih =>
        rcases ih with ⟨hEs, hEf, hWb⟩
        set A : Fin L → Matrix (Fin d) (Fin d) ℝ := resWeights α (W t)
        set E : Matrix (Fin d) (Fin d) ℝ := resRealize α (W t) - Y
        have hB : ∀ k : Fin L, SpecLe (α • W t k) (r / (L : ℝ)) := fun k =>
          specLe_mono (hWb k) (by
            have h1 : 1 - ρ ^ t ≤ 1 := by linarith [pow_nonneg hρ0.le t]
            exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ r by norm_num [r]] : (1 - ρ ^ t) * r ≤ r) hLpos.le)
        have hAs : ∀ k : Fin L, SpecLe (A k) (1 + r / (L : ℝ)) := fun k =>
          specLe_add specLe_one (hB k)
        have hpsub : ∀ (i : ℕ) (hi : i ≤ L),
            SpecLe (prefixProd (L := L) (dims := fun _ => d) A i hi - 1) ε := fun i hi =>
          specLe_mono ((prod_sub_one_specLe (fun k => α • W t k) (by positivity) hB).1 i hi)
            (by linarith [hpow_le i hi])
        have hssub : ∀ (i : ℕ) (hi : i ≤ L),
            SpecLe (suffixProd (L := L) (dims := fun _ => d) A i hi - 1) ε := fun i hi =>
          specLe_mono ((prod_sub_one_specLe (fun k => α • W t k) (by positivity) hB).2 i hi)
            (by have := hpow_le (L - i) (Nat.sub_le L i); linarith)
        have hP : ∀ (i : ℕ) (hi : i ≤ L),
            SpecLe (prefixProd (L := L) (dims := fun _ => d) A i hi) (1 + ε) := fun i hi => by
          have := specLe_add specLe_one (hpsub i hi)
          simpa using this
        have hS : ∀ (i : ℕ) (hi : i ≤ L),
            SpecLe (suffixProd (L := L) (dims := fun _ => d) A i hi) (1 + ε) := fun i hi => by
          have := specLe_add specLe_one (hssub i hi)
          simpa using this
        let Δ : Fin L → Matrix (Fin d) (Fin d) ℝ :=
          fun k => -(s / (L : ℝ)) • deepHorizStep (L := L) (dims := fun _ => d) A E k
        have hWnext : ∀ k : Fin L, α • W (t + 1) k = α • W t k + Δ k := fun k => by
          have hiter : W (t + 1) = resGDStep α η Y (W t) := by
            simp [W, resGDTraj, Function.iterate_succ_apply']
          rw [hiter]
          simp only [resGDStep, resGrad, resHorizStep, Δ, smul_sub, smul_smul, neg_smul,
            ← sub_eq_add_neg]
          have hc : α * (η * α) = s / (L : ℝ) := by
            simp only [η]; field_simp [hLne, hα.ne']
          rw [hc]
        have hAnext : resWeights α (W (t + 1)) = fun k => A k + Δ k := by
          funext k; simp only [resWeights, A, hWnext k, add_assoc]
        have hΔs_e : ∀ k : Fin L,
            SpecLe (Δ k) ((s / (L : ℝ)) * (1 + ε) ^ 2 * (ρ ^ t * δ)) := fun k => by
          have hst : SpecLe ((suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ)
              (1 + ε) := specLe_transpose (hS (k.val + 1) k.isLt)
          have hpt : SpecLe ((prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ)
              (1 + ε) := specLe_transpose (hP k.val (Nat.le_of_lt k.isLt))
          have hmul := specLe_mul (specLe_mul hst hEs) hpt
          have hsm := specLe_smul (-(s / (L : ℝ))) hmul
          rw [abs_neg, abs_of_pos (div_pos hs0 hLpos)] at hsm
          exact specLe_mono hsm (by ring_nf; linarith)
        set b : ℝ := (s / (L : ℝ)) * (1 + ε) ^ 2 * δ
        have hb0 : 0 ≤ b := by positivity
        have hΔs : ∀ k : Fin L, SpecLe (Δ k) b := fun k =>
          specLe_mono (hΔs_e k) (by
            have hpt1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ0.le hρ1
            simp only [b]
            have hc : 0 ≤ (s / (L : ℝ)) * (1 + ε) ^ 2 * δ := by positivity
            nlinarith)
        have hΔf : ∀ k : Fin L,
            frobNorm (Δ k) ≤ (s / (L : ℝ)) * (1 + ε) ^ 2 * frobNorm E := fun k => by
          have hst := specLe_transpose (hS (k.val + 1) k.isLt)
          have hpt := specLe_transpose (hP k.val (Nat.le_of_lt k.isLt))
          simp only [Δ, deepHorizStep, frobNorm_smul, abs_neg, abs_of_pos (div_pos hs0 hLpos)]
          have h1 := frobNorm_mul_right_le
            ((suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E) hpt
          have h2 := frobNorm_mul_left_le hst E
          have h3 : frobNorm ((suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E *
              (prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ) ≤
              (1 + ε) ^ 2 * frobNorm E := by
            calc _ ≤ (1 + ε) * frobNorm ((suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E) := h1
              _ ≤ (1 + ε) * ((1 + ε) * frobNorm E) := mul_le_mul_of_nonneg_left h2 (by norm_num [ε])
              _ = (1 + ε) ^ 2 * frobNorm E := by ring
          exact mul_le_mul_of_nonneg_left h3 (div_pos hs0 hLpos).le |>.trans_eq (by ring)
        -- Exact 3-term decomposition: E_{t+1} = (1 - s) E + T1 + T2
        let T1 : Matrix (Fin d) (Fin d) ℝ :=
          (s / (L : ℝ)) • ∑ k : Fin L,
            (E - suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt *
              (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E *
              (prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
              prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))
        let T2 : Matrix (Fin d) (Fin d) ℝ :=
          prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) L le_rfl -
            prefixProd (L := L) (dims := fun _ => d) A L le_rfl - partialLinear A Δ L le_rfl
        have hdecomp : resRealize α (W (t + 1)) - Y = (1 - s) • E + T1 + T2 := by
          have hR_to_P : ∀ (M : Fin L → Matrix (Fin d) (Fin d) ℝ),
              deepRealize (L := L) (dims := fun _ => d) M =
                prefixProd (L := L) (dims := fun _ => d) M L le_rfl := fun M =>
            (prefixProd_last (L := L) (dims := fun _ => d) M).symm
          have hRnext : resRealize α (W (t + 1)) =
              prefixProd (L := L) (dims := fun _ => d) (fun k => A k + Δ k) L le_rfl := by
            unfold resRealize; rw [hAnext, hR_to_P]
          have hRcurr : resRealize α (W t) =
              prefixProd (L := L) (dims := fun _ => d) A L le_rfl := by
            unfold resRealize; rw [hR_to_P]
          have hsumE : (s / (L : ℝ)) • ∑ _k : Fin L, E = s • E := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul]
            congr 1; field_simp [hLne]
          have hlin : partialLinear A Δ L le_rfl =
              -((s / (L : ℝ)) • ∑ k : Fin L,
                suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt *
                  (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E *
                  (prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
                  prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)) := by
            rw [partialLinear_top_eq_deepDRealize, deepDRealize]
            simp only [Δ, deepHorizStep, neg_smul, Matrix.neg_mul, Matrix.mul_neg,
              Matrix.smul_mul, Matrix.mul_smul, Finset.sum_neg_distrib, ← Finset.smul_sum,
              Matrix.mul_assoc]
          have hT1_eq : T1 = s • E + partialLinear A Δ L le_rfl := by
            rw [hlin, ← sub_eq_add_neg]
            simp only [T1, Finset.sum_sub_distrib, smul_sub, hsumE, Matrix.mul_assoc]
          rw [hRnext, hT1_eq]; simp only [T2, E, ← hRcurr]
          rw [sub_smul, one_smul]; abel
        -- Shared numerical bounds on `T1` and `T2` coefficients
        have hSS_sub : ∀ k : Fin L,
            SpecLe (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt *
              (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ - 1)
              (ε * (2 + ε)) := fun k => by
          set Sk := suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt
          have hrew : Sk * Skᵀ - 1 = (Sk - 1) * Skᵀ + (Skᵀ - 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]; abel
          rw [hrew]
          have h1 := specLe_mul (hssub (k.val + 1) k.isLt) (specLe_transpose (hS (k.val + 1) k.isLt))
          have h2 : SpecLe (Skᵀ - 1) ε := by
            have := specLe_transpose (hssub (k.val + 1) k.isLt)
            simpa only [Matrix.transpose_sub, Matrix.transpose_one] using this
          exact specLe_mono (specLe_add h1 h2) (by ring_nf; linarith)
        have hPP_sub : ∀ k : Fin L,
            SpecLe ((prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
              prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt) - 1)
              (ε * (2 + ε)) := fun k => by
          set Pk := prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
          have hrew : Pkᵀ * Pk - 1 = (Pkᵀ - 1) * Pk + (Pk - 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]; abel
          rw [hrew]
          have hpt : SpecLe (Pkᵀ - 1) ε := by
            have := specLe_transpose (hpsub k.val (Nat.le_of_lt k.isLt))
            simpa only [Matrix.transpose_sub, Matrix.transpose_one] using this
          have h1 := specLe_mul hpt (hP k.val (Nat.le_of_lt k.isLt))
          exact specLe_mono (specLe_add h1 (hpsub k.val (Nat.le_of_lt k.isLt))) (by ring_nf; linarith)
        have hPP_spec : ∀ k : Fin L,
            SpecLe ((prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
              prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))
              ((1 + ε) ^ 2) := fun k => by
          simpa [sq] using specLe_mul (specLe_transpose (hP k.val (Nat.le_of_lt k.isLt)))
            (hP k.val (Nat.le_of_lt k.isLt))
        have hT1_coeff : ε * (2 + ε) * (1 + ε) ^ 2 + ε * (2 + ε) ≤ 1 / 3 := by
          norm_num [ε]
        have hab_L : (1 + r / (L : ℝ) + b) ^ L ≤ 11 / 10 := by
          have hb_le : b ≤ (1 / 64 : ℝ) / (L : ℝ) := by
            have hc : s * (1 + ε) ^ 2 * δ ≤ 1 / 64 := by
              have h1 : (1 + ε) ^ 2 = 256 / 225 := by norm_num [ε]
              rw [h1]; nlinarith
            simp only [b]
            calc (s / (L : ℝ)) * (1 + ε) ^ 2 * δ = (s * (1 + ε) ^ 2 * δ) / (L : ℝ) := by ring
              _ ≤ (1 / 64 : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right hc hLpos.le
          have hstep : 1 + r / (L : ℝ) + b ≤ Real.exp ((5 / 64 : ℝ) / (L : ℝ)) := by
            calc 1 + r / (L : ℝ) + b ≤ 1 + (5 / 64 : ℝ) / (L : ℝ) := by
                  simp only [r] at *; linarith [show (1 / 16 : ℝ) / (L : ℝ) + (1 / 64 : ℝ) / (L : ℝ) =
                    (5 / 64 : ℝ) / (L : ℝ) by ring]
              _ ≤ Real.exp ((5 / 64 : ℝ) / (L : ℝ)) := by
                    linarith [Real.add_one_le_exp ((5 / 64 : ℝ) / (L : ℝ))]
          calc (1 + r / (L : ℝ) + b) ^ L ≤ (Real.exp ((5 / 64 : ℝ) / (L : ℝ))) ^ L :=
                pow_le_pow_left₀ (by positivity) hstep L
            _ = Real.exp ((L : ℝ) * ((5 / 64 : ℝ) / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
            _ = Real.exp (5 / 64) := by congr 1; field_simp [hLne]
            _ ≤ 1 + 5 / 64 + (5 / 64) ^ 2 := exp_le_one_add_add_sq (by norm_num) (by norm_num)
            _ ≤ 11 / 10 := by norm_num
        have hT2_coeff : (1 / 2 : ℝ) * (11 / 10) * (s * (1 + ε) ^ 2 * δ) * (1 + ε) ^ 2 ≤ 1 / 100 := by
          have h1 : (1 + ε) ^ 2 = 256 / 225 := by norm_num [ε]
          rw [h1]; nlinarith
        refine ⟨?_, ?_, ?_⟩
        · -- SpecLe contraction
          rw [hdecomp]
          have h1 : SpecLe ((1 - s) • E) ((1 - s) * (ρ ^ t * δ)) := by
            have hm := specLe_smul (1 - s) hEs
            rwa [abs_of_nonneg (by linarith)] at hm
          have hT1 : SpecLe T1 (s * (1 / 3) * (ρ ^ t * δ)) := by
            have hterm : ∀ k : Fin L,
                SpecLe (E - suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt *
                  (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E *
                  (prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
                  prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))
                  ((1 / 3 : ℝ) * (ρ ^ t * δ)) := fun k => by
              set Sk := suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt
              set Pk := prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
              have hrew : E - Sk * Skᵀ * E * Pkᵀ * Pk =
                  -((Sk * Skᵀ - 1) * E * (Pkᵀ * Pk) + E * (Pkᵀ * Pk - 1)) := by
                simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
                  Matrix.mul_assoc]
                abel
              rw [hrew]
              have ha := specLe_mul (specLe_mul (hSS_sub k) hEs) (hPP_spec k)
              have hb := specLe_mul hEs (hPP_sub k)
              exact specLe_mono (specLe_neg (specLe_add ha hb))
                (by have he_nn : 0 ≤ ρ ^ t * δ := mul_nonneg (pow_nonneg hρ0.le t) hδ0; nlinarith)
            have hs_sum := specLe_smul (s / (L : ℝ)) (specLe_sum Finset.univ _ _ fun k _ => hterm k)
            rw [abs_of_pos (div_pos hs0 hLpos), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul] at hs_sum
            exact specLe_mono hs_sum (by field_simp [hLne]; linarith)
          have hT2 : SpecLe T2 (s * (1 / 100) * (ρ ^ t * δ)) := by
            set b₁ : ℝ := (s / (L : ℝ)) * (1 + ε) ^ 2 * (ρ ^ t * δ)
            have hb₁0 : 0 ≤ b₁ := by positivity
            have hb₁_le : b₁ ≤ b := by
              have hpt1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ0.le hρ1
              simp only [b₁, b]
              have hc : 0 ≤ (s / (L : ℝ)) * (1 + ε) ^ 2 * δ := by positivity
              nlinarith
            have hr0 : 0 ≤ r := by norm_num [r]
            have ha1 : 1 ≤ 1 + r / (L : ℝ) := by linarith [div_nonneg hr0 hLpos.le]
            have hraw1 := (prefixProd_taylor_spec_le A Δ ha1 hb₁0 hAs hΔs_e L le_rfl).2
            have hab₁_L : (1 + r / (L : ℝ) + b₁) ^ L ≤ 11 / 10 :=
              le_trans (pow_le_pow_left₀ (by linarith [div_nonneg hr0 hLpos.le]) (by linarith) L) hab_L
            exact specLe_mono hraw1 (by
              have hcancel : (L : ℝ) ^ 2 / 2 * (1 + r / (L : ℝ) + b₁) ^ L * b₁ * b₁ =
                  ((1 / 2 : ℝ) * (1 + r / (L : ℝ) + b₁) ^ L * (s * (1 + ε) ^ 2 * (ρ ^ t * δ)) *
                    (1 + ε) ^ 2) * (s * (ρ ^ t * δ)) := by
                simp only [b₁]; field_simp [hLne]
              rw [hcancel]
              have hpt1 : ρ ^ t ≤ 1 := pow_le_one₀ hρ0.le hρ1
              have hB : s * (1 + ε) ^ 2 * (ρ ^ t * δ) ≤ s * (1 + ε) ^ 2 * δ :=
                mul_le_mul_of_nonneg_left
                  (mul_le_of_le_one_left hδ0 hpt1) (by positivity)
              have hfac : (1 / 2 : ℝ) * (1 + r / (L : ℝ) + b₁) ^ L * (s * (1 + ε) ^ 2 * (ρ ^ t * δ)) *
                  (1 + ε) ^ 2 ≤ 1 / 100 := by
                calc (1 / 2 : ℝ) * (1 + r / (L : ℝ) + b₁) ^ L * (s * (1 + ε) ^ 2 * (ρ ^ t * δ)) * (1 + ε) ^ 2
                    ≤ (1 / 2 : ℝ) * (11 / 10) * (s * (1 + ε) ^ 2 * δ) * (1 + ε) ^ 2 := by
                      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                      exact mul_le_mul (mul_le_mul_of_nonneg_left hab₁_L (by norm_num))
                        hB (by positivity) (by norm_num)
                  _ ≤ 1 / 100 := hT2_coeff
              exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans_eq (by ring))
          refine specLe_mono (specLe_add (specLe_add h1 hT1) hT2) ?_
          have hse : 0 ≤ s * (ρ ^ t * δ) := by positivity
          rw [pow_succ]; dsimp only [ρ]
          linarith only [hse]
        · -- Frobenius norm contraction
          rw [hdecomp]
          have h1 : frobNorm ((1 - s) • E) = (1 - s) * frobNorm E := by
            rw [frobNorm_smul, abs_of_nonneg (by linarith)]
          have hT1 : frobNorm T1 ≤ s * (1 / 3) * frobNorm E := by
            let t1Term : Fin L → Matrix (Fin d) (Fin d) ℝ := fun k =>
              E - suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt *
                (suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt)ᵀ * E *
                (prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt))ᵀ *
                prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
            have hterm : ∀ k : Fin L, frobNorm (t1Term k) ≤ (1 / 3 : ℝ) * frobNorm E := fun k => by
              set Sk := suffixProd (L := L) (dims := fun _ => d) A (k.val + 1) k.isLt
              set Pk := prefixProd (L := L) (dims := fun _ => d) A k.val (Nat.le_of_lt k.isLt)
              have hrew : t1Term k =
                  -((Sk * Skᵀ - 1) * E * (Pkᵀ * Pk) + E * (Pkᵀ * Pk - 1)) := by
                simp only [t1Term, Sk, Pk, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
                  Matrix.mul_one, Matrix.mul_assoc]
                abel
              rw [hrew, frobNorm_neg]
              have ha := le_trans (frobNorm_mul_right_le _ (hPP_spec k))
                (mul_le_mul_of_nonneg_left (frobNorm_mul_left_le (hSS_sub k) E) (sq_nonneg _))
              have hb := frobNorm_mul_right_le E (hPP_sub k)
              have htri := le_trans (frobNorm_add_le _ _) (add_le_add ha hb)
              calc frobNorm ((Sk * Skᵀ - 1) * E * (Pkᵀ * Pk) + E * (Pkᵀ * Pk - 1))
                  ≤ (ε * (2 + ε) * (1 + ε) ^ 2 + ε * (2 + ε)) * frobNorm E := by
                      exact htri.trans_eq (by ring)
                _ ≤ (1 / 3 : ℝ) * frobNorm E :=
                      mul_le_mul_of_nonneg_right hT1_coeff (frobNorm_nonneg E)
            calc frobNorm T1
                = (s / (L : ℝ)) * frobNorm (∑ k : Fin L, t1Term k) := by
                    change frobNorm ((s / (L : ℝ)) • ∑ k : Fin L, t1Term k) = _
                    rw [frobNorm_smul, abs_of_pos (div_pos hs0 hLpos)]
              _ ≤ (s / (L : ℝ)) * ∑ k : Fin L, frobNorm (t1Term k) :=
                    mul_le_mul_of_nonneg_left (frobNorm_sum_le Finset.univ t1Term)
                      (div_pos hs0 hLpos).le
              _ ≤ (s / (L : ℝ)) * ∑ _k : Fin L, ((1 / 3 : ℝ) * frobNorm E) :=
                    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm k)
                      (div_pos hs0 hLpos).le
              _ = s * (1 / 3) * frobNorm E := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp [hLne]
          have hT2 : frobNorm T2 ≤ s * (1 / 100) * frobNorm E := by
            have hr0 : 0 ≤ r := by norm_num [r]
            have ha1 : 1 ≤ 1 + r / (L : ℝ) := by linarith [div_nonneg hr0 hLpos.le]
            have hf0 : 0 ≤ (s / (L : ℝ)) * (1 + ε) ^ 2 * frobNorm E :=
              mul_nonneg (mul_nonneg (div_pos hs0 hLpos).le (sq_nonneg _)) (frobNorm_nonneg E)
            have hraw := (prefixProd_taylor_frob_le A Δ ha1 hb0 hf0 hAs hΔs hΔf L le_rfl).2
            have hcancel : (L : ℝ) ^ 2 / 2 * (1 + r / (L : ℝ) + b) ^ L * b *
                ((s / (L : ℝ)) * (1 + ε) ^ 2 * frobNorm E) =
                ((1 / 2 : ℝ) * (1 + r / (L : ℝ) + b) ^ L * (s * (1 + ε) ^ 2 * δ) *
                  (1 + ε) ^ 2) * s * frobNorm E := by
              simp only [b]; field_simp [hLne]
            rw [hcancel] at hraw
            have hfac : (1 / 2 : ℝ) * (1 + r / (L : ℝ) + b) ^ L * (s * (1 + ε) ^ 2 * δ) *
                (1 + ε) ^ 2 ≤ 1 / 100 := by
              have hsd_nn : 0 ≤ s * (1 + ε) ^ 2 * δ :=
                mul_nonneg (mul_nonneg hs0.le (sq_nonneg _)) hδ0
              have hstep1 : (1 / 2 : ℝ) * (1 + r / (L : ℝ) + b) ^ L ≤ (1 / 2 : ℝ) * (11 / 10) :=
                mul_le_mul_of_nonneg_left hab_L (by norm_num)
              have hstep2 : (1 / 2 : ℝ) * (1 + r / (L : ℝ) + b) ^ L * (s * (1 + ε) ^ 2 * δ) ≤
                  (1 / 2 : ℝ) * (11 / 10) * (s * (1 + ε) ^ 2 * δ) :=
                mul_le_mul_of_nonneg_right hstep1 hsd_nn
              have hstep3 := mul_le_mul_of_nonneg_right hstep2 (sq_nonneg (1 + ε))
              exact hstep3.trans hT2_coeff
            have hmul := mul_le_mul_of_nonneg_right hfac
              (mul_nonneg hs0.le (frobNorm_nonneg E))
            calc frobNorm T2
                ≤ ((1 / 2 : ℝ) * (1 + r / (L : ℝ) + b) ^ L * (s * (1 + ε) ^ 2 * δ) *
                    (1 + ε) ^ 2) * (s * frobNorm E) := by
                      rw [← mul_assoc]; exact hraw
              _ ≤ (1 / 100 : ℝ) * (s * frobNorm E) := hmul
              _ = s * (1 / 100) * frobNorm E := by ring
          have htri : frobNorm ((1 - s) • E + T1 + T2) ≤
              (1 - s) * frobNorm E + s * (1 / 3) * frobNorm E + s * (1 / 100) * frobNorm E :=
            calc frobNorm ((1 - s) • E + T1 + T2)
                ≤ frobNorm ((1 - s) • E + T1) + frobNorm T2 := frobNorm_add_le _ _
              _ ≤ (frobNorm ((1 - s) • E) + frobNorm T1) + frobNorm T2 :=
                    add_le_add (frobNorm_add_le _ _) le_rfl
              _ ≤ (1 - s) * frobNorm E + s * (1 / 3) * frobNorm E + s * (1 / 100) * frobNorm E := by
                    rw [h1]; linarith only [hT1, hT2]
          have hse : 0 ≤ s * frobNorm E := mul_nonneg hs0.le (frobNorm_nonneg E)
          have hcomb : (1 - s) * frobNorm E + s * (1 / 3) * frobNorm E + s * (1 / 100) * frobNorm E ≤
              ρ * frobNorm E := by dsimp only [ρ]; linarith only [hse]
          calc frobNorm ((1 - s) • E + T1 + T2)
              ≤ ρ * frobNorm E := htri.trans hcomb
            _ ≤ ρ * (ρ ^ t * frobNorm (1 - Y)) := mul_le_mul_of_nonneg_left hEf hρ0.le
            _ = ρ ^ (t + 1) * frobNorm (1 - Y) := by rw [pow_succ]; ring
        · -- Telescoping residual weight bound
          intro k
          rw [hWnext k]
          refine specLe_mono (specLe_add (hWb k) (hΔs_e k)) ?_
          have hkey : 2 * (1 + ε) ^ 2 * δ ≤ r := by
            have h1 : (1 + ε) ^ 2 = 256 / 225 := by norm_num [ε]
            rw [h1]; norm_num [r]; linarith
          have hterm : (s / (L : ℝ)) * (1 + ε) ^ 2 * (ρ ^ t * δ) ≤
              (s / 2) * ρ ^ t * r / (L : ℝ) := by
            have hpt : 0 ≤ s * ρ ^ t := mul_nonneg hs0.le (pow_nonneg hρ0.le t)
            calc (s / (L : ℝ)) * (1 + ε) ^ 2 * (ρ ^ t * δ)
                = (s * ρ ^ t / 2) * (2 * (1 + ε) ^ 2 * δ) / (L : ℝ) := by ring
              _ ≤ (s * ρ ^ t / 2) * r / (L : ℝ) :=
                  div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hkey (by linarith)) hLpos.le
              _ = (s / 2) * ρ ^ t * r / (L : ℝ) := by ring
          calc (1 - ρ ^ t) * r / (L : ℝ) + (s / (L : ℝ)) * (1 + ε) ^ 2 * (ρ ^ t * δ)
              ≤ (1 - ρ ^ t) * r / (L : ℝ) + (s / 2) * ρ ^ t * r / (L : ℝ) := by linarith
            _ = (1 - ρ ^ (t + 1)) * r / (L : ℝ) := by rw [pow_succ]; simp only [ρ]; ring
  -- Extract all 6 conclusions from `hind t`
  intro t
  rcases hind t with ⟨hEs, hEf, hWb⟩
  have hB : ∀ k : Fin L, SpecLe (α • W t k) (r / (L : ℝ)) := fun k =>
    specLe_mono (hWb k) (by
      have h1 : 1 - ρ ^ t ≤ 1 := by linarith [pow_nonneg hρ0.le t]
      exact div_le_div_of_nonneg_right (by nlinarith [show 0 ≤ r by norm_num [r]] : (1 - ρ ^ t) * r ≤ r) hLpos.le)
  have hWk : ∀ k : Fin L, SpecLe (W t k) (1 / (16 * (L : ℝ) * α)) := fun k => by
    have hsm := specLe_smul α⁻¹ (hB k)
    rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul, abs_of_pos (inv_pos.mpr hα)] at hsm
    exact specLe_mono hsm (by simp only [r]; field_simp [hLne, hα.ne']; rfl)
  have hfwd : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤
        Real.sqrt (dotProduct ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
          ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)) ∧
      Real.sqrt (dotProduct ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)
          ((prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ).mulVec v)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) := fun ℓ hℓ v => by
    have hsub := specLe_mono
      ((prod_sub_one_specLe (fun k => α • W t k) (by dsimp only [r]; positivity) hB).1 ℓ hℓ)
      (sub_le_iff_le_add.mpr ((hpow_le ℓ hℓ).trans_eq (add_comm 1 ε)))
    have h2 := specLe_two_sided_of_sub_one hsub v
    have he1 : 1 - ε = 14 / 15 := by norm_num [ε]
    have he2 : 1 + ε = 16 / 15 := by norm_num [ε]
    rwa [he1, he2] at h2
  have hbwd : ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (g : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct g g) ≤
        Real.sqrt (dotProduct ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)
          ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)) ∧
      Real.sqrt (dotProduct ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)
          ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ.mulVec g)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct g g) := fun ℓ hℓ g => by
    have hsub := specLe_transpose (specLe_mono
      ((prod_sub_one_specLe (fun k => α • W t k) (by dsimp only [r]; positivity) hB).2 ℓ hℓ)
      (sub_le_iff_le_add.mpr ((hpow_le (L - ℓ) (Nat.sub_le L ℓ)).trans_eq (add_comm 1 ε))))
    have hsub' : SpecLe ((suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) ℓ hℓ)ᵀ - 1) ε := by
      simpa only [Matrix.transpose_sub, Matrix.transpose_one] using hsub
    have h2 := specLe_two_sided_of_sub_one hsub' g
    have he1 : 1 - ε = 14 / 15 := by norm_num [ε]
    have he2 : 1 + ε = 16 / 15 := by norm_num [ε]
    rwa [he1, he2] at h2
  have hgrad_bal : ∀ k₁ k₂ : Fin L,
      frobInner (resGrad α Y (W t) k₁) (resGrad α Y (W t) k₁) ≤
        (8 / 7 : ℝ) ^ 4 * frobInner (resGrad α Y (W t) k₂) (resGrad α Y (W t) k₂) := by
    have hlo_frob : ∀ (M N : Matrix (Fin d) (Fin d) ℝ),
        (∀ v, (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v))) →
        (14 / 15 : ℝ) ^ 2 * frobInner N N ≤ frobInner (M * N) (M * N) := fun M N hM => by
      have hrew : ∀ (X : Matrix (Fin d) (Fin d) ℝ), frobInner X X =
          ∑ j : Fin d, dotProduct (fun i => X i j) (fun i => X i j) := fun X => by
        rw [frobInner_eq_sum, Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => rfl
      rw [hrew, hrew, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hcol : (fun i => (M * N) i j) = M.mulVec (fun i => N i j) := by
        ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol]
      have h := hM (fun i => N i j)
      have hsq : ((14 / 15 : ℝ) * Real.sqrt (dotProduct (fun i => N i j) (fun i => N i j))) ^ 2 ≤
          (Real.sqrt (dotProduct (M.mulVec (fun i => N i j)) (M.mulVec (fun i => N i j)))) ^ 2 := by
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 14 / 15)
          (Real.sqrt_nonneg (dotProduct (fun i => N i j) (fun i => N i j)))]
      rwa [mul_pow, Real.sq_sqrt (dotProduct_self_nonneg _), Real.sq_sqrt (dotProduct_self_nonneg _)] at hsq
    have hlo_frob_r : ∀ (M N : Matrix (Fin d) (Fin d) ℝ),
        (∀ v, (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Nᵀ.mulVec v) (Nᵀ.mulVec v))) →
        (14 / 15 : ℝ) ^ 2 * frobInner M M ≤ frobInner (M * N) (M * N) := fun M N hN => by
      have h := hlo_frob Nᵀ Mᵀ hN
      rw [← Matrix.transpose_mul] at h
      have ht : ∀ X : Matrix (Fin d) (Fin d) ℝ, frobInner Xᵀ Xᵀ = frobInner X X := fun X => by
        have hsq : (frobNorm Xᵀ) ^ 2 = (frobNorm X) ^ 2 := congrArg (fun x => x ^ 2) (frobNorm_transpose X)
        rwa [frobNorm_sq, frobNorm_sq] at hsq
      rwa [ht, ht] at h
    have hgk_bounds : ∀ k : Fin L,
        α ^ 2 * (14 / 15 : ℝ) ^ 4 * frobInner (resRealize α (W t) - Y) (resRealize α (W t) - Y) ≤
          frobInner (resGrad α Y (W t) k) (resGrad α Y (W t) k) ∧
        frobInner (resGrad α Y (W t) k) (resGrad α Y (W t) k) ≤
          α ^ 2 * (16 / 15 : ℝ) ^ 4 * frobInner (resRealize α (W t) - Y) (resRealize α (W t) - Y) := fun k => by
      set E := resRealize α (W t) - Y
      set Sk := suffixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) (k.val + 1) k.isLt
      set Pk := prefixProd (L := L) (dims := fun _ => d) (resWeights α (W t)) k.val (Nat.le_of_lt k.isLt)
      have hsm : frobInner (resGrad α Y (W t) k) (resGrad α Y (W t) k) =
          α ^ 2 * frobInner (Skᵀ * E * Pkᵀ) (Skᵀ * E * Pkᵀ) := by
        have h : (frobNorm (α • (Skᵀ * E * Pkᵀ))) ^ 2 = (|α| * frobNorm (Skᵀ * E * Pkᵀ)) ^ 2 :=
          congrArg (fun x => x ^ 2) (frobNorm_smul α (Skᵀ * E * Pkᵀ))
        rw [frobNorm_sq, mul_pow, frobNorm_sq, sq_abs] at h
        exact h
      rw [hsm]
      constructor
      · have h1 := hlo_frob_r (Skᵀ * E) Pkᵀ (fun v => by
          simpa only [Matrix.transpose_transpose] using (hfwd k.val (Nat.le_of_lt k.isLt) v).1)
        have h2 := hlo_frob Skᵀ E (fun v => (hbwd (k.val + 1) k.isLt v).1)
        have hc : (14 / 15 : ℝ) ^ 4 = (14 / 15) ^ 2 * (14 / 15) ^ 2 := by ring
        rw [hc]; nlinarith [sq_nonneg α]
      · have hPk_up : SpecLe Pkᵀ (16 / 15) := specLe_transpose ((specLe_iff_sqrt Pk (16 / 15)).mpr
          ⟨by norm_num, fun v => (hfwd k.val (Nat.le_of_lt k.isLt) v).2⟩)
        have hSk_up : SpecLe Skᵀ (16 / 15) := (specLe_iff_sqrt Skᵀ (16 / 15)).mpr
          ⟨by norm_num, fun v => (hbwd (k.val + 1) k.isLt v).2⟩
        have h1 : frobInner (Skᵀ * E * Pkᵀ) (Skᵀ * E * Pkᵀ) ≤
            (16 / 15 : ℝ) ^ 2 * frobInner (Skᵀ * E) (Skᵀ * E) := by
          have h1s := frobNorm_mul_right_le (Skᵀ * E) hPk_up
          nlinarith [frobNorm_sq (Skᵀ * E * Pkᵀ), frobNorm_sq (Skᵀ * E),
            frobNorm_nonneg (Skᵀ * E * Pkᵀ), frobNorm_nonneg (Skᵀ * E)]
        have h2 := frobInner_mul_left_le hSk_up E
        have hc : (16 / 15 : ℝ) ^ 4 = (16 / 15) ^ 2 * (16 / 15) ^ 2 := by ring
        rw [hc]; nlinarith [sq_nonneg α]
    intro k₁ k₂
    have h1 := (hgk_bounds k₁).2
    have h2 := (hgk_bounds k₂).1
    have hratio : (16 / 15 : ℝ) ^ 4 = (8 / 7 : ℝ) ^ 4 * (14 / 15 : ℝ) ^ 4 := by norm_num
    nlinarith [frobInner_self_nonneg (resRealize α (W t) - Y), sq_nonneg α]
  exact ⟨hEs, hEf, hWk, hfwd, hbwd, hgrad_bal⟩

/-! ### 4. Nonlinear Residual Stack Conditioning & Unscaled `α = 1` Failure Separation -/

/-- One nonlinear residual layer `h ↦ h + α W (σ ∘ h)`. -/
def nonlinearResLayer {d : ℕ} (α : ℝ) (σ : ℝ → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) : Fin d → ℝ :=
  h + α • W.mulVec (fun j => σ (h j))

/-- Multi-layer nonlinear residual propagation from layer `ℓ₁` to layer `ℓ₁ + n`. -/
def nonlinearResFlow {L d : ℕ} (α : ℝ) (σ : ℝ → ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (ℓ₁ n : ℕ) → ℓ₁ + n ≤ L → (Fin d → ℝ) → (Fin d → ℝ)
  | _, 0, _, x => x
  | ℓ₁, n + 1, h, x =>
      nonlinearResLayer α σ (W ⟨ℓ₁ + n, h⟩)
        (nonlinearResFlow α σ W ℓ₁ n (Nat.le_of_lt h) x)

/-- Exact layer Jacobian matrix `J_k(h) = I + α W_k diag(σ'(h))`. -/
def nonlinearResLayerJac {d : ℕ} (α : ℝ) (σ' : ℝ → ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (h : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + α • (W * Matrix.diagonal (fun j => σ' (h j)))

/-- Exact composed Jacobian `J_{ℓ₁ → ℓ₁ + n}(x)` of a nonlinear residual stack. -/
def nonlinearResJac {L d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    (ℓ₁ n : ℕ) → ℓ₁ + n ≤ L → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ
  | _, 0, _, _ => 1
  | ℓ₁, n + 1, h, x =>
      nonlinearResLayerJac α σ' (W ⟨ℓ₁ + n, h⟩)
        (nonlinearResFlow α σ W ℓ₁ n (Nat.le_of_lt h) x) *
      nonlinearResJac α σ σ' W ℓ₁ n (Nat.le_of_lt h) x

lemma hasFDerivAt_nonlinearResLayer {d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (W : Matrix (Fin d) (Fin d) ℝ) (h : Fin d → ℝ) :
    HasFDerivAt (nonlinearResLayer α σ W)
      ((nonlinearResLayerJac α σ' W h).mulVecLin.toContinuousLinearMap) h := by
  have hcoord : ∀ j : Fin d,
      HasFDerivAt (fun x : Fin d → ℝ => σ (x j))
        ((σ' (h j)) • ContinuousLinearMap.proj (R := ℝ) j) h := fun j =>
    (hσ (h j)).comp_hasFDerivAt h (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt
  have hmv : ∀ i : Fin d,
      HasFDerivAt (fun x : Fin d → ℝ => (nonlinearResLayer α σ W x) i)
        ((ContinuousLinearMap.proj (R := ℝ) i) +
          α • ∑ j : Fin d, (W i j * σ' (h j)) • ContinuousLinearMap.proj (R := ℝ) j) h := fun i => by
    have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d))) fun j _ =>
      (hcoord j).const_mul (W i j)
    have ht := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.add (hsum.const_smul α)
    refine ht.congr_fderiv ?_
    ext v
    simp [smul_eq_mul, mul_assoc]
  have hpi : HasFDerivAt (nonlinearResLayer α σ W)
      (ContinuousLinearMap.pi fun i : Fin d =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) +
          α • ∑ j : Fin d, (W i j * σ' (h j)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) h :=
    hasFDerivAt_pi.mpr hmv
  refine hpi.congr_fderiv ?_
  ext v i
  simp [nonlinearResLayerJac, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Exact Fréchet derivative verification for the composed Jacobian `nonlinearResJac`. -/
theorem hasFDerivAt_nonlinearResFlow {L d : ℕ} (α : ℝ) (σ σ' : ℝ → ℝ)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (W : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    ∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x : Fin d → ℝ),
      HasFDerivAt (nonlinearResFlow α σ W ℓ₁ n h)
        ((nonlinearResJac α σ σ' W ℓ₁ n h x).mulVecLin.toContinuousLinearMap) x := by
  intro ℓ₁ n
  induction n with
  | zero =>
      intro h x
      change HasFDerivAt id ((1 : Matrix (Fin d) (Fin d) ℝ).mulVecLin.toContinuousLinearMap) x
      refine (hasFDerivAt_id x).congr_fderiv ?_
      ext v i; simp [Matrix.one_mulVec]
  | succ n ih =>
      intro h x
      have h0 : ℓ₁ + n ≤ L := Nat.le_of_lt h
      have hcomp := (hasFDerivAt_nonlinearResLayer α σ σ' hσ (W ⟨ℓ₁ + n, h⟩)
        (nonlinearResFlow α σ W ℓ₁ n h0 x)).comp x (ih h0 x)
      refine hcomp.congr_fderiv ?_
      ext v i
      simp [nonlinearResJac, Matrix.mulVec_mulVec]

lemma specLe_diagonal {d : ℕ} (f : Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ j, |f j| ≤ c) :
    SpecLe (Matrix.diagonal f) c := by
  refine ⟨hc, fun v => ?_⟩
  simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hsq : f j ^ 2 ≤ c ^ 2 := by
    have h1 := abs_le.mp (hf j)
    nlinarith
  nlinarith [mul_self_nonneg (v j)]

/-- **A36 Theorem 4a (Nonlinear Residual Stack Uniform Signal & Gradient Conditioning)**:
For ANY `C¹` activation `σ` with `σ 0 = 0` and `|σ'(z)| ≤ Lσ`, ANY depth `L ≥ 1`, width `d`,
scale `α > 0`, and ANY trained weight stack satisfying `SpecLe (W k) (R / (α * L))` with
`0 ≤ R * Lσ ≤ 1/16`:
1. Forward signal conditioning at EVERY layer `ℓ ≤ L` and input `x`:
   `(14/15) ‖x‖₂ ≤ ‖h_ℓ(x)‖₂ ≤ (16/15) ‖x‖₂`;
2. Exact forward AND backward Jacobian conditioning for ALL `ℓ₁ ≤ ℓ₁ + n ≤ L`, ALL `x`, ALL `v`:
   `(14/15) ‖v‖₂ ≤ ‖J_{ℓ₁→ℓ₁+n}(x) v‖₂ ≤ (16/15) ‖v‖₂` and identically for `J_{ℓ₁→ℓ₁+n}(x)ᵀ`! -/
theorem nonlinearRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (σ σ' : ℝ → ℝ)
    (hσ0 : σ 0 = 0) (hσd : ∀ z, HasDerivAt σ (σ' z) z)
    {Lσ R : ℝ} (hLσ : 0 ≤ Lσ) (hR : 0 ≤ R) (hRL : R * Lσ ≤ 1 / 16)
    (hσb : ∀ z, |σ' z| ≤ Lσ)
    (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (R / (α * (L : ℝ)))) :
    let c := R * Lσ
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 ℓ (by omega) x)
          (nonlinearResFlow α σ W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α σ σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  set c : ℝ := R * Lσ
  have hc0 : 0 ≤ c := mul_nonneg hR hLσ
  have hexp_c : (1 + c / (L : ℝ)) ^ L ≤ 16 / 15 := by
    have h1 : 1 + c / (L : ℝ) ≤ Real.exp (c / (L : ℝ)) := by
      linarith [Real.add_one_le_exp (c / (L : ℝ))]
    calc (1 + c / (L : ℝ)) ^ L ≤ (Real.exp (c / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp ((L : ℝ) * (c / (L : ℝ))) := (Real.exp_nat_mul _ L).symm
      _ = Real.exp c := by congr 1; field_simp [hLne]
      _ ≤ 1 + c + c ^ 2 := exp_le_one_add_add_sq hc0 (by linarith)
      _ ≤ 16 / 15 := by nlinarith
  have hσ_abs : ∀ z : ℝ, |σ z| ≤ Lσ * |z| := fun z => by
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := σ) (f' := σ') (s := Set.univ) (C := Lσ)
      (fun y _ => (hσd y).hasDerivWithinAt)
      (fun y _ => by simpa [Real.norm_eq_abs] using hσb y)
      convex_univ (Set.mem_univ 0) (Set.mem_univ z)
    simpa [hσ0, Real.norm_eq_abs] using hm
  have hnorm_add : ∀ x y : Fin d → ℝ,
      Real.sqrt (dotProduct (x + y) (x + y)) ≤
        Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y) := fun x y => by
    have hcs := dotProduct_sq_le x y
    have hx := dotProduct_self_nonneg x
    have hy := dotProduct_self_nonneg y
    have hxy : dotProduct x y ≤ Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y) := by
      have hsq : (Real.sqrt (dotProduct x x) * Real.sqrt (dotProduct y y)) ^ 2 =
          dotProduct x x * dotProduct y y := by rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (dotProduct x x)) (Real.sqrt_nonneg (dotProduct y y))]
    have hexp : dotProduct (x + y) (x + y) =
        dotProduct x x + 2 * dotProduct x y + dotProduct y y := by
      rw [dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm y x]; ring
    have hsq : (Real.sqrt (dotProduct (x + y) (x + y))) ^ 2 ≤
        (Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct y y)) ^ 2 := by
      rw [Real.sq_sqrt (dotProduct_self_nonneg _), hexp, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
      linarith
    nlinarith [Real.sqrt_nonneg (dotProduct (x + y) (x + y)),
      Real.sqrt_nonneg (dotProduct x x), Real.sqrt_nonneg (dotProduct y y)]
  have hαW : ∀ k : Fin L, SpecLe (α • W k) (R / (L : ℝ)) := fun k => by
    have hm := specLe_smul α (hW k)
    rw [abs_of_pos hα] at hm
    exact specLe_mono hm (by field_simp [hα.ne', hLne]; linarith)
  constructor
  · -- Forward signal conditioning via `‖h_ℓ(x) - x‖₂ ≤ ((1 + c/L)^ℓ - 1) ‖x‖₂`
    intro ℓ hℓ x
    have hdiff : ∀ n (hn : n ≤ L),
        Real.sqrt (dotProduct (nonlinearResFlow α σ W 0 n (by omega) x - x)
          (nonlinearResFlow α σ W 0 n (by omega) x - x)) ≤
          ((1 + c / (L : ℝ)) ^ n - 1) * Real.sqrt (dotProduct x x) := by
      intro n
      induction n with
      | zero => intro _; simp [nonlinearResFlow]
      | succ n ih =>
          intro hn
          have hn0 : n ≤ L := Nat.le_of_lt hn
          set h := nonlinearResFlow α σ W 0 n (by omega) x
          have hstep : nonlinearResFlow α σ W 0 (n + 1) (by omega) x - x =
              (h - x) + (α • W ⟨0 + n, by omega⟩).mulVec (fun j => σ (h j)) := by
            simp only [nonlinearResFlow, nonlinearResLayer, Matrix.smul_mulVec]; abel
          have hσ_norm : Real.sqrt (dotProduct (fun j => σ (h j)) (fun j => σ (h j))) ≤
              Lσ * Real.sqrt (dotProduct h h) := by
            have hsq : dotProduct (fun j => σ (h j)) (fun j => σ (h j)) ≤
                Lσ ^ 2 * dotProduct h h := by
              simp only [dotProduct, Finset.mul_sum]
              refine Finset.sum_le_sum fun j _ => ?_
              have hj := hσ_abs (h j)
              rw [show σ (h j) * σ (h j) = |σ (h j)| ^ 2 by rw [← sq, sq_abs],
                show h j * h j = |h j| ^ 2 by rw [← sq, sq_abs]]
              nlinarith only [hj, abs_nonneg (σ (h j)), abs_nonneg (h j), hLσ]
            have hr : Lσ * Real.sqrt (dotProduct h h) = Real.sqrt (Lσ ^ 2 * dotProduct h h) := by
              rw [Real.sqrt_mul (sq_nonneg Lσ), Real.sqrt_sq hLσ]
            rw [hr]; exact Real.sqrt_le_sqrt hsq
          have hupd : Real.sqrt (dotProduct ((α • W ⟨0 + n, by omega⟩).mulVec (fun j => σ (h j)))
              ((α • W ⟨0 + n, by omega⟩).mulVec (fun j => σ (h j)))) ≤
              (c / (L : ℝ)) * Real.sqrt (dotProduct h h) := by
            have h1 := ((specLe_iff_sqrt _ _).mp (hαW ⟨0 + n, by omega⟩)).2 (fun j => σ (h j))
            calc _ ≤ (R / (L : ℝ)) * Real.sqrt (dotProduct (fun j => σ (h j)) (fun j => σ (h j))) := h1
              _ ≤ (R / (L : ℝ)) * (Lσ * Real.sqrt (dotProduct h h)) :=
                    mul_le_mul_of_nonneg_left hσ_norm (div_nonneg hR hLpos.le)
              _ = (c / (L : ℝ)) * Real.sqrt (dotProduct h h) := by simp only [c]; ring
          have hhn : Real.sqrt (dotProduct h h) ≤
              Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct (h - x) (h - x)) := by
            have : h = x + (h - x) := by abel
            conv_lhs => rw [this]
            exact hnorm_add x (h - x)
          have hih := ih hn0
          rw [hstep]
          have htri := hnorm_add (h - x) ((α • W ⟨0 + n, by omega⟩).mulVec (fun j => σ (h j)))
          have hcl_nn : 0 ≤ c / (L : ℝ) := div_nonneg hc0 hLpos.le
          have hcal : ((1 + c / (L : ℝ)) ^ n - 1) * Real.sqrt (dotProduct x x) +
              (c / (L : ℝ)) * (Real.sqrt (dotProduct x x) +
                ((1 + c / (L : ℝ)) ^ n - 1) * Real.sqrt (dotProduct x x)) =
              ((1 + c / (L : ℝ)) ^ (n + 1) - 1) * Real.sqrt (dotProduct x x) := by
            rw [pow_succ]; ring
          nlinarith
    have hpowℓ : (1 + c / (L : ℝ)) ^ ℓ ≤ 16 / 15 :=
      le_trans (pow_le_pow_right₀ (by linarith [div_nonneg hc0 hLpos.le]) hℓ) hexp_c
    have hd := le_trans (hdiff ℓ hℓ) (mul_le_mul_of_nonneg_right
      (show (1 + c / (L : ℝ)) ^ ℓ - 1 ≤ 1 / 15 by linarith only [hpowℓ])
      (Real.sqrt_nonneg _))
    set y := nonlinearResFlow α σ W 0 ℓ (by omega) x
    constructor
    · have htri : Real.sqrt (dotProduct x x) ≤
          Real.sqrt (dotProduct y y) + Real.sqrt (dotProduct (y - x) (y - x)) := by
        have : x = y + (-(y - x)) := by abel
        have h1 := hnorm_add y (-(y - x))
        have hneg_eq : dotProduct (-(y - x)) (-(y - x)) = dotProduct (y - x) (y - x) := by
          rw [dotProduct_neg, neg_dotProduct, neg_neg]
        rw [← this, hneg_eq] at h1; exact h1
      linarith
    · have htri : Real.sqrt (dotProduct y y) ≤
          Real.sqrt (dotProduct x x) + Real.sqrt (dotProduct (y - x) (y - x)) := by
        have : y = x + (y - x) := by abel
        conv_lhs => rw [this]
        exact hnorm_add x (y - x)
      linarith
  · -- Exact forward & backward Jacobian conditioning
    intro ℓ₁ n h x v
    have hJsub : ∀ k (hk : ℓ₁ + k ≤ L),
        SpecLe (nonlinearResJac α σ σ' W ℓ₁ k hk x - 1) ((1 + c / (L : ℝ)) ^ k - 1) := by
      intro k
      induction k with
      | zero => intro _; simpa [nonlinearResJac] using specLe_zero
      | succ k ih =>
          intro hk
          have hk0 : ℓ₁ + k ≤ L := Nat.le_of_lt hk
          set B := α • (W ⟨ℓ₁ + k, hk⟩ *
            Matrix.diagonal (fun j => σ' (nonlinearResFlow α σ W ℓ₁ k hk0 x j)))
          have hB : SpecLe B (c / (L : ℝ)) := by
            have h1 : B = (α • W ⟨ℓ₁ + k, hk⟩) *
                Matrix.diagonal (fun j => σ' (nonlinearResFlow α σ W ℓ₁ k hk0 x j)) := by
              simp only [B, Matrix.smul_mul]
            rw [h1]
            exact specLe_mono (specLe_mul (hαW ⟨ℓ₁ + k, hk⟩)
              (specLe_diagonal _ hLσ fun j => hσb _))
              (by simp only [c]; ring_nf; linarith)
          have hrew : nonlinearResJac α σ σ' W ℓ₁ (k + 1) hk x - 1 =
              (1 + B) * (nonlinearResJac α σ σ' W ℓ₁ k hk0 x - 1) + B := by
            simp only [nonlinearResJac, nonlinearResLayerJac, B, Matrix.mul_sub, Matrix.mul_one]
            abel
          rw [hrew]
          exact specLe_mono (specLe_add (specLe_mul (specLe_add specLe_one hB) (ih hk0)) hB)
            (by rw [pow_succ']; ring_nf; linarith)
    have hpow_n : (1 + c / (L : ℝ)) ^ n ≤ 16 / 15 :=
      le_trans (pow_le_pow_right₀ (by linarith [div_nonneg hc0 hLpos.le]) (by omega : n ≤ L)) hexp_c
    have hsub := specLe_mono (hJsub n h)
      (show (1 + c / (L : ℝ)) ^ n - 1 ≤ 1 / 15 by linarith only [hpow_n])
    have hsubT : SpecLe ((nonlinearResJac α σ σ' W ℓ₁ n h x)ᵀ - 1) (1 / 15) := by
      simpa only [Matrix.transpose_sub, Matrix.transpose_one] using specLe_transpose hsub
    have hf := specLe_two_sided_of_sub_one hsub v
    have hb := specLe_two_sided_of_sub_one hsubT v
    norm_num at hf hb
    exact ⟨hf.1, hf.2, hb.1, hb.2⟩

/-- Specialization of `nonlinearRes_signal_and_jacobian_conditioning` to `σ = Real.tanh`. -/
theorem tanhRes_signal_and_jacobian_conditioning {L d : ℕ} (hL : 0 < L)
    (α : ℝ) (hα : 0 < α) (W : Fin L → Matrix (Fin d) (Fin d) ℝ)
    (hW : ∀ k, SpecLe (W k) (1 / (16 * α * (L : ℝ)))) :
    let σ' := fun z : ℝ => (Real.cosh z ^ 2)⁻¹
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (x : Fin d → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ∧
      Real.sqrt (dotProduct (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)
          (nonlinearResFlow α Real.tanh W 0 ℓ (by omega) x)) ≤
        (16 / 15 : ℝ) * Real.sqrt (dotProduct x x)) ∧
    (∀ (ℓ₁ n : ℕ) (h : ℓ₁ + n ≤ L) (x v : Fin d → ℝ),
      let J := nonlinearResJac α Real.tanh σ' W ℓ₁ n h x
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ∧
      Real.sqrt (dotProduct (J.mulVec v) (J.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v) ∧
      (14 / 15 : ℝ) * Real.sqrt (dotProduct v v) ≤ Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ∧
      Real.sqrt (dotProduct (Jᵀ.mulVec v) (Jᵀ.mulVec v)) ≤ (16 / 15 : ℝ) * Real.sqrt (dotProduct v v)) := by
  have htanhd : ∀ z : ℝ, HasDerivAt Real.tanh ((Real.cosh z ^ 2)⁻¹) z := fun z => by
    have heq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [heq]
    refine ((Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z)
      (Real.cosh_pos z).ne').congr_deriv ?_
    have hch := Real.cosh_sq_sub_sinh_sq z
    field_simp [(Real.cosh_pos z).ne']; linarith
  have htanhb : ∀ z : ℝ, |(Real.cosh z ^ 2)⁻¹| ≤ 1 := fun z => by
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos z)))]
    exact inv_le_one_of_one_le₀ (by nlinarith [Real.one_le_cosh z])
  exact nonlinearRes_signal_and_jacobian_conditioning hL α hα Real.tanh
    (fun z => (Real.cosh z ^ 2)⁻¹) Real.tanh_zero htanhd
    (Lσ := 1) (R := 1 / 16) (by norm_num) (by norm_num) (by norm_num) htanhb W
    (fun k => specLe_mono (hW k) (by ring_nf; linarith))

/-- **A36 Theorem 4b (Sharp `α = 1` Unscaled Fixed-Step Explosion vs. `α = 1/L` Stability)**:
On target `Y = (1 + δ) • I_d` (`δ > 0`), unscaled `α = 1` with fixed step `η = s > 0` produces
exact 1-step residual `((1 + s δ)^L - (1 + δ)) • I_d`, blowing up linearly (`≥ L s δ - δ`) and
exponentially (`(1 + s δ)^L → +∞`) with depth `L`! -/
theorem resGD_unscaled_alpha_one_explosion {L d : ℕ} (s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    resRealize (L := L) (d := d) 1 (resGDTraj 1 s ((1 + δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1) -
      (1 + δ) • 1 = ((1 + s * δ) ^ L - (1 + δ)) • 1 ∧
    (L : ℝ) * (s * δ) - δ ≤ (1 + s * δ) ^ L - (1 + δ) := by
  have hprod_smul : ∀ (c : ℝ) (i : ℕ) (hi : i ≤ L),
      suffixProd (L := L) (dims := fun _ => d) (fun _ => c • (1 : Matrix (Fin d) (Fin d) ℝ)) i hi =
        c ^ (L - i) • 1 := by
    intro c i hi
    induction hn : L - i generalizing i with
    | zero =>
        have heq : i = L := by omega
        subst heq; simp [suffixProd_self]
    | succ k ih =>
        have hlt : i < L := by omega
        rw [suffixProd_step _ i hlt, ih (i + 1) hlt (by omega), Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul, ← pow_succ]
  have hgrad0 : ∀ k : Fin L,
      resGrad (L := L) 1 ((1 + δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 k = (-δ) • 1 := by
    intro k
    unfold resGrad resHorizStep deepHorizStep
    rw [resWeights_zero, resRealize_zero_eq_one,
      suffixProd_ones (k.val + 1) k.isLt, prefixProd_ones k.val (Nat.le_of_lt k.isLt)]
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]
    rw [show (1 : Matrix (Fin d) (Fin d) ℝ) - (1 + δ) • 1 = (-δ) • 1 by
      rw [add_smul, one_smul, neg_smul]; abel]
  have hW1 : ∀ k : Fin L,
      resWeights (L := L) 1 (resGDTraj 1 s ((1 + δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1) k =
        (1 + s * δ) • 1 := fun k => by
    simp only [resGDTraj, Function.iterate_one, resGDStep, hgrad0 k, resWeights, Pi.zero_apply,
      zero_sub, smul_neg, smul_smul, neg_smul, sub_neg_eq_add, one_smul]
    rw [zero_add, add_smul, one_smul]
  constructor
  · unfold resRealize deepRealize
    have hfun : resWeights (L := L) 1
        (resGDTraj 1 s ((1 + δ) • (1 : Matrix (Fin d) (Fin d) ℝ)) 1) =
        fun _ => (1 + s * δ) • (1 : Matrix (Fin d) (Fin d) ℝ) := funext hW1
    rw [hfun, hprod_smul (1 + s * δ) 0 (Nat.zero_le L)]
    simp [sub_smul]
  · have hbern : 1 + (L : ℝ) * (s * δ) ≤ (1 + s * δ) ^ L := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ s * δ by nlinarith) L
      linarith
    linarith

/-! ### 5. Concrete Non-Commuting `2 × 2` Witness & `α = 1` vs `α = 1/L` Separation -/

/-- **A36 Concrete Regression Witness**:
1. Non-normal, non-symmetric target `Y = I₂ + (1/40) E₀₁` satisfies `SpecLe (Y - 1) (1/40)`, so
   `resGD_uniform_depth_convergence_and_conditioning` gives depth-independent `(3/4)^t` convergence
   and `[14/15, 16/15]` conditioning at ALL layers, steps `t`, and depths `L ≥ 1`!
2. At `L = 2, α = 1/2, s = 1/2` (`η = 1`), starting from `W⁽⁰⁾ = 0`, step 2 produces genuinely
   asymmetric, **non-commuting** layers `W₀⁽²⁾ ≠ W₁⁽²⁾` and `W₀⁽²⁾ W₁⁽²⁾ ≠ W₁⁽²⁾ W₀⁽²⁾`!
3. At `L = 100, s = 1/2, δ = 1/40`, unscaled `α = 1` explodes past `1` in a **single step**
   (`(1 + 1/80)^100 - 41/40 ≥ 49/40 > 1`), while `α = 1/100, η = 50` contracts by `(3/4)^t`!
4. A 100-layer `tanh` nonlinear ResNet with `‖W_k‖_op ≤ 1/16` maintains `[14/15, 16/15]` forward
   signal and backward Jacobian conditioning everywhere. -/
theorem a36_trained_resnet_witness :
    let E01 : Matrix (Fin 2) (Fin 2) ℝ := ![![0, 1], ![0, 0]]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 40 : ℝ) • E01
    let W2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := resGDTraj (1 / 2) 1 Y 2
    SpecLe (Y - 1) (1 / 40) ∧
    (∀ (L : ℕ), 0 < L → ∀ t : ℕ,
      SpecLe (resRealize (L := L) (1 / (L : ℝ))
        (resGDTraj (1 / (L : ℝ)) ((1 / 2 : ℝ) * (L : ℝ)) Y t) - Y)
        ((3 / 4 : ℝ) ^ t * (1 / 40))) ∧
    W2 0 ≠ W2 1 ∧
    W2 0 * W2 1 ≠ W2 1 * W2 0 ∧
    (1 : ℝ) < (1 + (1 / 2 : ℝ) * (1 / 40)) ^ (100 : ℕ) - (1 + 1 / 40) ∧
    (∀ (ℓ : ℕ) (hℓ : ℓ ≤ 100) (x : Fin 2 → ℝ),
      (14 / 15 : ℝ) * Real.sqrt (dotProduct x x) ≤
        Real.sqrt (dotProduct (nonlinearResFlow (1 / 100) Real.tanh (fun _ => (1 / 16 : ℝ) • E01) 0 ℓ (Nat.zero_add ℓ ▸ hℓ) x)
          (nonlinearResFlow (1 / 100) Real.tanh (fun _ => (1 / 16 : ℝ) • E01) 0 ℓ (Nat.zero_add ℓ ▸ hℓ) x))) := by
  intro E01 Y W2
  have hE01_spec : SpecLe E01 1 := by
    refine ⟨by norm_num, fun v => ?_⟩
    simp only [E01, dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hY_spec : SpecLe (Y - 1) (1 / 40) := by
    have hsub : Y - 1 = (1 / 40 : ℝ) • E01 := by simp [Y]
    rw [hsub]
    have h := specLe_smul (1 / 40 : ℝ) hE01_spec
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)] using h
  refine ⟨hY_spec, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL t
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hη : (1 / 2 : ℝ) / ((L : ℝ) * (1 / (L : ℝ)) ^ 2) = (1 / 2 : ℝ) * (L : ℝ) := by
      field_simp [hLne]
    have hmain := (resGD_uniform_depth_convergence_and_conditioning hL
      (α := 1 / (L : ℝ)) (δ := 1 / 40) (s := 1 / 2)
      (one_div_pos.mpr (Nat.cast_pos.mpr hL)) (by norm_num) (le_refl _)
      (by norm_num) (le_refl _) Y hY_spec t).1
    rw [hη] at hmain
    exact specLe_mono hmain (by norm_num)
  · -- Explicit L = 2 step-1 and step-2 computation: W2 0 ≠ W2 1
    have hW1 : resGDTraj (L := 2) (1 / 2) 1 Y 1 = fun _ => (1 / 80 : ℝ) • E01 := by
      funext k
      simp only [resGDTraj, Function.iterate_one, resGDStep, resGrad, resHorizStep, deepHorizStep,
        resWeights_zero, resRealize_zero_eq_one,
        suffixProd_ones (k.val + 1) k.isLt, prefixProd_ones k.val (Nat.le_of_lt k.isLt),
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Pi.zero_apply, zero_sub, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, E01, Matrix.one_apply, Fin.isValue] <;> norm_num
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 160 : ℝ) • E01
    have hA : resWeights (L := 2) (1 / 2) (fun _ => (1 / 80 : ℝ) • E01) = fun _ => A1 := by
      funext k; ext i j; fin_cases i <;> fin_cases j <;> simp [resWeights, A1, E01, Fin.isValue] <;> norm_num
    have hS1 : suffixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega) = A1 := by
      rw [suffixProd_step (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega),
        suffixProd_self, Matrix.one_mul]
    have hS0 : suffixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 0 (by omega) = A1 * A1 := by
      rw [suffixProd_step (L := 2) (dims := fun _ => 2) (fun _ => A1) 0 (by omega), hS1]
    have hP1 : prefixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega) = A1 := by
      rw [prefixProd_succ, prefixProd_zero, Matrix.mul_one]
    have hW2_0 : W2 0 = (1 / 80 : ℝ) • E01 - (1 / 2 : ℝ) • (A1ᵀ * (A1 * A1 - Y)) := by
      change resGDStep (1 / 2) 1 Y (resGDTraj (1 / 2) 1 Y 1) 0 = _
      rw [hW1]; unfold resGDStep resGrad resHorizStep deepHorizStep resRealize deepRealize
      rw [hA]; simp only [Fin.val_zero, Nat.zero_add]; rw [hS0, hS1, prefixProd_zero]; simp
    have hW2_1 : W2 1 = (1 / 80 : ℝ) • E01 - (1 / 2 : ℝ) • ((A1 * A1 - Y) * A1ᵀ) := by
      change resGDStep (1 / 2) 1 Y (resGDTraj (1 / 2) 1 Y 1) 1 = _
      rw [hW1]; unfold resGDStep resGrad resHorizStep deepHorizStep resRealize deepRealize
      rw [hA]; simp only [Fin.val_one, Nat.reduceAdd]; rw [hS0, suffixProd_self, hP1]; simp
    intro heq
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) heq
    rw [hW2_0, hW2_1] at h11
    simp only [A1, Y, E01, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ite_true, ite_false] at h11
    norm_num at h11
  · -- Explicit L = 2 non-commutativity: (W2 0 * W2 1) 0 1 = 0 ≠ 3 / 2048000 = (W2 1 * W2 0) 0 1
    have hW1 : resGDTraj (L := 2) (1 / 2) 1 Y 1 = fun _ => (1 / 80 : ℝ) • E01 := by
      funext k
      simp only [resGDTraj, Function.iterate_one, resGDStep, resGrad, resHorizStep, deepHorizStep,
        resWeights_zero, resRealize_zero_eq_one,
        suffixProd_ones (k.val + 1) k.isLt, prefixProd_ones k.val (Nat.le_of_lt k.isLt),
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Pi.zero_apply, zero_sub, one_smul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Y, E01, Matrix.one_apply, Fin.isValue] <;> norm_num
    let A1 : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 / 160 : ℝ) • E01
    have hA : resWeights (L := 2) (1 / 2) (fun _ => (1 / 80 : ℝ) • E01) = fun _ => A1 := by
      funext k; ext i j; fin_cases i <;> fin_cases j <;> simp [resWeights, A1, E01, Fin.isValue] <;> norm_num
    have hS1 : suffixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega) = A1 := by
      rw [suffixProd_step (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega),
        suffixProd_self, Matrix.one_mul]
    have hS0 : suffixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 0 (by omega) = A1 * A1 := by
      rw [suffixProd_step (L := 2) (dims := fun _ => 2) (fun _ => A1) 0 (by omega), hS1]
    have hP1 : prefixProd (L := 2) (dims := fun _ => 2) (fun _ => A1) 1 (by omega) = A1 := by
      rw [prefixProd_succ, prefixProd_zero, Matrix.mul_one]
    have hW2_0 : W2 0 = (1 / 80 : ℝ) • E01 - (1 / 2 : ℝ) • (A1ᵀ * (A1 * A1 - Y)) := by
      change resGDStep (1 / 2) 1 Y (resGDTraj (1 / 2) 1 Y 1) 0 = _
      rw [hW1]; unfold resGDStep resGrad resHorizStep deepHorizStep resRealize deepRealize
      rw [hA]; simp only [Fin.val_zero, Nat.zero_add]; rw [hS0, hS1, prefixProd_zero]; simp
    have hW2_1 : W2 1 = (1 / 80 : ℝ) • E01 - (1 / 2 : ℝ) • ((A1 * A1 - Y) * A1ᵀ) := by
      change resGDStep (1 / 2) 1 Y (resGDTraj (1 / 2) 1 Y 1) 1 = _
      rw [hW1]; unfold resGDStep resGrad resHorizStep deepHorizStep resRealize deepRealize
      rw [hA]; simp only [Fin.val_one, Nat.reduceAdd]; rw [hS0, suffixProd_self, hP1]; simp
    intro hcomm
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hcomm
    rw [hW2_0, hW2_1] at h01
    simp only [A1, Y, E01, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, ite_true, ite_false] at h01
    norm_num at h01
  · have h := (resGD_unscaled_alpha_one_explosion (L := 100) (d := 2)
      (1 / 2) (1 / 40) (by norm_num) (by norm_num)).2
    linarith [show ((100 : ℕ) : ℝ) * ((1 / 2 : ℝ) * (1 / 40)) - 1 / 40 = 49 / 40 by norm_num]
  · intro ℓ hℓ x
    exact ((tanhRes_signal_and_jacobian_conditioning (L := 100) (d := 2) (by norm_num)
      (1 / 100) (by norm_num) (fun _ => (1 / 16 : ℝ) • E01)
      (fun _ => specLe_mono (by
        have h := specLe_smul (1 / 16 : ℝ) hE01_spec
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)] using h) (by norm_num))).1 ℓ hℓ x).1

end TheoryLab.NNSubRiemannian.A36
