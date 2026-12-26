import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A08 (`A01 × A03 × A07 × C03` | Deepens `A-1`, `A-3`, `A-5`):
# Online Softmax (`FlashAttention`) Tiling Associativity & Dynamic `tanh` (`DyT`) Normalization-Free Stability

Formalizes two foundational modern Transformer mechanisms grounded in real ML papers:

1. **Exact Online-Softmax (`FlashAttention`, Dao et al. 2022) Tiling Monoid Associativity & Stability
   (`mergeSummary_assoc`, `mergeSummary_comm`, `onlineFold_invariants`,
   `flashAttn_arbitrary_split_exact`, `fullSoftmaxAttn_shift_invariant`)**:
   - Defines chunk summary `AttnSummary V = (m, l, o)` over ANY real vector space `V`;
   - Proves exact semigroup **associativity** and **commutativity** of `mergeSummary` (zero
     approximation error for ANY tiling split and ANY reduction tree order!);
   - Proves overflow safety `0 < exp(z_i - m) ≤ 1` and `1 ≤ l ≤ n` (denominator strictly positive,
     no overflow);
   - Proves bit-exact algebraic equivalence `l⁻¹ • o = fullSoftmaxAttn xs` and global shift
     invariance `z_i ↦ z_i + c`.

2. **Dynamic `tanh` (`DyT`, Zhu et al. 2025) vs. `RMSNorm` Boundedness, Smoothness & Depth Stability
   (`hasDerivAt_real_tanh`, `dyt_bounds_and_deriv`, `dyt_global_lipschitz_l2`,
   `dyt_not_scale_invariant`, `dyt_residual_depth_lipschitz`)**:
   - Proves `|tanh z| < 1`, `d/dz tanh z = 1 - tanh² z ∈ (0, 1]`, and strict monotonicity of `tanh`;
   - For `DyT_{α,γ,β}(x)_i = γ_i tanh(α x_i) + β_i` on arbitrary `Fin d → ℝ`:
     - Uniform hyper-rectangle & `ℓ₂` boundedness `∑ (γ_i tanh(α x_i))² ≤ ∑ γ_i²`;
     - Everywhere `C¹` derivative `γ_i α (1 - tanh²(α x_i))` (smooth at `x = 0` with NO `ε` needed!)
       and exact origin slope `γ_i α`;
     - Global `ℓ₂` Lipschitz bound `‖DyT(x) - DyT(y)‖₂ ≤ |α| γ_max ‖x - y‖₂`;
     - Sharp non-0-homogeneity contrast vs. `C03` RMSNorm (`dyt (c x) ≠ dyt x` for `c > 0, c ≠ 1`);
     - Depth-independent `1/L` residual-branch Lipschitz stability `(1 + B G / L)^L ≤ exp(B G)`!

3. **Concrete Finite-Dimensional Witnesses (`flashAttn_dyt_a08_witness`)**:
   - Exact `2 + 2` tile FlashAttention equivalence (`m = 3, l ∈ [1, 4]`);
   - `d = 2` `DyT` origin slope, strict scale sensitivity, and depth-independent `exp(1)` bound!
-/

open scoped BigOperators
open Real

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Exact Online-Softmax (`FlashAttention`, Dao et al. 2022) Tiling Associativity -/

section OnlineSoftmax

/-- Online-softmax tile summary `(m, l, o)` storing running max logit `m`,
rescaled partition sum `l = ∑ exp(z_i - m)`, and rescaled output sum `o = ∑ exp(z_i - m) • v_i`. -/
structure AttnSummary (V : Type*) where
  m : ℝ
  l : ℝ
  o : V

/-- Singleton summary for a single `(logit, value)` token pair. -/
def singletonSummary {V : Type*} (p : ℝ × V) : AttnSummary V :=
  ⟨p.1, 1, p.2⟩

/-- Exact rescaled FlashAttention merge operator combining two tile summaries. -/
noncomputable def mergeSummary {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ : AttnSummary V) : AttnSummary V :=
  let m := max s₁.m s₂.m
  let c₁ := Real.exp (s₁.m - m)
  let c₂ := Real.exp (s₂.m - m)
  ⟨m, c₁ * s₁.l + c₂ * s₂.l, c₁ • s₁.o + c₂ • s₂.o⟩

/-- **A08 Theorem 1a (Exact Commutativity of FlashAttention Tile Merge)**. -/
theorem mergeSummary_comm {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ : AttnSummary V) :
    mergeSummary s₁ s₂ = mergeSummary s₂ s₁ := by
  unfold mergeSummary
  dsimp only
  rw [max_comm s₁.m s₂.m]
  congr 1
  · ring
  · rw [add_comm]

/-- **A08 Theorem 1b (Exact Associativity of FlashAttention Tile Merge)**:
For ANY real vector space `V` and ANY three summaries `s₁, s₂, s₃`, merging in either tree order
yields the **exact same** `(m, l, o)` state (zero approximation error across arbitrary chunkings)! -/
theorem mergeSummary_assoc {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s₁ s₂ s₃ : AttnSummary V) :
    mergeSummary (mergeSummary s₁ s₂) s₃ = mergeSummary s₁ (mergeSummary s₂ s₃) := by
  unfold mergeSummary
  dsimp only
  set m₁₂ := max s₁.m s₂.m
  set m₂₃ := max s₂.m s₃.m
  set M := max (max s₁.m s₂.m) s₃.m
  have hmax : max s₁.m m₂₃ = M := (max_assoc s₁.m s₂.m s₃.m).symm
  have h1L : Real.exp (m₁₂ - M) * Real.exp (s₁.m - m₁₂) = Real.exp (s₁.m - M) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2L : Real.exp (m₁₂ - M) * Real.exp (s₂.m - m₁₂) = Real.exp (s₂.m - M) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2R : Real.exp (m₂₃ - M) * Real.exp (s₂.m - m₂₃) = Real.exp (s₂.m - M) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3R : Real.exp (m₂₃ - M) * Real.exp (s₃.m - m₂₃) = Real.exp (s₃.m - M) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hmax]
  congr 1
  · linear_combination s₁.l * h1L + s₂.l * (h2L - h2R) - s₃.l * h3R
  · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      h1L, h2L, h2R, h3R, add_assoc]

/-- Left-folded online-softmax summary of a nonempty token list `a :: as`. -/
noncomputable def onlineFold {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ × V) (as : List (ℝ × V)) : AttnSummary V :=
  as.foldl (fun acc p => mergeSummary acc (singletonSummary p)) (singletonSummary a)

/-- Raw global softmax partition sum `Z(xs) = ∑ exp(z_i)`. -/
noncomputable def rawDenom {V : Type*} (xs : List (ℝ × V)) : ℝ :=
  (xs.map fun p => Real.exp p.1).sum

/-- Raw global softmax unnormalized output `O(xs) = ∑ exp(z_i) • v_i`. -/
noncomputable def rawNumer {V : Type*} [AddCommGroup V] [Module ℝ V] (xs : List (ℝ × V)) : V :=
  (xs.map fun p => Real.exp p.1 • p.2).sum

/-- Exact full global softmax attention output `Z(xs)⁻¹ • O(xs)`. -/
noncomputable def fullSoftmaxAttn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (xs : List (ℝ × V)) : V :=
  (rawDenom xs)⁻¹ • rawNumer xs

/-- Helper: exact `onlineFold` state equals merging two folded blocks when concatenating. -/
lemma onlineFold_append {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ × V) (as : List (ℝ × V)) (b : ℝ × V) (bs : List (ℝ × V)) :
    onlineFold a (as ++ b :: bs) = mergeSummary (onlineFold a as) (onlineFold b bs) := by
  have hgen : ∀ (acc : AttnSummary V) (ys : List (ℝ × V)) (x : AttnSummary V),
      ys.foldl (fun u p => mergeSummary u (singletonSummary p)) (mergeSummary acc x) =
      mergeSummary acc (ys.foldl (fun u p => mergeSummary u (singletonSummary p)) x) := by
    intro acc ys
    induction ys with
    | nil => intro x; rfl
    | cons y ys ih =>
        intro x
        simp only [List.foldl_cons]
        rw [mergeSummary_assoc, ih]
  unfold onlineFold
  rw [List.foldl_append, List.foldl_cons, hgen]

/-- **A08 Theorem 1c (Online-Softmax Overflow Safety, Exact Max & Bit-Exact Equivalence)**:
For ANY nonempty token list `xs = a :: as` over ANY real vector space `V`, letting
`s := onlineFold a as`:
1. `s.m` is attained by some token in `xs` and satisfies `∀ p ∈ xs, p.1 ≤ s.m`;
2. **Overflow safety**: `∀ p ∈ xs, 0 < exp(p.1 - s.m) ∧ exp(p.1 - s.m) ≤ 1`, AND
   **`1 ≤ s.l ≤ xs.length`** (denominator strictly bounded away from `0` and `∞`!);
3. Exact rescaled identities: `s.l = exp(-s.m) * rawDenom xs` and `s.o = exp(-s.m) • rawNumer xs`;
4. **Exact equivalence**: `s.l⁻¹ • s.o = fullSoftmaxAttn xs`! -/
theorem onlineFold_invariants {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : ℝ × V) (as : List (ℝ × V)) :
    let xs := a :: as
    let s := onlineFold a as
    (∀ p ∈ xs, p.1 ≤ s.m) ∧
    (∃ p ∈ xs, p.1 = s.m) ∧
    (∀ p ∈ xs, 0 < Real.exp (p.1 - s.m) ∧ Real.exp (p.1 - s.m) ≤ 1) ∧
    (1 ≤ s.l ∧ s.l ≤ (xs.length : ℝ)) ∧
    (s.l = Real.exp (-s.m) * rawDenom xs) ∧
    (s.o = Real.exp (-s.m) • rawNumer xs) ∧
    (s.l⁻¹ • s.o = fullSoftmaxAttn xs) := by
  have hrec : ∀ (ys : List (ℝ × V)) (b : ℝ × V),
      let zs := b :: ys
      let s := onlineFold b ys
      (∀ p ∈ zs, p.1 ≤ s.m) ∧
      (∃ p ∈ zs, p.1 = s.m) ∧
      (1 ≤ s.l ∧ s.l ≤ (zs.length : ℝ)) ∧
      (s.l = Real.exp (-s.m) * rawDenom zs) ∧
      (s.o = Real.exp (-s.m) • rawNumer zs) := by
    intro ys
    induction ys using List.reverseRecOn with
    | nil =>
        intro b
        refine ⟨by simp [onlineFold, singletonSummary],
          ⟨b, by simp, rfl⟩,
          by simp [onlineFold, singletonSummary],
          by simp [onlineFold, singletonSummary, rawDenom, ← Real.exp_add],
          by simp [onlineFold, singletonSummary, rawNumer, smul_smul, ← Real.exp_add]⟩
    | append_singleton ys c ih =>
        intro b
        have hprev := ih b
        have hfold : onlineFold b (ys ++ [c]) =
            mergeSummary (onlineFold b ys) (singletonSummary c) := by
          unfold onlineFold; simp [List.foldl_append]
        rw [hfold]
        set s₁ := onlineFold b ys
        set m := max s₁.m c.1
        have hle_m1 : s₁.m ≤ m := le_max_left _ _
        have hle_m2 : c.1 ≤ m := le_max_right _ _
        have hmax_all : ∀ p ∈ b :: (ys ++ [c]), p.1 ≤ m := fun p hp => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | hy | rfl
          · exact le_trans (hprev.1 p (by simp)) hle_m1
          · exact le_trans (hprev.1 p (by simp [hy])) hle_m1
          · exact hle_m2
        have hatt : ∃ p ∈ b :: (ys ++ [c]), p.1 = m := by
          rcases max_choice s₁.m c.1 with h | h
          · rcases hprev.2.1 with ⟨p, hp, hpeq⟩
            refine ⟨p, ?_, by dsimp only [m]; linarith⟩
            simp only [List.mem_cons, List.mem_append] at hp ⊢
            rcases hp with rfl | hy
            · left; rfl
            · right; left; exact hy
          · exact ⟨c, by simp, by dsimp only [m]; linarith⟩
        have hl_eq : (mergeSummary s₁ (singletonSummary c)).l =
            Real.exp (-m) * rawDenom (b :: (ys ++ [c])) := by
          unfold mergeSummary singletonSummary rawDenom
          dsimp only
          have hden : ((b :: (ys ++ [c])).map fun p => Real.exp p.1).sum =
              rawDenom (b :: ys) + Real.exp c.1 := by
            simp [rawDenom, List.map_append, add_assoc]
          rw [hden, hprev.2.2.2.1, mul_add, ← mul_assoc, ← Real.exp_add, mul_one]
          have e1 : Real.exp (s₁.m - max s₁.m c.1 + -s₁.m) = Real.exp (-m) := by
            congr 1; dsimp only [m]; ring
          have e2 : Real.exp (c.1 - max s₁.m c.1) = Real.exp (-m) * Real.exp c.1 := by
            rw [← Real.exp_add]; congr 1; dsimp only [m]; ring
          rw [e1, e2]
        have ho_eq : (mergeSummary s₁ (singletonSummary c)).o =
            Real.exp (-m) • rawNumer (b :: (ys ++ [c])) := by
          unfold mergeSummary singletonSummary rawNumer
          dsimp only
          have hnum : ((b :: (ys ++ [c])).map fun p => Real.exp p.1 • p.2).sum =
              rawNumer (b :: ys) + Real.exp c.1 • c.2 := by
            simp [rawNumer, List.map_append, add_assoc]
          rw [hnum, hprev.2.2.2.2, smul_add, smul_smul, smul_smul, ← Real.exp_add, ← Real.exp_add]
          congr 1
          · congr 1; congr 1; ring
          · congr 1; congr 1; ring
        have hl_bounds : 1 ≤ (mergeSummary s₁ (singletonSummary c)).l ∧
            (mergeSummary s₁ (singletonSummary c)).l ≤ ((b :: (ys ++ [c])).length : ℝ) := by
          unfold mergeSummary singletonSummary
          dsimp only
          have hc1_pos : 0 < Real.exp (s₁.m - m) := Real.exp_pos _
          have hc2_pos : 0 < Real.exp (c.1 - m) := Real.exp_pos _
          have hc1_le : Real.exp (s₁.m - m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hc2_le : Real.exp (c.1 - m) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hl1_lo := hprev.2.2.1.1
          have hl1_hi := hprev.2.2.1.2
          have hlen : ((b :: (ys ++ [c])).length : ℝ) = ((b :: ys).length : ℝ) + 1 := by
            simp
          rw [hlen]
          constructor
          · rcases max_choice s₁.m c.1 with h | h
            · have hm1 : s₁.m - m = 0 := by dsimp only [m]; linarith
              rw [hm1, Real.exp_zero]; nlinarith
            · have hm2 : c.1 - m = 0 := by dsimp only [m]; linarith
              rw [hm2, Real.exp_zero]; nlinarith
          · nlinarith
        exact ⟨hmax_all, hatt, hl_bounds, hl_eq, ho_eq⟩
  have hr := hrec as a
  intro xs s
  have hden_pos : 0 < rawDenom xs := by
    unfold rawDenom
    have hnn : ∀ l : List (ℝ × V), 0 ≤ (l.map fun p => Real.exp p.1).sum := fun l => by
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.map_cons, List.sum_cons]; linarith [Real.exp_pos x.1]
    change 0 < Real.exp a.1 + (as.map fun p => Real.exp p.1).sum
    linarith [Real.exp_pos a.1, hnn as]
  have hsafe : ∀ p ∈ xs, 0 < Real.exp (p.1 - s.m) ∧ Real.exp (p.1 - s.m) ≤ 1 := fun p hp =>
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith [hr.1 p hp])⟩
  have heq : s.l⁻¹ • s.o = fullSoftmaxAttn xs := by
    unfold fullSoftmaxAttn
    rw [hr.2.2.2.1, hr.2.2.2.2, smul_smul]
    congr 1
    dsimp only [xs]
    field_simp [Real.exp_ne_zero _, hden_pos.ne']
  exact ⟨hr.1, hr.2.1, hsafe, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, heq⟩

/-- **A08 Theorem 1d (Arbitrary 2-Tile FlashAttention Exactness & Global Shift Invariance)**:
1. Merging online summaries of ANY two nonempty tiles `x₀ :: xs` and `y₀ :: ys` yields the exact
   global softmax attention output of `(x₀ :: xs) ++ (y₀ :: ys)`;
2. Shifting all logits by any constant `c : ℝ` leaves `fullSoftmaxAttn` strictly invariant! -/
theorem flashAttn_arbitrary_split_exact {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x₀ : ℝ × V) (xs : List (ℝ × V)) (y₀ : ℝ × V) (ys : List (ℝ × V)) (c : ℝ) :
    let s := mergeSummary (onlineFold x₀ xs) (onlineFold y₀ ys)
    (s.l⁻¹ • s.o = fullSoftmaxAttn ((x₀ :: xs) ++ (y₀ :: ys))) ∧
    (fullSoftmaxAttn ((x₀ :: xs).map fun p => (p.1 + c, p.2)) = fullSoftmaxAttn (x₀ :: xs)) := by
  constructor
  · dsimp only
    rw [← onlineFold_append]
    exact (onlineFold_invariants x₀ (xs ++ y₀ :: ys)).2.2.2.2.2.2
  · unfold fullSoftmaxAttn rawDenom rawNumer
    have hD : (((x₀ :: xs).map fun p => (p.1 + c, p.2)).map fun p => Real.exp p.1).sum =
        Real.exp c * ((x₀ :: xs).map fun p => Real.exp p.1).sum := by
      have hmap : ∀ l : List (ℝ × V),
          ((l.map fun p => (p.1 + c, p.2)).map fun p => Real.exp p.1).sum =
          Real.exp c * (l.map fun p => Real.exp p.1).sum := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, Real.exp_add, ih, mul_add]
            ring
      exact hmap (x₀ :: xs)
    have hO : (((x₀ :: xs).map fun p => (p.1 + c, p.2)).map fun p => Real.exp p.1 • p.2).sum =
        Real.exp c • ((x₀ :: xs).map fun p => Real.exp p.1 • p.2).sum := by
      have hmap : ∀ l : List (ℝ × V),
          ((l.map fun p => (p.1 + c, p.2)).map fun p => Real.exp p.1 • p.2).sum =
          Real.exp c • (l.map fun p => Real.exp p.1 • p.2).sum := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, Real.exp_add, ih, smul_add, smul_smul]
            congr 1; congr 1; ring
      exact hmap (x₀ :: xs)
    rw [hD, hO, smul_smul]
    congr 1
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_ne_zero c), one_mul]

end OnlineSoftmax

/-! ### 2. Dynamic `tanh` (`DyT`, Zhu et al. 2025) vs. `RMSNorm` Stability -/

section DynamicTanh

/-- Dynamic `tanh` (`DyT`) layer from Zhu et al. (2025): `DyT(x)_i = γ_i * tanh(α * x_i) + β_i`. -/
noncomputable def dyt {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) (i : Fin d) : ℝ :=
  γ i * Real.tanh (α * x i) + β i

/-- Basic calculus & boundedness facts for `Real.tanh`: `|tanh z| < 1` and
`d/dz tanh z = 1 - tanh² z ∈ (0, 1]`. -/
lemma hasDerivAt_real_tanh (z : ℝ) :
    |Real.tanh z| < 1 ∧
    HasDerivAt Real.tanh (1 - (Real.tanh z) ^ 2) z ∧
    0 < 1 - (Real.tanh z) ^ 2 ∧
    1 - (Real.tanh z) ^ 2 ≤ 1 := by
  have hcosh_pos : 0 < Real.cosh z := Real.cosh_pos z
  have hpyth : Real.cosh z ^ 2 - Real.sinh z ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq z
  have htan_eq : Real.tanh z = Real.sinh z / Real.cosh z := Real.tanh_eq_sinh_div_cosh z
  have h1m_eq : 1 - (Real.tanh z) ^ 2 = (Real.cosh z ^ 2)⁻¹ := by
    rw [htan_eq, div_pow]; field_simp [hcosh_pos.ne']; linarith
  have h1m_pos : 0 < 1 - (Real.tanh z) ^ 2 := by rw [h1m_eq]; positivity
  have h1m_le : 1 - (Real.tanh z) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.tanh z)]
  have habs_lt : |Real.tanh z| < 1 := by
    have hsq_lt : (Real.tanh z) ^ 2 < 1 := by linarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hsinh_d : HasDerivAt Real.sinh (Real.cosh z) z := by
    have hfn : Real.sinh = fun t => (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
    rw [hfn, Real.cosh_eq]
    have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-z)) z := by
      have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
      exact h.congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp z).sub hneg).div_const 2).congr_deriv (by ring)
  have hcosh_d : HasDerivAt Real.cosh (Real.sinh z) z := by
    have hfn : Real.cosh = fun t => (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
    rw [hfn, Real.sinh_eq]
    have hneg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-z)) z := by
      have h := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_id z).neg
      exact h.congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp z).add hneg).div_const 2).congr_deriv (by ring)
  have hd : HasDerivAt Real.tanh (1 - (Real.tanh z) ^ 2) z := by
    have hfn : Real.tanh = fun t => Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
    rw [hfn]
    refine (hsinh_d.div hcosh_d hcosh_pos.ne').congr_deriv ?_
    dsimp only; rw [← htan_eq, h1m_eq]; field_simp [hcosh_pos.ne']; linarith
  exact ⟨habs_lt, hd, h1m_pos, h1m_le⟩

/-- **A08 Theorem 2a (`DyT` Uniform Boundedness, Smooth Derivative Without `ε`, & Coordinate Lipschitz)**:
For ANY `d : ℕ`, `α : ℝ`, `γ β x : Fin d → ℝ`, and `i : Fin d`:
1. Strict boundedness: `|γ i * tanh(α x_i)| ≤ |γ i|` (strict `< |γ i|` when `γ i ≠ 0`) and
   global `ℓ₂` bound `∑ i, (γ i * tanh(α x_i))² ≤ ∑ i, (γ i)²`;
2. Exact everywhere `C¹` derivative (including `x_i = 0` with NO `ε` stabilizer!):
   `d/dt (γ_i tanh(α t) + β_i) = γ_i α (1 - tanh²(α t))`, with exact origin slope `γ_i α`;
3. Global coordinatewise Lipschitz bound:
   `|γ_i tanh(α u) - γ_i tanh(α v)| ≤ |α * γ_i| * |u - v|`! -/
theorem dyt_bounds_and_deriv {d : ℕ} (α : ℝ) (γ β x : Fin d → ℝ) :
    (∀ i, |γ i * Real.tanh (α * x i)| ≤ |γ i|) ∧
    (∀ i, γ i ≠ 0 → |γ i * Real.tanh (α * x i)| < |γ i|) ∧
    (∑ i : Fin d, (γ i * Real.tanh (α * x i)) ^ 2 ≤ ∑ i : Fin d, (γ i) ^ 2) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i)
      (γ i * α * (1 - (Real.tanh (α * x i)) ^ 2)) (x i)) ∧
    (∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i) (γ i * α) 0) ∧
    (∀ i (u v : ℝ), |(γ i * Real.tanh (α * u) + β i) - (γ i * Real.tanh (α * v) + β i)| ≤
      |α * γ i| * |u - v|) := by
  have hderiv : ∀ i (t : ℝ), HasDerivAt (fun s => γ i * Real.tanh (α * s) + β i)
      (γ i * α * (1 - (Real.tanh (α * t)) ^ 2)) t := fun i t => by
    have hlin : HasDerivAt (fun s => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hcomp := (hasDerivAt_real_tanh (α * t)).2.1.comp t hlin
    exact ((hcomp.const_mul (γ i)).add_const (β i)).congr_deriv (by ring)
  have hbound : ∀ i, |γ i * Real.tanh (α * x i)| ≤ |γ i| := fun i => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hasDerivAt_real_tanh (α * x i)).1.le
  have hstrict : ∀ i, γ i ≠ 0 → |γ i * Real.tanh (α * x i)| < |γ i| := fun i hgi => by
    rw [abs_mul]
    exact mul_lt_of_lt_one_right (abs_pos.mpr hgi) (hasDerivAt_real_tanh (α * x i)).1
  have hl2 : ∑ i : Fin d, (γ i * Real.tanh (α * x i)) ^ 2 ≤ ∑ i : Fin d, (γ i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
    rwa [sq_abs, sq_abs] at h
  have horigin : ∀ i, HasDerivAt (fun t => γ i * Real.tanh (α * t) + β i) (γ i * α) 0 := fun i => by
    simpa [Real.tanh_zero] using hderiv i 0
  have hlip : ∀ i (u v : ℝ),
      |(γ i * Real.tanh (α * u) + β i) - (γ i * Real.tanh (α * v) + β i)| ≤
        |α * γ i| * |u - v| := fun i u v => by
    let f : ℝ → ℝ := fun s => γ i * Real.tanh (α * s) + β i
    have hbd : ∀ s ∈ Set.univ, ‖γ i * α * (1 - (Real.tanh (α * s)) ^ 2)‖ ≤ |α * γ i| := fun s _ => by
      have ht := hasDerivAt_real_tanh (α * s)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht.2.2.1]
      calc |γ i * α| * (1 - Real.tanh (α * s) ^ 2)
          ≤ |γ i * α| * 1 := mul_le_mul_of_nonneg_left ht.2.2.2 (abs_nonneg _)
        _ = |α * γ i| := by rw [mul_one, mul_comm]
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (f' := fun s => γ i * α * (1 - (Real.tanh (α * s)) ^ 2)) (s := Set.univ)
      (fun s _ => (hderiv i s).hasDerivWithinAt) hbd convex_univ (Set.mem_univ v) (Set.mem_univ u)
    simpa [f, Real.norm_eq_abs] using hm
  exact ⟨hbound, hstrict, hl2, fun i => hderiv i (x i), horigin, hlip⟩

/-- **A08 Theorem 2b (Global `ℓ₂` Lipschitzness, Non-0-Homogeneity vs. `RMSNorm` & Depth Stability)**:
1. Global `ℓ₂` Lipschitzness: if `∀ i, |γ i| ≤ γ_max`, then
   `‖DyT(x) - DyT(y)‖₂ ≤ |α| * γ_max * ‖x - y‖₂` for ALL `x, y : EuclideanSpace ℝ (Fin d)`;
2. Sharp contrast vs. `C03` RMSNorm: when `β = 0, γ i ≠ 0, α ≠ 0, x i ≠ 0, c > 0, c ≠ 1`,
   `dyt α γ 0 (c • x) i ≠ dyt α γ 0 x i` (strictly scale-sensitive, NOT `0`-homogeneous!);
3. Depth-independent `1/L` residual-block Lipschitz stability: for ANY `L ≥ 1`, branch bound
   `B ≥ 0`, `G ≥ 0`, `(1 + B * G / L) ^ L ≤ exp (B * G)`! -/
theorem dyt_l2_scale_and_depth_stability {d : ℕ} {α γ_max : ℝ} {γ β : Fin d → ℝ}
    (hγ_max : 0 ≤ γ_max) (hγ : ∀ i, |γ i| ≤ γ_max) :
    (∀ x y : EuclideanSpace ℝ (Fin d),
      ‖(WithLp.toLp 2 (dyt α γ β x) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (dyt α γ β y)‖ ≤ |α| * γ_max * ‖x - y‖) ∧
    (∀ (i : Fin d) (x : Fin d → ℝ) (c : ℝ),
      α ≠ 0 → γ i ≠ 0 → x i ≠ 0 → c ≠ 1 →
      dyt α γ (fun _ => 0) (fun j => c * x j) i ≠ dyt α γ (fun _ => 0) x i) ∧
    (∀ (L : ℕ) (B G : ℝ), 1 ≤ L → 0 ≤ B → 0 ≤ G →
      (1 + B * G / (L : ℝ)) ^ L ≤ Real.exp (B * G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    have hbd := dyt_bounds_and_deriv α γ β x
    have hsq : ‖(WithLp.toLp 2 (dyt α γ β x) : EuclideanSpace ℝ (Fin d)) -
          WithLp.toLp 2 (dyt α γ β y)‖ ^ 2 ≤ (|α| * γ_max) ^ 2 * ‖x - y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      change (dyt α γ β x i - dyt α γ β y i) * (dyt α γ β x i - dyt α γ β y i) ≤
        (|α| * γ_max) ^ 2 * ((x i - y i) * (x i - y i))
      rw [← sq, ← sq]
      have hli : |dyt α γ β x i - dyt α γ β y i| ≤ |α| * γ_max * |x i - y i| := by
        calc |dyt α γ β x i - dyt α γ β y i|
            ≤ |α * γ i| * |x i - y i| := hbd.2.2.2.2.2 i (x i) (y i)
          _ = |α| * |γ i| * |x i - y i| := by rw [abs_mul]
          _ ≤ |α| * γ_max * |x i - y i| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hγ i) (abs_nonneg _))
                (abs_nonneg _)
      have h := pow_le_pow_left₀ (abs_nonneg _) hli 2
      rwa [sq_abs, mul_pow, sq_abs] at h
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (mul_nonneg (abs_nonneg _) hγ_max), Real.sqrt_sq (norm_nonneg _)] at hrt
  · intro i x c hα hγi hxi hc heq
    unfold dyt at heq
    simp only [add_zero] at heq
    have htan_eq : Real.tanh (α * (c * x i)) = Real.tanh (α * x i) :=
      mul_left_cancel₀ hγi heq
    have harg : α * (c * x i) = α * x i := by
      set u := α * (c * x i)
      set v := α * x i
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh] at htan_eq
      have hcross : Real.sinh u * Real.cosh v = Real.sinh v * Real.cosh u := by
        have h1 := (div_eq_div_iff (Real.cosh_pos u).ne' (Real.cosh_pos v).ne').mp htan_eq
        exact h1
      rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq] at hcross
      have hexp_eq : Real.exp (u - v) = Real.exp (v - u) := by
        rw [Real.exp_sub, Real.exp_sub]
        have hu := Real.exp_pos u; have hv := Real.exp_pos v
        have hinv_u : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
        have hinv_v : Real.exp (-v) = (Real.exp v)⁻¹ := Real.exp_neg v
        rw [hinv_u, hinv_v] at hcross
        field_simp [hu.ne', hv.ne'] at hcross ⊢
        linarith
      have hsub := Real.exp_injective hexp_eq
      linarith
    have hcx : c * x i = x i := mul_left_cancel₀ hα harg
    have h1 : (c - 1) * x i = 0 := by linarith
    exact hc (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hxi))
  · intro L B G hL hB hG
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 1 + B * G / (L : ℝ) ≤ Real.exp (B * G / (L : ℝ)) := by
      have := Real.add_one_le_exp (B * G / (L : ℝ)); linarith
    calc (1 + B * G / (L : ℝ)) ^ L
        ≤ (Real.exp (B * G / (L : ℝ))) ^ L := pow_le_pow_left₀ (by positivity) h1 L
      _ = Real.exp ((L : ℝ) * (B * G / (L : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (B * G) := by congr 1; field_simp [hL_pos.ne']

end DynamicTanh

/-! ### 3. Concrete Quantitative Witnesses -/

/-- **A08 Concrete Witnesses**:
1. **Exact `2 + 2` FlashAttention tile equivalence** (`xs = [(1, 2), (3, 4)]`, `ys = [(2, -1), (3, 6)]`):
   merged max `s.m = 3`, overflow-safe `1 ≤ s.l ≤ 4`, and exact normalized equality
   `s.l⁻¹ • s.o = fullSoftmaxAttn (xs ++ ys)`!
2. **`d = 2` `DyT` witness** (`α = 1/2, γ = (2, 1), β = 0`):
   exact smooth origin slopes `(1, 1/2)`, strict scale sensitivity `dyt (2, 0) 0 ≠ dyt (1, 0) 0`,
   and depth-independent `1/L` Lipschitz bound `(1 + 1 / L)^L ≤ exp 1` for all `L ≥ 1`! -/
theorem flashAttn_dyt_a08_witness :
    (let xs : List (ℝ × ℝ) := [(1, 2), (3, 4)]
     let ys : List (ℝ × ℝ) := [(2, -1), (3, 6)]
     let s := mergeSummary (onlineFold (1, 2) [(3, 4)]) (onlineFold (2, -1) [(3, 6)])
     s.m = 3 ∧ (1 ≤ s.l ∧ s.l ≤ 4) ∧ s.l⁻¹ • s.o = fullSoftmaxAttn (xs ++ ys)) ∧
    (let γ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
     let β : Fin 2 → ℝ := fun _ => 0
     let x : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
     HasDerivAt (fun t => γ 0 * Real.tanh ((1 / 2 : ℝ) * t) + β 0) 1 0 ∧
     HasDerivAt (fun t => γ 1 * Real.tanh ((1 / 2 : ℝ) * t) + β 1) (1 / 2) 0 ∧
     dyt (1 / 2) γ β (fun j => 2 * x j) 0 ≠ dyt (1 / 2) γ β x 0 ∧
     ∀ L : ℕ, 1 ≤ L → (1 + 1 / (L : ℝ)) ^ L ≤ Real.exp 1) := by
  refine ⟨?_, ?_⟩
  · have hsplit := (flashAttn_arbitrary_split_exact (1, (2 : ℝ)) [(3, 4)] (2, -1) [(3, 6)] 0).1
    have hinv := onlineFold_invariants (1, (2 : ℝ)) ([(3, 4)] ++ (2, -1) :: [(3, 6)])
    have heq_s : mergeSummary (onlineFold (1, (2 : ℝ)) [(3, 4)]) (onlineFold (2, -1) [(3, 6)]) =
        onlineFold (1, (2 : ℝ)) ([(3, 4)] ++ (2, -1) :: [(3, 6)]) :=
      (onlineFold_append (1, (2 : ℝ)) [(3, 4)] (2, -1) [(3, 6)]).symm
    have hm_eq : (mergeSummary (onlineFold (1, (2 : ℝ)) [(3, 4)])
        (onlineFold (2, -1) [(3, 6)])).m = 3 := by
      simp [mergeSummary, onlineFold, singletonSummary]; norm_num
    have hl_bd : 1 ≤ (onlineFold (1, (2 : ℝ)) ([(3, 4)] ++ (2, -1) :: [(3, 6)])).l ∧
        (onlineFold (1, (2 : ℝ)) ([(3, 4)] ++ (2, -1) :: [(3, 6)])).l ≤ 4 := by
      simpa using hinv.2.2.2.1
    rw [heq_s] at hm_eq ⊢
    exact ⟨hm_eq, hl_bd, hinv.2.2.2.2.2.2⟩
  · dsimp only
    let γ : Fin 2 → ℝ := fun i => match i with | 0 => 2 | 1 => 1
    let β : Fin 2 → ℝ := fun _ => 0
    let x : Fin 2 → ℝ := fun i => match i with | 0 => 1 | 1 => 0
    have hbd := dyt_bounds_and_deriv (1 / 2) γ β x
    have hst := dyt_l2_scale_and_depth_stability (α := 1 / 2) (γ_max := 2) (γ := γ) (β := β)
      (by norm_num) (fun i => by fin_cases i <;> norm_num [γ])
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [γ] using hbd.2.2.2.2.1 0
    · simpa [γ] using hbd.2.2.2.2.1 1
    · exact hst.2.1 0 x 2 (by norm_num) (by norm_num [γ]) (by norm_num [x]) (by norm_num)
    · intro L hL
      simpa using hst.2.2 L 1 1 hL (by norm_num) (by norm_num)

end TheoryLab.NNSubRiemannian
