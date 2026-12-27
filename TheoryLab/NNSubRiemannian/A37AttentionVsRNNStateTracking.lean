import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# A37 (`A-6` | Level-2 Frontier): Permutation-Invariant Attention vs. Recurrent State-Tracking Separation

## Mathematical Intent
First module in the **Level-2 Expressivity, Circuit Complexity & Formal-Language Separations (`A-6`)**
frontier. We prove a sharp, non-asymptotic architectural separation between:
1. **Permutation-invariant / bounded-logit single-layer soft attention** (`perm_invariant_pooling_impossibility`,
   `bounded_logit_soft_attention_dilution`):
   - Any architecture factoring through a permutation-invariant summary (`pool (x ∘ π) = pool x`)
     cannot distinguish any swap of two distinct tokens (hence fails on non-commutative order tasks
     and parity/precedence functions differing under transposition).
   - Single-layer softmax self-attention `attn s v x = (∑ i, exp(s i) v(x i)) / (∑ i, exp(s i))`
     whose logits lie in a bounded range `[c, c + B]` and values satisfy `|v(·)| ≤ M` experiences
     exact **`O(M e^B / T)` sensitivity dilution** when any single token `i₀` is flipped (even when
     the flipped token changes its own logit within `[c, c + B]`!), with exact bound
     `|attn s_x v x - attn s_y v y| ≤ (3 * exp B - 1) * M / T` (reducing to `2 M / T` at uniform
     logits `B = 0`, where `|unifAttn v x - unifAttn v y| = |v (x i₀) - v (y i₀)| / T` is exact).
2. **Constant-state linear/matrix recurrences (multiplicative SSMs)** (`rnn_ssm_parity_zk_and_s3_state_tracking`):
   - **`ℤ₂` parity** (`1`-scalar state `h_{t+1} = (-1)^{x_t} h_t`): exact inductive tracking of
     `(-1)^(l.count true)`, associative parallel-scan homomorphism, and **length-independent exact
     separation `|parityRun l - parityRun l'| = 2`** on any single-bit flip.
   - **`ℤ_k` cyclic counter** (`ZMod k` state): exact inductive sum tracking, associative
     homomorphism, and exact `k`-periodicity.
   - **Non-Abelian `S₃` group word problem** (constant `3×3` permutation-matrix linear recurrence
     `H_{t+1} = permMat σ_t * H_t`): exact matrix homomorphism tracking `permMat (∏ σ_t)`,
     associative parallel-scan property, and exact discrimination of swapped strings `[s₀₁, s₁₂]`
     vs `[s₁₂, s₀₁]` where every permutation-invariant layer collapses identically.
3. **Concrete quantitative witnesses** (`attention_vs_rnn_a37_witness`):
   - `T = 100` parity flip: exact uniform attention shift `2/100 = 1/50` and `B = 1` soft-attention
     bound `(3 e - 1)/100 < 8/100` vs. exact RNN parity separation `2` (`100×` gap).
   - `S₃` swap `[s₀₁, s₁₂]` vs `[s₁₂, s₀₁]`: universal pooling collapse vs. exact matrix entry
     separation `1 ≠ 0` at `(0, 1)`.

## Honest Scope Note
This separates permutation-invariant pooling and single-layer bounded-logit soft attention from
constant-state input-dependent linear recurrences (multiplicative SSMs / matrix RNNs). It does
NOT formalize multi-layer causal Transformers with positional encodings and unbounded logits, nor
the open complexity-theoretic separation `TC⁰ ≠ NC¹`.
-/

noncomputable section

namespace TheoryLab.NNSubRiemannian.A37

open scoped BigOperators

/-- Uniform-logit position-free soft-attention readout over length `T`. -/
def unifAttn {T : ℕ} {α : Type*} (v : α → ℝ) (x : Fin T → α) : ℝ :=
  (∑ i : Fin T, v (x i)) / (T : ℝ)

/-- Single-layer softmax attention readout with logits `s : Fin T → ℝ` and value map `v`. -/
def softmaxAttn {T : ℕ} {α : Type*} (s : Fin T → ℝ) (v : α → ℝ) (x : Fin T → α) : ℝ :=
  (∑ i : Fin T, Real.exp (s i) * v (x i)) / (∑ i : Fin T, Real.exp (s i))

/-- Theorem 1 (Pooling Impossibility & Uniform Attention Exact Dilution):
Any function factoring through a permutation-invariant summary is blind to all token
permutations and in particular collapses every transposition of two distinct tokens.
Uniform-logit soft attention is strictly permutation-invariant and suffers exact `1/T`
dilution on any single-token flip. -/
theorem perm_invariant_pooling_impossibility
    {T : ℕ} {α β γ : Type*}
    (pool : (Fin T → α) → β) (read : β → γ)
    (hinv : ∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), pool (x ∘ π) = pool x) :
    (∀ (x : Fin T → α) (π : Equiv.Perm (Fin T)), read (pool (x ∘ π)) = read (pool x)) ∧
    (∀ (hT : 2 ≤ T) (a b : α), a ≠ b →
      ∀ (x : Fin T → α),
        x ⟨0, by omega⟩ = a → x ⟨1, by omega⟩ = b →
        let π := Equiv.swap (⟨0, by omega⟩ : Fin T) ⟨1, by omega⟩
        let x' := x ∘ π
        x' ⟨0, by omega⟩ = b ∧ x' ⟨1, by omega⟩ = a ∧
        x ≠ x' ∧ read (pool x) = read (pool x')) ∧
    (∀ (v : α → ℝ) (x : Fin T → α) (π : Equiv.Perm (Fin T)),
      unifAttn v (x ∘ π) = unifAttn v x) ∧
    (∀ (v : α → ℝ) (x y : Fin T → α) (i₀ : Fin T),
      (∀ i : Fin T, i ≠ i₀ → x i = y i) →
      |unifAttn v x - unifAttn v y| = |v (x i₀) - v (y i₀)| / (T : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x π
    rw [hinv x π]
  · intro hT a b hab x hx0 hx1
    set i0 : Fin T := ⟨0, by omega⟩
    set i1 : Fin T := ⟨1, by omega⟩
    set π := Equiv.swap i0 i1
    set x' := x ∘ π
    refine ⟨?_, ?_, ?_, ?_⟩
    · change x (Equiv.swap i0 i1 i0) = b
      rw [Equiv.swap_apply_left, hx1]
    · change x (Equiv.swap i0 i1 i1) = a
      rw [Equiv.swap_apply_right, hx0]
    · intro hEq
      have h0 : x i0 = x' i0 := congrArg (fun f => f i0) hEq
      have h0' : x' i0 = b := by
        change x (Equiv.swap i0 i1 i0) = b
        rw [Equiv.swap_apply_left, hx1]
      exact hab (hx0.symm.trans (h0.trans h0'))
    · exact congrArg read (hinv x π).symm
  · intro v x π
    unfold unifAttn
    congr 1
    exact Fintype.sum_equiv π (fun i => v (x (π i))) (fun j => v (x j)) (fun _ => rfl)
  · intro v x y i₀ hagree
    unfold unifAttn
    have hsub : (∑ i : Fin T, v (x i)) - (∑ i : Fin T, v (y i)) = v (x i₀) - v (y i₀) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single i₀ ?_ ?_
      · intro i _ hi
        rw [hagree i hi, sub_self]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    rw [← sub_div, hsub, abs_div, Nat.abs_cast]

/-- Theorem 2 (Bounded-Logit Single-Layer Soft-Attention `O(M e^B / T)` Dilution):
For ANY length `T ≥ 1`, ANY two inputs `x, y : Fin T → α` differing at most at one index `i₀`,
ANY value map bounded by `|v(·)| ≤ M`, and ANY two logit vectors `s_x, s_y` contained in a
common interval `[c, c + B]` (with `s_x i = s_y i` for `i ≠ i₀`, allowing the flipped token
to alter its own logit!), the softmax attention output shifts by at most `(3 e^B - 1) M / T`
and the total variation of attention weights is at most `2 (e^B - 1) / T`. -/
theorem bounded_logit_soft_attention_dilution
    {T : ℕ} (hT : 0 < T) {α : Type*}
    (s_x s_y : Fin T → ℝ) (v : α → ℝ) (x y : Fin T → α)
    (i₀ : Fin T) (c B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hagree_x : ∀ i : Fin T, i ≠ i₀ → x i = y i)
    (hagree_s : ∀ i : Fin T, i ≠ i₀ → s_x i = s_y i)
    (hsx_lo : ∀ i : Fin T, c ≤ s_x i) (hsx_hi : ∀ i : Fin T, s_x i ≤ c + B)
    (hsy_lo : ∀ i : Fin T, c ≤ s_y i) (hsy_hi : ∀ i : Fin T, s_y i ≤ c + B)
    (hv_bound : ∀ a : α, |v a| ≤ M) :
    let wx := fun i => Real.exp (s_x i) / ∑ j : Fin T, Real.exp (s_x j)
    let wy := fun i => Real.exp (s_y i) / ∑ j : Fin T, Real.exp (s_y j)
    (∑ i : Fin T, |wx i - wy i|) ≤ 2 * (Real.exp B - 1) / (T : ℝ) ∧
    |softmaxAttn s_x v x - softmaxAttn s_y v y| ≤ (3 * Real.exp B - 1) * M / (T : ℝ) := by
  intro wx wy
  set ax := fun i : Fin T => Real.exp (s_x i)
  set ay := fun i : Fin T => Real.exp (s_y i)
  set Zx := ∑ j : Fin T, ax j
  set Zy := ∑ j : Fin T, ay j
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hZx_ge : (T : ℝ) * Real.exp c ≤ Zx := by
    calc (T : ℝ) * Real.exp c = ∑ _j : Fin T, Real.exp c := by simp
      _ ≤ ∑ j : Fin T, ax j := Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (hsx_lo j)
  have hZy_ge : (T : ℝ) * Real.exp c ≤ Zy := by
    calc (T : ℝ) * Real.exp c = ∑ _j : Fin T, Real.exp c := by simp
      _ ≤ ∑ j : Fin T, ay j := Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr (hsy_lo j)
  have hZx_pos : 0 < Zx := lt_of_lt_of_le (mul_pos hT_pos (Real.exp_pos c)) hZx_ge
  have hZy_pos : 0 < Zy := lt_of_lt_of_le (mul_pos hT_pos (Real.exp_pos c)) hZy_ge
  have hexp_hi_x : ax i₀ ≤ Real.exp c * Real.exp B := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hsx_hi i₀)
  have hexp_hi_y : ay i₀ ≤ Real.exp c * Real.exp B := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (hsy_hi i₀)
  have hexp_lo_x : Real.exp c ≤ ax i₀ := Real.exp_le_exp.mpr (hsx_lo i₀)
  have hexp_lo_y : Real.exp c ≤ ay i₀ := Real.exp_le_exp.mpr (hsy_lo i₀)
  have hwx_i0 : wx i₀ ≤ Real.exp B / (T : ℝ) := by
    change ax i₀ / Zx ≤ Real.exp B / (T : ℝ)
    rw [div_le_div_iff₀ hZx_pos hT_pos]
    calc ax i₀ * (T : ℝ) ≤ (Real.exp c * Real.exp B) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_hi_x hT_pos.le
      _ = Real.exp B * ((T : ℝ) * Real.exp c) := by ring
      _ ≤ Real.exp B * Zx := mul_le_mul_of_nonneg_left hZx_ge (Real.exp_pos B).le
  have hwy_i0 : wy i₀ ≤ Real.exp B / (T : ℝ) := by
    change ay i₀ / Zy ≤ Real.exp B / (T : ℝ)
    rw [div_le_div_iff₀ hZy_pos hT_pos]
    calc ay i₀ * (T : ℝ) ≤ (Real.exp c * Real.exp B) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_hi_y hT_pos.le
      _ = Real.exp B * ((T : ℝ) * Real.exp c) := by ring
      _ ≤ Real.exp B * Zy := mul_le_mul_of_nonneg_left hZy_ge (Real.exp_pos B).le
  have hdiff_Z : |Zy - Zx| ≤ Real.exp c * (Real.exp B - 1) := by
    have hZeq : Zy - Zx = ay i₀ - ax i₀ := by
      change (∑ j : Fin T, ay j) - (∑ j : Fin T, ax j) = ay i₀ - ax i₀
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single i₀ ?_ (fun h => absurd (Finset.mem_univ i₀) h)
      intro j _ hj
      change Real.exp (s_y j) - Real.exp (s_x j) = 0
      rw [hagree_s j hj, sub_self]
    rw [hZeq, abs_le]
    constructor <;> linarith
  have hdiff_Z_div : |Zy - Zx| / Zy ≤ (Real.exp B - 1) / (T : ℝ) := by
    rw [div_le_div_iff₀ hZy_pos hT_pos]
    have hB1 : 0 ≤ Real.exp B - 1 := by linarith [Real.one_le_exp hB]
    calc |Zy - Zx| * (T : ℝ) ≤ (Real.exp c * (Real.exp B - 1)) * (T : ℝ) :=
            mul_le_mul_of_nonneg_right hdiff_Z hT_pos.le
      _ = (Real.exp B - 1) * ((T : ℝ) * Real.exp c) := by ring
      _ ≤ (Real.exp B - 1) * Zy := mul_le_mul_of_nonneg_left hZy_ge hB1
  have hsum_wx : ∑ i : Fin T, wx i = 1 := by
    change ∑ i : Fin T, ax i / Zx = 1
    rw [← Finset.sum_div]; exact div_self hZx_pos.ne'
  have hsum_wy : ∑ i : Fin T, wy i = 1 := by
    change ∑ i : Fin T, ay i / Zy = 1
    rw [← Finset.sum_div]; exact div_self hZy_pos.ne'
  have hsum_other_le : ∑ i ∈ Finset.univ.erase i₀, |wx i - wy i| ≤ (Real.exp B - 1) / (T : ℝ) := by
    have hterm : ∀ i ∈ Finset.univ.erase i₀, |wx i - wy i| = wx i * (|Zy - Zx| / Zy) := by
      intro i hi
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hax_eq : ax i = ay i := congrArg Real.exp (hagree_s i hne)
      have hrew : wx i - wy i = wx i * ((Zy - Zx) / Zy) := by
        change ax i / Zx - ay i / Zy = (ax i / Zx) * ((Zy - Zx) / Zy)
        rw [hax_eq]; field_simp [hZx_pos.ne', hZy_pos.ne']
      rw [hrew, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZx_pos.le),
        abs_div, abs_of_pos hZy_pos]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hfrac_le : ∑ i ∈ Finset.univ.erase i₀, wx i ≤ 1 := by
      calc ∑ i ∈ Finset.univ.erase i₀, wx i ≤ ∑ i : Fin T, wx i :=
              Finset.sum_le_univ_sum_of_nonneg (fun i => div_nonneg (Real.exp_pos _).le hZx_pos.le)
        _ = 1 := hsum_wx
    calc (∑ i ∈ Finset.univ.erase i₀, wx i) * (|Zy - Zx| / Zy)
        ≤ 1 * (|Zy - Zx| / Zy) :=
          mul_le_mul_of_nonneg_right hfrac_le (div_nonneg (abs_nonneg _) hZy_pos.le)
      _ = |Zy - Zx| / Zy := one_mul _
      _ ≤ (Real.exp B - 1) / (T : ℝ) := hdiff_Z_div
  have hw_i0_diff : |wx i₀ - wy i₀| ≤ (Real.exp B - 1) / (T : ℝ) := by
    have hzero : (wx i₀ - wy i₀) + ∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun i => wx i - wy i) (Finset.mem_univ i₀),
        Finset.sum_sub_distrib, hsum_wx, hsum_wy, sub_self]
    have heq : wx i₀ - wy i₀ = -(∑ i ∈ Finset.univ.erase i₀, (wx i - wy i)) := by linarith
    rw [heq, abs_neg]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hsum_other_le
  constructor
  · rw [← Finset.add_sum_erase Finset.univ (fun i => |wx i - wy i|) (Finset.mem_univ i₀)]
    calc |wx i₀ - wy i₀| + ∑ i ∈ Finset.univ.erase i₀, |wx i - wy i|
        ≤ (Real.exp B - 1) / (T : ℝ) + (Real.exp B - 1) / (T : ℝ) := add_le_add hw_i0_diff hsum_other_le
      _ = 2 * (Real.exp B - 1) / (T : ℝ) := by ring
  · have hattn_eq :
        softmaxAttn s_x v x - softmaxAttn s_y v y =
        (wx i₀ * v (x i₀) - wy i₀ * v (y i₀)) +
        ∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) * v (y i) := by
      have hx_rew : softmaxAttn s_x v x = ∑ i : Fin T, wx i * v (x i) := by
        unfold softmaxAttn
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ax i * v (x i) / Zx = (ax i / Zx) * v (x i); ring
      have hy_rew : softmaxAttn s_y v y = ∑ i : Fin T, wy i * v (y i) := by
        unfold softmaxAttn
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ay i * v (y i) / Zy = (ay i / Zy) * v (y i); ring
      rw [hx_rew, hy_rew, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase Finset.univ (fun i => wx i * v (x i) - wy i * v (y i)) (Finset.mem_univ i₀)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hagree_x i (Finset.ne_of_mem_erase hi)]; ring
    rw [hattn_eq]
    have hhead : |wx i₀ * v (x i₀) - wy i₀ * v (y i₀)| ≤ 2 * Real.exp B * M / (T : ℝ) := by
      calc |wx i₀ * v (x i₀) - wy i₀ * v (y i₀)|
          ≤ |wx i₀ * v (x i₀)| + |wy i₀ * v (y i₀)| := abs_sub _ _
        _ = wx i₀ * |v (x i₀)| + wy i₀ * |v (y i₀)| := by
            rw [abs_mul, abs_mul,
              abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZx_pos.le),
              abs_of_nonneg (div_nonneg (Real.exp_pos _).le hZy_pos.le)]
        _ ≤ wx i₀ * M + wy i₀ * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hv_bound _) (div_nonneg (Real.exp_pos _).le hZx_pos.le))
              (mul_le_mul_of_nonneg_left (hv_bound _) (div_nonneg (Real.exp_pos _).le hZy_pos.le))
        _ = (wx i₀ + wy i₀) * M := by ring
        _ ≤ (Real.exp B / (T : ℝ) + Real.exp B / (T : ℝ)) * M :=
            mul_le_mul_of_nonneg_right (add_le_add hwx_i0 hwy_i0) hM
        _ = 2 * Real.exp B * M / (T : ℝ) := by ring
    have htail : |∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) * v (y i)| ≤ (Real.exp B - 1) * M / (T : ℝ) := by
      calc |∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) * v (y i)|
          ≤ ∑ i ∈ Finset.univ.erase i₀, |(wx i - wy i) * v (y i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.erase i₀, |wx i - wy i| * |v (y i)| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, |wx i - wy i| * M :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_bound _) (abs_nonneg _)
        _ = (∑ i ∈ Finset.univ.erase i₀, |wx i - wy i|) * M := by rw [← Finset.sum_mul]
        _ ≤ ((Real.exp B - 1) / (T : ℝ)) * M := mul_le_mul_of_nonneg_right hsum_other_le hM
        _ = (Real.exp B - 1) * M / (T : ℝ) := by ring
    calc |(wx i₀ * v (x i₀) - wy i₀ * v (y i₀)) + ∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) * v (y i)|
        ≤ |wx i₀ * v (x i₀) - wy i₀ * v (y i₀)| +
          |∑ i ∈ Finset.univ.erase i₀, (wx i - wy i) * v (y i)| := abs_add_le _ _
      _ ≤ 2 * Real.exp B * M / (T : ℝ) + (Real.exp B - 1) * M / (T : ℝ) := add_le_add hhead htail
      _ = (3 * Real.exp B - 1) * M / (T : ℝ) := by ring

/-- 1-scalar multiplicative recurrence (diagonal linear SSM) for `ℤ₂` parity. -/
def parityStep (h : ℝ) (b : Bool) : ℝ := if b then -h else h

/-- Running `ℤ₂` parity automaton from initial state `h₀`. -/
def parityFrom (h₀ : ℝ) (l : List Bool) : ℝ := l.foldl parityStep h₀

/-- `ℤ₂` parity automaton initialized at `1`. -/
def parityRun (l : List Bool) : ℝ := parityFrom 1 l

/-- Running `ℤ_k` modular-addition automaton over `ZMod k`. -/
def modRun (k : ℕ) (l : List (ZMod k)) : ZMod k := l.foldl (· + ·) 0

/-- Exact `3×3` permutation-matrix linear representation of `S₃ = Equiv.Perm (Fin 3)`. -/
def permMat (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if σ j = i then 1 else 0

/-- Constant-state `3×3` matrix linear recurrence (multiplicative SSM) tracking `S₃`. -/
def s3From (H₀ : Matrix (Fin 3) (Fin 3) ℝ) (l : List (Equiv.Perm (Fin 3))) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  l.foldl (fun H σ => permMat σ * H) H₀

/-- `S₃` state-tracking recurrence initialized at `I₃`. -/
def s3Run (l : List (Equiv.Perm (Fin 3))) : Matrix (Fin 3) (Fin 3) ℝ := s3From 1 l

private lemma parityFrom_scale (h₀ : ℝ) (l : List Bool) :
    parityFrom h₀ l = h₀ * parityRun l := by
  induction l generalizing h₀ with
  | nil => simp [parityFrom, parityRun]
  | cons b t ih =>
    cases b with
    | false =>
      change parityFrom h₀ t = h₀ * parityFrom 1 t
      exact ih h₀
    | true =>
      change parityFrom (-h₀) t = h₀ * parityFrom (-1) t
      rw [ih (-h₀), ih (-1)]; ring

private lemma parityRun_eq_neg_one_pow (l : List Bool) :
    parityRun l = (-1 : ℝ) ^ (l.count true) := by
  induction l with
  | nil => simp [parityRun, parityFrom]
  | cons b t ih =>
    cases b with
    | false =>
      change parityFrom 1 t = (-1 : ℝ) ^ ((false :: t).count true)
      simpa [parityRun] using ih
    | true =>
      change parityFrom (-1) t = (-1 : ℝ) ^ ((true :: t).count true)
      rw [parityFrom_scale, ih, List.count_cons_self, pow_succ]
      ring

private lemma modFrom_eq_add_sum (k : ℕ) (h₀ : ZMod k) (l : List (ZMod k)) :
    l.foldl (· + ·) h₀ = h₀ + l.sum := by
  induction l generalizing h₀ with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons, ih]
    ring

private lemma permMat_one : permMat (1 : Equiv.Perm (Fin 3)) = 1 := by
  ext i j
  simp [permMat, Matrix.one_apply, eq_comm]

private lemma permMat_mul (σ τ : Equiv.Perm (Fin 3)) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  ext i j
  simp only [permMat, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma s3From_eq (H₀ : Matrix (Fin 3) (Fin 3) ℝ) (l : List (Equiv.Perm (Fin 3))) :
    s3From H₀ l = s3Run l * H₀ := by
  induction l generalizing H₀ with
  | nil => simp [s3From, s3Run]
  | cons σ t ih =>
    change s3From (permMat σ * H₀) t = s3From (permMat σ * 1) t * H₀
    rw [ih (permMat σ * H₀), ih (permMat σ * 1), mul_one, Matrix.mul_assoc]

private lemma s3From_eq_permMat (g₀ : Equiv.Perm (Fin 3)) (l : List (Equiv.Perm (Fin 3))) :
    s3From (permMat g₀) l = permMat (l.foldl (fun g σ => σ * g) g₀) := by
  induction l generalizing g₀ with
  | nil => rfl
  | cons σ t ih =>
    change s3From (permMat σ * permMat g₀) t = permMat (t.foldl (fun g τ => τ * g) (σ * g₀))
    rw [← permMat_mul]
    exact ih (σ * g₀)

/-- Theorem 3 (Constant-State Recurrent / Multiplicative-SSM State Tracking):
1. `ℤ₂` parity is tracked exactly by a `1`-scalar multiplicative recurrence with parallel-scan
   associativity and **length-independent exact separation `|parityRun l - parityRun l'| = 2`**
   under any single-bit flip (contrasting with `O(1/T)` soft-attention dilution).
2. `ℤ_k` cyclic modular counting is tracked exactly by a `1`-element `ZMod k` recurrence with
   exact `k`-periodicity.
3. Non-Abelian `S₃` group word tracking is solved exactly by a constant `3×3` permutation-matrix
   linear recurrence with exact homomorphism and parallel-scan associativity, cleanly separating
   swapped words `[s₀₁, s₁₂]` and `[s₁₂, s₀₁]`. -/
theorem rnn_ssm_parity_zk_and_s3_state_tracking :
    (∀ l : List Bool, parityRun l = (-1 : ℝ) ^ (l.count true) ∧ |parityRun l| = 1) ∧
    (∀ l₁ l₂ : List Bool, parityRun (l₁ ++ l₂) = parityRun l₁ * parityRun l₂) ∧
    (∀ (l₁ l₂ : List Bool) (b : Bool),
      |parityRun (l₁ ++ b :: l₂) - parityRun (l₁ ++ (!b) :: l₂)| = 2) ∧
    (∀ (k : ℕ) (l : List (ZMod k)), modRun k l = l.sum) ∧
    (∀ (k : ℕ), modRun k (List.replicate k (1 : ZMod k)) = 0) ∧
    (∀ l : List (Equiv.Perm (Fin 3)),
      s3Run l = permMat (l.foldl (fun g σ => σ * g) 1)) ∧
    (∀ l₁ l₂ : List (Equiv.Perm (Fin 3)), s3Run (l₁ ++ l₂) = s3Run l₂ * s3Run l₁) ∧
    (s3Run [Equiv.swap 0 1, Equiv.swap 1 2] ≠ s3Run [Equiv.swap 1 2, Equiv.swap 0 1]) := by
  have hpar_append : ∀ l₁ l₂ : List Bool, parityRun (l₁ ++ l₂) = parityRun l₁ * parityRun l₂ := by
    intro l₁ l₂
    simp only [parityRun, parityFrom, List.foldl_append]
    exact parityFrom_scale _ l₂
  refine ⟨?_, hpar_append, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    refine ⟨parityRun_eq_neg_one_pow l, ?_⟩
    rw [parityRun_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]
  · intro l₁ l₂ b
    rw [hpar_append, hpar_append]
    have hcons : parityRun (b :: l₂) = -parityRun ((!b) :: l₂) := by
      cases b with
      | false =>
        change parityFrom 1 l₂ = -parityFrom (-1) l₂
        rw [parityFrom_scale (-1) l₂]; simp [parityRun, parityFrom]
      | true =>
        change parityFrom (-1) l₂ = -parityFrom 1 l₂
        rw [parityFrom_scale (-1) l₂]; simp [parityRun, parityFrom]
    rw [hcons]
    have habs1 : |parityRun l₁| = 1 := by
      rw [parityRun_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]
    have habs2 : |parityRun ((!b) :: l₂)| = 1 := by
      rw [parityRun_eq_neg_one_pow, abs_pow, abs_neg, abs_one, one_pow]
    calc |parityRun l₁ * (-parityRun ((!b) :: l₂)) - parityRun l₁ * parityRun ((!b) :: l₂)|
        = |(-2 : ℝ) * (parityRun l₁ * parityRun ((!b) :: l₂))| := by ring_nf
      _ = 2 * (|parityRun l₁| * |parityRun ((!b) :: l₂)|) := by
          rw [abs_mul, abs_mul]; norm_num
      _ = 2 := by rw [habs1, habs2]; norm_num
  · intro k l
    unfold modRun
    rw [modFrom_eq_add_sum, zero_add]
  · intro k
    unfold modRun
    rw [modFrom_eq_add_sum, zero_add, List.sum_replicate, nsmul_eq_mul, mul_one,
      ZMod.natCast_self]
  · intro l
    unfold s3Run
    rw [← permMat_one]
    exact s3From_eq_permMat 1 l
  · intro l₁ l₂
    unfold s3Run
    simp only [s3From, List.foldl_append]
    exact s3From_eq _ l₂
  · intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    simp only [s3Run, s3From, List.foldl_cons, List.foldl_nil, mul_one, ← permMat_mul, permMat,
      Equiv.Perm.mul_apply] at h01
    have hL : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hR : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    simp [hL, hR] at h01

/-- Theorem 4 (Concrete Separation Witnesses for `A37`):
1. **`T = 100` Parity Flip Separation**: flipping token `0` in an all-`false` string of length `100`
   (values `false ↦ 1, true ↦ -1`) shifts uniform-logit soft attention by exact **`2 / 100 = 1 / 50`**
   and bounded-logit (`B = 1`) soft attention by at most `(3 e - 1) / 100 < 8 / 100`, while
   `1`-scalar `parityRun` separates the exact same pair by **`2`** (`100×` uniform-attention gap).
2. **Non-Abelian `S₃` Transposition Witness**: `x = ![swap 0 1, swap 1 2]` vs. `y = ![swap 1 2, swap 0 1]`
   are swapped permutations, so EVERY permutation-invariant pooling layer outputs `f x = f y`,
   whereas `3×3` matrix recurrence `s3Run` yields `1` vs. `0` at entry `(0, 1)`. -/
theorem attention_vs_rnn_a37_witness :
    let v : Bool → ℝ := fun b => if b then -1 else 1
    let x100 : Fin 100 → Bool := fun _ => false
    let y100 : Fin 100 → Bool := fun i => if i = 0 then true else false
    (|unifAttn v x100 - unifAttn v y100| = 1 / 50) ∧
    (∀ (sx sy : Fin 100 → ℝ),
      (∀ i : Fin 100, i ≠ 0 → sx i = sy i) →
      (∀ i : Fin 100, 0 ≤ sx i ∧ sx i ≤ 1) →
      (∀ i : Fin 100, 0 ≤ sy i ∧ sy i ≤ 1) →
      |softmaxAttn sx v x100 - softmaxAttn sy v y100| ≤ (3 * Real.exp 1 - 1) / 100 ∧
      (3 * Real.exp 1 - 1) / 100 < 8 / 100) ∧
    (|parityRun (List.replicate 100 false) - parityRun (true :: List.replicate 99 false)| = 2) ∧
    (let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
     (∀ {β γ : Type*} (pool : (Fin 2 → Equiv.Perm (Fin 3)) → β) (read : β → γ),
       (∀ (z : Fin 2 → Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 2)), pool (z ∘ π) = pool z) →
       read (pool ![s01, s12]) = read (pool ![s12, s01])) ∧
     s3Run [s01, s12] 0 1 = 1 ∧
     s3Run [s12, s01] 0 1 = 0) := by
  intro v x100 y100
  have hv_le : ∀ b : Bool, |v b| ≤ 1 := by intro b; cases b <;> norm_num [v]
  have hagree : ∀ i : Fin 100, i ≠ 0 → x100 i = y100 i := by
    intro i hi; simp [x100, y100, hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (perm_invariant_pooling_impossibility (fun _ : Fin 100 → Bool => ()) id
      (fun _ _ => rfl)).2.2.2 v x100 y100 0 hagree
    rw [h]
    simp [v, x100, y100]
    norm_num
  · intro sx sy hags hsx hsy
    have h := (bounded_logit_soft_attention_dilution (by norm_num : 0 < 100) sx sy v x100 y100
      0 0 1 1 (by norm_num) (by norm_num) hagree hags
      (fun i => (hsx i).1) (fun i => by linarith [(hsx i).2])
      (fun i => (hsy i).1) (fun i => by linarith [(hsy i).2]) hv_le).2
    refine ⟨by simpa using h, ?_⟩
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    linarith
  · have h := (rnn_ssm_parity_zk_and_s3_state_tracking).2.2.1 [] (List.replicate 99 false) false
    have hrep : (false :: List.replicate 99 false) = List.replicate 100 false := rfl
    simpa [hrep] using h
  · intro s01 s12
    refine ⟨?_, ?_, ?_⟩
    · intro β γ pool read hinv
      have hswap : (![s01, s12] : Fin 2 → Equiv.Perm (Fin 3)) ∘ Equiv.swap 0 1 = ![s12, s01] := by
        funext i; fin_cases i <;> rfl
      rw [← hswap]
      exact congrArg read (hinv ![s01, s12] (Equiv.swap 0 1)).symm
    · simp only [s3Run, s3From, List.foldl_cons, List.foldl_nil, mul_one, ← permMat_mul, permMat,
        Equiv.Perm.mul_apply]
      have hL : s12 (s01 1) = 0 := by decide
      simp [hL]
    · simp only [s3Run, s3From, List.foldl_cons, List.foldl_nil, mul_one, ← permMat_mul, permMat,
        Equiv.Perm.mul_apply]
      have hR : s01 (s12 1) = 2 := by decide
      simp [hR]

end TheoryLab.NNSubRiemannian.A37
