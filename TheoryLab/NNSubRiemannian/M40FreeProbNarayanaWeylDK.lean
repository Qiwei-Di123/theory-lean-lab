import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M36SpikedRMTAndBBP

/-!
# M40 (`M-6` | Level-2 Deepening toward `SOLID`: Random Matrix Theory & Free Probability Macro-Laws):
# Wigner Semicircle / Catalan & Free Additive Convolution, Marchenko–Pastur / Narayana Moments
# Connected to `M36.mpStieltjes`, and Weyl / Rank-`r` Interlacing / Davis–Kahan `sin Θ` Stability

Deepens the Level-2 Random Matrix Theory frontier (`M-6`), connecting directly to `M36.mpStieltjes`
and establishing three foundational RMT / free-probability pillars:

1. **Wigner Semicircle Moments, Catalan Closed Form, Stieltjes Law & Free Additive Convolution**:
   - Exact Catalan sequence `cat k` proved via prefix-reflection bijection on Dyck paths
     (`allDyck k`): exact Segner recurrence `cat (k + 1) = ∑_{j=0}^{k} cat j * cat (k - j)`,
     closed form `(k + 1) * cat k = C(2k, k)` and `k! * (k + 1)! * cat k = (2k)!`, and odd
     semicircle moments `0`.
   - Exact semicircle Stieltjes transforms for any variance `v > 0` and `z > 2√v`:
     - Positive-tail convention `scStieltjesVar v z = (z - √(z² - 4v)) / (2v) = ∫ dρ_v(x)/(z - x)`
       satisfies `v * G² - z * G + 1 = 0`, exact `HasDerivAt`, inverse `K(w) = v w + 1/w`, and
       linear R-transform `R_v(w) = v w`.
     - Negative-tail convention `scStieltjesNeg z = (-z + √(z² - 4)) / 2 = -scStieltjesVar 1 z`
       satisfies `G² + z * G + 1 = 0` (documenting the sign difference from the informal prompt,
       where `z = 5/2` gives `-1/2` for the negative convention vs `+1/2` for the positive tail).
     - Exact free additive convolution additivity `R_{v₁}(w) + R_{v₂}(w) = R_{v₁ + v₂}(w)` (variance
       additivity `κ₂(S(v₁) ⊞ S(v₂)) = v₁ + v₂`, vanishing higher free cumulants) and exact
       finite-truncation remainder cancellation for `scTrunc K z = ∑_{j=0}^K C_j z^{-(2j+1)}`.

2. **Marchenko–Pastur Exact Narayana Moments, `M36.mpStieltjes` Bridge & Transpose Duality**:
   - Exact Narayana numbers `narayana n s = C(n + 1, s + 1) * C(n + 1, s) / (n + 1)` proved via
     a prefix-difference reflection involution on pairs of subsets `(A, B) ⊆ Fin n × Fin n` to
     equal `C(n, s)² - badCount n s` and satisfy exact divisibility `(n + 1) ∣ C(n + 1, s) * C(n + 1, s + 1)`.
   - Exact first-return decomposition proves `mpMoment γ k` (defined from Narayana polynomials for
     `k ≥ 1`, `mpMoment γ 0 = 1`) obeys the exact quadratic Stieltjes moment recurrence
     `mpMoment γ (k + 1) = γ * ∑_{j=0}^k mpMoment γ j * mpMoment γ (k - j) - (γ - 1) * mpMoment γ k`.
   - Exact bridge to `M36.mpStieltjes`: proves `γ * z * s² - (z + γ - 1) * s + 1 = 0` (noting the
     sign fix relative to the informal prompt's `+ (z + γ - 1)`!), exact R-transform inversion
     `mpR γ w = 1 / (1 - γ w)` (`κ_n = γ^{n-1}`) with `M36.mpStieltjes γ (1/w + mpR γ w) = w`,
     exact truncated moment-series cancellation through order `z^{-K}`, `mpMoment 1 k = cat k`,
     exact transpose duality `γ^{k-1} * mpMoment γ⁻¹ k = mpMoment γ k`, and exact mean `1`,
     variance `γ`, third central moment `γ²`, skewness `√γ`, and excess ratio `γ² / γ = γ`.

3. **Exact Weyl Eigenvalue Stability, Rank-`r` Interlacing & Operator-Norm Davis–Kahan `sin Θ`**:
   - Self-contained sorted orthogonal eigenbasis theorem (`exists_sorted_orth_eigen`) for any real
     symmetric `n × n` matrix via inversion-minimizing permutations.
   - Dimension-counting pigeonhole proof of two-sided Weyl stability `|lamB k - lamA k| ≤ M`
     under `OpBound E M` (and bridge from `SpecLe E M`), PSD monotonicity, exact rank-`r`
     interlacing `lamA k ≤ lamB k ≤ lamA (k + r)`, and multi-spike outlier count lower bound
     (`∀ k ≥ n - r, lamB k > μ`).
   - Exact operator-norm **Davis–Kahan `sin Θ` theorem** with sharp constant `1` (NO `√r` factor,
     NO integrals — proved via the exact shifted-resolvent iteration `X = R Q⁻¹ + P X Q⁻¹`!):
     for arbitrary dimensions `(n, r, s)`, orthonormal invariant blocks `U` (`A U = U Λ₁`,
     eigenvalues `≤ a`) and `V` (`B V = V Λ₂`, eigenvalues `≥ a + Δ`, `Δ > 0`),
     `‖Uᵀ V‖_op ≤ ‖Uᵀ E V‖_op / Δ ≤ ‖E‖_op / Δ`, plus symmetric upper-block version and exact
     `‖Uᵀ V‖_F ≤ ‖Uᵀ E V‖_F / Δ` two-sided-gap Frobenius bound.

4. **Exact Concrete Witnesses (`free_prob_narayana_weyl_dk_m40_witness`)**:
   - Catalan `C_0..C_4 = (1, 1, 2, 5, 14)` and closed forms.
   - Semicircle Stieltjes at `z = 5/2`: positive `+1/2` (`G² - zG + 1 = 0`) & negative `-1/2` (`G² + zG + 1 = 0`).
   - MP moments at `γ = 1/2`: `m_1 = 1, m_2 = 3/2, m_3 = 11/4, m_4 = 45/8`, duality `2 * (1/2)^2 * m_3(2) = m_3(1/2)`,
     and `M36.mpStieltjes 1 (9/2) = 1/3` with R-transform `1/(1 - 1/3) = 3/2`, `3 + 3/2 = 9/2`.
   - `2×2` Weyl exact sharpness (`A = diag(0, 3), E = diag(2, 2)`) and Davis–Kahan exact `=` sharpness
     (`A = diag(1, 0), E = ![[-1/2, 1/2], [1/2, 1/2]]`, `‖E‖_op = 1/√2`, `Δ = 1`, `|sin θ| = 1/√2`!).
-/

namespace TheoryLab.NNSubRiemannian.M40

open Matrix BigOperators Filter Topology
open scoped Classical

/-! ### Section 1A: Prefix-Difference Helpers & Catalan / Dyck-Path Bijection -/

private def prefDiff {n : ℕ} (A B : Finset (Fin n)) (m : ℕ) : ℤ :=
  ((B.filter fun i => i.val < m).card : ℤ) - ((A.filter fun i => i.val < m).card : ℤ)

private lemma prefDiff_zero {n : ℕ} (A B : Finset (Fin n)) : prefDiff A B 0 = 0 := by
  simp [prefDiff]

private lemma prefDiff_self {n : ℕ} (A B : Finset (Fin n)) :
    prefDiff A B n = (B.card : ℤ) - (A.card : ℤ) := by
  have hA : (A.filter fun i : Fin n => i.val < n) = A := Finset.filter_true_of_mem fun i _ => i.isLt
  have hB : (B.filter fun i : Fin n => i.val < n) = B := Finset.filter_true_of_mem fun i _ => i.isLt
  simp [prefDiff, hA, hB]

private lemma card_filter_lt_succ {n : ℕ} (S : Finset (Fin n)) {m : ℕ} (hm : m < n) :
    (S.filter fun i => i.val < m + 1).card =
      (S.filter fun i => i.val < m).card + if ⟨m, hm⟩ ∈ S then 1 else 0 := by
  let j : Fin n := ⟨m, hm⟩
  by_cases hj : j ∈ S
  · have heq : (S.filter fun i => i.val < m + 1) = insert j (S.filter fun i => i.val < m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, j, Fin.ext_iff]
      constructor
      · rintro ⟨hi, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact Or.inr ⟨hi, h⟩
        · exact Or.inl h
      · rintro (rfl | ⟨hi, hlt⟩)
        · exact ⟨hj, Nat.lt_succ_self _⟩
        · exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
    have hnot : j ∉ S.filter fun i => i.val < m := by simp [j]
    rw [heq, Finset.card_insert_of_notMem hnot, if_pos hj]
  · have heq : (S.filter fun i => i.val < m + 1) = S.filter fun i => i.val < m := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
        · exact ⟨hi, h⟩
        · exfalso; apply hj
          have : i = j := Fin.ext h
          exact this ▸ hi
      · rintro ⟨hi, hlt⟩
        exact ⟨hi, Nat.lt_succ_of_lt hlt⟩
    rw [heq, if_neg hj, add_zero]

private lemma prefDiff_succ {n : ℕ} (A B : Finset (Fin n)) {m : ℕ} (hm : m < n) :
    prefDiff A B (m + 1) =
      prefDiff A B m + (if ⟨m, hm⟩ ∈ B then (1 : ℤ) else 0) -
        (if ⟨m, hm⟩ ∈ A then (1 : ℤ) else 0) := by
  unfold prefDiff
  rw [card_filter_lt_succ B hm, card_filter_lt_succ A hm]
  split_ifs <;> push_cast <;> ring

private def dyckDiff {n : ℕ} (A : Finset (Fin n)) (m : ℕ) : ℤ :=
  2 * ((A.filter fun i => i.val < m).card : ℤ) - (m : ℤ)

private lemma dyckDiff_zero {n : ℕ} (A : Finset (Fin n)) : dyckDiff A 0 = 0 := by
  simp [dyckDiff]

private lemma dyckDiff_self {n : ℕ} (A : Finset (Fin n)) :
    dyckDiff A n = 2 * (A.card : ℤ) - (n : ℤ) := by
  have hA : (A.filter fun i : Fin n => i.val < n) = A := Finset.filter_true_of_mem fun i _ => i.isLt
  simp [dyckDiff]

private lemma dyckDiff_succ {n : ℕ} (A : Finset (Fin n)) {m : ℕ} (hm : m < n) :
    dyckDiff A (m + 1) = dyckDiff A m + if ⟨m, hm⟩ ∈ A then 1 else -1 := by
  unfold dyckDiff
  rw [card_filter_lt_succ A hm]
  split_ifs <;> push_cast <;> ring

private def flipPrefix {n : ℕ} (m : ℕ) (A : Finset (Fin n)) : Finset (Fin n) :=
  ((Finset.univ.filter fun i : Fin n => i.val < m) \ A) ∪ (A.filter fun i : Fin n => m ≤ i.val)

private lemma mem_flipPrefix {n : ℕ} (m : ℕ) (A : Finset (Fin n)) (i : Fin n) :
    i ∈ flipPrefix m A ↔ if i.val < m then i ∉ A else i ∈ A := by
  simp only [flipPrefix, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
    true_and]
  split_ifs with h
  · simp [not_le_of_gt h, h]
  · simp [le_of_not_gt h, h]

private lemma flipPrefix_invol {n : ℕ} (m : ℕ) (A : Finset (Fin n)) :
    flipPrefix m (flipPrefix m A) = A := by
  ext i
  rw [mem_flipPrefix, mem_flipPrefix]
  split_ifs <;> simp

private lemma card_flipPrefix_filter_lt {n : ℕ} (m r : ℕ) (hrm : r ≤ m) (hrn : r ≤ n)
    (A : Finset (Fin n)) :
    ((flipPrefix m A).filter fun i : Fin n => i.val < r).card +
      (A.filter fun i : Fin n => i.val < r).card = r := by
  have hunion :
      ((flipPrefix m A).filter fun i : Fin n => i.val < r) ∪
        (A.filter fun i : Fin n => i.val < r) =
      Finset.univ.filter fun i : Fin n => i.val < r := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, mem_flipPrefix, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, hr⟩ | ⟨_, hr⟩) <;> exact hr
    · intro hr
      have hm : i.val < m := lt_of_lt_of_le hr hrm
      rw [if_pos hm]
      by_cases h : i ∈ A <;> simp [h, hr]
  have hdisj : Disjoint ((flipPrefix m A).filter fun i : Fin n => i.val < r)
      (A.filter fun i : Fin n => i.val < r) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, mem_flipPrefix] at hi1 hi2
    rw [if_pos (lt_of_lt_of_le hi1.2 hrm)] at hi1
    exact hi1.1 hi2.1
  have hcard_univ : (Finset.univ.filter fun i : Fin n => i.val < r).card = r := by
    have : (Finset.univ.filter fun i : Fin n => i.val < r).card = (Finset.range r).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro j hj
        have hjr : j < r := Finset.mem_range.mp hj
        exact ⟨⟨j, lt_of_lt_of_le hjr hrn⟩, by simp [hjr], rfl⟩
    simpa using this
  rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_univ]

private lemma card_flipPrefix {n : ℕ} (m : ℕ) (hmn : m ≤ n) (A : Finset (Fin n)) :
    ((flipPrefix m A).card : ℤ) = (A.card : ℤ) - dyckDiff A m := by
  have hsplit : ∀ S : Finset (Fin n),
      S.card = (S.filter fun i => i.val < m).card + (S.filter fun i => m ≤ i.val).card := by
    intro S
    have := Finset.card_filter_add_card_filter_not (s := S) (p := fun i : Fin n => i.val < m)
    simpa [not_lt] using this.symm
  have hge : ((flipPrefix m A).filter fun i : Fin n => m ≤ i.val) =
      A.filter fun i : Fin n => m ≤ i.val := by
    ext i
    simp only [Finset.mem_filter, mem_flipPrefix]
    constructor
    · rintro ⟨hi, hge⟩; rw [if_neg (not_lt.mpr hge)] at hi; exact ⟨hi, hge⟩
    · rintro ⟨hi, hge⟩; rw [if_neg (not_lt.mpr hge)]; exact ⟨hi, hge⟩
  have hlt := card_flipPrefix_filter_lt m m le_rfl hmn A
  have h1 := hsplit (flipPrefix m A)
  have h2 := hsplit A
  rw [hge] at h1
  unfold dyckDiff
  omega

private lemma dyckDiff_flipPrefix_le {n : ℕ} (m r : ℕ) (hrm : r ≤ m) (hrn : r ≤ n)
    (A : Finset (Fin n)) : dyckDiff (flipPrefix m A) r = -dyckDiff A r := by
  have hlt := card_flipPrefix_filter_lt m r hrm hrn A
  unfold dyckDiff
  omega

/-- Dyck subsets of `Fin (2 * k)`: `k` up-steps with all prefix heights `≥ 0`. -/
def allDyck (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  Finset.univ.filter fun A => A.card = k ∧ ∀ m ≤ 2 * k, 0 ≤ dyckDiff A m

/-- Catalan numbers defined via the Segner convolution recurrence. -/
def cat : ℕ → ℕ
  | 0 => 1
  | k + 1 => ∑ j : Fin (k + 1), cat j.val * cat (k - j.val)
termination_by k => k
decreasing_by
  · exact j.isLt
  · exact Nat.lt_succ_of_le (Nat.sub_le k j.val)

lemma cat_zero : cat 0 = 1 := by simp [cat]

lemma cat_succ (k : ℕ) : cat (k + 1) = ∑ j : Fin (k + 1), cat j.val * cat (k - j.val) := by
  rw [cat]

private lemma card_allDyck_zero : (allDyck 0).card = 1 := by
  have : allDyck 0 = {∅} := by
    ext A
    simp only [allDyck, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _⟩; ext i; exact Fin.elim0 i
    · rintro rfl; simp [dyckDiff]
  rw [this, Finset.card_singleton]

private lemma card_allDyck_succ (k : ℕ) :
    (allDyck (k + 1)).card = ∑ a : Fin (k + 1), (allDyck a.val).card * (allDyck (k - a.val)).card := by
  let S := Sigma fun a : Fin (k + 1) => Finset (Fin (2 * a.val)) × Finset (Fin (2 * (k - a.val)))
  let emb (x : S) : Finset (Fin (2 * (k + 1))) :=
    Finset.univ.filter fun i =>
      i.val = 0 ∨
      (∃ hi : i.val - 1 < 2 * x.1.val, i.val ≥ 1 ∧ i.val ≤ 2 * x.1.val ∧ ⟨i.val - 1, hi⟩ ∈ x.2.1) ∨
      (∃ hi : i.val - (2 * x.1.val + 2) < 2 * (k - x.1.val),
        2 * x.1.val + 2 ≤ i.val ∧ ⟨i.val - (2 * x.1.val + 2), hi⟩ ∈ x.2.2)
  have hcard_emb : ∀ (x : S) (m : ℕ) (hm : m ≤ 2 * (k + 1)),
      ((emb x).filter fun i => i.val < m).card =
        (if m = 0 then 0 else 1) +
        (x.2.1.filter fun i => i.val < m - 1).card +
        (x.2.2.filter fun i => i.val < m - (2 * x.1.val + 2)).card := by
    intro x m _
    let a := x.1.val
    let p0 : Finset (Fin (2 * (k + 1))) := if m = 0 then ∅ else {⟨0, by (try dsimp only); omega⟩}
    let p1 : Finset (Fin (2 * (k + 1))) :=
      (x.2.1.filter fun i => i.val < m - 1).image fun i => ⟨i.val + 1, by (try dsimp only); omega⟩
    let p2 : Finset (Fin (2 * (k + 1))) :=
      (x.2.2.filter fun i => i.val < m - (2 * a + 2)).image fun i => ⟨i.val + (2 * a + 2), by (try dsimp only); omega⟩
    have hunion : ((emb x).filter fun i => i.val < m) = p0 ∪ (p1 ∪ p2) := by
      ext i
      simp only [Finset.mem_filter, emb, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, p0, p1, p2, a]
      constructor
      · rintro ⟨hmem, hlt⟩
        rcases hmem with h0 | ⟨hi, hge1, hle, hin⟩ | ⟨hi, hge2, hin⟩
        · left
          rw [if_neg (by (try dsimp only); omega)]
          simp only [Finset.mem_singleton, Fin.ext_iff]; exact h0
        · right; left
          refine ⟨⟨i.val - 1, hi⟩, ⟨hin, by dsimp only; omega⟩, ?_⟩
          exact Fin.ext (by dsimp only; omega)
        · right; right
          refine ⟨⟨i.val - (2 * x.1.val + 2), hi⟩, ⟨hin, by dsimp only; omega⟩, ?_⟩
          exact Fin.ext (by dsimp only; omega)
      · rintro (h0 | ⟨j, ⟨hj, hltj⟩, rfl⟩ | ⟨j, ⟨hj, hltj⟩, rfl⟩)
        · by_cases hm0 : m = 0
          · simp [hm0] at h0
          · rw [if_neg hm0, Finset.mem_singleton] at h0
            subst h0
            exact ⟨Or.inl rfl, by dsimp only; omega⟩
        · have hjlt := j.isLt; exact ⟨Or.inr (Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by simpa using hj⟩), by dsimp only; omega⟩
        · have hjlt := j.isLt; exact ⟨Or.inr (Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by simpa using hj⟩), by dsimp only; omega⟩
    have hd12 : Disjoint p1 p2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [p1, p2, Finset.mem_image, Finset.mem_filter, a] at hi1 hi2
      rcases hi1 with ⟨j1, _, rfl⟩
      rcases hi2 with ⟨j2, _, heq⟩
      have hv : j2.val + (2 * x.1.val + 2) = j1.val + 1 := by simpa using congrArg Fin.val heq
      have := j1.isLt; omega
    have hd0 : Disjoint p0 (p1 ∪ p2) := by
      rw [Finset.disjoint_left]
      intro i hi0 hi12
      by_cases hm0 : m = 0
      · simp [p0, hm0] at hi0
      · simp only [p0, if_neg hm0, Finset.mem_singleton] at hi0
        subst hi0
        simp only [p1, p2, Finset.mem_union, Finset.mem_image] at hi12
        rcases hi12 with ⟨j, _, heq⟩ | ⟨j, _, heq⟩ <;>
          (have hv := congrArg Fin.val heq; (try dsimp only at this); omega)
    have hc0 : p0.card = if m = 0 then 0 else 1 := by
      by_cases hm0 : m = 0 <;> simp [p0, hm0]
    have hc1 : p1.card = (x.2.1.filter fun i => i.val < m - 1).card :=
      Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; (try dsimp only at this); omega)
    have hc2 : p2.card = (x.2.2.filter fun i => i.val < m - (2 * a + 2)).card :=
      Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; (try dsimp only at this); omega)
    rw [hunion, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12, hc0, hc1, hc2]
  let Sset : Finset S := Finset.univ.sigma fun a : Fin (k + 1) => allDyck a.val ×ˢ allDyck (k - a.val)
  have hmem_emb : ∀ x ∈ Sset, emb x ∈ allDyck (k + 1) := by
    intro x hxS
    have hx2_mem := (Finset.mem_sigma.mp hxS).2
    have hx1 : x.2.1.card = x.1.val ∧ ∀ r ≤ 2 * x.1.val, 0 ≤ dyckDiff x.2.1 r :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hx2_mem).1).2
    have hx2 : x.2.2.card = k - x.1.val ∧ ∀ r ≤ 2 * (k - x.1.val), 0 ≤ dyckDiff x.2.2 r :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hx2_mem).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · have hc := hcard_emb x (2 * (k + 1)) le_rfl
      have h0 : ((emb x).filter fun i => i.val < 2 * (k + 1)) = emb x :=
        Finset.filter_true_of_mem fun i _ => i.isLt
      have h1 : (x.2.1.filter fun i => i.val < 2 * (k + 1) - 1) = x.2.1 :=
        Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
      have h2 : (x.2.2.filter fun i => i.val < 2 * (k + 1) - (2 * x.1.val + 2)) = x.2.2 :=
        Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
      rw [h0, h1, h2, if_neg (by (try dsimp only); omega), hx1.1, hx2.1] at hc
      omega
    · intro m hm
      have hc := hcard_emb x m hm
      unfold dyckDiff
      rw [hc]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]
        by_cases hm1 : m ≤ 2 * x.1.val + 1
        · have hsub : 0 ≤ dyckDiff x.2.1 (m - 1) := hx1.2 (m - 1) (by (try dsimp only); omega)
          have h2z : (x.2.2.filter fun i => i.val < m - (2 * x.1.val + 2)).card = 0 := by
            have : m - (2 * x.1.val + 2) = 0 := by (try dsimp only); omega
            simp [this]
          rw [h2z]; unfold dyckDiff at hsub; omega
        · have h1f : (x.2.1.filter fun i => i.val < m - 1) = x.2.1 :=
            Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
          have hsub : 0 ≤ dyckDiff x.2.2 (m - (2 * x.1.val + 2)) :=
            hx2.2 (m - (2 * x.1.val + 2)) (by (try dsimp only); omega)
          rw [h1f, hx1.1]; unfold dyckDiff at hsub; omega
  have hfirst_eq : ∀ x ∈ Sset,
      dyckDiff (emb x) (2 * x.1.val + 2) = 0 ∧
      ∀ m, 1 ≤ m → m < 2 * x.1.val + 2 → 0 < dyckDiff (emb x) m := by
    intro x hxS
    have hx1 : x.2.1.card = x.1.val ∧ ∀ r ≤ 2 * x.1.val, 0 ≤ dyckDiff x.2.1 r :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hxS).2).1).2
    constructor
    · have hc := hcard_emb x (2 * x.1.val + 2) (by (try dsimp only); omega)
      have h1f : (x.2.1.filter fun i => i.val < 2 * x.1.val + 2 - 1) = x.2.1 :=
        Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
      have h2z : (x.2.2.filter fun i => i.val < 2 * x.1.val + 2 - (2 * x.1.val + 2)) = ∅ := by
        simp
      rw [if_neg (by (try dsimp only); omega), h1f, h2z, Finset.card_empty, hx1.1] at hc
      unfold dyckDiff; rw [hc]; omega
    · intro m hm1 hm2
      have hc := hcard_emb x m (by (try dsimp only); omega)
      have h2z : (x.2.2.filter fun i => i.val < m - (2 * x.1.val + 2)) = ∅ := by
        have : m - (2 * x.1.val + 2) = 0 := by (try dsimp only); omega
        simp [this]
      rw [if_neg (by (try dsimp only); omega), h2z, Finset.card_empty] at hc
      have hsub : 0 ≤ dyckDiff x.2.1 (m - 1) := hx1.2 (m - 1) (by (try dsimp only); omega)
      unfold dyckDiff at hsub ⊢; rw [hc]; omega
  have hcard_S : Sset.card = ∑ a : Fin (k + 1), (allDyck a.val).card * (allDyck (k - a.val)).card := by
    dsimp only [Sset]
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun a _ => Finset.card_product _ _
  rw [← hcard_S]
  symm
  refine Finset.card_bij (fun (x : S) _ => emb x) ?_ ?_ ?_
  · intro x hx; exact hmem_emb x hx
  · intro x₁ hx₁ x₂ hx₂ heq
    have ha_eq : x₁.1 = x₂.1 := by
      have hf1 := hfirst_eq x₁ hx₁
      have hf2 := hfirst_eq x₂ hx₂
      dsimp only at heq; rw [heq] at hf1
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have := hf2.2 (2 * x₁.1.val + 2) (by (try dsimp only); omega) (by (try dsimp only); omega)
        linarith [hf1.1]
      · have := hf1.2 (2 * x₂.1.val + 2) (by (try dsimp only); omega) (by (try dsimp only); omega)
        linarith [hf2.1]
    rcases x₁ with ⟨a₁, b₁, c₁⟩
    rcases x₂ with ⟨a₂, b₂, c₂⟩
    dsimp only at ha_eq
    subst ha_eq
    have hb : b₁ = b₂ := by
      ext i
      have hmem := Finset.ext_iff.mp heq (⟨i.val + 1, by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (2 * (k + 1)))
      simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hi_lt : i.val < 2 * a₁.val := i.isLt
      constructor <;> intro hi
      · have hr : (⟨i.val + 1, by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ emb ⟨a₁, b₂, c₂⟩ :=
          hmem.mp (Or.inr (Or.inl ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by simpa using hi⟩))
        simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with h0 | ⟨_, _, _, hin⟩ | ⟨_, hge, _⟩
        · omega
        · simpa using hin
        · omega
      · have hl : (⟨i.val + 1, by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ emb ⟨a₁, b₁, c₁⟩ :=
          hmem.mpr (Or.inr (Or.inl ⟨by (try dsimp only); omega, by (try dsimp only); omega, by (try dsimp only); omega, by simpa using hi⟩))
        simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rcases hl with h0 | ⟨_, _, _, hin⟩ | ⟨_, hge, _⟩
        · omega
        · simpa using hin
        · omega
    have hc : c₁ = c₂ := by
      ext i
      have hmem := Finset.ext_iff.mp heq (⟨i.val + (2 * a₁.val + 2), by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (2 * (k + 1)))
      simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      constructor <;> intro hi
      · have hr : (⟨i.val + (2 * a₁.val + 2), by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ emb ⟨a₁, b₂, c₂⟩ :=
          hmem.mp (Or.inr (Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega, by simpa using hi⟩))
        simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases hr with h0 | ⟨_, _, hle, _⟩ | ⟨_, _, hin⟩
        · omega
        · omega
        · simpa using hin
      · have hl : (⟨i.val + (2 * a₁.val + 2), by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ emb ⟨a₁, b₁, c₁⟩ :=
          hmem.mpr (Or.inr (Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega, by simpa using hi⟩))
        simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and] at hl
        rcases hl with h0 | ⟨_, _, hle, _⟩ | ⟨_, _, hin⟩
        · omega
        · omega
        · simpa using hin
    subst hb; subst hc; rfl
  · intro A hA
    have ⟨hAcard, hAnonneg⟩ := (Finset.mem_filter.mp hA).2
    have hAend : dyckDiff A (2 * (k + 1)) = 0 := by rw [dyckDiff_self, hAcard]; omega
    have h0mem : (⟨0, by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ A := by
      by_contra h0
      have hst := dyckDiff_succ A (m := 0) (by (try dsimp only); omega)
      rw [dyckDiff_zero, if_neg h0] at hst
      have hge := hAnonneg 1 (by (try dsimp only); omega)
      change dyckDiff A 1 = _ at hst; omega
    have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * (k + 1) ∧ dyckDiff A m = 0 :=
      ⟨2 * (k + 1), by (try dsimp only); omega, le_rfl, hAend⟩
    let m₀ := Nat.find hex
    have hm₀ : 1 ≤ m₀ ∧ m₀ ≤ 2 * (k + 1) ∧ dyckDiff A m₀ = 0 := Nat.find_spec hex
    have hm₀_min : ∀ m, 1 ≤ m → m < m₀ → 0 < dyckDiff A m := by
      intro m hm1 hm2
      have hnot := Nat.find_min hex hm2
      have hne : dyckDiff A m ≠ 0 := fun h => hnot ⟨hm1, by (try dsimp only); omega, h⟩
      have hge := hAnonneg m (by (try dsimp only); omega)
      omega
    have hm₀_even : 2 ∣ m₀ := by
      have hd := hm₀.2.1
      unfold dyckDiff at hm₀
      omega
    have hm₀_ge2 : 2 ≤ m₀ := by rcases hm₀_even with ⟨q, hq⟩; omega
    let aVal : ℕ := m₀ / 2 - 1
    have hm₀_eq : m₀ = 2 * aVal + 2 := by rcases hm₀_even with ⟨q, hq⟩; omega
    have ha_lt : aVal < k + 1 := by (try dsimp only); omega
    let a : Fin (k + 1) := ⟨aVal, ha_lt⟩
    let A₁ : Finset (Fin (2 * a.val)) := Finset.univ.filter fun i => ⟨i.val + 1, by (try dsimp only); omega⟩ ∈ A
    let A₂ : Finset (Fin (2 * (k - a.val))) :=
      Finset.univ.filter fun i => ⟨i.val + (2 * a.val + 2), by (try dsimp only); omega⟩ ∈ A
    have hprev1 : dyckDiff A (2 * a.val + 1) = 1 := by
      have hstep := dyckDiff_succ A (m := 2 * a.val + 1) (by (try dsimp only); omega)
      have hpos := hm₀_min (2 * a.val + 1) (by (try dsimp only); omega) (by (try dsimp only); omega)
      have hzero : dyckDiff A (2 * a.val + 2) = 0 := by simpa [a, hm₀_eq] using hm₀.2.2
      change dyckDiff A (2 * a.val + 2) = _ at hstep
      split_ifs at hstep <;> omega
    have hlast_not : (⟨2 * a.val + 1, by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∉ A := by
      intro hmem
      have hstep := dyckDiff_succ A (m := 2 * a.val + 1) (by (try dsimp only); omega)
      have hzero : dyckDiff A (2 * a.val + 2) = 0 := by simpa [a, hm₀_eq] using hm₀.2.2
      change dyckDiff A (2 * a.val + 2) = _ at hstep
      rw [if_pos hmem] at hstep; omega
    have hA₁_diff : ∀ r ≤ 2 * a.val, dyckDiff A₁ r = dyckDiff A (r + 1) - 1 := by
      intro r hr
      have hc : (A₁.filter fun i => i.val < r).card + 1 =
          (A.filter fun i => i.val < r + 1).card := by
        have hbij : (A₁.filter fun i => i.val < r).card =
            ((A.filter fun i => i.val < r + 1).erase ⟨0, by (try dsimp only); omega⟩).card := by
          refine Finset.card_bij (fun i _ => ⟨i.val + 1, by (try dsimp only); omega⟩) ?_ ?_ ?_
          · intro i hi
            simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hi.1, by (try dsimp only); omega⟩⟩
            intro heq; have := congrArg Fin.val heq; (try dsimp only at this); omega
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; (try dsimp only at this); omega)
          · intro j hj
            have hne := (Finset.mem_erase.mp hj).1
            have hjf := Finset.mem_filter.mp (Finset.mem_erase.mp hj).2
            have hpos : 0 < j.val := by
              by_contra h0; exact hne (Fin.ext (by (try dsimp only); omega))
            refine ⟨⟨j.val - 1, by (try dsimp only); omega⟩, ?_, Fin.ext (by (try dsimp only); omega)⟩
            simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by (try dsimp only); omega⟩
            convert hjf.1 using 1; exact Fin.ext (by (try dsimp only); omega)
        have hmem0 : (⟨0, by (try dsimp only); omega⟩ : Fin (2 * (k + 1))) ∈ A.filter fun i => i.val < r + 1 :=
          Finset.mem_filter.mpr ⟨h0mem, by (try dsimp only); omega⟩
        rw [hbij, Finset.card_erase_add_one hmem0]
      unfold dyckDiff; omega
    have hA₁_mem : A₁ ∈ allDyck a.val := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hd := hA₁_diff (2 * a.val) le_rfl
        rw [hprev1, dyckDiff_self] at hd; omega
      · intro r hr
        rw [hA₁_diff r hr]
        have := hm₀_min (r + 1) (by (try dsimp only); omega) (by (try dsimp only); omega)
        omega
    have hA₁_card : A₁.card = a.val := (Finset.mem_filter.mp hA₁_mem).2.1
    have hA₂_diff : ∀ r ≤ 2 * (k - a.val), dyckDiff A₂ r = dyckDiff A (r + (2 * a.val + 2)) := by
      intro r hr
      have hc : (A₂.filter fun i => i.val < r).card + (a.val + 1) =
          (A.filter fun i => i.val < r + (2 * a.val + 2)).card := by
        have hcard_pre : (A.filter fun i => i.val < 2 * a.val + 2).card = a.val + 1 := by
          have hz : dyckDiff A (2 * a.val + 2) = 0 := by simpa [a, hm₀_eq] using hm₀.2.2
          unfold dyckDiff at hz; omega
        have hsplit : (A.filter fun i => i.val < r + (2 * a.val + 2)) =
            (A.filter fun i => i.val < 2 * a.val + 2) ∪
            (A.filter fun i => 2 * a.val + 2 ≤ i.val ∧ i.val < r + (2 * a.val + 2)) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter]; omega
        have hdisj : Disjoint (A.filter fun i => i.val < 2 * a.val + 2)
            (A.filter fun i => 2 * a.val + 2 ≤ i.val ∧ i.val < r + (2 * a.val + 2)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hbij : (A₂.filter fun i => i.val < r).card =
            (A.filter fun i => 2 * a.val + 2 ≤ i.val ∧ i.val < r + (2 * a.val + 2)).card := by
          refine Finset.card_bij (fun i _ => ⟨i.val + (2 * a.val + 2), by (try dsimp only); omega⟩) ?_ ?_ ?_
          · intro i hi
            simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_filter.mpr ⟨hi.1, by (try dsimp only); omega, by (try dsimp only); omega⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by have := congrArg Fin.val h; (try dsimp only at this); omega)
          · intro j hj
            have ⟨hjm, hge, hlt⟩ := Finset.mem_filter.mp hj
            refine ⟨⟨j.val - (2 * a.val + 2), by (try dsimp only); omega⟩, ?_, Fin.ext (by (try dsimp only); omega)⟩
            simp only [A₂, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by (try dsimp only); omega⟩
            convert hjm using 1; exact Fin.ext (by (try dsimp only); omega)
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard_pre, ← hbij, add_comm]
      unfold dyckDiff; omega
    have hA₂_mem : A₂ ∈ allDyck (k - a.val) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · have hd := hA₂_diff (2 * (k - a.val)) le_rfl
        have htot : 2 * (k - a.val) + (2 * a.val + 2) = 2 * (k + 1) := by (try dsimp only); omega
        rw [htot, hAend, dyckDiff_self] at hd; omega
      · intro r hr
        rw [hA₂_diff r hr]
        exact hAnonneg (r + (2 * a.val + 2)) (by (try dsimp only); omega)
    refine ⟨⟨a, (A₁, A₂)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hA₁_mem, hA₂_mem⟩⟩, ?_⟩
    ext i
    simp only [emb, Finset.mem_filter, Finset.mem_univ, true_and, A₁, A₂]
    constructor
    · rintro (h0 | ⟨hi, hge1, hle, hin⟩ | ⟨hi, hge2, hin⟩)
      · have : i = ⟨0, by (try dsimp only); omega⟩ := Fin.ext h0; rw [this]; exact h0mem
      · convert hin using 1; exact Fin.ext (by (try dsimp only); omega)
      · convert hin using 1; exact Fin.ext (by (try dsimp only); omega)
    · intro hi
      by_cases h0 : i.val = 0
      · exact Or.inl h0
      · by_cases hle : i.val ≤ 2 * a.val
        · exact Or.inr (Or.inl ⟨by (try dsimp only); omega, by (try dsimp only); omega, hle, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega)⟩)
        · by_cases hmid : i.val = 2 * a.val + 1
          · exfalso; exact hlast_not (by convert hi using 1; exact Fin.ext hmid.symm)
          · exact Or.inr (Or.inr ⟨by (try dsimp only); omega, by (try dsimp only); omega, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega)⟩)

theorem card_allDyck_eq_cat (k : ℕ) : (allDyck k).card = cat k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [card_allDyck_zero, cat_zero]
    | succ k =>
      rw [card_allDyck_succ, cat_succ]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ih j.val (j.isLt), ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))]

private lemma card_allDyck_choose (k : ℕ) :
    (allDyck k).card = Nat.choose (2 * k) k - Nat.choose (2 * k) (k + 1) := by
  let total := (Finset.univ : Finset (Finset (Fin (2 * k)))).filter fun A => A.card = k
  let bad := total.filter fun A => ∃ m ≤ 2 * k, dyckDiff A m < 0
  let alt := (Finset.univ : Finset (Finset (Fin (2 * k)))).filter fun B => B.card = k + 1
  have hpart : (allDyck k).card + bad.card = total.card := by
    have heq : allDyck k = total.filter fun A => ¬∃ m ≤ 2 * k, dyckDiff A m < 0 := by
      ext A; simp only [allDyck, total, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
        not_and, not_lt]
    rw [heq, add_comm]
    exact Finset.card_filter_add_card_filter_not _
  have htot : total.card = Nat.choose (2 * k) k := by
    have : total = Finset.powersetCard k (Finset.univ : Finset (Fin (2 * k))) := by
      ext A; simp [total, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have halt : alt.card = Nat.choose (2 * k) (k + 1) := by
    have : alt = Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin (2 * k))) := by
      ext B; simp [alt, Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hbij : bad.card = alt.card := by
    let firstNeg (A : Finset (Fin (2 * k))) (h : ∃ m ≤ 2 * k, dyckDiff A m < 0) : ℕ := Nat.find h
    let firstPos (B : Finset (Fin (2 * k))) (h : ∃ m ≤ 2 * k, 1 ≤ dyckDiff B m) : ℕ := Nat.find h
    have hspecN : ∀ A (h : ∃ m ≤ 2 * k, dyckDiff A m < 0),
        let m := firstNeg A h
        m ≤ 2 * k ∧ dyckDiff A m = -1 ∧ ∀ r < m, 0 ≤ dyckDiff A r := by
      intro A h
      have hs := Nat.find_spec h
      have hmin : ∀ r < Nat.find h, 0 ≤ dyckDiff A r := fun r hr => by
        have := Nat.find_min h hr
        by_contra hc; push_neg at hc; exact this ⟨by omega, hc⟩
      have hm_pos : 1 ≤ Nat.find h := by
        by_contra h0
        have : Nat.find h = 0 := by omega
        rw [this, dyckDiff_zero] at hs; omega
      have hprev := hmin (Nat.find h - 1) (by omega)
      have hstep := dyckDiff_succ A (m := Nat.find h - 1) (by omega)
      have hsub : Nat.find h - 1 + 1 = Nat.find h := by omega
      rw [hsub] at hstep
      have heq : dyckDiff A (Nat.find h) = -1 := by split_ifs at hstep <;> omega
      exact ⟨hs.1, heq, hmin⟩
    have hspecP : ∀ B (h : ∃ m ≤ 2 * k, 1 ≤ dyckDiff B m),
        let m := firstPos B h
        m ≤ 2 * k ∧ dyckDiff B m = 1 ∧ ∀ r < m, dyckDiff B r ≤ 0 := by
      intro B h
      have hs := Nat.find_spec h
      have hmin : ∀ r < Nat.find h, dyckDiff B r ≤ 0 := fun r hr => by
        have := Nat.find_min h hr
        by_contra hc; push_neg at hc; exact this ⟨by omega, by omega⟩
      have hm_pos : 1 ≤ Nat.find h := by
        by_contra h0
        have : Nat.find h = 0 := by omega
        rw [this, dyckDiff_zero] at hs; omega
      have hprev := hmin (Nat.find h - 1) (by omega)
      have hstep := dyckDiff_succ B (m := Nat.find h - 1) (by omega)
      have hsub : Nat.find h - 1 + 1 = Nat.find h := by omega
      rw [hsub] at hstep
      have heq : dyckDiff B (Nat.find h) = 1 := by split_ifs at hstep <;> omega
      exact ⟨hs.1, heq, hmin⟩
    refine Finset.card_bij
      (fun A hA => flipPrefix (firstNeg A (Finset.mem_filter.mp hA).2) A) ?_ ?_ ?_
    · intro A hA
      have hAc := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2
      have hAn := (Finset.mem_filter.mp hA).2
      obtain ⟨hm, hval, _⟩ := hspecN A hAn
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hc := card_flipPrefix (firstNeg A hAn) hm A
      dsimp only; rw [hAc, hval] at hc; omega
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 := (Finset.mem_filter.mp hA₁).2
      have h2 := (Finset.mem_filter.mp hA₂).2
      obtain ⟨hm1, hv1, hmin1⟩ := hspecN A₁ h1
      obtain ⟨hm2, hv2, hmin2⟩ := hspecN A₂ h2
      have hm_eq : firstNeg A₁ h1 = firstNeg A₂ h2 := by
        have hf1 : ∀ r ≤ firstNeg A₁ h1, dyckDiff (flipPrefix (firstNeg A₁ h1) A₁) r = -dyckDiff A₁ r :=
          fun r hr => dyckDiff_flipPrefix_le _ r hr (le_trans hr hm1) A₁
        have hf2 : ∀ r ≤ firstNeg A₂ h2, dyckDiff (flipPrefix (firstNeg A₂ h2) A₂) r = -dyckDiff A₂ r :=
          fun r hr => dyckDiff_flipPrefix_le _ r hr (le_trans hr hm2) A₂
        dsimp only at heq; rw [heq] at hf1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have ha := hf1 (firstNeg A₁ h1) le_rfl
          have hb := hf2 (firstNeg A₁ h1) (le_of_lt hlt)
          have hc := hmin2 (firstNeg A₁ h1) hlt
          omega
        · have ha := hf2 (firstNeg A₂ h2) le_rfl
          have hb := hf1 (firstNeg A₂ h2) (le_of_lt hgt)
          have hc := hmin1 (firstNeg A₂ h2) hgt
          omega
      dsimp only at heq; rw [hm_eq] at heq
      calc A₁ = flipPrefix (firstNeg A₂ h2) (flipPrefix (firstNeg A₂ h2) A₁) :=
            (flipPrefix_invol _ _).symm
        _ = flipPrefix (firstNeg A₂ h2) (flipPrefix (firstNeg A₂ h2) A₂) := by rw [heq]
        _ = A₂ := flipPrefix_invol _ _
    · intro B hB
      have hBc := (Finset.mem_filter.mp hB).2
      have hexP : ∃ m ≤ 2 * k, 1 ≤ dyckDiff B m := ⟨2 * k, le_rfl, by rw [dyckDiff_self, hBc]; omega⟩
      obtain ⟨hm, hv, hmin⟩ := hspecP B hexP
      let m := firstPos B hexP
      let A := flipPrefix m B
      have hAc : A.card = k := by
        have hc := card_flipPrefix m hm B; rw [hBc, hv] at hc; dsimp only [A]; omega
      have hAn : ∃ r ≤ 2 * k, dyckDiff A r < 0 := by
        refine ⟨m, hm, ?_⟩
        rw [dyckDiff_flipPrefix_le m m le_rfl hm B, hv]; omega
      have hm_eq : firstNeg A hAn = m := by
        apply le_antisymm
        · exact Nat.find_min' hAn ⟨hm, by rw [dyckDiff_flipPrefix_le m m le_rfl hm B, hv]; omega⟩
        · by_contra hlt; push_neg at hlt
          have hsp := (hspecN A hAn).2.1
          rw [dyckDiff_flipPrefix_le m (firstNeg A hAn) (le_of_lt hlt) (by omega) B] at hsp
          have := hmin (firstNeg A hAn) hlt
          omega
      refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAc⟩, hAn⟩, ?_⟩
      change flipPrefix (firstNeg A hAn) A = B
      rw [hm_eq]; exact flipPrefix_invol m B
  omega

/-- Exact Catalan closed forms: `(k + 1) * C_k = C(2k, k)` and `k! * (k + 1)! * C_k = (2k)!`. -/
theorem catalan_closed_form (k : ℕ) :
    (k + 1) * cat k = Nat.choose (2 * k) k ∧
    k.factorial * (k + 1).factorial * cat k = (2 * k).factorial := by
  have h1 : (k + 1) * cat k = Nat.choose (2 * k) k := by
    rw [← card_allDyck_eq_cat, card_allDyck_choose]
    have hstep : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
      have := Nat.choose_succ_right_eq (2 * k) k
      have hsub : 2 * k - k = k := by omega
      rwa [hsub] at this
    have hle : Nat.choose (2 * k) (k + 1) ≤ Nat.choose (2 * k) k := by
      nlinarith [hstep]
    zify [hle]
    zify at hstep
    linarith
  have h2 : k.factorial * (k + 1).factorial * cat k = (2 * k).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at hch
    calc k.factorial * (k + 1).factorial * cat k
        = ((k + 1) * cat k) * k.factorial * k.factorial := by
          rw [Nat.factorial_succ]; ring
      _ = Nat.choose (2 * k) k * k.factorial * k.factorial := by rw [h1]
      _ = (2 * k).factorial := hch
  exact ⟨h1, h2⟩

/-! ### Section 1B: Wigner Semicircle Moments, Stieltjes Law & Free Additive Convolution -/

/-- Wigner semicircle moment sequence: `0` for odd `m`, `cat k` for `m = 2k`. -/
def scMoment (m : ℕ) : ℕ := if m % 2 = 0 then cat (m / 2) else 0

/-- Positive-tail semicircle Stieltjes transform `G_v(z) = (z - √(z² - 4v)) / (2v) = ∫ dρ_v/(z - x)`. -/
noncomputable def scStieltjesVar (v z : ℝ) : ℝ :=
  (z - Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)

/-- Negative-tail semicircle Stieltjes transform `G_neg(z) = (-z + √(z² - 4)) / 2 = -G_1(z)`. -/
noncomputable def scStieltjesNeg (z : ℝ) : ℝ :=
  (-z + Real.sqrt (z ^ 2 - 4)) / 2

/-- Semicircle Voiculescu R-transform `R_v(w) = v * w` (only `κ₂ = v` is nonzero). -/
def scR (v w : ℝ) : ℝ := v * w

/-- Truncated semicircle moment series `∑_{j=0}^K C_j z^{-(2j+1)}`. -/
noncomputable def scTrunc (K : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (K + 1), (cat j : ℝ) * (z⁻¹) ^ (2 * j + 1)

/-- Theorem 1: Wigner semicircle Catalan moment recurrence, exact Stieltjes equations (both
sign conventions documented), Voiculescu R-transform inversion, free additive convolution variance
additivity (`κ₂(S(v₁) ⊞ S(v₂)) = v₁ + v₂`), and truncated series exact cancellation. -/
theorem wigner_semicircle_stieltjes_and_free_additivity :
    (∀ k : ℕ, scMoment (2 * k + 1) = 0 ∧ scMoment (2 * k) = cat k) ∧
    (∀ k : ℕ, scMoment (2 * k + 2) = ∑ j : Fin (k + 1), scMoment (2 * j.val) * scMoment (2 * (k - j.val))) ∧
    (∀ v z : ℝ, 0 < v → 2 * Real.sqrt v < z →
      let G := scStieltjesVar v z
      v * G ^ 2 - z * G + 1 = 0 ∧
      0 < G ∧ v * G < Real.sqrt v ∧
      v * G + 1 / G = z ∧
      HasDerivAt (scStieltjesVar v) ((1 - z / Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) z) ∧
    (∀ z : ℝ, 2 < z →
      scStieltjesNeg z = -scStieltjesVar 1 z ∧
      scStieltjesNeg z ^ 2 + z * scStieltjesNeg z + 1 = 0) ∧
    (∀ v w : ℝ, 0 < v → 0 < w → v * w ^ 2 < 1 →
      scStieltjesVar v (1 / w + scR v w) = w) ∧
    (∀ v₁ v₂ w : ℝ, scR v₁ w + scR v₂ w = scR (v₁ + v₂) w) ∧
    (∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      scTrunc K z ^ 2 - z * scTrunc K z + 1 =
        ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    constructor
    · simp [scMoment, show (2 * k + 1) % 2 = 1 by omega]
    · simp [scMoment]
  · intro k
    have h1 : scMoment (2 * k + 2) = cat (k + 1) := by
      simp [scMoment, show (2 * k + 2) % 2 = 0 by omega, show (2 * k + 2) / 2 = k + 1 by omega]
    rw [h1, cat_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [scMoment]
  · intro v z hv hz
    have hsv_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    have hsv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    have hdisc_pos : 0 < z ^ 2 - 4 * v := by nlinarith
    have hr_pos : 0 < Real.sqrt (z ^ 2 - 4 * v) := Real.sqrt_pos.mpr hdisc_pos
    have hr_sq : Real.sqrt (z ^ 2 - 4 * v) ^ 2 = z ^ 2 - 4 * v := Real.sq_sqrt hdisc_pos.le
    have hz_pos : 0 < z := by linarith
    have hr_lt_z : Real.sqrt (z ^ 2 - 4 * v) < z := by nlinarith
    have hG_pos : 0 < scStieltjesVar v z := div_pos (sub_pos.mpr hr_lt_z) (by linarith)
    have hquad : v * scStieltjesVar v z ^ 2 - z * scStieltjesVar v z + 1 = 0 := by
      unfold scStieltjesVar
      calc v * ((z - Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) ^ 2 -
            z * ((z - Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) + 1
          = (Real.sqrt (z ^ 2 - 4 * v) ^ 2 - (z ^ 2 - 4 * v)) / (4 * v) := by
            field_simp [hv.ne']; ring
        _ = 0 := by rw [hr_sq, sub_self, zero_div]
    have hvG_lt : v * scStieltjesVar v z < Real.sqrt v := by
      have hdiff : z - 2 * Real.sqrt v < Real.sqrt (z ^ 2 - 4 * v) := by
        nlinarith [sq_nonneg (z - 2 * Real.sqrt v), hr_sq, hsv_sq]
      unfold scStieltjesVar
      have : v * ((z - Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) =
          (z - Real.sqrt (z ^ 2 - 4 * v)) / 2 := by field_simp [hv.ne']
      linarith
    have hinv : v * scStieltjesVar v z + 1 / scStieltjesVar v z = z := by
      field_simp [hG_pos.ne']; linarith [hquad]
    have hderiv : HasDerivAt (scStieltjesVar v)
        ((1 - z / Real.sqrt (z ^ 2 - 4 * v)) / (2 * v)) z := by
      have hinner : HasDerivAt (fun t : ℝ => t ^ 2 - 4 * v) (2 * z) z := by
        simpa using ((hasDerivAt_pow 2 z).sub_const (4 * v))
      have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 4 * v))
          (2 * z / (2 * Real.sqrt (z ^ 2 - 4 * v))) z := by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
          (Real.hasDerivAt_sqrt hdisc_pos.ne').comp z hinner
      have hsub := (hasDerivAt_id z).sub hsqrt
      convert hsub.div_const (2 * v) using 1
      field_simp [hv.ne', hr_pos.ne']
    exact ⟨hquad, hG_pos, hvG_lt, hinv, hderiv⟩
  · intro z hz
    have hneg : scStieltjesNeg z = -scStieltjesVar 1 z := by
      unfold scStieltjesNeg scStieltjesVar; ring
    have hr_sq : Real.sqrt (z ^ 2 - 4) ^ 2 = z ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    have hq : scStieltjesNeg z ^ 2 + z * scStieltjesNeg z + 1 = 0 := by
      unfold scStieltjesNeg
      nlinarith [hr_sq]
    exact ⟨hneg, hq⟩
  · intro v w hv hw hvw
    unfold scStieltjesVar scR
    have hdisc : (1 / w + v * w) ^ 2 - 4 * v = (1 / w - v * w) ^ 2 := by
      field_simp [hw.ne']; ring
    have hpos : 0 < 1 / w - v * w := by
      have : v * w < 1 / w := by rw [lt_div_iff₀ hw]; linarith
      linarith
    rw [hdisc, Real.sqrt_sq hpos.le]
    field_simp [hv.ne', hw.ne']; ring
  · intro v₁ v₂ w; unfold scR; ring
  · intro K z hz
    have hsq : scTrunc K z ^ 2 =
        ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) := by
      unfold scTrunc
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hp : (z⁻¹) ^ (2 * j + 1) * (z⁻¹) ^ (2 * l + 1) = (z⁻¹) ^ (2 * (j + l + 1)) := by
        rw [← pow_add]; congr 1; omega
      calc (cat j : ℝ) * (z⁻¹) ^ (2 * j + 1) * ((cat l : ℝ) * (z⁻¹) ^ (2 * l + 1))
          = (cat j : ℝ) * (cat l : ℝ) * ((z⁻¹) ^ (2 * j + 1) * (z⁻¹) ^ (2 * l + 1)) := by ring
        _ = (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) := by rw [hp]
    have hsplit : scTrunc K z ^ 2 =
        (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if j + l + 1 ≤ K then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0) +
        (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0) := by
      rw [hsq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : j + l + 1 ≤ K
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]
    have hlow : (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        if j + l + 1 ≤ K then (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1)) else 0) =
        ∑ m ∈ Finset.range K, (cat (m + 1) : ℝ) * (z⁻¹) ^ (2 * (m + 1)) := by
      rw [Finset.sum_congr rfl fun j _ =>
        (by rw [← Finset.sum_filter] : _ = _)]
      have hfib : (∑ j ∈ Finset.range (K + 1),
          ∑ l ∈ (Finset.range (K + 1)).filter fun l => j + l + 1 ≤ K,
            (cat j : ℝ) * (cat l : ℝ) * (z⁻¹) ^ (2 * (j + l + 1))) =
          ∑ m ∈ Finset.range K,
            (∑ j ∈ Finset.range (m + 1), (cat j : ℝ) * (cat (m - j) : ℝ)) *
              (z⁻¹) ^ (2 * (m + 1)) := by
        rw [Finset.sum_sigma']
        have hrhs : (∑ m ∈ Finset.range K,
            (∑ j ∈ Finset.range (m + 1), (cat j : ℝ) * (cat (m - j) : ℝ)) *
              (z⁻¹) ^ (2 * (m + 1))) =
            ∑ m ∈ Finset.range K, ∑ j ∈ Finset.range (m + 1),
              (cat j : ℝ) * (cat (m - j) : ℝ) * (z⁻¹) ^ (2 * (m + 1)) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
        rw [hrhs, Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
          have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
          exact Sigma.ext h1 (heq_of_eq (by omega))
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]; exact ⟨by omega, by omega, by omega⟩
          · exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
        · intro p _
          simp only [Nat.add_sub_cancel_left]
      rw [hfib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [cat_succ, Fin.sum_univ_eq_sum_range (fun j => cat j * cat (m - j)), Nat.cast_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
    have hzsc : z * scTrunc K z = 1 + ∑ m ∈ Finset.range K, (cat (m + 1) : ℝ) * (z⁻¹) ^ (2 * (m + 1)) := by
      unfold scTrunc
      rw [Finset.mul_sum, Finset.sum_range_succ']
      rw [cat_zero]; simp only [Nat.cast_one, one_mul, mul_zero, zero_add, pow_one, mul_inv_cancel₀ hz]
      rw [add_comm]; congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 from rfl, pow_succ]
      calc z * ((cat (m + 1) : ℝ) * ((z⁻¹) ^ (2 * (m + 1)) * z⁻¹))
          = (cat (m + 1) : ℝ) * (z⁻¹) ^ (2 * (m + 1)) * (z * z⁻¹) := by ring
        _ = (cat (m + 1) : ℝ) * (z⁻¹) ^ (2 * (m + 1)) := by rw [mul_inv_cancel₀ hz, mul_one]
    linarith [hsplit, hlow, hzsc]

/-! ### Section 2: Narayana Numbers, Marchenko–Pastur Moments & `M36.mpStieltjes` Bridge -/

/-- Bad-pair count `C(n, s - 1) * C(n, s + 1)` (with `0` at `s = 0`). -/
def badCount (n s : ℕ) : ℕ :=
  if s = 0 then 0 else Nat.choose n (s - 1) * Nat.choose n (s + 1)

/-- Narayana number `N(n + 1, s) = C(n + 1, s + 1) * C(n + 1, s) / (n + 1)` (indexed by `k = n + 1`). -/
def narayana (n s : ℕ) : ℕ :=
  Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s / (n + 1)

/-- Exact Narayana determinant / reflection identity and divisibility. -/
theorem narayana_eq_det_and_dvd (n s : ℕ) (hs : s ≤ n) :
    (n + 1) ∣ Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s ∧
    badCount n s ≤ Nat.choose n s ^ 2 ∧
    narayana n s = Nat.choose n s ^ 2 - badCount n s := by
  have hkey : (n + 1) * (Nat.choose n s ^ 2 - badCount n s) =
      Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s ∧ badCount n s ≤ Nat.choose n s ^ 2 := by
    by_cases hs0 : s = 0
    · subst hs0
      simp [badCount]
    · have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
      have hbad : badCount n s = Nat.choose n (s - 1) * Nat.choose n (s + 1) := if_neg hs0
      have ha : Nat.choose n (s + 1) * (s + 1) = Nat.choose n s * (n - s) :=
        Nat.choose_succ_right_eq n s
      have hb : Nat.choose n s * s = Nat.choose n (s - 1) * (n - s + 1) := by
        have := Nat.choose_succ_right_eq n (s - 1)
        have h1 : s - 1 + 1 = s := by omega
        have h2 : n - (s - 1) = n - s + 1 := by omega
        rwa [h1, h2] at this
      have hprod : (Nat.choose n (s - 1) * Nat.choose n (s + 1)) * ((s + 1) * (n - s + 1)) =
          Nat.choose n s ^ 2 * (s * (n - s)) := by
        calc (Nat.choose n (s - 1) * Nat.choose n (s + 1)) * ((s + 1) * (n - s + 1))
            = (Nat.choose n (s + 1) * (s + 1)) * (Nat.choose n (s - 1) * (n - s + 1)) := by ring
          _ = (Nat.choose n s * (n - s)) * (Nat.choose n s * s) := by rw [ha, hb]
          _ = Nat.choose n s ^ 2 * (s * (n - s)) := by ring
      have hle_fac : s * (n - s) ≤ (s + 1) * (n - s + 1) := by nlinarith
      have hle : badCount n s ≤ Nat.choose n s ^ 2 := by
        rw [hbad]
        have hpos : 0 < (s + 1) * (n - s + 1) := by positivity
        nlinarith [hprod, hle_fac, hpos]
      have hleft : (n + 1) * Nat.choose n s = Nat.choose (n + 1) (s + 1) * (s + 1) := by
        simpa [mul_comm] using Nat.add_one_mul_choose_eq n s
      have hright : (n + 1) * Nat.choose n s = Nat.choose (n + 1) s * (n - s + 1) := by
        have hsym1 : Nat.choose n s = Nat.choose n (n - s) := (Nat.choose_symm hs).symm
        have hsym2 : Nat.choose (n + 1) s = Nat.choose (n + 1) (n - s + 1) := by
          have := (Nat.choose_symm (show s ≤ n + 1 by omega)).symm
          rwa [show n + 1 - s = n - s + 1 by omega] at this
        rw [hsym1, hsym2]
        simpa [mul_comm] using Nat.add_one_mul_choose_eq n (n - s)
      have hmul : (n + 1) * (Nat.choose n s ^ 2 - badCount n s) * ((s + 1) * (n - s + 1)) =
          Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s * ((s + 1) * (n - s + 1)) := by
        have hle' : Nat.choose n (s - 1) * Nat.choose n (s + 1) ≤ Nat.choose n s ^ 2 := hbad ▸ hle
        rw [hbad]; zify [hle', hs] at hprod hleft hright ⊢
        calc ((n : ℤ) + 1) * ((Nat.choose n s : ℤ) ^ 2 - (Nat.choose n (s - 1) : ℤ) * Nat.choose n (s + 1)) *
              (((s : ℤ) + 1) * ((n : ℤ) - s + 1))
            = ((n : ℤ) + 1) * ((Nat.choose n s : ℤ) ^ 2 * (((s : ℤ) + 1) * ((n : ℤ) - s + 1)) -
              (Nat.choose n (s - 1) : ℤ) * Nat.choose n (s + 1) * (((s : ℤ) + 1) * ((n : ℤ) - s + 1))) := by ring
          _ = ((n : ℤ) + 1) * ((Nat.choose n s : ℤ) ^ 2 * (((s : ℤ) + 1) * ((n : ℤ) - s + 1)) -
              (Nat.choose n s : ℤ) ^ 2 * ((s : ℤ) * ((n : ℤ) - s))) := by rw [hprod]
          _ = (((n : ℤ) + 1) * Nat.choose n s) * (((n : ℤ) + 1) * Nat.choose n s) := by ring
          _ = (Nat.choose (n + 1) (s + 1) * ((s : ℤ) + 1)) * (Nat.choose (n + 1) s * ((n : ℤ) - s + 1)) := by
              rw [← hleft, ← hright]
          _ = Nat.choose (n + 1) (s + 1) * Nat.choose (n + 1) s * (((s : ℤ) + 1) * ((n : ℤ) - s + 1)) := by ring
      exact ⟨Nat.eq_of_mul_eq_mul_right (by positivity) hmul, hle⟩
  refine ⟨⟨Nat.choose n s ^ 2 - badCount n s, hkey.1.symm⟩, hkey.2, ?_⟩
  unfold narayana
  rw [← hkey.1, Nat.mul_div_right _ (Nat.succ_pos n)]

lemma narayana_symm (n s : ℕ) (hs : s ≤ n) : narayana n (n - s) = narayana n s := by
  unfold narayana
  have h1 : Nat.choose (n + 1) (n - s + 1) = Nat.choose (n + 1) s := by
    rw [← Nat.choose_symm (show s ≤ n + 1 by omega), show n + 1 - s = n - s + 1 by omega]
  have h2 : Nat.choose (n + 1) (n - s) = Nat.choose (n + 1) (s + 1) := by
    rw [← Nat.choose_symm (show s + 1 ≤ n + 1 by omega), show n + 1 - (s + 1) = n - s by omega]
  rw [h1, h2, mul_comm]

/-- Good subset pairs `(A, B)` of `Fin n` with `|A| = |B|` and all prefix diffs `|B_{<m}| ≥ |A_{<m}|`. -/
def allGood (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.univ.filter fun p => p.1.card = p.2.card ∧ ∀ m ≤ n, 0 ≤ prefDiff p.1 p.2 m

/-- Good subset pairs of size `s`. -/
def goodPairs (n s : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (allGood n).filter fun p => p.1.card = s

private def swapPrefix {n : ℕ} (m : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    Finset (Fin n) × Finset (Fin n) :=
  ((p.2.filter fun i => i.val < m) ∪ (p.1.filter fun i => m ≤ i.val),
   (p.1.filter fun i => i.val < m) ∪ (p.2.filter fun i => m ≤ i.val))

private lemma mem_swapPrefix_fst {n : ℕ} (m : ℕ) (p : Finset (Fin n) × Finset (Fin n)) (i : Fin n) :
    i ∈ (swapPrefix m p).1 ↔ if i.val < m then i ∈ p.2 else i ∈ p.1 := by
  simp only [swapPrefix, Finset.mem_union, Finset.mem_filter]
  split_ifs with h <;> simp [h, not_le_of_gt, le_of_not_gt]

private lemma mem_swapPrefix_snd {n : ℕ} (m : ℕ) (p : Finset (Fin n) × Finset (Fin n)) (i : Fin n) :
    i ∈ (swapPrefix m p).2 ↔ if i.val < m then i ∈ p.1 else i ∈ p.2 := by
  simp only [swapPrefix, Finset.mem_union, Finset.mem_filter]
  split_ifs with h <;> simp [h, not_le_of_gt, le_of_not_gt]

private lemma swapPrefix_invol {n : ℕ} (m : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    swapPrefix m (swapPrefix m p) = p := by
  apply Prod.ext <;> ext i
  · rw [mem_swapPrefix_fst]; split_ifs <;> simp [mem_swapPrefix_snd, mem_swapPrefix_fst, *]
  · rw [mem_swapPrefix_snd]; split_ifs <;> simp [mem_swapPrefix_snd, mem_swapPrefix_fst, *]

private lemma swapPrefix_filter_lt {n : ℕ} (m r : ℕ) (hrm : r ≤ m)
    (p : Finset (Fin n) × Finset (Fin n)) :
    ((swapPrefix m p).1.filter fun i => i.val < r) = (p.2.filter fun i => i.val < r) ∧
    ((swapPrefix m p).2.filter fun i => i.val < r) = (p.1.filter fun i => i.val < r) := by
  constructor <;> ext i <;> simp only [Finset.mem_filter, mem_swapPrefix_fst, mem_swapPrefix_snd]
  · constructor
    · rintro ⟨h1, h2⟩; rw [if_pos (lt_of_lt_of_le h2 hrm)] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [if_pos (lt_of_lt_of_le h2 hrm)]; exact h1, h2⟩
  · constructor
    · rintro ⟨h1, h2⟩; rw [if_pos (lt_of_lt_of_le h2 hrm)] at h1; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [if_pos (lt_of_lt_of_le h2 hrm)]; exact h1, h2⟩

private lemma prefDiff_swapPrefix_le {n : ℕ} (m r : ℕ) (hrm : r ≤ m)
    (p : Finset (Fin n) × Finset (Fin n)) :
    prefDiff (swapPrefix m p).1 (swapPrefix m p).2 r = -prefDiff p.1 p.2 r := by
  obtain ⟨h1, h2⟩ := swapPrefix_filter_lt m r hrm p
  unfold prefDiff; rw [h1, h2]; ring

private lemma card_swapPrefix {n : ℕ} (m : ℕ) (p : Finset (Fin n) × Finset (Fin n)) :
    ((swapPrefix m p).1.card : ℤ) = (p.1.card : ℤ) + prefDiff p.1 p.2 m ∧
    ((swapPrefix m p).2.card : ℤ) = (p.2.card : ℤ) - prefDiff p.1 p.2 m := by
  have hsplit : ∀ S : Finset (Fin n),
      S.card = (S.filter fun i => i.val < m).card + (S.filter fun i => m ≤ i.val).card := by
    intro S
    simpa [not_lt] using (Finset.card_filter_add_card_filter_not
      (s := S) (p := fun i : Fin n => i.val < m)).symm
  have hd1 : Disjoint (p.2.filter fun i : Fin n => i.val < m) (p.1.filter fun i => m ≤ i.val) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint (p.1.filter fun i : Fin n => i.val < m) (p.2.filter fun i => m ≤ i.val) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have h1 : (swapPrefix m p).1.card =
      (p.2.filter fun i => i.val < m).card + (p.1.filter fun i => m ≤ i.val).card :=
    Finset.card_union_of_disjoint hd1
  have h2 : (swapPrefix m p).2.card =
      (p.1.filter fun i => i.val < m).card + (p.2.filter fun i => m ≤ i.val).card :=
    Finset.card_union_of_disjoint hd2
  have hs1 := hsplit p.1
  have hs2 := hsplit p.2
  unfold prefDiff; omega

theorem card_goodPairs_eq_narayana (n s : ℕ) (hs : s ≤ n) :
    (goodPairs n s).card = narayana n s := by
  let total := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    fun p => p.1.card = s ∧ p.2.card = s
  let bad := total.filter fun p => ∃ m ≤ n, prefDiff p.1 p.2 m < 0
  let alt := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter
    fun q => q.1.card + 1 = s ∧ q.2.card = s + 1
  have hpart : (goodPairs n s).card + bad.card = total.card := by
    have heq : goodPairs n s = total.filter fun p => ¬∃ m ≤ n, prefDiff p.1 p.2 m < 0 := by
      ext p; simp only [goodPairs, allGood, total, Finset.mem_filter, Finset.mem_univ, true_and,
        not_exists, not_and, not_lt]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, by omega⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, h3⟩, h1⟩
    rw [heq, add_comm]; exact Finset.card_filter_add_card_filter_not _
  have htot : total.card = Nat.choose n s ^ 2 := by
    have heq : total = Finset.powersetCard s (Finset.univ : Finset (Fin n)) ×ˢ
        Finset.powersetCard s (Finset.univ : Finset (Fin n)) := by
      ext p; simp [total, Finset.mem_powersetCard]
    rw [heq, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, sq]
  have halt : alt.card = badCount n s := by
    by_cases hs0 : s = 0
    · subst hs0
      have hemp : alt = ∅ := by ext q; simp [alt]
      simp [hemp, badCount]
    · have heq : alt = Finset.powersetCard (s - 1) (Finset.univ : Finset (Fin n)) ×ˢ
          Finset.powersetCard (s + 1) (Finset.univ : Finset (Fin n)) := by
        ext q; simp [alt, Finset.mem_powersetCard]; omega
      rw [heq, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, badCount, if_neg hs0]
  have hbij : bad.card = alt.card := by
    let firstNeg (p : Finset (Fin n) × Finset (Fin n)) (h : ∃ m ≤ n, prefDiff p.1 p.2 m < 0) : ℕ :=
      Nat.find h
    let firstPos (q : Finset (Fin n) × Finset (Fin n)) (h : ∃ m ≤ n, 1 ≤ prefDiff q.1 q.2 m) : ℕ :=
      Nat.find h
    have hspecN : ∀ (p : Finset (Fin n) × Finset (Fin n)) (h : ∃ m ≤ n, prefDiff p.1 p.2 m < 0),
        Nat.find h ≤ n ∧ prefDiff p.1 p.2 (Nat.find h) = -1 ∧
        ∀ r < Nat.find h, 0 ≤ prefDiff p.1 p.2 r := by
      intro p h
      have hs' := Nat.find_spec h
      have hmin : ∀ r < Nat.find h, 0 ≤ prefDiff p.1 p.2 r := fun r hr => by
        have := Nat.find_min h hr
        by_contra hc; push_neg at hc; exact this ⟨by omega, hc⟩
      have hm_pos : 1 ≤ Nat.find h := by
        by_contra h0; have : Nat.find h = 0 := by omega
        rw [this, prefDiff_zero] at hs'; omega
      have hprev := hmin (Nat.find h - 1) (by omega)
      have hstep := prefDiff_succ p.1 p.2 (m := Nat.find h - 1) (by omega)
      have hsub : Nat.find h - 1 + 1 = Nat.find h := by omega
      rw [hsub] at hstep
      have heq : prefDiff p.1 p.2 (Nat.find h) = -1 := by split_ifs at hstep <;> omega
      exact ⟨hs'.1, heq, hmin⟩
    have hspecP : ∀ (q : Finset (Fin n) × Finset (Fin n)) (h : ∃ m ≤ n, 1 ≤ prefDiff q.1 q.2 m),
        Nat.find h ≤ n ∧ prefDiff q.1 q.2 (Nat.find h) = 1 ∧
        ∀ r < Nat.find h, prefDiff q.1 q.2 r ≤ 0 := by
      intro q h
      have hs' := Nat.find_spec h
      have hmin : ∀ r < Nat.find h, prefDiff q.1 q.2 r ≤ 0 := fun r hr => by
        have := Nat.find_min h hr
        by_contra hc; push_neg at hc; exact this ⟨by omega, by omega⟩
      have hm_pos : 1 ≤ Nat.find h := by
        by_contra h0; have : Nat.find h = 0 := by omega
        rw [this, prefDiff_zero] at hs'; omega
      have hprev := hmin (Nat.find h - 1) (by omega)
      have hstep := prefDiff_succ q.1 q.2 (m := Nat.find h - 1) (by omega)
      have hsub : Nat.find h - 1 + 1 = Nat.find h := by omega
      rw [hsub] at hstep
      have heq : prefDiff q.1 q.2 (Nat.find h) = 1 := by split_ifs at hstep <;> omega
      exact ⟨hs'.1, heq, hmin⟩
    refine Finset.card_bij
      (fun p hp => swapPrefix (firstNeg p (Finset.mem_filter.mp hp).2) p) ?_ ?_ ?_
    · intro p hp
      have ⟨hc1, hc2⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hn := (Finset.mem_filter.mp hp).2
      have hv := (hspecN p hn).2.1
      obtain ⟨hd1, hd2⟩ := card_swapPrefix (firstNeg p hn) p
      dsimp only; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩ <;> omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      obtain ⟨_, hv1, hmin1⟩ := hspecN p₁ h1
      obtain ⟨_, hv2, hmin2⟩ := hspecN p₂ h2
      have hm_eq : firstNeg p₁ h1 = firstNeg p₂ h2 := by
        have hf1 : ∀ r ≤ firstNeg p₁ h1,
            prefDiff (swapPrefix (firstNeg p₁ h1) p₁).1 (swapPrefix (firstNeg p₁ h1) p₁).2 r =
              -prefDiff p₁.1 p₁.2 r := fun r hr => prefDiff_swapPrefix_le _ r hr p₁
        have hf2 : ∀ r ≤ firstNeg p₂ h2,
            prefDiff (swapPrefix (firstNeg p₂ h2) p₂).1 (swapPrefix (firstNeg p₂ h2) p₂).2 r =
              -prefDiff p₂.1 p₂.2 r := fun r hr => prefDiff_swapPrefix_le _ r hr p₂
        dsimp only at heq; rw [heq] at hf1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hf1 _ le_rfl; have := hf2 _ (le_of_lt hlt); have := hmin2 _ hlt; omega
        · have := hf2 _ le_rfl; have := hf1 _ (le_of_lt hgt); have := hmin1 _ hgt; omega
      dsimp only at heq; rw [hm_eq] at heq
      calc p₁ = swapPrefix (firstNeg p₂ h2) (swapPrefix (firstNeg p₂ h2) p₁) :=
            (swapPrefix_invol _ _).symm
        _ = swapPrefix (firstNeg p₂ h2) (swapPrefix (firstNeg p₂ h2) p₂) := by rw [heq]
        _ = p₂ := swapPrefix_invol _ _
    · intro q hq
      have ⟨hc1, hc2⟩ := (Finset.mem_filter.mp hq).2
      have hexP : ∃ m ≤ n, 1 ≤ prefDiff q.1 q.2 m := ⟨n, le_rfl, by rw [prefDiff_self]; omega⟩
      obtain ⟨hm, hv, hmin⟩ := hspecP q hexP
      let m := firstPos q hexP
      let p := swapPrefix m q
      obtain ⟨hd1, hd2⟩ := card_swapPrefix m q
      have hpc1 : p.1.card = s := by dsimp only [p]; omega
      have hpc2 : p.2.card = s := by dsimp only [p]; omega
      have hpn : ∃ r ≤ n, prefDiff p.1 p.2 r < 0 :=
        ⟨m, hm, by rw [prefDiff_swapPrefix_le m m le_rfl q, hv]; omega⟩
      have hm_eq : firstNeg p hpn = m := by
        apply le_antisymm
        · exact Nat.find_min' hpn ⟨hm, by rw [prefDiff_swapPrefix_le m m le_rfl q, hv]; omega⟩
        · by_contra hlt; push_neg at hlt
          have hsp := (hspecN p hpn).2.1
          rw [prefDiff_swapPrefix_le m (firstNeg p hpn) (le_of_lt hlt) q] at hsp
          have := hmin (firstNeg p hpn) hlt; omega
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc1, hpc2⟩, hpn⟩, ?_⟩
      change swapPrefix (firstNeg p hpn) p = q
      rw [hm_eq]; exact swapPrefix_invol m q
  rw [(narayana_eq_det_and_dvd n s hs).2.2]
  rw [htot, hbij, halt] at hpart; omega

/-- Narayana polynomial `∑_{s=0}^n N(n + 1, s) γ^s` (= `mpMoment γ (n + 1)`). -/
def mpPoly (n : ℕ) (γ : ℝ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1), (narayana n s : ℝ) * γ ^ s

/-- Marchenko–Pastur moment sequence: `mpMoment γ 0 = 1`, `mpMoment γ (n + 1) = mpPoly n γ`. -/
def mpMoment (γ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => mpPoly n γ

private lemma mpPoly_eq_sum_allGood (n : ℕ) (γ : ℝ) :
    mpPoly n γ = ∑ p ∈ allGood n, γ ^ p.1.card := by
  have hmaps : ∀ p ∈ allGood n, p.1.card ∈ Finset.range (n + 1) := fun p _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      calc p.1.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold mpPoly
  refine Finset.sum_congr rfl fun s hs => ?_
  have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hfib : (allGood n).filter (fun p => p.1.card = s) = goodPairs n s := rfl
  rw [hfib, Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]]
  rw [Finset.sum_const, nsmul_eq_mul, card_goodPairs_eq_narayana n s hle]

private lemma mpPoly_zero (γ : ℝ) : mpPoly 0 γ = 1 := by
  simp [mpPoly, narayana]

private def shiftFin {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  S.image Fin.succ

private lemma card_shiftFin {n : ℕ} (S : Finset (Fin n)) : (shiftFin S).card = S.card :=
  Finset.card_image_of_injective S (Fin.succ_injective n)

private lemma card_shiftFin_filter_lt_succ {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    ((shiftFin S).filter fun i : Fin (n + 1) => i.val < m + 1).card =
      (S.filter fun i : Fin n => i.val < m).card := by
  symm
  refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, shiftFin, Finset.mem_image] at hi ⊢
    exact ⟨⟨i, hi.1, rfl⟩, Nat.succ_lt_succ hi.2⟩
  · intro i₁ _ i₂ _ h; exact Fin.succ_injective n h
  · intro j hj
    simp only [Finset.mem_filter, shiftFin, Finset.mem_image] at hj
    rcases hj.1 with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, Nat.lt_of_succ_lt_succ hj.2⟩, rfl⟩

private lemma prefDiff_shiftFin {n : ℕ} (A B : Finset (Fin n)) (m : ℕ) :
    prefDiff (shiftFin A) (shiftFin B) (m + 1) = prefDiff A B m := by
  unfold prefDiff
  rw [card_shiftFin_filter_lt_succ B m, card_shiftFin_filter_lt_succ A m]

private lemma zero_not_mem_shiftFin {n : ℕ} (S : Finset (Fin n)) :
    (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ shiftFin S := by
  simp only [shiftFin, Finset.mem_image, not_exists, not_and]
  intro i _ h
  have := congrArg Fin.val h
  simp at this

private lemma card_insert_zero_shiftFin_filter_lt_succ {n : ℕ} (S : Finset (Fin n)) (m : ℕ) :
    ((insert (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (shiftFin S)).filter fun i => i.val < m + 1).card =
      (S.filter fun i : Fin n => i.val < m).card + 1 := by
  have heq : (insert (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) (shiftFin S)).filter
      (fun i => i.val < m + 1) =
      insert ⟨0, Nat.succ_pos n⟩ ((shiftFin S).filter fun i => i.val < m + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hi, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hi, hlt⟩
    · rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨Or.inl rfl, Nat.succ_pos m⟩
      · exact ⟨Or.inr hi, hlt⟩
  have hnot : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ (shiftFin S).filter fun i => i.val < m + 1 :=
    fun h => zero_not_mem_shiftFin S (Finset.mem_filter.mp h).1
  rw [heq, Finset.card_insert_of_notMem hnot, card_shiftFin_filter_lt_succ]

private lemma prefDiff_insert_zero_shiftFin {n : ℕ} (A B : Finset (Fin n)) (m : ℕ) :
    prefDiff (insert ⟨0, Nat.succ_pos n⟩ (shiftFin A))
      (insert ⟨0, Nat.succ_pos n⟩ (shiftFin B)) (m + 1) = prefDiff A B m := by
  unfold prefDiff
  rw [card_insert_zero_shiftFin_filter_lt_succ B m, card_insert_zero_shiftFin_filter_lt_succ A m]
  push_cast; ring

private lemma unshift_spec {n : ℕ} (S : Finset (Fin (n + 1)))
    (h0 : (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)) ∉ S) :
    shiftFin (Finset.univ.filter fun i : Fin n => i.succ ∈ S) = S := by
  ext j
  simp only [shiftFin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hj
    cases j using Fin.cases with
    | zero => exact False.elim (h0 hj)
    | succ i => exact ⟨i, hj, rfl⟩

private lemma mpPoly_succ (n : ℕ) (γ : ℝ) :
    mpPoly (n + 1) γ = (1 + γ) * mpPoly n γ +
      γ * ∑ a : Fin n, mpPoly a.val γ * mpPoly (n - 1 - a.val) γ := by
  rw [mpPoly_eq_sum_allGood (n + 1) γ]
  let z0 : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let c00 := (allGood (n + 1)).filter fun p => z0 ∉ p.1 ∧ z0 ∉ p.2
  let c11 := (allGood (n + 1)).filter fun p => z0 ∈ p.1 ∧ z0 ∈ p.2
  let c01 := (allGood (n + 1)).filter fun p => z0 ∉ p.1 ∧ z0 ∈ p.2
  have hpart : ∑ p ∈ allGood (n + 1), γ ^ p.1.card =
      (∑ p ∈ c00, γ ^ p.1.card) + (∑ p ∈ c11, γ ^ p.1.card) + (∑ p ∈ c01, γ ^ p.1.card) := by
    have hunion : allGood (n + 1) = (c00 ∪ c11) ∪ c01 := by
      ext p; simp only [Finset.mem_union, c00, c11, c01, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h1 : z0 ∈ p.1 <;> by_cases h2 : z0 ∈ p.2
        · exact Or.inl (Or.inr ⟨hp, h1, h2⟩)
        · exfalso
          have hge := (Finset.mem_filter.mp hp).2.2 1 (by omega)
          have hstep := prefDiff_succ p.1 p.2 (m := 0) (Nat.succ_pos n)
          change prefDiff p.1 p.2 1 =
            prefDiff p.1 p.2 0 + (if z0 ∈ p.2 then 1 else 0) - (if z0 ∈ p.1 then 1 else 0) at hstep
          rw [prefDiff_zero, if_neg h2, if_pos h1] at hstep
          omega
        · exact Or.inr ⟨hp, h1, h2⟩
        · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hd1 : Disjoint c00 c11 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
    have hd2 : Disjoint (c00 ∪ c11) c01 := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_union.mp h1 with h | h
      · exact (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp h2).2.2
      · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h).2.1
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  have hsum00 : ∑ p ∈ c00, γ ^ p.1.card = mpPoly n γ := by
    rw [mpPoly_eq_sum_allGood n γ]; symm
    refine Finset.sum_bij (fun p _ => (shiftFin p.1, shiftFin p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      have ⟨hcard, hnn⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        zero_not_mem_shiftFin p.1, zero_not_mem_shiftFin p.2⟩
      · rw [card_shiftFin, card_shiftFin, hcard]
      · intro m hm
        cases m with
        | zero => rw [prefDiff_zero]
        | succ m => rw [prefDiff_shiftFin]; exact hnn m (by omega)
    · intro p₁ _ p₂ _ h
      have h1 : shiftFin p₁.1 = shiftFin p₂.1 := congrArg Prod.fst h
      have h2 : shiftFin p₁.2 = shiftFin p₂.2 := congrArg Prod.snd h
      exact Prod.ext
        (Finset.image_injective (Fin.succ_injective n) h1)
        (Finset.image_injective (Fin.succ_injective n) h2)
    · intro q hq
      have hqG := (Finset.mem_filter.mp hq).1
      have ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hq).2
      have ⟨hcard, hnn⟩ := (Finset.mem_filter.mp hqG).2
      let A : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ q.1
      let B : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ q.2
      have hA : shiftFin A = q.1 := unshift_spec q.1 hz1
      have hB : shiftFin B = q.2 := unshift_spec q.2 hz2
      refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hA hB⟩
      · rw [← card_shiftFin A, ← card_shiftFin B, hA, hB, hcard]
      · intro m hm
        rw [← prefDiff_shiftFin A B m, hA, hB]; exact hnn (m + 1) (by omega)
    · intro p _; simp [card_shiftFin]
  have hsum11 : ∑ p ∈ c11, γ ^ p.1.card = γ * mpPoly n γ := by
    rw [mpPoly_eq_sum_allGood n γ, Finset.mul_sum]; symm
    refine Finset.sum_bij (fun p _ => (insert z0 (shiftFin p.1), insert z0 (shiftFin p.2))) ?_ ?_ ?_ ?_
    · intro p hp
      have ⟨hcard, hnn⟩ := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_insert_self z0 _, Finset.mem_insert_self z0 _⟩
      · rw [Finset.card_insert_of_notMem (zero_not_mem_shiftFin p.1),
            Finset.card_insert_of_notMem (zero_not_mem_shiftFin p.2),
            card_shiftFin, card_shiftFin, hcard]
      · intro m hm
        cases m with
        | zero => rw [prefDiff_zero]
        | succ m => rw [prefDiff_insert_zero_shiftFin]; exact hnn m (by omega)
    · intro p₁ _ p₂ _ h
      have h1 : insert z0 (shiftFin p₁.1) = insert z0 (shiftFin p₂.1) := congrArg Prod.fst h
      have h2 : insert z0 (shiftFin p₁.2) = insert z0 (shiftFin p₂.2) := congrArg Prod.snd h
      have hs1 : shiftFin p₁.1 = shiftFin p₂.1 := by
        ext i; by_cases hi : i = z0
        · subst hi; simp [zero_not_mem_shiftFin]
        · have hm := Finset.ext_iff.mp h1 i; simpa [hi] using hm
      have hs2 : shiftFin p₁.2 = shiftFin p₂.2 := by
        ext i; by_cases hi : i = z0
        · subst hi; simp [zero_not_mem_shiftFin]
        · have hm := Finset.ext_iff.mp h2 i; simpa [hi] using hm
      exact Prod.ext
        (Finset.image_injective (Fin.succ_injective n) hs1)
        (Finset.image_injective (Fin.succ_injective n) hs2)
    · intro q hq
      have hqG := (Finset.mem_filter.mp hq).1
      have ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hq).2
      have ⟨hcard, hnn⟩ := (Finset.mem_filter.mp hqG).2
      let A : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ q.1
      let B : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ q.2
      have hA0 : shiftFin A = q.1.erase z0 := by
        rw [← unshift_spec (q.1.erase z0) (Finset.notMem_erase z0 q.1)]
        congr 1; ext i; simp [A, Finset.mem_erase, z0, Fin.ext_iff]
      have hB0 : shiftFin B = q.2.erase z0 := by
        rw [← unshift_spec (q.2.erase z0) (Finset.notMem_erase z0 q.2)]
        congr 1; ext i; simp [B, Finset.mem_erase, z0, Fin.ext_iff]
      have hA : insert z0 (shiftFin A) = q.1 := by rw [hA0, Finset.insert_erase hz1]
      have hB : insert z0 (shiftFin B) = q.2 := by rw [hB0, Finset.insert_erase hz2]
      refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, Prod.ext hA hB⟩
      · have h1 := congrArg Finset.card hA
        have h2 := congrArg Finset.card hB
        rw [Finset.card_insert_of_notMem (zero_not_mem_shiftFin A), card_shiftFin] at h1
        rw [Finset.card_insert_of_notMem (zero_not_mem_shiftFin B), card_shiftFin] at h2
        omega
      · intro m hm
        rw [← prefDiff_insert_zero_shiftFin A B m, hA, hB]; exact hnn (m + 1) (by omega)
    · intro p _
      rw [Finset.card_insert_of_notMem (zero_not_mem_shiftFin p.1), card_shiftFin, pow_succ']
  have hsum01 : ∑ p ∈ c01, γ ^ p.1.card =
      γ * ∑ a : Fin n, mpPoly a.val γ * mpPoly (n - 1 - a.val) γ := by
    let T := Sigma fun a : Fin n => (Finset (Fin a.val) × Finset (Fin a.val)) × (Finset (Fin (n - 1 - a.val)) × Finset (Fin (n - 1 - a.val)))
    let emb1 (a : Fin n) (A₁ : Finset (Fin a.val)) (A₂ : Finset (Fin (n - 1 - a.val))) :
        Finset (Fin (n + 1)) :=
      {⟨a.val + 1, by (try dsimp only); omega⟩} ∪
      (A₁.image fun i => ⟨i.val + 1, by (try dsimp only); omega⟩) ∪
      (A₂.image fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩)
    let emb2 (a : Fin n) (B₁ : Finset (Fin a.val)) (B₂ : Finset (Fin (n - 1 - a.val))) :
        Finset (Fin (n + 1)) :=
      {z0} ∪
      (B₁.image fun i => ⟨i.val + 1, by (try dsimp only); omega⟩) ∪
      (B₂.image fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩)
    have hcard_emb1 : ∀ (a : Fin n) (A₁ : Finset (Fin a.val)) (A₂ : Finset (Fin (n - 1 - a.val))) (m : ℕ),
        ((emb1 a A₁ A₂).filter fun i => i.val < m).card =
          (if a.val + 1 < m then 1 else 0) +
          (A₁.filter fun i => i.val < m - 1).card +
          (A₂.filter fun i => i.val < m - (a.val + 2)).card := by
      intro a A₁ A₂ m
      let p0 : Finset (Fin (n + 1)) := if a.val + 1 < m then {⟨a.val + 1, by (try dsimp only); omega⟩} else ∅
      let p1 : Finset (Fin (n + 1)) :=
        (A₁.filter fun i => i.val < m - 1).image fun i => ⟨i.val + 1, by (try dsimp only); omega⟩
      let p2 : Finset (Fin (n + 1)) :=
        (A₂.filter fun i => i.val < m - (a.val + 2)).image fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩
      have hun : (emb1 a A₁ A₂).filter (fun i => i.val < m) = p0 ∪ p1 ∪ p2 := by
        ext i; simp only [Finset.mem_filter, emb1, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, p0, p1, p2]
        constructor
        · rintro ⟨(rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, hlt⟩
          · left; left; rw [if_pos hlt]; simp
          · left; right; exact ⟨j, ⟨hj, by dsimp only at hlt; omega⟩, rfl⟩
          · right; exact ⟨j, ⟨hj, by dsimp only at hlt; omega⟩, rfl⟩
        · rintro ((h0 | ⟨j, ⟨hj, hlt⟩, rfl⟩) | ⟨j, ⟨hj, hlt⟩, rfl⟩)
          · by_cases ha : a.val + 1 < m
            · rw [if_pos ha, Finset.mem_singleton] at h0; subst h0; exact ⟨Or.inl (Or.inl rfl), ha⟩
            · simp [ha] at h0
          · exact ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), by dsimp only; omega⟩
          · exact ⟨Or.inr ⟨j, hj, rfl⟩, by dsimp only; omega⟩
      have hd01 : Disjoint p0 p1 := by
        rw [Finset.disjoint_left]; intro i h0 h1
        by_cases ha : a.val + 1 < m
        · simp only [p0, if_pos ha, Finset.mem_singleton] at h0; subst h0
          simp only [p1, Finset.mem_image, Finset.mem_filter] at h1
          rcases h1 with ⟨j, _, heq⟩; have := congrArg Fin.val heq; dsimp only at this; have := j.isLt; omega
        · simp [p0, ha] at h0
      have hd012 : Disjoint (p0 ∪ p1) p2 := by
        rw [Finset.disjoint_left]; intro i h01 h2
        simp only [p2, Finset.mem_image, Finset.mem_filter] at h2
        rcases h2 with ⟨j2, _, rfl⟩
        rcases Finset.mem_union.mp h01 with h0 | h1
        · by_cases ha : a.val + 1 < m
          · simp only [p0, if_pos ha, Finset.mem_singleton] at h0
            have := congrArg Fin.val h0; dsimp only at this; omega
          · simp [p0, ha] at h0
        · simp only [p1, Finset.mem_image, Finset.mem_filter] at h1
          rcases h1 with ⟨j1, _, heq⟩; have := congrArg Fin.val heq; dsimp only at this; have := j1.isLt; omega
      have hc0 : p0.card = if a.val + 1 < m then 1 else 0 := by by_cases ha : a.val + 1 < m <;> simp [p0, ha]
      have hc1 : p1.card = (A₁.filter fun i => i.val < m - 1).card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have hc2 : p2.card = (A₂.filter fun i => i.val < m - (a.val + 2)).card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hun, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
    have hcard_emb2 : ∀ (a : Fin n) (B₁ : Finset (Fin a.val)) (B₂ : Finset (Fin (n - 1 - a.val))) (m : ℕ),
        ((emb2 a B₁ B₂).filter fun i => i.val < m).card =
          (if 0 < m then 1 else 0) +
          (B₁.filter fun i => i.val < m - 1).card +
          (B₂.filter fun i => i.val < m - (a.val + 2)).card := by
      intro a B₁ B₂ m
      let p0 : Finset (Fin (n + 1)) := if 0 < m then {z0} else ∅
      let p1 : Finset (Fin (n + 1)) :=
        (B₁.filter fun i => i.val < m - 1).image fun i => ⟨i.val + 1, by (try dsimp only); omega⟩
      let p2 : Finset (Fin (n + 1)) :=
        (B₂.filter fun i => i.val < m - (a.val + 2)).image fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩
      have hun : (emb2 a B₁ B₂).filter (fun i => i.val < m) = p0 ∪ p1 ∪ p2 := by
        ext i; simp only [Finset.mem_filter, emb2, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, p0, p1, p2]
        constructor
        · rintro ⟨(rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, hlt⟩
          · left; left; rw [if_pos hlt]; simp
          · left; right; exact ⟨j, ⟨hj, by dsimp only at hlt; omega⟩, rfl⟩
          · right; exact ⟨j, ⟨hj, by dsimp only at hlt; omega⟩, rfl⟩
        · rintro ((h0 | ⟨j, ⟨hj, hlt⟩, rfl⟩) | ⟨j, ⟨hj, hlt⟩, rfl⟩)
          · by_cases hm : 0 < m
            · rw [if_pos hm, Finset.mem_singleton] at h0; subst h0; exact ⟨Or.inl (Or.inl rfl), hm⟩
            · simp [hm] at h0
          · exact ⟨Or.inl (Or.inr ⟨j, hj, rfl⟩), by dsimp only; omega⟩
          · exact ⟨Or.inr ⟨j, hj, rfl⟩, by dsimp only; omega⟩
      have hd01 : Disjoint p0 p1 := by
        rw [Finset.disjoint_left]; intro i h0 h1
        by_cases hm : 0 < m
        · simp only [p0, if_pos hm, Finset.mem_singleton] at h0; subst h0
          simp only [p1, Finset.mem_image, Finset.mem_filter] at h1
          rcases h1 with ⟨j, _, heq⟩; have := congrArg Fin.val heq; simp [z0] at this
        · simp [p0, hm] at h0
      have hd012 : Disjoint (p0 ∪ p1) p2 := by
        rw [Finset.disjoint_left]; intro i h01 h2
        simp only [p2, Finset.mem_image, Finset.mem_filter] at h2
        rcases h2 with ⟨j2, _, rfl⟩
        rcases Finset.mem_union.mp h01 with h0 | h1
        · by_cases hm : 0 < m
          · simp only [p0, if_pos hm, Finset.mem_singleton] at h0
            have := congrArg Fin.val h0; simp [z0] at this
          · simp [p0, hm] at h0
        · simp only [p1, Finset.mem_image, Finset.mem_filter] at h1
          rcases h1 with ⟨j1, _, heq⟩; have := congrArg Fin.val heq; dsimp only at this; have := j1.isLt; omega
      have hc0 : p0.card = if 0 < m then 1 else 0 := by by_cases hm : 0 < m <;> simp [p0, hm]
      have hc1 : p1.card = (B₁.filter fun i => i.val < m - 1).card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      have hc2 : p2.card = (B₂.filter fun i => i.val < m - (a.val + 2)).card :=
        Finset.card_image_of_injective _ fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [hun, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
    have hpref_emb : ∀ (a : Fin n) (A₁ B₁ : Finset (Fin a.val))
        (A₂ B₂ : Finset (Fin (n - 1 - a.val))) (m : ℕ),
        prefDiff (emb1 a A₁ A₂) (emb2 a B₁ B₂) m =
          (if 0 < m then (1 : ℤ) else 0) - (if a.val + 1 < m then (1 : ℤ) else 0) +
          prefDiff A₁ B₁ (m - 1) + prefDiff A₂ B₂ (m - (a.val + 2)) := by
      intro a A₁ B₁ A₂ B₂ m
      unfold prefDiff
      rw [hcard_emb1, hcard_emb2]
      push_cast; ring
    let Tset : Finset T := Finset.univ.sigma fun a : Fin n => allGood a.val ×ˢ allGood (n - 1 - a.val)
    have hrhs : γ * ∑ a : Fin n, mpPoly a.val γ * mpPoly (n - 1 - a.val) γ =
        ∑ x ∈ Tset, γ ^ (1 + x.2.1.1.card + x.2.2.1.card) := by
      rw [Finset.mul_sum]
      calc ∑ a : Fin n, γ * (mpPoly a.val γ * mpPoly (n - 1 - a.val) γ)
          = ∑ a : Fin n, ∑ q ∈ allGood a.val ×ˢ allGood (n - 1 - a.val),
              γ ^ (1 + q.1.1.card + q.2.1.card) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [mpPoly_eq_sum_allGood a.val γ, mpPoly_eq_sum_allGood (n - 1 - a.val) γ,
                Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [show 1 + q₁.1.card + q₂.1.card = (q₁.1.card + q₂.1.card) + 1 by (try dsimp only); omega,
                pow_succ', pow_add]
        _ = ∑ x ∈ Tset, γ ^ (1 + x.2.1.1.card + x.2.2.1.card) := by
            dsimp only [Tset]; rw [Finset.sum_sigma]
            exact Finset.sum_congr rfl fun a _ => (Finset.sum_product _ _ _).symm
    rw [hrhs]; symm
    refine Finset.sum_bij (fun (x : T) _ => (emb1 x.1 x.2.1.1 x.2.2.1, emb2 x.1 x.2.1.2 x.2.2.2))
      ?_ ?_ ?_ ?_
    · intro x hx
      have hx1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).1).2
      have hx2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx).2).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_, ?_⟩
      · have h1 := hcard_emb1 x.1 x.2.1.1 x.2.2.1 (n + 1)
        have h2 := hcard_emb2 x.1 x.2.1.2 x.2.2.2 (n + 1)
        rw [Finset.filter_true_of_mem fun i _ => i.isLt] at h1 h2
        rw [Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega] at h1 h2
        rw [Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega] at h1 h2
        rw [if_pos (by (try dsimp only); omega)] at h1 h2
        rw [h1, h2, hx1.1, hx2.1]
      · intro m hm
        rw [hpref_emb]
        by_cases hm0 : m = 0
        · subst hm0; simp [prefDiff_zero]
        · by_cases hm1 : m ≤ x.1.val + 1
          · rw [if_pos (by (try dsimp only); omega), if_neg (by (try dsimp only); omega)]
            have h2z : m - (x.1.val + 2) = 0 := by (try dsimp only); omega
            rw [h2z, prefDiff_zero]
            have := hx1.2 (m - 1) (by (try dsimp only); omega); omega
          · rw [if_pos (by (try dsimp only); omega), if_pos (by (try dsimp only); omega)]
            have h1f : prefDiff x.2.1.1 x.2.1.2 (m - 1) = 0 := by
              have hcl : ∀ S : Finset (Fin x.1.val), (S.filter fun i => i.val < m - 1) = S :=
                fun S => Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
              unfold prefDiff; rw [hcl, hcl, hx1.1]; ring
            rw [h1f]
            have := hx2.2 (m - (x.1.val + 2)) (by (try dsimp only); omega); omega
      · simp only [emb1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, z0]
        rintro ((h | ⟨j, _, h⟩) | ⟨j, _, h⟩) <;> (have := congrArg Fin.val h; dsimp only at this; omega)
      · simp only [emb2, Finset.mem_union, Finset.mem_singleton, true_or]
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx1₁ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₁).2).1).2
      have hx1₂ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hx₂).2).1).2
      have hfirst : ∀ (x : T),
          (∀ r ≤ x.1.val, 0 ≤ prefDiff x.2.1.1 x.2.1.2 r) →
          x.2.1.1.card = x.2.1.2.card →
          prefDiff (emb1 x.1 x.2.1.1 x.2.2.1) (emb2 x.1 x.2.1.2 x.2.2.2) (x.1.val + 2) = 0 ∧
          ∀ m, 1 ≤ m → m < x.1.val + 2 →
            0 < prefDiff (emb1 x.1 x.2.1.1 x.2.2.1) (emb2 x.1 x.2.1.2 x.2.2.2) m := by
        intro x hnn hcd
        constructor
        · rw [hpref_emb, if_pos (by (try dsimp only); omega), if_pos (by (try dsimp only); omega),
              show x.1.val + 2 - 1 = x.1.val + 1 by (try dsimp only); omega,
              show x.1.val + 2 - (x.1.val + 2) = 0 by (try dsimp only); omega, prefDiff_zero]
          have h1f : prefDiff x.2.1.1 x.2.1.2 (x.1.val + 1) = 0 := by
            have hcl : ∀ S : Finset (Fin x.1.val), (S.filter fun i => i.val < x.1.val + 1) = S :=
              fun S => Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
            unfold prefDiff; rw [hcl, hcl, hcd]; ring
          rw [h1f]; ring
        · intro m hm1 hm2
          rw [hpref_emb, if_pos (by (try dsimp only); omega), if_neg (by (try dsimp only); omega),
              show m - (x.1.val + 2) = 0 by (try dsimp only); omega, prefDiff_zero]
          have := hnn (m - 1) (by (try dsimp only); omega); omega
      have ha_eq : x₁.1 = x₂.1 := by
        have hf1 := hfirst x₁ hx1₁.2 hx1₁.1
        have hf2 := hfirst x₂ hx1₂.2 hx1₂.1
        have h1eq : emb1 x₁.1 x₁.2.1.1 x₁.2.2.1 = emb1 x₂.1 x₂.2.1.1 x₂.2.2.1 := congrArg Prod.fst heq
        have h2eq : emb2 x₁.1 x₁.2.1.2 x₁.2.2.2 = emb2 x₂.1 x₂.2.1.2 x₂.2.2.2 := congrArg Prod.snd heq
        rw [h1eq, h2eq] at hf1
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hf2.2 (x₁.1.val + 2) (by (try dsimp only); omega) (by (try dsimp only); omega); omega
        · have := hf1.2 (x₂.1.val + 2) (by (try dsimp only); omega) (by (try dsimp only); omega); omega
      rcases x₁ with ⟨a₁, ⟨A1, B1⟩, ⟨A2, B2⟩⟩
      rcases x₂ with ⟨a₂, ⟨A1', B1'⟩, ⟨A2', B2'⟩⟩
      dsimp only at ha_eq; subst ha_eq
      have h1eq := congrArg Prod.fst heq
      have h2eq := congrArg Prod.snd heq
      have hA1 : A1 = A1' := by
        ext i; have hm := Finset.ext_iff.mp h1eq (⟨i.val + 1, by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (n + 1))
        simp only [emb1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hm
        constructor <;> intro hi
        · rcases hm.mp (Or.inl (Or.inr ⟨i, hi, rfl⟩)) with (h | ⟨j, hj, h⟩) | ⟨j, _, h⟩
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
        · rcases hm.mpr (Or.inl (Or.inr ⟨i, hi, rfl⟩)) with (h | ⟨j, hj, h⟩) | ⟨j, _, h⟩
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
      have hA2 : A2 = A2' := by
        ext i; have hm := Finset.ext_iff.mp h1eq (⟨i.val + (a₁.val + 2), by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (n + 1))
        simp only [emb1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hm
        constructor <;> intro hi
        · rcases hm.mp (Or.inr ⟨i, hi, rfl⟩) with (h | ⟨j, _, h⟩) | ⟨j, hj, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; have := j.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
        · rcases hm.mpr (Or.inr ⟨i, hi, rfl⟩) with (h | ⟨j, _, h⟩) | ⟨j, hj, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; have := j.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
      have hB1 : B1 = B1' := by
        ext i; have hm := Finset.ext_iff.mp h2eq (⟨i.val + 1, by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (n + 1))
        simp only [emb2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, z0] at hm
        constructor <;> intro hi
        · rcases hm.mp (Or.inl (Or.inr ⟨i, hi, rfl⟩)) with (h | ⟨j, hj, h⟩) | ⟨j, _, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
        · rcases hm.mpr (Or.inl (Or.inr ⟨i, hi, rfl⟩)) with (h | ⟨j, hj, h⟩) | ⟨j, _, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
          · have := congrArg Fin.val h; dsimp only at this; have := i.isLt; omega
      have hB2 : B2 = B2' := by
        ext i; have hm := Finset.ext_iff.mp h2eq (⟨i.val + (a₁.val + 2), by have := i.isLt; have := a₁.isLt; omega⟩ : Fin (n + 1))
        simp only [emb2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, z0] at hm
        constructor <;> intro hi
        · rcases hm.mp (Or.inr ⟨i, hi, rfl⟩) with (h | ⟨j, _, h⟩) | ⟨j, hj, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; have := j.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
        · rcases hm.mpr (Or.inr ⟨i, hi, rfl⟩) with (h | ⟨j, _, h⟩) | ⟨j, hj, h⟩
          · have := congrArg Fin.val h; dsimp only at this; omega
          · have := congrArg Fin.val h; dsimp only at this; have := j.isLt; omega
          · have : j = i := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega); rwa [← this]
      subst hA1; subst hA2; subst hB1; subst hB2; rfl
    · intro q hq
      have hqG := (Finset.mem_filter.mp hq).1
      have ⟨hz1, hz2⟩ := (Finset.mem_filter.mp hq).2
      have ⟨hcard, hnn⟩ := (Finset.mem_filter.mp hqG).2
      have hstep0 := prefDiff_succ q.1 q.2 (m := 0) (Nat.succ_pos n)
      change prefDiff q.1 q.2 1 =
        prefDiff q.1 q.2 0 + (if z0 ∈ q.2 then 1 else 0) - (if z0 ∈ q.1 then 1 else 0) at hstep0
      rw [prefDiff_zero, if_pos hz2, if_neg hz1] at hstep0
      have hend : prefDiff q.1 q.2 (n + 1) = 0 := by rw [prefDiff_self, hcard]; ring
      have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n + 1 ∧ prefDiff q.1 q.2 m = 0 := ⟨n + 1, by (try dsimp only); omega, le_rfl, hend⟩
      let m₀ := Nat.find hex
      have hm₀ := Nat.find_spec hex
      have hm₀_min : ∀ m, 1 ≤ m → m < m₀ → 0 < prefDiff q.1 q.2 m := fun m hm1 hm2 => by
        have hnot := Nat.find_min hex hm2
        have hne : prefDiff q.1 q.2 m ≠ 0 := fun h => hnot ⟨hm1, by (try dsimp only); omega, h⟩
        have := hnn m (by (try dsimp only); omega); omega
      have hm₀_ge2 : 2 ≤ m₀ := by
        by_contra hlt; have hm1 : m₀ = 1 := by (try dsimp only); omega
        have hz := hm₀.2.2; rw [hm1] at hz; linarith [hz, hstep0]
      let a : Fin n := ⟨m₀ - 2, by (try dsimp only); omega⟩
      have hm₀_eq : m₀ = a.val + 2 := by simp [a]; omega
      have hprev : prefDiff q.1 q.2 (a.val + 1) = 1 ∧
          (⟨a.val + 1, by (try dsimp only); omega⟩ : Fin (n + 1)) ∈ q.1 ∧
          (⟨a.val + 1, by (try dsimp only); omega⟩ : Fin (n + 1)) ∉ q.2 := by
        have hst := prefDiff_succ q.1 q.2 (m := a.val + 1) (by (try dsimp only); omega)
        have hpos := hm₀_min (a.val + 1) (by (try dsimp only); omega) (by (try dsimp only); omega)
        have hz : prefDiff q.1 q.2 (a.val + 2) = 0 := by rw [← hm₀_eq]; exact hm₀.2.2
        change prefDiff q.1 q.2 (a.val + 2) = _ at hst
        split_ifs at hst with hb ha
        · omega
        · omega
        · exact ⟨by (try dsimp only); omega, ha, hb⟩
        · omega
      let A₁ : Finset (Fin a.val) := Finset.univ.filter fun i => ⟨i.val + 1, by (try dsimp only); omega⟩ ∈ q.1
      let B₁ : Finset (Fin a.val) := Finset.univ.filter fun i => ⟨i.val + 1, by (try dsimp only); omega⟩ ∈ q.2
      let A₂ : Finset (Fin (n - 1 - a.val)) :=
        Finset.univ.filter fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩ ∈ q.1
      let B₂ : Finset (Fin (n - 1 - a.val)) :=
        Finset.univ.filter fun i => ⟨i.val + (a.val + 2), by (try dsimp only); omega⟩ ∈ q.2
      have h1eq : emb1 a A₁ A₂ = q.1 := by
        ext i; simp only [emb1, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, A₁, A₂,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact hprev.2.1
          · exact hj
          · exact hj
        · intro hi
          by_cases h0 : i.val = 0
          · exfalso; exact hz1 (by convert hi using 1; exact Fin.ext h0.symm)
          · by_cases hle : i.val ≤ a.val
            · exact Or.inl (Or.inr ⟨⟨i.val - 1, by (try dsimp only); omega⟩, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega),
                Fin.ext (by (try dsimp only); omega)⟩)
            · by_cases hmid : i.val = a.val + 1
              · exact Or.inl (Or.inl (Fin.ext hmid))
              · exact Or.inr ⟨⟨i.val - (a.val + 2), by (try dsimp only); omega⟩, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega),
                  Fin.ext (by (try dsimp only); omega)⟩
      have h2eq : emb2 a B₁ B₂ = q.2 := by
        ext i; simp only [emb2, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, B₁, B₂,
          Finset.mem_filter, Finset.mem_univ, true_and, z0]
        constructor
        · rintro ((rfl | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩)
          · exact hz2
          · exact hj
          · exact hj
        · intro hi
          by_cases h0 : i.val = 0
          · exact Or.inl (Or.inl (Fin.ext h0))
          · by_cases hle : i.val ≤ a.val
            · exact Or.inl (Or.inr ⟨⟨i.val - 1, by (try dsimp only); omega⟩, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega),
                Fin.ext (by (try dsimp only); omega)⟩)
            · by_cases hmid : i.val = a.val + 1
              · exfalso; exact hprev.2.2 (by convert hi using 1; exact Fin.ext hmid.symm)
              · exact Or.inr ⟨⟨i.val - (a.val + 2), by (try dsimp only); omega⟩, by convert hi using 1; exact Fin.ext (by (try dsimp only); omega),
                  Fin.ext (by (try dsimp only); omega)⟩
      have hmem1 : (A₁, B₁) ∈ allGood a.val := by
        have hp : ∀ r ≤ a.val, prefDiff A₁ B₁ r = prefDiff q.1 q.2 (r + 1) - 1 := by
          intro r hr
          rw [← h1eq, ← h2eq, hpref_emb, if_pos (by (try dsimp only); omega), if_neg (by (try dsimp only); omega),
              show r + 1 - 1 = r by (try dsimp only); omega, show r + 1 - (a.val + 2) = 0 by (try dsimp only); omega, prefDiff_zero]
          ring
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have := hp a.val le_rfl; rw [prefDiff_self, hprev.1] at this; omega
        · intro r hr; rw [hp r hr]; have := hm₀_min (r + 1) (by (try dsimp only); omega) (by (try dsimp only); omega); omega
      have hmem2 : (A₂, B₂) ∈ allGood (n - 1 - a.val) := by
        have h1c := (Finset.mem_filter.mp hmem1).2.1
        have hp : ∀ r ≤ n - 1 - a.val, prefDiff A₂ B₂ r = prefDiff q.1 q.2 (r + (a.val + 2)) := by
          intro r hr
          rw [← h1eq, ← h2eq, hpref_emb, if_pos (by (try dsimp only); omega), if_pos (by (try dsimp only); omega),
              show r + (a.val + 2) - (a.val + 2) = r by (try dsimp only); omega]
          have h1f : prefDiff A₁ B₁ (r + (a.val + 2) - 1) = 0 := by
            have hcl : ∀ S : Finset (Fin a.val), (S.filter fun i => i.val < r + (a.val + 2) - 1) = S :=
              fun S => Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega
            unfold prefDiff; rw [hcl, hcl, h1c]; ring
          rw [h1f]; ring
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · have := hp (n - 1 - a.val) le_rfl
          rw [prefDiff_self, show n - 1 - a.val + (a.val + 2) = n + 1 by (try dsimp only); omega, hend] at this; omega
        · intro r hr; rw [hp r hr]; exact hnn (r + (a.val + 2)) (by (try dsimp only); omega)
      refine ⟨⟨a, ((A₁, B₁), (A₂, B₂))⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hmem1, hmem2⟩⟩,
        Prod.ext h1eq h2eq⟩
    · intro x _
      have hc := hcard_emb1 x.1 x.2.1.1 x.2.2.1 (n + 1)
      rw [Finset.filter_true_of_mem fun i _ => i.isLt,
          Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega,
          Finset.filter_true_of_mem fun i _ => by (try dsimp only); omega,
          if_pos (by (try dsimp only); omega)] at hc
      dsimp only; rw [hc]; congr 1; omega
  rw [hpart, hsum00, hsum11, hsum01]; ring

/-- Exact Marchenko–Pastur moment sequence obeys the quadratic Stieltjes moment recurrence. -/
theorem mpMoment_recurrence (γ : ℝ) (k : ℕ) :
    mpMoment γ (k + 1) =
      γ * (∑ j : Fin (k + 1), mpMoment γ j.val * mpMoment γ (k - j.val)) - (γ - 1) * mpMoment γ k := by
  cases k with
  | zero =>
    simp [mpMoment, mpPoly_zero]; ring
  | succ k =>
    cases k with
    | zero =>
      simp [mpMoment, mpPoly_zero, mpPoly_succ]; ring
    | succ n =>
      have hrec := mpPoly_succ (n + 1) γ
      change mpPoly (n + 2) γ =
        γ * (∑ j : Fin (n + 3), mpMoment γ j.val * mpMoment γ (n + 2 - j.val)) -
          (γ - 1) * mpPoly (n + 1) γ
      have hsum : (∑ j : Fin (n + 3), mpMoment γ j.val * mpMoment γ (n + 2 - j.val)) =
          2 * mpPoly (n + 1) γ + ∑ a : Fin (n + 1), mpPoly a.val γ * mpPoly (n - a.val) γ := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc,
          mpMoment]
        have hmid : (∑ a : Fin (n + 1), mpMoment γ (a.val + 1) * mpMoment γ (n + 2 - (a.val + 1))) =
            ∑ a : Fin (n + 1), mpPoly a.val γ * mpPoly (n - a.val) γ := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hsub : n + 2 - (a.val + 1) = (n - a.val) + 1 := by omega
          rw [hsub]; rfl
        rw [show n + 2 - (n + 1 + 1) = 0 by omega]
        change 1 * mpPoly (n + 1) γ +
            ((∑ a : Fin (n + 1), mpMoment γ (a.val + 1) * mpMoment γ (n + 2 - (a.val + 1))) +
              mpPoly (n + 1) γ * 1) = _
        rw [hmid]; ring
      rw [hsum, show n + 1 + 1 = n + 2 by omega] at *; rw [hrec]
      simp only [Nat.add_sub_cancel]; ring

/-- Marchenko–Pastur Voiculescu R-transform `R_MP(w) = 1 / (1 - γ w)` (`κ_n = γ^{n-1}`). -/
noncomputable def mpR (γ w : ℝ) : ℝ := 1 / (1 - γ * w)

/-- Truncated Marchenko–Pastur Stieltjes series `∑_{k=0}^K m_k(γ) z^{-(k+1)}`. -/
noncomputable def mpTrunc (γ : ℝ) (K : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), mpMoment γ k * (z⁻¹) ^ (k + 1)

/-- Theorem 2: Exact Narayana–Marchenko–Pastur moment laws, `γ = 1` Catalan collapse, transpose
duality, mean/variance/skewness/excess-ratio cumulants, direct bridge to `M36.mpStieltjes`
(correcting the sign to `γ z s² - (z + γ - 1) s + 1 = 0`), R-transform inversion, and exact
truncated moment-series cancellation through order `z^{-K}`. -/
theorem marchenko_pastur_narayana_and_m36_bridge :
    (∀ k : ℕ, mpMoment 1 k = (cat k : ℝ)) ∧
    (∀ γ : ℝ, ∀ k : ℕ, γ ≠ 0 → 1 ≤ k → γ ^ (k - 1) * mpMoment γ⁻¹ k = mpMoment γ k) ∧
    (∀ γ : ℝ,
      mpMoment γ 1 = 1 ∧
      mpMoment γ 2 = 1 + γ ∧
      mpMoment γ 3 = 1 + 3 * γ + γ ^ 2 ∧
      mpMoment γ 4 = 1 + 6 * γ + 6 * γ ^ 2 + γ ^ 3 ∧
      mpMoment γ 2 - mpMoment γ 1 ^ 2 = γ ∧
      mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3 = γ ^ 2 ∧
      mpMoment γ 4 - 4 * mpMoment γ 3 * mpMoment γ 1 + 6 * mpMoment γ 2 * mpMoment γ 1 ^ 2 -
        3 * mpMoment γ 1 ^ 4 = γ ^ 3 + 2 * γ ^ 2) ∧
    (∀ γ : ℝ, 0 < γ →
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) /
        (γ * Real.sqrt γ) = Real.sqrt γ ∧
      (mpMoment γ 3 - 3 * mpMoment γ 2 * mpMoment γ 1 + 2 * mpMoment γ 1 ^ 3) / γ = γ) ∧
    (∀ γ z : ℝ, 0 < γ → M36.mpEdgePlus γ < z →
      let s := M36.mpStieltjes γ z
      γ * z * s ^ 2 - (z + γ - 1) * s + 1 = 0 ∧
      0 < s ∧ γ * s < 1 ∧
      1 / s + mpR γ s = z) ∧
    (∀ γ w : ℝ, 0 < γ → 0 < w → w < 1 / (Real.sqrt γ * (1 + Real.sqrt γ)) →
      M36.mpEdgePlus γ < 1 / w + mpR γ w ∧
      M36.mpStieltjes γ (1 / w + mpR γ w) = w) ∧
    (∀ γ : ℝ, ∀ K : ℕ, ∀ z : ℝ, z ≠ 0 →
      γ * z * mpTrunc γ K z ^ 2 - (z + γ - 1) * mpTrunc γ K z + 1 =
        γ * (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) -
        (γ - 1) * mpMoment γ K * (z⁻¹) ^ (K + 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simp [mpMoment, cat_zero]
      | succ k =>
        rw [mpMoment_recurrence 1 k, cat_succ]
        simp only [sub_self, zero_mul, sub_zero, one_mul, Nat.cast_sum, Nat.cast_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih j.val (j.isLt),
            ih (k - j.val) (Nat.lt_succ_of_le (Nat.sub_le k j.val))]
  · intro γ k hγ hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp only [Nat.add_sub_cancel, mpMoment, mpPoly, Finset.mul_sum]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hle : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hsub : n + 1 - 1 - s = n - s := by omega
    rw [hsub, narayana_symm n s hle]
    have hpow : γ ^ n * (γ⁻¹) ^ (n - s) = γ ^ s := by
      calc γ ^ n * (γ⁻¹) ^ (n - s) = γ ^ s * (γ ^ (n - s) * (γ⁻¹) ^ (n - s)) := by
              rw [show n = s + (n - s) by omega, pow_add, mul_assoc]
        _ = γ ^ s * (γ * γ⁻¹) ^ (n - s) := by rw [← mul_pow]
        _ = γ ^ s := by rw [mul_inv_cancel₀ hγ, one_pow, mul_one]
    calc γ ^ n * ((narayana n s : ℝ) * (γ⁻¹) ^ (n - s))
        = (narayana n s : ℝ) * (γ ^ n * (γ⁻¹) ^ (n - s)) := by ring
      _ = (narayana n s : ℝ) * γ ^ s := by rw [hpow]
  · intro γ
    have hm0 : mpMoment γ 0 = 1 := rfl
    have hm1 : mpMoment γ 1 = 1 := by simp [mpMoment, mpPoly_zero]
    have hm2 : mpMoment γ 2 = 1 + γ := by
      rw [mpMoment_recurrence γ 1]; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, hm0, hm1]; ring
    have hm3 : mpMoment γ 3 = 1 + 3 * γ + γ ^ 2 := by
      rw [mpMoment_recurrence γ 2]; simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, hm0, hm1, hm2]; ring
    have hm4 : mpMoment γ 4 = 1 + 6 * γ + 6 * γ ^ 2 + γ ^ 3 := by
      rw [mpMoment_recurrence γ 3]; simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_three, Nat.sub_zero, Nat.reduceSub, hm0, hm1, hm2, hm3]; ring
    refine ⟨hm1, hm2, hm3, hm4, ?_, ?_, ?_⟩
    · rw [hm1, hm2]; ring
    · rw [hm1, hm2, hm3]; ring
    · rw [hm1, hm2, hm3, hm4]; ring
  · intro γ hγ
    have hs : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hm0 : mpMoment γ 0 = 1 := rfl
    have hm1 : mpMoment γ 1 = 1 := by simp [mpMoment, mpPoly_zero]
    have hm2 : mpMoment γ 2 = 1 + γ := by
      rw [mpMoment_recurrence γ 1]; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, hm0, hm1]; ring
    have hm3 : mpMoment γ 3 = 1 + 3 * γ + γ ^ 2 := by
      rw [mpMoment_recurrence γ 2]; simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.reduceSub, hm0, hm1, hm2]; ring
    constructor
    · rw [hm1, hm2, hm3]; field_simp [hγ.ne', hs.ne']; nlinarith [hsq]
    · rw [hm1, hm2, hm3]; field_simp [hγ.ne']; ring
  · intro γ z hγ hz
    obtain ⟨hg_pos, hg_lt_gc, _, hquad_s, _, hls⟩ := M36.mpCompanion_props hγ hz
    have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hz_pos : 0 < z := lt_trans (by unfold M36.mpEdgePlus; positivity) hz
    have h1g_pos : 0 < 1 - M36.mpCompanion γ z := by
      have : 1 / (1 + Real.sqrt γ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    set s := M36.mpStieltjes γ z
    have hs_pos : 0 < s := by
      have : 0 < z * s := by rw [hls]; positivity
      nlinarith
    have hgs_lt1 : γ * s < 1 := by
      have h1 : γ * z * s = γ / (1 - M36.mpCompanion γ z) := by rw [mul_assoc, hls]; ring
      have h2 : M36.mpCompanion γ z < 1 / (1 + Real.sqrt γ) := hg_lt_gc
      have h3 : 1 / (1 + Real.sqrt γ) * (1 + Real.sqrt γ) = 1 := by field_simp
      have h4 : Real.sqrt γ / (1 + Real.sqrt γ) < 1 - M36.mpCompanion γ z := by
        have : 1 - 1 / (1 + Real.sqrt γ) = Real.sqrt γ / (1 + Real.sqrt γ) := by
          field_simp; ring
        linarith
      have h5 : γ * z * s < Real.sqrt γ * (1 + Real.sqrt γ) := by
        rw [h1, div_lt_iff₀ h1g_pos]
        have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
        have hmul_eq : Real.sqrt γ * (1 + Real.sqrt γ) * (Real.sqrt γ / (1 + Real.sqrt γ)) = γ := by
          field_simp; nlinarith [hsq]
        have hpos_m : 0 < Real.sqrt γ * (1 + Real.sqrt γ) := by positivity
        calc γ = Real.sqrt γ * (1 + Real.sqrt γ) * (Real.sqrt γ / (1 + Real.sqrt γ)) := hmul_eq.symm
          _ < Real.sqrt γ * (1 + Real.sqrt γ) * (1 - M36.mpCompanion γ z) := mul_lt_mul_of_pos_left h4 hpos_m
      have hedge : Real.sqrt γ * (1 + Real.sqrt γ) < M36.mpEdgePlus γ := by
        unfold M36.mpEdgePlus; nlinarith [hsγ]
      nlinarith [h5, hedge, hz]
    have hinv : 1 / s + mpR γ s = z := by
      unfold mpR
      have h1gs : 1 - γ * s ≠ 0 := (sub_pos.mpr hgs_lt1).ne'
      field_simp [hs_pos.ne', h1gs]
      linarith [hquad_s]
    exact ⟨hquad_s, hs_pos, hgs_lt1, hinv⟩
  · intro γ w hγ hw hw_lt
    have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ
    have hsq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hγw_lt : γ * w < Real.sqrt γ / (1 + Real.sqrt γ) := by
      have : w * (Real.sqrt γ * (1 + Real.sqrt γ)) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at hw_lt
      rw [lt_div_iff₀ (by linarith)]
      nlinarith [hsq]
    have h1γw_pos : 0 < 1 - γ * w := by
      have : Real.sqrt γ / (1 + Real.sqrt γ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    set z := 1 / w + mpR γ w
    have hz_gt : M36.mpEdgePlus γ < z := by
      have hsub : z - M36.mpEdgePlus γ =
          (1 - (1 + Real.sqrt γ) * (Real.sqrt γ * w)) ^ 2 / (w * (1 - γ * w)) := by
        unfold z mpR M36.mpEdgePlus
        field_simp [hw.ne', h1γw_pos.ne']
        have hsq4 : Real.sqrt γ ^ 4 = γ ^ 2 := by nlinarith [hsq]
        have hrew : (1 - (1 + Real.sqrt γ) * (Real.sqrt γ * w)) ^ 2 =
            1 - 2 * Real.sqrt γ * (1 + Real.sqrt γ) * w + (Real.sqrt γ * (1 + Real.sqrt γ)) ^ 2 * w ^ 2 := by ring
        have hep : (1 + Real.sqrt γ) ^ 2 = 1 + 2 * Real.sqrt γ + γ := by nlinarith [hsq]
        rw [hep, hrew]; ring_nf; rw [hsq, hsq]; ring
      have hnum : 0 < 1 - (1 + Real.sqrt γ) * (Real.sqrt γ * w) := by
        have : w * (Real.sqrt γ * (1 + Real.sqrt γ)) < 1 := by
          rwa [lt_div_iff₀ (by positivity)] at hw_lt
        linarith
      rw [show z = M36.mpEdgePlus γ + (z - M36.mpEdgePlus γ) by ring, hsub]
      linarith [div_pos (sq_pos_of_pos hnum) (mul_pos hw h1γw_pos)]
    have hquad_w : γ * z * w ^ 2 - (z + γ - 1) * w + 1 = 0 := by
      unfold z mpR
      field_simp [hw.ne', h1γw_pos.ne']; ring
    have hdisc_eq : (z - M36.mpEdgePlus γ) * (z - M36.mpEdgeMinus γ) =
        (z + γ - 1 - 2 * γ * z * w) ^ 2 := by
      have hd := M36.mp_disc_eq (γ := γ) (lam := z) hγ
      have hfac : (z + γ - 1) ^ 2 - 4 * γ * z =
          (z + γ - 1 - 2 * γ * z * w) ^ 2 + 4 * γ * z * (γ * z * w ^ 2 - (z + γ - 1) * w + 1) := by
        ring
      rw [hd.2, hfac, hquad_w]; ring
    have hsign_pos : 0 < z + γ - 1 - 2 * γ * z * w := by
      have heq2 : z + γ - 1 - 2 * γ * z * w = ((1 - γ * w) ^ 2 - γ * w ^ 2) / (w * (1 - γ * w)) := by
        unfold z mpR; field_simp [hw.ne', h1γw_pos.ne']; ring
      have hsq_pos : 0 < (1 - γ * w) ^ 2 - γ * w ^ 2 := by
        have hfac : (1 - γ * w) ^ 2 - γ * w ^ 2 =
            (1 - (Real.sqrt γ + γ) * w) * (1 + (Real.sqrt γ - γ) * w) := by
          ring_nf; rw [hsq]; ring
        have hsr : Real.sqrt γ + γ = Real.sqrt γ * (1 + Real.sqrt γ) := by
          ring_nf; rw [hsq]; ring
        have hf1 : 0 < 1 - (Real.sqrt γ + γ) * w := by
          have hw1 : w * (Real.sqrt γ * (1 + Real.sqrt γ)) < 1 := by
            rwa [lt_div_iff₀ (by positivity)] at hw_lt
          rw [hsr]; linarith
        have hf2 : 0 < 1 + (Real.sqrt γ - γ) * w := by
          have : 0 < Real.sqrt γ * w := mul_pos hsγ hw
          linarith
        rw [hfac]; exact mul_pos hf1 hf2
      rw [heq2]; exact div_pos hsq_pos (mul_pos hw h1γw_pos)
    have hs_eq : M36.mpStieltjes γ z = w := by
      unfold M36.mpStieltjes
      rw [hdisc_eq, Real.sqrt_sq hsign_pos.le]
      have hz_pos : 0 < z := lt_trans (by unfold M36.mpEdgePlus; positivity) hz_gt
      field_simp [hγ.ne', hz_pos.ne']; ring
    exact ⟨hz_gt, hs_eq⟩
  · intro γ K z hz
    have hsq : γ * z * mpTrunc γ K z ^ 2 =
        ∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          γ * mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) := by
      unfold mpTrunc
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hzpow : z * ((z⁻¹) ^ (j + 1) * (z⁻¹) ^ (l + 1)) = (z⁻¹) ^ (j + l + 1) := by
        rw [← pow_add, show j + 1 + (l + 1) = (j + l + 1) + 1 by omega, pow_succ]
        calc z * ((z⁻¹) ^ (j + l + 1) * z⁻¹) = (z⁻¹) ^ (j + l + 1) * (z * z⁻¹) := by ring
          _ = (z⁻¹) ^ (j + l + 1) := by rw [mul_inv_cancel₀ hz, mul_one]
      calc γ * z * (mpMoment γ j * (z⁻¹) ^ (j + 1) * (mpMoment γ l * (z⁻¹) ^ (l + 1)))
          = γ * mpMoment γ j * mpMoment γ l * (z * ((z⁻¹) ^ (j + 1) * (z⁻¹) ^ (l + 1))) := by ring
        _ = γ * mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) := by rw [hzpow]
    have hsplit : γ * z * mpTrunc γ K z ^ 2 =
        (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if j + l + 1 ≤ K then γ * mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) +
        γ * (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
          if K < j + l + 1 then mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) := by
      rw [hsq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : j + l + 1 ≤ K
      · simp [h, not_lt.mpr h]
      · simp [h, lt_of_not_ge h]; ring
    have hlow : (∑ j ∈ Finset.range (K + 1), ∑ l ∈ Finset.range (K + 1),
        if j + l + 1 ≤ K then γ * mpMoment γ j * mpMoment γ l * (z⁻¹) ^ (j + l + 1) else 0) =
        ∑ m ∈ Finset.range K,
          (γ * ∑ j : Fin (m + 1), mpMoment γ j.val * mpMoment γ (m - j.val)) *
            (z⁻¹) ^ (m + 1) := by
      rw [Finset.sum_congr rfl fun j _ => (by rw [← Finset.sum_filter] : _ = _)]
      have hrhs : (∑ m ∈ Finset.range K,
          (γ * ∑ j : Fin (m + 1), mpMoment γ j.val * mpMoment γ (m - j.val)) *
            (z⁻¹) ^ (m + 1)) =
          ∑ m ∈ Finset.range K, ∑ j ∈ Finset.range (m + 1),
            γ * mpMoment γ j * mpMoment γ (m - j) * (z⁻¹) ^ (m + 1) :=
        Finset.sum_congr rfl fun m _ => by
          rw [Fin.sum_univ_eq_sum_range (fun j => mpMoment γ j * mpMoment γ (m - j)),
              Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrhs, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp ⊢; omega
      · intro p₁ _ p₂ _ h
        have hsum : p₁.1 + p₁.2 = p₂.1 + p₂.2 := congrArg Sigma.fst h
        have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
        exact Sigma.ext h1 (heq_of_eq (by omega))
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq
        refine ⟨⟨q.2, q.1 - q.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]; omega
        · exact Sigma.ext (by omega) (heq_of_eq rfl)
      · intro p _; simp only [Nat.add_sub_cancel_left]
    have hlin : (z + γ - 1) * mpTrunc γ K z =
        1 + ∑ m ∈ Finset.range K,
          (mpMoment γ (m + 1) + (γ - 1) * mpMoment γ m) * (z⁻¹) ^ (m + 1) +
        (γ - 1) * mpMoment γ K * (z⁻¹) ^ (K + 1) := by
      have hzterm : z * mpTrunc γ K z =
          1 + ∑ m ∈ Finset.range K, mpMoment γ (m + 1) * (z⁻¹) ^ (m + 1) := by
        unfold mpTrunc
        rw [Finset.mul_sum, Finset.sum_range_succ']
        have hm0 : mpMoment γ 0 = 1 := rfl
        rw [hm0]; simp only [one_mul, zero_add, pow_one, mul_inv_cancel₀ hz]
        rw [add_comm]; congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_succ]
        calc z * (mpMoment γ (m + 1) * ((z⁻¹) ^ (m + 1) * z⁻¹))
            = mpMoment γ (m + 1) * (z⁻¹) ^ (m + 1) * (z * z⁻¹) := by ring
          _ = mpMoment γ (m + 1) * (z⁻¹) ^ (m + 1) := by rw [mul_inv_cancel₀ hz, mul_one]
      have hcterm : (γ - 1) * mpTrunc γ K z =
          (∑ m ∈ Finset.range K, (γ - 1) * mpMoment γ m * (z⁻¹) ^ (m + 1)) +
          (γ - 1) * mpMoment γ K * (z⁻¹) ^ (K + 1) := by
        unfold mpTrunc; rw [Finset.mul_sum, Finset.sum_range_succ]
        congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      have hcomb : (∑ m ∈ Finset.range K, mpMoment γ (m + 1) * (z⁻¹) ^ (m + 1)) +
          (∑ m ∈ Finset.range K, (γ - 1) * mpMoment γ m * (z⁻¹) ^ (m + 1)) =
          ∑ m ∈ Finset.range K, (mpMoment γ (m + 1) + (γ - 1) * mpMoment γ m) * (z⁻¹) ^ (m + 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
      linarith [hzterm, hcterm, hcomb]
    have hmatch : (∑ m ∈ Finset.range K,
        (γ * ∑ j : Fin (m + 1), mpMoment γ j.val * mpMoment γ (m - j.val)) * (z⁻¹) ^ (m + 1)) =
        ∑ m ∈ Finset.range K, (mpMoment γ (m + 1) + (γ - 1) * mpMoment γ m) * (z⁻¹) ^ (m + 1) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1; linarith [mpMoment_recurrence γ m]
    linarith [hsplit, hlow, hlin, hmatch]

/-! ### Section 3: Sorted Eigenbases, Weyl Stability, Rank-`r` Interlacing & Davis–Kahan `sin Θ` -/

/-- Quadratic-form operator-norm bound `|vᵀ E v| ≤ M ‖v‖²` (equals `‖E‖_op ≤ M` for symmetric `E`). -/
def OpBound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ v : Fin n → ℝ, |dotProduct v (E.mulVec v)| ≤ M * dotProduct v v

/-- Rectangular operator-norm bound `|uᵀ M v| ≤ C ‖u‖ ‖v‖`. -/
def OpNormLe {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (u : Fin m → ℝ) (v : Fin k → ℝ),
    |dotProduct u (M.mulVec v)| ≤ C * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)

/-- Orthonormal eigenbasis decomposition `A = Q diag(lam) Qᵀ`. -/
def IsOrthEigen {n : ℕ} (A Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Prop :=
  Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * Matrix.diagonal lam * Qᵀ

private lemma vecMul_eq_transpose_mulVec {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (v : Fin m → ℝ) :
    Matrix.vecMul v M = Mᵀ.mulVec v := by
  ext j; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v := by
  have hex : ∃ i, v i ≠ 0 := by by_contra h; push_neg at h; exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i))

private lemma abs_dotProduct_le_sqrt {n : ℕ} (u v : Fin n → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have hcs : (∑ i : Fin n, u i * v i) ^ 2 ≤ (∑ i : Fin n, u i ^ 2) * (∑ i : Fin n, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 : dotProduct u u = ∑ i : Fin n, u i ^ 2 := Finset.sum_congr rfl fun i _ => (sq (u i)).symm
  have h2 : dotProduct v v = ∑ i : Fin n, v i ^ 2 := Finset.sum_congr rfl fun i _ => (sq (v i)).symm
  have hsq : |dotProduct u v| ^ 2 ≤ (Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg u), Real.sq_sqrt (dotProduct_self_nonneg v),
        h1, h2]
    exact hcs
  exact le_of_sq_le_sq hsq (by positivity)

lemma opNormLe_of_frob {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    OpNormLe M (Real.sqrt (∑ i : Fin m, ∑ j : Fin k, M i j ^ 2)) := by
  refine ⟨Real.sqrt_nonneg _, fun u v => ?_⟩
  have hmv : dotProduct (M.mulVec v) (M.mulVec v) ≤
      (∑ i : Fin m, ∑ j : Fin k, M i j ^ 2) * dotProduct v v := by
    change ∑ i : Fin m, (∑ j : Fin k, M i j * v j) * (∑ j : Fin k, M i j * v j) ≤
      (∑ i : Fin m, ∑ j : Fin k, M i j ^ 2) * ∑ j : Fin k, v j * v j
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
    simpa [sq] using hcs
  have hcs := abs_dotProduct_le_sqrt u (M.mulVec v)
  have hsqrt : Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v)) ≤
      Real.sqrt (∑ i : Fin m, ∑ j : Fin k, M i j ^ 2) * Real.sqrt (dotProduct v v) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hmv
  calc |dotProduct u (M.mulVec v)|
      ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v)) := hcs
    _ ≤ Real.sqrt (dotProduct u u) *
        (Real.sqrt (∑ i : Fin m, ∑ j : Fin k, M i j ^ 2) * Real.sqrt (dotProduct v v)) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = _ := by ring

lemma opBound_of_opNormLe {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ} {M : ℝ}
    (h : OpNormLe E M) : OpBound E M := by
  refine ⟨h.1, fun v => ?_⟩
  calc |dotProduct v (E.mulVec v)|
      ≤ M * Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v) := h.2 v v
    _ = M * (Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) := by ring
    _ = M * dotProduct v v := by rw [Real.mul_self_sqrt (dotProduct_self_nonneg v)]

lemma opNormLe_isometry_conj {n m r s : ℕ} {E : Matrix (Fin n) (Fin m) ℝ}
    {U : Matrix (Fin n) (Fin r) ℝ} {V : Matrix (Fin m) (Fin s) ℝ} {C : ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hE : OpNormLe E C) :
    OpNormLe (Uᵀ * E * V) C := by
  refine ⟨hE.1, fun u v => ?_⟩
  have h1 : dotProduct u ((Uᵀ * E * V).mulVec v) = dotProduct (U.mulVec u) (E.mulVec (V.mulVec v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _, Matrix.transpose_transpose]
  have h2 : dotProduct (U.mulVec u) (U.mulVec u) = dotProduct u u := by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _,
        Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have h3 : dotProduct (V.mulVec v) (V.mulVec v) = dotProduct v v := by
    rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _,
        Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
  rw [h1, ← h2, ← h3]; exact hE.2 (U.mulVec u) (V.mulVec v)

lemma opNormLe_mulVec_sq {m k : ℕ} {M : Matrix (Fin m) (Fin k) ℝ} {C : ℝ}
    (h : OpNormLe M C) (v : Fin k → ℝ) :
    dotProduct (M.mulVec v) (M.mulVec v) ≤ C ^ 2 * dotProduct v v := by
  have h1 := h.2 (M.mulVec v) v
  rw [abs_of_nonneg (dotProduct_self_nonneg _)] at h1
  set r := Real.sqrt (dotProduct (M.mulVec v) (M.mulVec v))
  have hr_sq : r ^ 2 = dotProduct (M.mulVec v) (M.mulVec v) := Real.sq_sqrt (dotProduct_self_nonneg _)
  have hbound : r ≤ C * Real.sqrt (dotProduct v v) := by
    by_cases hr0 : r = 0
    · rw [hr0]; exact mul_nonneg h.1 (Real.sqrt_nonneg _)
    · have hrp : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      nlinarith [h1, hr_sq, hrp]
  have hsq : r ^ 2 ≤ (C * Real.sqrt (dotProduct v v)) ^ 2 := by
    nlinarith [hbound, Real.sqrt_nonneg (dotProduct (M.mulVec v) (M.mulVec v))]
  rw [hr_sq, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg v)] at hsq
  exact hsq

private lemma exists_perm_monotone {n : ℕ} (f : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (f ∘ σ) := by
  let invSet (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => p.1 < p.2 ∧ f (σ p.2) < f (σ p.1)
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun τ => (invSet τ).card) Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  by_contra hnot
  unfold Monotone at hnot; push_neg at hnot
  obtain ⟨i0, j0, hij0, hfj0⟩ := hnot
  have hadj : ∃ a b : Fin n, b.val = a.val + 1 ∧ f (σ b) < f (σ a) := by
    have : ∀ d : ℕ, ∀ i j : Fin n, j.val - i.val = d → i < j → f (σ j) < f (σ i) →
        ∃ a b : Fin n, b.val = a.val + 1 ∧ f (σ b) < f (σ a) := by
      intro d
      induction d with
      | zero => intro i j hd hij _; omega
      | succ d ih =>
        intro i j hd hij hfj
        by_cases hd0 : d = 0
        · exact ⟨i, j, by omega, hfj⟩
        · let mid : Fin n := ⟨i.val + 1, by omega⟩
          by_cases hm : f (σ mid) < f (σ i)
          · exact ⟨i, mid, rfl, hm⟩
          · exact ih mid j (by dsimp [mid]; omega) (by change i.val + 1 < j.val; omega) (lt_of_lt_of_le hfj (le_of_not_gt hm))
    exact this (j0.val - i0.val) i0 j0 rfl (lt_of_le_of_ne hij0 (by rintro rfl; exact lt_irrefl _ hfj0)) hfj0
  obtain ⟨a, b, hab, hfab⟩ := hadj
  let sw : Equiv.Perm (Fin n) := Equiv.swap a b
  let τ : Equiv.Perm (Fin n) := σ * sw
  have hlt_inv : (invSet τ).card < (invSet σ).card := by
    have hab_mem : (a, b) ∈ invSet σ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change a.val < b.val; omega, hfab⟩
    have hcard_map : (invSet τ).card = ((invSet τ).image fun p => (sw p.1, sw p.2)).card :=
      (Finset.card_image_of_injective _ fun p₁ p₂ h => Prod.ext
        (sw.injective (congrArg Prod.fst h)) (sw.injective (congrArg Prod.snd h))).symm
    have hsub : ((invSet τ).image fun p => (sw p.1, sw p.2)) ⊆ (invSet σ).erase (a, b) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have ⟨hlt, hf⟩ := (Finset.mem_filter.mp hp).2
      have hne_ab : (sw p.1, sw p.2) ≠ (a, b) := by
        intro heq
        have h1 : p.1 = b := by
          have := congrArg Prod.fst heq; have := congrArg sw this; simpa [sw] using this
        have h2 : p.2 = a := by
          have := congrArg Prod.snd heq; have := congrArg sw this; simpa [sw] using this
        rw [h1, h2] at hlt; change b.val < a.val at hlt; omega
      have hlt' : sw p.1 < sw p.2 := by
        have hval : ∀ x y : Fin n, x < y → ¬(x = a ∧ y = b) → sw x < sw y := by
          intro x y hxy hne
          change x.val < y.val at hxy
          by_cases hx1 : x = a
          · rw [hx1]
            have hyb : y ≠ b := fun h => hne ⟨hx1, h⟩
            have hya : y ≠ a := fun h => by have := congrArg Fin.val (h.trans hx1.symm); omega
            have hy_gt : b.val < y.val := by have := congrArg Fin.val hx1; omega
            simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hya hyb]
            exact hy_gt
          · by_cases hx2 : x = b
            · rw [hx2]
              have hya : y ≠ a := fun h => by have := congrArg Fin.val (h.trans hx2.symm); omega
              have hyb : y ≠ b := fun h => by have := congrArg Fin.val (h.trans hx2.symm); omega
              simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hya hyb]
              change a.val < y.val; have := congrArg Fin.val hx2; omega
            · by_cases hy1 : y = a
              · subst hy1
                simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                change x.val < b.val; omega
              · by_cases hy2 : y = b
                · subst hy2
                  simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
                  change x.val < a.val; omega
                · simp only [sw, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                    Equiv.swap_apply_of_ne_of_ne hy1 hy2]
                  exact hxy
        by_cases heq : p.1 = a ∧ p.2 = b
        · exfalso
          rw [heq.1, heq.2] at hf
          simp only [τ, Equiv.Perm.mul_apply, sw, Equiv.swap_apply_left, Equiv.swap_apply_right] at hf
          linarith
        · exact hval p.1 p.2 hlt heq
      exact Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hf⟩⟩
    calc (invSet τ).card = ((invSet τ).image fun p => (sw p.1, sw p.2)).card := hcard_map
      _ ≤ ((invSet σ).erase (a, b)).card := Finset.card_le_card hsub
      _ < (invSet σ).card := Finset.card_erase_lt_of_mem hab_mem
  exact not_lt_of_ge (hmin τ (Finset.mem_univ τ)) hlt_inv

/-- Every real symmetric matrix admits a sorted (`Monotone`) orthonormal eigenbasis. -/
theorem exists_sorted_orth_eigen {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ), IsOrthEigen A Q lam ∧ Monotone lam := by
  have hHerm : A.IsHermitian := by simpa [Matrix.IsHermitian, Matrix.conjTranspose] using hA
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam₀ : Fin n → ℝ := hHerm.eigenvalues
  have hQ₀TQ₀ : Q₀ᵀ * Q₀ = 1 := by
    have h := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hQ₀Q₀T : Q₀ * Q₀ᵀ = 1 := Matrix.mul_eq_one_comm.mp hQ₀TQ₀
  have hspec₀ : A = Q₀ * Matrix.diagonal lam₀ * Q₀ᵀ := by
    have hs := hHerm.spectral_theorem
    simpa [Q₀, lam₀, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose, Matrix.mul_assoc] using hs
  obtain ⟨σ, hmono⟩ := exists_perm_monotone lam₀
  let Q : Matrix (Fin n) (Fin n) ℝ := Q₀.submatrix id σ
  let lam : Fin n → ℝ := lam₀ ∘ σ
  have hQTQ : Qᵀ * Q = 1 := by
    ext i j
    have h := congrFun (congrFun hQ₀TQ₀ (σ i)) (σ j)
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff] using h
  have hQQT : Q * Qᵀ = 1 := Matrix.mul_eq_one_comm.mp hQTQ
  have hspec : A = Q * Matrix.diagonal lam * Qᵀ := by
    rw [hspec₀]; ext i j
    simp only [Q, lam, Function.comp_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (Equiv.sum_comp σ fun k => Q₀ i k * lam₀ k * Q₀ j k).symm
  exact ⟨Q, lam, ⟨hQTQ, hQQT, hspec⟩, hmono⟩

private lemma quad_eq_sum_eigen {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hE : IsOrthEigen A Q lam) (v : Fin n → ℝ) :
    let c := Qᵀ.mulVec v
    dotProduct v v = ∑ i : Fin n, c i ^ 2 ∧
    dotProduct v (A.mulVec v) = ∑ i : Fin n, lam i * c i ^ 2 := by
  obtain ⟨_, hQQT, hspec⟩ := hE
  constructor
  · have : dotProduct (Qᵀ.mulVec v) (Qᵀ.mulVec v) = dotProduct v v := by
      rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
    rw [← this]; exact Finset.sum_congr rfl fun i _ => (sq _).symm
  · rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _, Matrix.transpose_transpose]
    -- Clean rewrite via Qᵀ v
    change dotProduct (Qᵀ.mulVec v) ((Matrix.diagonal lam).mulVec (Qᵀ.mulVec v)) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

private def eigSubspace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (P : Fin n → Prop) :
    Submodule ℝ (Fin n → ℝ) :=
  { carrier := {v | ∀ i : Fin n, ¬P i → Qᵀ.mulVec v i = 0}
    add_mem' := fun {u v} hu hv i hi => by simp [Matrix.mulVec_add, hu i hi, hv i hi]
    zero_mem' := fun i _ => by simp
    smul_mem' := fun c {v} hv i hi => by simp [Matrix.mulVec_smul, hv i hi] }

private lemma finrank_eigSubspace {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQQT : Q * Qᵀ = 1) (hQTQ : Qᵀ * Q = 1) (P : Fin n → Prop) :
    Module.finrank ℝ (eigSubspace Q P) = (Finset.univ.filter P).card := by
  let S := {i : Fin n // P i}
  let e : (S → ℝ) ≃ₗ[ℝ] eigSubspace Q P :=
    { toFun := fun c => ⟨Q.mulVec (fun i => if h : P i then c ⟨i, h⟩ else 0), fun i hi => by
        rw [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec]; simp [hi]⟩
      invFun := fun v i => Qᵀ.mulVec v.1 i.1
      left_inv := fun c => by
        ext i; simp only [Matrix.mulVec_mulVec, hQTQ, Matrix.one_mulVec, dif_pos i.2]
      right_inv := fun v => by
        apply Subtype.ext
        have heq : (fun i : Fin n => if h : P i then Qᵀ.mulVec v.1 i else 0) = Qᵀ.mulVec v.1 := by
          ext i; by_cases h : P i
          · simp [h]
          · simp [h, v.2 i h]
        change Q.mulVec (fun i => if h : P i then Qᵀ.mulVec v.1 i else 0) = v.1
        rw [heq, Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec]
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext
        change Q.mulVec _ = Q.mulVec _ + Q.mulVec _
        rw [← Matrix.mulVec_add]; congr 1; ext i; by_cases h : P i <;> simp [h]
      map_smul' := fun r c => by
        apply Subtype.ext
        change Q.mulVec _ = r • Q.mulVec _
        rw [← Matrix.mulVec_smul]; congr 1; ext i; by_cases h : P i <;> simp [h] }
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

private lemma exists_nonzero_in_inf {n : ℕ} (S₁ S₂ : Submodule ℝ (Fin n → ℝ))
    (hdim : n < Module.finrank ℝ S₁ + Module.finrank ℝ S₂) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ v ∈ S₁ ∧ v ∈ S₂ := by
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
  have hle : Module.finrank ℝ (S₁ ⊔ S₂ : Submodule ℝ (Fin n → ℝ)) ≤ n := by
    calc Module.finrank ℝ (S₁ ⊔ S₂ : Submodule ℝ (Fin n → ℝ))
        ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := by simp [Module.finrank_pi]
  have hpos : 0 < Module.finrank ℝ (S₁ ⊓ S₂ : Submodule ℝ (Fin n → ℝ)) := by omega
  have hnt : Nontrivial (S₁ ⊓ S₂ : Submodule ℝ (Fin n → ℝ)) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨v, hv⟩, hne⟩ := exists_ne (0 : (S₁ ⊓ S₂ : Submodule ℝ (Fin n → ℝ)))
  exact ⟨v, fun h0 => hne (Subtype.ext h0), hv.1, hv.2⟩

/-- Theorem 3A: Two-sided Weyl eigenvalue stability `|lamB k - lamA k| ≤ M`, PSD monotonicity,
exact rank-`r` interlacing `lamA k ≤ lamB k ≤ lamA (k + r)`, and multi-spike outlier count lower
bound for arbitrary real symmetric `n × n` matrices. -/
theorem weyl_eigenvalue_stability_and_interlacing {n : ℕ}
    {A E Q_A Q_B : Matrix (Fin n) (Fin n) ℝ} {lamA lamB : Fin n → ℝ}
    (hEA : IsOrthEigen A Q_A lamA) (hMA : Monotone lamA)
    (hEB : IsOrthEigen (A + E) Q_B lamB) (hMB : Monotone lamB) :
    (∀ M : ℝ, OpBound E M → ∀ k : Fin n, |lamB k - lamA k| ≤ M) ∧
    ((∀ v : Fin n → ℝ, 0 ≤ dotProduct v (E.mulVec v)) →
      (∀ k : Fin n, lamA k ≤ lamB k) ∧
      (∀ (r : ℕ) (K : Submodule ℝ (Fin n → ℝ)), n ≤ Module.finrank ℝ K + r →
        (∀ v ∈ K, dotProduct v (E.mulVec v) = 0) →
        ∀ (k : Fin n) (hk : k.val + r < n), lamB k ≤ lamA ⟨k.val + r, hk⟩)) ∧
    (∀ (r : ℕ) (W : Submodule ℝ (Fin n → ℝ)) (μ : ℝ), r ≤ Module.finrank ℝ W →
      (∀ v ∈ W, v ≠ 0 → μ * dotProduct v v < dotProduct v ((A + E).mulVec v)) →
      ∀ k : Fin n, n - r ≤ k.val → μ < lamB k) := by
  have hupper : ∀ {X F Q_X Q_Y : Matrix (Fin n) (Fin n) ℝ} {lX lY : Fin n → ℝ} {M : ℝ},
      IsOrthEigen X Q_X lX → Monotone lX →
      IsOrthEigen (X + F) Q_Y lY → Monotone lY →
      (∀ v : Fin n → ℝ, dotProduct v (F.mulVec v) ≤ M * dotProduct v v) →
      ∀ k : Fin n, lY k ≤ lX k + M := by
    intro X F Q_X Q_Y lX lY M hX hmX hY hmY hF k
    let S₁ := eigSubspace Q_X (fun i => i.val ≤ k.val)
    let S₂ := eigSubspace Q_Y (fun j => k.val ≤ j.val)
    have hc1 : (Finset.univ.filter fun i : Fin n => i.val ≤ k.val).card = k.val + 1 := by
      have : (Finset.univ.filter fun i : Fin n => i.val ≤ k.val).card = (Finset.range (k.val + 1)).card :=
        Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)
      simpa using this
    have hc2 : (Finset.univ.filter fun j : Fin n => k.val ≤ j.val).card = n - k.val := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => j.val < k.val)
      have hlt : (Finset.univ.filter fun j : Fin n => j.val < k.val).card = k.val := by
        have : (Finset.univ.filter fun j : Fin n => j.val < k.val).card = (Finset.range k.val).card :=
          Finset.card_bij (fun j _ => j.val)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
        simpa using this
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot
      omega
    have hdim : n < Module.finrank ℝ S₁ + Module.finrank ℝ S₂ := by
      rw [finrank_eigSubspace hX.2.1 hX.1, finrank_eigSubspace hY.2.1 hY.1]
      convert (show n < (k.val + 1) + (n - k.val) by omega) using 2
      · convert hc1
      · convert hc2
    obtain ⟨v, hv, hv1, hv2⟩ := exists_nonzero_in_inf S₁ S₂ hdim
    obtain ⟨hnX, hqX⟩ := quad_eq_sum_eigen hX v
    obtain ⟨hnY, hqY⟩ := quad_eq_sum_eigen hY v
    have hvX : dotProduct v (X.mulVec v) ≤ lX k * dotProduct v v := by
      rw [hqX, hnX, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i.val ≤ k.val
      · exact mul_le_mul_of_nonneg_right (hmX hi) (sq_nonneg _)
      · rw [hv1 i hi]; simp
    have hvY : lY k * dotProduct v v ≤ dotProduct v ((X + F).mulVec v) := by
      rw [hqY, hnY, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : k.val ≤ j.val
      · exact mul_le_mul_of_nonneg_right (hmY hj) (sq_nonneg _)
      · rw [hv2 j hj]; simp
    have hvadd : dotProduct v ((X + F).mulVec v) = dotProduct v (X.mulVec v) + dotProduct v (F.mulVec v) := by
      rw [Matrix.add_mulVec, dotProduct_add]
    have hpos := dotProduct_self_pos_of_ne_zero hv
    nlinarith [hvX, hvY, hvadd, hF v, hpos]
  refine ⟨?_, ?_, ?_⟩
  · intro M hM k
    have h1 := hupper hEA hMA hEB hMB (fun v => le_trans (le_abs_self _) (hM.2 v)) k
    have hEB' : IsOrthEigen ((A + E) + (-E)) Q_A lamA := by
      simpa [add_assoc] using hEA
    have h2 := hupper hEB hMB hEB' hMA (fun v => by
      rw [Matrix.neg_mulVec, dotProduct_neg]
      exact le_trans (neg_le_abs _) (hM.2 v)) k
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hpsd
    constructor
    · intro k
      have hEB' : IsOrthEigen ((A + E) + (-E)) Q_A lamA := by simpa [add_assoc] using hEA
      have h := hupper hEB hMB hEB' hMA (M := 0) (fun v => by
        rw [Matrix.neg_mulVec, dotProduct_neg]; linarith [hpsd v]) k
      linarith
    · intro r K hKdim hKker k hk
      let S₁ := eigSubspace Q_A (fun i => i.val ≤ k.val + r)
      let S₂ := eigSubspace Q_B (fun j => k.val ≤ j.val)
      have hc1 : (Finset.univ.filter fun i : Fin n => i.val ≤ k.val + r).card = k.val + r + 1 := by
        have : (Finset.univ.filter fun i : Fin n => i.val ≤ k.val + r).card =
            (Finset.range (k.val + r + 1)).card :=
          Finset.card_bij (fun i _ => i.val)
            (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
            (fun _ _ _ _ h => Fin.ext h)
            (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)
        simpa using this
      have hc2 : (Finset.univ.filter fun j : Fin n => k.val ≤ j.val).card = n - k.val := by
        have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => j.val < k.val)
        have hlt : (Finset.univ.filter fun j : Fin n => j.val < k.val).card = k.val := by
          have : (Finset.univ.filter fun j : Fin n => j.val < k.val).card = (Finset.range k.val).card :=
            Finset.card_bij (fun j _ => j.val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
          simpa using this
        simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot; omega
      have hdim1K : k.val + 1 ≤ Module.finrank ℝ (S₁ ⊓ K : Submodule ℝ (Fin n → ℝ)) := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq S₁ K
        have hle : Module.finrank ℝ (S₁ ⊔ K : Submodule ℝ (Fin n → ℝ)) ≤ n :=
          le_trans (Submodule.finrank_le _) (by simp)
        have hfs1 : Module.finrank ℝ S₁ = k.val + 1 := by
          rw [finrank_eigSubspace hEA.2.1 hEA.1]; convert hc1
        rw [hfs1] at hmod; omega
      have hdim : n < Module.finrank ℝ (S₁ ⊓ K : Submodule ℝ (Fin n → ℝ)) + Module.finrank ℝ S₂ := by
        have hfs2 : Module.finrank ℝ S₂ = n - k.val := by
          rw [finrank_eigSubspace hEB.2.1 hEB.1]; convert hc2
        rw [hfs2]; omega
      obtain ⟨v, hv, ⟨hv1, hvK⟩, hv2⟩ := exists_nonzero_in_inf (S₁ ⊓ K) S₂ hdim
      obtain ⟨hnA, hqA⟩ := quad_eq_sum_eigen hEA v
      obtain ⟨hnB, hqB⟩ := quad_eq_sum_eigen hEB v
      have hvA : dotProduct v (A.mulVec v) ≤ lamA ⟨k.val + r, hk⟩ * dotProduct v v := by
        rw [hqA, hnA, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i.val ≤ k.val + r
        · exact mul_le_mul_of_nonneg_right (hMA hi) (sq_nonneg _)
        · rw [hv1 i hi]; simp
      have hvB : lamB k * dotProduct v v ≤ dotProduct v ((A + E).mulVec v) := by
        rw [hqB, hnB, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : k.val ≤ j.val
        · exact mul_le_mul_of_nonneg_right (hMB hj) (sq_nonneg _)
        · rw [hv2 j hj]; simp
      have hadd : dotProduct v ((A + E).mulVec v) = dotProduct v (A.mulVec v) := by
        rw [Matrix.add_mulVec, dotProduct_add, hKker v hvK, add_zero]
      have hpos := dotProduct_self_pos_of_ne_zero hv
      nlinarith [hvA, hvB, hadd, hpos]
  · intro r W μ hr hW k hk
    let S := eigSubspace Q_B (fun j => j.val ≤ k.val)
    have hc : (Finset.univ.filter fun j : Fin n => j.val ≤ k.val).card = k.val + 1 := by
      have : (Finset.univ.filter fun j : Fin n => j.val ≤ k.val).card = (Finset.range (k.val + 1)).card :=
        Finset.card_bij (fun j _ => j.val)
          (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
          (fun _ _ _ _ h => Fin.ext h)
          (fun m hm => ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)⟩, rfl⟩)
      simpa using this
    have hdim : n < Module.finrank ℝ W + Module.finrank ℝ S := by
      have hfs : Module.finrank ℝ S = k.val + 1 := by
        rw [finrank_eigSubspace hEB.2.1 hEB.1]; convert hc
      rw [hfs]; omega
    obtain ⟨v, hv, hvW, hvS⟩ := exists_nonzero_in_inf W S hdim
    obtain ⟨hnB, hqB⟩ := quad_eq_sum_eigen hEB v
    have hvB : dotProduct v ((A + E).mulVec v) ≤ lamB k * dotProduct v v := by
      rw [hqB, hnB, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j.val ≤ k.val
      · exact mul_le_mul_of_nonneg_right (hMB hj) (sq_nonneg _)
      · rw [hvS j hj]; simp
    have hgt := hW v hvW hv
    have hpos := dotProduct_self_pos_of_ne_zero hv
    nlinarith [hvB, hgt, hpos]

/-- Theorem 3B: Sharp operator-norm Davis–Kahan `sin Θ` theorem (`‖Uᵀ V‖_op ≤ ‖Uᵀ E V‖_op / Δ ≤ ‖E‖_op / Δ`)
for arbitrary dimensions `(n, r, s)` via the exact shifted-resolvent contraction (NO `√r` loss,
NO integrals), plus two-sided-gap Frobenius bound `‖Uᵀ V‖_F² ≤ ‖Uᵀ E V‖_F² / Δ²`. -/
theorem davis_kahan_sin_theta {n s r : ℕ}
    {A E : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin s) ℝ} {V : Matrix (Fin n) (Fin r) ℝ}
    {Λ₁ : Matrix (Fin s) (Fin s) ℝ} {Λ₂ : Matrix (Fin r) (Fin r) ℝ}
    (hA : Aᵀ = A) (hΛ₁_sym : Λ₁ᵀ = Λ₁) (hΛ₂_sym : Λ₂ᵀ = Λ₂)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hAU : A * U = U * Λ₁) (hBV : (A + E) * V = V * Λ₂) :
    (∀ (Δ : ℝ), 0 < Δ →
      (∀ (Q₁ : Matrix (Fin s) (Fin s) ℝ) (α : Fin s → ℝ)
         (Q₂ : Matrix (Fin r) (Fin r) ℝ) (β : Fin r → ℝ),
        IsOrthEigen Λ₁ Q₁ α → IsOrthEigen Λ₂ Q₂ β →
        (∀ i j, Δ ≤ |β j - α i|)) →
      Δ ^ 2 * (∑ i : Fin s, ∑ j : Fin r, (Uᵀ * V) i j ^ 2) ≤
        ∑ i : Fin s, ∑ j : Fin r, (Uᵀ * E * V) i j ^ 2) ∧
    (∀ (a Δ C_E : ℝ), 0 < Δ →
      (∀ u : Fin s → ℝ, dotProduct u (Λ₁.mulVec u) ≤ a * dotProduct u u) →
      (∀ v : Fin r → ℝ, (a + Δ) * dotProduct v v ≤ dotProduct v (Λ₂.mulVec v)) →
      OpNormLe E C_E →
      OpNormLe (Uᵀ * V) (C_E / Δ) ∧
      ∀ v : Fin r → ℝ, dotProduct ((Uᵀ * V).mulVec v) ((Uᵀ * V).mulVec v) ≤
        (C_E / Δ) ^ 2 * dotProduct v v) := by
  have hsylv : Uᵀ * E * V = (Uᵀ * V) * Λ₂ - Λ₁ * (Uᵀ * V) := by
    have h1 : Uᵀ * (A + E) * V = Uᵀ * V * Λ₂ := by
      rw [Matrix.mul_assoc, hBV, ← Matrix.mul_assoc]
    have h2 : Uᵀ * A * V = Λ₁ * (Uᵀ * V) := by
      have hUA : Uᵀ * A = Λ₁ * Uᵀ := by
        have := congrArg Matrix.transpose hAU
        rwa [Matrix.transpose_mul, Matrix.transpose_mul, hA, hΛ₁_sym] at this
      rw [hUA, Matrix.mul_assoc]
    have hadd : Uᵀ * (A + E) * V = Uᵀ * A * V + Uᵀ * E * V := by
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [h1, h2] at hadd
    exact (eq_sub_of_add_eq' hadd.symm)
  have hfrob_orth : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
      {Q₁ : Matrix (Fin p) (Fin p) ℝ} {Q₂ : Matrix (Fin q) (Fin q) ℝ},
      Q₁ᵀ * Q₁ = 1 → Q₁ * Q₁ᵀ = 1 → Q₂ᵀ * Q₂ = 1 → Q₂ * Q₂ᵀ = 1 →
      ∑ i : Fin p, ∑ j : Fin q, (Q₁ᵀ * M * Q₂) i j ^ 2 =
        ∑ i : Fin p, ∑ j : Fin q, M i j ^ 2 := by
    intro p q M Q₁ Q₂ hQ1T hQ1 hQ2T hQ2
    have htr : ∀ {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℝ),
        ∑ i : Fin a, ∑ j : Fin b, X i j ^ 2 = Matrix.trace (Xᵀ * X) := by
      intro a b X
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]
      rw [Finset.sum_comm]
    rw [htr, htr]
    have hmul : (Q₁ᵀ * M * Q₂)ᵀ * (Q₁ᵀ * M * Q₂) = Q₂ᵀ * (Mᵀ * M) * Q₂ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Q₁ Q₁ᵀ, hQ1, Matrix.one_mul, Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul]
  obtain ⟨Q₁, α, hE₁, _⟩ := exists_sorted_orth_eigen hΛ₁_sym
  obtain ⟨Q₂, β, hE₂, _⟩ := exists_sorted_orth_eigen hΛ₂_sym
  let S : Matrix (Fin s) (Fin r) ℝ := Q₁ᵀ * (Uᵀ * V) * Q₂
  let R : Matrix (Fin s) (Fin r) ℝ := Q₁ᵀ * (Uᵀ * E * V) * Q₂
  have hdiag : ∀ i j, R i j = (β j - α i) * S i j := by
    have hR : R = S * Matrix.diagonal β - Matrix.diagonal α * S := by
      dsimp only [R, S]
      rw [hsylv, Matrix.mul_sub, Matrix.sub_mul, hE₁.2.2, hE₂.2.2]
      congr 1
      · simp only [Matrix.mul_assoc, hE₂.1, Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q₁ᵀ Q₁, hE₁.1, Matrix.one_mul]
    intro i j
    rw [hR]
    simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  refine ⟨?_, ?_⟩
  · intro Δ hΔ hgap
    have hg := hgap Q₁ α Q₂ β hE₁ hE₂
    rw [← hfrob_orth (Uᵀ * V) hE₁.1 hE₁.2.1 hE₂.1 hE₂.2.1,
        ← hfrob_orth (Uᵀ * E * V) hE₁.1 hE₁.2.1 hE₂.1 hE₂.2.1]
    change Δ ^ 2 * ∑ i, ∑ j, S i j ^ 2 ≤ ∑ i, ∑ j, R i j ^ 2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hdiag i j, mul_pow]
    have hsq : Δ ^ 2 ≤ (β j - α i) ^ 2 := by
      have := hg i j; nlinarith [sq_abs (β j - α i), hΔ]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  · intro a Δ C_E hΔ hα_le hβ_ge hE
    have hα : ∀ i : Fin s, α i ≤ a := fun i => by
      let u := Q₁.mulVec (Pi.single i 1)
      have hn : dotProduct u u = 1 := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _,
            Matrix.mulVec_mulVec, hE₁.1, Matrix.one_mulVec]
        simp
      have hq : dotProduct u (Λ₁.mulVec u) = α i := by
        rw [(quad_eq_sum_eigen hE₁ u).2]
        have hc : Q₁ᵀ.mulVec u = Pi.single i 1 := by
          rw [Matrix.mulVec_mulVec, hE₁.1, Matrix.one_mulVec]
        rw [hc]; simp [Pi.single_apply]
      have := hα_le u; rw [hn, hq, mul_one] at this; exact this
    have hβ : ∀ j : Fin r, a + Δ ≤ β j := fun j => by
      let v := Q₂.mulVec (Pi.single j 1)
      have hn : dotProduct v v = 1 := by
        rw [Matrix.dotProduct_mulVec, vecMul_eq_transpose_mulVec _,
            Matrix.mulVec_mulVec, hE₂.1, Matrix.one_mulVec]
        simp
      have hq : dotProduct v (Λ₂.mulVec v) = β j := by
        rw [(quad_eq_sum_eigen hE₂ v).2]
        have hc : Q₂ᵀ.mulVec v = Pi.single j 1 := by
          rw [Matrix.mulVec_mulVec, hE₂.1, Matrix.one_mulVec]
        rw [hc]; simp [Pi.single_apply]
      have := hβ_ge v; rw [hn, hq, mul_one] at this; exact this
    have hR_op : OpNormLe R C_E :=
      opNormLe_isometry_conj hE₁.1 hE₂.1 (opNormLe_isometry_conj hU hV hE)
    -- Shifted-resolvent contraction: `t > max_i (a - α i)`
    let t : ℝ := 1 + ∑ i : Fin s, (a - α i)
    have ht_pos : 0 < t := by
      have : 0 ≤ ∑ i : Fin s, (a - α i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hα i)
      linarith
    let p : Fin s → ℝ := fun i => t + (α i - a)
    let q : Fin r → ℝ := fun j => t + (β j - a)
    have hp_b : ∀ i, 0 ≤ p i ∧ p i ≤ t := fun i => by
      have h1 : a - α i ≤ ∑ k : Fin s, (a - α k) :=
        Finset.single_le_sum (fun k _ => sub_nonneg.mpr (hα k)) (Finset.mem_univ i)
      exact ⟨by dsimp [p, t]; linarith, by dsimp [p]; linarith [hα i]⟩
    have hq_b : ∀ j, t + Δ ≤ q j := fun j => by dsimp [q]; linarith [hβ j]
    have hq_pos : ∀ j, 0 < q j := fun j => by linarith [hq_b j, ht_pos, hΔ]
    have hstep : ∀ C : ℝ, OpNormLe S C →
        OpNormLe S (C_E / (t + Δ) + (t / (t + Δ)) * C) := by
      intro C hSC
      refine ⟨add_nonneg (div_nonneg hR_op.1 (by linarith)) (mul_nonneg (div_nonneg ht_pos.le (by linarith)) hSC.1), fun u v => ?_⟩
      let u' : Fin s → ℝ := fun i => p i * u i
      let v' : Fin r → ℝ := fun j => (q j)⁻¹ * v j
      have hid : dotProduct u (S.mulVec v) =
          dotProduct u (R.mulVec v') + dotProduct u' (S.mulVec v') := by
        simp only [dotProduct, Matrix.mulVec, u', v']
        calc ∑ i : Fin s, u i * ∑ j : Fin r, S i j * v j
            = ∑ i : Fin s, ∑ j : Fin r, u i * (S i j * v j) :=
                Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
          _ = ∑ i : Fin s, ∑ j : Fin r,
              (u i * (R i j * ((q j)⁻¹ * v j)) + (p i * u i) * (S i j * ((q j)⁻¹ * v j))) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                have hqj : q j ≠ 0 := (hq_pos j).ne'
                have hqp : q j - p i = β j - α i := by dsimp [p, q]; ring
                rw [hdiag i j, ← hqp]
                field_simp [hqj]; ring
          _ = (∑ i : Fin s, ∑ j : Fin r, u i * (R i j * ((q j)⁻¹ * v j))) +
              (∑ i : Fin s, ∑ j : Fin r, (p i * u i) * (S i j * ((q j)⁻¹ * v j))) := by
                simp_rw [Finset.sum_add_distrib]
          _ = _ := by
                congr 1 <;> refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      have hu' : Real.sqrt (dotProduct u' u') ≤ t * Real.sqrt (dotProduct u u) := by
        rw [← Real.sqrt_sq ht_pos.le, ← Real.sqrt_mul (sq_nonneg t)]
        apply Real.sqrt_le_sqrt
        change ∑ i : Fin s, (p i * u i) * (p i * u i) ≤ t ^ 2 * ∑ i : Fin s, u i * u i
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have ⟨hp0, hpt⟩ := hp_b i
        have : p i ^ 2 ≤ t ^ 2 := by nlinarith
        nlinarith [mul_self_nonneg (u i)]
      have hv' : Real.sqrt (dotProduct v' v') ≤ (t + Δ)⁻¹ * Real.sqrt (dotProduct v v) := by
        have htΔ : 0 < t + Δ := by linarith
        rw [← Real.sqrt_sq (inv_nonneg.mpr htΔ.le), ← Real.sqrt_mul (sq_nonneg _)]
        apply Real.sqrt_le_sqrt
        change ∑ j : Fin r, ((q j)⁻¹ * v j) * ((q j)⁻¹ * v j) ≤
          ((t + Δ)⁻¹) ^ 2 * ∑ j : Fin r, v j * v j
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hinv_le : (q j)⁻¹ ≤ (t + Δ)⁻¹ := inv_anti₀ htΔ (hq_b j)
        have hsq : ((q j)⁻¹) ^ 2 ≤ ((t + Δ)⁻¹) ^ 2 := by
          nlinarith [inv_nonneg.mpr (hq_pos j).le, hinv_le]
        nlinarith [mul_self_nonneg (v j)]
      rw [hid]
      calc |dotProduct u (R.mulVec v') + dotProduct u' (S.mulVec v')|
          ≤ |dotProduct u (R.mulVec v')| + |dotProduct u' (S.mulVec v')| := abs_add_le _ _
        _ ≤ C_E * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v' v') +
            C * Real.sqrt (dotProduct u' u') * Real.sqrt (dotProduct v' v') :=
            add_le_add (hR_op.2 u v') (hSC.2 u' v')
        _ ≤ C_E * Real.sqrt (dotProduct u u) * ((t + Δ)⁻¹ * Real.sqrt (dotProduct v v)) +
            C * (t * Real.sqrt (dotProduct u u)) * ((t + Δ)⁻¹ * Real.sqrt (dotProduct v v)) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left hv' (mul_nonneg hR_op.1 (Real.sqrt_nonneg _))
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hu' hSC.1) hv'
                (Real.sqrt_nonneg _) (mul_nonneg hSC.1 (mul_nonneg ht_pos.le (Real.sqrt_nonneg _)))
        _ = (C_E / (t + Δ) + (t / (t + Δ)) * C) *
            Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
            field_simp [(by linarith : t + Δ ≠ 0)]; ring
    let C₀ : ℝ := Real.sqrt (∑ i : Fin s, ∑ j : Fin r, S i j ^ 2)
    have hiter : ∀ k : ℕ, OpNormLe S (C_E / Δ + (t / (t + Δ)) ^ k * C₀) := by
      intro k
      induction k with
      | zero =>
        refine ⟨add_nonneg (div_nonneg hE.1 hΔ.le) (by simp only [pow_zero, one_mul]; exact Real.sqrt_nonneg _), fun u v => ?_⟩
        have hf := (opNormLe_of_frob S).2 u v
        have hle : C₀ ≤ C_E / Δ + (t / (t + Δ)) ^ 0 * C₀ := by
          simp only [pow_zero, one_mul]
          linarith [div_nonneg hE.1 hΔ.le]
        exact le_trans hf (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
      | succ k ih =>
        have hs' := hstep _ ih
        have heq : C_E / (t + Δ) + (t / (t + Δ)) * (C_E / Δ + (t / (t + Δ)) ^ k * C₀) =
            C_E / Δ + (t / (t + Δ)) ^ (k + 1) * C₀ := by
          rw [pow_succ']
          field_simp [hΔ.ne', (by linarith : t + Δ ≠ 0)]
        rwa [heq] at hs'
    have hS_op : OpNormLe S (C_E / Δ) := by
      refine ⟨div_nonneg hE.1 hΔ.le, fun u v => ?_⟩
      have hrho0 : 0 ≤ t / (t + Δ) := div_nonneg ht_pos.le (by linarith)
      have hrho1 : t / (t + Δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have htend : Tendsto (fun k : ℕ =>
          (C_E / Δ + (t / (t + Δ)) ^ k * C₀) *
            Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v))
          atTop (nhds (C_E / Δ * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v))) := by
        have hp : Tendsto (fun k : ℕ => (t / (t + Δ)) ^ k) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
        simpa using (((hp.mul_const C₀).const_add (C_E / Δ)).mul_const
          (Real.sqrt (dotProduct u u))).mul_const (Real.sqrt (dotProduct v v))
      exact ge_of_tendsto htend (Eventually.of_forall fun k => (hiter k).2 u v)
    have hUV_eq : Uᵀ * V = Q₁ * S * Q₂ᵀ := by
      dsimp only [S]
      calc Uᵀ * V = (Q₁ * Q₁ᵀ) * (Uᵀ * V) * (Q₂ * Q₂ᵀ) := by rw [hE₁.2.1, hE₂.2.1, Matrix.one_mul, Matrix.mul_one]
        _ = Q₁ * (Q₁ᵀ * (Uᵀ * V) * Q₂) * Q₂ᵀ := by simp only [Matrix.mul_assoc]
    have hUV_op : OpNormLe (Uᵀ * V) (C_E / Δ) := by
      rw [hUV_eq]
      have h := opNormLe_isometry_conj (U := Q₁ᵀ) (V := Q₂ᵀ)
        (by simpa [Matrix.transpose_transpose] using hE₁.2.1)
        (by simpa [Matrix.transpose_transpose] using hE₂.2.1) hS_op
      simpa [Matrix.transpose_transpose] using h
    exact ⟨hUV_op, opNormLe_mulVec_sq hUV_op⟩

/-! ### Section 4: Concrete Exact Witnesses -/

/-- Exact witnesses for all three pillars of `M40`:
1. Catalan `C_0..C_4 = (1, 1, 2, 5, 14)` and closed form `(k + 1) C_k = C(2k, k)`.
2. Semicircle Stieltjes at `z = 5/2`: positive `+1/2` (`G² - zG + 1 = 0`) & negative `-1/2`
   (`G² + zG + 1 = 0`), plus free additive convolution `R_2 + R_3 = R_5`.
3. Marchenko–Pastur moments at `γ = 1/2` (`1, 3/2, 11/4, 45/8`), transpose duality
   `(1/2)² m_3(2) = m_3(1/2)`, and `M36.mpStieltjes 1 (9/2) = 1/3` with `1/(1/3) + R_1(1/3) = 9/2`.
4. `2×2` Weyl exact sharpness (`A = diag(0, 3), E = diag(2, 2)`) and Davis–Kahan exact `=`
   sharpness (`A = diag(1, 0), E = ![[-1/2, 1/2], [1/2, 1/2]]`, `‖E‖_op = 1/√2`, `Δ = 1`,
   `|sin θ| = 1/√2 = ‖E‖_op / Δ`!). -/
theorem free_prob_narayana_weyl_dk_m40_witness :
    (cat 0 = 1 ∧ cat 1 = 1 ∧ cat 2 = 2 ∧ cat 3 = 5 ∧ cat 4 = 14) ∧
    (scStieltjesVar 1 (5 / 2) = 1 / 2 ∧ scStieltjesNeg (5 / 2) = -(1 / 2) ∧
      scStieltjesVar 1 (5 / 2) ^ 2 - (5 / 2) * scStieltjesVar 1 (5 / 2) + 1 = 0 ∧
      scStieltjesNeg (5 / 2) ^ 2 + (5 / 2) * scStieltjesNeg (5 / 2) + 1 = 0 ∧
      ∀ w : ℝ, scR 2 w + scR 3 w = scR 5 w) ∧
    (mpMoment (1 / 2) 1 = 1 ∧ mpMoment (1 / 2) 2 = 3 / 2 ∧
      mpMoment (1 / 2) 3 = 11 / 4 ∧ mpMoment (1 / 2) 4 = 45 / 8 ∧
      (1 / 2 : ℝ) ^ 2 * mpMoment 2 3 = mpMoment (1 / 2) 3) ∧
    (M36.mpStieltjes 1 (9 / 2) = 1 / 3 ∧ mpR 1 (1 / 3) = 3 / 2 ∧
      1 / (1 / 3 : ℝ) + mpR 1 (1 / 3) = 9 / 2) ∧
    (let Aw : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
     let Ew : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 2]
     Aw + Ew = Matrix.diagonal ![2, 5] ∧ OpBound Ew 2 ∧
       |(2 : ℝ) - 0| = 2 ∧ |(5 : ℝ) - 3| = 2) ∧
    (let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
     let E : Matrix (Fin 2) (Fin 2) ℝ := ![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]]
     let uperp : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]
     let vhat : Matrix (Fin 2) (Fin 1) ℝ := ![![1 / Real.sqrt 2], ![1 / Real.sqrt 2]]
     OpNormLe E (1 / Real.sqrt 2) ∧
     A * uperp = 0 ∧ (A + E) * vhat = vhat ∧
     |(uperpᵀ * vhat) 0 0| = 1 / Real.sqrt 2) := by
  have hcat0 : cat 0 = 1 := cat_zero
  have hcat1 : cat 1 = 1 := by rw [cat_succ]; simp [hcat0]
  have hcat2 : cat 2 = 2 := by rw [cat_succ]; simp [Fin.sum_univ_two, hcat0, hcat1]
  have hcat3 : cat 3 = 5 := by rw [cat_succ]; simp [Fin.sum_univ_three, hcat0, hcat1, hcat2]
  have hcat4 : cat 4 = 14 := by rw [cat_succ]; simp [Fin.sum_univ_four, hcat0, hcat1, hcat2, hcat3]
  have hsqrt94 : Real.sqrt ((5 / 2 : ℝ) ^ 2 - 4) = 3 / 2 := by
    rw [show (5 / 2 : ℝ) ^ 2 - 4 = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscPos : scStieltjesVar 1 (5 / 2) = 1 / 2 := by
    unfold scStieltjesVar; simp only [mul_one, hsqrt94]; norm_num
  have hscNeg : scStieltjesNeg (5 / 2) = -(1 / 2) := by
    unfold scStieltjesNeg; rw [hsqrt94]; norm_num
  have hmp := marchenko_pastur_narayana_and_m36_bridge
  obtain ⟨hm1, hm2, hm3, hm4, _, _, _⟩ := hmp.2.2.1 (1 / 2)
  have hdual := hmp.2.1 (1 / 2) 3 (by norm_num) (by omega)
  have hmp_inv : M36.mpStieltjes 1 (9 / 2) = 1 / 3 := by
    unfold M36.mpStieltjes M36.mpEdgePlus M36.mpEdgeMinus
    rw [Real.sqrt_one,
        show ((9 / 2 : ℝ) - (1 + 1) ^ 2) * (9 / 2 - (1 - 1) ^ 2) = (3 / 2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨hcat0, hcat1, hcat2, hcat3, hcat4⟩,
    ⟨hscPos, hscNeg, by rw [hscPos]; norm_num, by rw [hscNeg]; norm_num, fun w => by unfold scR; ring⟩,
    ⟨hm1, by rw [hm2]; norm_num, by rw [hm3]; norm_num, by rw [hm4]; norm_num,
      by simpa [norm_num] using hdual⟩,
    ⟨hmp_inv, by unfold mpR; norm_num, by unfold mpR; norm_num⟩,
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num,
     ⟨by norm_num, fun v => by
        simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        have hnn : 0 ≤ v 0 * v 0 + v 1 * v 1 := by nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
        rw [show v 0 * (2 * v 0) + v 1 * (2 * v 1) = 2 * (v 0 * v 0 + v 1 * v 1) by ring,
            abs_of_nonneg (by linarith)]⟩,
     by norm_num, by norm_num⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨by positivity, fun u v => ?_⟩
    have hE2 : dotProduct (Matrix.mulVec (![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) v)
        (Matrix.mulVec (![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) v) =
        (1 / Real.sqrt 2) ^ 2 * dotProduct v v := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, one_div, inv_pow, hsqrt2_sq]
      ring
    calc |dotProduct u (Matrix.mulVec (![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) v)|
        ≤ Real.sqrt (dotProduct u u) *
          Real.sqrt (dotProduct
            (Matrix.mulVec (![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) v)
            (Matrix.mulVec (![![-(1 / 2), 1 / 2], ![1 / 2, 1 / 2]] : Matrix (Fin 2) (Fin 2) ℝ) v)) :=
          abs_dotProduct_le_sqrt _ _
      _ = Real.sqrt (dotProduct u u) *
          (1 / Real.sqrt 2 * Real.sqrt (dotProduct v v)) := by
          rw [hE2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = 1 / Real.sqrt 2 * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

end TheoryLab.NNSubRiemannian.M40

