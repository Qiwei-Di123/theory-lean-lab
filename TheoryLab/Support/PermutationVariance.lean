import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Support: Exact Permutation-Reversal Variance Identity for Antisymmetric Pair Sums

Reusable pure-mathematics helper supporting Flagship **A35** (`A35HolonomyOrderVariance.lean`):
For any `N : ℕ` and any antisymmetric matrix `b : Fin N → Fin N → ℝ` (`∀ i j, b j i = -b i j`),
define the ordered-pair sum over a permutation `π : Equiv.Perm (Fin N)`:

  `orderedPairSum b π = ∑ a < c, b (π a) (π c)`.

Let `π^R = Fin.revPerm.trans π` (`a ↦ π a.rev`) denote the reversal of `π`.
We prove:
1. **Universal 4-index sign correlation identity** (`sum_pairSign_mul`):
   for ALL `i, j, k, l : Fin N` (no distinctness assumptions!),
   `3 * ∑ π, pairSign π i j * pairSign π k l = |S_N| * (δ_ik δ_jl - δ_il δ_jk + δ_ik + δ_jl - δ_il - δ_jk)`,
   using a 3-cycle identity `sgn(p,q)sgn(p,r) + sgn(q,r)sgn(q,p) + sgn(r,p)sgn(r,q) = 1`.
2. **Exact squared-sum expectation** (`perm_orderedPairSum_sq_expect`):
   `𝔼_π[S(π)²] = (1/3) * (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`.
3. **Exact reversal-difference variance identity** (`perm_reversal_variance_identity`):
   `𝔼_π[(S(π) - S(π^R))²] = (4/3) * (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`,
   capturing the correlated row-sum term `∑_i (∑_j b_{ij})²` missing under naive independence.
4. **Concrete `N = 3` witness** (`perm_reversal_variance_n3_witness`):
   exhibits `b_{ij} = i - j` where exact variance is `32` while the independent-sign formula
   `(4/3) ∑_{i<j} b_{ij}²` gives only `8` (ratio `4×`!).
-/

open scoped BigOperators

namespace TheoryLab.Support

/-- Ordered-pair sum `S(π) = ∑_{a < c} b (π a) (π c)`. -/
def orderedPairSum {N : ℕ} (b : Fin N → Fin N → ℝ) (π : Equiv.Perm (Fin N)) : ℝ :=
  ∑ a : Fin N, ∑ c : Fin N, if a < c then b (π a) (π c) else 0

/-- Relative-order sign `ε(π, i, j) ∈ {-1, 0, +1}`: `+1` if `i` precedes `j` under `π`, `-1` if
`j` precedes `i`, and `0` if `i = j`. -/
def pairSign {N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N) : ℝ :=
  if π.symm i < π.symm j then 1 else if π.symm j < π.symm i then -1 else 0

/-- Reversal permutation `π^R : a ↦ π (a.rev)`. -/
def revOrder {N : ℕ} (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  Fin.revPerm.trans π

/-- Uniform expectation over all permutations `π ∈ S_N`. -/
noncomputable def permUnifExpect (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) : ℝ :=
  (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin N), f π

/-- Kronecker delta as a real number. -/
private def kdelta {N : ℕ} (a b : Fin N) : ℝ :=
  if a = b then 1 else 0

lemma pairSign_antisymm {N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    pairSign π j i = -pairSign π i j := by
  unfold pairSign
  rcases lt_trichotomy (π.symm i) (π.symm j) with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

lemma pairSign_self {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    pairSign π i i = 0 := by
  simp [pairSign]

lemma pairSign_sq {N : ℕ} (π : Equiv.Perm (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    pairSign π i j * pairSign π i j = 1 := by
  unfold pairSign
  have hne : π.symm i ≠ π.symm j := fun h => hij (π.symm.injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · simp [h]
  · simp [h, not_lt.mpr h.le]

lemma pairSign_trans {N : ℕ} (π σ : Equiv.Perm (Fin N)) (i j : Fin N) :
    pairSign (π.trans σ) i j = pairSign π (σ.symm i) (σ.symm j) := by
  simp [pairSign, Equiv.symm_trans_apply]

lemma pairSign_revOrder {N : ℕ} (π : Equiv.Perm (Fin N)) (i j : Fin N) :
    pairSign (revOrder π) i j = -pairSign π i j := by
  unfold revOrder pairSign
  have hsymm : ∀ x : Fin N, (Fin.revPerm.trans π).symm x = (π.symm x).rev := by
    intro x
    simp [Equiv.symm_trans_apply, Fin.revPerm]
  simp only [hsymm, Fin.rev_lt_rev]
  rcases lt_trichotomy (π.symm i) (π.symm j) with h | h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h]
  · simp [h, not_lt.mpr h.le]

/-- Express `S(π)` in terms of `pairSign` for any antisymmetric `b`. -/
lemma orderedPairSum_eq_half_sum_pairSign {N : ℕ} {b : Fin N → Fin N → ℝ}
    (hb : ∀ i j, b j i = -b i j) (π : Equiv.Perm (Fin N)) :
    orderedPairSum b π = (2⁻¹ : ℝ) * ∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j := by
  have h1 : orderedPairSum b π =
      ∑ i : Fin N, ∑ j : Fin N, if π.symm i < π.symm j then b i j else 0 := by
    unfold orderedPairSum
    calc ∑ a : Fin N, ∑ c : Fin N, (if a < c then b (π a) (π c) else 0)
        = ∑ i : Fin N, ∑ c : Fin N, (if π.symm i < c then b (π (π.symm i)) (π c) else 0) :=
          Fintype.sum_equiv π.symm _ _ (fun a => by simp) |>.symm
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (if π.symm i < π.symm j then b (π (π.symm i)) (π (π.symm j)) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact (Fintype.sum_equiv π.symm _ _ (fun c => by simp)).symm
      _ = ∑ i : Fin N, ∑ j : Fin N, if π.symm i < π.symm j then b i j else 0 := by
          simp
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, if π.symm j < π.symm i then b j i else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if π.symm i < π.symm j then b i j else 0 :=
    Finset.sum_comm
  have hcomb : ∀ i j : Fin N,
      (if π.symm i < π.symm j then b i j else 0) +
      (if π.symm j < π.symm i then b j i else 0) = b i j * pairSign π i j := by
    intro i j
    unfold pairSign
    rcases lt_trichotomy (π.symm i) (π.symm j) with h | h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, not_lt.mpr h.le, hb i j]
  have h2 : (2 : ℝ) * orderedPairSum b π =
      ∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j := by
    rw [h1, two_mul]
    conv_lhs => arg 2; rw [← hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hcomb i j
  linarith

/-- Reversing the permutation flips the sign of `orderedPairSum b π` for antisymmetric `b`. -/
theorem orderedPairSum_revOrder {N : ℕ} {b : Fin N → Fin N → ℝ}
    (hb : ∀ i j, b j i = -b i j) (π : Equiv.Perm (Fin N)) :
    orderedPairSum b (revOrder π) = -orderedPairSum b π := by
  rw [orderedPairSum_eq_half_sum_pairSign hb (revOrder π),
      orderedPairSum_eq_half_sum_pairSign hb π]
  simp only [pairSign_revOrder, mul_neg, Finset.sum_neg_distrib]

/-- Bijection `π ↦ π.trans σ` on `Equiv.Perm α`. -/
private def rightCompEquiv {α : Type*} (σ : Equiv.Perm α) : Equiv.Perm α ≃ Equiv.Perm α where
  toFun π := π.trans σ
  invFun π := π.trans σ.symm
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

/-- For any three distinct positions `p, q, r`, cyclic sum of adjacent sign products is `1`. -/
private lemma sign_triple_cycle_eq_one {N : ℕ} {p q r : Fin N}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    let s := fun a b : Fin N => if a < b then (1 : ℝ) else if b < a then -1 else 0
    s p q * s p r + s q r * s q p + s r p * s r q = 1 := by
  intro s
  rcases lt_or_gt_of_ne hpq with hpq' | hpq' <;>
  rcases lt_or_gt_of_ne hpr with hpr' | hpr' <;>
  rcases lt_or_gt_of_ne hqr with hqr' | hqr' <;>
  first
  | (exfalso; exact lt_asymm (lt_trans hpq' hqr') hpr')
  | (exfalso; exact lt_asymm (lt_trans hpr' hqr') hpq')
  | (dsimp only [s]
     simp [hpq', hpr', hqr', not_lt.mpr hpq'.le, not_lt.mpr hpr'.le, not_lt.mpr hqr'.le])

/-- Adjacent pairs sharing one vertex have sign correlation `1/3` over `S_N`. -/
lemma three_mul_sum_pairSign_mul_adj {N : ℕ} {v x y : Fin N}
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    (3 : ℝ) * ∑ π : Equiv.Perm (Fin N), pairSign π v x * pairSign π v y =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  let c : Equiv.Perm (Fin N) := (Equiv.swap v x).trans (Equiv.swap x y)
  have hc_v : c.symm v = x := by
    simp [c, Equiv.symm_trans_apply, Equiv.swap_apply_of_ne_of_ne hvx hvy]
  have hc_x : c.symm x = y := by
    simp [c, Equiv.symm_trans_apply, Equiv.swap_apply_of_ne_of_ne hvy.symm hxy.symm]
  have hc_y : c.symm y = v := by
    simp [c, Equiv.symm_trans_apply]
  let c2 : Equiv.Perm (Fin N) := c.trans c
  have hc2_v : c2.symm v = y := by
    simp [c2, Equiv.symm_trans_apply, hc_v, hc_x]
  have hc2_x : c2.symm x = v := by
    simp [c2, Equiv.symm_trans_apply, hc_x, hc_y]
  have hc2_y : c2.symm y = x := by
    simp [c2, Equiv.symm_trans_apply, hc_y, hc_v]
  let S := ∑ π : Equiv.Perm (Fin N), pairSign π v x * pairSign π v y
  have hS1 : S = ∑ π : Equiv.Perm (Fin N), pairSign π x y * pairSign π x v := by
    dsimp only [S]
    conv_lhs => rw [← Equiv.sum_comp (rightCompEquiv c)]
    refine Finset.sum_congr rfl fun π _ => ?_
    change pairSign (π.trans c) v x * pairSign (π.trans c) v y = _
    rw [pairSign_trans, pairSign_trans, hc_v, hc_x, hc_y]
  have hS2 : S = ∑ π : Equiv.Perm (Fin N), pairSign π y v * pairSign π y x := by
    dsimp only [S]
    conv_lhs => rw [← Equiv.sum_comp (rightCompEquiv c2)]
    refine Finset.sum_congr rfl fun π _ => ?_
    change pairSign (π.trans c2) v x * pairSign (π.trans c2) v y = _
    rw [pairSign_trans, pairSign_trans, hc2_v, hc2_x, hc2_y]
  have h3 : (3 : ℝ) * S = S + S + S := by ring
  change (3 : ℝ) * S = _
  rw [h3]
  conv_lhs =>
    arg 1; arg 2; rw [hS1]
  conv_lhs =>
    arg 2; rw [hS2]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ π : Equiv.Perm (Fin N),
      pairSign π v x * pairSign π v y +
      pairSign π x y * pairSign π x v +
      pairSign π y v * pairSign π y x = 1 := fun π =>
    sign_triple_cycle_eq_one
      (fun h => hvx (π.symm.injective h))
      (fun h => hvy (π.symm.injective h))
      (fun h => hxy (π.symm.injective h))
  calc ∑ π : Equiv.Perm (Fin N),
        (pairSign π v x * pairSign π v y +
         pairSign π x y * pairSign π x v +
         pairSign π y v * pairSign π y x)
      = ∑ _π : Equiv.Perm (Fin N), (1 : ℝ) := Finset.sum_congr rfl fun π _ => hpt π
    _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by simp

/-- **Master 4-Index Sign Correlation Identity** (valid for ALL `i, j, k, l : Fin N`, no
distinctness hypotheses required!):
`3 * ∑ π, ε(π,i,j) ε(π,k,l) = |S_N| * (δ_ik δ_jl - δ_il δ_jk + δ_ik + δ_jl - δ_il - δ_jk)`. -/
theorem three_mul_sum_pairSign_mul {N : ℕ} (i j k l : Fin N) :
    (3 : ℝ) * ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
        (kdelta i k * kdelta j l - kdelta i l * kdelta j k +
         kdelta i k + kdelta j l - kdelta i l - kdelta j k) := by
  by_cases hij : i = j
  · subst hij
    simp only [pairSign_self, zero_mul, Finset.sum_const_zero, mul_zero, kdelta]
    by_cases h1 : i = k <;> by_cases h2 : i = l <;> simp [h1, h2]
  by_cases hkl : k = l
  · subst hkl
    simp only [pairSign_self, mul_zero, Finset.sum_const_zero, kdelta]
    by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp [h1, h2]
  by_cases hik : i = k
  · subst hik
    by_cases hjl : j = l
    · subst hjl
      have hsum : ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π i j =
          (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
        calc ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π i j
            = ∑ _π : Equiv.Perm (Fin N), (1 : ℝ) :=
              Finset.sum_congr rfl fun π _ => pairSign_sq π hij
          _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by simp
      rw [hsum]
      simp [kdelta, hij, Ne.symm hij]
      ring
    · rw [three_mul_sum_pairSign_mul_adj hij hkl hjl]
      simp [kdelta, Ne.symm hij, hkl, hjl]
  · by_cases hjl : j = l
    · subst hjl
      have hrew : ∀ π : Equiv.Perm (Fin N),
          pairSign π i j * pairSign π k j = pairSign π j i * pairSign π j k := by
        intro π; rw [pairSign_antisymm π i j, pairSign_antisymm π k j]; ring
      simp_rw [hrew]
      rw [three_mul_sum_pairSign_mul_adj (Ne.symm hij) (Ne.symm hkl) hik]
      simp [kdelta, hij, Ne.symm hkl, hik]
    · by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · subst hjk
          have hsum : ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π j i =
              -(Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
            calc ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π j i
                = ∑ π : Equiv.Perm (Fin N), -(pairSign π i j * pairSign π i j) :=
                  Finset.sum_congr rfl fun π _ => by rw [pairSign_antisymm π i j]; ring
              _ = ∑ _π : Equiv.Perm (Fin N), (-1 : ℝ) :=
                  Finset.sum_congr rfl fun π _ => by rw [pairSign_sq π hij]
              _ = -(Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by simp
          rw [hsum]
          simp [kdelta, hij, Ne.symm hij]
          ring
        · have hrew : ∀ π : Equiv.Perm (Fin N),
              pairSign π i j * pairSign π k i = -(pairSign π i j * pairSign π i k) := by
            intro π; rw [pairSign_antisymm π k i]; ring
          simp_rw [hrew, Finset.sum_neg_distrib, mul_neg]
          rw [three_mul_sum_pairSign_mul_adj hij (Ne.symm hkl) hjk]
          simp [kdelta, Ne.symm hij, Ne.symm hkl, hjk]
      · by_cases hjk : j = k
        · subst hjk
          have hrew : ∀ π : Equiv.Perm (Fin N),
              pairSign π i j * pairSign π j l = -(pairSign π j i * pairSign π j l) := by
            intro π; rw [pairSign_antisymm π i j]; ring
          simp_rw [hrew, Finset.sum_neg_distrib, mul_neg]
          rw [three_mul_sum_pairSign_mul_adj (Ne.symm hij) hkl hil]
          simp [kdelta, hij, hkl, hil]
        · -- Disjoint case: swap i and j on the value side
          let τ : Equiv.Perm (Fin N) := Equiv.swap i j
          have hzero : ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l = 0 := by
            have hneg : ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l =
                -(∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l) := by
              conv_lhs => rw [← Equiv.sum_comp (rightCompEquiv τ)]
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun π _ => ?_
              change pairSign (π.trans τ) i j * pairSign (π.trans τ) k l = _
              rw [pairSign_trans, pairSign_trans]
              have hti : τ.symm i = j := by simp [τ]
              have htj : τ.symm j = i := by simp [τ]
              have htk : τ.symm k = k := by
                simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)]
              have htl : τ.symm l = l := by
                simp [τ, Equiv.swap_apply_of_ne_of_ne (Ne.symm hil) (Ne.symm hjl)]
              rw [hti, htj, htk, htl, pairSign_antisymm π i j]
              ring
            linarith
          rw [hzero]
          simp [kdelta, hik, hil, hjk, hjl]

/-- Helper relating full double sum `∑_{i,j} b_{ij}²` to upper-triangular `2 * ∑_{i<j} b_{ij}²`. -/
lemma sum_sq_eq_two_mul_upper {N : ℕ} {b : Fin N → Fin N → ℝ}
    (hb : ∀ i j, b j i = -b i j) :
    (∑ i : Fin N, ∑ j : Fin N, (b i j) ^ 2) =
      2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0 := by
  have hswap : (∑ i : Fin N, ∑ j : Fin N, if j < i then (b i j) ^ 2 else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ↓reduceIte, hb i j, neg_sq]
    · simp only [h, ↓reduceIte]
  have hsplit : ∀ i j : Fin N,
      (b i j) ^ 2 = (if i < j then (b i j) ^ 2 else 0) +
        (if j < i then (b i j) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.mpr h.le]
    · subst h; have hz : b i i = 0 := by linarith [hb i i]
      simp [hz]
    · simp [h, not_lt.mpr h.le]
  calc ∑ i : Fin N, ∑ j : Fin N, (b i j) ^ 2
      = ∑ i : Fin N, ∑ j : Fin N,
          ((if i < j then (b i j) ^ 2 else 0) + (if j < i then (b i j) ^ 2 else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = (∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then (b i j) ^ 2 else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0 := by
        rw [hswap]; ring

/-- **Exact Squared Ordered-Pair Sum Expectation** (for ALL `N : ℕ`):
`𝔼_π[S(π)²] = (1/3) * (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`. -/
theorem perm_orderedPairSum_sq_expect {N : ℕ} {b : Fin N → Fin N → ℝ}
    (hb : ∀ i j, b j i = -b i j) :
    permUnifExpect N (fun π => (orderedPairSum b π) ^ 2) =
      (1 / 3 : ℝ) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, b i j) ^ 2)) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  have hcard_ne : (Fintype.card (Equiv.Perm (Fin N)) : ℝ) ≠ 0 := hcard_pos.ne'
  set A : ℝ := ∑ i : Fin N, ∑ j : Fin N, (b i j) ^ 2
  set R : ℝ := ∑ i : Fin N, (∑ j : Fin N, b i j) ^ 2
  have hsum_sq :
      (3 : ℝ) * ∑ π : Equiv.Perm (Fin N), (∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j) ^ 2 =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (2 * A + 4 * R) := by
    have hexpand : ∀ π : Equiv.Perm (Fin N),
        (∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          b i j * b k l * (pairSign π i j * pairSign π k l) := by
      intro π
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    have hpush :
        (∑ i : Fin N, ∑ π : Equiv.Perm (Fin N), ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          b i j * b k l * (pairSign π i j * pairSign π k l)) =
        ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          b i j * b k l * ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
    rw [hpush, Finset.mul_sum]
    have hsub :
        (∑ i : Fin N, (3 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          b i j * b k l * ∑ π : Equiv.Perm (Fin N), pairSign π i j * pairSign π k l) =
        (Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
          ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            b i j * b k l *
              (kdelta i k * kdelta j l - kdelta i l * kdelta j k +
               kdelta i k + kdelta j l - kdelta i l - kdelta j k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      calc (3 : ℝ) * (b i j * b k l * ∑ π, pairSign π i j * pairSign π k l)
          = b i j * b k l * ((3 : ℝ) * ∑ π, pairSign π i j * pairSign π k l) := by ring
        _ = b i j * b k l * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ) *
              (kdelta i k * kdelta j l - kdelta i l * kdelta j k +
               kdelta i k + kdelta j l - kdelta i l - kdelta j k)) := by
            rw [three_mul_sum_pairSign_mul]
        _ = (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (b i j * b k l *
              (kdelta i k * kdelta j l - kdelta i l * kdelta j k +
               kdelta i k + kdelta j l - kdelta i l - kdelta j k)) := by ring
    rw [hsub]
    congr 1
    have ht1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * (kdelta i k * kdelta j l)) = A := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [kdelta, sq]
    have ht2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * (kdelta i l * kdelta j k)) = -A := by
      calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              b i j * b k l * (kdelta i l * kdelta j k))
          = ∑ i : Fin N, ∑ j : Fin N, b i j * b j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp [kdelta]
        _ = ∑ i : Fin N, ∑ j : Fin N, -((b i j) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hb i j]; ring
        _ = -A := by simp [A, Finset.sum_neg_distrib]
    have ht3 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * kdelta i k) = R := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, b i j * b k l * kdelta i k) =
          ∑ j : Fin N, ∑ l : Fin N, b i j * b i l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ k : Fin N, ∑ l : Fin N, b i j * b k l * kdelta i k
            = ∑ k : Fin N, (if i = k then ∑ l : Fin N, b i j * b k l else 0) :=
              Finset.sum_congr rfl fun k _ => by
                by_cases h : i = k <;> simp [kdelta, h]
          _ = ∑ l : Fin N, b i j * b i l := by simp
      rw [heq]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have ht4 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * kdelta j l) = R := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have heq : (∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N, b i j * b k l * kdelta j l) =
          ∑ i : Fin N, ∑ k : Fin N, b i j * b k j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        simp [kdelta]
      rw [heq]
      have hcol : ∀ x : Fin N, b x j = -b j x := fun x => hb j x
      simp_rw [hcol, neg_mul_neg]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have ht5 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * kdelta i l) = -R := by
      calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              b i j * b k l * kdelta i l)
          = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, b i j * b k i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by simp [kdelta]
        _ = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, -(b i j * b i k) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => by rw [hb i k]; ring
        _ = -R := by
            simp only [Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    have ht6 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        b i j * b k l * kdelta j k) = -R := by
      rw [Finset.sum_comm]
      calc (∑ j : Fin N, ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N,
              b i j * b k l * kdelta j k)
          = ∑ j : Fin N, ∑ i : Fin N, ∑ l : Fin N, b i j * b j l := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            calc ∑ k : Fin N, ∑ l : Fin N, b i j * b k l * kdelta j k
                = ∑ k : Fin N, (if j = k then ∑ l : Fin N, b i j * b k l else 0) :=
                  Finset.sum_congr rfl fun k _ => by
                    by_cases h : j = k <;> simp [kdelta, h]
              _ = ∑ l : Fin N, b i j * b j l := by simp
        _ = ∑ j : Fin N, ∑ i : Fin N, ∑ l : Fin N, -(b j i * b j l) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun l _ => by rw [hb j i]; ring
        _ = -R := by
            simp only [Finset.sum_neg_distrib]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    have hsplit : ∀ i j k l : Fin N,
        b i j * b k l *
          (kdelta i k * kdelta j l - kdelta i l * kdelta j k +
           kdelta i k + kdelta j l - kdelta i l - kdelta j k) =
        b i j * b k l * (kdelta i k * kdelta j l) -
        b i j * b k l * (kdelta i l * kdelta j k) +
        b i j * b k l * kdelta i k +
        b i j * b k l * kdelta j l -
        b i j * b k l * kdelta i l -
        b i j * b k l * kdelta j k := by intros; ring
    simp_rw [hsplit]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp_rw [Finset.sum_sub_distrib]
    rw [ht1, ht2, ht3, ht4, ht5, ht6]
    ring
  unfold permUnifExpect
  have hrew : ∀ π : Equiv.Perm (Fin N),
      (orderedPairSum b π) ^ 2 =
      (4⁻¹ : ℝ) * (∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j) ^ 2 := by
    intro π
    rw [orderedPairSum_eq_half_sum_pairSign hb π]
    ring
  simp_rw [hrew, ← Finset.mul_sum]
  have hA : A = 2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0 :=
    sum_sq_eq_two_mul_upper hb
  have hdiv : ∑ π : Equiv.Perm (Fin N), (∑ i : Fin N, ∑ j : Fin N, b i j * pairSign π i j) ^ 2 =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) * (2 * A + 4 * R) / 3 := by
    linarith [hsum_sq]
  rw [hdiv, hA]
  field_simp [hcard_ne]
  ring

/-- **Exact Permutation-Reversal Variance Identity** (Flagship A35 Stage 1.1):
For ALL `N : ℕ` and any antisymmetric `b : Fin N → Fin N → ℝ`,
`𝔼_π[(S(π) - S(π^R))²] = (4/3) * (∑_{i<j} b_{ij}² + ∑_i (∑_j b_{ij})²)`. -/
theorem perm_reversal_variance_identity {N : ℕ} {b : Fin N → Fin N → ℝ}
    (hb : ∀ i j, b j i = -b i j) :
    permUnifExpect N (fun π => (orderedPairSum b π - orderedPairSum b (revOrder π)) ^ 2) =
      (4 / 3 : ℝ) *
        ((∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0) +
         (∑ i : Fin N, (∑ j : Fin N, b i j) ^ 2)) := by
  have h4 : ∀ π : Equiv.Perm (Fin N),
      (orderedPairSum b π - orderedPairSum b (revOrder π)) ^ 2 = 4 * (orderedPairSum b π) ^ 2 := by
    intro π
    rw [orderedPairSum_revOrder hb π]
    ring
  unfold permUnifExpect
  simp_rw [h4, ← Finset.mul_sum]
  have heq := perm_orderedPairSum_sq_expect hb
  unfold permUnifExpect at heq
  calc (Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * (4 * ∑ π, (orderedPairSum b π) ^ 2)
      = 4 * ((Fintype.card (Equiv.Perm (Fin N)) : ℝ)⁻¹ * ∑ π, (orderedPairSum b π) ^ 2) := by ring
    _ = 4 * ((1 / 3 : ℝ) *
          ((∑ i : Fin N, ∑ j : Fin N, if i < j then (b i j) ^ 2 else 0) +
           (∑ i : Fin N, (∑ j : Fin N, b i j) ^ 2))) := by rw [heq]
    _ = _ := by ring

/-- Concrete `N = 3` witness (`b_{ij} = i - j`):
exact reversal variance is `32`, with `∑_{i<j} b_{ij}² = 6` and correlated row-sum term
`∑_i (∑_j b_{ij})² = 18` — 4× larger than the naive independent-sign estimate `(4/3)*6 = 8`! -/
theorem perm_reversal_variance_n3_witness :
    let b : Fin 3 → Fin 3 → ℝ := fun i j => (i : ℝ) - (j : ℝ)
    (∀ i j, b j i = -b i j) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (b i j) ^ 2 else 0) = 6 ∧
    (∑ i : Fin 3, (∑ j : Fin 3, b i j) ^ 2) = 18 ∧
    permUnifExpect 3 (fun π => (orderedPairSum b π - orderedPairSum b (revOrder π)) ^ 2) = 32 ∧
    (4 / 3 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (b i j) ^ 2 else 0) = 8 := by
  intro b
  have hb : ∀ i j : Fin 3, b j i = -b i j := fun i j => by simp [b]
  have hs1 : (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (b i j) ^ 2 else 0) = 6 := by
    simp [Fin.sum_univ_three, b]; norm_num
  have hs2 : (∑ i : Fin 3, (∑ j : Fin 3, b i j) ^ 2) = 18 := by
    simp [Fin.sum_univ_three, b]; norm_num
  have hvar :
      permUnifExpect 3 (fun π => (orderedPairSum b π - orderedPairSum b (revOrder π)) ^ 2) = 32 := by
    rw [perm_reversal_variance_identity hb, hs1, hs2]
    norm_num
  refine ⟨hb, hs1, hs2, hvar, ?_⟩
  rw [hs1]; norm_num

/-! ### Permutation Variance Inequality Under Transposition Sensitivity -/

/-- Uniform variance over all permutations `π ∈ S_N`. -/
noncomputable def permUnifVar (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) : ℝ :=
  permUnifExpect N (fun π => (f π - permUnifExpect N f) ^ 2)

private lemma permUnifExpect_const (N : ℕ) (c : ℝ) :
    permUnifExpect N (fun _ => c) = c := by
  unfold permUnifExpect
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin N))
  simp [hpos.ne']

private lemma permUnifExpect_add (N : ℕ) (f g : Equiv.Perm (Fin N) → ℝ) :
    permUnifExpect N (fun π => f π + g π) = permUnifExpect N f + permUnifExpect N g := by
  unfold permUnifExpect
  rw [Finset.sum_add_distrib, mul_add]

private lemma permUnifExpect_mul_const (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) (c : ℝ) :
    permUnifExpect N (fun π => c * f π) = c * permUnifExpect N f := by
  unfold permUnifExpect
  rw [← Finset.mul_sum]; ring

private lemma permUnifExpect_mono {N : ℕ} {f g : Equiv.Perm (Fin N) → ℝ}
    (h : ∀ π, f π ≤ g π) :
    permUnifExpect N f ≤ permUnifExpect N g := by
  unfold permUnifExpect
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => h π) ?_
  positivity

private lemma permUnifExpect_nonneg {N : ℕ} {f : Equiv.Perm (Fin N) → ℝ}
    (h : ∀ π, 0 ≤ f π) :
    0 ≤ permUnifExpect N f := by
  unfold permUnifExpect
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun π _ => h π)

/-- Embed `σ ∈ S_n` as a permutation of `Fin (n + 1)` fixing `0`. -/
private def liftPermZero {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun k => (σ k).succ)
  invFun := Fin.cases 0 (fun k => (σ.symm k).succ)
  left_inv i := by refine Fin.cases ?_ ?_ i <;> simp
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private lemma liftPermZero_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermZero σ 0 = 0 := rfl

private lemma liftPermZero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    liftPermZero σ k.succ = (σ k).succ := rfl

private lemma liftPermZero_trans_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (p q : Fin n) :
    (Equiv.swap p.succ q.succ).trans (liftPermZero σ) =
      liftPermZero ((Equiv.swap p q).trans σ) := by
  refine Equiv.ext fun i => ?_
  refine Fin.cases ?_ ?_ i
  · simp [liftPermZero, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero p).symm (Fin.succ_ne_zero q).symm]
  · intro k
    change liftPermZero σ (Equiv.swap p.succ q.succ k.succ) = (σ (Equiv.swap p q k)).succ
    by_cases h1 : k = p
    · subst h1; simp [liftPermZero]
    · by_cases h2 : k = q
      · subst h2; simp [liftPermZero]
      · have h1' : k.succ ≠ p.succ := fun h => h1 (Fin.succ_injective n h)
        have h2' : k.succ ≠ q.succ := fun h => h2 (Fin.succ_injective n h)
        simp [liftPermZero, Equiv.swap_apply_of_ne_of_ne h1 h2,
          Equiv.swap_apply_of_ne_of_ne h1' h2']

/-- Bijection `Fin (n + 1) × S_n ≃ S_{n + 1}` mapping `(v, σ)` to a permutation with `π 0 = v`. -/
private def consPermEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := (liftPermZero p.2).trans (Equiv.swap 0 p.1)
  invFun π :=
    let v := π 0
    let π' := π.trans (Equiv.swap 0 v)
    have h0 : π' 0 = 0 := by simp [π', v]
    have h0_inv : π'.symm 0 = 0 := by
      have := congrArg π'.symm h0
      simpa using this.symm
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun k => (π' k.succ).pred (by
          intro h
          have : k.succ = 0 := π'.injective (h.trans h0.symm)
          exact Fin.succ_ne_zero k this)
        invFun := fun k => (π'.symm k.succ).pred (by
          intro h
          have : k.succ = 0 := π'.symm.injective (h.trans h0_inv.symm)
          exact Fin.succ_ne_zero k this)
        left_inv := fun k => by
          apply Fin.succ_injective n
          simp [Fin.succ_pred]
        right_inv := fun k => by
          apply Fin.succ_injective n
          simp [Fin.succ_pred] }
    (v, σ)
  left_inv p := by
    rcases p with ⟨v, σ⟩
    have hv : ((liftPermZero σ).trans (Equiv.swap 0 v)) 0 = v := by
      simp [liftPermZero_zero]
    have hcomp : ((liftPermZero σ).trans (Equiv.swap 0 v)).trans (Equiv.swap 0 v) =
        liftPermZero σ := by
      refine Equiv.ext fun i => ?_
      simp [Equiv.trans_apply]
    refine Prod.ext hv (Equiv.ext fun k => ?_)
    change (((((liftPermZero σ).trans (Equiv.swap 0 v)).trans
      (Equiv.swap 0 (((liftPermZero σ).trans (Equiv.swap 0 v)) 0))) k.succ).pred _) = σ k
    apply Fin.succ_injective n
    rw [Fin.succ_pred, hv, hcomp, liftPermZero_succ]
  right_inv π := by
    refine Equiv.ext fun i => ?_
    simp only [Equiv.trans_apply]
    refine Fin.cases ?_ ?_ i
    · simp [liftPermZero_zero]
    · intro k
      simp [liftPermZero_succ, Fin.succ_pred]

/-- **Reusable Permutation Variance Bound (McDiarmid / Total-Variance Induction)**:
If swapping any two positions `p, q` in `π ∈ S_N` changes `f π` by at most `c ≥ 0`, then
`Var_π(f) ≤ N * c²` (for ALL `N : ℕ`). -/
theorem perm_var_le_of_swap_bound :
    ∀ {N : ℕ} {f : Equiv.Perm (Fin N) → ℝ} {c : ℝ},
      0 ≤ c →
      (∀ (π : Equiv.Perm (Fin N)) (p q : Fin N),
        |f ((Equiv.swap p q).trans π) - f π| ≤ c) →
      permUnifVar N f ≤ (N : ℝ) * c ^ 2
  | 0, f, c, _, _ => by
      have hzero : permUnifVar 0 f = 0 := by
        unfold permUnifVar permUnifExpect
        have hconst : ∀ π : Equiv.Perm (Fin 0),
            f π = (Fintype.card (Equiv.Perm (Fin 0)) : ℝ)⁻¹ * ∑ σ, f σ := by
          intro π
          have hcard : Fintype.card (Equiv.Perm (Fin 0)) = 1 := by simp
          have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {π} := by
            ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
            exact Subsingleton.elim σ π
          rw [hcard, huniv]
          simp
        have hsum0 : ∑ π : Equiv.Perm (Fin 0),
            (f π - (Fintype.card (Equiv.Perm (Fin 0)) : ℝ)⁻¹ * ∑ σ, f σ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun π _ => by rw [← hconst π]; simp
        rw [hsum0, mul_zero]
      simp [hzero]
  | n + 1, f, c, hc, hswap => by
      set g : Fin (n + 1) → Equiv.Perm (Fin n) → ℝ :=
        fun v σ => f (consPermEquiv n (v, σ))
      set μ : Fin (n + 1) → ℝ := fun v => permUnifExpect n (g v)
      set m : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), μ v
      have hcard_eq : (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        have h := Fintype.card_congr (consPermEquiv n)
        rw [Fintype.card_prod, Fintype.card_fin] at h
        exact_mod_cast h.symm
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hcn_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
      -- Total mean equals average of conditional means μ v
      have hm_eq : permUnifExpect (n + 1) f = m := by
        calc permUnifExpect (n + 1) f
            = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (n + 1)), f π := rfl
          _ = (((n + 1 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
                ∑ v : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), g v σ := by
              rw [hcard_eq, ← Equiv.sum_comp (consPermEquiv n), Fintype.sum_prod_type]
          _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1),
                ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), g v σ) := by
              rw [mul_inv, mul_assoc, Finset.mul_sum]
          _ = m := rfl
      -- Law of total variance
      have htot_var : permUnifVar (n + 1) f =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), permUnifVar n (g v) +
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (μ v - m) ^ 2 := by
        have hinner : ∀ v : Fin (n + 1),
            (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), (g v σ - m) ^ 2 =
            permUnifVar n (g v) + (μ v - m) ^ 2 := by
          intro v
          have hsum_gv : ∑ σ : Equiv.Perm (Fin n), g v σ =
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * μ v := by
            change ∑ σ, g v σ =
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
                ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, g v σ)
            rw [← mul_assoc, mul_inv_cancel₀ hcn_pos.ne', one_mul]
          have hcross : ∑ σ : Equiv.Perm (Fin n), (g v σ - μ v) = 0 := by
            rw [Finset.sum_sub_distrib, hsum_gv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              sub_self]
          have hsq_exp : ∑ σ : Equiv.Perm (Fin n), (g v σ - m) ^ 2 =
              ∑ σ : Equiv.Perm (Fin n), (g v σ - μ v) ^ 2 +
              (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (μ v - m) ^ 2 := by
            have hpt : ∀ σ : Equiv.Perm (Fin n),
                (g v σ - m) ^ 2 = (g v σ - μ v) ^ 2 +
                  (2 * (μ v - m)) * (g v σ - μ v) + (μ v - m) ^ 2 := fun σ => by ring
            calc ∑ σ, (g v σ - m) ^ 2
                = ∑ σ, ((g v σ - μ v) ^ 2 + (2 * (μ v - m)) * (g v σ - μ v) + (μ v - m) ^ 2) :=
                  Finset.sum_congr rfl fun σ _ => hpt σ
              _ = ∑ σ, (g v σ - μ v) ^ 2 + (2 * (μ v - m)) * ∑ σ, (g v σ - μ v) +
                  ∑ _σ : Equiv.Perm (Fin n), (μ v - m) ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = ∑ σ, (g v σ - μ v) ^ 2 +
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (μ v - m) ^ 2 := by
                  rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, (g v σ - m) ^ 2
              = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, (g v σ - μ v) ^ 2 +
                ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
                  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) * (μ v - m) ^ 2 := by
                  rw [hsq_exp, mul_add, mul_assoc]
            _ = permUnifVar n (g v) + (μ v - m) ^ 2 := by
                rw [inv_mul_cancel₀ hcn_pos.ne', one_mul]; rfl
        calc permUnifVar (n + 1) f
            = (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)⁻¹ *
                ∑ π : Equiv.Perm (Fin (n + 1)), (f π - m) ^ 2 := by
                unfold permUnifVar; rw [hm_eq]; rfl
          _ = (((n + 1 : ℕ) : ℝ) * (Fintype.card (Equiv.Perm (Fin n)) : ℝ))⁻¹ *
                ∑ v : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n), (g v σ - m) ^ 2 := by
                rw [hcard_eq, ← Equiv.sum_comp (consPermEquiv n), Fintype.sum_prod_type]
          _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1),
                ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
                  ∑ σ : Equiv.Perm (Fin n), (g v σ - m) ^ 2) := by
                rw [mul_inv, mul_assoc, Finset.mul_sum]
          _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (permUnifVar n (g v) + (μ v - m) ^ 2) := by
                congr 1; exact Finset.sum_congr rfl fun v _ => hinner v
          _ = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), permUnifVar n (g v) +
              ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (μ v - m) ^ 2 := by
                rw [Finset.sum_add_distrib, mul_add]
      -- Bound conditional variances by IH
      have hcond_le : ∀ v : Fin (n + 1), permUnifVar n (g v) ≤ (n : ℝ) * c ^ 2 := by
        intro v
        refine perm_var_le_of_swap_bound hc ?_
        intro σ p q
        have heq : consPermEquiv n (v, (Equiv.swap p q).trans σ) =
            (Equiv.swap p.succ q.succ).trans (consPermEquiv n (v, σ)) := by
          simp only [consPermEquiv, Equiv.coe_fn_mk, ← liftPermZero_trans_swap, Equiv.trans_assoc]
        change |f (consPermEquiv n (v, (Equiv.swap p q).trans σ)) -
            f (consPermEquiv n (v, σ))| ≤ c
        rw [heq]
        exact hswap _ p.succ q.succ
      -- Bound |μ v - μ w| ≤ c via the exact swap bijection between fibers {π 0 = v} and {π 0 = w}
      have hμ_lip : ∀ v w : Fin (n + 1), |μ v - μ w| ≤ c := by
        intro v w
        let φ : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun σ =>
          let π := consPermEquiv n (v, σ)
          let π' := (Equiv.swap 0 (π.symm w)).trans π
          ((consPermEquiv n).symm π').2
        have hφ_fst : ∀ σ : Equiv.Perm (Fin n),
            let π := consPermEquiv n (v, σ)
            let π' := (Equiv.swap 0 (π.symm w)).trans π
            ((consPermEquiv n).symm π').1 = w := by
          intro σ
          change ((Equiv.swap 0 ((consPermEquiv n (v, σ)).symm w)).trans
            (consPermEquiv n (v, σ))) 0 = w
          simp
        have hφ_eq : ∀ σ : Equiv.Perm (Fin n),
            consPermEquiv n (w, φ σ) =
              (Equiv.swap 0 ((consPermEquiv n (v, σ)).symm w)).trans (consPermEquiv n (v, σ)) := by
          intro σ
          have hpair : (w, φ σ) = (consPermEquiv n).symm
              ((Equiv.swap 0 ((consPermEquiv n (v, σ)).symm w)).trans (consPermEquiv n (v, σ))) :=
            Prod.ext (hφ_fst σ).symm rfl
          rw [hpair, Equiv.apply_symm_apply]
        have hφ_inj : Function.Injective φ := by
          intro σ₁ σ₂ h12
          have hπ_eq : consPermEquiv n (w, φ σ₁) = consPermEquiv n (w, φ σ₂) := by rw [h12]
          rw [hφ_eq σ₁, hφ_eq σ₂] at hπ_eq
          set π₁ := consPermEquiv n (v, σ₁)
          set π₂ := consPermEquiv n (v, σ₂)
          set r₁ := π₁.symm w
          set r₂ := π₂.symm w
          have hπ1_0 : π₁ 0 = v := by simp [π₁, consPermEquiv, liftPermZero_zero]
          have hπ2_0 : π₂ 0 = v := by simp [π₂, consPermEquiv, liftPermZero_zero]
          have hr1 : ((Equiv.swap 0 r₁).trans π₁).symm v = r₁ := by
            apply ((Equiv.swap 0 r₁).trans π₁).injective
            rw [Equiv.apply_symm_apply]
            symm
            calc ((Equiv.swap 0 r₁).trans π₁) r₁ = π₁ (Equiv.swap 0 r₁ r₁) := rfl
              _ = π₁ 0 := by rw [Equiv.swap_apply_right]
              _ = v := hπ1_0
          have hr2 : ((Equiv.swap 0 r₂).trans π₂).symm v = r₂ := by
            apply ((Equiv.swap 0 r₂).trans π₂).injective
            rw [Equiv.apply_symm_apply]
            symm
            calc ((Equiv.swap 0 r₂).trans π₂) r₂ = π₂ (Equiv.swap 0 r₂ r₂) := rfl
              _ = π₂ 0 := by rw [Equiv.swap_apply_right]
              _ = v := hπ2_0
          have hr_eq : r₁ = r₂ := by rw [← hr1, ← hr2, hπ_eq]
          have hπ_orig : π₁ = π₂ := by
            have := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => (Equiv.swap 0 r₁).trans τ) hπ_eq
            refine Equiv.ext fun x => ?_
            have hx := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ x) this
            simpa [Equiv.trans_apply, hr_eq] using hx
          have hp := congrArg (fun τ => ((consPermEquiv n).symm τ).2) hπ_orig
          dsimp only [π₁, π₂] at hp
          rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hp
        have hφ_bij : Function.Bijective φ := Finite.injective_iff_bijective.mp hφ_inj
        let eφ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.ofBijective φ hφ_bij
        have hμw : μ w = permUnifExpect n (fun σ => g w (φ σ)) := by
          unfold μ permUnifExpect
          congr 1
          exact (Equiv.sum_comp eφ (g w)).symm
        rw [hμw]
        have hdiff : μ v - permUnifExpect n (fun σ => g w (φ σ)) =
            permUnifExpect n (fun σ => g v σ - g w (φ σ)) := by
          unfold μ permUnifExpect
          rw [← mul_sub, ← Finset.sum_sub_distrib]
        rw [hdiff]
        unfold permUnifExpect
        rw [abs_mul, abs_of_pos (inv_pos.mpr hcn_pos)]
        calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * |∑ σ, (g v σ - g w (φ σ))|
            ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ σ, |g v σ - g w (φ σ)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
          _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), c := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
              change |f (consPermEquiv n (v, σ)) - f (consPermEquiv n (w, φ σ))| ≤ c
              rw [hφ_eq σ, abs_sub_comm]
              exact hswap _ 0 _
          _ = c := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hcn_pos.ne', one_mul]
      -- Bound |μ v - m| ≤ c, hence between-group variance ≤ c²
      have hμ_var : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (μ v - m) ^ 2 ≤ c ^ 2 := by
        have hpt : ∀ v : Fin (n + 1), (μ v - m) ^ 2 ≤ c ^ 2 := by
          intro v
          have habs : |μ v - m| ≤ c := by
            have heq : μ v - m = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ w : Fin (n + 1), (μ v - μ w) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
            rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hn1_pos)]
            calc ((n + 1 : ℕ) : ℝ)⁻¹ * |∑ w, (μ v - μ w)|
                ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ w, |μ v - μ w| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
              _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _w : Fin (n + 1), c :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hμ_lip v w) (by positivity)
              _ = c := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
          have hsq : |μ v - m| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
        calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (μ v - m) ^ 2
            ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _v : Fin (n + 1), c ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hpt v) (by positivity)
          _ = c ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
      have hwithin : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), permUnifVar n (g v) ≤
          (n : ℝ) * c ^ 2 := by
        calc ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), permUnifVar n (g v)
            ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ _v : Fin (n + 1), (n : ℝ) * c ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => hcond_le v) (by positivity)
          _ = (n : ℝ) * c ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← mul_assoc, inv_mul_cancel₀ hn1_pos.ne', one_mul]
      calc permUnifVar (n + 1) f
          = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), permUnifVar n (g v) +
            ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ v : Fin (n + 1), (μ v - m) ^ 2 := htot_var
        _ ≤ (n : ℝ) * c ^ 2 + c ^ 2 := add_le_add hwithin hμ_var
        _ = ((n + 1 : ℕ) : ℝ) * c ^ 2 := by push_cast; ring

/-- Corollary: `𝔼_π[(f π - f π^R)²] ≤ 4 * N * c²` whenever every position swap changes `f` by `≤ c`. -/
theorem perm_sub_rev_sq_expect_le_of_swap_bound {N : ℕ} {f : Equiv.Perm (Fin N) → ℝ} {c : ℝ}
    (hc : 0 ≤ c)
    (hswap : ∀ (π : Equiv.Perm (Fin N)) (p q : Fin N),
      |f ((Equiv.swap p q).trans π) - f π| ≤ c) :
    permUnifExpect N (fun π => (f π - f (revOrder π)) ^ 2) ≤ 4 * (N : ℝ) * c ^ 2 := by
  let m := permUnifExpect N f
  let revE : Equiv.Perm (Fin N) ≃ Equiv.Perm (Fin N) :=
    { toFun := revOrder
      invFun := revOrder
      left_inv := fun π => Equiv.ext fun x => by simp [revOrder, Fin.revPerm]
      right_inv := fun π => Equiv.ext fun x => by simp [revOrder, Fin.revPerm] }
  have hrev_var : permUnifExpect N (fun π => (f (revOrder π) - m) ^ 2) = permUnifVar N f := by
    unfold permUnifVar permUnifExpect
    congr 1
    exact Equiv.sum_comp revE (fun π => (f π - m) ^ 2)
  have hpt : ∀ π : Equiv.Perm (Fin N),
      (f π - f (revOrder π)) ^ 2 ≤ 2 * (f π - m) ^ 2 + 2 * (f (revOrder π) - m) ^ 2 := by
    intro π; nlinarith [sq_nonneg ((f π - m) + (f (revOrder π) - m))]
  calc permUnifExpect N (fun π => (f π - f (revOrder π)) ^ 2)
      ≤ permUnifExpect N (fun π => 2 * (f π - m) ^ 2 + 2 * (f (revOrder π) - m) ^ 2) :=
        permUnifExpect_mono hpt
    _ = 2 * permUnifVar N f + 2 * permUnifExpect N (fun π => (f (revOrder π) - m) ^ 2) := by
        rw [permUnifExpect_add, permUnifExpect_mul_const, permUnifExpect_mul_const]
        rfl
    _ = 4 * permUnifVar N f := by rw [hrev_var]; ring
    _ ≤ 4 * ((N : ℝ) * c ^ 2) := by
        linarith [perm_var_le_of_swap_bound hc hswap]
    _ = 4 * (N : ℝ) * c ^ 2 := by ring

end TheoryLab.Support
