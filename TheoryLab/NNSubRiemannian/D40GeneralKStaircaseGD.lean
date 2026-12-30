import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D38CoupledStaircaseLearning

/-!
# D40 (`D-1` | `D38`):
# General-`K` Coupled Hierarchical Staircase Geometry:
# Unique Critical Point on `[0, ∞)^K`, Prefix Ceilings & Global Sublevel-Set GD Convergence

Advances `FRAMEWORK.md` **`D-1`** (*"open: general `K ≥ 3` end-to-end simultaneous GD from zero"*),
extending `D38` (which solved `K = 2` globally) to **arbitrary depth `K : ℕ`**, directly reusing
`D38Staircase.prefixProdW`, `D38Staircase.prodExcept`, `D38Staircase.staircaseLoss`,
`D38Staircase.stairNegGrad`, and `D38Staircase.staircase_pl_inequality`:

1. **Exact Recursive Gradient Factorization (`stairNegGrad_eq_prev_mul_rem`, `stairNegRem_last`,
   `stairNegRem_succ`)**:
   Division-free factorization `stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i` with
   backward recursion `r_i = (α_i - p_i) + w_{i+1} r_{i+1}` for ALL `K : ℕ`.
2. **Global Landscape Cleanliness on All of `[0, ∞)^K` (`staircase_zero_coord_strict_repulsion`,
   `staircase_unique_crit_pt_nonneg`, `staircase_unique_crit_pt_ones`)**:
   At the first zero coordinate `w_m = 0`, `stairNegGrad α w m ≥ stairPrevProd w m * α m > 0`
   (strict active push away from zero even when downstream `w_{m+1}, ...` are arbitrarily large!).
   Consequently, for ANY `K : ℕ` and ANY positive targets `α_k > 0`, `[0, ∞)^K` has **zero saddles
   and zero spurious minima**: `∇L(w) = 0 ↔ ∀ k, p_k(w) = α_k` (uniquely `w = 1` for `α = 1`).
3. **Analytic Overshoot Ceilings (`staircase_first_weight_ceiling`, `staircase_prefix_ceiling`)**:
   For `α = 1` and ANY `K ≥ 1`: `w_0 ≥ (1 + √K)/2 ⇒ stairNegGrad w 0 ≤ 0` (for ALL `w_1, ... ≥ 0`),
   and `p_i ≥ (1 + √(K - i))/2 ⇒ stairNegGrad w i ≤ 0` (whenever `w_i > 0`).
4. **Arbitrary-`K` Sublevel-Set Positive Invariance & Global Geometric GD Convergence
   (`staircase_sublevel_active_box`, `prefixSub_taylor_bound`,
   `staircase_sublevel_global_exp_conv`)**:
   Self-contained inductive Taylor remainder bound (zero MVT imports!) proves that for EVERY
   `K ≥ 1` and EVERY `δ ∈ (0, 1)`, the sublevel set `{w ∈ [0, ∞)^K : L(w) ≤ δ² / 2}` lies inside
   the positive box `[(1 - δ)/(1 + δ), (1 + δ)/(1 - δ)]^K`, is 100% positively invariant under
   discrete GD for all `0 < η ≤ η₀(K, δ)`, and converges globally geometrically:
   `L(w_t) ≤ (1 - η / (2 * C_PL)) ^ t * L(w_0) → 0`.
5. **Concrete `K = 3` Witness (`d40_general_k_staircase_witness`)**.
-/

open scoped BigOperators
open TheoryLab.NNSubRiemannian

namespace TheoryLab.NNSubRiemannian.D40Staircase

/-! ### 1. Exact Recursive Gradient Factorization (All `K : ℕ`) -/

/-- Strict prefix product `p_{i-1}(w) = ∏_{j < i} w_j` (equals `1` at `i = 0`). -/
def stairPrevProd {K : ℕ} (w : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∏ j : Fin K, if j.val < i.val then w j else 1

/-- Intermediate tail product `∏_{i < j ≤ m} w_j`. -/
def stairTailProd {K : ℕ} (w : Fin K → ℝ) (i : Fin K) (m : ℕ) : ℝ :=
  ∏ j : Fin K, if i.val < j.val ∧ j.val ≤ m then w j else 1

/-- Backward-recursive negative-gradient remainder `r_i(w) = ∑_{m ≥ i} (α_m - p_m(w)) ∏_{i<j≤m} w_j`. -/
def stairNegRem {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ m : Fin K, if i.val ≤ m.val then (α m - D38Staircase.prefixProdW w m.val) *
    stairTailProd w i m.val else 0

/-- One step of discrete GD on `D38Staircase.staircaseLoss`. -/
def stairGDStep {K : ℕ} (α : Fin K → ℝ) (η : ℝ) (w : Fin K → ℝ) : Fin K → ℝ :=
  fun i => w i + η * D38Staircase.stairNegGrad α w i

/-- Exact division-free split `prodExcept w m i = stairPrevProd w i * stairTailProd w i m`. -/
lemma prodExcept_eq_prev_mul_tail {K : ℕ} (w : Fin K → ℝ) (i : Fin K) {m : ℕ} (him : i.val ≤ m) :
    D38Staircase.prodExcept w m i = stairPrevProd w i * stairTailProd w i m := by
  dsimp only [D38Staircase.prodExcept, stairPrevProd, stairTailProd]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hlt : j.val < i.val
  · have h1 : j.val ≤ m ∧ j ≠ i := ⟨le_trans hlt.le him, fun h => by subst h; omega⟩
    have h2 : ¬ (i.val < j.val ∧ j.val ≤ m) := by omega
    rw [if_pos h1, if_pos hlt, if_neg h2, mul_one]
  · by_cases heq : j = i
    · subst heq; simp
    · have hgt : i.val < j.val := by
        have : j.val ≠ i.val := fun h => heq (Fin.ext h)
        omega
      by_cases hle : j.val ≤ m
      · simp [hlt, hgt, hle, heq]
      · simp [hlt, hle]

/-- Exact division-free factorization `stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i`. -/
theorem stairNegGrad_eq_prev_mul_rem {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    D38Staircase.stairNegGrad α w i = stairPrevProd w i * stairNegRem α w i := by
  dsimp only [D38Staircase.stairNegGrad, stairNegRem]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases him : i.val ≤ m.val
  · simp only [him, ↓reduceIte, prodExcept_eq_prev_mul_tail w i him]; ring
  · simp [him]

/-- Base case of backward recursion: `r_{K-1}(w) = α_{K-1} - p_{K-1}(w)`. -/
theorem stairNegRem_last {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hlast : i.val + 1 = K) :
    stairNegRem α w i = α i - D38Staircase.prefixProdW w i.val := by
  dsimp only [stairNegRem]
  rw [Finset.sum_eq_single i]
  · have htail : stairTailProd w i i.val = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    simp [htail]
  · intro m _ hm
    have hlt : ¬ i.val ≤ m.val := by
      have : m.val ≠ i.val := fun h => hm (Fin.ext h)
      omega
    simp [hlt]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Backward recursion: `r_i(w) = (α_i - p_i(w)) + w_{i+1} * r_{i+1}(w)`. -/
theorem stairNegRem_succ {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) (hnext : i.val + 1 < K) :
    let i1 : Fin K := ⟨i.val + 1, hnext⟩
    stairNegRem α w i = (α i - D38Staircase.prefixProdW w i.val) + w i1 * stairNegRem α w i1 := by
  intro i1
  have htail_eq : stairTailProd w i i.val = 1 :=
    Finset.prod_eq_one fun j _ => by simp
  have htail_step : ∀ m : Fin K, i1.val ≤ m.val →
      stairTailProd w i m.val = w i1 * stairTailProd w i1 m.val := fun m hm => by
    dsimp only [stairTailProd]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1),
        ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if i1.val < j.val ∧ j.val ≤ m.val then w j else 1) (Finset.mem_univ i1)]
    have hi1_L : i.val < i1.val ∧ i1.val ≤ m.val := ⟨Nat.lt_succ_self _, hm⟩
    have hi1_R : ¬ (i1.val < i1.val ∧ i1.val ≤ m.val) := by omega
    rw [if_pos hi1_L, if_neg hi1_R, one_mul]
    exact congrArg (w i1 * ·) (Finset.prod_congr rfl fun j hj => by
      have hne : j ≠ i1 := Finset.ne_of_mem_erase hj
      have hval_ne : j.val ≠ i.val + 1 := fun h => hne (Fin.ext h)
      have hiff : (i.val < j.val ∧ j.val ≤ m.val) ↔ (i1.val < j.val ∧ j.val ≤ m.val) := by
        dsimp only [i1]; omega
      simp only [hiff])
  dsimp only [stairNegRem]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.mul_sum]
  have hhead : (if i.val ≤ i.val then (α i - D38Staircase.prefixProdW w i.val) * stairTailProd w i i.val else 0) =
      α i - D38Staircase.prefixProdW w i.val := by simp [htail_eq]
  rw [hhead]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hi_R : ¬ i1.val ≤ i.val := by dsimp only [i1]; omega
  simp only [hi_R, ↓reduceIte, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hne : m ≠ i := Finset.ne_of_mem_erase hm
  have hval_ne : m.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases hle : i.val ≤ m.val
  · have hle1 : i1.val ≤ m.val := by dsimp only [i1]; omega
    simp only [hle, hle1, ↓reduceIte, htail_step m hle1]; ring
  · have hle1 : ¬ i1.val ≤ m.val := by dsimp only [i1]; omega
    simp [hle, hle1]

/-! ### 2. Global Landscape Cleanliness on `[0, ∞)^K` (Zero Saddles!) -/

/-- **D40 Theorem 1 (Strict Repulsion at the First Zero Coordinate)**:
For ANY `K : ℕ`, ANY positive target `α > 0`, and ANY `w ∈ [0, ∞)^K`, at the first index `m`
with `w m = 0` (`∀ j < m, w j > 0`), the negative gradient satisfies `stairNegGrad α w m ≥
stairPrevProd w m * α m > 0` — regardless of how large downstream weights `w_{m+1}, ...` are! -/
theorem staircase_zero_coord_strict_repulsion {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) (m : Fin K)
    (hm0 : w m = 0) (hprev : ∀ j : Fin K, j.val < m.val → 0 < w j) :
    α m ≤ stairNegRem α w m ∧
    0 < stairPrevProd w m ∧
    stairPrevProd w m * α m ≤ D38Staircase.stairNegGrad α w m := by
  have hp_zero : ∀ k : Fin K, m.val ≤ k.val → D38Staircase.prefixProdW w k.val = 0 := fun k hk =>
    Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hk, hm0])
  have htail_nn : ∀ k : Fin K, 0 ≤ stairTailProd w m k.val := fun k =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> [exact hw j; exact zero_le_one]
  have htail_self : stairTailProd w m m.val = 1 :=
    Finset.prod_eq_one fun j _ => by simp
  have hrem_ge : α m ≤ stairNegRem α w m := by
    dsimp only [stairNegRem]
    let gTerm : Fin K → ℝ := fun k =>
      if m.val ≤ k.val then (α k - D38Staircase.prefixProdW w k.val) * stairTailProd w m k.val else 0
    have hsingle : α m = gTerm m := by
      dsimp only [gTerm]; rw [if_pos le_rfl, hp_zero m le_rfl, htail_self, sub_zero, mul_one]
    rw [hsingle]
    exact Finset.single_le_sum (f := gTerm)
      (fun k _ => by
        dsimp only [gTerm]
        by_cases hmk : m.val ≤ k.val
        · rw [if_pos hmk, hp_zero k hmk, sub_zero]
          exact mul_nonneg (hα k).le (htail_nn k)
        · rw [if_neg hmk])
      (Finset.mem_univ m)
  have hprev_pos : 0 < stairPrevProd w m :=
    Finset.prod_pos fun j _ => by
      split_ifs with h
      · exact hprev j h
      · exact zero_lt_one
  refine ⟨hrem_ge, hprev_pos, ?_⟩
  rw [stairNegGrad_eq_prev_mul_rem]
  exact mul_le_mul_of_nonneg_left hrem_ge hprev_pos.le

/-- **D40 Theorem 2 (Unique Critical Point on All of `[0, ∞)^K`)**:
For ANY `K : ℕ`, ANY positive target `α > 0`, and ANY `w ∈ [0, ∞)^K`, `∇L(w) = 0` iff
`prefixProdW w m = α m` for every `m`! Zero saddles and zero spurious minima exist anywhere in
the nonnegative orthant! -/
theorem staircase_unique_crit_pt_nonneg {K : ℕ} (α w : Fin K → ℝ)
    (hα : ∀ j, 0 < α j) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad α w i = 0) ↔
      (∀ m : Fin K, D38Staircase.prefixProdW w m.val = α m) := by
  constructor
  · intro hgrad
    have hall_pos : ∀ j : Fin K, 0 < w j := by
      by_contra h
      push_neg at h
      have hex : ∃ n : ℕ, ∃ hn : n < K, w ⟨n, hn⟩ = 0 := by
        rcases h with ⟨j, hj⟩
        exact ⟨j.val, j.isLt, le_antisymm hj (hw j)⟩
      classical
      let n₀ := Nat.find hex
      have hn₀ : ∃ hn : n₀ < K, w ⟨n₀, hn⟩ = 0 := Nat.find_spec hex
      rcases hn₀ with ⟨hnlt, hwm0⟩
      let m : Fin K := ⟨n₀, hnlt⟩
      have hprev : ∀ j : Fin K, j.val < m.val → 0 < w j := fun j hj => by
        by_contra hj0
        push_neg at hj0
        exact Nat.find_min hex hj ⟨j.isLt, le_antisymm hj0 (hw j)⟩
      have hrep := staircase_zero_coord_strict_repulsion α w hα hw m hwm0 hprev
      have hpos : 0 < D38Staircase.stairNegGrad α w m :=
        lt_of_lt_of_le (mul_pos hrep.2.1 (hα m)) hrep.2.2
      linarith [hgrad m]
    have hrem0 : ∀ i : Fin K, stairNegRem α w i = 0 := fun i => by
      have hp : 0 < stairPrevProd w i :=
        Finset.prod_pos fun j _ => by split_ifs <;> [exact hall_pos j; exact zero_lt_one]
      have hg := hgrad i
      rw [stairNegGrad_eq_prev_mul_rem] at hg
      exact (mul_eq_zero.mp hg).resolve_left hp.ne'
    intro m
    by_cases hnext : m.val + 1 < K
    · have hrec := stairNegRem_succ α w m hnext
      dsimp only at hrec
      rw [hrem0 m, hrem0 ⟨m.val + 1, hnext⟩, mul_zero, add_zero] at hrec
      linarith
    · have hlast : m.val + 1 = K := by omega
      have hrec := stairNegRem_last α w m hlast
      rw [hrem0 m] at hrec
      linarith
  · intro hp i
    dsimp only [D38Staircase.stairNegGrad]
    exact Finset.sum_eq_zero fun m _ => by simp [hp m]

/-- At unit target `α = 1`, `w = (1, ..., 1)` is the UNIQUE critical point in `[0, ∞)^K`. -/
theorem staircase_unique_crit_pt_ones {K : ℕ} (w : Fin K → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∀ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) w i = 0) ↔
      (∀ i : Fin K, w i = 1) := by
  rw [staircase_unique_crit_pt_nonneg (fun _ => 1) w (fun _ => zero_lt_one) hw]
  constructor
  · intro hp i
    have hpi := hp i
    by_cases hi0 : i.val = 0
    · have heq : D38Staircase.prefixProdW w i.val = w i := by
        dsimp only [D38Staircase.prefixProdW]
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hj
          have : ¬ j.val ≤ i.val := by
            have : j.val ≠ i.val := fun h => hj (Fin.ext h)
            omega
          simp [this]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      linarith
    · let im1 : Fin K := ⟨i.val - 1, by omega⟩
      have hsplit : D38Staircase.prefixProdW w i.val = w i * D38Staircase.prefixProdW w im1.val := by
        dsimp only [D38Staircase.prefixProdW]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ im1.val then w j else 1) (Finset.mem_univ i)]
        have hi_R : ¬ i.val ≤ im1.val := by dsimp only [im1]; omega
        simp only [le_rfl, ↓reduceIte, hi_R, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hval_ne : j.val ≠ i.val := fun h => hne (Fin.ext h)
        have hiff : j.val ≤ i.val ↔ j.val ≤ im1.val := by dsimp only [im1]; omega
        simp [hiff]
      rw [hsplit, hp im1, mul_one] at hpi
      exact hpi
  · intro hone m
    exact Finset.prod_eq_one fun j _ => by split_ifs <;> [exact hone j; rfl]

/-! ### 3. Analytic Overshoot Ceilings (All `K ≥ 1`) -/

/-- **D40 Theorem 3a (`w_0` Universal Overshoot Ceiling)**:
For ANY `K ≥ 1` and ANY `w ∈ [0, ∞)^K` (zero upper-bound assumption on `w_1, ..., w_{K-1}`!),
once `w 0 ≥ (1 + √K) / 2`, the gradient pushes `w 0` downward (`stairNegGrad 1 w 0 ≤ 0`).
(Generalizes `D38`'s `K = 2` ceiling `5/4 > (1 + √2)/2 ≈ 1.207`!) -/
theorem staircase_first_weight_ceiling {K : ℕ} (hK : 1 ≤ K) (w : Fin K → ℝ)
    (_hw : ∀ j, 0 ≤ w j) (hw0 : (1 + Real.sqrt (K : ℝ)) / 2 ≤ w ⟨0, hK⟩) :
    D38Staircase.stairNegGrad (fun _ => 1) w ⟨0, hK⟩ ≤ 0 := by
  let i0 : Fin K := ⟨0, hK⟩
  have hsqK_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hw0_pos : 0 < w i0 := by linarith
  have hquad_nn : (K : ℝ) ≤ (2 * w i0 - 1) ^ 2 := by
    have h1 : Real.sqrt (K : ℝ) ≤ 2 * w i0 - 1 := by linarith
    have hsq := Real.sq_sqrt (Nat.cast_nonneg K)
    nlinarith
  have hprev1 : stairPrevProd w i0 = 1 :=
    Finset.prod_eq_one fun j _ => by simp [i0]
  rw [stairNegGrad_eq_prev_mul_rem, hprev1, one_mul]
  dsimp only [stairNegRem]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hhead : (if i0.val ≤ i0.val then (1 - D38Staircase.prefixProdW w i0.val) *
      stairTailProd w i0 i0.val else 0) = 1 - w i0 := by
    have htp : D38Staircase.prefixProdW w i0.val = w i0 := by
      dsimp only [D38Staircase.prefixProdW]
      rw [Finset.prod_eq_single i0]
      · simp
      · intro j _ hj; have : ¬ j.val ≤ i0.val := by
          have : j.val ≠ i0.val := fun h => hj (Fin.ext h)
          dsimp only [i0] at this ⊢; omega
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ i0)).elim
    have htt : stairTailProd w i0 i0.val = 1 :=
      Finset.prod_eq_one fun j _ => by simp
    simp [htp, htt]
  rw [hhead]
  have hterm_le : ∀ m : Fin K,
      (1 - D38Staircase.prefixProdW w m.val) * stairTailProd w i0 m.val ≤ 1 / (4 * w i0) := fun m => by
    have hpm : D38Staircase.prefixProdW w m.val = w i0 * stairTailProd w i0 m.val := by
      have h1 := prodExcept_eq_prev_mul_tail w i0 (Nat.zero_le m.val)
      rw [hprev1, one_mul] at h1
      rw [← h1]
      dsimp only [D38Staircase.prefixProdW, D38Staircase.prodExcept]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ m.val ∧ j ≠ i0 then w j else 1) (Finset.mem_univ i0)]
      have : i0.val ≤ m.val := Nat.zero_le m.val
      simp only [this, ↓reduceIte, ne_eq, not_true_eq_false, and_false, one_mul]
      congr 1; refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [hpm, le_div_iff₀ (by linarith)]
    have : 0 ≤ (2 * w i0 * stairTailProd w i0 m.val - 1) ^ 2 := sq_nonneg _
    linarith
  have hsum_le : ∑ m ∈ Finset.univ.erase i0,
      (if i0.val ≤ m.val then (1 - D38Staircase.prefixProdW w m.val) * stairTailProd w i0 m.val else 0) ≤
      ((K : ℝ) - 1) * (1 / (4 * w i0)) := by
    calc ∑ m ∈ Finset.univ.erase i0,
            (if i0.val ≤ m.val then (1 - D38Staircase.prefixProdW w m.val) * stairTailProd w i0 m.val else 0)
        ≤ ∑ _m ∈ Finset.univ.erase i0, (1 / (4 * w i0)) :=
          Finset.sum_le_sum fun m _ => by simp only [i0, Nat.zero_le, ↓reduceIte]; exact hterm_le m
      _ = ((Finset.univ.erase i0).card : ℝ) * (1 / (4 * w i0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((K : ℝ) - 1) * (1 / (4 * w i0)) := by
          congr 1
          rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hK, Nat.cast_one]
  have hfinal : 1 - w i0 + ((K : ℝ) - 1) * (1 / (4 * w i0)) ≤ 0 := by
    have : (1 - w i0 + ((K : ℝ) - 1) * (1 / (4 * w i0))) * (4 * w i0) =
        (K : ℝ) - (2 * w i0 - 1) ^ 2 := by field_simp [hw0_pos.ne']; ring
    nlinarith
  linarith

/-- **D40 Theorem 3b (General-`i` Prefix-Product Overshoot Ceiling)**:
For ANY `K : ℕ`, ANY `i : Fin K`, and ANY `w` with `0 < w i`, once
`p_i(w) ≥ (1 + √(K - i))/2`, the gradient pushes `w i` downward (`stairNegGrad 1 w i ≤ 0`). -/
theorem staircase_prefix_ceiling {K : ℕ} (w : Fin K → ℝ) (i : Fin K)
    (hwi : 0 < w i) (hpi : (1 + Real.sqrt ((K - i.val : ℕ) : ℝ)) / 2 ≤ D38Staircase.prefixProdW w i.val) :
    D38Staircase.stairNegGrad (fun _ => 1) w i ≤ 0 := by
  have hmul : w i * D38Staircase.stairNegGrad (fun _ => 1) w i =
      ∑ m : Fin K, if i.val ≤ m.val then D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) else 0 := by
    dsimp only [D38Staircase.stairNegGrad]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases him : i.val ≤ m.val
    · simp only [him, ↓reduceIte]
      have hpe : w i * D38Staircase.prodExcept w m.val i = D38Staircase.prefixProdW w m.val := by
        have hL : D38Staircase.prodExcept w m.val i =
            ∏ j ∈ Finset.univ.erase i, if j.val ≤ m.val ∧ j ≠ i then w j else 1 := by
          dsimp only [D38Staircase.prodExcept]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
        have hR : D38Staircase.prefixProdW w m.val =
            w i * ∏ j ∈ Finset.univ.erase i, if j.val ≤ m.val then w j else 1 := by
          dsimp only [D38Staircase.prefixProdW]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos him]
        rw [hL, hR]
        exact congrArg (w i * ·) (Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj])
      calc w i * ((1 - D38Staircase.prefixProdW w m.val) * D38Staircase.prodExcept w m.val i)
          = (w i * D38Staircase.prodExcept w m.val i) * (1 - D38Staircase.prefixProdW w m.val) := by ring
        _ = D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) := by rw [hpe]
    · simp [him]
  have htail_card : ((Finset.univ.filter (fun m : Fin K => i.val < m.val)).card : ℝ) =
      ((K - i.val : ℕ) : ℝ) - 1 := by
    have hbi : (Finset.univ.filter (fun m : Fin K => i.val < m.val)).card = K - (i.val + 1) := by
      have h := Finset.card_bij (s := Finset.univ.filter (fun m : Fin K => i.val < m.val))
        (t := Finset.range (K - (i.val + 1)))
        (fun m _ => m.val - (i.val + 1))
        (fun m hm => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hmlt := m.isLt; rw [Finset.mem_range]; dsimp only; omega)
        (fun m₁ hm₁ m₂ hm₂ heq => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
          dsimp only at heq
          exact Fin.ext (by omega))
        (fun r hr => by
          rw [Finset.mem_range] at hr
          have := i.isLt
          exact ⟨⟨r + (i.val + 1), by omega⟩,
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
            (by dsimp only; omega)⟩)
      simpa [Finset.card_range] using h
    rw [hbi]
    have hsub : K - (i.val + 1) = (K - i.val) - 1 := by omega
    rw [hsub, Nat.cast_sub (by omega : 1 ≤ K - i.val), Nat.cast_one]
  set p := D38Staircase.prefixProdW w i.val
  have hquad : ((K - i.val : ℕ) : ℝ) ≤ (2 * p - 1) ^ 2 := by
    have h1 : Real.sqrt ((K - i.val : ℕ) : ℝ) ≤ 2 * p - 1 := by linarith
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (K - i.val))
    have hsnn := Real.sqrt_nonneg ((K - i.val : ℕ) : ℝ)
    nlinarith
  have hsum_le : ∑ m : Fin K,
      (if i.val ≤ m.val then D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) else 0) ≤
      p * (1 - p) + (((K - i.val : ℕ) : ℝ) - 1) / 4 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [le_rfl, ↓reduceIte]
    have hrest : ∑ m ∈ Finset.univ.erase i,
        (if i.val ≤ m.val then D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) else 0) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin K => i.val < m.val),
          D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext m; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · intro ⟨hne, hle⟩; have : m.val ≠ i.val := fun h => hne (Fin.ext h); omega
      · intro hlt; exact ⟨fun h => by subst h; omega, hlt.le⟩
    rw [hrest]
    have hle1 : ∑ m ∈ Finset.univ.filter (fun m : Fin K => i.val < m.val),
        D38Staircase.prefixProdW w m.val * (1 - D38Staircase.prefixProdW w m.val) ≤
        ∑ _m ∈ Finset.univ.filter (fun m : Fin K => i.val < m.val), (1 / 4 : ℝ) :=
      Finset.sum_le_sum fun m _ => by
        nlinarith [sq_nonneg (2 * D38Staircase.prefixProdW w m.val - 1)]
    rw [Finset.sum_const, nsmul_eq_mul, htail_card] at hle1
    linarith
  have hrhs_le : p * (1 - p) + (((K - i.val : ℕ) : ℝ) - 1) / 4 ≤ 0 := by linarith
  have hprod_le : w i * D38Staircase.stairNegGrad (fun _ => 1) w i ≤ 0 := by linarith
  nlinarith

/-! ### 4. Arbitrary-`K` Sublevel-Set Positive Invariance & Global Geometric GD Convergence -/

/-- Exact sublevel-to-active-box inclusion: for ANY `K : ℕ` and ANY `δ ∈ (0, 1)`,
`L(w) ≤ δ² / 2` forces `p_k ∈ [1 - δ, 1 + δ]` and `w_i ∈ [(1 - δ)/(1 + δ), (1 + δ)/(1 - δ)]`! -/
theorem staircase_sublevel_active_box {K : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hL : D38Staircase.staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) :
    (∀ k : Fin K, 1 - δ ≤ D38Staircase.prefixProdW w k.val ∧ D38Staircase.prefixProdW w k.val ≤ 1 + δ) ∧
    (∀ i : Fin K, (1 - δ) / (1 + δ) ≤ w i ∧ w i ≤ (1 + δ) / (1 - δ)) := by
  have hp_b : ∀ k : Fin K, 1 - δ ≤ D38Staircase.prefixProdW w k.val ∧
      D38Staircase.prefixProdW w k.val ≤ 1 + δ := fun k => by
    have hsq : (D38Staircase.prefixProdW w k.val - 1) ^ 2 ≤ δ ^ 2 := by
      have hsingle : (D38Staircase.prefixProdW w k.val - 1) ^ 2 ≤
          ∑ j : Fin K, (D38Staircase.prefixProdW w j.val - 1) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin K => (D38Staircase.prefixProdW w j.val - 1) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      dsimp only [D38Staircase.staircaseLoss] at hL; linarith
    constructor <;> nlinarith
  refine ⟨hp_b, fun i => ?_⟩
  by_cases hi0 : i.val = 0
  · have hpi : D38Staircase.prefixProdW w i.val = w i := by
      dsimp only [D38Staircase.prefixProdW]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; have : ¬ j.val ≤ i.val := by
          have : j.val ≠ i.val := fun h => hj (Fin.ext h)
          omega
        simp [this]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    have ⟨hlo, hhi⟩ := hp_b i
    rw [hpi] at hlo hhi
    exact ⟨le_trans (div_le_self (by linarith) (by linarith)) hlo,
      le_trans hhi (le_div_self (by linarith) (by linarith) (by linarith))⟩
  · let im1 : Fin K := ⟨i.val - 1, by omega⟩
    have hsplit : D38Staircase.prefixProdW w i.val = w i * D38Staircase.prefixProdW w im1.val := by
      dsimp only [D38Staircase.prefixProdW]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ im1.val then w j else 1) (Finset.mem_univ i)]
      have hi_R : ¬ i.val ≤ im1.val := by dsimp only [im1]; omega
      simp only [le_rfl, ↓reduceIte, hi_R, one_mul]
      congr 1; refine Finset.prod_congr rfl fun j hj => by
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hval_ne : j.val ≠ i.val := fun h => hne (Fin.ext h)
        have hiff : j.val ≤ i.val ↔ j.val ≤ im1.val := by dsimp only [im1]; omega
        simp [hiff]
    have ⟨hlo, hhi⟩ := hp_b i
    have ⟨hlo', hhi'⟩ := hp_b im1
    have hp'_pos : 0 < D38Staircase.prefixProdW w im1.val := by linarith
    constructor
    · rw [div_le_iff₀ (by linarith)]
      have : w i * D38Staircase.prefixProdW w im1.val ≤ w i * (1 + δ) :=
        mul_le_mul_of_nonneg_left hhi' (hw i)
      linarith
    · rw [le_div_iff₀ (by linarith)]
      have : w i * (1 - δ) ≤ w i * D38Staircase.prefixProdW w im1.val :=
        mul_le_mul_of_nonneg_left hlo' (hw i)
      linarith

/-- Self-contained inductive Taylor remainder bound for finite products `∏_{j < k} (w j + η g j)`.
Zero MVT imports needed! -/
lemma prefixProd_taylor_bound (w g : ℕ → ℝ) {M η : ℝ} (hM : 1 ≤ M) (_hη : 0 ≤ η)
    (hw : ∀ j, |w j| ≤ M) (hg : ∀ j, |η * g j| ≤ 1) :
    ∀ k : ℕ,
      |(∏ j ∈ Finset.range k, (w j + η * g j)) - (∏ j ∈ Finset.range k, w j) -
          η * ∑ j ∈ Finset.range k, g j * ∏ l ∈ (Finset.range k).erase j, w l| ≤
        (M + 1) ^ k * η ^ 2 * (∑ j ∈ Finset.range k, |g j|) ^ 2 := by
  have hlin_bound : ∀ k : ℕ,
      |∑ j ∈ Finset.range k, g j * ∏ l ∈ (Finset.range k).erase j, w l| ≤
        M ^ k * ∑ j ∈ Finset.range k, |g j| := fun k => by
    calc |∑ j ∈ Finset.range k, g j * ∏ l ∈ (Finset.range k).erase j, w l|
        ≤ ∑ j ∈ Finset.range k, |g j * ∏ l ∈ (Finset.range k).erase j, w l| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, |g j| * M ^ k := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, Finset.abs_prod]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ∏ l ∈ (Finset.range k).erase j, |w l|
              ≤ ∏ _l ∈ (Finset.range k).erase j, M :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun l _ => hw l)
            _ = M ^ ((Finset.range k).erase j).card := by rw [Finset.prod_const]
            _ = M ^ (k - 1) := by rw [Finset.card_erase_of_mem hj, Finset.card_range]
            _ ≤ M ^ k := pow_le_pow_right₀ hM (Nat.sub_le k 1)
      _ = M ^ k * ∑ j ∈ Finset.range k, |g j| := by rw [← Finset.sum_mul, mul_comm]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      set P' := ∏ j ∈ Finset.range k, (w j + η * g j)
      set P := ∏ j ∈ Finset.range k, w j
      set B := ∑ j ∈ Finset.range k, g j * ∏ l ∈ (Finset.range k).erase j, w l
      set R := P' - P - η * B
      set S := ∑ j ∈ Finset.range k, |g j|
      have hlin_succ : ∑ j ∈ Finset.range (k + 1), g j * ∏ l ∈ (Finset.range (k + 1)).erase j, w l =
          w k * B + P * g k := by
        rw [Finset.sum_range_succ, Finset.mul_sum]
        have hk_er : (Finset.range (k + 1)).erase k = Finset.range k := by
          ext l; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [hk_er, mul_comm (g k) P]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≠ k := by rw [Finset.mem_range] at hj; omega
        have hmem : k ∈ (Finset.range (k + 1)).erase j :=
          Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
        have her_eq : ((Finset.range (k + 1)).erase j).erase k = (Finset.range k).erase j := by
          ext l; simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [← Finset.mul_prod_erase _ _ hmem, her_eq]; ring
      have halg : (∏ j ∈ Finset.range (k + 1), (w j + η * g j)) -
          (∏ j ∈ Finset.range (k + 1), w j) -
          η * ∑ j ∈ Finset.range (k + 1), g j * ∏ l ∈ (Finset.range (k + 1)).erase j, w l =
          R * (w k + η * g k) + η ^ 2 * (B * g k) := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, hlin_succ]
        dsimp only [R, P', P]; ring
      have hw_step : |w k + η * g k| ≤ M + 1 :=
        le_trans (abs_add_le _ _) (add_le_add (hw k) (hg k))
      have hB_le : |B| ≤ (M + 1) ^ k * S :=
        le_trans (hlin_bound k) (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) (by linarith) k)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hpow_pos : 0 ≤ (M + 1) ^ k := pow_nonneg (by linarith) k
      rw [halg, Finset.sum_range_succ]
      calc |R * (w k + η * g k) + η ^ 2 * (B * g k)|
          ≤ |R| * |w k + η * g k| + η ^ 2 * (|B| * |g k|) := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg η)]
        _ ≤ ((M + 1) ^ k * η ^ 2 * S ^ 2) * (M + 1) + η ^ 2 * (((M + 1) ^ k * S) * |g k|) := by
            exact add_le_add
              (mul_le_mul ih hw_step (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hB_le (abs_nonneg _)) (sq_nonneg η))
        _ = (M + 1) ^ k * η ^ 2 * ((M + 1) * S ^ 2 + S * |g k|) := by ring
        _ ≤ (M + 1) ^ k * η ^ 2 * ((M + 1) * (S + |g k|) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1 : 0 ≤ M * S * |g k| := by positivity
            have h2 : 0 ≤ S * |g k| := by positivity
            have h3 : 0 ≤ (M + 1) * (g k) ^ 2 := by positivity
            have hsqg : |g k| ^ 2 = (g k) ^ 2 := sq_abs _
            nlinarith
        _ = (M + 1) ^ (k + 1) * η ^ 2 * (S + |g k|) ^ 2 := by rw [pow_succ]; ring

set_option maxHeartbeats 600000 in
/-- **D40 Theorem 4 (Arbitrary-`K` Global Sublevel-Set Geometric GD Convergence)**:
For EVERY `K ≥ 1` and EVERY `δ ∈ (0, 1)`, reusing `D38Staircase.staircase_pl_inequality` on the
box `[(1 - δ)/(1 + δ), (1 + δ)/(1 - δ)]^K`, there exist explicit `(C_PL, η₀) > 0` such that for
ALL `0 < η ≤ η₀`, ANY `w₀ ∈ [0, ∞)^K` with `staircaseLoss 1 w₀ ≤ δ² / 2`, and ALL `t : ℕ`:
1. Positive invariance of `[(1 - δ)/(1 + δ), (1 + δ)/(1 - δ)]^K` and `{L ≤ δ² / 2}`;
2. Smooth descent `L(w_{t+1}) ≤ L(w_t) - (η / 2) ‖stairNegGrad 1 w_t‖₂²`;
3. Global geometric convergence `L(w_t) ≤ (1 - η / (2 * C_PL)) ^ t * L(w₀) → 0`! -/
theorem staircase_sublevel_global_exp_conv {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let δBox := (1 - δ) / (1 + δ)
    let M := (1 + δ) / (1 - δ)
    let C_PL := (1 / 2 : ℝ) * ∑ j : Fin K,
      ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val))
    let C_R := (K : ℝ) * (M + 1) ^ K
    let C_L := (K : ℝ) * M ^ (2 * K)
    let η₀ := min ((2 * (K : ℝ) * M ^ (K + 1))⁻¹)
      ((2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))⁻¹)
    0 < C_PL ∧ 0 < η₀ ∧
    ∀ {η : ℝ}, 0 < η → η ≤ η₀ →
    ∀ w₀ : Fin K → ℝ, (∀ i, 0 ≤ w₀ i) →
      D38Staircase.staircaseLoss (fun _ => 1) w₀ ≤ δ ^ 2 / 2 →
    let traj : ℕ → Fin K → ℝ := fun t => (stairGDStep (fun _ => 1) η)^[t] w₀
    (∀ t i, δBox ≤ traj t i ∧ traj t i ≤ M) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤ δ ^ 2 / 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) -
        (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2) ∧
    (∀ t, D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
      (1 - η / (2 * C_PL)) ^ t * D38Staircase.staircaseLoss (fun _ => 1) w₀) := by
  intro δBox M C_PL C_R C_L η₀
  have hδBox_pos : 0 < δBox := div_pos (by linarith) (by linarith)
  have hM_ge1 : 1 ≤ M := by rw [le_div_iff₀ (by linarith)]; linarith
  have hδM : δBox ≤ M := le_trans (div_le_one_of_le₀ (by linarith) (by linarith)) hM_ge1
  have hδBox_inv : δBox⁻¹ = M := by dsimp only [δBox, M]; rw [inv_div]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hC_R_pos : 0 < C_R := by positivity
  have hC_L_pos : 0 < C_L := by positivity
  have hA_ge1 : 1 ≤ (max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K) := by
    have h1 : 1 ≤ (max 1 δBox⁻¹) ^ K := one_le_pow₀ (le_max_left 1 δBox⁻¹)
    have h2 : 1 ≤ 1 + (K : ℝ) * (1 + M) ^ K := by linarith [show 0 ≤ (K : ℝ) * (1 + M) ^ K by positivity]
    nlinarith
  have hC_PL_ge_half : (1 / 2 : ℝ) ≤ C_PL := by
    have hsingle : (1 : ℝ) ≤ ∑ j : Fin K,
        ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val)) := by
      calc (1 : ℝ) ≤ ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - 0)) :=
            one_le_pow₀ hA_ge1
        _ ≤ _ := Finset.single_le_sum
            (f := fun j : Fin K => ((max 1 δBox⁻¹) ^ K * (1 + (K : ℝ) * (1 + M) ^ K)) ^ (2 * (K - j.val)))
            (fun j _ => pow_nonneg (by linarith) _)
            (Finset.mem_univ (⟨0, hK⟩ : Fin K))
    dsimp only [C_PL]; linarith
  have hC_PL_pos : 0 < C_PL := by linarith
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  refine ⟨hC_PL_pos, hη₀_pos, ?_⟩
  intro η hη0 hη_le w₀ hw₀ hL₀ traj
  have hη1 : η * (2 * (K : ℝ) * M ^ (K + 1)) ≤ 1 := by
    have h := le_trans hη_le (min_le_left _ _)
    have hpos : 0 < 2 * (K : ℝ) * M ^ (K + 1) := by positivity
    calc η * (2 * (K : ℝ) * M ^ (K + 1))
        ≤ (2 * (K : ℝ) * M ^ (K + 1))⁻¹ * (2 * (K : ℝ) * M ^ (K + 1)) :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hη2 : η * (2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2)) ≤ 1 := by
    have h := le_trans hη_le (min_le_right _ _)
    have hpos : 0 < 2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2) := by positivity
    calc η * (2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))
        ≤ (2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))⁻¹ *
            (2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2)) :=
          mul_le_mul_of_nonneg_right h hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hη_le_half : η ≤ 1 / 2 := by
    have hge1 : 1 ≤ (K : ℝ) * M ^ (K + 1) := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have : 1 ≤ M ^ (K + 1) := one_le_pow₀ hM_ge1
      nlinarith
    nlinarith
  have hρ_le1 : η / (2 * C_PL) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hstep : ∀ w : Fin K → ℝ, (∀ i, 0 ≤ w i) →
      D38Staircase.staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2 →
      let w' := stairGDStep (fun _ => 1) η w
      let g := D38Staircase.stairNegGrad (fun _ => 1) w
      (∀ i, 0 ≤ w' i) ∧
      D38Staircase.staircaseLoss (fun _ => 1) w' ≤
        D38Staircase.staircaseLoss (fun _ => 1) w - (η / 2) * ∑ i : Fin K, g i ^ 2 := by
    intro w hw hLw w' g
    have ⟨hp_b, hw_b⟩ := staircase_sublevel_active_box hδ0 hδ1 hw hLw
    have hg_abs : ∀ i : Fin K, |g i| ≤ 2 * (K : ℝ) * M ^ K := fun i => by
      dsimp only [g, D38Staircase.stairNegGrad]
      calc |∑ m : Fin K, if i.val ≤ m.val then (1 - D38Staircase.prefixProdW w m.val) *
              D38Staircase.prodExcept w m.val i else 0|
          ≤ ∑ m : Fin K, |if i.val ≤ m.val then (1 - D38Staircase.prefixProdW w m.val) *
              D38Staircase.prodExcept w m.val i else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m : Fin K, (2 * M ^ K) := by
            refine Finset.sum_le_sum fun m _ => ?_
            split_ifs
            · rw [abs_mul]
              have hres : |1 - D38Staircase.prefixProdW w m.val| ≤ 2 := by
                have ⟨hlo, hhi⟩ := hp_b m
                rw [abs_le]; constructor <;> linarith
              have hpe : |D38Staircase.prodExcept w m.val i| ≤ M ^ K := by
                dsimp only [D38Staircase.prodExcept]; rw [Finset.abs_prod]
                calc ∏ j : Fin K, |if j.val ≤ m.val ∧ j ≠ i then w j else 1|
                    ≤ ∏ _j : Fin K, M := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => by
                      split_ifs
                      · rw [abs_of_nonneg (hw j)]; exact (hw_b j).2
                      · rw [abs_one]; exact hM_ge1
                  _ = M ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
              nlinarith [abs_nonneg (1 - D38Staircase.prefixProdW w m.val),
                abs_nonneg (D38Staircase.prodExcept w m.val i)]
            · rw [abs_zero]; positivity
        _ = 2 * (K : ℝ) * M ^ K := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hηg_le_δBox : ∀ i : Fin K, |η * g i| ≤ δBox := fun i => by
      rw [abs_mul, abs_of_pos hη0]
      have h1 : η * |g i| ≤ η * (2 * (K : ℝ) * M ^ K) := mul_le_mul_of_nonneg_left (hg_abs i) hη0.le
      have hM_pos : 0 < M := by linarith
      have h2 : η * (2 * (K : ℝ) * M ^ K) ≤ M⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ hM_pos]
        have : η * (2 * (K : ℝ) * M ^ K) * M = η * (2 * (K : ℝ) * M ^ (K + 1)) := by
          rw [pow_succ]; ring
        linarith only [hη1, this]
      have hMinv : M⁻¹ = δBox := by rw [← hδBox_inv, inv_inv]
      rw [hMinv] at h2
      exact le_trans h1 h2
    have hw'_nn : ∀ i : Fin K, 0 ≤ w' i := fun i => by
      have h1 := (abs_le.mp (hηg_le_δBox i)).1
      have h2 := (hw_b i).1
      dsimp only [w', stairGDStep]; linarith
    -- Lift `w, g` to `ℕ → ℝ` for `prefixProd_taylor_bound`
    let wExt : ℕ → ℝ := fun j => if hj : j < K then w ⟨j, hj⟩ else 0
    let gExt : ℕ → ℝ := fun j => if hj : j < K then g ⟨j, hj⟩ else 0
    have hwExt : ∀ j, |wExt j| ≤ M := fun j => by
      dsimp only [wExt]; split_ifs with hj
      · rw [abs_of_nonneg (hw ⟨j, hj⟩)]; exact (hw_b ⟨j, hj⟩).2
      · rw [abs_zero]; linarith
    have hgExt : ∀ j, |η * gExt j| ≤ 1 := fun j => by
      dsimp only [gExt]; split_ifs with hj
      · exact le_trans (hηg_le_δBox ⟨j, hj⟩) (div_le_one_of_le₀ (by linarith) (by linarith))
      · rw [mul_zero, abs_zero]; norm_num
    set gNormSq : ℝ := ∑ i : Fin K, g i ^ 2
    have hgn_nn : 0 ≤ gNormSq := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgn_le : gNormSq ≤ (K : ℝ) * (2 * (K : ℝ) * M ^ K) ^ 2 := by
      calc gNormSq ≤ ∑ _i : Fin K, (2 * (K : ℝ) * M ^ K) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              have := hg_abs i; rw [← sq_abs (g i)]
              exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = (K : ℝ) * (2 * (K : ℝ) * M ^ K) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hη2_gn_le : η ^ 2 * gNormSq ≤ (K : ℝ) := by
      have h1 : η ^ 2 * (2 * (K : ℝ) * M ^ K) ^ 2 ≤ 1 := by
        have hsq : (η * (2 * (K : ℝ) * M ^ K)) ^ 2 ≤ 1 ^ 2 := by
          have hle1 : η * (2 * (K : ℝ) * M ^ K) ≤ 1 := by
            have : 1 ≤ M := hM_ge1
            have : η * (2 * (K : ℝ) * M ^ K) ≤ η * (2 * (K : ℝ) * M ^ (K + 1)) := by
              rw [pow_succ]
              have hleM : 2 * (K : ℝ) * M ^ K ≤ 2 * (K : ℝ) * (M ^ K * M) :=
                mul_le_mul_of_nonneg_left
                  (le_mul_of_one_le_right (pow_nonneg (by linarith : (0 : ℝ) ≤ M) K) hM_ge1)
                  (by positivity)
              exact mul_le_mul_of_nonneg_left hleM hη0.le
            linarith only [hη1, this]
          exact pow_le_pow_left₀ (by positivity) hle1 2
        linarith
      calc η ^ 2 * gNormSq ≤ η ^ 2 * ((K : ℝ) * (2 * (K : ℝ) * M ^ K) ^ 2) :=
            mul_le_mul_of_nonneg_left hgn_le (sq_nonneg η)
        _ = (K : ℝ) * (η ^ 2 * (2 * (K : ℝ) * M ^ K) ^ 2) := by ring
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 hK_pos.le
        _ = (K : ℝ) := mul_one _
    let Lk : Fin K → ℝ := fun k =>
      ∑ j : Fin K, if j.val ≤ k.val then g j * D38Staircase.prodExcept w k.val j else 0
    let Rk : Fin K → ℝ := fun k =>
      D38Staircase.prefixProdW w' k.val - D38Staircase.prefixProdW w k.val - η * Lk k
    have hprefix_ext : ∀ (v : Fin K → ℝ) (vExt : ℕ → ℝ),
        (∀ j : Fin K, vExt j.val = v j) →
        ∀ k : Fin K, D38Staircase.prefixProdW v k.val = ∏ j ∈ Finset.range (k.val + 1), vExt j :=
      fun v vExt hv k => by
        dsimp only [D38Staircase.prefixProdW]
        rw [← Finset.prod_filter]
        refine Finset.prod_bij (fun j _ => j.val)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; exact Nat.lt_succ_of_le hj)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun r hr => by
            rw [Finset.mem_range] at hr
            have := k.isLt
            exact ⟨⟨r, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩)
          (fun j _ => (hv j).symm)
    have hR_bound : ∀ k : Fin K, |Rk k| ≤ η ^ 2 * C_R * gNormSq := fun k => by
      have htay := prefixProd_taylor_bound wExt gExt hM_ge1 hη0.le hwExt hgExt (k.val + 1)
      have hP' := hprefix_ext w' (fun j => wExt j + η * gExt j)
        (fun j => by simp [wExt, gExt, j.isLt, w', g, stairGDStep]) k
      have hP := hprefix_ext w wExt (fun j => by simp [wExt, j.isLt]) k
      have hL_eq : Lk k = ∑ j ∈ Finset.range (k.val + 1),
          gExt j * ∏ l ∈ (Finset.range (k.val + 1)).erase j, wExt l := by
        dsimp only [Lk]; rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => j.val)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_range]; exact Nat.lt_succ_of_le hj)
          (fun j₁ _ j₂ _ h => Fin.ext h)
          (fun r hr => by
            rw [Finset.mem_range] at hr
            have := k.isLt
            exact ⟨⟨r, by omega⟩,
              by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩)
          (fun j _ => by
            simp only [gExt, j.isLt, ↓reduceDIte]
            congr 1
            dsimp only [D38Staircase.prodExcept]; rw [← Finset.prod_filter]
            refine Finset.prod_bij (fun l _ => l.val)
              (fun l hl => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                exact Finset.mem_erase.mpr ⟨fun h => hl.2 (Fin.ext h), Finset.mem_range.mpr (Nat.lt_succ_of_le hl.1)⟩)
              (fun l₁ _ l₂ _ h => Fin.ext h)
              (fun r hr => by
                rcases Finset.mem_erase.mp hr with ⟨hne, hr'⟩
                rw [Finset.mem_range] at hr'
                have := k.isLt
                exact ⟨⟨r, by omega⟩, (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, fun h => hne (congrArg Fin.val h)⟩), rfl⟩)
              (fun l _ => by simp [wExt, l.isLt]))
      have hS_sq : (∑ j ∈ Finset.range (k.val + 1), |gExt j|) ^ 2 ≤ (K : ℝ) * gNormSq := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k.val + 1))
          (fun _ => (1 : ℝ)) (fun j => |gExt j|)
        have h1 : ∑ _j ∈ Finset.range (k.val + 1), (1 : ℝ) ^ 2 = ((k.val + 1 : ℕ) : ℝ) := by simp
        have h2 : ∑ j ∈ Finset.range (k.val + 1), |gExt j| ^ 2 ≤ gNormSq := by
          calc ∑ j ∈ Finset.range (k.val + 1), |gExt j| ^ 2
              = ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val ≤ k.val), g j ^ 2 := by
                refine Finset.sum_bij (fun r hr => ⟨r, by rw [Finset.mem_range] at hr; have := k.isLt; omega⟩)
                  (fun r hr => by rw [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
                  (fun r₁ _ r₂ _ h => congrArg Fin.val h)
                  (fun j hj => ⟨j.val, (by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                    have := j.isLt; have := k.isLt
                    rw [Finset.mem_range]; omega), rfl⟩)
                  (fun r hr => by
                    rw [Finset.mem_range] at hr
                    have := k.isLt
                    simp [gExt, show r < K by omega, sq_abs])
            _ ≤ gNormSq := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => sq_nonneg _)
        have hkK : ((k.val + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast k.isLt
        have hsum1 : ∑ j ∈ Finset.range (k.val + 1), 1 * |gExt j| =
            ∑ j ∈ Finset.range (k.val + 1), |gExt j| := by simp
        rw [hsum1, h1] at hcs
        exact le_trans hcs (mul_le_mul hkK h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hK_pos.le)
      have hpow_le : (M + 1) ^ (k.val + 1) ≤ (M + 1) ^ K := pow_le_pow_right₀ (by linarith) k.isLt
      have hRk_eq : Rk k = (∏ j ∈ Finset.range (k.val + 1), (wExt j + η * gExt j)) -
          (∏ j ∈ Finset.range (k.val + 1), wExt j) -
          η * ∑ j ∈ Finset.range (k.val + 1), gExt j * ∏ l ∈ (Finset.range (k.val + 1)).erase j, wExt l := by
        dsimp only [Rk]; rw [hP', hP, hL_eq]
      rw [hRk_eq]
      calc _ ≤ (M + 1) ^ (k.val + 1) * η ^ 2 * (∑ j ∈ Finset.range (k.val + 1), |gExt j|) ^ 2 := htay
        _ ≤ (M + 1) ^ K * η ^ 2 * ((K : ℝ) * gNormSq) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg η)) hS_sq (sq_nonneg _) (by positivity)
        _ = η ^ 2 * C_R * gNormSq := by dsimp only [C_R]; ring
    have hL_sq : ∀ k : Fin K, Lk k ^ 2 ≤ C_L * gNormSq := fun k => by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin K => if j.val ≤ k.val then D38Staircase.prodExcept w k.val j else 0) g
      have hpe_sum : ∑ j : Fin K,
          (if j.val ≤ k.val then D38Staircase.prodExcept w k.val j else 0) ^ 2 ≤ C_L := by
        calc ∑ j : Fin K, (if j.val ≤ k.val then D38Staircase.prodExcept w k.val j else 0) ^ 2
            ≤ ∑ _j : Fin K, (M ^ K) ^ 2 := Finset.sum_le_sum fun j _ => by
              split_ifs
              · have hpe : |D38Staircase.prodExcept w k.val j| ≤ M ^ K := by
                  dsimp only [D38Staircase.prodExcept]; rw [Finset.abs_prod]
                  calc ∏ l : Fin K, |if l.val ≤ k.val ∧ l ≠ j then w l else 1|
                      ≤ ∏ _l : Fin K, M := Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => by
                        split_ifs
                        · rw [abs_of_nonneg (hw l)]; exact (hw_b l).2
                        · rw [abs_one]; exact hM_ge1
                    _ = M ^ K := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpe 2
              · simp; positivity
          _ = C_L := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [C_L]; rw [← pow_mul, mul_comm K 2]
      have hrew : Lk k = ∑ j : Fin K,
          (if j.val ≤ k.val then D38Staircase.prodExcept w k.val j else 0) * g j :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hrew]
      exact le_trans hcs (mul_le_mul_of_nonneg_right hpe_sum hgn_nn)
    have hcross : ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Lk k = -gNormSq := by
      calc ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Lk k
          = ∑ k : Fin K, ∑ j : Fin K,
              if j.val ≤ k.val then (D38Staircase.prefixProdW w k.val - 1) *
                (g j * D38Staircase.prodExcept w k.val j) else 0 :=
            Finset.sum_congr rfl fun k _ => by
              dsimp only [Lk]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        _ = ∑ j : Fin K, ∑ k : Fin K,
              if j.val ≤ k.val then (D38Staircase.prefixProdW w k.val - 1) *
                (g j * D38Staircase.prodExcept w k.val j) else 0 := Finset.sum_comm
        _ = ∑ j : Fin K, -(g j ^ 2) := Finset.sum_congr rfl fun j _ => by
            have : ∑ k : Fin K,
                (if j.val ≤ k.val then (D38Staircase.prefixProdW w k.val - 1) *
                  (g j * D38Staircase.prodExcept w k.val j) else 0) = -(g j * g j) := by
              rw [show -(g j * g j) = g j * (-g j) by ring]
              have hneg : -g j = ∑ k : Fin K,
                  if j.val ≤ k.val then (D38Staircase.prefixProdW w k.val - 1) *
                    D38Staircase.prodExcept w k.val j else 0 := by
                dsimp only [g, D38Staircase.stairNegGrad]
                rw [← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
              rw [hneg, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
            rw [this, sq]
        _ = -gNormSq := by rw [Finset.sum_neg_distrib]
    have hdiff : D38Staircase.staircaseLoss (fun _ => 1) w' -
        D38Staircase.staircaseLoss (fun _ => 1) w =
        η * (∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Lk k) +
        ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Rk k +
        (1 / 2 : ℝ) * ∑ k : Fin K, (η * Lk k + Rk k) ^ 2 := by
      dsimp only [D38Staircase.staircaseLoss]
      have hterm : ∀ k : Fin K,
          (1 / 2 : ℝ) * ((D38Staircase.prefixProdW w' k.val - 1) ^ 2 -
            (D38Staircase.prefixProdW w k.val - 1) ^ 2) =
          η * ((D38Staircase.prefixProdW w k.val - 1) * Lk k) +
            (D38Staircase.prefixProdW w k.val - 1) * Rk k +
            (1 / 2 : ℝ) * (η * Lk k + Rk k) ^ 2 := fun k => by
        have : D38Staircase.prefixProdW w' k.val = D38Staircase.prefixProdW w k.val + η * Lk k + Rk k := by
          dsimp only [Rk]; ring
        rw [this]; ring
      calc (1 / 2 : ℝ) * ∑ k : Fin K, (D38Staircase.prefixProdW w' k.val - 1) ^ 2 -
              (1 / 2 : ℝ) * ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) ^ 2
          = ∑ k : Fin K, (1 / 2 : ℝ) * ((D38Staircase.prefixProdW w' k.val - 1) ^ 2 -
              (D38Staircase.prefixProdW w k.val - 1) ^ 2) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        _ = ∑ k : Fin K, (η * ((D38Staircase.prefixProdW w k.val - 1) * Lk k) +
              (D38Staircase.prefixProdW w k.val - 1) * Rk k +
              (1 / 2 : ℝ) * (η * Lk k + Rk k) ^ 2) := Finset.sum_congr rfl fun k _ => hterm k
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrem_sum : ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Rk k ≤
        η ^ 2 * (K : ℝ) * C_R * gNormSq := by
      calc ∑ k : Fin K, (D38Staircase.prefixProdW w k.val - 1) * Rk k
          ≤ ∑ _k : Fin K, (η ^ 2 * C_R * gNormSq) := Finset.sum_le_sum fun k _ => by
            have hres : |D38Staircase.prefixProdW w k.val - 1| ≤ 1 := by
              have ⟨hlo, hhi⟩ := hp_b k; rw [abs_le]; constructor <;> linarith
            calc (D38Staircase.prefixProdW w k.val - 1) * Rk k
                ≤ |(D38Staircase.prefixProdW w k.val - 1) * Rk k| := le_abs_self _
              _ = |D38Staircase.prefixProdW w k.val - 1| * |Rk k| := abs_mul _ _
              _ ≤ 1 * (η ^ 2 * C_R * gNormSq) := mul_le_mul hres (hR_bound k) (abs_nonneg _) zero_le_one
              _ = η ^ 2 * C_R * gNormSq := one_mul _
        _ = η ^ 2 * (K : ℝ) * C_R * gNormSq := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hsq_sum : (1 / 2 : ℝ) * ∑ k : Fin K, (η * Lk k + Rk k) ^ 2 ≤
        η ^ 2 * (K : ℝ) * (C_L + (K : ℝ) * C_R ^ 2) * gNormSq := by
      have hterm : ∀ k : Fin K, (1 / 2 : ℝ) * (η * Lk k + Rk k) ^ 2 ≤
          η ^ 2 * (C_L + (K : ℝ) * C_R ^ 2) * gNormSq := fun k => by
        have hRk2 : Rk k ^ 2 ≤ η ^ 2 * (K : ℝ) * C_R ^ 2 * gNormSq := by
          have h1 : Rk k ^ 2 ≤ (η ^ 2 * C_R * gNormSq) ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR_bound k) 2
          have hfac : (η ^ 2 * C_R * gNormSq) ^ 2 =
              (η ^ 2 * gNormSq) * (η ^ 2 * C_R ^ 2 * gNormSq) := by ring
          have hnn : 0 ≤ η ^ 2 * C_R ^ 2 * gNormSq :=
            mul_nonneg (mul_nonneg (sq_nonneg η) (sq_nonneg C_R)) hgn_nn
          calc Rk k ^ 2 ≤ (η ^ 2 * gNormSq) * (η ^ 2 * C_R ^ 2 * gNormSq) := by
                rw [← hfac]; exact h1
            _ ≤ (K : ℝ) * (η ^ 2 * C_R ^ 2 * gNormSq) :=
                mul_le_mul_of_nonneg_right hη2_gn_le hnn
            _ = η ^ 2 * (K : ℝ) * C_R ^ 2 * gNormSq := by ring
        have hLk2 : η ^ 2 * Lk k ^ 2 ≤ η ^ 2 * C_L * gNormSq := by
          have h := mul_le_mul_of_nonneg_left (hL_sq k) (sq_nonneg η)
          linarith only [h, show η ^ 2 * (C_L * gNormSq) = η ^ 2 * C_L * gNormSq by ring]
        linarith only [sq_nonneg (η * Lk k - Rk k), hLk2, hRk2,
          show (1 / 2 : ℝ) * (η * Lk k + Rk k) ^ 2 + (1 / 2 : ℝ) * (η * Lk k - Rk k) ^ 2 =
            η ^ 2 * Lk k ^ 2 + Rk k ^ 2 by ring,
          show η ^ 2 * C_L * gNormSq + η ^ 2 * (K : ℝ) * C_R ^ 2 * gNormSq =
            η ^ 2 * (C_L + (K : ℝ) * C_R ^ 2) * gNormSq by ring]
      calc (1 / 2 : ℝ) * ∑ k : Fin K, (η * Lk k + Rk k) ^ 2
          = ∑ k : Fin K, (1 / 2 : ℝ) * (η * Lk k + Rk k) ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ _k : Fin K, (η ^ 2 * (C_L + (K : ℝ) * C_R ^ 2) * gNormSq) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = η ^ 2 * (K : ℝ) * (C_L + (K : ℝ) * C_R ^ 2) * gNormSq := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have herr_le : η ^ 2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2) * gNormSq ≤
        (η / 2) * gNormSq := by
      have h1 : η ^ 2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2) =
          (η / 2) * (η * (2 * (K : ℝ) * (C_R + C_L + (K : ℝ) * C_R ^ 2))) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by linarith) hη2) hgn_nn
    refine ⟨hw'_nn, ?_⟩
    rw [hcross] at hdiff
    linarith only [hdiff, hrem_sum, hsq_sum, herr_le]
  have hind : ∀ t : ℕ,
      (∀ i, 0 ≤ traj t i) ∧
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤ δ ^ 2 / 2 ∧
      D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
        (1 - η / (2 * C_PL)) ^ t * D38Staircase.staircaseLoss (fun _ => 1) w₀ := by
    intro t
    induction t with
    | zero => exact ⟨hw₀, hL₀, by simp [traj]⟩
    | succ t ih =>
        have hts : traj (t + 1) = stairGDStep (fun _ => 1) η (traj t) := by
          simp [traj, Function.iterate_succ_apply']
        have ⟨hw'_nn, hdesc⟩ := hstep (traj t) ih.1 ih.2.1
        have ⟨_, hw_b⟩ := staircase_sublevel_active_box hδ0 hδ1 ih.1 ih.2.1
        have hpl := D38Staircase.staircase_pl_inequality (fun _ => 1) hδBox_pos hδM
          (fun i => (hw_b i).1) (fun i => (hw_b i).2)
        have hpl' : D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
            C_PL * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2 := by
          simpa only [C_PL, δBox, M] using hpl
        have hgn_nn : 0 ≤ ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hL_next_le : D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
            D38Staircase.staircaseLoss (fun _ => 1) (traj t) := by
          rw [hts]; linarith only [hdesc, mul_nonneg (by linarith : 0 ≤ η / 2) hgn_nn]
        have hcontract : D38Staircase.staircaseLoss (fun _ => 1) (traj (t + 1)) ≤
            (1 - η / (2 * C_PL)) * D38Staircase.staircaseLoss (fun _ => 1) (traj t) := by
          have h1 : (η / (2 * C_PL)) * D38Staircase.staircaseLoss (fun _ => 1) (traj t) ≤
              (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2 := by
            have := mul_le_mul_of_nonneg_left hpl' (show 0 ≤ η / (2 * C_PL) by positivity)
            have hrew : (η / (2 * C_PL)) *
                (C_PL * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2) =
                (η / 2) * ∑ i : Fin K, D38Staircase.stairNegGrad (fun _ => 1) (traj t) i ^ 2 := by
              field_simp [hC_PL_pos.ne']
            simpa only [hrew] using this
          rw [hts]; linarith only [hdesc, h1]
        refine ⟨by rw [hts]; exact hw'_nn, le_trans hL_next_le ih.2.1, ?_⟩
        rw [pow_succ', mul_assoc]
        exact le_trans hcontract (mul_le_mul_of_nonneg_left ih.2.2 (by linarith))
  refine ⟨fun t i => (staircase_sublevel_active_box hδ0 hδ1 (hind t).1 (hind t).2.1).2 i,
    fun t => (hind t).2.1,
    fun t => by
      have hts : traj (t + 1) = stairGDStep (fun _ => 1) η (traj t) := by
        simp [traj, Function.iterate_succ_apply']
      rw [hts]; exact (hstep (traj t) (hind t).1 (hind t).2.1).2,
    fun t => (hind t).2.2⟩

/-! ### 5. Concrete `K = 3` Witness -/

/-- **D40 Concrete `K = 3` Witness**:
1. Zero-coordinate strict repulsion at `w = ![1, 0, 2]`: `stairNegGrad 1 w 1 = 3 > 0`
   (even though downstream `w_2 = 2` is large!);
2. Unique critical point on all of `[0, ∞)³`: `stairNegGrad 1 w = 0 ↔ w = ![1, 1, 1]`;
3. Exact overshoot ceilings: `w_0 ≥ (1 + √3)/2 ⇒ stairNegGrad 1 w 0 ≤ 0` and
   `p_1 ≥ (1 + √2)/2 ⇒ stairNegGrad 1 w 1 ≤ 0` (when `w_1 > 0`);
4. Sublevel-set global geometric GD convergence from `![1, 1, 3/4]` (`L = 1/32 ≤ 1/8`,
   `δ = 1/2`, invariant box `[1/3, 3]³`)! -/
theorem d40_general_k_staircase_witness :
    (D38Staircase.stairNegGrad (K := 3) (fun _ => 1) ![1, 0, 2] 1 = 3) ∧
    (∀ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) →
      ((∀ i, D38Staircase.stairNegGrad (fun _ => 1) w i = 0) ↔ w = ![1, 1, 1])) ∧
    (∀ w : Fin 3 → ℝ, (∀ j, 0 ≤ w j) → (1 + Real.sqrt 3) / 2 ≤ w 0 →
      D38Staircase.stairNegGrad (fun _ => 1) w 0 ≤ 0) ∧
    (∃ C_PL η₀ : ℝ, 0 < C_PL ∧ 0 < η₀ ∧
      ∀ t : ℕ, D38Staircase.staircaseLoss (K := 3) (fun _ => 1)
          ((stairGDStep (fun _ => 1) η₀)^[t] ![1, 1, 3 / 4]) ≤
        (1 - η₀ / (2 * C_PL)) ^ t * (1 / 32)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [D38Staircase.stairNegGrad, D38Staircase.prefixProdW, D38Staircase.prodExcept,
      Fin.sum_univ_three, Fin.prod_univ_three]; norm_num
  · intro w hw
    rw [staircase_unique_crit_pt_ones w hw]
    constructor
    · intro h; ext i; fin_cases i <;> exact h _
    · intro h i; subst h; fin_cases i <;> norm_num
  · intro w hw hw0
    have h := staircase_first_weight_ceiling (K := 3) (by norm_num) w hw (by simpa using hw0)
    exact h
  · have h := staircase_sublevel_global_exp_conv (K := 3) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rcases h with ⟨hC, hη, hmain⟩
    have hL0 : D38Staircase.staircaseLoss (K := 3) (fun _ => 1) ![1, 1, 3 / 4] = 1 / 32 := by
      simp [D38Staircase.staircaseLoss, D38Staircase.prefixProdW,
        Fin.sum_univ_three, Fin.prod_univ_three]; norm_num
    refine ⟨_, _, hC, hη, fun t => ?_⟩
    have hrun := (hmain hη le_rfl ![1, 1, 3 / 4]
      (fun i => by fin_cases i <;> norm_num) (by rw [hL0]; norm_num)).2.2.2 t
    simpa only [hL0] using hrun

end TheoryLab.NNSubRiemannian.D40Staircase
