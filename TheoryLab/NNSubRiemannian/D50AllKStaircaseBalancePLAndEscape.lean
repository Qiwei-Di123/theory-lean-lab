import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.D41K3StaircaseFromZero

/-!
# D50 (`D-1` | `D38 × D40 × D41`):
# Universal `K`-Independent Staircase Balance-PL Inequality,
# All-`K` Front-Advancement & `O(K)`-Time Global Exponential Gradient-Flow Convergence,
# and Exact All-`K` Integral Balance Causal Ordering (`∀ K ≥ 1`)

Advances `FRAMEWORK.md` **`D-1`** beyond `D41`'s `K = 3` analysis by extracting the universal,
**`K`-independent** consequences of `D41.staircase_adj_balance_diff`:

1. **Universal `K`-Independent Balance-PL Inequality (`∀ K : ℕ`)**:
   - `staircase_balance_pl_all_K`: For ALL `K : ℕ`, ALL targets `α`, ALL `w` with `∀ i, |w i| ≤ B`:
     `∑_m (α_m - p_m(w))² p_m(w)² ≤ 4 B² ‖∇L_α(w)‖₂²` (zero `K`-dependence!).
   - `staircase_K_indep_pl_of_floor`: Whenever `∀ m, c ≤ |p_m(w)|` (`c > 0`),
     **`L_α(w) ≤ (2 B² / c²) ‖∇L_α(w)‖₂²`** — exact `K`-independent `μ`-PL (`μ = c² / (2 B²)`)!

2. **All-`K` Front-Advancement Velocity & `O(K)`-Time Global Exponential GF Convergence**:
   - `staircase_prefix_front_lower`: Whenever `∀ i, 0 ≤ w i`, `∀ m < r, c ≤ p_m`, and `∀ m ≥ r, p_m ≤ 1`
     with `p_r < c` (`0 < c < 1`), the active front coordinate obeys **`g_r(w) ≥ c (1 - c)`**
     and **`‖∇L_1(w)‖₂² ≥ c² (1 - c)²`** (`1/4` velocity and `1/16` energy at `c = 1/2`, ∀ `K`!).
   - `staircase_all_K_gf_global_exp_conv`: For ALL `K ≥ 1`, ALL `B ≥ 1`, and ANY `C¹` gradient-flow
     trajectory `w : ℝ → Fin K → ℝ` with `∀ t ≥ 0, ∀ i, 0 ≤ w t i ≤ B` and the weak front-tail
     condition (`∀ t ≥ 0, ∀ r, p_r < 1/2 → ∀ m ≥ r, p_m ≤ 1`):
     * Captures `{L ≤ 1/8}` in exact linear time **`T ≤ 32 B² K`** (from `w(0) = 0`, or `64 B² L(0)`);
     * Once `L ≤ 1/8`, automatically locks `∀ m, 1/2 ≤ p_m ≤ 3/2` forever (zero tail condition needed!);
     * Global **`K`-independent** exponential decay `L(t) ≤ e^{-(t - T) / (8 B²)} * (1/8) → 0`;
     * Exact coordinatewise convergence **`∀ i : Fin K, w(t)_i → 1`**!

3. **Exact All-`K` Integral Balance Causal Ordering & Sublevel `D40` Bridge**:
   - `staircase_all_K_gf_balance_ordering`: For ALL `K ≥ 1` and ANY `C¹` GF trajectory from `w 0 = 0`,
     while `0 ≤ p_i(τ) ≤ 1` on `[0, t]`, proves **`w(t)_{i+1}² ≤ w(t)_i²`** (exact causal ordering
     `0 ≤ w_{K-1} ≤ ... ≤ w_1 ≤ w_0`!) AND global prefix ceiling `∀ t ≥ 0, ∀ m, |p_m(w t)| ≤ 1 + √K`.
   - `staircase_all_K_sublevel_d40_bridge`: Explicit bridge `L(w) ≤ δ²/2 ⇒ ∀ m, 1 - δ ≤ p_m ≤ 1 + δ`,
     pairing `D50`'s `O(K)` capture with `D40.staircase_sublevel_global_exp_conv`.

4. **Concrete Witness (`d50_all_k_staircase_witness`)**:
   - Identical `K`-independent `μ = 25/288` PL constant across `K = 4, 8, 20` at `B = 6/5, c = 1/2`;
   - Concrete `K = 4` active-front velocity witness `w = ![1, 1, 0, 0] ⇒ g_2 ≥ 1/4, ‖∇L_1‖₂² ≥ 1/16`;
   - Concrete `K = 4` sublevel `L ≤ 1/8` ⇒ `∀ m, 1/2 ≤ p_m ≤ 3/2`.
-/

open scoped BigOperators
open Filter Topology
open TheoryLab.NNSubRiemannian
open TheoryLab.NNSubRiemannian.D38Staircase
open TheoryLab.NNSubRiemannian.D41K3Staircase

namespace TheoryLab.NNSubRiemannian.D50AllKStaircase

/-! ### 1. Universal `K`-Independent Balance-PL Inequality (`∀ K : ℕ`) -/

/-- Exact weighted sum-of-squares bound directly from `D41.staircase_adj_balance_diff`:
`∑_m (α_m - p_m)² p_m² ≤ 4 B² ∑_i g_i²` for ALL `K : ℕ`, ALL `α`, ALL `w` with `|w i| ≤ B`. -/
theorem staircase_balance_pl_all_K {K : ℕ} (α w : Fin K → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ i : Fin K, |w i| ≤ B) :
    ∑ m : Fin K, (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 ≤
      4 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
  have hterm : ∀ m : Fin K,
      (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 ≤
      2 * B ^ 2 * stairNegGrad α w m ^ 2 +
      (if h : m.val + 1 < K then 2 * B ^ 2 * stairNegGrad α w ⟨m.val + 1, h⟩ ^ 2 else 0) :=
    fun m => by
      have hm_sq : w m ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp (hw m)]
      by_cases hnext : m.val + 1 < K
      · simp only [hnext, ↓reduceDIte]
        have hdiff := staircase_adj_balance_diff α w m hnext
        dsimp only at hdiff
        set m1 : Fin K := ⟨m.val + 1, hnext⟩
        have hm1_sq : w m1 ^ 2 ≤ B ^ 2 := by nlinarith [abs_le.mp (hw m1)]
        have hsq : (w m * stairNegGrad α w m - w m1 * stairNegGrad α w m1) ^ 2 ≤
            2 * (w m * stairNegGrad α w m) ^ 2 + 2 * (w m1 * stairNegGrad α w m1) ^ 2 := by
          nlinarith [sq_nonneg (w m * stairNegGrad α w m + w m1 * stairNegGrad α w m1)]
        rw [hdiff] at hsq
        nlinarith [sq_nonneg (stairNegGrad α w m), sq_nonneg (stairNegGrad α w m1)]
      · simp only [hnext, ↓reduceDIte, add_zero]
        have hce := staircase_coord_energy_eq α w m
        have hlast : ∑ k : Fin K, (if m.val ≤ k.val then
            (α k - prefixProdW w k.val) * prefixProdW w k.val else 0) =
            (α m - prefixProdW w m.val) * prefixProdW w m.val := by
          rw [Finset.sum_eq_single m]
          · simp
          · intro k _ hkm
            have hno : ¬ (m.val ≤ k.val) := by
              intro hle; apply hkm; exact Fin.ext (by omega)
            simp [hno]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hlast] at hce
        have hsq : ((α m - prefixProdW w m.val) * prefixProdW w m.val) ^ 2 =
            w m ^ 2 * stairNegGrad α w m ^ 2 := by rw [← hce]; ring
        nlinarith [sq_nonneg (stairNegGrad α w m)]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin K))) fun m _ => hterm m
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift : ∑ m : Fin K,
      (if h : m.val + 1 < K then 2 * B ^ 2 * stairNegGrad α w ⟨m.val + 1, h⟩ ^ 2 else 0) ≤
      2 * B ^ 2 * ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
    rw [Finset.mul_sum]
    have hinj : ∀ m₁ m₂ : Fin K,
        (h₁ : m₁.val + 1 < K) → (h₂ : m₂.val + 1 < K) →
        (⟨m₁.val + 1, h₁⟩ : Fin K) = ⟨m₂.val + 1, h₂⟩ → m₁ = m₂ :=
      fun _ _ _ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp only at this; omega)
    let f : Fin K → ℝ := fun i => 2 * B ^ 2 * stairNegGrad α w i ^ 2
    have hfilt : ∑ m : Fin K, (if h : m.val + 1 < K then f ⟨m.val + 1, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin K => 0 < i.val), f i := by
      rw [show (∑ m : Fin K, if h : m.val + 1 < K then f ⟨m.val + 1, h⟩ else 0) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin K => m.val + 1 < K),
            (if h : m.val + 1 < K then f ⟨m.val + 1, h⟩ else 0) by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ => by
          by_cases h : m.val + 1 < K <;> simp [h]]
      refine Finset.sum_bij (fun m hm => ⟨m.val + 1, (Finset.mem_filter.mp hm).2⟩)
        (fun m _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos m.val⟩)
        (fun m₁ hm₁ m₂ hm₂ h => hinj m₁ m₂ _ _ h)
        (fun i hi => by
          have hip : 0 < i.val := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
            Fin.ext (by dsimp only; omega)⟩)
        (fun m hm => by simp [(Finset.mem_filter.mp hm).2])
    change ∑ m : Fin K, (if h : m.val + 1 < K then f ⟨m.val + 1, h⟩ else 0) ≤ ∑ i : Fin K, f i
    rw [hfilt]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => by dsimp only [f]; positivity
  linarith

/-- **Universal `K`-Independent `μ`-PL Inequality**:
Whenever `∀ i, |w i| ≤ B` and `∀ m, c ≤ |p_m(w)|` (`c > 0`),
`staircaseLoss α w ≤ (2 B² / c²) * ‖∇L_α(w)‖₂²` — with constant independent of `K`! -/
theorem staircase_K_indep_pl_of_floor {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 ≤ B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 ∨ B = 0 := by
  by_cases hB0 : B = 0
  · exact Or.inr hB0
  · left
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hbal := staircase_balance_pl_all_K α w hB hw
    have hlow : c ^ 2 * (2 * staircaseLoss α w) ≤
        ∑ m : Fin K, (α m - prefixProdW w m.val) ^ 2 * prefixProdW w m.val ^ 2 := by
      unfold staircaseLoss
      rw [show 2 * ((1 / 2 : ℝ) * ∑ k : Fin K, (prefixProdW w k.val - α k) ^ 2) =
          ∑ k : Fin K, (α k - prefixProdW w k.val) ^ 2 by ring_nf; exact Finset.sum_congr rfl fun _ _ => by ring]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ => ?_
      have hpsq : c ^ 2 ≤ prefixProdW w m.val ^ 2 := by nlinarith [sq_abs (prefixProdW w m.val), hp m]
      nlinarith [sq_nonneg (α m - prefixProdW w m.val)]
    have hdiv : c ^ 2 / (2 * B ^ 2) * staircaseLoss α w =
        (c ^ 2 * (2 * staircaseLoss α w)) / (4 * B ^ 2) := by
      field_simp [hB_pos.ne']; ring
    rw [hdiv, div_le_iff₀ (by positivity : 0 < 4 * B ^ 2)]
    linarith

/-- Clean `B > 0` form of `staircase_K_indep_pl_of_floor`. -/
theorem staircase_K_indep_pl_pos {K : ℕ} (α w : Fin K → ℝ) {B c : ℝ}
    (hB : 0 < B) (hc : 0 < c)
    (hw : ∀ i : Fin K, |w i| ≤ B)
    (hp : ∀ m : Fin K, c ≤ |prefixProdW w m.val|) :
    c ^ 2 / (2 * B ^ 2) * staircaseLoss α w ≤ ∑ i : Fin K, stairNegGrad α w i ^ 2 :=
  (staircase_K_indep_pl_of_floor α w hB.le hc hw hp).resolve_right hB.ne'

/-! ### 2. All-`K` Front-Advancement & `O(K)`-Time Global Exponential GF Convergence -/

lemma prodExcept_nonneg_of_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (m : ℕ) (i : Fin K) :
    0 ≤ prodExcept w m i :=
  Finset.prod_nonneg fun j _ => by split_ifs; exact hw j; norm_num

lemma prefixProdW_nonneg_of_nonneg {K : ℕ} {w : Fin K → ℝ} (hw : ∀ i, 0 ≤ w i) (m : ℕ) :
    0 ≤ prefixProdW w m :=
  Finset.prod_nonneg fun j _ => by split_ifs; exact hw j; norm_num

/-- **All-`K` Active-Front Velocity Lower Bound**:
If `0 ≤ w_i`, `∀ m < r, c ≤ p_m`, and `∀ m ≥ r, p_m ≤ 1` with `p_r < c` (`0 < c < 1`),
then **`g_r(w) ≥ c (1 - c)`** and **`‖∇L_1(w)‖₂² ≥ c² (1 - c)²`** (independent of `K`!). -/
theorem staircase_prefix_front_lower {K : ℕ} {w : Fin K → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hw : ∀ i : Fin K, 0 ≤ w i)
    (r : Fin K)
    (hprev : ∀ m : Fin K, m.val < r.val → c ≤ prefixProdW w m.val)
    (htail : ∀ m : Fin K, r.val ≤ m.val → prefixProdW w m.val ≤ 1)
    (hr_lt : prefixProdW w r.val < c) :
    c * (1 - c) ≤ stairNegGrad (fun _ => 1) w r ∧
    c ^ 2 * (1 - c) ^ 2 ≤ ∑ i : Fin K, stairNegGrad (fun _ => 1) w i ^ 2 := by
  have hpe_r : prodExcept w r.val r = D40Staircase.stairPrevProd w r := by
    have := D40Staircase.prodExcept_eq_prev_mul_tail w r (m := r.val) le_rfl
    have htail1 : D40Staircase.stairTailProd w r r.val = 1 := by
      unfold D40Staircase.stairTailProd
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs with h
      · omega
      · rfl
    rwa [htail1, mul_one] at this
  have hprev_ge : c ≤ prodExcept w r.val r := by
    rw [hpe_r]
    by_cases hr0 : r.val = 0
    · unfold D40Staircase.stairPrevProd
      have : ∏ j : Fin K, (if j.val < r.val then w j else 1) = 1 :=
        Finset.prod_eq_one fun j _ => by simp [hr0]
      rw [this]; linarith
    · let rm : Fin K := ⟨r.val - 1, by omega⟩
      have heq : D40Staircase.stairPrevProd w r = prefixProdW w rm.val := by
        unfold D40Staircase.stairPrevProd prefixProdW
        refine Finset.prod_congr rfl fun j _ => ?_
        have : j.val < r.val ↔ j.val ≤ rm.val := by dsimp only [rm]; omega
        simp [this]
      rw [heq]; exact hprev rm (by dsimp only [rm]; omega)
  have hgr_ge : (1 - prefixProdW w r.val) * prodExcept w r.val r ≤ stairNegGrad (fun _ => 1) w r := by
    unfold stairNegGrad
    exact le_trans (by simp) (Finset.single_le_sum (f := fun m : Fin K =>
      if r.val ≤ m.val then (1 - prefixProdW w m.val) * prodExcept w m.val r else 0)
      (fun m _ => by
        dsimp only
        split_ifs with hrm
        · exact mul_nonneg (by linarith [htail m hrm]) (prodExcept_nonneg_of_nonneg hw m.val r)
        · exact le_rfl)
      (Finset.mem_univ r))
  have hv : c * (1 - c) ≤ stairNegGrad (fun _ => 1) w r := by nlinarith
  have hsq : c ^ 2 * (1 - c) ^ 2 ≤ stairNegGrad (fun _ => 1) w r ^ 2 := by
    have : 0 ≤ c * (1 - c) := mul_nonneg hc0.le (by linarith)
    nlinarith
  have hle_sum : stairNegGrad (fun _ => 1) w r ^ 2 ≤
      ∑ i : Fin K, stairNegGrad (fun _ => 1) w i ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ r)
  exact ⟨hv, le_trans hsq hle_sum⟩

/-- Exact chain rule for `staircaseLoss` along any differentiable trajectory `w : ℝ → Fin K → ℝ`. -/
lemma hasDerivAt_staircaseLoss_comp {K : ℕ} (α : Fin K → ℝ)
    {w : ℝ → Fin K → ℝ} {w' : Fin K → ℝ} {t : ℝ}
    (hw : ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (w' i) t) :
    HasDerivAt (fun τ => staircaseLoss α (w τ))
      (- ∑ i : Fin K, stairNegGrad α (w t) i * w' i) t := by
  have hprod_d : ∀ m : Fin K,
      HasDerivAt (fun τ => prefixProdW (w τ) m.val)
        (∑ i : Fin K, if i.val ≤ m.val then prodExcept (w t) m.val i * w' i else 0) t := fun m => by
    unfold prefixProdW
    have hd := HasDerivAt.fun_finset_prod (u := (Finset.univ : Finset (Fin K)))
      (f := fun j τ => if j.val ≤ m.val then w τ j else 1)
      (f' := fun j => if j.val ≤ m.val then w' j else 0)
      (fun j _ => by
        by_cases hj : j.val ≤ m.val
        · simpa [hj] using hw j
        · simpa [hj] using hasDerivAt_const t (1 : ℝ))
    refine hd.congr_deriv ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ≤ m.val
    · simp only [hi, ↓reduceIte]
      have hpe : ∏ j ∈ Finset.univ.erase i, (if j.val ≤ m.val then w t j else 1) =
          prodExcept (w t) m.val i := by
        unfold prodExcept
        rw [← Finset.mul_prod_erase Finset.univ
          (fun j : Fin K => if j.val ≤ m.val ∧ j ≠ i then w t j else 1) (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hpe, smul_eq_mul, mul_comm]
    · simp [hi]
  have hloss_d : HasDerivAt (fun τ => staircaseLoss α (w τ))
      ((1 / 2 : ℝ) * ∑ m : Fin K, 2 * (prefixProdW (w t) m.val - α m) *
        (∑ i : Fin K, if i.val ≤ m.val then prodExcept (w t) m.val i * w' i else 0)) t := by
    unfold staircaseLoss
    refine ((HasDerivAt.fun_sum fun m _ => ((hprod_d m).sub_const (α m)).pow 2).const_mul (1 / 2 : ℝ))
      |>.congr_deriv ?_
    congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  refine hloss_d.congr_deriv ?_
  have hrew : (1 / 2 : ℝ) * ∑ m : Fin K, 2 * (prefixProdW (w t) m.val - α m) *
      (∑ i : Fin K, if i.val ≤ m.val then prodExcept (w t) m.val i * w' i else 0) =
      ∑ m : Fin K, ∑ i : Fin K,
        if i.val ≤ m.val then -((α m - prefixProdW (w t) m.val) * prodExcept (w t) m.val i * w' i)
        else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hrew, Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold stairNegGrad
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring

/-- **All-`K` Global Exponential Gradient-Flow Convergence (`∀ K ≥ 1, B ≥ 1`)**:
On any `C¹` gradient-flow trajectory `w : ℝ → Fin K → ℝ` remaining in `{0 ≤ w_i ≤ B}` with the
weak front-tail property (`∀ t ≥ 0, ∀ r, p_r < 1/2 → ∀ m ≥ r, p_m ≤ 1`):
1. `L_1(w(t))` is nonincreasing on `[0, ∞)`;
2. Enters `{L_1 ≤ 1/8}` in exact linear time `T ≤ 64 B² L_1(w 0)` (`≤ 32 B² K` from `w 0 = 0`);
3. Once `L_1 ≤ 1/8`, locks `∀ m, 1/2 ≤ p_m ≤ 3/2` forever and decays at the **`K`-independent**
   exponential rate **`L_1(w t) ≤ (1/8) * exp(-(t - T) / (8 B²)) → 0`**;
4. Converges coordinatewise **`∀ i : Fin K, w t i → 1`** as `t → +∞`! -/
theorem staircase_all_K_global_gf_exp_conv {K : ℕ} (hK : 0 < K) {B : ℝ} (hB : 1 ≤ B)
    {w : ℝ → Fin K → ℝ}
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t)
    (hbound : ∀ t ≥ 0, ∀ i : Fin K, 0 ≤ w t i ∧ w t i ≤ B)
    (htail : ∀ t ≥ 0, ∀ r : Fin K, prefixProdW (w t) r.val < 1 / 2 →
      ∀ m : Fin K, r.val ≤ m.val → prefixProdW (w t) m.val ≤ 1) :
    let L : ℝ → ℝ := fun t => staircaseLoss (fun _ => 1) (w t)
    AntitoneOn L (Set.Ici 0) ∧
    (∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * B ^ 2 * L 0 ∧
      L T ≤ 1 / 8 ∧
      (∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2)))) ∧
      Tendsto L atTop (nhds 0) ∧
      (∀ i : Fin K, Tendsto (fun t => w t i) atTop (nhds 1))) := by
  intro L
  have hB_pos : 0 < B := by linarith
  have hL_d : ∀ t : ℝ, HasDerivAt L (- ∑ i : Fin K, stairNegGrad (fun _ => 1) (w t) i ^ 2) t :=
    fun t => (hasDerivAt_staircaseLoss_comp (fun _ => 1) (hode t)).congr_deriv (by
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun t => (hL_d t).continuousAt
  have hL_anti : AntitoneOn L (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hL_cont.continuousOn
      (fun t _ => (hL_d t).differentiableAt.differentiableWithinAt)
      (fun t _ => by
        rw [(hL_d t).deriv]
        exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hL_nn : ∀ t, 0 ≤ L t := fun t =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfloor_of_le_eighth : ∀ t, L t ≤ 1 / 8 →
      ∀ m : Fin K, 1 / 2 ≤ prefixProdW (w t) m.val ∧ prefixProdW (w t) m.val ≤ 3 / 2 :=
    fun t ht m => by
      have hterm : (prefixProdW (w t) m.val - 1) ^ 2 ≤ 1 / 4 := by
        have hs : (prefixProdW (w t) m.val - 1) ^ 2 ≤
            ∑ k : Fin K, (prefixProdW (w t) k.val - 1) ^ 2 :=
          Finset.single_le_sum (f := fun k : Fin K => (prefixProdW (w t) k.val - 1) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
        unfold L staircaseLoss at ht; linarith
      constructor <;> nlinarith
  have hgrad_floor_above : ∀ t ≥ 0, 1 / 8 ≤ L t →
      1 / (64 * B ^ 2) ≤ ∑ i : Fin K, stairNegGrad (fun _ => 1) (w t) i ^ 2 := fun t ht hLt => by
    have hwa : ∀ i : Fin K, |w t i| ≤ B := fun i => by
      rw [abs_of_nonneg (hbound t ht i).1]; exact (hbound t ht i).2
    by_cases hall : ∀ m : Fin K, 1 / 2 ≤ prefixProdW (w t) m.val
    · have hpl := staircase_K_indep_pl_pos (fun _ => 1) (w t) hB_pos (by norm_num : (0 : ℝ) < 1 / 2)
        hwa (fun m => by
          rw [abs_of_nonneg (prefixProdW_nonneg_of_nonneg (fun i => (hbound t ht i).1) m.val)]
          exact hall m)
      have hcoef : (1 / 2 : ℝ) ^ 2 / (2 * B ^ 2) * (1 / 8) = 1 / (64 * B ^ 2) := by ring
      have hmul := mul_le_mul_of_nonneg_left hLt (by positivity : 0 ≤ (1 / 2 : ℝ) ^ 2 / (2 * B ^ 2))
      linarith
    · push_neg at hall
      let bad : Finset (Fin K) := Finset.univ.filter fun m : Fin K => prefixProdW (w t) m.val < 1 / 2
      have hbad_ne : bad.Nonempty := by
        rcases hall with ⟨m, hm⟩; exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩⟩
      let r : Fin K := bad.min' hbad_ne
      have hr_lt : prefixProdW (w t) r.val < 1 / 2 := (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
      have hprev : ∀ m : Fin K, m.val < r.val → 1 / 2 ≤ prefixProdW (w t) m.val := fun m hm => by
        by_contra hlt; push_neg at hlt
        have hmem : m ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle : r ≤ m := Finset.min'_le bad m hmem
        change r.val ≤ m.val at hle; omega
      have hfp := (staircase_prefix_front_lower (c := 1 / 2) (by norm_num) (by norm_num)
        (fun i => (hbound t ht i).1) r hprev (htail t ht r hr_lt) hr_lt).2
      have h16 : 1 / (64 * B ^ 2) ≤ (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2 := by
        have hB2 : 1 ≤ B ^ 2 := by nlinarith
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
  -- Existence of capture time `T ∈ [0, 64 B² L(0)]` with `L(T) ≤ 1/8`!
  have hcapture : ∃ T : ℝ, 0 ≤ T ∧ T ≤ 64 * B ^ 2 * L 0 ∧ L T ≤ 1 / 8 := by
    set Tmax : ℝ := 64 * B ^ 2 * L 0
    have hTmax_nn : 0 ≤ Tmax := mul_nonneg (by positivity) (hL_nn 0)
    by_contra hno; push_neg at hno
    have hdrop : L Tmax ≤ L 0 - (1 / (64 * B ^ 2)) * Tmax := by
      let h : ℝ → ℝ := fun t => L t + (1 / (64 * B ^ 2)) * t
      have hh_anti : AntitoneOn h (Set.Icc 0 Tmax) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 Tmax)
          (hL_cont.add (continuous_const.mul continuous_id)).continuousOn
          (fun t _ => ((hL_d t).add ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            have hhd : HasDerivAt h (- ∑ i : Fin K, stairNegGrad (fun _ => 1) (w t) i ^ 2 +
                1 / (64 * B ^ 2)) t :=
              ((hL_d t).add ((hasDerivAt_id t).const_mul _)).congr_deriv (by ring)
            rw [hhd.deriv]
            linarith [hgrad_floor_above t ht.1.le (hno t ht.1.le ht.2.le).le])
      have hle := hh_anti ⟨le_rfl, hTmax_nn⟩ ⟨hTmax_nn, le_rfl⟩ hTmax_nn
      dsimp only [h] at hle; linarith
    have hcalc : (1 / (64 * B ^ 2)) * Tmax = L 0 := by
      dsimp only [Tmax]; field_simp [hB_pos.ne']
    linarith [hL_nn Tmax, hno Tmax hTmax_nn le_rfl]
  obtain ⟨T, hT0, hT_hi, hLT⟩ := hcapture
  -- Exponential decay for ALL `t ≥ T` at the `K`-independent rate `1 / (8 B²)`!
  have hexp : ∀ t ≥ T, L t ≤ (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2))) := fun t ht => by
    let rate : ℝ := 1 / (8 * B ^ 2)
    have hrate_pos : 0 < rate := by dsimp only [rate]; positivity
    let q : ℝ → ℝ := fun τ => L τ * Real.exp (rate * (τ - T))
    have hq_anti : AntitoneOn q (Set.Ici T) :=
      antitoneOn_of_deriv_nonpos (convex_Ici T)
        (hL_cont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn
        (fun τ _ => by
          have he := (((hasDerivAt_id τ).sub_const T).const_mul rate).exp
          exact ((hL_d τ).mul he).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [interior_Ici] at hτ
          have hτ_le : T ≤ τ := le_of_lt (Set.mem_Ioi.mp hτ)
          have he_in : HasDerivAt (fun x => rate * (x - T)) rate τ :=
            (((hasDerivAt_id τ).sub_const T).const_mul rate).congr_deriv (by ring)
          have he : HasDerivAt (fun x => Real.exp (rate * (x - T)))
              (Real.exp (rate * (τ - T)) * rate) τ := he_in.exp
          have hqd : HasDerivAt q ((- ∑ i : Fin K, stairNegGrad (fun _ => 1) (w τ) i ^ 2 +
              rate * L τ) * Real.exp (rate * (τ - T))) τ :=
            ((hL_d τ).mul he).congr_deriv (by ring)
          rw [hqd.deriv]
          have hLτ_le : L τ ≤ 1 / 8 := le_trans (hL_anti (Set.mem_Ici.mpr hT0)
            (Set.mem_Ici.mpr (by linarith)) hτ_le) hLT
          have hwa : ∀ i : Fin K, |w τ i| ≤ B := fun i => by
            rw [abs_of_nonneg (hbound τ (by linarith) i).1]; exact (hbound τ (by linarith) i).2
          have hpl := staircase_K_indep_pl_pos (fun _ => 1) (w τ) hB_pos (by norm_num : (0 : ℝ) < 1 / 2)
            hwa (fun m => by
              rw [abs_of_nonneg (prefixProdW_nonneg_of_nonneg (fun i => (hbound τ (by linarith) i).1) m.val)]
              exact (hfloor_of_le_eighth τ hLτ_le m).1)
          have hrc : (1 / 2 : ℝ) ^ 2 / (2 * B ^ 2) = rate := by dsimp only [rate]; ring
          rw [hrc] at hpl
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)
    have hqle := hq_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    dsimp only [q] at hqle
    have h0 : Real.exp (rate * (T - T)) = 1 := by simp
    rw [h0, mul_one] at hqle
    have hmul := mul_le_mul_of_nonneg_right hqle (Real.exp_pos (-(rate * (t - T)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    have hrw : -(rate * (t - T)) = -((t - T) / (8 * B ^ 2)) := by dsimp only [rate]; ring
    rw [hrw] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_right hLT (Real.exp_pos _).le)
  have htend_L : Tendsto L atTop (nhds 0) := by
    have hlin : Tendsto (fun t : ℝ => -((t - T) / (8 * B ^ 2))) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ => (t - T) / (8 * B ^ 2)) atTop atTop := by
        simpa only [sub_eq_add_neg] using
          ((tendsto_id (α := ℝ)).atTop_add (tendsto_const_nhds (x := -T))).atTop_div_const
            (by positivity : 0 < 8 * B ^ 2)
      exact tendsto_neg_atTop_atBot.comp h1
    have hrhs : Tendsto (fun t : ℝ => (1 / 8 : ℝ) * Real.exp (-((t - T) / (8 * B ^ 2)))) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (1 / 8 : ℝ)
    refine squeeze_zero' (Eventually.of_forall hL_nn) ?_ hrhs
    exact eventually_atTop.mpr ⟨T, hexp⟩
  have htend_p : ∀ m : Fin K, Tendsto (fun t => prefixProdW (w t) m.val) atTop (nhds 1) := fun m => by
    have hsq : Tendsto (fun t => (prefixProdW (w t) m.val - 1) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ => sq_nonneg _) (fun t => ?_) (by simpa using htend_L.const_mul 2)
      have hs : (prefixProdW (w t) m.val - 1) ^ 2 ≤ ∑ k : Fin K, (prefixProdW (w t) k.val - 1) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin K => (prefixProdW (w t) k.val - 1) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      unfold staircaseLoss; linarith
    have habs : Tendsto (fun t => |prefixProdW (w t) m.val - 1|) atTop (nhds 0) := by
      have := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
  have htend_w : ∀ i : Fin K, Tendsto (fun t => w t i) atTop (nhds 1) := fun i => by
    by_cases hi0 : i.val = 0
    · have heq' : ∀ t, prefixProdW (w t) i.val = w t i := fun t => by
        unfold prefixProdW; rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji; have hno : ¬ (j.val ≤ i.val) := by
            have : j.val ≠ i.val := fun h => hji (Fin.ext h); omega
          simp [hno]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [heq'] using htend_p i
    · let ip : Fin K := ⟨i.val - 1, by omega⟩
      have hdiv : ∀ t, prefixProdW (w t) i.val = prefixProdW (w t) ip.val * w t i := fun t => by
        unfold prefixProdW
        rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ i.val then w t j else 1) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ (fun j : Fin K => if j.val ≤ ip.val then w t j else 1) (Finset.mem_univ i)]
        have hip_no : ¬ (i.val ≤ ip.val) := by dsimp only [ip]; omega
        simp only [le_rfl, ↓reduceIte, hip_no, one_mul, mul_comm (w t i)]
        congr 1; refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j.val ≠ i.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        have : j.val ≤ i.val ↔ j.val ≤ ip.val := by dsimp only [ip]; omega
        simp [this]
      have ht := (htend_p i).div (htend_p ip) one_ne_zero
      rw [div_one] at ht
      refine ht.congr' ?_
      filter_upwards [eventually_atTop.mpr ⟨T, fun t ht' => ht'⟩] with t ht'
      have hpp_pos : 0 < prefixProdW (w t) ip.val :=
        lt_of_lt_of_le (by norm_num) (hfloor_of_le_eighth t
          (le_trans (hL_anti (Set.mem_Ici.mpr hT0) (Set.mem_Ici.mpr (by linarith)) ht') hLT) ip).1
      dsimp only [Pi.div_apply]
      rw [hdiv t]; field_simp [hpp_pos.ne']
  exact ⟨hL_anti, ⟨T, hT0, hT_hi, hLT, hexp, htend_L, htend_w⟩⟩

/-! ### 3. Exact All-`K` Integral Balance Causal Ordering & `D40` Bridge -/

/-- **All-`K` Causal Ordering & Prefix Ceiling (`∀ K ≥ 1`)**:
Along any `C¹` gradient-flow trajectory starting at exact zero `w 0 = 0`:
1. `L_1(w t) ≤ K / 2` and `∀ m, |p_m(w t)| ≤ 1 + √K` for ALL `t ≥ 0`;
2. On any `[0, T]` where `∀ τ ∈ [0, T], 0 ≤ p_i(w τ) ≤ 1`, **`w(t)_{i+1}² ≤ w(t)_i²`** permanently! -/
theorem staircase_all_K_gf_balance_ordering {K : ℕ} {w : ℝ → Fin K → ℝ}
    (h0 : w 0 = 0)
    (hode : ∀ t : ℝ, ∀ i : Fin K, HasDerivAt (fun τ => w τ i) (stairNegGrad (fun _ => 1) (w t) i) t) :
    (∀ t ≥ 0, staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 ∧
      ∀ m : Fin K, |prefixProdW (w t) m.val| ≤ 1 + Real.sqrt K) ∧
    (∀ (T : ℝ) (i : Fin K) (hnext : i.val + 1 < K),
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ prefixProdW (w τ) i.val ∧ prefixProdW (w τ) i.val ≤ 1) →
      ∀ t ∈ Set.Icc 0 T, w t ⟨i.val + 1, hnext⟩ ^ 2 ≤ w t i ^ 2) := by
  have hL_d : ∀ t : ℝ, HasDerivAt (fun τ => staircaseLoss (fun _ => 1) (w τ))
      (- ∑ i : Fin K, stairNegGrad (fun _ => 1) (w t) i ^ 2) t :=
    fun t => (hasDerivAt_staircaseLoss_comp (fun _ => 1) (hode t)).congr_deriv (by
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring)
  have hL_anti : AntitoneOn (fun τ => staircaseLoss (fun _ => 1) (w τ)) (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hL_d t).continuousAt).continuousOn
      (fun t _ => (hL_d t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hL_d t).deriv]; exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hL0 : staircaseLoss (fun _ => 1) (w 0) = (K : ℝ) / 2 := by
    rw [h0]; unfold staircaseLoss
    have hp0 : ∀ k : Fin K, prefixProdW (0 : Fin K → ℝ) k.val = 0 := fun k => by
      unfold prefixProdW
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    have hsum : ∑ k : Fin K, (prefixProdW (0 : Fin K → ℝ) k.val - 1) ^ 2 = (K : ℝ) := by
      simp only [hp0, zero_sub, neg_sq, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum]; ring
  refine ⟨fun t ht => ?_, fun T i hnext hp t ht => ?_⟩
  · have hLt : staircaseLoss (fun _ => 1) (w t) ≤ (K : ℝ) / 2 := by
      rw [← hL0]; exact hL_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    refine ⟨hLt, fun m => ?_⟩
    have hterm : (prefixProdW (w t) m.val - 1) ^ 2 ≤ (K : ℝ) := by
      have hs : (prefixProdW (w t) m.val - 1) ^ 2 ≤
          ∑ k : Fin K, (prefixProdW (w t) k.val - 1) ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin K => (prefixProdW (w t) k.val - 1) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
      unfold staircaseLoss at hLt; linarith
    have habs : |prefixProdW (w t) m.val - 1| ≤ Real.sqrt K := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hterm
    have htri : |prefixProdW (w t) m.val| ≤ |prefixProdW (w t) m.val - 1| + 1 := by
      have := abs_add_le (prefixProdW (w t) m.val - 1) 1; simpa using this
    linarith
  · let i1 : Fin K := ⟨i.val + 1, hnext⟩
    let bal : ℝ → ℝ := fun τ => w τ i ^ 2 - w τ i1 ^ 2
    have hbal_d : ∀ τ, HasDerivAt bal
        (2 * ((1 - prefixProdW (w τ) i.val) * prefixProdW (w τ) i.val)) τ := fun τ => by
      have h1 := (hode τ i).pow 2
      have h2 := (hode τ i1).pow 2
      have hd := staircase_adj_balance_diff (fun _ => 1) (w τ) i hnext
      dsimp only at hd
      exact (h1.sub h2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; linarith [hd])
    have hmono : MonotoneOn bal (Set.Icc 0 T) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (continuous_iff_continuousAt.mpr fun τ => (hbal_d τ).continuousAt).continuousOn
        (fun τ _ => (hbal_d τ).differentiableAt.differentiableWithinAt)
        (fun τ hτ => by
          rw [interior_Icc] at hτ
          rw [(hbal_d τ).deriv]
          have hpi := hp τ ⟨hτ.1.le, hτ.2.le⟩
          nlinarith)
    have h0_bal : bal 0 = 0 := by simp [bal, h0]
    have hge := hmono ⟨le_rfl, le_trans ht.1 ht.2⟩ ht ht.1
    rw [h0_bal] at hge; dsimp only [bal] at hge; linarith

/-- Explicit `D40` sublevel bridge: `L_1(w) ≤ δ² / 2 ⇒ ∀ m, 1 - δ ≤ p_m(w) ≤ 1 + δ`. -/
theorem staircase_all_K_sublevel_box {K : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (w : Fin K → ℝ)
    (hL : staircaseLoss (fun _ => 1) w ≤ δ ^ 2 / 2) (m : Fin K) :
    1 - δ ≤ prefixProdW w m.val ∧ prefixProdW w m.val ≤ 1 + δ := by
  have hterm : (prefixProdW w m.val - 1) ^ 2 ≤ δ ^ 2 := by
    have hs : (prefixProdW w m.val - 1) ^ 2 ≤ ∑ k : Fin K, (prefixProdW w k.val - 1) ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin K => (prefixProdW w k.val - 1) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
    unfold staircaseLoss at hL; linarith
  have habs : |prefixProdW w m.val - 1| ≤ δ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hδ]; exact Real.sqrt_le_sqrt hterm
  exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

/-! ### 4. Concrete Witness -/

/-- **D50 Comprehensive Witness (`K = 4, 8, 20`)**:
1. Identical `K`-independent `μ = 25/288` PL constant across `K = 4, 8, 20` at `B = 6/5, c = 1/2`;
2. Concrete `K = 4` active-front velocity lower bound: `w = ![1, 1, 0, 0]` (`r = 2`) has
   `g_2 ≥ 1/4` and `‖∇L_1‖₂² ≥ 1/16`;
3. Concrete `K = 4` sublevel `L_1 ≤ 1/8` locks `∀ m, 1/2 ≤ p_m ≤ 3/2`. -/
theorem d50_all_k_staircase_witness :
    (∀ (w4 : Fin 4 → ℝ), (∀ i, |w4 i| ≤ 6 / 5) → (∀ m : Fin 4, 1 / 2 ≤ |prefixProdW w4 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w4 ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) w4 i ^ 2) ∧
    (∀ (w8 : Fin 8 → ℝ), (∀ i, |w8 i| ≤ 6 / 5) → (∀ m : Fin 8, 1 / 2 ≤ |prefixProdW w8 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w8 ≤ ∑ i : Fin 8, stairNegGrad (fun _ => 1) w8 i ^ 2) ∧
    (∀ (w20 : Fin 20 → ℝ), (∀ i, |w20 i| ≤ 6 / 5) → (∀ m : Fin 20, 1 / 2 ≤ |prefixProdW w20 m.val|) →
      (25 / 288 : ℝ) * staircaseLoss (fun _ => 1) w20 ≤ ∑ i : Fin 20, stairNegGrad (fun _ => 1) w20 i ^ 2) ∧
    ((1 / 4 : ℝ) ≤ stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) 2 ∧
     (1 / 16 : ℝ) ≤ ∑ i : Fin 4, stairNegGrad (fun _ => 1) (![1, 1, 0, 0] : Fin 4 → ℝ) i ^ 2) ∧
    (∀ (w4 : Fin 4 → ℝ), staircaseLoss (fun _ => 1) w4 ≤ 1 / 8 →
      ∀ m : Fin 4, 1 / 2 ≤ prefixProdW w4 m.val ∧ prefixProdW w4 m.val ≤ 3 / 2) := by
  have hcoef : (1 / 2 : ℝ) ^ 2 / (2 * (6 / 5 : ℝ) ^ 2) = 25 / 288 := by norm_num
  refine ⟨fun w4 hw hp => by
      have h := staircase_K_indep_pl_pos (fun _ => 1) w4 (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num : (0 : ℝ) < 1 / 2) hw hp
      rwa [hcoef] at h,
    fun w8 hw hp => by
      have h := staircase_K_indep_pl_pos (fun _ => 1) w8 (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num : (0 : ℝ) < 1 / 2) hw hp
      rwa [hcoef] at h,
    fun w20 hw hp => by
      have h := staircase_K_indep_pl_pos (fun _ => 1) w20 (by norm_num : (0 : ℝ) < 6 / 5) (by norm_num : (0 : ℝ) < 1 / 2) hw hp
      rwa [hcoef] at h,
    ?_,
    fun w4 hL m => by
      have h := staircase_all_K_sublevel_box (δ := 1 / 2) (by norm_num) w4 (by linarith) m
      exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  have hfp := staircase_prefix_front_lower (w := (![1, 1, 0, 0] : Fin 4 → ℝ)) (c := 1 / 2)
    (by norm_num) (by norm_num) (fun i => by fin_cases i <;> norm_num) 2
    (fun m hm => by fin_cases m <;> simp [prefixProdW, Fin.prod_univ_four] at hm ⊢ <;> norm_num)
    (fun m hm => by fin_cases m <;> simp [prefixProdW, Fin.prod_univ_four] at hm ⊢ <;> norm_num)
    (by simp [prefixProdW, Fin.prod_univ_four])
  exact ⟨by linarith [hfp.1], by linarith [hfp.2]⟩

end TheoryLab.NNSubRiemannian.D50AllKStaircase
