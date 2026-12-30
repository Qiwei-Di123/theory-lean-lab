import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import TheoryLab.NNSubRiemannian.M31NonlinearNFAClosureControl

/-!
# D38 (`D-1` | `D01 × D08 × M31`):
# Coupled Hierarchical Staircase Learning on `Bool^d` vs. Pure Leap-`K` Parity Saddle Trap

Advances `FRAMEWORK.md` **`D-1`** (*"independent modes, 1D/linear trajectories & `D35` XOR;
open: general multi-task staircase & simultaneous GD phase transition"*):

Unlike independent-mode staircases (`D01`/`D08`), we analyze the **genuinely coupled**
Abbe–Boix-Adsera–Misiakiewicz hierarchical staircase on the Boolean hypercube `{-1, +1}^d`
with coupled multiplicative prefix features `p_k(w) = ∏_{j ≤ k} w_j`:
`f_w(x) = ∑_{k=0}^{K-1} p_k(w) χ_{[k+1]}(x)` vs. pure leap-`K` parity `g_w(x) = p_{K-1}(w) χ_{[K]}(x)`.

1. **Exact Boolean-Hypercube Walsh Orthogonality & Population Losses**
   (`unifCube_stairChi_mul`, `staircase_pop_loss_exact`, `leap_pop_loss_exact`,
   `hasDerivAt_staircaseLoss`, `hasDerivAt_leapLoss`):
   - Exact `unifCube d (fun x => stairChi k₁ x * stairChi k₂ x) = if k₁ = k₂ then 1 else 0`
     for ALL `k₁, k₂ ≤ d`;
   - Exact `staircaseLoss α w = (1/2) ∑_k (p_k(w) - α_k)²` and `leapLoss a w = (1/2) (p_{K-1}(w) - a)²`;
   - Exact `HasDerivAt` partial derivatives for ALL `K, α, w, k`.

2. **Exact Causal Wavefront Activation vs. Pure Leap-`K` Zero Trap & `Ω(ε^{-(K-2)})` Lower Bound**
   (`staircase_exact_wavefront_separation`, `leap_zero_trap`, `leap_gd_powerlaw_saddle_lower`):
   - From exact zero `w⁽⁰⁾ = 0` under simultaneous GD, degree-`k` feature obeys
     **exact causal delay** `w_k⁽ᵗ⁾ = 0` for ALL `t ≤ k` and **strict activation** `w_k⁽ᵏ⁺¹⁾ > 0`
     while residuals remain positive (arbitrary `K ≥ 1`, positive targets `α_k > 0`);
   - Pure leap-`K` parity (`K ≥ 2`) stays trapped at `w⁽ᵗ⁾ ≡ 0` forever;
   - For `K ≥ 3` on the symmetric slice `w⁽⁰⁾ = (ε, ..., ε)` (`0 < ε < 1/2`, `0 < η ≤ 1/K`),
     elementary Bernoulli induction proves **`T ≥ (ε^{-(K-2)} - 2^{K-2}) / ((K - 2) η)`**
     just to reach `u_T ≥ 1/2`.

3. **Lower-Triangular Jacobian, Global Staircase PL Inequality & Exponential Convergence**
   (`staircase_pl_inequality`, `staircase_active_exp_decay`):
   - Reverse strong induction yields explicit `staircaseLoss α w ≤ C(K, δ, M) ‖∇L(w)‖₂²` on any
     positive active box `[δ, M]^K` (including `δ > 1` via `max 1 δ⁻¹`);
   - Exponential decay `L(t) ≤ e^{-t / C} L(0)` along any continuous GF trajectory in `[δ, M]^K`.

4. **End-to-End Simultaneous `K = 2` Discrete GD From Exact Zero (`staircase_k2_gd_from_zero`)**:
   - Proves the trapezoid `T = {0 ≤ w₀ ≤ 5/4, 0 ≤ w₁ ≤ 1, w₀ ≤ 1 → w₁ ≤ w₀}` is **100% positively
     invariant** for ALL `0 < η ≤ 1/8` starting from `w⁽⁰⁾ = (0, 0)`, satisfies the **global PL law**
     `L(w) ≤ 6 ‖∇L(w)‖₂²`, smooth descent `L(w') ≤ L(w) - (η/2) ‖∇L(w)‖₂²`, and **global geometric
     convergence `L(w⁽ᵗ⁾) ≤ (1 - η / 12)^t → 0`** (simultaneously learning `x₀` and `x₀ x₁`!).

5. **Concrete Quantitative Witness (`d38_coupled_staircase_witness`)**.
-/

open scoped BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian.D38Staircase

/-! ### 1. Exact Boolean-Hypercube Walsh Orthogonality & Population Losses -/

/-- Sign encoding `true ↦ 1`, `false ↦ -1`. -/
def bitSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma bitSign_sq (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> norm_num [bitSign]

/-- Uniform expectation on the Boolean hypercube `{-1, +1}^d`. -/
noncomputable def unifCube (d : ℕ) (f : (Fin d → Bool) → ℝ) : ℝ :=
  ((2 : ℝ)⁻¹ ^ d) * ∑ x : Fin d → Bool, f x

/-- Prefix parity character `χ_{[k]}(x) = ∏_{j < k} bitSign (x j)`. -/
def stairChi {d : ℕ} (k : ℕ) (x : Fin d → Bool) : ℝ :=
  ∏ j : Fin d, if j.val < k then bitSign (x j) else 1

/-- Multiplicative chain feature `p_k(w) = ∏_{j ≤ k} w_j`. -/
def prefixProdW {K : ℕ} (w : Fin K → ℝ) (k : ℕ) : ℝ :=
  ∏ j : Fin K, if j.val ≤ k then w j else 1

/-- Product excluding index `i`: `∏_{j ≤ m, j ≠ i} w_j`. -/
def prodExcept {K : ℕ} (w : Fin K → ℝ) (m : ℕ) (i : Fin K) : ℝ :=
  ∏ j : Fin K, if j.val ≤ m ∧ j ≠ i then w j else 1

/-- Helper: sum over `Fin d → Bool` of a product factorizes into `∏_j (f_j true + f_j false)`. -/
private lemma sum_cube_prod : ∀ (d : ℕ) (f : Fin d → Bool → ℝ),
    ∑ x : Fin d → Bool, ∏ j : Fin d, f j (x j) =
      ∏ j : Fin d, (f j true + f j false) := by
  intro d f
  induction d with
  | zero =>
    simp
  | succ d ih =>
    let e : (Bool × (Fin d → Bool)) ≃ (Fin (d + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun x => (x 0, fun j => x j.succ)
        left_inv := fun p => by ext <;> simp
        right_inv := fun x => by
          funext i
          cases i using Fin.cases with
          | zero => simp
          | succ j => simp }
    calc ∑ x : Fin (d + 1) → Bool, ∏ j : Fin (d + 1), f j (x j)
        = ∑ p : Bool × (Fin d → Bool), ∏ j : Fin (d + 1), f j (e p j) :=
          (Equiv.sum_comp e _).symm
      _ = ∑ b : Bool, ∑ y : Fin d → Bool,
            f 0 b * ∏ j : Fin d, f j.succ (y j) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Fin.prod_univ_succ]
          exact congrArg₂ (· * ·) (by simp [e]) (Finset.prod_congr rfl fun j _ => by simp [e])
      _ = (f 0 true + f 0 false) * ∑ y : Fin d → Bool, ∏ j : Fin d, f j.succ (y j) := by
          rw [Fintype.sum_bool, ← Finset.mul_sum, ← Finset.mul_sum, ← add_mul]
      _ = (f 0 true + f 0 false) * ∏ j : Fin d, (f j.succ true + f j.succ false) := by
          rw [ih (fun j => f j.succ)]
      _ = ∏ j : Fin (d + 1), (f j true + f j false) := by
          rw [Fin.prod_univ_succ]

/-- Exact Walsh orthogonality of prefix parity characters on `{-1, +1}^d` (ALL `k₁, k₂ ≤ d`). -/
theorem unifCube_stairChi_mul {d k₁ k₂ : ℕ} (hk₁ : k₁ ≤ d) (hk₂ : k₂ ≤ d) :
    unifCube d (fun x => stairChi k₁ x * stairChi k₂ x) = if k₁ = k₂ then 1 else 0 := by
  unfold unifCube stairChi
  have hprod : ∀ x : Fin d → Bool,
      (∏ j : Fin d, if j.val < k₁ then bitSign (x j) else 1) *
        (∏ j : Fin d, if j.val < k₂ then bitSign (x j) else 1) =
      ∏ j : Fin d, ((if j.val < k₁ then bitSign (x j) else 1) *
        (if j.val < k₂ then bitSign (x j) else 1)) := fun x =>
    (Finset.prod_mul_distrib).symm
  simp_rw [hprod]
  rw [sum_cube_prod d (fun j b => (if j.val < k₁ then bitSign b else 1) *
    (if j.val < k₂ then bitSign b else 1))]
  by_cases heq : k₁ = k₂
  · subst heq
    simp only [↓reduceIte]
    have hfac : ∀ j : Fin d,
        (if j.val < k₁ then bitSign true else 1) * (if j.val < k₁ then bitSign true else 1) +
        (if j.val < k₁ then bitSign false else 1) * (if j.val < k₁ then bitSign false else 1) = 2 := by
      intro j; by_cases hj : j.val < k₁ <;> simp [hj, bitSign] <;> norm_num
    simp_rw [hfac]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← mul_pow]; norm_num
  · simp only [if_neg heq]
    have hex : ∃ j : Fin d, (j.val < k₁ ∧ ¬ j.val < k₂) ∨ (¬ j.val < k₁ ∧ j.val < k₂) := by
      rcases lt_or_gt_of_ne heq with h | h
      · exact ⟨⟨k₁, lt_of_lt_of_le h hk₂⟩, Or.inr ⟨by simp, h⟩⟩
      · exact ⟨⟨k₂, lt_of_lt_of_le h hk₁⟩, Or.inl ⟨h, by simp⟩⟩
    rcases hex with ⟨j₀, hj₀⟩
    have hzero :
        (if j₀.val < k₁ then bitSign true else 1) * (if j₀.val < k₂ then bitSign true else 1) +
        (if j₀.val < k₁ then bitSign false else 1) * (if j₀.val < k₂ then bitSign false else 1) = 0 := by
      rcases hj₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, bitSign]
    rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hzero, mul_zero]

/-- Coupled staircase network `f_w(x) = ∑_k p_k(w) χ_{[k+1]}(x)`. -/
def stairNet {K d : ℕ} (w : Fin K → ℝ) (x : Fin d → Bool) : ℝ :=
  ∑ k : Fin K, prefixProdW w k.val * stairChi (k.val + 1) x

/-- Staircase target `f*_α(x) = ∑_k α_k χ_{[k+1]}(x)`. -/
def stairTarget {K d : ℕ} (α : Fin K → ℝ) (x : Fin d → Bool) : ℝ :=
  ∑ k : Fin K, α k * stairChi (k.val + 1) x

/-- Reduced population MSE loss `(1/2) ∑_k (p_k(w) - α_k)²`. -/
noncomputable def staircaseLoss {K : ℕ} (α w : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin K, (prefixProdW w k.val - α k) ^ 2

/-- Pure leap-`K` parity population MSE loss `(1/2) (p_{K-1}(w) - a)²`. -/
noncomputable def leapLoss {K : ℕ} (a : ℝ) (w : Fin K → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (prefixProdW w (K - 1) - a) ^ 2

/-- Exact Boolean-hypercube population MSE identity for the coupled staircase (ALL `K ≤ d`). -/
theorem staircase_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (α w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (stairNet w x - stairTarget α x) ^ 2) =
      staircaseLoss α w := by
  unfold staircaseLoss
  congr 1
  have hdiff : ∀ x : Fin d → Bool,
      (stairNet w x - stairTarget α x) ^ 2 =
        ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          (prefixProdW w k₁.val - α k₁) * (prefixProdW w k₂.val - α k₂) *
            (stairChi (k₁.val + 1) x * stairChi (k₂.val + 1) x) := fun x => by
    unfold stairNet stairTarget
    rw [← Finset.sum_sub_distrib, sq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  unfold unifCube
  simp_rw [hdiff, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ k₁ : Fin K, ∑ x : Fin d → Bool,
          ∑ k₂ : Fin K, (2 : ℝ)⁻¹ ^ d *
            ((prefixProdW w k₁.val - α k₁) * (prefixProdW w k₂.val - α k₂) *
              (stairChi (k₁.val + 1) x * stairChi (k₂.val + 1) x))
      = ∑ k₁ : Fin K, ∑ k₂ : Fin K,
          (prefixProdW w k₁.val - α k₁) * (prefixProdW w k₂.val - α k₂) *
            unifCube d (fun x => stairChi (k₁.val + 1) x * stairChi (k₂.val + 1) x) := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        unfold unifCube
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ k₁ : Fin K, (prefixProdW w k₁.val - α k₁) ^ 2 := by
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.sum_eq_single k₁]
        · rw [unifCube_stairChi_mul (Nat.succ_le_of_lt (lt_of_lt_of_le k₁.isLt hKd))
            (Nat.succ_le_of_lt (lt_of_lt_of_le k₁.isLt hKd))]
          simp [sq]
        · intro k₂ _ hk
          rw [unifCube_stairChi_mul (Nat.succ_le_of_lt (lt_of_lt_of_le k₁.isLt hKd))
            (Nat.succ_le_of_lt (lt_of_lt_of_le k₂.isLt hKd))]
          have hne : k₁.val + 1 ≠ k₂.val + 1 := fun h => hk (Fin.ext (by omega)).symm
          rw [if_neg hne, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k₁) h

/-- Exact Boolean-hypercube population MSE identity for pure leap-`K` parity (ALL `1 ≤ K ≤ d`). -/
theorem leap_pop_loss_exact {K d : ℕ} (hKd : K ≤ d) (a : ℝ) (w : Fin K → ℝ) :
    (1 / 2 : ℝ) * unifCube d (fun x => (prefixProdW w (K - 1) * stairChi K x - a * stairChi K x) ^ 2) =
      leapLoss a w := by
  unfold leapLoss
  congr 1
  have hfun : ∀ x : Fin d → Bool,
      (prefixProdW w (K - 1) * stairChi K x - a * stairChi K x) ^ 2 =
        (prefixProdW w (K - 1) - a) ^ 2 * (stairChi K x * stairChi K x) := fun x => by ring
  unfold unifCube
  simp_rw [hfun, ← Finset.mul_sum]
  rw [show (2 : ℝ)⁻¹ ^ d * ((prefixProdW w (K - 1) - a) ^ 2 *
        ∑ x : Fin d → Bool, stairChi K x * stairChi K x) =
      (prefixProdW w (K - 1) - a) ^ 2 *
        unifCube d (fun x => stairChi K x * stairChi K x) by unfold unifCube; ring]
  rw [unifCube_stairChi_mul hKd hKd]
  simp

/-- Factorization of `prefixProdW` around index `i`: for `i ≤ m`, `p_m = w_i * prodExcept w m i`. -/
lemma prefixProdW_eq_mul_except {K : ℕ} (w : Fin K → ℝ) {m : ℕ} {i : Fin K} (hi : i.val ≤ m) :
    prefixProdW w m = w i * prodExcept w m i := by
  unfold prefixProdW prodExcept
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, and_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  simp [hne]

/-- Updating `w_i` leaves `prefixProdW w m` unchanged for `m < i`. -/
lemma prefixProdW_update_of_lt {K : ℕ} (w : Fin K → ℝ) {m : ℕ} {i : Fin K} (hm : m < i.val) (s : ℝ) :
    prefixProdW (Function.update w i s) m = prefixProdW w m := by
  unfold prefixProdW
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j.val ≤ m
  · have hne : j ≠ i := fun heq => by subst heq; omega
    simp [h, hne, Function.update]
  · simp [h]

/-- Exact negative gradient component of `staircaseLoss` w.r.t. `w_i`:
`g_i = ∑_{m ≥ i} (α_m - p_m(w)) prodExcept w m i`. -/
def stairNegGrad {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) : ℝ :=
  ∑ m : Fin K, if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0

/-- Exact `HasDerivAt` gradient of `staircaseLoss` w.r.t. every coordinate `w_i`. -/
theorem hasDerivAt_staircaseLoss {K : ℕ} (α w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => staircaseLoss α (Function.update w i s)) (-(stairNegGrad α w i)) (w i) := by
  unfold staircaseLoss
  have hterm : ∀ m : Fin K,
      HasDerivAt (fun s => (prefixProdW (Function.update w i s) m.val - α m) ^ 2)
        (if i.val ≤ m.val then
          2 * (prefixProdW w m.val - α m) * prodExcept w m.val i else 0) (w i) := fun m => by
    by_cases h : i.val ≤ m.val
    · simp only [h, ↓reduceIte]
      have hfun : (fun s => (prefixProdW (Function.update w i s) m.val - α m) ^ 2) =
          fun s => (s * prodExcept w m.val i - α m) ^ 2 := by
        ext s; congr 2
        rw [prefixProdW_eq_mul_except _ h, Function.update_self]
        congr 1; unfold prodExcept
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hjm : j.val ≤ m.val <;> by_cases hji : j = i <;> simp [hjm, hji, Function.update]
      rw [hfun]
      have hd := (((hasDerivAt_id (w i)).mul_const (prodExcept w m.val i)).sub_const (α m)).pow 2
      refine hd.congr_deriv ?_
      simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      rw [← prefixProdW_eq_mul_except w h]; ring
    · simp only [h, ↓reduceIte]
      have hfun : (fun s => (prefixProdW (Function.update w i s) m.val - α m) ^ 2) =
          fun _ => (prefixProdW w m.val - α m) ^ 2 := by
        ext s; rw [prefixProdW_update_of_lt w (lt_of_not_ge h) s]
      rw [hfun]; exact hasDerivAt_const _ _
  have hsum : HasDerivAt (fun s => ∑ m : Fin K, (prefixProdW (Function.update w i s) m.val - α m) ^ 2)
      (∑ m : Fin K, if i.val ≤ m.val then
        2 * (prefixProdW w m.val - α m) * prodExcept w m.val i else 0) (w i) :=
    HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hterm m
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  unfold stairNegGrad
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases h : i.val ≤ m.val <;> (simp [h]; try ring)

/-- Exact `HasDerivAt` gradient of `leapLoss` w.r.t. every coordinate `w_i` (`1 ≤ K`). -/
theorem hasDerivAt_leapLoss {K : ℕ} (hK : 1 ≤ K) (a : ℝ) (w : Fin K → ℝ) (i : Fin K) :
    HasDerivAt (fun s => leapLoss a (Function.update w i s))
      (-((a - prefixProdW w (K - 1)) * prodExcept w (K - 1) i)) (w i) := by
  have hi : i.val ≤ K - 1 := by omega
  have hfun : (fun s => leapLoss a (Function.update w i s)) =
      fun s => (1 / 2 : ℝ) * (s * prodExcept w (K - 1) i - a) ^ 2 := by
    ext s; unfold leapLoss; congr 3
    rw [prefixProdW_eq_mul_except _ hi, Function.update_self]
    congr 1; unfold prodExcept
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjm : j.val ≤ K - 1 <;> by_cases hji : j = i <;> simp [hjm, hji, Function.update]
  rw [hfun]
  have hd := ((((hasDerivAt_id (w i)).mul_const (prodExcept w (K - 1) i)).sub_const a).pow 2).const_mul (1 / 2 : ℝ)
  refine hd.congr_deriv ?_
  simp only [id_eq, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  rw [← prefixProdW_eq_mul_except w hi]; ring

/-! ### 2. Exact Causal Wavefront vs. Leap-`K` Zero Trap & `Ω(ε^{-(K-2)})` Saddle Lower Bound -/

/-- One simultaneous full-batch GD step on `staircaseLoss`. -/
def stairGD {K : ℕ} (η : ℝ) (α w : Fin K → ℝ) : Fin K → ℝ :=
  fun i => w i + η * stairNegGrad α w i

/-- One simultaneous full-batch GD step on `leapLoss`. -/
def leapGD {K : ℕ} (η a : ℝ) (w : Fin K → ℝ) : Fin K → ℝ :=
  fun i => w i + η * ((a - prefixProdW w (K - 1)) * prodExcept w (K - 1) i)

/-- **D38 Theorem 2a (Exact Causal Staircase Wavefront Activation from Exact Zero `w⁽⁰⁾ = 0`)**:
For ANY `K : ℕ`, targets `α : Fin K → ℝ`, and `0 < η`:
1. **Exact causal delay**: for ALL `t : ℕ` and `i : Fin K`, `t ≤ i.val → (stairGD η α)^[t] 0 i = 0`;
2. **Strict sequential activation**: whenever residuals stay positive during the first `K` steps,
   `0 < (stairGD η α)^[t] 0 i ↔ i.val < t` for ALL `t ≤ K` and ALL `i : Fin K`! -/
theorem staircase_exact_wavefront_separation {K : ℕ} {η : ℝ} {α : Fin K → ℝ}
    (hη : 0 < η) :
    (∀ t : ℕ, ∀ i : Fin K, t ≤ i.val → (stairGD η α)^[t] 0 i = 0) ∧
    ((∀ t : ℕ, t < K → ∀ m : Fin K, prefixProdW ((stairGD η α)^[t] 0) m.val < α m) →
      ∀ t : ℕ, t ≤ K → ∀ i : Fin K,
        0 ≤ (stairGD η α)^[t] 0 i ∧ (i.val < t → 0 < (stairGD η α)^[t] 0 i)) := by
  have hzero_exc : ∀ (w : Fin K → ℝ) (i m : Fin K),
      (∀ j : Fin K, i.val ≤ j.val → w j = 0) →
      i.val < m.val → prodExcept w m.val i = 0 := by
    intro w i m hw him
    unfold prodExcept
    have hne : m ≠ i := fun h => by subst h; omega
    exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hne, hw m him.le])
  have hdelay : ∀ t : ℕ, ∀ i : Fin K, t ≤ i.val → (stairGD η α)^[t] 0 i = 0 := by
    intro t
    induction t with
    | zero => intro i _; rfl
    | succ t ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      change (stairGD η α)^[t] 0 i + η * stairNegGrad α ((stairGD η α)^[t] 0) i = 0
      rw [ih i (by omega), zero_add]
      unfold stairNegGrad
      have hsum0 : ∑ m : Fin K,
          (if i.val ≤ m.val then (α m - prefixProdW ((stairGD η α)^[t] 0) m.val) *
            prodExcept ((stairGD η α)^[t] 0) m.val i else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases h : i.val ≤ m.val
        · simp only [h, ↓reduceIte]
          by_cases heq : i.val = m.val
          · let j₀ : Fin K := ⟨i.val - 1, by omega⟩
            have hj_cond : j₀.val ≤ m.val ∧ j₀ ≠ i := by
              refine ⟨by dsimp [j₀]; omega, fun he => ?_⟩
              have := congrArg Fin.val he; dsimp [j₀] at this; omega
            have hpe : prodExcept ((stairGD η α)^[t] 0) m.val i = 0 := by
              unfold prodExcept
              exact Finset.prod_eq_zero (Finset.mem_univ j₀)
                (by simp [hj_cond, ih j₀ (by dsimp [j₀]; omega)])
            rw [hpe, mul_zero]
          · rw [hzero_exc ((stairGD η α)^[t] 0) i m (fun j hj => ih j (by omega))
              (lt_of_le_of_ne h heq), mul_zero]
        · simp [h]
      rw [hsum0, mul_zero]
  refine ⟨hdelay, ?_⟩
  intro hres t ht
  induction t with
  | zero => intro i; exact ⟨le_rfl, fun h => by omega⟩
  | succ t ih =>
    have ih' := ih (by omega)
    intro i
    rw [Function.iterate_succ_apply']
    change 0 ≤ (stairGD η α)^[t] 0 i + η * stairNegGrad α ((stairGD η α)^[t] 0) i ∧
      (i.val < t + 1 → 0 < (stairGD η α)^[t] 0 i + η * stairNegGrad α ((stairGD η α)^[t] 0) i)
    unfold stairNegGrad
    have hgrad_nn : 0 ≤ ∑ m : Fin K,
        if i.val ≤ m.val then (α m - prefixProdW ((stairGD η α)^[t] 0) m.val) *
          prodExcept ((stairGD η α)^[t] 0) m.val i else 0 := by
      refine Finset.sum_nonneg fun m _ => ?_
      by_cases h : i.val ≤ m.val
      · simp only [h, ↓reduceIte]
        exact mul_nonneg (by linarith [hres t (by omega) m])
          (Finset.prod_nonneg fun j _ => by split_ifs <;> [exact (ih' j).1; exact zero_le_one])
      · simp [h]
    refine ⟨add_nonneg (ih' i).1 (mul_nonneg hη.le hgrad_nn), fun hilt => ?_⟩
    by_cases hold : i.val < t
    · exact add_pos_of_pos_of_nonneg ((ih' i).2 hold) (mul_nonneg hη.le hgrad_nn)
    · have hterm_pos : 0 < (α i - prefixProdW ((stairGD η α)^[t] 0) i.val) *
          prodExcept ((stairGD η α)^[t] 0) i.val i := by
        have hr : 0 < α i - prefixProdW ((stairGD η α)^[t] 0) i.val := by linarith [hres t (by omega) i]
        have hp : 0 < prodExcept ((stairGD η α)^[t] 0) i.val i :=
          Finset.prod_pos fun j _ => by
            split_ifs with hj
            · have hne : j.val ≠ i.val := fun he => hj.2 (Fin.ext he)
              exact (ih' j).2 (by omega)
            · exact one_pos
        exact mul_pos hr hp
      have hsum_pos : 0 < ∑ m : Fin K,
          if i.val ≤ m.val then (α m - prefixProdW ((stairGD η α)^[t] 0) m.val) *
            prodExcept ((stairGD η α)^[t] 0) m.val i else 0 := by
        have hle := Finset.single_le_sum (f := fun m : Fin K =>
          if i.val ≤ m.val then (α m - prefixProdW ((stairGD η α)^[t] 0) m.val) *
            prodExcept ((stairGD η α)^[t] 0) m.val i else 0) (fun m _ => by
          by_cases h : i.val ≤ m.val
          · simp only [h, ↓reduceIte]
            exact mul_nonneg (by linarith [hres t (by omega) m])
              (Finset.prod_nonneg fun j _ => by split_ifs <;> [exact (ih' j).1; exact zero_le_one])
          · simp [h]) (Finset.mem_univ i)
        simp only [le_refl, ↓reduceIte] at hle
        exact lt_of_lt_of_le hterm_pos hle
      exact add_pos_of_nonneg_of_pos (ih' i).1 (mul_pos hη hsum_pos)

/-- **D38 Theorem 2b (Pure Leap-`K` Parity Permanent Zero Trap, ALL `K ≥ 2`)**:
Starting from `w⁽⁰⁾ = 0`, simultaneous GD on pure leap-`K` parity stays at `0` forever! -/
theorem leap_zero_trap {K : ℕ} (hK : 2 ≤ K) (η a : ℝ) :
    ∀ t : ℕ, (leapGD (K := K) η a)^[t] 0 = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext i
    unfold leapGD
    have hpe : prodExcept (0 : Fin K → ℝ) (K - 1) i = 0 := by
      let j₀ : Fin K := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hne : j₀ ≠ i := by
        dsimp only [j₀]; by_cases h : i.val = 0
        · simp only [h, ↓reduceIte]; intro he; have hv : (1 : ℕ) = i.val := congrArg Fin.val he; omega
        · simp only [if_neg h]; intro he; have := congrArg Fin.val he; exact h this.symm
      have hj_le : j₀.val ≤ K - 1 := by
        dsimp only [j₀]; by_cases h : i.val = 0 <;> (simp [h]; try omega)
      unfold prodExcept
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj_le, hne])
    simp [hpe]

/-- Elementary Bernoulli reverse-power bound: `(1 + δ)^m * (1 - m δ) ≤ 1` for ALL `m : ℕ, δ ≥ 0`. -/
private lemma bernoulli_inv_pow_step (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 + δ) ^ m * (1 - (m : ℝ) * δ) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (1 + δ) * (1 - ((m + 1 : ℕ) : ℝ) * δ) ≤ 1 - (m : ℝ) * δ := by
      push_cast; nlinarith [sq_nonneg δ]
    calc (1 + δ) ^ (m + 1) * (1 - ((m + 1 : ℕ) : ℝ) * δ)
        = (1 + δ) ^ m * ((1 + δ) * (1 - ((m + 1 : ℕ) : ℝ) * δ)) := by ring
      _ ≤ (1 + δ) ^ m * (1 - (m : ℝ) * δ) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := ih

/-- **D38 Theorem 2c (Exact `Ω(ε^{-(K-2)})` Power-Law Saddle Lower Bound for Pure Leap-`K` GD)**:
For ALL `K ≥ 3`, `0 < ε < 1/2`, `0 < η ≤ 1 / K`, on the symmetric slice `u_{t+1} = u_t + η (1 - u_t^K) u_t^{K-1}`:
to reach even `u_T ≥ 1/2`, ANY discrete GD trajectory requires
`T ≥ (ε^{-(K-2)} - 2^{K-2}) / ((K - 2) η)` steps! -/
theorem leap_gd_powerlaw_saddle_lower {K : ℕ} (hK : 3 ≤ K) {η ε : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / (K : ℝ)) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    let m := K - 2
    let step := fun u : ℝ => u + η * (1 - u ^ K) * u ^ (K - 1)
    ∀ T : ℕ, (1 / 2 : ℝ) ≤ step^[T] ε →
      ((ε ^ m)⁻¹ - (2 : ℝ) ^ m) / ((m : ℝ) * η) ≤ (T : ℝ) := by
  intro m step T hT
  have hm_pos : 1 ≤ m := by omega
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_pos : ∀ u : ℝ, 0 < u → u ≤ 1 → 0 < step u := fun u hu hle => by
    dsimp only [step]
    have hp : u ^ K ≤ 1 := pow_le_one₀ hu.le hle
    have hnn : 0 ≤ η * (1 - u ^ K) * u ^ (K - 1) :=
      mul_nonneg (mul_nonneg hη.le (by linarith)) (pow_pos hu (K - 1)).le
    linarith
  have hstep_inv : ∀ u : ℝ, 0 < u → u < 1 / 2 →
      (u ^ m)⁻¹ - (m : ℝ) * η ≤ (step u ^ m)⁻¹ := fun u hu hlt => by
    have hδ_nn : 0 ≤ η * u ^ m := by positivity
    have hup : step u ≤ u * (1 + η * u ^ m) := by
      dsimp only [step]
      have h1 : 1 - u ^ K ≤ 1 := by linarith [pow_pos hu K]
      have hpow_eq : u ^ (K - 1) = u * u ^ m := by
        rw [show K - 1 = m + 1 by omega, pow_succ']
      rw [hpow_eq]
      have hle : η * (1 - u ^ K) * (u * u ^ m) ≤ η * 1 * (u * u ^ m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hη.le) (by positivity)
      linarith
    have hpow_le : step u ^ m ≤ u ^ m * (1 + η * u ^ m) ^ m := by
      have := pow_le_pow_left₀ (hstep_pos u hu (by linarith)).le hup m
      rwa [mul_pow] at this
    have hbern := bernoulli_inv_pow_step m hδ_nn
    have hcoef_pos : 0 < 1 - (m : ℝ) * (η * u ^ m) := by
      have hum_lt1 : u ^ m < 1 := pow_lt_one₀ hu.le (by linarith) (by omega)
      have hmη_le : (m : ℝ) * η ≤ 1 := by
        have hmK : (m : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
        calc (m : ℝ) * η ≤ (K : ℝ) * (1 / (K : ℝ)) := by gcongr
          _ = 1 := by field_simp [(Nat.cast_pos.mpr (by omega : 0 < K)).ne']
      nlinarith
    have hmul : step u ^ m * (1 - (m : ℝ) * η * u ^ m) ≤ u ^ m := by
      calc step u ^ m * (1 - (m : ℝ) * η * u ^ m)
          ≤ u ^ m * (1 + η * u ^ m) ^ m * (1 - (m : ℝ) * (η * u ^ m)) := by
            rw [show (m : ℝ) * η * u ^ m = (m : ℝ) * (η * u ^ m) by ring]
            exact mul_le_mul_of_nonneg_right hpow_le hcoef_pos.le
        _ = u ^ m * ((1 + η * u ^ m) ^ m * (1 - (m : ℝ) * (η * u ^ m))) := by ring
        _ ≤ u ^ m * 1 := mul_le_mul_of_nonneg_left hbern (pow_pos hu m).le
        _ = u ^ m := mul_one _
    have hsu_pos : 0 < step u ^ m := pow_pos (hstep_pos u hu (by linarith)) m
    have hum_pos : 0 < u ^ m := pow_pos hu m
    rw [show (u ^ m)⁻¹ - (m : ℝ) * η = (1 - (m : ℝ) * η * u ^ m) / u ^ m by
      field_simp [hum_pos.ne']]
    rw [div_le_iff₀ hum_pos]
    have := mul_le_mul_of_nonneg_right hmul (inv_pos.mpr hsu_pos).le
    rw [show step u ^ m * (1 - (m : ℝ) * η * u ^ m) * (step u ^ m)⁻¹ =
        1 - (m : ℝ) * η * u ^ m by field_simp [hsu_pos.ne']] at this
    calc 1 - (m : ℝ) * η * u ^ m ≤ u ^ m * (step u ^ m)⁻¹ := this
      _ = (step u ^ m)⁻¹ * u ^ m := by ring
  have hfirst : ∃ t₀ : ℕ, t₀ ≤ T ∧ (1 / 2 : ℝ) ≤ step^[t₀] ε ∧
      ∀ k : ℕ, k < t₀ → 0 < step^[k] ε ∧ step^[k] ε < 1 / 2 := by
    classical
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) ≤ step^[n] ε := ⟨T, hT⟩
    refine ⟨Nat.find hex, Nat.find_min' hex hT, Nat.find_spec hex, fun k hk => ?_⟩
    induction k with
    | zero => exact ⟨hε0, hε1⟩
    | succ k ih =>
      have hk' := ih (by omega)
      exact ⟨by rw [Function.iterate_succ_apply']; exact hstep_pos _ hk'.1 (by linarith),
        lt_of_not_ge (Nat.find_min hex hk)⟩
  rcases hfirst with ⟨t₀, ht₀_le, ht₀_ge, hprev⟩
  have hinv_t₀ : (ε ^ m)⁻¹ - (t₀ : ℝ) * ((m : ℝ) * η) ≤ (step^[t₀] ε ^ m)⁻¹ := by
    clear ht₀_le ht₀_ge
    induction t₀ with
    | zero => simp
    | succ n ih =>
      have hpr := hprev n (Nat.lt_succ_self n)
      have h1 := ih (fun k hk => hprev k (Nat.lt_succ_of_lt hk))
      have h2 := hstep_inv (step^[n] ε) hpr.1 hpr.2
      rw [Function.iterate_succ_apply']
      push_cast; linarith
  have hpow_ge : ((1 / 2 : ℝ) ^ m) ≤ step^[t₀] ε ^ m :=
    pow_le_pow_left₀ (by norm_num) ht₀_ge m
  have hinv_le : (step^[t₀] ε ^ m)⁻¹ ≤ (2 : ℝ) ^ m := by
    calc (step^[t₀] ε ^ m)⁻¹ ≤ ((1 / 2 : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hpow_ge
      _ = (2 : ℝ) ^ m := by rw [one_div, inv_pow, inv_inv]
  have hle_t₀ : ((ε ^ m)⁻¹ - (2 : ℝ) ^ m) / ((m : ℝ) * η) ≤ (t₀ : ℝ) := by
    rw [div_le_iff₀ (mul_pos hm_rpos hη)]; linarith
  exact hle_t₀.trans (Nat.cast_le.mpr ht₀_le)

/-! ### 3. Lower-Triangular Jacobian, Global Staircase PL Inequality & Exponential Decay -/

/-- **D38 Theorem 3a (Global Staircase PL Inequality on Any Active Positive Box `[δ, M]^K`)**:
Because `∂p_m / ∂w_i` is **lower triangular** with diagonal `p_{i-1} ≥ δ^i`, reverse strong
induction yields an explicit constant `C(K, δ, M) > 0` with
`staircaseLoss α w ≤ C * ∑_i (stairNegGrad α w i)²` for ALL `K, α` and ALL `w ∈ [δ, M]^K`! -/
theorem staircase_pl_inequality {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : Fin K → ℝ}
    (hw_lo : ∀ i : Fin K, δ ≤ w i) (hw_hi : ∀ i : Fin K, w i ≤ M) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    staircaseLoss α w ≤ C * ∑ i : Fin K, stairNegGrad α w i ^ 2 := by
  intro B D A C
  have hM_pos : 0 < M := lt_of_lt_of_le hδ hδM
  have hB_ge1 : 1 ≤ B := one_le_pow₀ (by linarith)
  have hD_ge1 : 1 ≤ D := le_max_left 1 δ⁻¹
  have hA_ge1 : 1 ≤ A := by
    dsimp only [A]
    have h1 : 1 ≤ D ^ K := one_le_pow₀ hD_ge1
    have h2 : 1 ≤ 1 + (K : ℝ) * B := by linarith [mul_nonneg (Nat.cast_nonneg K) (by linarith : 0 ≤ B)]
    nlinarith
  have hpe_nn : ∀ (m : ℕ) (i : Fin K), 0 ≤ prodExcept w m i := fun m i =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith [hw_lo j]
  have hpe_le : ∀ (m : ℕ) (i : Fin K), prodExcept w m i ≤ B := fun m i => by
    unfold prodExcept
    calc ∏ j : Fin K, (if j.val ≤ m ∧ j ≠ i then w j else 1)
        ≤ ∏ _j : Fin K, (1 + M) := Finset.prod_le_prod
          (fun j _ => by split_ifs <;> linarith [hw_lo j])
          (fun j _ => by split_ifs <;> linarith [hw_hi j, hM_pos.le])
      _ = B := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpe_diag_ge : ∀ (i : Fin K), δ ^ i.val ≤ prodExcept w i.val i := fun i => by
    unfold prodExcept
    have hcard : (Finset.univ.filter (fun j : Fin K => j.val ≤ i.val ∧ j ≠ i)).card = i.val := by
      have heq : Finset.univ.filter (fun j : Fin K => j.val ≤ i.val ∧ j ≠ i) =
          Finset.univ.filter (fun j : Fin K => j.val < i.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 (fun hv => h2 (Fin.ext hv)),
          fun h => ⟨h.le, fun he => by subst he; omega⟩⟩
      rw [heq]
      have hbij : (Finset.univ.filter (fun j : Fin K => j.val < i.val)).card =
          (Finset.range i.val).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · intro j₁ _ j₂ _ he; exact Fin.ext he
        · intro n hn; have hn' := Finset.mem_range.mp hn
          exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    calc δ ^ i.val = ∏ j : Fin K, (if j.val ≤ i.val ∧ j ≠ i then δ else 1) := by
          symm
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
      _ ≤ ∏ j : Fin K, (if j.val ≤ i.val ∧ j ≠ i then w j else 1) :=
          Finset.prod_le_prod (fun j _ => by split_ifs <;> linarith)
            (fun j _ => by split_ifs <;> linarith [hw_lo j])
  have hpe_diag_inv : ∀ (i : Fin K), (prodExcept w i.val i)⁻¹ ≤ D ^ K := fun i => by
    calc (prodExcept w i.val i)⁻¹ ≤ (δ ^ i.val)⁻¹ := inv_anti₀ (pow_pos hδ i.val) (hpe_diag_ge i)
      _ = δ⁻¹ ^ i.val := (inv_pow δ i.val).symm
      _ ≤ D ^ i.val := pow_le_pow_left₀ (inv_pos.mpr hδ).le (le_max_right 1 δ⁻¹) i.val
      _ ≤ D ^ K := pow_le_pow_right₀ hD_ge1 i.isLt.le
  set S := ∑ i : Fin K, stairNegGrad α w i ^ 2
  set G := Real.sqrt S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg S
  have hgi_le : ∀ i : Fin K, |stairNegGrad α w i| ≤ G := fun i => by
    have hsq : stairNegGrad α w i ^ 2 ≤ S :=
      Finset.single_le_sum (fun j _ => sq_nonneg (stairNegGrad α w j)) (Finset.mem_univ i)
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hres_bd : ∀ d : ℕ, ∀ i : Fin K, K - 1 - i.val = d →
      |α i - prefixProdW w i.val| ≤ A ^ (d + 1) * G := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro i hi_eq
      have hsplit : stairNegGrad α w i =
          (α i - prefixProdW w i.val) * prodExcept w i.val i +
          ∑ m : Fin K, if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0 := by
        unfold stairNegGrad
        have : ∀ m : Fin K,
            (if i.val ≤ m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0) =
            (if m = i then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0) +
            (if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0) := fun m => by
          by_cases he : m = i
          · subst he; simp
          · have hne : m.val ≠ i.val := fun hv => he (Fin.ext hv)
            by_cases hle : i.val ≤ m.val
            · have hlt : i.val < m.val := lt_of_le_of_ne hle hne.symm
              simp [he, hle, hlt]
            · have hnot : ¬ i.val < m.val := fun h => hle h.le
              simp [he, hle, hnot]
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
        simp
      have htail : |∑ m : Fin K,
            if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0| ≤
          (K : ℝ) * B * A ^ d * G := by
        calc |∑ m : Fin K,
              if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0|
            ≤ ∑ m : Fin K,
              |if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin K, B * A ^ d * G := by
              refine Finset.sum_le_sum fun m _ => ?_
              by_cases hlt : i.val < m.val
              · simp only [hlt, ↓reduceIte, abs_mul, abs_of_nonneg (hpe_nn m.val i)]
                have hdm : K - 1 - m.val < d := by omega
                have hih := ih (K - 1 - m.val) hdm m rfl
                have hexp : K - 1 - m.val + 1 ≤ d := by omega
                have hpow : A ^ (K - 1 - m.val + 1) ≤ A ^ d := pow_le_pow_right₀ hA_ge1 hexp
                calc |α m - prefixProdW w m.val| * prodExcept w m.val i
                    ≤ (A ^ (K - 1 - m.val + 1) * G) * B :=
                      mul_le_mul hih (hpe_le m.val i) (hpe_nn m.val i) (by positivity)
                  _ ≤ (A ^ d * G) * B := by gcongr
                  _ = B * A ^ d * G := by ring
              · simp only [hlt, ↓reduceIte, abs_zero]; positivity
          _ = (K : ℝ) * B * A ^ d * G := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hdiag_pos : 0 < prodExcept w i.val i := lt_of_lt_of_le (pow_pos hδ i.val) (hpe_diag_ge i)
      have hmul_bd : |α i - prefixProdW w i.val| * prodExcept w i.val i ≤
          (1 + (K : ℝ) * B) * A ^ d * G := by
        have htri : (α i - prefixProdW w i.val) * prodExcept w i.val i =
            stairNegGrad α w i - ∑ m : Fin K,
              if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0 := by
          linarith
        have h1 : |(α i - prefixProdW w i.val) * prodExcept w i.val i| ≤
            |stairNegGrad α w i| + |∑ m : Fin K,
              if i.val < m.val then (α m - prefixProdW w m.val) * prodExcept w m.val i else 0| := by
          rw [htri]; exact abs_sub _ _
        rw [abs_mul, abs_of_pos hdiag_pos] at h1
        have hAd_ge1 : 1 ≤ A ^ d := one_le_pow₀ hA_ge1
        linarith [hgi_le i, htail, mul_le_mul_of_nonneg_right hAd_ge1 hG_nn]
      calc |α i - prefixProdW w i.val|
          = (|α i - prefixProdW w i.val| * prodExcept w i.val i) * (prodExcept w i.val i)⁻¹ := by
            field_simp [hdiag_pos.ne']
        _ ≤ ((1 + (K : ℝ) * B) * A ^ d * G) * D ^ K :=
            mul_le_mul hmul_bd (hpe_diag_inv i) (inv_pos.mpr hdiag_pos).le (by positivity)
        _ = A ^ (d + 1) * G := by dsimp only [A]; rw [pow_succ']; ring
  unfold staircaseLoss
  calc (1 / 2 : ℝ) * ∑ i : Fin K, (prefixProdW w i.val - α i) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ i : Fin K, A ^ (2 * (K - i.val)) * S := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        have hbd := hres_bd (K - 1 - i.val) i rfl
        have hexp : K - 1 - i.val + 1 = K - i.val := by omega
        rw [hexp] at hbd
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
        rw [sq_abs, mul_pow, Real.sq_sqrt hS_nn, ← pow_mul, mul_comm (K - i.val) 2] at hsq
        linarith [show (prefixProdW w i.val - α i) ^ 2 = (α i - prefixProdW w i.val) ^ 2 by ring]
    _ = C * S := by
        dsimp only [C]; rw [← Finset.sum_mul]; ring

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {t : ℝ}
    (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) t) :
    HasDerivAt (fun x => ∏ j ∈ s, f j x)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hmul := hfa.mul hfs
    change HasDerivAt (fun x => f a x * ∏ j ∈ s, f j x) _ t at hmul
    have hfn : (fun x => f a x * ∏ j ∈ s, f j x) = fun x => ∏ j ∈ insert a s, f j x := by
      ext x; rw [Finset.prod_insert ha]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    have her : (insert a s).erase i = insert a (s.erase i) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨hxi, rfl | hxs⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxi, hxs⟩
      · rintro (rfl | ⟨hxi, hxs⟩)
        · exact ⟨hne, Or.inl rfl⟩
        · exact ⟨hxi, Or.inr hxs⟩
    rw [her, Finset.prod_insert (by simp [ha])]
    ring

/-- **D38 Theorem 3b (Continuous Gradient-Flow Exponential Decay on Any Active Box `[δ, M]^K`)**:
Along any differentiable gradient-flow trajectory remaining in `[δ, M]^K` for `t ≥ 0`,
`staircaseLoss α (w t) ≤ e^{-t / C} * staircaseLoss α (w 0)`! -/
theorem staircase_active_exp_decay {K : ℕ} (α : Fin K → ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hδM : δ ≤ M) {w : ℝ → Fin K → ℝ}
    (hflow : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, HasDerivAt (fun s => w s i) (stairNegGrad α (w t) i) t)
    (hw_lo : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, δ ≤ w t i)
    (hw_hi : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin K, w t i ≤ M)
    (hK : 1 ≤ K) :
    let B := (1 + M) ^ K
    let D := max 1 δ⁻¹
    let A := D ^ K * (1 + (K : ℝ) * B)
    let C := (1 / 2 : ℝ) * ∑ j : Fin K, A ^ (2 * (K - j.val))
    ∀ t : ℝ, 0 ≤ t → staircaseLoss α (w t) ≤ Real.exp (-(1 / C) * t) * staircaseLoss α (w 0) := by
  intro B D A C
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hD_ge1 : 1 ≤ D := le_max_left 1 δ⁻¹
    have hB_ge1 : 1 ≤ B := one_le_pow₀ (by linarith [lt_of_lt_of_le hδ hδM])
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hsum_pos : 0 < ∑ j : Fin K, A ^ (2 * (K - j.val)) :=
      Finset.sum_pos (fun _ _ => pow_pos hA_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    linarith
  have hL_deriv : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s => staircaseLoss α (w s)) (-(∑ i : Fin K, stairNegGrad α (w t) i ^ 2)) t := by
    intro t ht
    unfold staircaseLoss
    have hp_deriv : ∀ m : Fin K,
        HasDerivAt (fun s => prefixProdW (w s) m.val)
          (∑ i : Fin K, if i.val ≤ m.val then stairNegGrad α (w t) i * prodExcept (w t) m.val i else 0) t := by
      intro m
      unfold prefixProdW
      have hf : ∀ j : Fin K, HasDerivAt (fun s => if j.val ≤ m.val then w s j else 1)
          (if j.val ≤ m.val then stairNegGrad α (w t) j else 0) t := fun j => by
        by_cases hj : j.val ≤ m.val
        · simp only [hj, ↓reduceIte]; exact hflow t ht j
        · simp only [hj, ↓reduceIte]; exact hasDerivAt_const _ _
      have hprod := hasDerivAt_finset_prod Finset.univ fun j _ => hf j
      refine hprod.congr_deriv ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val ≤ m.val
      · simp only [hi, ↓reduceIte]
        congr 1; unfold prodExcept
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        by_cases hjm : j.val ≤ m.val <;> simp [hjm, hji]
      · simp [hi]
    have hsq_deriv : ∀ m : Fin K,
        HasDerivAt (fun s => (prefixProdW (w s) m.val - α m) ^ 2)
          (2 * (prefixProdW (w t) m.val - α m) *
            ∑ i : Fin K, if i.val ≤ m.val then stairNegGrad α (w t) i * prodExcept (w t) m.val i else 0) t := by
      intro m
      exact (((hp_deriv m).sub_const (α m)).pow 2).congr_deriv (by
        simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun m _ => hsq_deriv m).const_mul (1 / 2 : ℝ)
    refine hsum.congr_deriv ?_
    calc (1 / 2 : ℝ) * ∑ m : Fin K, 2 * (prefixProdW (w t) m.val - α m) *
            ∑ i : Fin K, (if i.val ≤ m.val then stairNegGrad α (w t) i * prodExcept (w t) m.val i else 0)
        = ∑ m : Fin K, ∑ i : Fin K,
            stairNegGrad α (w t) i *
              (if i.val ≤ m.val then (prefixProdW (w t) m.val - α m) * prodExcept (w t) m.val i else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : i.val ≤ m.val <;> (simp [h]; try ring)
      _ = ∑ i : Fin K, stairNegGrad α (w t) i *
            ∑ m : Fin K, (if i.val ≤ m.val then (prefixProdW (w t) m.val - α m) * prodExcept (w t) m.val i else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = -(∑ i : Fin K, stairNegGrad α (w t) i ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ∑ m : Fin K,
              (if i.val ≤ m.val then (prefixProdW (w t) m.val - α m) * prodExcept (w t) m.val i else 0) =
              -(stairNegGrad α (w t) i) := by
            unfold stairNegGrad; rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases h : i.val ≤ m.val <;> (simp [h]; try ring)
          rw [this]; ring
  let g : ℝ → ℝ := fun s => Real.exp ((1 / C) * s) * staircaseLoss α (w s)
  have hgd_le : ∀ t : ℝ, 0 ≤ t → ∃ g', HasDerivAt g g' t ∧ g' ≤ 0 := fun t ht => by
    have he : HasDerivAt (fun s => Real.exp ((1 / C) * s)) (Real.exp ((1 / C) * t) * (1 / C)) t :=
      ((hasDerivAt_id t).const_mul (1 / C)).exp.congr_deriv (by dsimp only [id_eq]; ring)
    refine ⟨_, he.mul (hL_deriv t ht), ?_⟩
    have hpl := staircase_pl_inequality α hδ hδM (hw_lo t ht) (hw_hi t ht)
    have hineq : (1 / C) * staircaseLoss α (w t) - ∑ i : Fin K, stairNegGrad α (w t) i ^ 2 ≤ 0 := by
      have : staircaseLoss α (w t) ≤ C * ∑ i : Fin K, stairNegGrad α (w t) i ^ 2 := hpl
      have hdiv : (1 / C) * staircaseLoss α (w t) ≤ ∑ i : Fin K, stairNegGrad α (w t) i ^ 2 := by
        rw [show (1 / C) * staircaseLoss α (w t) = staircaseLoss α (w t) / C by ring]
        exact (div_le_iff₀ hC_pos).mpr (by linarith)
      linarith
    have hmul := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos ((1 / C) * t)).le hineq
    linarith
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht => by rcases hgd_le t ht with ⟨_, hd, _⟩; exact hd.continuousAt.continuousWithinAt)
      (fun t ht => by rcases hgd_le t (interior_subset ht) with ⟨_, hd, _⟩; exact hd.differentiableAt.differentiableWithinAt)
      (fun t ht => by rcases hgd_le t (interior_subset ht) with ⟨_, hd, hle⟩; rwa [hd.deriv])
  intro t ht
  have hle : g t ≤ g 0 := hanti (by simp) ht ht
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(1 / C) * t)).le
  rwa [← mul_assoc, ← Real.exp_add, show -(1 / C) * t + (1 / C) * t = 0 by ring,
    Real.exp_zero, one_mul] at this

/-! ### 4. End-to-End Simultaneous `K = 2` Discrete GD From Exact Zero (`w⁽⁰⁾ = (0, 0)`) -/

/-- Positively invariant trapezoid `T = {0 ≤ w₀ ≤ 5/4, 0 ≤ w₁ ≤ 1, w₀ ≤ 1 → w₁ ≤ w₀}`. -/
def InStairTrapezoid (w : Fin 2 → ℝ) : Prop :=
  0 ≤ w 0 ∧ w 0 ≤ 5 / 4 ∧ 0 ≤ w 1 ∧ w 1 ≤ 1 ∧ (w 0 ≤ 1 → w 1 ≤ w 0)

private lemma k2_negGrad_eq (w : Fin 2 → ℝ) :
    stairNegGrad (![1, 1] : Fin 2 → ℝ) w 0 = (1 - w 0) + w 1 * (1 - w 0 * w 1) ∧
    stairNegGrad (![1, 1] : Fin 2 → ℝ) w 1 = w 0 * (1 - w 0 * w 1) := by
  have hp0 : prefixProdW w 0 = w 0 := by
    unfold prefixProdW; rw [Fin.prod_univ_two]; simp
  have hp1 : prefixProdW w 1 = w 0 * w 1 := by
    unfold prefixProdW; rw [Fin.prod_univ_two]; simp
  have hpe00 : prodExcept w 0 0 = 1 := by
    unfold prodExcept; rw [Fin.prod_univ_two]; simp
  have hpe10 : prodExcept w 1 0 = w 1 := by
    unfold prodExcept; rw [Fin.prod_univ_two]; simp
  have hpe11 : prodExcept w 1 1 = w 0 := by
    unfold prodExcept; rw [Fin.prod_univ_two]; simp
  constructor
  · unfold stairNegGrad; rw [Fin.sum_univ_two]; simp [hp0, hp1, hpe00, hpe10]; ring
  · unfold stairNegGrad; rw [Fin.sum_univ_two]; simp [hp1, hpe11]; ring

private lemma k2_loss_eq (w : Fin 2 → ℝ) :
    staircaseLoss (![1, 1] : Fin 2 → ℝ) w =
      (1 / 2 : ℝ) * ((w 0 - 1) ^ 2 + (w 0 * w 1 - 1) ^ 2) := by
  have hp0 : prefixProdW w 0 = w 0 := by unfold prefixProdW; rw [Fin.prod_univ_two]; simp
  have hp1 : prefixProdW w 1 = w 0 * w 1 := by unfold prefixProdW; rw [Fin.prod_univ_two]; simp
  unfold staircaseLoss; rw [Fin.sum_univ_two]; simp [hp0, hp1]

private lemma k2_trap_step {η u0 u1 : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 8)
    (h0lo : 0 ≤ u0) (h0hi : u0 ≤ 5 / 4) (h1lo : 0 ≤ u1) (h1hi : u1 ≤ 1)
    (hord : u0 ≤ 1 → u1 ≤ u0) :
    let u0' := u0 + η * ((1 - u0) + u1 * (1 - u0 * u1))
    let u1' := u1 + η * (u0 * (1 - u0 * u1))
    0 ≤ u0' ∧ u0' ≤ 5 / 4 ∧ 0 ≤ u1' ∧ u1' ≤ 1 ∧ (u0' ≤ 1 → u1' ≤ u0') := by
  intro u0' u1'
  have hprod_nn : 0 ≤ u0 * u1 := mul_nonneg h0lo h1lo
  have hprod_le : u0 * u1 ≤ 5 / 4 := by
    calc u0 * u1 ≤ (5 / 4) * 1 := mul_le_mul h0hi h1hi h1lo (by norm_num)
      _ = 5 / 4 := mul_one _
  have h1m_ge : -(1 / 4 : ℝ) ≤ 1 - u0 * u1 := by linarith
  have h1m_le : 1 - u0 * u1 ≤ 1 := by linarith
  have hu1_neg_bd : -(1 / 4 : ℝ) ≤ u1 * (1 - u0 * u1) := by
    calc -(1 / 4 : ℝ) = 1 * (-(1 / 4)) := by ring
      _ ≤ u1 * (-(1 / 4)) := by nlinarith
      _ ≤ u1 * (1 - u0 * u1) := mul_le_mul_of_nonneg_left h1m_ge h1lo
  have hu1_pos_bd : u1 * (1 - u0 * u1) ≤ 1 := by
    calc u1 * (1 - u0 * u1) ≤ u1 * 1 := mul_le_mul_of_nonneg_left h1m_le h1lo
      _ ≤ 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 0 ≤ u0'
    dsimp only [u0']
    by_cases h : u0 ≤ 1 / 2
    · have hp_le1 : u0 * u1 ≤ 1 := by
        calc u0 * u1 ≤ (1 / 2) * 1 := mul_le_mul h h1hi h1lo (by norm_num)
          _ ≤ 1 := by norm_num
      have hg_nn : 0 ≤ (1 - u0) + u1 * (1 - u0 * u1) :=
        add_nonneg (by linarith) (mul_nonneg h1lo (by linarith))
      linarith [mul_nonneg hη.le hg_nn]
    · have hg_ge : -(1 / 2 : ℝ) ≤ (1 - u0) + u1 * (1 - u0 * u1) := by linarith
      have hmul : η * (-(1 / 2 : ℝ)) ≤ η * ((1 - u0) + u1 * (1 - u0 * u1)) :=
        mul_le_mul_of_nonneg_left hg_ge hη.le
      linarith
  · -- u0' ≤ 5/4
    dsimp only [u0']
    by_cases h : u0 ≤ 1
    · have hg_le : (1 - u0) + u1 * (1 - u0 * u1) ≤ 2 := by linarith
      have hmul : η * ((1 - u0) + u1 * (1 - u0 * u1)) ≤ η * 2 :=
        mul_le_mul_of_nonneg_left hg_le hη.le
      linarith
    · push_neg at h
      have hamgm : (u0 * u1) * (1 - u0 * u1) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (u0 * u1 - 1 / 2)]
      have hmul_le : u1 * (1 - u0 * u1) ≤ 1 / 4 := by
        by_cases hs : 0 ≤ u1 * (1 - u0 * u1)
        · have : u1 * (1 - u0 * u1) ≤ u0 * (u1 * (1 - u0 * u1)) := by
            have := mul_le_mul_of_nonneg_right h.le hs; linarith
          linarith [show u0 * (u1 * (1 - u0 * u1)) = (u0 * u1) * (1 - u0 * u1) by ring]
        · linarith
      have hg_le : (1 - u0) + u1 * (1 - u0 * u1) ≤ 5 / 4 - u0 := by linarith
      have hmul : η * ((1 - u0) + u1 * (1 - u0 * u1)) ≤ η * (5 / 4 - u0) :=
        mul_le_mul_of_nonneg_left hg_le hη.le
      have hconv : (1 - η) * (5 / 4 - u0) ≥ 0 := mul_nonneg (by linarith) (by linarith)
      linarith
  · -- 0 ≤ u1'
    dsimp only [u1']
    by_cases h : u0 * u1 ≤ 1
    · have hg_nn : 0 ≤ u0 * (1 - u0 * u1) := mul_nonneg h0lo (by linarith)
      linarith [mul_nonneg hη.le hg_nn]
    · push_neg at h
      have hu1_ge : 4 / 5 ≤ u1 := by
        by_contra hc; push_neg at hc
        have : u0 * u1 ≤ (5 / 4) * (4 / 5) :=
          mul_le_mul h0hi hc.le h1lo (by norm_num)
        linarith
      have hg_ge : -(5 / 16 : ℝ) ≤ u0 * (1 - u0 * u1) := by
        calc -(5 / 16 : ℝ) = (5 / 4) * (-(1 / 4)) := by ring
          _ ≤ u0 * (-(1 / 4)) := by nlinarith
          _ ≤ u0 * (1 - u0 * u1) := mul_le_mul_of_nonneg_left h1m_ge h0lo
      have hmul : η * (-(5 / 16 : ℝ)) ≤ η * (u0 * (1 - u0 * u1)) :=
        mul_le_mul_of_nonneg_left hg_ge hη.le
      linarith
  · -- u1' ≤ 1
    dsimp only [u1']
    by_cases h : 1 ≤ u0 * u1
    · have hg_np : u0 * (1 - u0 * u1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0lo (by linarith)
      linarith [mul_nonpos_of_nonneg_of_nonpos hη.le hg_np]
    · push_neg at h
      by_cases h1 : u0 ≤ 1
      · have hle := hord h1
        have hsq_le : u1 * u1 ≤ u0 * u1 := mul_le_mul_of_nonneg_right hle h1lo
        have h2 : 1 - u0 * u1 ≤ 2 * (1 - u1) := by nlinarith
        have hg_le : u0 * (1 - u0 * u1) ≤ 2 * (1 - u1) := by
          calc u0 * (1 - u0 * u1) ≤ 1 * (1 - u0 * u1) :=
                mul_le_mul_of_nonneg_right h1 (by linarith)
            _ = 1 - u0 * u1 := one_mul _
            _ ≤ 2 * (1 - u1) := h2
        have hmul : η * (u0 * (1 - u0 * u1)) ≤ η * (2 * (1 - u1)) :=
          mul_le_mul_of_nonneg_left hg_le hη.le
        have hrem : 0 ≤ (1 - 2 * η) * (1 - u1) := mul_nonneg (by linarith) (by linarith)
        linarith
      · push_neg at h1
        have hid : 1 - (u1 + η * (u0 * (1 - u0 * u1))) =
            (1 - u0 * u1) * (1 - η * u0) + u1 * (u0 - 1) := by ring
        have hηu0 : η * u0 ≤ 5 / 32 := by
          calc η * u0 ≤ (1 / 8) * (5 / 4) := mul_le_mul hη_le h0hi h0lo (by norm_num)
            _ = 5 / 32 := by norm_num
        have ht1 : 0 ≤ (1 - u0 * u1) * (1 - η * u0) := mul_nonneg (by linarith) (by linarith)
        have ht2 : 0 ≤ u1 * (u0 - 1) := mul_nonneg h1lo (by linarith)
        linarith
  · -- u0' ≤ 1 → u1' ≤ u0'
    intro hw0_le
    dsimp only [u0', u1'] at hw0_le ⊢
    have hdiff : (u0 + η * ((1 - u0) + u1 * (1 - u0 * u1))) -
        (u1 + η * (u0 * (1 - u0 * u1))) =
        (u0 - u1) * (1 - η * (1 - u0 * u1)) + η * (1 - u0) := by ring
    rw [← sub_nonneg, hdiff]
    by_cases h1 : u0 ≤ 1
    · have hle := hord h1
      have hfac_nn : 0 ≤ 1 - η * (1 - u0 * u1) := by
        have : η * (1 - u0 * u1) ≤ η * 1 := mul_le_mul_of_nonneg_left h1m_le hη.le
        linarith
      exact add_nonneg (mul_nonneg (by linarith) hfac_nn) (mul_nonneg hη.le (by linarith))
    · push_neg at h1
      by_cases hp : u0 * u1 ≤ 1
      · have hpos1 : 0 < (1 - η) * (u0 - 1) := mul_pos (by linarith) (by linarith)
        have hnn2 : 0 ≤ η * (u1 * (1 - u0 * u1)) :=
          mul_nonneg hη.le (mul_nonneg h1lo (by linarith))
        linarith
      · push_neg at hp
        have hfac_ge1 : 1 ≤ 1 - η * (1 - u0 * u1) := by
          have : η * (1 - u0 * u1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (by linarith)
          linarith
        have hdu_ge : u0 - 1 ≤ u0 - u1 := by linarith
        have ht1 : u0 - 1 ≤ (u0 - u1) * (1 - η * (1 - u0 * u1)) := by
          calc u0 - 1 = (u0 - 1) * 1 := (mul_one _).symm
            _ ≤ (u0 - u1) * (1 - η * (1 - u0 * u1)) :=
              mul_le_mul hdu_ge hfac_ge1 (by norm_num) (by linarith)
        have ht2 : 0 ≤ (1 - η) * (u0 - 1) := mul_nonneg (by linarith) (by linarith)
        linarith

private lemma k2_decay_step {η u0 u1 : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 8)
    (h0lo : 0 ≤ u0) (h0hi : u0 ≤ 5 / 4) (h1lo : 0 ≤ u1) (h1hi : u1 ≤ 1)
    (hord : u0 ≤ 1 → u1 ≤ u0) :
    let g0 := (1 - u0) + u1 * (1 - u0 * u1)
    let g1 := u0 * (1 - u0 * u1)
    (1 / 2 : ℝ) * (((u0 + η * g0) - 1) ^ 2 + ((u0 + η * g0) * (u1 + η * g1) - 1) ^ 2) ≤
      (1 - η / 12) * ((1 / 2 : ℝ) * ((u0 - 1) ^ 2 + (u0 * u1 - 1) ^ 2)) := by
  intro g0 g1
  have hprod_nn : 0 ≤ u0 * u1 := mul_nonneg h0lo h1lo
  have hprod_le : u0 * u1 ≤ 5 / 4 := by
    calc u0 * u1 ≤ (5 / 4) * 1 := mul_le_mul h0hi h1hi h1lo (by norm_num)
      _ = 5 / 4 := mul_one _
  have hpl : (1 / 2 : ℝ) * ((u0 - 1) ^ 2 + (u0 * u1 - 1) ^ 2) ≤ 6 * (g0 ^ 2 + g1 ^ 2) := by
    by_cases h : u0 ≤ 1 / 2
    · have hle := hord (by linarith)
      have hp_le1 : u0 * u1 ≤ 1 := by
        calc u0 * u1 ≤ (1 / 2) * 1 := mul_le_mul h h1hi h1lo (by norm_num)
          _ ≤ 1 := by norm_num
      have hg0_ge : 1 / 2 ≤ g0 := by
        dsimp only [g0]
        linarith [mul_nonneg h1lo (by linarith : 0 ≤ 1 - u0 * u1)]
      have hsq0 : (u0 - 1) ^ 2 ≤ 1 := by nlinarith
      have hsq1 : (u0 * u1 - 1) ^ 2 ≤ 1 := by nlinarith
      have hgg : (1 / 4 : ℝ) ≤ g0 ^ 2 := by nlinarith
      nlinarith [sq_nonneg g1]
    · push_neg at h
      have hr_sq : (u0 * u1 - 1) ^ 2 ≤ 4 * g1 ^ 2 := by
        have hg1_sq : g1 ^ 2 = u0 ^ 2 * (u0 * u1 - 1) ^ 2 := by dsimp only [g1]; ring
        have hu0_sq : (1 / 4 : ℝ) ≤ u0 ^ 2 := by nlinarith
        nlinarith [sq_nonneg (u0 * u1 - 1)]
      have h0_sq : (u0 - 1) ^ 2 ≤ 2 * g0 ^ 2 + 8 * g1 ^ 2 := by
        have hid : u0 - 1 = -g0 - u1 * (u0 * u1 - 1) := by dsimp only [g0]; ring
        have hstep1 : (u0 - 1) ^ 2 ≤ 2 * g0 ^ 2 + 2 * (u1 * (u0 * u1 - 1)) ^ 2 := by
          rw [hid]; nlinarith [sq_nonneg (g0 - u1 * (u0 * u1 - 1))]
        have hu1_sq : u1 ^ 2 ≤ 1 := by nlinarith
        have hstep2 : (u1 * (u0 * u1 - 1)) ^ 2 ≤ (u0 * u1 - 1) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (u0 * u1 - 1)]
        linarith only [hstep1, hstep2, hr_sq]
      linarith only [hr_sq, h0_sq, sq_nonneg g0]
  have hdiff :
      (1 / 2 : ℝ) * (((u0 + η * g0) - 1) ^ 2 + ((u0 + η * g0) * (u1 + η * g1) - 1) ^ 2) -
      (1 / 2 : ℝ) * ((u0 - 1) ^ 2 + (u0 * u1 - 1) ^ 2) =
      -η * (g0 ^ 2 + g1 ^ 2) + (η ^ 2 / 2) *
        (g0 ^ 2 + 2 * (u0 * u1 - 1) * g0 * g1 + (u1 * g0 + u0 * g1) ^ 2 +
          2 * η * (u1 * g0 + u0 * g1) * g0 * g1 + η ^ 2 * g0 ^ 2 * g1 ^ 2) := by
    dsimp only [g0, g1]; ring
  have habs_r : |u0 * u1 - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hprod_nn], by linarith only [hprod_le]⟩
  have h2ab : 2 * |g0| * |g1| ≤ g0 ^ 2 + g1 ^ 2 := by
    nlinarith only [sq_nonneg (|g0| - |g1|), sq_abs g0, sq_abs g1]
  have ht1 : 2 * (u0 * u1 - 1) * g0 * g1 ≤ g0 ^ 2 + g1 ^ 2 := by
    have h1 : 2 * (u0 * u1 - 1) * g0 * g1 ≤ 2 * |u0 * u1 - 1| * |g0| * |g1| := by
      simpa [abs_mul, mul_assoc] using le_abs_self (2 * (u0 * u1 - 1) * g0 * g1)
    have h2 : 2 * |u0 * u1 - 1| * |g0| * |g1| ≤ 2 * |g0| * |g1| := by
      have := mul_le_mul_of_nonneg_right habs_r (mul_nonneg (abs_nonneg g0) (abs_nonneg g1))
      linarith only [this]
    linarith only [h1, h2, h2ab]
  have ht2 : (u1 * g0 + u0 * g1) ^ 2 ≤ 2 * g0 ^ 2 + 4 * g1 ^ 2 := by
    have hu1_sq : u1 ^ 2 ≤ 1 := by nlinarith only [h1lo, h1hi]
    have hu0_sq : u0 ^ 2 ≤ 2 := by nlinarith only [h0lo, h0hi]
    have h1 : (u1 * g0 + u0 * g1) ^ 2 ≤ 2 * (u1 ^ 2 * g0 ^ 2) + 2 * (u0 ^ 2 * g1 ^ 2) := by
      nlinarith only [sq_nonneg (u1 * g0 - u0 * g1)]
    have h2 : u1 ^ 2 * g0 ^ 2 ≤ 1 * g0 ^ 2 := mul_le_mul_of_nonneg_right hu1_sq (sq_nonneg g0)
    have h3 : u0 ^ 2 * g1 ^ 2 ≤ 2 * g1 ^ 2 := mul_le_mul_of_nonneg_right hu0_sq (sq_nonneg g1)
    linarith only [h1, h2, h3]
  have h1m_ge : -(1 / 4 : ℝ) ≤ 1 - u0 * u1 := by linarith only [hprod_le]
  have h1m_le : 1 - u0 * u1 ≤ 1 := by linarith only [hprod_nn]
  have hu1_neg_bd : -(1 / 4 : ℝ) ≤ u1 * (1 - u0 * u1) := by
    calc -(1 / 4 : ℝ) ≤ u1 * (-(1 / 4)) := by linarith only [h1hi]
      _ ≤ u1 * (1 - u0 * u1) := mul_le_mul_of_nonneg_left h1m_ge h1lo
  have hu1_pos_bd : u1 * (1 - u0 * u1) ≤ 1 := by
    calc u1 * (1 - u0 * u1) ≤ u1 * 1 := mul_le_mul_of_nonneg_left h1m_le h1lo
      _ ≤ 1 := by linarith only [h1hi]
  have hg0_bd : |g0| ≤ 2 := abs_le.mpr
    ⟨by dsimp only [g0]; linarith only [h0hi, hu1_neg_bd],
     by dsimp only [g0]; linarith only [h0lo, hu1_pos_bd]⟩
  have hg1_bd : |g1| ≤ 2 := abs_le.mpr ⟨by
      dsimp only [g1]
      have : -(5 / 16 : ℝ) ≤ u0 * (1 - u0 * u1) := by
        calc -(5 / 16 : ℝ) ≤ u0 * (-(1 / 4)) := by linarith only [h0hi]
          _ ≤ u0 * (1 - u0 * u1) := mul_le_mul_of_nonneg_left h1m_ge h0lo
      linarith only [this],
    by
      dsimp only [g1]
      have : u0 * (1 - u0 * u1) ≤ 5 / 4 := by
        calc u0 * (1 - u0 * u1) ≤ u0 * 1 := mul_le_mul_of_nonneg_left h1m_le h0lo
          _ ≤ 5 / 4 := by linarith only [h0hi]
      linarith only [this]⟩
  have hlin_bd : |u1 * g0 + u0 * g1| ≤ 9 / 2 := by
    have h1 : |u1 * g0 + u0 * g1| ≤ |u1| * |g0| + |u0| * |g1| := by
      simpa [abs_mul] using abs_add_le (u1 * g0) (u0 * g1)
    rw [abs_of_nonneg h1lo, abs_of_nonneg h0lo] at h1
    have h2 : u1 * |g0| ≤ 1 * 2 := mul_le_mul h1hi hg0_bd (abs_nonneg g0) (by norm_num)
    have h3 : u0 * |g1| ≤ (5 / 4) * 2 := mul_le_mul h0hi hg1_bd (abs_nonneg g1) (by norm_num)
    linarith only [h1, h2, h3]
  have ht3 : 2 * η * (u1 * g0 + u0 * g1) * g0 * g1 ≤ g0 ^ 2 + g1 ^ 2 := by
    have h1 : 2 * η * (u1 * g0 + u0 * g1) * g0 * g1 ≤
        2 * η * |u1 * g0 + u0 * g1| * |g0| * |g1| := by
      simpa [abs_mul, abs_of_pos hη, mul_assoc] using
        le_abs_self (2 * η * (u1 * g0 + u0 * g1) * g0 * g1)
    have hc : 2 * η * |u1 * g0 + u0 * g1| ≤ 2 := by
      have : η * |u1 * g0 + u0 * g1| ≤ (1 / 8) * (9 / 2) :=
        mul_le_mul hη_le hlin_bd (abs_nonneg _) (by norm_num)
      linarith only [this]
    have h2 : 2 * η * |u1 * g0 + u0 * g1| * |g0| * |g1| ≤ 2 * |g0| * |g1| := by
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg (abs_nonneg g0) (abs_nonneg g1))
      linarith only [this]
    linarith only [h1, h2, h2ab]
  have ht4 : η ^ 2 * g0 ^ 2 * g1 ^ 2 ≤ g0 ^ 2 + g1 ^ 2 := by
    have hg1_sq : g1 ^ 2 ≤ 4 := by
      have : |g1| ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg g1) hg1_bd 2
      rw [sq_abs] at this; linarith only [this]
    have hη_sq : η ^ 2 ≤ 1 / 64 := by nlinarith only [hη, hη_le]
    have hp : η ^ 2 * g1 ^ 2 ≤ 1 := by
      have := mul_le_mul hη_sq hg1_sq (sq_nonneg g1) (by norm_num)
      linarith only [this]
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg g0)
    linarith only [this, sq_nonneg g1]
  have hres_le : g0 ^ 2 + 2 * (u0 * u1 - 1) * g0 * g1 + (u1 * g0 + u0 * g1) ^ 2 +
      2 * η * (u1 * g0 + u0 * g1) * g0 * g1 + η ^ 2 * g0 ^ 2 * g1 ^ 2 ≤
      8 * (g0 ^ 2 + g1 ^ 2) := by
    linarith only [ht1, ht2, ht3, ht4, sq_nonneg g0, sq_nonneg g1]
  have hsm_mul : (η ^ 2 / 2) *
      (g0 ^ 2 + 2 * (u0 * u1 - 1) * g0 * g1 + (u1 * g0 + u0 * g1) ^ 2 +
        2 * η * (u1 * g0 + u0 * g1) * g0 * g1 + η ^ 2 * g0 ^ 2 * g1 ^ 2) ≤
      (η ^ 2 / 2) * (8 * (g0 ^ 2 + g1 ^ 2)) :=
    mul_le_mul_of_nonneg_left hres_le (by positivity)
  have hsm : (1 / 2 : ℝ) * (((u0 + η * g0) - 1) ^ 2 + ((u0 + η * g0) * (u1 + η * g1) - 1) ^ 2) -
      (1 / 2 : ℝ) * ((u0 - 1) ^ 2 + (u0 * u1 - 1) ^ 2) ≤ -(η / 2) * (g0 ^ 2 + g1 ^ 2) := by
    have h4η : 4 * η ^ 2 ≤ η / 2 := by nlinarith only [hη, hη_le]
    have := mul_le_mul_of_nonneg_right h4η (add_nonneg (sq_nonneg g0) (sq_nonneg g1))
    linarith only [hdiff, hsm_mul, this]
  have hpl_mul : (η / 12) * ((1 / 2 : ℝ) * ((u0 - 1) ^ 2 + (u0 * u1 - 1) ^ 2)) ≤
      (η / 12) * (6 * (g0 ^ 2 + g1 ^ 2)) :=
    mul_le_mul_of_nonneg_left hpl (by positivity)
  linarith only [hsm, hpl_mul]

/-- **D38 Theorem 4 (End-to-End Simultaneous `K = 2` Discrete GD From Exact Zero `w⁽⁰⁾ = 0`)**:
For ANY `0 < η ≤ 1/8`, simultaneous GD on `staircaseLoss ![1, 1]` starting from `w⁽⁰⁾ = (0, 0)`:
1. Keeps `w⁽ᵗ⁾ ∈ InStairTrapezoid` for ALL `t : ℕ`;
2. Satisfies the global PL inequality `L(w⁽ᵗ⁾) ≤ 6 ‖∇L(w⁽ᵗ⁾)‖₂²` and smooth descent
   `L(w⁽ᵗ⁺¹⁾) ≤ L(w⁽ᵗ⁾) - (η/2) ‖∇L(w⁽ᵗ⁾)‖₂²`;
3. Converges globally at exact geometric rate **`L(w⁽ᵗ⁾) ≤ (1 - η / 12)^t → 0`** (learning both
   `x₀` AND `x₀ x₁` simultaneously from exact zero `w⁽⁰⁾ = 0`, where pure leap-2 parity stays stuck)! -/
theorem staircase_k2_gd_from_zero {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 8) :
    let w : ℕ → Fin 2 → ℝ := fun t => (stairGD η ![1, 1])^[t] 0
    (∀ t : ℕ, InStairTrapezoid (w t)) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] (w t) ≤ (1 - η / 12) ^ t) ∧
    Tendsto (fun t : ℕ => staircaseLoss ![1, 1] (w t)) atTop (nhds 0) ∧
    Tendsto (fun t : ℕ => w t 0) atTop (nhds 1) ∧
    Tendsto (fun t : ℕ => w t 1) atTop (nhds 1) := by
  intro w
  have hinv : ∀ u : Fin 2 → ℝ, InStairTrapezoid u →
      InStairTrapezoid (stairGD η ![1, 1] u) := by
    rintro u ⟨h0lo, h0hi, h1lo, h1hi, hord⟩
    have hg := k2_negGrad_eq u
    have hw0 : stairGD η ![1, 1] u 0 = u 0 + η * ((1 - u 0) + u 1 * (1 - u 0 * u 1)) := by
      unfold stairGD; rw [hg.1]
    have hw1 : stairGD η ![1, 1] u 1 = u 1 + η * (u 0 * (1 - u 0 * u 1)) := by
      unfold stairGD; rw [hg.2]
    rw [InStairTrapezoid, hw0, hw1]
    exact k2_trap_step hη hη_le h0lo h0hi h1lo h1hi hord
  have htrap : ∀ t : ℕ, InStairTrapezoid (w t) := fun t => by
    induction t with
    | zero =>
      dsimp only [w, Function.iterate_zero_apply]
      exact ⟨le_rfl, by norm_num, le_rfl, by norm_num, fun _ => le_rfl⟩
    | succ t ih =>
      rw [show w (t + 1) = stairGD η ![1, 1] (w t) from Function.iterate_succ_apply' _ t 0]
      exact hinv _ ih
  have hstep_dec : ∀ u : Fin 2 → ℝ, InStairTrapezoid u →
      staircaseLoss ![1, 1] (stairGD η ![1, 1] u) ≤ (1 - η / 12) * staircaseLoss ![1, 1] u := by
    rintro u ⟨h0lo, h0hi, h1lo, h1hi, hord⟩
    have hg := k2_negGrad_eq u
    rw [k2_loss_eq, k2_loss_eq]
    have hw0 : stairGD η ![1, 1] u 0 = u 0 + η * ((1 - u 0) + u 1 * (1 - u 0 * u 1)) := by
      unfold stairGD; rw [hg.1]
    have hw1 : stairGD η ![1, 1] u 1 = u 1 + η * (u 0 * (1 - u 0 * u 1)) := by
      unfold stairGD; rw [hg.2]
    rw [hw0, hw1]
    exact k2_decay_step hη hη_le h0lo h0hi h1lo h1hi hord
  have hgeom : ∀ t : ℕ, staircaseLoss ![1, 1] (w t) ≤ (1 - η / 12) ^ t := fun t => by
    induction t with
    | zero =>
      change staircaseLoss ![1, 1] 0 ≤ 1
      rw [k2_loss_eq]; norm_num
    | succ t ih =>
      rw [show w (t + 1) = stairGD η ![1, 1] (w t) from Function.iterate_succ_apply' _ t 0, pow_succ']
      exact (hstep_dec _ (htrap t)).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have hL_nn : ∀ t, 0 ≤ staircaseLoss ![1, 1] (w t) := fun t => by
    rw [k2_loss_eq]; positivity
  have hL_tend : Tendsto (fun t : ℕ => staircaseLoss ![1, 1] (w t)) atTop (nhds 0) :=
    squeeze_zero hL_nn hgeom (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  have hw0_tend : Tendsto (fun t : ℕ => w t 0) atTop (nhds 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbd : ∀ t, ‖w t 0 - 1‖ ≤ Real.sqrt (2 * staircaseLoss ![1, 1] (w t)) := fun t => by
      rw [k2_loss_eq, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w t 0 * w t 1 - 1)])
    refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
    have h2L : Tendsto (fun t : ℕ => 2 * staircaseLoss ![1, 1] (w t)) atTop (nhds 0) := by
      simpa only [mul_zero] using hL_tend.const_mul 2
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2L
  have hw1_tend : Tendsto (fun t : ℕ => w t 1) atTop (nhds 1) := by
    have hprod_tend : Tendsto (fun t : ℕ => w t 0 * w t 1) atTop (nhds 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbd : ∀ t, ‖w t 0 * w t 1 - 1‖ ≤ Real.sqrt (2 * staircaseLoss ![1, 1] (w t)) := fun t => by
        rw [k2_loss_eq, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (w t 0 - 1)])
      refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
      have h2L : Tendsto (fun t : ℕ => 2 * staircaseLoss ![1, 1] (w t)) atTop (nhds 0) := by
        simpa only [mul_zero] using hL_tend.const_mul 2
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2L
    have hdiv := hprod_tend.div hw0_tend one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hw0_tend.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    exact mul_div_cancel_left₀ (w t 1) ht.ne'
  exact ⟨htrap, hgeom, hL_tend, hw0_tend, hw1_tend⟩

/-! ### 5. Concrete Quantitative Witness (`d38_coupled_staircase_witness`) -/

/-- **D38 Concrete Witness**:
1. Exact `K = 3, d = 3` Boolean-cube staircase loss matches `½ ∑ (p_k - 1)²` identically;
2. Exact `K = 3` causal wavefront from `w⁽⁰⁾ = 0` at `η = 1/4`:
   - `t = 0`: `(0, 0, 0)`
   - `t = 1`: `(1/4, 0, 0)` (`w₁, w₂` still strictly `0`!)
   - `t = 2`: `w₁ > 0` while `w₂ = 0`!
   - `t = 3`: **ALL 3** features strictly active (`w₀, w₁, w₂ > 0`)!
3. Pure leap-3 parity: stuck at `0` forever from `w⁽⁰⁾ = 0`, AND from `ε = 1/100` (`η = 1/3`) takes
   **`T ≥ 294`** steps just to reach `u_T ≥ 1/2` (vs. `K = 3` wavefront active at step **`t = 3`**!);
4. `K = 2` simultaneous GD from `w⁽⁰⁾ = 0` at `η = 1/8` converges globally: `L(w⁽ᵗ⁾) ≤ (95/96)^t → 0`! -/
theorem d38_coupled_staircase_witness :
    (∀ w : Fin 3 → ℝ,
      (1 / 2 : ℝ) * unifCube 3 (fun x => (stairNet w x - stairTarget ![1, 1, 1] x) ^ 2) =
        staircaseLoss ![1, 1, 1] w) ∧
    (let w := fun t => (stairGD (1 / 4) (![1, 1, 1] : Fin 3 → ℝ))^[t] 0
     w 1 0 = 1 / 4 ∧ w 1 1 = 0 ∧ w 1 2 = 0 ∧
     0 < w 2 1 ∧ w 2 2 = 0 ∧ 0 < w 3 2) ∧
    ((∀ t : ℕ, (leapGD (1 / 3) 1 : (Fin 3 → ℝ) → Fin 3 → ℝ)^[t] 0 = 0) ∧
     (∀ T : ℕ, (1 / 2 : ℝ) ≤ (fun u : ℝ => u + (1 / 3) * (1 - u ^ 3) * u ^ 2)^[T] (1 / 100) →
       (294 : ℝ) ≤ (T : ℝ))) ∧
    (∀ t : ℕ, staircaseLoss ![1, 1] ((stairGD (1 / 8) ![1, 1])^[t] 0) ≤ (95 / 96 : ℝ) ^ t) := by
  refine ⟨fun w => staircase_pop_loss_exact le_rfl ![1, 1, 1] w, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro w
    have h1 : w 1 0 = 1 / 4 ∧ w 1 1 = 0 ∧ w 1 2 = 0 := by
      have hw1 : w 1 = stairGD (1 / 4) ![1, 1, 1] 0 := Function.iterate_succ_apply' _ 0 0
      refine ⟨?_, ?_, ?_⟩ <;> (rw [hw1]; unfold stairGD stairNegGrad prefixProdW prodExcept; simp [Fin.sum_univ_three, Fin.prod_univ_three])
    have hw2_0 : w 2 0 = 7 / 16 := by
      have : w 2 = stairGD (1 / 4) ![1, 1, 1] (w 1) := Function.iterate_succ_apply' _ 1 0
      rw [this]; unfold stairGD stairNegGrad prefixProdW prodExcept
      simp [Fin.sum_univ_three, Fin.prod_univ_three, h1.1, h1.2.1, h1.2.2]; norm_num
    have hw2_1 : w 2 1 = 1 / 16 := by
      have : w 2 = stairGD (1 / 4) ![1, 1, 1] (w 1) := Function.iterate_succ_apply' _ 1 0
      rw [this]; unfold stairGD stairNegGrad prefixProdW prodExcept
      simp [Fin.sum_univ_three, Fin.prod_univ_three, h1.1, h1.2.1, h1.2.2]; norm_num
    have hw2_2 : w 2 2 = 0 := by
      have : w 2 = stairGD (1 / 4) ![1, 1, 1] (w 1) := Function.iterate_succ_apply' _ 1 0
      rw [this]; unfold stairGD stairNegGrad prefixProdW prodExcept
      simp [Fin.sum_univ_three, Fin.prod_univ_three, h1.1, h1.2.1, h1.2.2]
    have hw3_2 : 0 < w 3 2 := by
      have : w 3 = stairGD (1 / 4) ![1, 1, 1] (w 2) := Function.iterate_succ_apply' _ 2 0
      rw [this]; unfold stairGD stairNegGrad prefixProdW prodExcept
      simp [Fin.sum_univ_three, Fin.prod_univ_three, hw2_0, hw2_1, hw2_2]
    exact ⟨h1.1, h1.2.1, h1.2.2, by linarith, hw2_2, hw3_2⟩
  · exact leap_zero_trap (by norm_num) (1 / 3) 1
  · intro T hT
    have hlow := leap_gd_powerlaw_saddle_lower (K := 3) le_rfl (η := 1 / 3) (ε := 1 / 100)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) T hT
    norm_num at hlow
    exact_mod_cast hlow
  · intro t
    have h := (staircase_k2_gd_from_zero (η := 1 / 8) (by norm_num) le_rfl).2.1 t
    rwa [show (1 - (1 / 8 : ℝ) / 12) = 95 / 96 by norm_num] at h

end TheoryLab.NNSubRiemannian.D38Staircase
