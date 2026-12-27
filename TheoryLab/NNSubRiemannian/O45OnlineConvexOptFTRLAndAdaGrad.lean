import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# O45 (`O-10` | New Level-2 Frontier: Online Convex Optimization, FTRL & Universal Regret):
# BTL/FTRL Master Lemma, `O(√T)` vs. `O(log T)` Dichotomy,
# Data-Adaptive AdaGrad-Norm & Exact `Ω(√T)` Minimax Lower Bound

Opens the brand-new **`O-10` Online Convex Optimization, FTRL & Universal Regret** frontier in
`FRAMEWORK.md` (**210th Lean file in `TheoryLab`!**), unifying Kalai–Vempala (2005),
Hazan–Agarwal–Kale (2007), Duchi–Hazan–Singer (2011), McMahan–Streeter (2010), and Levy (2017):

1. **`ftrl_be_the_leader_and_linear_regret`**:
   - **Kalai–Vempala Be-the-Leader (BTL) Lemma** (zero convexity or topology required!): for any
     set `K ⊆ X` and any loss sequence `f : ℕ → X → ℝ`, following the cumulative minimizer
     `x (t + 1) ∈ argmin_{K} ∑_{s ≤ t} f s` achieves nonpositive hindsight regret.
   - **Exact FTRL Master Lemma**: adding any regularizer `R : X → ℝ` yields
     `∑_{t < T} (f t (x t) - f t u) ≤ (R u - R (x 0)) + ∑_{t < T} (f t (x t) - f t (x (t + 1)))`.
   - **Arbitrary Inner-Product-Space `L₂`-FTRL / OGD `O(D G √T)` Regret**:
     - Constrained convex domain `K ⊆ E` with `R(x) = (1/(2η)) ‖x‖²` (using exact strong-convexity
       optimality `H_t(x_{t+1}) - H_t(x_t) ≥ (1/(2η)) ‖x_{t+1} - x_t‖²`).
     - Explicit unconstrained closed-form `w_t = -η ∑_{s < t} g_s` (identical to OGD
       `w_{t+1} = w_t - η g_t`), proving exact identity
       `∑_{t < T} ⟪g_t, w_t - u⟫ = ‖u‖²/(2η) + (η/2) ∑_{t < T} ‖g_t‖² - ‖u + η S_T‖²/(2η)` and
       optimal `D G √T` regret at `η = D / (G √T)`.
   - **Strongly-Convex FTL `O(log T)` Dichotomy**: general `α`-strongly-convex FTL on any convex
     `K ⊆ E` achieves `Regret_T(u) ≤ (G² / (2α)) (1 + log T)` via exact Hazan–Agarwal–Kale
     telescoping; instantiated explicitly on quadratic losses `f_t(x) = (μ/2) ‖x - y_t‖²`
     (`x_t = (1/t) ∑_{s < t} y_s`) to yield `Regret_T(u) ≤ 2 μ B² (1 + log T)` for all `T ≥ 1`.

2. **`adagrad_norm_universal_regret_and_log_sum`**:
   - **Duchi–Hazan–Singer / Levy Self-Tuning Lemma** (all `ε ≥ 0`, exact two-sided sandwich):
     `√(S_T) - √ε ≤ ∑_{t < T} a_t / √(S_{t+1}) ≤ 2 (√(S_T) - √ε)`.
   - **Data-Adaptive AdaGrad-Norm `O(D √(ε + ∑ ‖g_t‖²))` Regret in Arbitrary `E`**: zero prior
     knowledge of `G` or `T`! Proved for any `c > 0, ε ≥ 0` and any non-expansive projection onto
     a domain of diameter `≤ D` (plus explicit Euclidean `ballProj` non-expansiveness!), yielding
     `(D² / (2c) + c) √(ε + ∑_{t < T} ‖g_t‖²) - c √ε`, and at `c = D / √2` the sharp bound
     `√2 D √(ε + ∑_{t < T} ‖g_t‖²)`!
   - **Exact ONS / Diagonal-AdaGrad Log-Sum Lemma & Coordinatewise CS Dominance**:
     `∑_{t < T} a_t / S_{t+1} ≤ log (S_T / ε)`, `d`-coordinate sum `≤ d log(1 + T G² / ε)`, and
     diagonal-AdaGrad `∑_j √s_j ≤ √d √(∑_j s_j)`.

3. **`ftl_linear_failure_and_minimax_sqrt_lower_bound`**:
   - **Sharp FTL Linear Failure vs. `L₂`-FTRL**: on the alternating `[-1, 1]` adversary
     (`g_0 = 1/2`, `g_t = (-1)^t` for `t ≥ 1`), FTL suffers exact regret `T - 1` (against `u = 0`,
     and `T - 1/2` against `u = (-1)^T`), whereas constrained `L₂`-FTRL at `η = 1 / √T` achieves
     `≤ √T` for all `u ∈ [-1, 1]`.
   - **Universal `Ω(√T)` Minimax Lower Bound**: exact `Fin T → Bool` Rademacher even-moment
     induction (`𝔼[S_T²] = T`, `𝔼[S_T⁴] = 3 T² - 2 T ≤ 3 T²`), pure Cauchy–Schwarz moment inequality
     `𝔼[|S_T|] ≥ √(𝔼[S_T²]³ / 𝔼[S_T⁴]) ≥ √(T / 3)`, bit-flip causal martingale cancellation
     `𝔼[g_t x_t] = 0`, and existence of an adversarial sign sequence `σ : Fin T → Bool` forcing
     `Regret_T(A, σ) ≥ D G √(T / 3)` against ANY deterministic causal algorithm `A`!

4. **`oco_ftrl_adagrad_o45_witness`**:
   - Alternating `T = 10` (`FTL = 9` vs `L₂`-FTRL `≤ √10 < 4`); sparse AdaGrad-Norm (`D = 2, ε = 0`,
     `g_0 = 1, g_{t ≥ 1} = 0` ⇒ `≤ 2√2` for all `T ≥ 1`); quadratic FTL at `T = 10` (`μ = 2, B = 1`
     ⇒ `≤ 4 (1 + log 10)`); and minimax lower bound at `T = 12` (`≥ 2`).
-/

open BigOperators
open scoped RealInnerProductSpace Classical

namespace TheoryLab.NNSubRiemannian.O45

noncomputable section

/-! ### Helpers: Harmonic Sum, Quadratic Optimality & Euclidean Ball Projection -/

private lemma harmonic_tail_le_log (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range (T - 1), (1 : ℝ) / ((t : ℝ) + 2) ≤ Real.log (T : ℝ) := by
  cases T with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : (1 : ℝ) / ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) := by
        have hpos : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2) := div_pos hk1 hk2
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hk1.ne' hk2.ne'] at hlog
        have hfrac : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -((1 : ℝ) / ((k : ℝ) + 2)) := by
          field_simp [hk2.ne']; ring
        linarith
      have hih : ∑ t ∈ Finset.range k, (1 : ℝ) / ((t : ℝ) + 2) ≤ Real.log ((k : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih (by omega)
      have hcast1 : ((k + 1 + 1 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast1]
      linarith

private lemma harmonic_sum_le_one_add_log (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log (T : ℝ) := by
  cases T with
  | zero => omega
  | succ n =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
    rw [h0]
    have hshift :
        ∑ k ∈ Finset.range n, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) =
          ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hshift]
    have htail := harmonic_tail_le_log (n + 1) (Nat.succ_pos n)
    simp only [Nat.add_sub_cancel] at htail
    linarith

private lemma sum_range_telescope (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (a (t + 1) - a t) = a T - a 0 := by
  induction T with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- First-order strong-convexity optimality for `x ↦ (α/2) ‖x‖² + ⟪v, x⟫` on a convex set `K`. -/
private lemma quad_opt_ge_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {α : ℝ} (hα : 0 < α) {v x y : E}
    (hx : x ∈ K) (hy : y ∈ K)
    (hmin : ∀ z ∈ K, (α / 2) * ‖x‖ ^ 2 + ⟪v, x⟫ ≤ (α / 2) * ‖z‖ ^ 2 + ⟪v, z⟫) :
    (α / 2) * ‖y - x‖ ^ 2 ≤
      ((α / 2) * ‖y‖ ^ 2 + ⟪v, y⟫) - ((α / 2) * ‖x‖ ^ 2 + ⟪v, x⟫) := by
  set d : E := y - x
  have hfirst : 0 ≤ α * ⟪x, d⟫ + ⟪v, d⟫ := by
    by_contra hneg
    push_neg at hneg
    set c : ℝ := -(α * ⟪x, d⟫ + ⟪v, d⟫)
    have hc : 0 < c := by linarith
    by_cases hd0 : ‖d‖ = 0
    · have hdeq : d = 0 := norm_eq_zero.mp hd0
      rw [hdeq, inner_zero_right, inner_zero_right] at hneg
      linarith
    · have hdpos : 0 < ‖d‖ ^ 2 := by positivity
      set s : ℝ := min 1 (c / (α * ‖d‖ ^ 2))
      have hs0 : 0 < s := lt_min zero_lt_one (div_pos hc (mul_pos hα hdpos))
      have hs1 : s ≤ 1 := min_le_left _ _
      have hsc : s * (α * ‖d‖ ^ 2) ≤ c :=
        (le_div_iff₀ (mul_pos hα hdpos)).mp (min_le_right _ _)
      have hmem : x + s • d ∈ K := by
        have hcomb : (1 - s) • x + s • y = x + s • d := by
          simp only [d, smul_sub, sub_smul, one_smul]
          abel
        rw [← hcomb]
        exact hK hx hy (by linarith) hs0.le (by ring)
      have hopt := hmin (x + s • d) hmem
      have hexp :
          ((α / 2) * ‖x + s • d‖ ^ 2 + ⟪v, x + s • d⟫) -
            ((α / 2) * ‖x‖ ^ 2 + ⟪v, x⟫) =
            s * (-c + (s / 2) * (α * ‖d‖ ^ 2)) := by
        rw [norm_add_sq_real, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le]
        simp only [c]
        ring
      have hstrict : s * (-c + (s / 2) * (α * ‖d‖ ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg hs0 (by linarith)
      linarith
  have hdiff :
      ((α / 2) * ‖y‖ ^ 2 + ⟪v, y⟫) - ((α / 2) * ‖x‖ ^ 2 + ⟪v, x⟫) =
        (α * ⟪x, d⟫ + ⟪v, d⟫) + (α / 2) * ‖d‖ ^ 2 := by
    have hyx : y = x + d := by simp [d]
    rw [hyx, norm_add_sq_real, inner_add_right]
    ring
  linarith

def ballProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) (v : E) : E :=
  if ‖v‖ ≤ R then v else (R / ‖v‖) • v

lemma ballProj_mem_and_nonexpansive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (v u : E) (hu : ‖u‖ ≤ R) :
    ‖ballProj R v‖ ≤ R ∧ ‖ballProj R v - u‖ ≤ ‖v - u‖ := by
  unfold ballProj
  by_cases hv : ‖v‖ ≤ R
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    have hvpos : 0 < ‖v‖ := lt_of_le_of_lt hR (lt_of_not_ge hv)
    have hnorm : ‖(R / ‖v‖) • v‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hvpos.le), div_mul_cancel₀ _ hvpos.ne']
    refine ⟨hnorm.le, ?_⟩
    by_cases hR0 : R = 0
    · have hu0 : u = 0 := norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg u))
      simp [hR0, hu0]
    · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      set α : ℝ := R / ‖v‖
      set p : E := α • v
      have hαpos : 0 < α := div_pos hRpos hvpos
      have hαlt1 : α < 1 := (div_lt_one hvpos).mpr (lt_of_not_ge hv)
      have hvp : v - p = ((1 - α) / α) • p := by
        simp only [p, smul_smul]
        rw [show ((1 - α) / α) * α = 1 - α by field_simp [hαpos.ne'], sub_smul, one_smul]
      have hinner_nn : 0 ≤ ⟪v - p, p - u⟫ := by
        rw [hvp, real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hnorm]
        have hcs : ⟪p, u⟫ ≤ R * R := by
          calc ⟪p, u⟫ ≤ |⟪p, u⟫| := le_abs_self _
            _ ≤ ‖p‖ * ‖u‖ := abs_real_inner_le_norm p u
            _ = R * ‖u‖ := by rw [hnorm]
            _ ≤ R * R := mul_le_mul_of_nonneg_left hu hR
        exact mul_nonneg (div_nonneg (by linarith) hαpos.le) (by nlinarith)
      have hsq : ‖p - u‖ ^ 2 ≤ ‖v - u‖ ^ 2 := by
        have hsplit : v - u = (v - p) + (p - u) := by abel
        rw [hsplit, norm_add_sq_real]
        nlinarith [sq_nonneg ‖v - p‖]
      nlinarith [norm_nonneg (p - u), norm_nonneg (v - u)]

/-! ### Part 1: BTL, FTRL Master Lemma, `L₂`-FTRL / OGD & Strongly-Convex FTL -/

private lemma btl_lemma {X : Type*} {K : Set X} (f : ℕ → X → ℝ) (x : ℕ → X)
    (hx_mem : ∀ t : ℕ, x (t + 1) ∈ K)
    (hx_min : ∀ t : ℕ, ∀ u ∈ K,
      ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤
        ∑ s ∈ Finset.range (t + 1), f s u) :
    ∀ T : ℕ, ∀ u ∈ K,
      ∑ t ∈ Finset.range T, f t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, f t u := by
  intro T
  induction T with
  | zero => intro u _; simp
  | succ n ih =>
    intro u hu
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 := ih (x (n + 1)) (hx_mem n)
    have h2 := hx_min n u hu
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h2
    linarith

private lemma ftrl_master_lemma {X : Type*} {K : Set X} (R : X → ℝ) (f : ℕ → X → ℝ)
    (x : ℕ → X)
    (hx_mem : ∀ t : ℕ, x t ∈ K)
    (hx0_min : ∀ u ∈ K, R (x 0) ≤ R u)
    (hx_min : ∀ t : ℕ, ∀ u ∈ K,
      R (x (t + 1)) + ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤
        R u + ∑ s ∈ Finset.range (t + 1), f s u) :
    ∀ T : ℕ, ∀ u ∈ K,
      ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
        (R u - R (x 0)) + ∑ t ∈ Finset.range T, (f t (x t) - f t (x (t + 1))) := by
  intro T u hu
  let f' : ℕ → X → ℝ := fun k z => match k with | 0 => R z | t + 1 => f t z
  let x' : ℕ → X := fun k => match k with | 0 => x 0 | t + 1 => x t
  have hbtl := btl_lemma (K := K) f' x'
    (fun t => hx_mem t)
    (fun t z hz => by
      cases t with
      | zero => simpa [f', x', Finset.sum_range_succ] using hx0_min z hz
      | succ k =>
        have hm := hx_min k z hz
        simpa [f', x', Finset.sum_range_succ', add_comm, add_left_comm, add_assoc] using hm)
    (T + 1) u hu
  have hlhs :
      ∑ k ∈ Finset.range (T + 1), f' k (x' (k + 1)) =
        R (x 0) + ∑ t ∈ Finset.range T, f t (x (t + 1)) := by
    rw [Finset.sum_range_succ']
    simp [f', x', add_comm]
  have hrhs :
      ∑ k ∈ Finset.range (T + 1), f' k u =
        R u + ∑ t ∈ Finset.range T, f t u := by
    rw [Finset.sum_range_succ']
    simp [f', add_comm]
  rw [hlhs, hrhs] at hbtl
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  linarith

/-- Sharp Hazan–Agarwal–Kale (2007) telescoping lemma:
`∑_{t<T} (f_t(x_t) - f_t(u)) ≤ ∑_{t<T} (f_t(x_t) - f_t(x_{t+1}) - (H_t(x_{t+1}) - H_t(x_t)))`. -/
private lemma ftl_sc_telescope {X : Type*} {K : Set X} (f : ℕ → X → ℝ) (x : ℕ → X)
    (hx_min : ∀ t : ℕ, ∀ u ∈ K,
      ∑ s ∈ Finset.range t, f s (x t) ≤ ∑ s ∈ Finset.range t, f s u)
    (T : ℕ) (u : X) (hu : u ∈ K) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
      ∑ t ∈ Finset.range T,
        ((f t (x t) - f t (x (t + 1))) -
          (∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t))) := by
  let H : ℕ → X → ℝ := fun t z => ∑ s ∈ Finset.range t, f s z
  have htel :
      H T (x T) - H 0 (x 0) =
        ∑ t ∈ Finset.range T, ((H t (x (t + 1)) - H t (x t)) + f t (x (t + 1))) := by
    rw [← sum_range_telescope (fun t => H t (x t)) T]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [H, Finset.sum_range_succ]
    ring
  have hHT : H T (x T) ≤ H T u := hx_min T u hu
  have hH0 : H 0 (x 0) = 0 := by simp [H]
  have hsum_eq :
      ∑ t ∈ Finset.range T, (f t (x t) - f t u) =
        ∑ t ∈ Finset.range T, ((H t (x (t + 1)) - H t (x t)) + f t (x (t + 1))) -
          H T u +
          ∑ t ∈ Finset.range T, ((f t (x t) - f t (x (t + 1))) - (H t (x (t + 1)) - H t (x t))) := by
    simp only [H, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  rw [hsum_eq]
  linarith

private lemma unconstrained_ogd_eq_ftrl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η : ℝ) (hη : 0 < η) (g : ℕ → E) (T : ℕ) (u : E) :
    let S : ℕ → E := fun t => ∑ s ∈ Finset.range t, g s
    let w : ℕ → E := fun t => (-η) • S t
    (∀ t : ℕ, w (t + 1) = w t - η • g t) ∧
    (∀ t : ℕ, ∀ z : E,
      (1 / (2 * η)) * ‖w t‖ ^ 2 + ⟪S t, w t⟫ ≤
        (1 / (2 * η)) * ‖z‖ ^ 2 + ⟪S t, z⟫) ∧
    ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
      ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 -
        ‖u + η • S T‖ ^ 2 / (2 * η) := by
  intro S w
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simp only [w, S, Finset.sum_range_succ, smul_add, neg_smul]
    abel
  · intro t z
    have hcomp :
        ((1 / (2 * η)) * ‖z‖ ^ 2 + ⟪S t, z⟫) -
          ((1 / (2 * η)) * ‖w t‖ ^ 2 + ⟪S t, w t⟫) =
          (1 / (2 * η)) * ‖z + η • S t‖ ^ 2 := by
      simp only [w, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_neg,
        Real.norm_of_nonneg hη.le, real_inner_smul_right, real_inner_smul_left,
        abs_of_pos hη, sq_abs]
      rw [real_inner_comm z (S t)]
      field_simp [hη.ne']
      ring
    have hnn : 0 ≤ (1 / (2 * η)) * ‖z + η • S t‖ ^ 2 := by positivity
    linarith
  · have hnorm_tel :
        ‖S T‖ ^ 2 = ∑ t ∈ Finset.range T, (2 * ⟪g t, S t⟫ + ‖g t‖ ^ 2) := by
      induction T with
      | zero => simp [S]
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hS : S (k + 1) = S k + g k := Finset.sum_range_succ g k
        rw [hS, norm_add_sq_real, real_inner_comm (S k) (g k)]
        ring
    have hsum_inner :
        ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
          (-η) * (∑ t ∈ Finset.range T, ⟪g t, S t⟫) - ⟪S T, u⟫ := by
      have h1 :
          ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
            ∑ t ∈ Finset.range T, ((-η) * ⟪g t, S t⟫ - ⟪g t, u⟫) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [inner_sub_right]
        simp only [w, real_inner_smul_right]
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner]
    rw [hsum_inner]
    have hsum_sq :
        ∑ t ∈ Finset.range T, ⟪g t, S t⟫ =
          (‖S T‖ ^ 2 - ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) / 2 := by
      rw [hnorm_tel, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hsum_sq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη.le,
      real_inner_smul_right, real_inner_comm u (S T)]
    field_simp [hη.ne']
    ring

/-- **Theorem 1 (`O-10`)**: Kalai–Vempala BTL lemma (zero convexity required), exact FTRL master
lemma, arbitrary inner-product-space `L₂`-FTRL / OGD `O(D G √T)` regret (both constrained convex
`K` and unconstrained exact closed form), and strongly-convex FTL `O(log T)` regret (both general
`α`-SC and explicit quadratic `x_t = (1/t) ∑_{s < t} y_s`). -/
theorem ftrl_be_the_leader_and_linear_regret :
    -- (1) Kalai–Vempala Be-the-Leader (zero convexity required)
    (∀ {X : Type*} {K : Set X} (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x (t + 1) ∈ K) →
      (∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤ ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, f t (x (t + 1)) ≤ ∑ t ∈ Finset.range T, f t u) ∧
    -- (2) Exact FTRL Master Lemma
    (∀ {X : Type*} {K : Set X} (R : X → ℝ) (f : ℕ → X → ℝ) (x : ℕ → X),
      (∀ t : ℕ, x t ∈ K) →
      (∀ u ∈ K, R (x 0) ≤ R u) →
      (∀ t : ℕ, ∀ u ∈ K,
        R (x (t + 1)) + ∑ s ∈ Finset.range (t + 1), f s (x (t + 1)) ≤
          R u + ∑ s ∈ Finset.range (t + 1), f s u) →
      ∀ T : ℕ, ∀ u ∈ K,
        ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
          (R u - R (x 0)) + ∑ t ∈ Finset.range T, (f t (x t) - f t (x (t + 1)))) ∧
    -- (3) Constrained L₂-FTRL O(D G √T) regret on any convex K in any real inner product space E
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (_hK : Convex ℝ K) (η : ℝ) (_hη : 0 < η) (g x : ℕ → E)
      (_hx_mem : ∀ t : ℕ, x t ∈ K)
      (_hx_min : ∀ t : ℕ, ∀ z ∈ K,
        (1 / (2 * η)) * ‖x t‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, x t⟫ ≤
          (1 / (2 * η)) * ‖z‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, z⟫)
      (T : ℕ) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ∧
      (∀ D G : ℝ, 0 < D → 0 < G → 1 ≤ T → ‖u‖ ≤ D → (∀ t < T, ‖g t‖ ≤ G) →
        η = D / (G * Real.sqrt (T : ℝ)) →
        ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤ D * G * Real.sqrt (T : ℝ))) ∧
    -- (4) Unconstrained exact L₂-FTRL = OGD identity
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (η : ℝ) (_hη : 0 < η) (g : ℕ → E) (T : ℕ) (u : E),
      let S : ℕ → E := fun t => ∑ s ∈ Finset.range t, g s
      let w : ℕ → E := fun t => (-η) • S t
      (∀ t : ℕ, w (t + 1) = w t - η • g t) ∧
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ =
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 -
          ‖u + η • S T‖ ^ 2 / (2 * η)) ∧
    -- (5) General α-strongly-convex FTL O(log T) regret (Hazan–Agarwal–Kale 2007)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {K : Set E} (α G : ℝ) (_hα : 0 < α) (_hG : 0 ≤ G)
      (f : ℕ → E → ℝ) (g x : ℕ → E)
      (_hbtl_min : ∀ t : ℕ, ∀ u ∈ K,
        ∑ s ∈ Finset.range t, f s (x t) ≤ ∑ s ∈ Finset.range t, f s u)
      (_hH_strong : ∀ t : ℕ,
        ((t : ℝ) * α / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
          ∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t))
      (_hft_sc : ∀ t : ℕ,
        f t (x t) - f t (x (t + 1)) ≤ ⟪g t, x t - x (t + 1)⟫ - (α / 2) * ‖x (t + 1) - x t‖ ^ 2)
      (_hgrad_bdd : ∀ t : ℕ, ‖g t‖ ≤ G)
      (T : ℕ) (_hT : 1 ≤ T) (u : E) (_hu : u ∈ K),
      ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
        (G ^ 2 / (2 * α)) * (1 + Real.log (T : ℝ))) ∧
    -- (6) Explicit quadratic FTL x_t = (1/t) ∑_{s < t} y_s: Regret ≤ 2 μ B² (1 + log T)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ B : ℝ) (_hμ : 0 < μ) (_hB : 0 ≤ B) (y : ℕ → E) (T : ℕ) (_hT : 1 ≤ T) (u : E),
      (∀ t < T, ‖y t‖ ≤ B) →
      let x : ℕ → E := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) • ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range T, ((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖u - y t‖ ^ 2) ≤
        2 * μ * B ^ 2 * (1 + Real.log (T : ℝ))) := by
  refine ⟨fun f x hm hmin => btl_lemma f x hm hmin,
          fun R f x hm h0 hmin => ftrl_master_lemma R f x hm h0 hmin,
          ?_, ?_, ?_, ?_⟩
  · intro E _ _ K hK η hη g x hx_mem hx_min T u hu
    have hreg : ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ ≤
        ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
      let S : ℕ → E := fun t => ∑ s ∈ Finset.range t, g s
      let H : ℕ → E → ℝ := fun t z => (1 / (2 * η)) * ‖z‖ ^ 2 + ⟪S t, z⟫
      have hH_eq : ∀ t z, H t z = (1 / (2 * η)) * ‖z‖ ^ 2 + ∑ s ∈ Finset.range t, ⟪g s, z⟫ := by
        intro t z; simp only [H, S, sum_inner]
      have hH_step : ∀ t : ℕ,
          (1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2 ≤ H t (x (t + 1)) - H t (x t) := by
        intro t
        have hq := quad_opt_ge_norm_sq hK (α := 1 / η) (by positivity)
          (v := S t) (hx_mem t) (hx_mem (t + 1)) (by
            intro z hz
            have := hx_min t z hz
            simp only [← hH_eq] at this
            simpa only [H, one_div_mul_eq_div, div_div] using this)
        simpa only [H, one_div_mul_eq_div, div_div] using hq
      have htel :
          ∑ t ∈ Finset.range T, ((1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2 + ⟪g t, x (t + 1)⟫) ≤
            H T (x T) - H 0 (x 0) := by
        rw [← sum_range_telescope (fun t => H t (x t)) T]
        refine Finset.sum_le_sum fun t _ => ?_
        have hadd : H (t + 1) (x (t + 1)) = H t (x (t + 1)) + ⟪g t, x (t + 1)⟫ := by
          simp only [H, S, Finset.sum_range_succ, inner_add_left]; ring
        linarith [hH_step t]
      have hHT_le : H T (x T) ≤ H T u := by
        rw [hH_eq, hH_eq]; exact hx_min T u hu
      have hH0_nn : 0 ≤ H 0 (x 0) := by simp [H, S]; positivity
      have hHT_u : H T u = ‖u‖ ^ 2 / (2 * η) + ∑ t ∈ Finset.range T, ⟪g t, u⟫ := by
        rw [hH_eq]; ring
      have hamgm : ∀ t : ℕ,
          ⟪g t, x t - x (t + 1)⟫ - (1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2 ≤
            (η / 2) * ‖g t‖ ^ 2 := by
        intro t
        have hcs : ⟪g t, x t - x (t + 1)⟫ ≤ ‖g t‖ * ‖x (t + 1) - x t‖ := by
          calc ⟪g t, x t - x (t + 1)⟫ ≤ |⟪g t, x t - x (t + 1)⟫| := le_abs_self _
            _ ≤ ‖g t‖ * ‖x t - x (t + 1)‖ := abs_real_inner_le_norm _ _
            _ = ‖g t‖ * ‖x (t + 1) - x t‖ := by rw [norm_sub_rev]
        have hsq : 0 ≤ (η * ‖g t‖ - ‖x (t + 1) - x t‖) ^ 2 := sq_nonneg _
        have hmul : 2 * η * (‖g t‖ * ‖x (t + 1) - x t‖) ≤
            η ^ 2 * ‖g t‖ ^ 2 + ‖x (t + 1) - x t‖ ^ 2 := by nlinarith
        have hdiv : ‖g t‖ * ‖x (t + 1) - x t‖ ≤
            (η / 2) * ‖g t‖ ^ 2 + (1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2 := by
          have := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * η)).mpr hmul
          field_simp [hη.ne'] at this ⊢
          linarith
        linarith
      have hcomb :
          ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫ =
            ∑ t ∈ Finset.range T, ((1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2 + ⟪g t, x (t + 1)⟫) -
              ∑ t ∈ Finset.range T, ⟪g t, u⟫ +
              ∑ t ∈ Finset.range T, (⟪g t, x t - x (t + 1)⟫ - (1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [inner_sub_right, inner_sub_right]
        ring
      have hsum_amgm :
          ∑ t ∈ Finset.range T, (⟪g t, x t - x (t + 1)⟫ - (1 / (2 * η)) * ‖x (t + 1) - x t‖ ^ 2) ≤
            (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ => hamgm t
      linarith
    refine ⟨hreg, ?_⟩
    intro D G hDpos hGpos hT huD hgG hηeq
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
    have hsum_g : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
      calc ∑ t ∈ Finset.range T, ‖g t‖ ^ 2
          ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
            Finset.sum_le_sum fun t ht =>
              pow_le_pow_left₀ (norm_nonneg _) (hgG t (Finset.mem_range.mp ht)) 2
        _ = (T : ℝ) * G ^ 2 := by simp
    have hu_sq : ‖u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huD 2
    calc ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫
        ≤ ‖u‖ ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := hreg
      _ ≤ D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) := by gcongr
      _ = D * G * Real.sqrt (T : ℝ) := by
          rw [hηeq]
          have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
          field_simp [hDpos.ne', hGpos.ne', hsqrt_pos.ne']
          nlinarith [hsqT]
  · intro E _ _ η hη g T u
    have h := unconstrained_ogd_eq_ftrl η hη g T u
    exact ⟨h.1, h.2.2⟩
  · intro E _ _ K α G hα hG f g x hbtl_min hH_strong hft_sc hgrad_bdd T hT u hu
    have htel := ftl_sc_telescope f x hbtl_min T u hu
    have hstep : ∀ t : ℕ,
        (f t (x t) - f t (x (t + 1))) -
          (∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t)) ≤
          (G ^ 2 / (2 * α)) * ((1 : ℝ) / ((t : ℝ) + 1)) := by
      intro t
      have h1 := hft_sc t
      have h2 := hH_strong t
      have h3 : ⟪g t, x t - x (t + 1)⟫ ≤ G * ‖x (t + 1) - x t‖ := by
        calc ⟪g t, x t - x (t + 1)⟫ ≤ |⟪g t, x t - x (t + 1)⟫| := le_abs_self _
          _ ≤ ‖g t‖ * ‖x t - x (t + 1)‖ := abs_real_inner_le_norm _ _
          _ = ‖g t‖ * ‖x (t + 1) - x t‖ := by rw [norm_sub_rev]
          _ ≤ G * ‖x (t + 1) - x t‖ := mul_le_mul_of_nonneg_right (hgrad_bdd t) (norm_nonneg _)
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hdenom : 0 < 2 * α * ((t : ℝ) + 1) := by positivity
      have hsq : 0 ≤ (G - ((t : ℝ) + 1) * α * ‖x (t + 1) - x t‖) ^ 2 := sq_nonneg _
      have hc :
          G * ‖x (t + 1) - x t‖ - (((t : ℝ) + 1) * α / 2) * ‖x (t + 1) - x t‖ ^ 2 ≤
            (G ^ 2 / (2 * α)) * ((1 : ℝ) / ((t : ℝ) + 1)) := by
        rw [show (G ^ 2 / (2 * α)) * ((1 : ℝ) / ((t : ℝ) + 1)) =
            G ^ 2 / (2 * α * ((t : ℝ) + 1)) by ring, le_div_iff₀ hdenom]
        nlinarith [hsq]
      linarith
    calc ∑ t ∈ Finset.range T, (f t (x t) - f t u)
        ≤ ∑ t ∈ Finset.range T,
            ((f t (x t) - f t (x (t + 1))) -
              (∑ s ∈ Finset.range t, f s (x (t + 1)) - ∑ s ∈ Finset.range t, f s (x t))) := htel
      _ ≤ ∑ t ∈ Finset.range T, (G ^ 2 / (2 * α)) * ((1 : ℝ) / ((t : ℝ) + 1)) :=
            Finset.sum_le_sum fun t _ => hstep t
      _ = (G ^ 2 / (2 * α)) * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (G ^ 2 / (2 * α)) * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log T hT) (by positivity)
  · intro E _ _ μ B hμ hB y T hT u hy x
    have hpyth_all : ∀ t : ℕ, ∀ z : E,
        ∑ s ∈ Finset.range t, (μ / 2) * ‖z - y s‖ ^ 2 =
          ∑ s ∈ Finset.range t, (μ / 2) * ‖x t - y s‖ ^ 2 +
            ((t : ℝ) * μ / 2) * ‖z - x t‖ ^ 2 := by
      intro t z
      cases t with
      | zero => simp
      | succ k =>
        have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hsum_y : ∑ s ∈ Finset.range (k + 1), y s = ((k + 1 : ℕ) : ℝ) • x (k + 1) := by
          simp only [x, Nat.succ_ne_zero, ↓reduceIte, smul_smul]
          rw [mul_inv_cancel₀ hk1.ne', one_smul]
        have hexp : ∀ s,
            ‖z - y s‖ ^ 2 =
              ‖x (k + 1) - y s‖ ^ 2 + ‖z - x (k + 1)‖ ^ 2 +
                2 * ⟪z - x (k + 1), x (k + 1) - y s⟫ := by
          intro s
          have hsub : z - y s = (z - x (k + 1)) + (x (k + 1) - y s) := by abel
          rw [hsub, norm_add_sq_real]; ring
        have hzero : ∑ s ∈ Finset.range (k + 1), (x (k + 1) - y s) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_y, Finset.sum_const, Finset.card_range,
            nsmul_eq_smul_cast ℝ, sub_self]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum]
        rw [hzero, inner_zero_right, mul_zero, add_zero, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    have hx_min : ∀ t : ℕ, ∀ z ∈ (Set.univ : Set E),
        ∑ s ∈ Finset.range t, (μ / 2) * ‖x t - y s‖ ^ 2 ≤
          ∑ s ∈ Finset.range t, (μ / 2) * ‖z - y s‖ ^ 2 := by
      intro t z _
      rw [hpyth_all t z]
      have : 0 ≤ ((t : ℝ) * μ / 2) * ‖z - x t‖ ^ 2 := by positivity
      linarith
    have htel := ftl_sc_telescope (K := Set.univ) (fun s z => (μ / 2) * ‖z - y s‖ ^ 2) x
      hx_min T u (Set.mem_univ _)
    have hx_bdd : ∀ t < T, ‖x t‖ ≤ B := by
      intro t ht
      cases t with
      | zero => simp [x, hB]
      | succ k =>
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        simp only [x, Nat.succ_ne_zero, ↓reduceIte, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
        have hsum_n : ‖∑ s ∈ Finset.range (k + 1), y s‖ ≤ ((k + 1 : ℕ) : ℝ) * B := by
          calc ‖∑ s ∈ Finset.range (k + 1), y s‖
              ≤ ∑ s ∈ Finset.range (k + 1), ‖y s‖ := norm_sum_le _ _
            _ ≤ ∑ _s ∈ Finset.range (k + 1), B :=
                Finset.sum_le_sum fun s hs => hy s (lt_trans (Finset.mem_range.mp hs) ht)
            _ = ((k + 1 : ℕ) : ℝ) * B := by simp
        calc (((k + 1 : ℕ) : ℝ)⁻¹) * ‖∑ s ∈ Finset.range (k + 1), y s‖
            ≤ (((k + 1 : ℕ) : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * B) :=
              mul_le_mul_of_nonneg_left hsum_n (inv_nonneg.mpr hpos.le)
          _ = B := by field_simp [hpos.ne']
    have hstep : ∀ t < T,
        ((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖x (t + 1) - y t‖ ^ 2) -
          (∑ s ∈ Finset.range t, (μ / 2) * ‖x (t + 1) - y s‖ ^ 2 -
            ∑ s ∈ Finset.range t, (μ / 2) * ‖x t - y s‖ ^ 2) ≤
          2 * μ * B ^ 2 * ((1 : ℝ) / ((t : ℝ) + 1)) := by
      intro t ht
      rw [hpyth_all t (x (t + 1))]
      cases t with
      | zero =>
        have h0 : ‖x 0 - y 0‖ ≤ B := by simpa [x] using hy 0 ht
        have hsq : ‖x 0 - y 0‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
        have h1 : 0 ≤ (μ / 2) * ‖x 1 - y 0‖ ^ 2 := by positivity
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, sub_self, sub_zero, zero_add,
          div_one, mul_one]
        nlinarith
      | succ k =>
        set m : ℕ := k + 1
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hS : ∑ s ∈ Finset.range m, y s = (m : ℝ) • x m := by
          simp only [x, Nat.succ_ne_zero, ↓reduceIte, smul_smul]
          rw [mul_inv_cancel₀ hmpos.ne', one_smul]
        have hx_next : x (m + 1) = ((m : ℝ) / ((m : ℝ) + 1)) • x m + ((m : ℝ) + 1)⁻¹ • y m := by
          simp only [x, Nat.succ_ne_zero, ↓reduceIte, Finset.sum_range_succ, hS,
            Nat.cast_add, Nat.cast_one, smul_add, smul_smul]
          congr 2
          field_simp [hm1pos.ne']
        have hrel1 : x (m + 1) - y m = ((m : ℝ) / ((m : ℝ) + 1)) • (x m - y m) := by
          rw [hx_next, smul_sub]
          have hc : ((m : ℝ) + 1)⁻¹ - 1 = -((m : ℝ) / ((m : ℝ) + 1)) := by
            field_simp [hm1pos.ne']; ring
          calc ((m : ℝ) / ((m : ℝ) + 1)) • x m + ((m : ℝ) + 1)⁻¹ • y m - y m
              = ((m : ℝ) / ((m : ℝ) + 1)) • x m + (((m : ℝ) + 1)⁻¹ - 1) • y m := by
                  rw [sub_smul, one_smul]; abel
            _ = ((m : ℝ) / ((m : ℝ) + 1)) • x m - ((m : ℝ) / ((m : ℝ) + 1)) • y m := by
                  rw [hc, neg_smul, sub_eq_add_neg]
        have hrel2 : x (m + 1) - x m = (-(1 / ((m : ℝ) + 1))) • (x m - y m) := by
          rw [hx_next, neg_smul, smul_sub]
          have hc : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
            field_simp [hm1pos.ne']; ring
          calc ((m : ℝ) / ((m : ℝ) + 1)) • x m + ((m : ℝ) + 1)⁻¹ • y m - x m
              = ((m : ℝ) / ((m : ℝ) + 1) - 1) • x m + (1 / ((m : ℝ) + 1)) • y m := by
                  rw [sub_smul, one_smul, one_div]; abel
            _ = -((1 / ((m : ℝ) + 1)) • x m - (1 / ((m : ℝ) + 1)) • y m) := by
                  rw [hc, neg_smul]; abel
        rw [hrel1, hrel2, norm_smul, norm_smul,
          Real.norm_of_nonneg (div_nonneg hmpos.le hm1pos.le),
          Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)),
          mul_pow, mul_pow]
        have halg :
            ((μ / 2) * ‖x m - y m‖ ^ 2 -
              (μ / 2) * (((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * ‖x m - y m‖ ^ 2)) -
              (∑ s ∈ Finset.range m, (μ / 2) * ‖x m - y s‖ ^ 2 +
                ((m : ℝ) * μ / 2) * ((1 / ((m : ℝ) + 1)) ^ 2 * ‖x m - y m‖ ^ 2) -
                ∑ s ∈ Finset.range m, (μ / 2) * ‖x m - y s‖ ^ 2) =
              (μ / 2) * (1 / ((m : ℝ) + 1)) * ‖x m - y m‖ ^ 2 := by
          field_simp [hm1pos.ne']
          ring
        rw [halg]
        have hd_le : ‖x m - y m‖ ≤ 2 * B := by
          calc ‖x m - y m‖ ≤ ‖x m‖ + ‖y m‖ := norm_sub_le _ _
            _ ≤ B + B := add_le_add (hx_bdd m ht) (hy m ht)
            _ = 2 * B := by ring
        have hd_sq : ‖x m - y m‖ ^ 2 ≤ 4 * B ^ 2 := by
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hd_le 2]
        have hmul := mul_le_mul_of_nonneg_left hd_sq
          (by positivity : 0 ≤ (μ / 2) * (1 / ((m : ℝ) + 1)))
        linarith
    calc ∑ t ∈ Finset.range T, ((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖u - y t‖ ^ 2)
        ≤ ∑ t ∈ Finset.range T,
            (((μ / 2) * ‖x t - y t‖ ^ 2 - (μ / 2) * ‖x (t + 1) - y t‖ ^ 2) -
              (∑ s ∈ Finset.range t, (μ / 2) * ‖x (t + 1) - y s‖ ^ 2 -
                ∑ s ∈ Finset.range t, (μ / 2) * ‖x t - y s‖ ^ 2)) := htel
      _ ≤ ∑ t ∈ Finset.range T, 2 * μ * B ^ 2 * ((1 : ℝ) / ((t : ℝ) + 1)) :=
            Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
      _ = 2 * μ * B ^ 2 * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * μ * B ^ 2 * (1 + Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log T hT) (by positivity)

/-! ### Part 2: AdaGrad-Norm Self-Tuning, Data-Adaptive Regret & Log-Sum Lemma -/

private lemma sqrt_diff_step_bounds {s0 s1 : ℝ} (h0 : 0 ≤ s0) (hle : s0 ≤ s1) :
    Real.sqrt s1 - Real.sqrt s0 ≤ (s1 - s0) / Real.sqrt s1 ∧
    (s1 - s0) / Real.sqrt s1 ≤ 2 * (Real.sqrt s1 - Real.sqrt s0) := by
  by_cases hs1 : s1 = 0
  · have hs0 : s0 = 0 := le_antisymm (by linarith) h0
    simp [hs0, hs1]
  · have hs1pos : 0 < s1 := lt_of_le_of_ne (le_trans h0 hle) (Ne.symm hs1)
    have hr1 : 0 < Real.sqrt s1 := Real.sqrt_pos.mpr hs1pos
    have hr0le : Real.sqrt s0 ≤ Real.sqrt s1 := Real.sqrt_le_sqrt hle
    have hfact : s1 - s0 = (Real.sqrt s1 - Real.sqrt s0) * (Real.sqrt s1 + Real.sqrt s0) := by
      nlinarith [Real.sq_sqrt hs1pos.le, Real.sq_sqrt h0]
    rw [hfact]
    constructor
    · rw [le_div_iff₀ hr1]
      nlinarith [Real.sqrt_nonneg s0, Real.sqrt_nonneg s1]
    · rw [div_le_iff₀ hr1]
      nlinarith [Real.sqrt_nonneg s0, Real.sqrt_nonneg s1]

/-- **Theorem 2 (`O-10`)**: Duchi–Hazan–Singer / Levy two-sided self-tuning lemma (all `ε ≥ 0`),
data-adaptive AdaGrad-Norm regret in ANY real inner product space `E` (zero prior knowledge of `G`
or `T`, handling `ε = 0` sparsity cleanly!), explicit `ballProj` corollary, ONS / diagonal-AdaGrad
exact log-sum lemma, and coordinatewise Cauchy–Schwarz dominance. -/
theorem adagrad_norm_universal_regret_and_log_sum :
    -- (1) Two-sided self-tuning lemma (all ε ≥ 0, using Lean's 0 / 0 = 0 convention)
    (∀ (ε : ℝ) (_hε : 0 ≤ ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      Real.sqrt (S T) - Real.sqrt ε ≤ ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ∧
      ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ≤ 2 * (Real.sqrt (S T) - Real.sqrt ε)) ∧
    -- (2) Data-adaptive AdaGrad-Norm regret in arbitrary real inner product space E (all ε ≥ 0, c > 0)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (D c ε : ℝ) (_hD : 0 ≤ D) (_hc : 0 < c) (_hε : 0 ≤ ε)
      (g w : ℕ → E) (u : E)
      (_hdom : ∀ t : ℕ, ‖w t - u‖ ≤ D)
      (_hstep : ∀ t : ℕ,
        let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
        let η : ℝ := if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))
        ‖w (t + 1) - u‖ ≤ ‖(w t - η • g t) - u‖)
      (T : ℕ),
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        (D ^ 2 / (2 * c) + c) * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) -
          c * Real.sqrt ε ∧
      (0 < D → c = D / Real.sqrt 2 →
        ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
          Real.sqrt 2 * D * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2))) ∧
    -- (3) Explicit ballProj AdaGrad-Norm instantiation (radius R, diameter D = 2R)
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (R ε : ℝ) (_hR : 0 < R) (_hε : 0 ≤ ε) (g : ℕ → E) (u : E) (_hu : ‖u‖ ≤ R) (T : ℕ),
      let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
      let c : ℝ := (2 * R) / Real.sqrt 2
      let w : ℕ → E := fun k => Nat.rec 0 (fun t wt =>
        ballProj R (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) • g t)) k
      ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
        2 * Real.sqrt 2 * R * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2)) ∧
    -- (4) Exact ONS / Diagonal-AdaGrad Log-Sum Lemma
    (∀ (ε : ℝ) (_hε : 0 < ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
      let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
      ∑ t ∈ Finset.range T, a t / S (t + 1) ≤ Real.log (S T / ε)) ∧
    -- (5) d-coordinate diagonal-AdaGrad log-sum bound & Cauchy-Schwarz dominance
    (∀ (d : ℕ) (ε G : ℝ) (_hε : 0 < ε) (_hG : 0 ≤ G)
      (g : ℕ → Fin d → ℝ) (T : ℕ) (_hg : ∀ t < T, ∀ j : Fin d, |g t j| ≤ G),
      ∑ j : Fin d, ∑ t ∈ Finset.range T,
          (g t j) ^ 2 / (ε + ∑ s ∈ Finset.range (t + 1), (g s j) ^ 2) ≤
        (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) ∧
      ∑ j : Fin d, Real.sqrt (ε + ∑ t ∈ Finset.range T, (g t j) ^ 2) ≤
        Real.sqrt (d : ℝ) *
          Real.sqrt ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2)) := by
  have hself :
      ∀ (ε : ℝ) (_hε : 0 ≤ ε) (a : ℕ → ℝ) (_ha : ∀ t : ℕ, 0 ≤ a t) (T : ℕ),
        let S : ℕ → ℝ := fun t => ε + ∑ s ∈ Finset.range t, a s
        Real.sqrt (S T) - Real.sqrt ε ≤ ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ∧
        ∑ t ∈ Finset.range T, a t / Real.sqrt (S (t + 1)) ≤ 2 * (Real.sqrt (S T) - Real.sqrt ε) := by
    intro ε hε a ha T S
    induction T with
    | zero => simp [S]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hSk : 0 ≤ S k := add_nonneg hε (Finset.sum_nonneg fun s _ => ha s)
      have hSsucc : S (k + 1) = S k + a k := by
        simp only [S, Finset.sum_range_succ]; ring
      have hstep := sqrt_diff_step_bounds hSk (by linarith [ha k] : S k ≤ S (k + 1))
      rw [show S (k + 1) - S k = a k by linarith] at hstep
      exact ⟨by linarith [ih.1, hstep.1], by linarith [ih.2, hstep.2]⟩
  have hadagrad :
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (D c ε : ℝ) (_hD : 0 ≤ D) (_hc : 0 < c) (_hε : 0 ≤ ε)
        (g w : ℕ → E) (u : E)
        (_hdom : ∀ t : ℕ, ‖w t - u‖ ≤ D)
        (_hstep : ∀ t : ℕ,
          let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
          let η : ℝ := if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))
          ‖w (t + 1) - u‖ ≤ ‖(w t - η • g t) - u‖)
        (T : ℕ),
        ∑ t ∈ Finset.range T, ⟪g t, w t - u⟫ ≤
          (D ^ 2 / (2 * c) + c) * Real.sqrt (ε + ∑ t ∈ Finset.range T, ‖g t‖ ^ 2) -
            c * Real.sqrt ε := by
    intro E _ _ D c ε hD hc hε g w u hdom hstep T
    let S : ℕ → ℝ := fun k => ε + ∑ s ∈ Finset.range k, ‖g s‖ ^ 2
    have hS_nn : ∀ k, 0 ≤ S k := fun k =>
      add_nonneg hε (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hd_le : ∀ k, ‖w k - u‖ ^ 2 ≤ D ^ 2 := fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (hdom k) 2
    have hinv : ∀ k : ℕ,
        ∑ t ∈ Finset.range k, ⟪g t, w t - u⟫ ≤
          (D ^ 2 - ‖w k - u‖ ^ 2) * (Real.sqrt (S k) / (2 * c)) +
            c * (Real.sqrt (S k) - Real.sqrt ε) := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, S, Finset.sum_empty, add_zero, sub_self,
          mul_zero]
        exact mul_nonneg (by linarith [hd_le 0]) (by positivity)
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hSsucc : S (m + 1) = S m + ‖g m‖ ^ 2 := by
          simp only [S, Finset.sum_range_succ]; ring
        have hSle : S m ≤ S (m + 1) := by linarith [sq_nonneg ‖g m‖]
        by_cases h0 : S (m + 1) = 0
        · have hgm0 : g m = 0 := by
            have hsq0 : ‖g m‖ ^ 2 = 0 := by linarith [hS_nn m, sq_nonneg ‖g m‖]
            exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g m)])
          have hSm0 : S m = 0 := le_antisymm (by linarith) (hS_nn m)
          simp only [hgm0, h0, hSm0, Real.sqrt_zero, inner_zero_left, add_zero, zero_div, mul_zero]
          simp only [hSm0, Real.sqrt_zero, zero_div, mul_zero] at ih
          exact ih
        · have hSpos : 0 < S (m + 1) := lt_of_le_of_ne (hS_nn (m + 1)) (Ne.symm h0)
          have hroot_pos : 0 < Real.sqrt (S (m + 1)) := Real.sqrt_pos.mpr hSpos
          set η : ℝ := c / Real.sqrt (S (m + 1))
          have hηpos : 0 < η := div_pos hc hroot_pos
          have hst : ‖w (m + 1) - u‖ ≤ ‖(w m - η • g m) - u‖ := by
            simpa only [S, η, h0, ↓reduceIte] using hstep m
          have hsq : ‖w (m + 1) - u‖ ^ 2 ≤
              ‖w m - u‖ ^ 2 - 2 * η * ⟪g m, w m - u⟫ + η ^ 2 * ‖g m‖ ^ 2 := by
            have hp := pow_le_pow_left₀ (norm_nonneg _) hst 2
            have hrew : (w m - η • g m) - u = (w m - u) - η • g m := by abel
            rw [hrew, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hηpos.le,
              real_inner_smul_right, real_inner_comm (w m - u) (g m)] at hp
            linarith
          have h1step :
              ⟪g m, w m - u⟫ ≤
                (‖w m - u‖ ^ 2 - ‖w (m + 1) - u‖ ^ 2) * (Real.sqrt (S (m + 1)) / (2 * c)) +
                  (c / 2) * (‖g m‖ ^ 2 / Real.sqrt (S (m + 1))) := by
            have hdiv := mul_le_mul_of_nonneg_right
              (show 2 * η * ⟪g m, w m - u⟫ ≤
                  ‖w m - u‖ ^ 2 - ‖w (m + 1) - u‖ ^ 2 + η ^ 2 * ‖g m‖ ^ 2 by linarith)
              (by positivity : 0 ≤ 1 / (2 * η))
            have hinv_eq : 1 / (2 * η) = Real.sqrt (S (m + 1)) / (2 * c) := by
              simp only [η]; field_simp [hc.ne', hroot_pos.ne']
            have hη_eq : η ^ 2 * ‖g m‖ ^ 2 * (1 / (2 * η)) =
                (c / 2) * (‖g m‖ ^ 2 / Real.sqrt (S (m + 1))) := by
              simp only [η]; field_simp [hc.ne', hroot_pos.ne']
            have hlhs_eq : 2 * η * ⟪g m, w m - u⟫ * (1 / (2 * η)) = ⟪g m, w m - u⟫ := by
              field_simp [hηpos.ne']
            rw [hlhs_eq, add_mul, hη_eq, hinv_eq] at hdiv
            exact hdiv
          have htune := (sqrt_diff_step_bounds (hS_nn m) hSle).2
          rw [show S (m + 1) - S m = ‖g m‖ ^ 2 by linarith] at htune
          have htune_c :
              (c / 2) * (‖g m‖ ^ 2 / Real.sqrt (S (m + 1))) ≤
                c * (Real.sqrt (S (m + 1)) - Real.sqrt (S m)) := by nlinarith
          have hmono :
              0 ≤ (D ^ 2 - ‖w m - u‖ ^ 2) *
                ((Real.sqrt (S (m + 1)) - Real.sqrt (S m)) / (2 * c)) :=
            mul_nonneg (by linarith [hd_le m])
              (div_nonneg (by linarith [Real.sqrt_le_sqrt hSle]) (by positivity))
          have hcomb_rhs :
              (D ^ 2 - ‖w m - u‖ ^ 2) * (Real.sqrt (S m) / (2 * c)) +
                (‖w m - u‖ ^ 2 - ‖w (m + 1) - u‖ ^ 2) * (Real.sqrt (S (m + 1)) / (2 * c)) +
                (D ^ 2 - ‖w m - u‖ ^ 2) *
                  ((Real.sqrt (S (m + 1)) - Real.sqrt (S m)) / (2 * c)) =
                (D ^ 2 - ‖w (m + 1) - u‖ ^ 2) * (Real.sqrt (S (m + 1)) / (2 * c)) := by
            ring
          linarith
    have hT := hinv T
    have hdrop : 0 ≤ ‖w T - u‖ ^ 2 * (Real.sqrt (S T) / (2 * c)) := by positivity
    have hrew : D ^ 2 * (Real.sqrt (S T) / (2 * c)) + c * (Real.sqrt (S T) - Real.sqrt ε) =
        (D ^ 2 / (2 * c) + c) * Real.sqrt (S T) - c * Real.sqrt ε := by ring
    linarith
  refine ⟨hself, ?_, ?_, ?_, ?_⟩
  · intro E _ _ D c ε hD hc hε g w u hdom hstep T
    have h := hadagrad D c ε hD hc hε g w u hdom hstep T
    refine ⟨h, ?_⟩
    intro hDpos hceq
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef : D ^ 2 / (2 * c) + c = Real.sqrt 2 * D := by
      rw [hceq]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hDpos.ne', hrt2.ne']
      nlinarith [hsq2]
    have hsub : 0 ≤ c * Real.sqrt ε := by positivity
    rw [hcoef] at h
    linarith
  · intro E _ _ R ε hR hε g u hu T S c w
    have hdom : ∀ t : ℕ, ‖w t - u‖ ≤ 2 * R := by
      intro t
      have hwn : ‖w t‖ ≤ R := by
        cases t with
        | zero => simp [w, hR.le]
        | succ k =>
          exact (ballProj_mem_and_nonexpansive hR.le _ u hu).1
      calc ‖w t - u‖ ≤ ‖w t‖ + ‖u‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hwn hu
        _ = 2 * R := by ring
    have hstep : ∀ t : ℕ,
        ‖w (t + 1) - u‖ ≤
          ‖(w t - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) • g t) - u‖ :=
      fun t => (ballProj_mem_and_nonexpansive hR.le _ u hu).2
    have h := hadagrad (2 * R) c ε (by positivity) (by positivity) hε g w u hdom hstep T
    have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef : (2 * R) ^ 2 / (2 * c) + c = 2 * Real.sqrt 2 * R := by
      simp only [c]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp [hR.ne', hrt2.ne']
      nlinarith [hsq2]
    have hsub : 0 ≤ c * Real.sqrt ε := by positivity
    rw [hcoef] at h
    linarith
  · intro ε hε a ha T S
    induction T with
    | zero => simp [S, div_self hε.ne']
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hSk : 0 < S k := lt_of_lt_of_le hε (by
        simp only [S]; linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.range k) => ha s])
      have hSsucc : S (k + 1) = S k + a k := by
        simp only [S, Finset.sum_range_succ]; ring
      have hS1pos : 0 < S (k + 1) := by linarith [ha k]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hSk hS1pos)
      rw [Real.log_div hSk.ne' hS1pos.ne'] at hlog
      have hstep : a k / S (k + 1) ≤ Real.log (S (k + 1)) - Real.log (S k) := by
        have hfrac : S k / S (k + 1) - 1 = -(a k / S (k + 1)) := by
          field_simp [hS1pos.ne']; linarith
        linarith
      rw [Real.log_div hS1pos.ne' hε.ne']
      rw [Real.log_div hSk.ne' hε.ne'] at ih
      linarith
  · intro d ε G hε hG g T hg
    have hlogsum :
        ∀ (ε0 : ℝ) (_ : 0 < ε0) (a : ℕ → ℝ) (_ : ∀ t, 0 ≤ a t),
          ∑ t ∈ Finset.range T, a t / (ε0 + ∑ s ∈ Finset.range (t + 1), a s) ≤
            Real.log ((ε0 + ∑ t ∈ Finset.range T, a t) / ε0) := by
      intro ε0 hε0 a ha
      induction T with
      | zero => simp [div_self hε0.ne']
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hSk : 0 < ε0 + ∑ s ∈ Finset.range k, a s :=
          lt_of_lt_of_le hε0 (by linarith [Finset.sum_nonneg fun s (_ : s ∈ Finset.range k) => ha s])
        have hS1 : ε0 + ∑ s ∈ Finset.range (k + 1), a s =
            (ε0 + ∑ s ∈ Finset.range k, a s) + a k := by rw [Finset.sum_range_succ]; ring
        have hS1pos : 0 < ε0 + ∑ s ∈ Finset.range (k + 1), a s := by linarith [ha k]
        have hl := Real.log_le_sub_one_of_pos (div_pos hSk hS1pos)
        rw [Real.log_div hSk.ne' hS1pos.ne'] at hl
        have hf : (ε0 + ∑ s ∈ Finset.range k, a s) / (ε0 + ∑ s ∈ Finset.range (k + 1), a s) - 1 =
            -(a k / (ε0 + ∑ s ∈ Finset.range (k + 1), a s)) := by
          field_simp [hS1pos.ne']; linarith
        rw [Real.log_div hSk.ne' hε0.ne'] at ih
        rw [Real.log_div hS1pos.ne' hε0.ne']
        linarith
    constructor
    · calc ∑ j : Fin d, ∑ t ∈ Finset.range T,
              (g t j) ^ 2 / (ε + ∑ s ∈ Finset.range (t + 1), (g s j) ^ 2)
          ≤ ∑ j : Fin d, Real.log ((ε + ∑ t ∈ Finset.range T, (g t j) ^ 2) / ε) :=
            Finset.sum_le_sum fun j _ => hlogsum ε hε (fun t => (g t j) ^ 2) (fun _ => sq_nonneg _)
        _ ≤ ∑ _j : Fin d, Real.log (1 + (T : ℝ) * G ^ 2 / ε) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hsum_le : ∑ t ∈ Finset.range T, (g t j) ^ 2 ≤ (T : ℝ) * G ^ 2 := by
              calc ∑ t ∈ Finset.range T, (g t j) ^ 2
                  ≤ ∑ _t ∈ Finset.range T, G ^ 2 :=
                    Finset.sum_le_sum fun t ht => by
                      have habs := hg t (Finset.mem_range.mp ht) j
                      nlinarith [sq_abs (g t j)]
                _ = (T : ℝ) * G ^ 2 := by simp
            have hpos : 0 < (ε + ∑ t ∈ Finset.range T, (g t j) ^ 2) / ε :=
              div_pos (lt_of_lt_of_le hε (by linarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.range T) => sq_nonneg (g t j)])) hε
            refine Real.log_le_log hpos ?_
            rw [add_div, div_self hε.ne']
            linarith [div_le_div_of_nonneg_right hsum_le hε.le]
        _ = (d : ℝ) * Real.log (1 + (T : ℝ) * G ^ 2 / ε) := by simp
    · let s : Fin d → ℝ := fun j => ε + ∑ t ∈ Finset.range T, (g t j) ^ 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun _ => (1 : ℝ)) (fun j => Real.sqrt (s j))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
      have hsq_s : ∑ j : Fin d, Real.sqrt (s j) ^ 2 =
          (d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2 := by
        calc ∑ j : Fin d, Real.sqrt (s j) ^ 2
            = ∑ j : Fin d, s j := Finset.sum_congr rfl fun j _ =>
                Real.sq_sqrt (add_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
          _ = (d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2 := by
                simp only [s, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [hsq_s] at hcs
      have hrhs_sq :
          (Real.sqrt (d : ℝ) *
            Real.sqrt ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2)) ^ 2 =
            (d : ℝ) * ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
          Real.sq_sqrt (add_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      have hnn_l : 0 ≤ ∑ j : Fin d, Real.sqrt (s j) :=
        Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
      have hnn_r : 0 ≤ Real.sqrt (d : ℝ) *
          Real.sqrt ((d : ℝ) * ε + ∑ j : Fin d, ∑ t ∈ Finset.range T, (g t j) ^ 2) := by positivity
      nlinarith

/-! ### Part 3: FTL Linear Failure & Exact `Fin T → Bool` Rademacher Minimax Lower Bound -/

def altGrad (t : ℕ) : ℝ :=
  if t = 0 then (1 / 2 : ℝ) else (-1 : ℝ) ^ t

def altFTL (t : ℕ) : ℝ :=
  if t = 0 then (0 : ℝ) else (-1 : ℝ) ^ t

private lemma altGrad_cumSum (t : ℕ) :
    ∑ s ∈ Finset.range (t + 1), altGrad s = (1 / 2 : ℝ) * (-1 : ℝ) ^ t := by
  induction t with
  | zero => simp [altGrad]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [altGrad, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
    ring

def radSign (b : Bool) : ℝ := if b then 1 else -1

def radSum (T : ℕ) (σ : Fin T → Bool) : ℝ :=
  ∑ t : Fin T, radSign (σ t)

private def finSuccBoolEquiv (T : ℕ) : (Bool × (Fin T → Bool)) ≃ (Fin (T + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun σ := (σ 0, Fin.tail σ)
  left_inv p := by ext <;> simp [Fin.tail]
  right_inv σ := by ext i; cases i using Fin.cases <;> simp [Fin.tail]

private lemma radSum_even_moments (T : ℕ) :
    ∑ σ : Fin T → Bool, radSum T σ ^ 2 = (T : ℝ) * (2 : ℝ) ^ T ∧
    ∑ σ : Fin T → Bool, radSum T σ ^ 4 = (3 * (T : ℝ) ^ 2 - 2 * (T : ℝ)) * (2 : ℝ) ^ T := by
  induction T with
  | zero =>
    constructor <;> simp [radSum]
  | succ k ih =>
    have hsplit : ∀ (F : ℝ → ℝ),
        ∑ σ : Fin (k + 1) → Bool, F (radSum (k + 1) σ) =
          ∑ τ : Fin k → Bool, (F (radSum k τ + 1) + F (radSum k τ - 1)) := by
      intro F
      rw [← Equiv.sum_comp (finSuccBoolEquiv k)]
      rw [Fintype.sum_prod_type]
      simp only [finSuccBoolEquiv, Equiv.coe_fn_mk, Fintype.sum_bool]
      have hcons : ∀ b τ, radSum (k + 1) (Fin.cons b τ) = radSign b + radSum k τ := by
        intro b τ
        unfold radSum
        rw [Fin.sum_univ_succ]
        simp
      simp_rw [hcons, radSign]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      ring_nf
    have hcard : (∑ _τ : Fin k → Bool, (1 : ℝ)) = (2 : ℝ) ^ k := by
      simp [Fintype.card_pi, Fintype.card_bool]
    constructor
    · rw [hsplit (fun x => x ^ 2)]
      have hsimp : ∑ τ : Fin k → Bool, ((radSum k τ + 1) ^ 2 + (radSum k τ - 1) ^ 2) =
          2 * ∑ τ : Fin k → Bool, radSum k τ ^ 2 + 2 * ∑ _τ : Fin k → Bool, (1 : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [hsimp, ih.1, hcard, pow_succ]
      push_cast; ring
    · rw [hsplit (fun x => x ^ 4)]
      have hsimp : ∑ τ : Fin k → Bool, ((radSum k τ + 1) ^ 4 + (radSum k τ - 1) ^ 4) =
          2 * ∑ τ : Fin k → Bool, radSum k τ ^ 4 +
            12 * ∑ τ : Fin k → Bool, radSum k τ ^ 2 +
            2 * ∑ _τ : Fin k → Bool, (1 : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by ring
      rw [hsimp, ih.2, ih.1, hcard, pow_succ]
      push_cast; ring

private lemma rademacher_l1_lower_bound (T : ℕ) (hT : 1 ≤ T) :
    (2 : ℝ) ^ T * Real.sqrt ((T : ℝ) / 3) ≤ ∑ σ : Fin T → Bool, |radSum T σ| := by
  set N : ℝ := (2 : ℝ) ^ T
  have hNpos : 0 < N := by positivity
  set s1 : ℝ := ∑ σ : Fin T → Bool, |radSum T σ|
  set s2 : ℝ := ∑ σ : Fin T → Bool, radSum T σ ^ 2
  set s3 : ℝ := ∑ σ : Fin T → Bool, |radSum T σ| ^ 3
  set s4 : ℝ := ∑ σ : Fin T → Bool, radSum T σ ^ 4
  have hcs1 : s2 ^ 2 ≤ s1 * s3 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
      (fun σ => Real.sqrt |radSum T σ|)
      (fun σ => Real.sqrt |radSum T σ| * |radSum T σ|)
    have hL : ∑ σ : Fin T → Bool,
        Real.sqrt |radSum T σ| * (Real.sqrt |radSum T σ| * |radSum T σ|) = s2 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hsq : Real.sqrt |radSum T σ| * Real.sqrt |radSum T σ| = |radSum T σ| :=
        Real.mul_self_sqrt (abs_nonneg _)
      calc Real.sqrt |radSum T σ| * (Real.sqrt |radSum T σ| * |radSum T σ|)
          = (Real.sqrt |radSum T σ| * Real.sqrt |radSum T σ|) * |radSum T σ| := by ring
        _ = |radSum T σ| * |radSum T σ| := by rw [hsq]
        _ = radSum T σ ^ 2 := by rw [← sq, sq_abs]
    have hR1 : ∑ σ : Fin T → Bool, Real.sqrt |radSum T σ| ^ 2 = s1 :=
      Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (abs_nonneg _)
    have hR2 : ∑ σ : Fin T → Bool, (Real.sqrt |radSum T σ| * |radSum T σ|) ^ 2 = s3 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]; ring
    rw [hL, hR1, hR2] at h
    exact h
  have hcs2 : s3 ^ 2 ≤ s2 * s4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Bool))
      (fun σ => |radSum T σ|) (fun σ => radSum T σ ^ 2)
    have hL : ∑ σ : Fin T → Bool, |radSum T σ| * radSum T σ ^ 2 = s3 := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← sq_abs (radSum T σ)]; ring
    have hR1 : ∑ σ : Fin T → Bool, |radSum T σ| ^ 2 = s2 :=
      Finset.sum_congr rfl fun σ _ => sq_abs _
    have hR2 : ∑ σ : Fin T → Bool, (radSum T σ ^ 2) ^ 2 = s4 :=
      Finset.sum_congr rfl fun σ _ => by ring
    rw [hL, hR1, hR2] at h
    exact h
  have hm := radSum_even_moments T
  have hs2_eq : s2 = (T : ℝ) * N := hm.1
  have hs4_le : s4 ≤ 3 * (T : ℝ) ^ 2 * N := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    rw [show s4 = (3 * (T : ℝ) ^ 2 - 2 * (T : ℝ)) * N from hm.2]
    nlinarith
  have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs2_pos : 0 < s2 := by rw [hs2_eq]; positivity
  have hcube : s2 ^ 3 ≤ s1 ^ 2 * s4 := by
    have h1 : s2 ^ 4 ≤ s1 ^ 2 * s3 ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg s2) hcs1 2
      nlinarith
    have h2 : s1 ^ 2 * s3 ^ 2 ≤ s1 ^ 2 * (s2 * s4) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg s1)
    nlinarith
  have hsq_goal : (N * Real.sqrt ((T : ℝ) / 3)) ^ 2 ≤ s1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (T : ℝ) / 3)]
    have h1 : s2 ^ 3 ≤ s1 ^ 2 * (3 * (T : ℝ) ^ 2 * N) :=
      le_trans hcube (mul_le_mul_of_nonneg_left hs4_le (sq_nonneg s1))
    rw [hs2_eq] at h1
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hpos_fac : 0 < 3 * (T : ℝ) ^ 2 * N := by positivity
    nlinarith
  have hnn_l : 0 ≤ N * Real.sqrt ((T : ℝ) / 3) := by positivity
  nlinarith

private def bitFlip {T : ℕ} (t : Fin T) : (Fin T → Bool) ≃ (Fin T → Bool) where
  toFun σ := Function.update σ t (!σ t)
  invFun σ := Function.update σ t (!σ t)
  left_inv σ := by ext s; by_cases h : s = t <;> simp [h]
  right_inv σ := by ext s; by_cases h : s = t <;> simp [h]

/-- **Theorem 3 (`O-10`)**: Sharp FTL linear failure (`T - 1` against `u = 0`, `T - 1/2` against
`u = (-1)^T`) vs. constrained `L₂`-FTRL (`≤ √T`) on the alternating `[-1, 1]` adversary, PLUS the
universal `Ω(√T)` minimax lower bound (`Regret ≥ D G √(T / 3)`) via exact `Fin T → Bool` Rademacher
fourth-moment Paley–Zygmund/Hölder inequality! -/
theorem ftl_linear_failure_and_minimax_sqrt_lower_bound :
    -- (1) Sharp FTL linear regret on alternating [-1, 1] adversary
    (∀ (T : ℕ) (_hT : 1 ≤ T),
      (∀ t : ℕ, |altGrad t| ≤ 1 ∧ |altFTL t| ≤ 1) ∧
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        ∑ s ∈ Finset.range (t + 1), altGrad s * altFTL (t + 1) ≤
          ∑ s ∈ Finset.range (t + 1), altGrad s * z) ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - 0) = (T : ℝ) - 1 ∧
      ∑ t ∈ Finset.range T, altGrad t * (altFTL t - (-1 : ℝ) ^ T) = (T : ℝ) - 1 / 2) ∧
    -- (2) Constrained L₂-FTRL beats FTL with ≤ √T on the exact same adversary
    (∀ (T : ℕ) (_hT : 1 ≤ T) (x : ℕ → ℝ),
      (∀ t : ℕ, |x t| ≤ 1) →
      (∀ t : ℕ, ∀ z : ℝ, |z| ≤ 1 →
        (Real.sqrt (T : ℝ) / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
          (Real.sqrt (T : ℝ) / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
      ∀ u : ℝ, |u| ≤ 1 →
        ∑ t ∈ Finset.range T, altGrad t * (x t - u) ≤ Real.sqrt (T : ℝ)) ∧
    -- (3) Universal Ω(√T) minimax lower bound for ANY deterministic causal algorithm A
    (∀ (T : ℕ) (_hT : 1 ≤ T) (D G : ℝ) (_hD : 0 ≤ D) (_hG : 0 ≤ G)
      (A : Fin T → (Fin T → Bool) → ℝ),
      (∀ t : Fin T, ∀ σ τ : Fin T → Bool,
        (∀ s : Fin T, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin T → Bool, ∃ u : ℝ, |u| ≤ D ∧
        D * G * Real.sqrt ((T : ℝ) / 3) ≤
          ∑ t : Fin T, (G * radSign (σ t)) * (A t σ - u)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T hT
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      cases t with
      | zero => simp [altGrad, altFTL]; norm_num
      | succ k => simp [altGrad, altFTL]
    · intro t z hz
      rw [← Finset.sum_mul, ← Finset.sum_mul, altGrad_cumSum t]
      simp only [altFTL, Nat.succ_ne_zero, ↓reduceIte, pow_succ]
      have habs : |(-1 : ℝ) ^ t| = 1 := by simp
      have hzn : (-1 : ℝ) ^ t * z ≥ -1 := by
        have h := abs_le.mp (by rw [abs_mul, habs, one_mul]; exact hz : |(-1 : ℝ) ^ t * z| ≤ 1)
        exact h.1
      have hsq : (-1 : ℝ) ^ t * ((-1 : ℝ) ^ t * (-1)) = -1 := by
        have : ((-1 : ℝ) ^ t) ^ 2 = 1 := by rw [← pow_mul]; simp
        nlinarith
      nlinarith
    · cases T with
      | zero => omega
      | succ n =>
        rw [Finset.sum_range_succ']
        have h0 : altGrad 0 * (altFTL 0 - 0) = 0 := by simp [altGrad, altFTL]
        have htail : ∑ k ∈ Finset.range n, altGrad (k + 1) * (altFTL (k + 1) - 0) = (n : ℝ) := by
          calc ∑ k ∈ Finset.range n, altGrad (k + 1) * (altFTL (k + 1) - 0)
              = ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun k _ => by
                  simp only [altGrad, altFTL, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
                  rw [← mul_pow]; norm_num
            _ = (n : ℝ) := by simp
        rw [h0, htail]; push_cast; ring
    · cases T with
      | zero => omega
      | succ n =>
        have hloss : ∑ t ∈ Finset.range (n + 1), altGrad t * altFTL t = (n : ℝ) := by
          rw [Finset.sum_range_succ']
          simp only [altGrad, altFTL, ↓reduceIte, mul_zero, add_zero, Nat.succ_ne_zero]
          calc ∑ k ∈ Finset.range n, (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1)
              = ∑ _k ∈ Finset.range n, (1 : ℝ) := Finset.sum_congr rfl fun k _ => by
                  rw [← mul_pow]; norm_num
            _ = (n : ℝ) := by simp
        have hcomp : ∑ t ∈ Finset.range (n + 1), altGrad t * (-1 : ℝ) ^ (n + 1) = -1 / 2 := by
          rw [← Finset.sum_mul, altGrad_cumSum n, pow_succ]
          have : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul]; simp
          nlinarith
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib, hloss, hcomp]
        push_cast; ring
  · intro T hT x hx hmin u hu
    have hTpos : (0 : ℝ) < (T : ℝ) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
    set η : ℝ := 1 / Real.sqrt (T : ℝ)
    have hη : 0 < η := div_pos one_pos hsqrt_pos
    have h1 := (ftrl_be_the_leader_and_linear_regret.2.2.1 (E := ℝ) (K := Set.Icc (-1 : ℝ) 1)
      (convex_Icc (-1) 1) η hη altGrad x
      (fun t => abs_le.mp (hx t))
      (fun t z hz => by
        have hm := hmin t z (abs_le.mpr hz)
        have hcoef : 1 / (2 * η) = Real.sqrt (T : ℝ) / 2 := by
          simp only [η]; field_simp [hsqrt_pos.ne']
        simpa only [hcoef, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
          mul_comm (x t), mul_comm z] using hm)
      T u (abs_le.mpr hu)).2 1 1 one_pos one_pos hT
      (by simpa [Real.norm_eq_abs] using hu)
      (fun t _ => by
        simp only [Real.norm_eq_abs]
        cases t with
        | zero => simp [altGrad]; norm_num
        | succ k => simp [altGrad])
      (by simp [η])
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm (x _ - u), one_mul] using h1
  · intro T hT D G hD hG A hcausal
    have hcancel : ∀ t : Fin T, ∑ σ : Fin T → Bool, radSign (σ t) * A t σ = 0 := by
      intro t
      have hflip :
          ∑ σ : Fin T → Bool, radSign (σ t) * A t σ =
            -(∑ σ : Fin T → Bool, radSign (σ t) * A t σ) := by
        calc ∑ σ : Fin T → Bool, radSign (σ t) * A t σ
            = ∑ σ : Fin T → Bool, radSign (bitFlip t σ t) * A t (bitFlip t σ) :=
                (Equiv.sum_comp (bitFlip t) (fun σ => radSign (σ t) * A t σ)).symm
          _ = ∑ σ : Fin T → Bool, -(radSign (σ t) * A t σ) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                have hA : A t (bitFlip t σ) = A t σ :=
                  hcausal t (bitFlip t σ) σ fun s hs => by
                    simp [bitFlip, Function.update_of_ne (ne_of_lt hs)]
                have hsgn : radSign (bitFlip t σ t) = -radSign (σ t) := by
                  simp only [bitFlip, Equiv.coe_fn_mk, Function.update_self, radSign]
                  cases σ t <;> norm_num
                rw [hA, hsgn]; ring
          _ = -(∑ σ : Fin T → Bool, radSign (σ t) * A t σ) :=
                Finset.sum_neg_distrib (fun σ => radSign (σ t) * A t σ)
      linarith
    let reg : (Fin T → Bool) → ℝ := fun σ =>
      ∑ t : Fin T, G * radSign (σ t) * A t σ + D * G * |radSum T σ|
    have hsum_reg :
        (2 : ℝ) ^ T * (D * G * Real.sqrt ((T : ℝ) / 3)) ≤ ∑ σ : Fin T → Bool, reg σ := by
      have hzero : ∑ σ : Fin T → Bool, ∑ t : Fin T, G * radSign (σ t) * A t σ = 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun t _ => by
          calc ∑ σ : Fin T → Bool, G * radSign (σ t) * A t σ
              = G * ∑ σ : Fin T → Bool, radSign (σ t) * A t σ := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = 0 := by rw [hcancel t, mul_zero]
      have hrew : ∑ σ : Fin T → Bool, reg σ =
          (D * G) * ∑ σ : Fin T → Bool, |radSum T σ| := by
        simp only [reg, Finset.sum_add_distrib, hzero, zero_add, ← Finset.mul_sum]
      rw [hrew]
      have hl1 := rademacher_l1_lower_bound T hT
      have hmul := mul_le_mul_of_nonneg_left hl1 (mul_nonneg hD hG)
      linarith
    have hex : ∃ σ : Fin T → Bool, D * G * Real.sqrt ((T : ℝ) / 3) ≤ reg σ := by
      by_contra hall
      push_neg at hall
      have hcard : (∑ _σ : Fin T → Bool, (D * G * Real.sqrt ((T : ℝ) / 3))) =
          (2 : ℝ) ^ T * (D * G * Real.sqrt ((T : ℝ) / 3)) := by
        simp [Fintype.card_pi, Fintype.card_bool]
      have hlt : ∑ σ : Fin T → Bool, reg σ <
          ∑ _σ : Fin T → Bool, (D * G * Real.sqrt ((T : ℝ) / 3)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun σ _ => hall σ
      linarith
    obtain ⟨σ, hσ⟩ := hex
    let u : ℝ := if 0 ≤ radSum T σ then -D else D
    have hu : |u| ≤ D := by
      simp only [u]; split_ifs <;> simp [abs_of_nonneg hD]
    have hu_eq : ∑ t : Fin T, (G * radSign (σ t)) * (A t σ - u) = reg σ := by
      have hcomp : -∑ t : Fin T, (G * radSign (σ t)) * u = D * G * |radSum T σ| := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hsum_s : ∑ t : Fin T, radSign (σ t) = radSum T σ := rfl
        rw [hsum_s]
        simp only [u]
        split_ifs with hnn
        · rw [abs_of_nonneg hnn]; ring
        · push_neg at hnn; rw [abs_of_neg hnn]; ring
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      simp only [reg]
      linarith
    exact ⟨σ, u, hu, by rw [hu_eq]; exact hσ⟩

/-! ### Part 4: Concrete Witnesses (`T = 10`, Sparse AdaGrad, Quadratic FTL, `T = 12` Minimax) -/

/-- **Theorem 4 (`O-10`)**: Concrete numerical witnesses for all three theorems:
1. Alternating `T = 10`: FTL regret `= 9` vs. `L₂`-FTRL regret `≤ √10 < 4`.
2. Sparse AdaGrad-Norm (`D = 2, ε = 0`, `g_0 = 1, g_{t ≥ 1} = 0`): regret `≤ 2√2` for all `T ≥ 1`.
3. Quadratic FTL (`μ = 2, B = 1, T = 10`): regret `≤ 4 (1 + log 10)`.
4. Minimax lower bound (`T = 12, D = G = 1`): every causal algorithm suffers regret `≥ 2`. -/
theorem oco_ftrl_adagrad_o45_witness :
    -- (1) Alternating T = 10: FTL = 9 vs L₂-FTRL ≤ √10 < 4
    (∑ t ∈ Finset.range 10, altGrad t * (altFTL t - 0) = 9 ∧
      (∀ x : ℕ → ℝ, (∀ t, |x t| ≤ 1) →
        (∀ t, ∀ z : ℝ, |z| ≤ 1 →
          (Real.sqrt 10 / 2) * (x t) ^ 2 + ∑ s ∈ Finset.range t, altGrad s * x t ≤
            (Real.sqrt 10 / 2) * z ^ 2 + ∑ s ∈ Finset.range t, altGrad s * z) →
        ∀ u : ℝ, |u| ≤ 1 → ∑ t ∈ Finset.range 10, altGrad t * (x t - u) ≤ Real.sqrt 10) ∧
      Real.sqrt 10 < 4) ∧
    -- (2) Sparse AdaGrad-Norm: constant ≤ 2√2 regret for ALL T ≥ 1
    (∀ (T : ℕ) (_hT : 1 ≤ T) (u : ℝ) (_hu : |u| ≤ 1),
      let g : ℕ → ℝ := fun t => if t = 0 then 1 else 0
      let S : ℕ → ℝ := fun k => ∑ s ∈ Finset.range k, (g s) ^ 2
      let c : ℝ := 2 / Real.sqrt 2
      let w : ℕ → ℝ := fun k => Nat.rec 0 (fun t wt =>
        ballProj 1 (wt - (if S (t + 1) = 0 then 0 else c / Real.sqrt (S (t + 1))) * g t)) k
      ∑ t ∈ Finset.range T, g t * (w t - u) ≤ 2 * Real.sqrt 2) ∧
    -- (3) Quadratic FTL at T = 10, μ = 2, B = 1: regret ≤ 4 (1 + log 10)
    (∀ (y : ℕ → ℝ) (u : ℝ), (∀ t < 10, |y t| ≤ 1) →
      let x : ℕ → ℝ := fun t => if t = 0 then 0 else ((t : ℝ)⁻¹) * ∑ s ∈ Finset.range t, y s
      ∑ t ∈ Finset.range 10, ((x t - y t) ^ 2 - (u - y t) ^ 2) ≤ 4 * (1 + Real.log 10)) ∧
    -- (4) Minimax lower bound at T = 12: every causal algorithm suffers regret ≥ 2
    (∀ (A : Fin 12 → (Fin 12 → Bool) → ℝ),
      (∀ t : Fin 12, ∀ σ τ : Fin 12 → Bool,
        (∀ s : Fin 12, s < t → σ s = τ s) → A t σ = A t τ) →
      ∃ σ : Fin 12 → Bool, ∃ u : ℝ, |u| ≤ 1 ∧
        2 ≤ ∑ t : Fin 12, radSign (σ t) * (A t σ - u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have h := (ftl_linear_failure_and_minimax_sqrt_lower_bound.1 10 (by norm_num)).2.2.1
      norm_num at h ⊢; exact h
    · intro x hx hmin u hu
      have h := ftl_linear_failure_and_minimax_sqrt_lower_bound.2.1 10 (by norm_num) x hx hmin u hu
      norm_num at h ⊢; exact h
    · have : (10 : ℝ) < 4 ^ 2 := by norm_num
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10), Real.sqrt_nonneg 10]
  · intro T hT u hu g S c w
    have hsum_g : ∑ t ∈ Finset.range T, (g t) ^ 2 = 1 := by
      cases T with
      | zero => omega
      | succ n =>
        rw [Finset.sum_range_succ']
        simp [g]
    have h := adagrad_norm_universal_regret_and_log_sum.2.2.1 (E := ℝ) 1 0 one_pos le_rfl g u
      (by simpa [Real.norm_eq_abs] using hu) T
    dsimp only at h
    simp only [zero_add, Real.norm_eq_abs, sq_abs, hsum_g, Real.sqrt_one, mul_one,
      RCLike.inner_apply, conj_trivial] at h
    calc ∑ t ∈ Finset.range T, g t * (w t - u)
        = ∑ t ∈ Finset.range T, (w t - u) * g t :=
            Finset.sum_congr rfl fun t _ => mul_comm _ _
      _ ≤ 2 * Real.sqrt 2 := h
  · intro y u hy x
    have h := ftrl_be_the_leader_and_linear_regret.2.2.2.2.2 (E := ℝ) 2 1 (by norm_num)
      (by norm_num) y 10 (by norm_num) u (fun t ht => by simpa [Real.norm_eq_abs] using hy t ht)
    simp only [Real.norm_eq_abs, sq_abs, smul_eq_mul] at h
    norm_num at h ⊢
    exact h
  · intro A hcausal
    have h := ftl_linear_failure_and_minimax_sqrt_lower_bound.2.2 12 (by norm_num) 1 1
      (by norm_num) (by norm_num) A hcausal
    obtain ⟨σ, u, hu, hreg⟩ := h
    have hval : (1 : ℝ) * 1 * Real.sqrt (((12 : ℕ) : ℝ) / 3) = 2 := by
      norm_num [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hval] at hreg
    simp only [one_mul] at hreg
    exact ⟨σ, u, hu, hreg⟩

end

end TheoryLab.NNSubRiemannian.O45
