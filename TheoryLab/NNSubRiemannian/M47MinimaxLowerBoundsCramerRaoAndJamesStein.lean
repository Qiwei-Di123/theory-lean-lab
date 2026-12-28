import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# M47 (`M-13` | NEW Level-2 Frontier: Statistical Estimation, Minimax Lower Bounds & Shrinkage Dominance)

Opens brand-new Level-2 frontier **`M-13`** (decision theory, minimax lower bounds, Fisher
efficiency, and high-dimensional shrinkage dominance):

1. **Le Cam, Bretagnolle–Huber, Hellinger, Fano & Assouad Lower Bounds (`le_cam_fano_and_assouad_lower_bounds`)**:
   - Exact finite-alphabet `TV` overlap/union identities (`∑ min = 1 - TV`, `∑ max = 1 + TV`).
   - Le Cam's two-point minimax lower bound for ALL randomized tests `test : ι → [0, 1]`, plus
     exact Neyman–Pearson sharpness `err0 + err1 = 1 - TV`.
   - Unified Bhattacharyya coefficient proof yielding **Bretagnolle–Huber** `1 - TV ≥ ½ exp(-KL)`,
     **squared Bretagnolle–Huber** `1 - TV² ≥ exp(-KL)`, AND **exact Hellinger Le Cam**
     `TV ≤ √(H² (2 - H²))`.
   - Self-contained finite log-sum inequality (`m47_log_sum_ineq`), Pythagorean mixture KL identity,
     and **multiple-hypothesis Fano's inequality** for ALL `M ≥ 2` positive simplices and arbitrary
     randomized classifiers `q : ι → Fin M → ℝ`.
   - **Assouad's hypercube lemma** on `Fin d → Bool` giving both the `TV` bound `(d / 2)(1 - δ)`
     and the Bretagnolle–Huber `KL` bound `(d / 4) exp(-α)`.

2. **Hammersley–Chapman–Robbins & Cramér–Rao Lower Bounds (`hammersley_chapman_robbins_and_cramer_rao`)**:
   - Zero-regularity finite-alphabet **HCR bound**: `(𝔼_q[T] - 𝔼_p[T])² ≤ Var_p(T) · χ²(q ‖ p)`
     (and division form when `χ²(q ‖ p) > 0`).
   - Smooth finite-alphabet **Cramér–Rao bound**: `(m'(θ))² ≤ Var_{p(θ)}(T) · I(θ)` (connecting
     `m'(θ)` directly via `HasDerivAt`), unbiased specialization `1 / I(θ) ≤ Var(T)`, and
     **exact equality `iff`** score proportionality `T x - μ = (m' / I) · s x`.

3. **James–Stein (`d ≥ 3`) Inadmissibility, Stein's Lemma & Baranchik Positive-Part Dominance (`james_stein_inadmissibility_and_positive_part`)**:
   - Exact `d`-D coordinate-by-coordinate `HasDerivAt` divergence identity:
     `div(x / ‖x‖²) = (d - 2) / ‖x‖²` for ALL `d : ℕ` and ALL `x ≠ 0`.
   - Exact 1D Gaussian **Stein's lemma** via `intervalIntegral.integral_deriv_eq_sub` on `[a, b]`
     (and `R → ∞` vanishing-boundary corollary).
   - Exact **Stein's Unbiased Risk Estimate (SURE)** / James–Stein risk formula
     `d σ² - (2 c (d - 2) - c²) σ⁴ 𝔼[1/‖X‖²]`, unique optimal shrinkage `c* = d - 2`,
     strict dominance over the MLE for ALL `d ≥ 3` (whenever `0 < c < 2(d - 2)`), and
     **sharp failure** at `d = 2` (`c ≠ 0`) and `d = 1` (`c > 0`).
   - Exact **Baranchik positive-part strict dominance** on every over-shrunk antipodal pair
     `{x, -x}` (`α > 1`, `x ≠ 0`) for ALL `θ ∈ ℝ^d` and ALL `σ > 0`.

4. **Concrete Witnesses (`estimation_lower_bounds_m47_witness`)**:
   - Bernoulli(`1/4`) vs. Bernoulli(`3/4`): exact `TV = 1/2`, sharp Hellinger equality
     `TV² = H²(2 - H²) = 1/4`, Bretagnolle–Huber, and Fano `M = 2` / `M = 4` checks.
   - Exact HCR & Cramér–Rao attainment on Bernoulli(`θ`) at `θ = 1/4` (`Var = 3/16`, `I = 16/3`).
   - James–Stein `d = 3` (`5/2 < 3`) vs. `d = 2` (`5/2 > 2`) vs. `d = 1` (`5/2 > 1`), exact `d = 3`
     divergence `= 1` at `(1, 0, 0)`, and strict Baranchik antipodal pair drop.
-/

open scoped BigOperators
open Filter

namespace TheoryLab.NNSubRiemannian

/-! ### 0. Finite-Alphabet Divergences, Moments & Helper Inequalities -/

/-- Total variation distance `TV(p, q) = ½ ∑ |p x - q x|`. -/
noncomputable def m47TV {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |p x - q x|

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑ p x log(p x / q x)`. -/
noncomputable def m47KL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

/-- Squared Hellinger distance `H²(p, q) = 1 - ∑ √(p x * q x)`. -/
noncomputable def m47HellSq {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  1 - ∑ x, Real.sqrt (p x * q x)

/-- Pearson chi-square divergence `χ²(q ‖ p) = ∑ (q x - p x)² / p x`. -/
noncomputable def m47ChiSq {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ x, (q x - p x) ^ 2 / p x

/-- Binary Shannon entropy `h(t) = -(t log t + (1 - t) log(1 - t))` (in nats). -/
noncomputable def m47BinEnt (t : ℝ) : ℝ :=
  -(t * Real.log t + (1 - t) * Real.log (1 - t))

/-- Expectation `𝔼_p[T] = ∑ p x * T x`. -/
def m47Mean {ι : Type*} [Fintype ι] (p T : ι → ℝ) : ℝ :=
  ∑ x, p x * T x

/-- Variance `Var_p(T) = ∑ p x * (T x - 𝔼_p[T])²`. -/
def m47Var {ι : Type*} [Fintype ι] (p T : ι → ℝ) : ℝ :=
  ∑ x, p x * (T x - m47Mean p T) ^ 2

/-- Finite probability simplex predicate. -/
def m47IsSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Strictly positive finite probability simplex predicate. -/
def m47IsPosSimplex {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ x, 0 < p x) ∧ ∑ x, p x = 1

/-- 1D Gaussian density `(σ √(2π))⁻¹ exp(-(x - μ)² / (2 σ²))`. -/
noncomputable def m47Gauss1d (μ σ x : ℝ) : ℝ :=
  (σ * Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * σ ^ 2))

/-- Elementary single-term log inequality: `u - v ≤ u log(u / v)` for `u ≥ 0, v > 0`. -/
private lemma m47_term_log_ge {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    u - v ≤ u * Real.log (u / v) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [hv.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hv hupos)
    have hinv : Real.log (v / u) = -Real.log (u / v) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h
    have hm := mul_le_mul_of_nonneg_left h hupos.le
    have hcalc : u * (v / u - 1) = v - u := by field_simp [hupos.ne']
    linarith

/-- Finite log-sum inequality: `(∑ u_k) log((∑ u_k) / (∑ v_k)) ≤ ∑ u_k log(u_k / v_k)`
for all `u_k ≥ 0, v_k > 0`. -/
private lemma m47_log_sum_ineq {ι : Type*} [Fintype ι] {u v : ι → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 < v x) :
    (∑ x, u x) * Real.log ((∑ x, u x) / (∑ x, v x)) ≤ ∑ x, u x * Real.log (u x / v x) := by
  set U : ℝ := ∑ x, u x
  set V : ℝ := ∑ x, v x
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun x _ => hu x
  rcases eq_or_lt_of_le hU_nn with hU0 | hUpos
  · have hall : ∀ x, u x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hu y)).mp hU0.symm x (Finset.mem_univ x)
    simp [U, ← hU0, hall]
  · have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : U = 0 := by simp [U, hempty]
      linarith
    have hVpos : 0 < V := Finset.sum_pos (fun x _ => hv x) hne
    have hstep : ∀ x, u x * (Real.log (u x / v x) - Real.log (U / V)) ≥ u x - (U / V) * v x := by
      intro x
      rcases eq_or_lt_of_le (hu x) with hux0 | huxpos
      · rw [← hux0]; simp only [zero_mul, zero_sub]
        have : 0 ≤ U / V * v x := mul_nonneg (div_pos hUpos hVpos).le (hv x).le
        linarith
      · have harg_pos : 0 < (v x / u x) * (U / V) :=
          mul_pos (div_pos (hv x) huxpos) (div_pos hUpos hVpos)
        have hlog := Real.log_le_sub_one_of_pos harg_pos
        have hsplit : Real.log ((v x / u x) * (U / V)) =
            Real.log (U / V) - Real.log (u x / v x) := by
          rw [Real.log_mul (div_pos (hv x) huxpos).ne' (div_pos hUpos hVpos).ne',
            show v x / u x = (u x / v x)⁻¹ by field_simp [huxpos.ne', (hv x).ne'],
            Real.log_inv]
          ring
        rw [hsplit] at hlog
        have hm := mul_le_mul_of_nonneg_left hlog huxpos.le
        have hcalc : u x * (v x / u x * (U / V) - 1) = U / V * v x - u x := by
          field_simp [huxpos.ne']
        linarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hstep x
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_sub] at hsum
    have hcancel : U - U / V * V = 0 := by field_simp [hVpos.ne']; ring
    linarith

private lemma m47_log_sum_opt {κ : Type*} [Fintype κ] (u v : κ → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hdom : ∀ k, v k = 0 → u k = 0) :
    (∑ k, u k) * Real.log ((∑ k, u k) / (∑ k, v k)) ≤
      ∑ k, u k * Real.log (u k / v k) := by
  set S := Finset.univ.filter (fun k : κ => 0 < v k)
  have hUeq : ∑ k, u k = ∑ k ∈ S, u k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hle : v k ≤ 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk
    exact hdom k (le_antisymm hle (hv k))
  have hVeq : ∑ k, v k = ∑ k ∈ S, v k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hle : v k ≤ 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk
    exact le_antisymm hle (hv k)
  have hSeq : ∑ k, u k * Real.log (u k / v k) = ∑ k ∈ S, u k * Real.log (u k / v k) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hle : v k ≤ 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk; exact hk
    simp [hdom k (le_antisymm hle (hv k))]
  rw [hUeq, hVeq, hSeq]
  have hsub := m47_log_sum_ineq (ι := {k : κ // k ∈ S}) (u := fun k => u k.1) (v := fun k => v k.1)
    (fun k => hu k.1) (fun k => (Finset.mem_filter.mp k.2).2)
  have hS_sum : ∀ f : κ → ℝ, ∑ k : {k : κ // k ∈ S}, f k.1 = ∑ k ∈ S, f k := fun f =>
    Finset.sum_coe_sort S f
  simpa only [hS_sum (u), hS_sum (v), hS_sum (fun k => u k * Real.log (u k / v k))] using hsub

/-- Binary Shannon entropy upper bound: `m47BinEnt t ≤ Real.log 2` for all `t ∈ [0, 1]`. -/
private lemma m47_binEnt_le_log_two {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    m47BinEnt t ≤ Real.log 2 := by
  have h1 : t - 1 / 2 ≤ t * Real.log (t / (1 / 2 : ℝ)) :=
    m47_term_log_ge ht0 (by norm_num)
  have h2 : (1 - t) - 1 / 2 ≤ (1 - t) * Real.log ((1 - t) / (1 / 2 : ℝ)) :=
    m47_term_log_ge (sub_nonneg.mpr ht1) (by norm_num)
  have heq1 : t * Real.log (t / (1 / 2 : ℝ)) = t * Real.log t + t * Real.log 2 := by
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · rw [show t / (1 / 2 : ℝ) = t * 2 by ring, Real.log_mul htpos.ne' (by norm_num)]; ring
  have heq2 : (1 - t) * Real.log ((1 - t) / (1 / 2 : ℝ)) =
      (1 - t) * Real.log (1 - t) + (1 - t) * Real.log 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr ht1) with h0 | hpos
    · rw [← h0]; simp
    · rw [show (1 - t) / (1 / 2 : ℝ) = (1 - t) * 2 by ring,
        Real.log_mul hpos.ne' (by norm_num)]; ring
  unfold m47BinEnt
  linarith

/-- KL nonnegativity for positive simplices (Gibbs' inequality). -/
private lemma m47_kl_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : m47IsSimplex p) (hq : m47IsPosSimplex q) :
    0 ≤ m47KL p q := by
  have h := m47_log_sum_ineq hp.1 hq.1
  rw [hp.2, hq.2, div_one, Real.log_one, mul_zero] at h
  exact h

/-- Helper: flip coordinate `j` of a Boolean hypercube vertex `v : Fin d → Bool`. -/
def m47FlipAt {d : ℕ} (j : Fin d) (v : Fin d → Bool) : Fin d → Bool :=
  Function.update v j (!v j)

/-- Helper: Hamming distance on `{false, true}^d`. -/
def m47Hamming {d : ℕ} (u v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin d => u j ≠ v j).card

/-! ### 1. Le Cam, Bretagnolle–Huber, Hellinger, Fano & Assouad Lower Bounds -/

/-- Unified minimax lower-bound suite:
1. Exact `TV` overlap/union identities & `0 ≤ TV ≤ 1`;
2. Le Cam's two-point bound for ALL randomized tests + exact Neyman–Pearson sharpness;
3. Bretagnolle–Huber `½ exp(-KL) ≤ 1 - TV`, squared `exp(-KL) ≤ 1 - TV²`, and sharp
   Hellinger Le Cam `TV ≤ √(H² (2 - H²))`;
4. Multiple-hypothesis Fano's inequality for ALL `M ≥ 2` positive simplices & randomized classifiers;
5. Assouad's hypercube lemma on `Fin d → Bool` (`TV` form & Bretagnolle–Huber `KL` form). -/
theorem le_cam_fano_and_assouad_lower_bounds {ι : Type*} [Fintype ι] :
    -- (1) Exact TV overlap/union identities
    (∀ (p q : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q →
        (∑ x, min (p x) (q x) = 1 - m47TV p q) ∧
        (∑ x, max (p x) (q x) = 1 + m47TV p q) ∧
        (0 ≤ m47TV p q ∧ m47TV p q ≤ 1)) ∧
    -- (2) Le Cam two-point minimax lower bound & Neyman–Pearson sharpness
    (∀ (p q test : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q → (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
        1 - m47TV p q ≤ ∑ x, p x * test x + ∑ x, q x * (1 - test x) ∧
        (1 / 2 : ℝ) * (1 - m47TV p q) ≤
          max (∑ x, p x * test x) (∑ x, q x * (1 - test x)) ∧
        (let npTest : ι → ℝ := fun x => if q x < p x then 0 else 1
         (∀ x, 0 ≤ npTest x ∧ npTest x ≤ 1) ∧
         ∑ x, p x * npTest x + ∑ x, q x * (1 - npTest x) = 1 - m47TV p q)) ∧
    -- (3) Bretagnolle–Huber, squared Bretagnolle–Huber & sharp Hellinger Le Cam
    (∀ (p q : ι → ℝ),
      m47IsPosSimplex p → m47IsPosSimplex q →
        Real.exp (-m47KL p q) ≤ 1 - (m47TV p q) ^ 2 ∧
        (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
        (m47TV p q) ^ 2 ≤ m47HellSq p q * (2 - m47HellSq p q) ∧
        m47TV p q ≤ Real.sqrt (m47HellSq p q * (2 - m47HellSq p q))) ∧
    -- (4) Multiple-hypothesis Fano's inequality (arbitrary M ≥ 2, randomized classifier)
    (∀ (M : ℕ) (P : Fin M → ι → ℝ) (Q : ι → ℝ) (q : ι → Fin M → ℝ),
      2 ≤ M → (∀ i, m47IsPosSimplex (P i)) → m47IsPosSimplex Q →
      (∀ x, m47IsSimplex (q x)) →
        let pErr := (M : ℝ)⁻¹ * ∑ i : Fin M, (1 - ∑ x, P i x * q x i)
        1 - ((M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q + Real.log 2) / Real.log (M : ℝ) ≤ pErr) ∧
    -- (5) Assouad's hypercube lemma (TV form & Bretagnolle–Huber KL form)
    (∀ (d : ℕ) (P : (Fin d → Bool) → ι → ℝ)
      (T : ι → Fin d → Bool) (δ α : ℝ),
      (∀ v, m47IsPosSimplex (P v)) →
      (∀ v j, m47TV (P v) (P (m47FlipAt j v)) ≤ δ) →
      (∀ v j, m47KL (P v) (P (m47FlipAt j v)) ≤ α) →
        let avgHam := ((2 : ℝ) ^ d)⁻¹ * ∑ v : Fin d → Bool,
          ∑ x, P v x * (m47Hamming (T x) v : ℝ)
        ((d : ℝ) / 2) * (1 - δ) ≤ avgHam ∧
        ((d : ℝ) / 4) * Real.exp (-α) ≤ avgHam) := by
  have htv_ids : ∀ (p q : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q →
        (∑ x, min (p x) (q x) = 1 - m47TV p q) ∧
        (∑ x, max (p x) (q x) = 1 + m47TV p q) ∧
        (0 ≤ m47TV p q ∧ m47TV p q ≤ 1) := by
    intro p q hp hq
    have hmin_pt : ∀ a b : ℝ, min a b = (a + b - |a - b|) / 2 := fun a b => by
      rcases le_total a b with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hmax_pt : ∀ a b : ℝ, max a b = (a + b + |a - b|) / 2 := fun a b => by
      rcases le_total a b with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    have hmin_sum : ∑ x, min (p x) (q x) = 1 - m47TV p q := by
      simp_rw [hmin_pt]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2]
      unfold m47TV; ring
    have hmax_sum : ∑ x, max (p x) (q x) = 1 + m47TV p q := by
      simp_rw [hmax_pt]
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, hp.2, hq.2]
      unfold m47TV; ring
    have htv_nn : 0 ≤ m47TV p q := by
      unfold m47TV
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have htv_le : m47TV p q ≤ 1 := by
      have hmin_nn : 0 ≤ ∑ x, min (p x) (q x) :=
        Finset.sum_nonneg fun x _ => le_min (hp.1 x) (hq.1 x)
      linarith
    exact ⟨hmin_sum, hmax_sum, htv_nn, htv_le⟩
  have hlecam : ∀ (p q test : ι → ℝ),
      m47IsSimplex p → m47IsSimplex q → (∀ x, 0 ≤ test x ∧ test x ≤ 1) →
        1 - m47TV p q ≤ ∑ x, p x * test x + ∑ x, q x * (1 - test x) ∧
        (1 / 2 : ℝ) * (1 - m47TV p q) ≤
          max (∑ x, p x * test x) (∑ x, q x * (1 - test x)) ∧
        (let npTest : ι → ℝ := fun x => if q x < p x then 0 else 1
         (∀ x, 0 ≤ npTest x ∧ npTest x ≤ 1) ∧
         ∑ x, p x * npTest x + ∑ x, q x * (1 - npTest x) = 1 - m47TV p q) := by
    intro p q test hp hq htest
    have hmin_sum := (htv_ids p q hp hq).1
    have hlb : 1 - m47TV p q ≤ ∑ x, p x * test x + ∑ x, q x * (1 - test x) := by
      rw [← hmin_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have ht := htest x
      nlinarith [min_le_left (p x) (q x), min_le_right (p x) (q x)]
    have hmax_lb : (1 / 2 : ℝ) * (1 - m47TV p q) ≤
        max (∑ x, p x * test x) (∑ x, q x * (1 - test x)) := by
      linarith [le_max_left (∑ x, p x * test x) (∑ x, q x * (1 - test x)),
        le_max_right (∑ x, p x * test x) (∑ x, q x * (1 - test x))]
    refine ⟨hlb, hmax_lb, fun x => by dsimp only; split_ifs <;> norm_num, ?_⟩
    rw [← hmin_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : q x < p x
    · simp only [h, ↓reduceIte, mul_zero, zero_add, sub_zero, mul_one, min_eq_right h.le]
    · simp only [h, ↓reduceIte, mul_one, sub_self, mul_zero, add_zero, min_eq_left (not_lt.mp h)]
  have hbh : ∀ (p q : ι → ℝ),
      m47IsPosSimplex p → m47IsPosSimplex q →
        Real.exp (-m47KL p q) ≤ 1 - (m47TV p q) ^ 2 ∧
        (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
        (m47TV p q) ^ 2 ≤ m47HellSq p q * (2 - m47HellSq p q) ∧
        m47TV p q ≤ Real.sqrt (m47HellSq p q * (2 - m47HellSq p q)) := by
    intro p q hp hq
    have hne : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (∑ x : ι, p x) = 0 := by simp [hempty]
      linarith [hp.2]
    set B : ℝ := ∑ x, Real.sqrt (p x * q x)
    have hB_pos : 0 < B := Finset.sum_pos
      (fun x _ => Real.sqrt_pos.mpr (mul_pos (hp.1 x) (hq.1 x))) hne
    have htv_p := htv_ids p q ⟨fun x => (hp.1 x).le, hp.2⟩ ⟨fun x => (hq.1 x).le, hq.2⟩
    have hB_sq_le : B ^ 2 ≤ 1 - (m47TV p q) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : ι => Real.sqrt (min (p x) (q x)))
        (fun x : ι => Real.sqrt (max (p x) (q x)))
      have hL : ∑ x, Real.sqrt (min (p x) (q x)) * Real.sqrt (max (p x) (q x)) = B := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Real.sqrt_mul (le_min (hp.1 x).le (hq.1 x).le), min_mul_max]
      have hR1 : ∑ x, (Real.sqrt (min (p x) (q x))) ^ 2 = 1 - m47TV p q := by
        rw [← htv_p.1]
        exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (le_min (hp.1 x).le (hq.1 x).le)
      have hR2 : ∑ x, (Real.sqrt (max (p x) (q x))) ^ 2 = 1 + m47TV p q := by
        rw [← htv_p.2.1]
        exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (le_max_of_le_left (hp.1 x).le)
      rw [hL, hR1, hR2] at hcs
      linarith
    have hlogB : -(m47KL p q) / 2 ≤ Real.log B := by
      have hsum : ∑ x, p x * Real.log (Real.sqrt (q x / p x) / B) ≤
          ∑ x, p x * (Real.sqrt (q x / p x) / B - 1) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hpos : 0 < Real.sqrt (q x / p x) / B :=
          div_pos (Real.sqrt_pos.mpr (div_pos (hq.1 x) (hp.1 x))) hB_pos
        exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) (hp.1 x).le
      have hRHS : ∑ x, p x * (Real.sqrt (q x / p x) / B - 1) = 0 := by
        have hterm : ∀ x, p x * (Real.sqrt (q x / p x) / B - 1) =
            Real.sqrt (p x * q x) / B - p x := by
          intro x
          have hsqrt : p x * Real.sqrt (q x / p x) = Real.sqrt (p x * q x) := by
            have h1 : Real.sqrt (p x * q x) = Real.sqrt (p x ^ 2 * (q x / p x)) := by
              congr 1; field_simp [(hp.1 x).ne']
            rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hp.1 x).le]
          rw [mul_sub, mul_one, ← mul_div_assoc, hsqrt]
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, hp.2]
        change B / B - 1 = 0
        rw [div_self hB_pos.ne', sub_self]
      have hLHS : ∑ x, p x * Real.log (Real.sqrt (q x / p x) / B) =
          -(m47KL p q) / 2 - Real.log B := by
        have hterm : ∀ x, p x * Real.log (Real.sqrt (q x / p x) / B) =
            -(p x * Real.log (p x / q x)) / 2 - p x * Real.log B := by
          intro x
          rw [Real.log_div (Real.sqrt_pos.mpr (div_pos (hq.1 x) (hp.1 x))).ne' hB_pos.ne',
            Real.log_sqrt (div_pos (hq.1 x) (hp.1 x)).le,
            show q x / p x = (p x / q x)⁻¹ by field_simp [(hp.1 x).ne', (hq.1 x).ne'],
            Real.log_inv]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_neg_distrib,
          ← Finset.sum_mul, hp.2, one_mul]
        rfl
      linarith
    have hexp_le_B : Real.exp (-(m47KL p q) / 2) ≤ B := by
      have := Real.exp_le_exp.mpr hlogB
      rwa [Real.exp_log hB_pos] at this
    have hexp_sq : Real.exp (-m47KL p q) ≤ B ^ 2 := by
      calc Real.exp (-m47KL p q)
          = (Real.exp (-(m47KL p q) / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ B ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hexp_le_B 2
    have hbh_sq : Real.exp (-m47KL p q) ≤ 1 - (m47TV p q) ^ 2 := hexp_sq.trans hB_sq_le
    have hbh_lin : (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q := by
      nlinarith [htv_p.2.2.1, htv_p.2.2.2]
    have hhell_sq : (m47TV p q) ^ 2 ≤ m47HellSq p q * (2 - m47HellSq p q) := by
      unfold m47HellSq
      nlinarith [hB_sq_le]
    have hhell : m47TV p q ≤ Real.sqrt (m47HellSq p q * (2 - m47HellSq p q)) := by
      have hs := Real.sqrt_le_sqrt hhell_sq
      rwa [Real.sqrt_sq htv_p.2.2.1] at hs
    exact ⟨hbh_sq, hbh_lin, hhell_sq, hhell⟩
  refine ⟨htv_ids, hlecam, hbh, ?_, ?_⟩
  · -- (4) Fano's inequality
    intro M P Q q hM hP hQ hq
    intro pErr
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM1pos : (0 : ℝ) < (M : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    let Pbar : ι → ℝ := fun x => (M : ℝ)⁻¹ * ∑ i : Fin M, P i x
    have hPbar_pos : ∀ x, 0 < Pbar x := fun x =>
      mul_pos (inv_pos.mpr hMpos) (Finset.sum_pos (fun i _ => (hP i).1 x)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩))
    have hPbar_sum : ∑ x, Pbar x = 1 := by
      simp only [Pbar, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [(hP _).2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hMpos.ne'
    have hpyth : (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Pbar ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q := by
      have hdiff : (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q -
          (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Pbar = m47KL Pbar Q := by
        unfold m47KL
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        have hinner : ∀ i : Fin M,
            ∑ x, P i x * Real.log (P i x / Q x) - ∑ x, P i x * Real.log (P i x / Pbar x) =
              ∑ x, P i x * Real.log (Pbar x / Q x) := by
          intro i
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_sub, ← Real.log_div (div_pos ((hP i).1 x) (hQ.1 x)).ne'
            (div_pos ((hP i).1 x) (hPbar_pos x)).ne']
          congr 2; field_simp [((hP i).1 x).ne', (hQ.1 x).ne', (hPbar_pos x).ne']
        simp_rw [hinner]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, ← mul_assoc]
      linarith [m47_kl_nonneg ⟨fun x => (hPbar_pos x).le, hPbar_sum⟩ hQ]
    let a : Fin M → ℝ := fun i => ∑ x, P i x * q x i
    let b : Fin M → ℝ := fun i => ∑ x, Pbar x * q x i
    have ha_nn : ∀ i, 0 ≤ a i := fun i =>
      Finset.sum_nonneg fun x _ => mul_nonneg ((hP i).1 x).le ((hq x).1 i)
    have ha_le : ∀ i, a i ≤ 1 := fun i => by
      calc a i ≤ ∑ x, P i x * 1 := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (by
              have := Finset.single_le_sum (fun j _ => (hq x).1 j) (Finset.mem_univ i)
              linarith [(hq x).2]) ((hP i).1 x).le
        _ = 1 := by simp [(hP i).2]
    have hb_nn : ∀ i, 0 ≤ b i := fun i =>
      Finset.sum_nonneg fun x _ => mul_nonneg (hPbar_pos x).le ((hq x).1 i)
    have hb_le : ∀ i, b i ≤ 1 := fun i => by
      calc b i ≤ ∑ x, Pbar x * 1 := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (by
              have := Finset.single_le_sum (fun j _ => (hq x).1 j) (Finset.mem_univ i)
              linarith [(hq x).2]) (hPbar_pos x).le
        _ = 1 := by simp [hPbar_sum]
    have hdpi : ∀ i : Fin M,
        a i * Real.log (a i / b i) + (1 - a i) * Real.log ((1 - a i) / (1 - b i)) ≤
          m47KL (P i) Pbar := by
      intro i
      have h1 := m47_log_sum_opt (fun x => P i x * q x i) (fun x => Pbar x * q x i)
        (fun x => mul_nonneg ((hP i).1 x).le ((hq x).1 i))
        (fun x => mul_nonneg (hPbar_pos x).le ((hq x).1 i))
        (fun x hz => by
          have : q x i = 0 := (mul_eq_zero.mp hz).resolve_left (hPbar_pos x).ne'
          simp [this])
      have h2 := m47_log_sum_opt (fun x => P i x * (1 - q x i)) (fun x => Pbar x * (1 - q x i))
        (fun x => mul_nonneg ((hP i).1 x).le (by
          have := Finset.single_le_sum (fun j _ => (hq x).1 j) (Finset.mem_univ i)
          linarith [(hq x).2]))
        (fun x => mul_nonneg (hPbar_pos x).le (by
          have := Finset.single_le_sum (fun j _ => (hq x).1 j) (Finset.mem_univ i)
          linarith [(hq x).2]))
        (fun x hz => by
          have : 1 - q x i = 0 := (mul_eq_zero.mp hz).resolve_left (hPbar_pos x).ne'
          simp [this])
      have h1a : ∑ x, P i x * (1 - q x i) = 1 - a i := by
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, (hP i).2]
      have h1b : ∑ x, Pbar x * (1 - q x i) = 1 - b i := by
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hPbar_sum]
      rw [h1a, h1b] at h2
      have hR1 : ∀ x, P i x * q x i * Real.log (P i x * q x i / (Pbar x * q x i)) =
          q x i * (P i x * Real.log (P i x / Pbar x)) := fun x => by
        by_cases hz : q x i = 0
        · simp [hz]
        · rw [mul_div_mul_right _ _ hz]; ring
      have hR2 : ∀ x, P i x * (1 - q x i) *
          Real.log (P i x * (1 - q x i) / (Pbar x * (1 - q x i))) =
          (1 - q x i) * (P i x * Real.log (P i x / Pbar x)) := fun x => by
        by_cases hz : 1 - q x i = 0
        · simp [hz]
        · rw [mul_div_mul_right _ _ hz]; ring
      simp_rw [hR1] at h1; simp_rw [hR2] at h2
      have hadd := add_le_add h1 h2
      rw [← Finset.sum_add_distrib] at hadd
      have hcomb : ∑ x, (q x i * (P i x * Real.log (P i x / Pbar x)) +
          (1 - q x i) * (P i x * Real.log (P i x / Pbar x))) = m47KL (P i) Pbar := by
        unfold m47KL; refine Finset.sum_congr rfl fun x _ => by ring
      rwa [hcomb] at hadd
    have hsum_b : ∑ i : Fin M, b i = 1 := by
      simp only [b]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (hq _).2, mul_one, hPbar_sum]
    have hsum_1mb : ∑ i : Fin M, (1 - b i) = (M : ℝ) - 1 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, hsum_b]
    have hsum_a : ∑ i : Fin M, a i = (M : ℝ) * (1 - pErr) := by
      have : ∑ i : Fin M, (1 - a i) = (M : ℝ) * pErr := by
        dsimp only [pErr, a]; rw [mul_inv_cancel_left₀ hMpos.ne']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at this
      linarith
    have hsum_1ma : ∑ i : Fin M, (1 - a i) = (M : ℝ) * pErr := by
      dsimp only [pErr, a]; rw [mul_inv_cancel_left₀ hMpos.ne']
    have hb_dom : ∀ i, b i = 0 → a i = 0 := fun i hz => by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        mul_nonneg (hPbar_pos x).le ((hq x).1 i))).mp hz
      exact Finset.sum_eq_zero fun x hx => by
        have : q x i = 0 := (mul_eq_zero.mp (hall x hx)).resolve_left (hPbar_pos x).ne'
        simp [this]
    have h1mb_dom : ∀ i, 1 - b i = 0 → 1 - a i = 0 := fun i hz => by
      have h1 : ∑ x, Pbar x * (1 - q x i) = 0 := by
        simp_rw [mul_sub, mul_one]; rw [Finset.sum_sub_distrib, hPbar_sum]; exact hz
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
        mul_nonneg (hPbar_pos x).le (by
          have := Finset.single_le_sum (fun j _ => (hq x).1 j) (Finset.mem_univ i)
          linarith [(hq x).2]))).mp h1
      have : ∑ x, P i x * (1 - q x i) = 0 := Finset.sum_eq_zero fun x hx => by
        have : 1 - q x i = 0 := (mul_eq_zero.mp (hall x hx)).resolve_left (hPbar_pos x).ne'
        simp [this]
      simp_rw [mul_sub, mul_one] at this
      rw [Finset.sum_sub_distrib, (hP i).2] at this; exact this
    have hS1 := m47_log_sum_opt a b ha_nn hb_nn hb_dom
    have hS2 := m47_log_sum_opt (fun i => 1 - a i) (fun i => 1 - b i)
      (fun i => sub_nonneg.mpr (ha_le i)) (fun i => sub_nonneg.mpr (hb_le i)) h1mb_dom
    rw [hsum_a, hsum_b, div_one] at hS1
    rw [hsum_1ma, hsum_1mb] at hS2
    have hsum_dpi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdpi i
    rw [Finset.sum_add_distrib] at hsum_dpi
    have hpErr_nn : 0 ≤ pErr := by
      dsimp only [pErr]
      exact mul_nonneg (inv_pos.mpr hMpos).le (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (ha_le i))
    have hpErr_le : pErr ≤ 1 := by
      dsimp only [pErr]
      have hle : ∑ i : Fin M, (1 - a i) ≤ (M : ℝ) := by
        calc ∑ i : Fin M, (1 - a i) ≤ ∑ _i : Fin M, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => by linarith [ha_nn i]
          _ = (M : ℝ) := by simp
      have hm := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hMpos).le
      rwa [inv_mul_cancel₀ hMpos.ne'] at hm
    have hsplit1 : (1 - pErr) * Real.log ((M : ℝ) * (1 - pErr)) =
        (1 - pErr) * Real.log (M : ℝ) + (1 - pErr) * Real.log (1 - pErr) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hpErr_le) with h0 | hpos
      · simp [← h0]
      · rw [Real.log_mul hMpos.ne' hpos.ne']; ring
    have hsplit2 : pErr * Real.log ((M : ℝ) * pErr / ((M : ℝ) - 1)) =
        pErr * Real.log (M : ℝ) + pErr * Real.log pErr - pErr * Real.log ((M : ℝ) - 1) := by
      rcases eq_or_lt_of_le hpErr_nn with h0 | hpos
      · simp [← h0]
      · rw [Real.log_div (mul_pos hMpos hpos).ne' hM1pos.ne',
          Real.log_mul hMpos.ne' hpos.ne']; ring
    have hlogM1_le : Real.log ((M : ℝ) - 1) ≤ Real.log (M : ℝ) :=
      Real.log_le_log hM1pos (by linarith)
    have havg_ineq : (1 - pErr) * Real.log (M : ℝ) - m47BinEnt pErr ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Pbar := by
      have hcomb := add_le_add hS1 hS2 |>.trans hsum_dpi
      have hmul := mul_le_mul_of_nonneg_left hcomb (inv_pos.mpr hMpos).le
      rw [mul_add,
        show (M : ℝ)⁻¹ * ((M : ℝ) * (1 - pErr) * Real.log ((M : ℝ) * (1 - pErr))) =
          (1 - pErr) * Real.log ((M : ℝ) * (1 - pErr)) by field_simp [hMpos.ne'],
        show (M : ℝ)⁻¹ * ((M : ℝ) * pErr * Real.log ((M : ℝ) * pErr / ((M : ℝ) - 1))) =
          pErr * Real.log ((M : ℝ) * pErr / ((M : ℝ) - 1)) by field_simp [hMpos.ne']] at hmul
      have hmul2 : pErr * Real.log ((M : ℝ) - 1) ≤ pErr * Real.log (M : ℝ) :=
        mul_le_mul_of_nonneg_left hlogM1_le hpErr_nn
      unfold m47BinEnt
      linarith
    have hbin := m47_binEnt_le_log_two hpErr_nn hpErr_le
    rw [sub_le_iff_le_add]
    have hdiv : (1 - pErr) * Real.log (M : ℝ) ≤
        (M : ℝ)⁻¹ * ∑ i : Fin M, m47KL (P i) Q + Real.log 2 := by linarith
    have hres := div_le_div_of_nonneg_right hdiv hlogM_pos.le
    rw [mul_div_cancel_right₀ _ hlogM_pos.ne'] at hres
    linarith
  · -- (5) Assouad's hypercube lemma
    intro d P T δ α hP hTV hKL avgHam
    have hflip_invol : ∀ (j : Fin d) (v : Fin d → Bool), m47FlipAt j (m47FlipAt j v) = v := by
      intro j v; funext i; simp only [m47FlipAt, Function.update]
      split_ifs with h
      · subst h; simp
      · rfl
    have hflip_ne : ∀ (j : Fin d) (v : Fin d → Bool), m47FlipAt j v j = !v j := fun j v => by
      simp [m47FlipAt]
    have hcoord_lb : ∀ j : Fin d,
        ∀ (c : ℝ), (∀ v, c ≤ 1 - m47TV (P v) (P (m47FlipAt j v))) →
          (1 / 2 : ℝ) * c ≤ ((2 : ℝ) ^ d)⁻¹ *
            ∑ v : Fin d → Bool, ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) := by
      intro j c hc
      have hsum_eq : ∑ v : Fin d → Bool, ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * ∑ v : Fin d → Bool,
            (∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) +
             ∑ x, P (m47FlipAt j v) x * (if T x j ≠ m47FlipAt j v j then (1 : ℝ) else 0)) := by
        let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
          ⟨m47FlipAt j, m47FlipAt j, hflip_invol j, hflip_invol j⟩
        have hreindex : ∑ v : Fin d → Bool,
            ∑ x, P (m47FlipAt j v) x * (if T x j ≠ m47FlipAt j v j then (1 : ℝ) else 0) =
            ∑ v : Fin d → Bool, ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) :=
          Equiv.sum_comp e (fun v => ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0))
        rw [Finset.sum_add_distrib, hreindex]; ring
      rw [hsum_eq]
      have hcard : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ) ^ d := by simp
      have hpair : ∀ v : Fin d → Bool,
          c ≤ ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) +
            ∑ x, P (m47FlipAt j v) x * (if T x j ≠ m47FlipAt j v j then (1 : ℝ) else 0) := by
        intro v
        let test : ι → ℝ := fun x => if T x j ≠ v j then 1 else 0
        have htest_b : ∀ x, 0 ≤ test x ∧ test x ≤ 1 := fun x => by
          dsimp only [test]; split_ifs <;> norm_num
        have hlc := (hlecam (P v) (P (m47FlipAt j v)) test
          ⟨fun x => ((hP v).1 x).le, (hP v).2⟩
          ⟨fun x => ((hP (m47FlipAt j v)).1 x).le, (hP (m47FlipAt j v)).2⟩ htest_b).1
        have hflip_test : ∀ x, (if T x j ≠ m47FlipAt j v j then (1 : ℝ) else 0) = 1 - test x := by
          intro x; dsimp only [test]; rw [hflip_ne j v]
          cases T x j <;> cases v j <;> norm_num
        simp_rw [hflip_test]
        exact (hc v).trans hlc
      have hsum_lb : (2 : ℝ) ^ d * c ≤ ∑ v : Fin d → Bool,
          (∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) +
           ∑ x, P (m47FlipAt j v) x * (if T x j ≠ m47FlipAt j v j then (1 : ℝ) else 0)) := by
        calc (2 : ℝ) ^ d * c = ∑ _v : Fin d → Bool, c := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
          _ ≤ _ := Finset.sum_le_sum fun v _ => hpair v
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      have hm := mul_le_mul_of_nonneg_left hsum_lb (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ d)⁻¹ * (1 / 2))
      have hl : ((2 : ℝ) ^ d)⁻¹ * (1 / 2) * ((2 : ℝ) ^ d * c) = (1 / 2) * c := by
        field_simp [h2pos.ne']
      linarith
    have havg_eq : avgHam = ∑ j : Fin d, ((2 : ℝ) ^ d)⁻¹ *
        ∑ v : Fin d → Bool, ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) := by
      dsimp only [avgHam]
      have hham : ∀ u v : Fin d → Bool,
          (m47Hamming u v : ℝ) = ∑ j : Fin d, (if u j ≠ v j then (1 : ℝ) else 0) := fun u v => by
        unfold m47Hamming
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
      simp_rw [hham, Finset.mul_sum]
      have hswap : ∀ v : Fin d → Bool,
          ∑ x, ∑ j : Fin d, ((2 : ℝ) ^ d)⁻¹ * (P v x * (if T x j ≠ v j then (1 : ℝ) else 0)) =
          ∑ j : Fin d, ((2 : ℝ) ^ d)⁻¹ * ∑ x, P v x * (if T x j ≠ v j then (1 : ℝ) else 0) :=
        fun v => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
    rw [havg_eq]
    constructor
    · calc ((d : ℝ) / 2) * (1 - δ) = ∑ _j : Fin d, (1 / 2 : ℝ) * (1 - δ) := by
            simp; ring
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
            hcoord_lb j (1 - δ) (fun v => by linarith [hTV v j])
    · calc ((d : ℝ) / 4) * Real.exp (-α) = ∑ _j : Fin d, (1 / 2 : ℝ) * ((1 / 2 : ℝ) * Real.exp (-α)) := by
            simp; ring
        _ ≤ _ := Finset.sum_le_sum fun j _ =>
            hcoord_lb j ((1 / 2 : ℝ) * Real.exp (-α)) (fun v => by
              have h1 := (hbh (P v) (P (m47FlipAt j v)) (hP v) (hP (m47FlipAt j v))).2.1
              have h2 : Real.exp (-α) ≤ Real.exp (-m47KL (P v) (P (m47FlipAt j v))) :=
                Real.exp_le_exp.mpr (by linarith [hKL v j])
              linarith)

/-! ### 2. Hammersley–Chapman–Robbins & Cramér–Rao Lower Bounds -/

/-- Exact finite-alphabet Hammersley–Chapman–Robbins (HCR) bound (zero regularity needed!)
and smooth Cramér–Rao lower bound with exact equality `iff` score proportionality. -/
theorem hammersley_chapman_robbins_and_cramer_rao {ι : Type*} [Fintype ι] :
    -- (1) Hammersley–Chapman–Robbins (HCR)
    (∀ (p q T : ι → ℝ),
      m47IsPosSimplex p → m47IsSimplex q →
        (m47Mean q T - m47Mean p T) ^ 2 ≤ m47Var p T * m47ChiSq q p ∧
        (0 < m47ChiSq q p → (m47Mean q T - m47Mean p T) ^ 2 / m47ChiSq q p ≤ m47Var p T)) ∧
    -- (2) Smooth Cramér–Rao lower bound, unbiased specialization & exact equality iff
    (∀ (p : ℝ → ι → ℝ) (p' T : ι → ℝ) (θ : ℝ),
      m47IsPosSimplex (p θ) →
      (∀ t, ∑ x, p t x = 1) →
      (∀ x, HasDerivAt (fun t => p t x) (p' x) θ) →
        let score : ι → ℝ := fun x => p' x / p θ x
        let I : ℝ := ∑ x, p θ x * (score x) ^ 2
        let m' : ℝ := ∑ x, p' x * T x
        HasDerivAt (fun t => m47Mean (p t) T) m' θ ∧
        ∑ x, p' x = 0 ∧
        0 ≤ I ∧
        m' ^ 2 ≤ m47Var (p θ) T * I ∧
        (m' = 1 → 0 < I ∧ I⁻¹ ≤ m47Var (p θ) T) ∧
        (0 < I →
          (m' ^ 2 = m47Var (p θ) T * I ↔
            ∀ x, T x - m47Mean (p θ) T = (m' / I) * score x))) := by
  constructor
  · intro p q T hp hq
    have hcov : ∑ x, (T x - m47Mean p T) * (q x - p x) = m47Mean q T - m47Mean p T := by
      have hdiff0 : ∑ x, (q x - p x) = 0 := by rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
      have hexp : ∀ x, (T x - m47Mean p T) * (q x - p x) =
          q x * T x - p x * T x - m47Mean p T * (q x - p x) := fun _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiff0, mul_zero, sub_zero]
      rfl
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x : ι => Real.sqrt (p x) * (T x - m47Mean p T))
      (fun x : ι => (q x - p x) / Real.sqrt (p x))
    have hL : ∑ x, Real.sqrt (p x) * (T x - m47Mean p T) * ((q x - p x) / Real.sqrt (p x)) =
        m47Mean q T - m47Mean p T := by
      rw [← hcov]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsp : Real.sqrt (p x) ≠ 0 := (Real.sqrt_pos.mpr (hp.1 x)).ne'
      field_simp [hsp]
    have hR1 : ∑ x, (Real.sqrt (p x) * (T x - m47Mean p T)) ^ 2 = m47Var p T := by
      unfold m47Var
      exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x).le]
    have hR2 : ∑ x, ((q x - p x) / Real.sqrt (p x)) ^ 2 = m47ChiSq q p := by
      unfold m47ChiSq
      exact Finset.sum_congr rfl fun x _ => by rw [div_pow, Real.sq_sqrt (hp.1 x).le]
    rw [hL, hR1, hR2] at hcs
    exact ⟨hcs, fun hpos => (div_le_iff₀ hpos).mpr hcs⟩
  · intro p p' T θ hp hsum1 hderiv score I m'
    have hsum_deriv : HasDerivAt (fun t => ∑ x : ι, p t x) (∑ x, p' x) θ :=
      HasDerivAt.fun_sum fun x _ => hderiv x
    have hconst : HasDerivAt (fun t => ∑ x : ι, p t x) 0 θ := by
      have : (fun t => ∑ x : ι, p t x) = fun _ => (1 : ℝ) := funext hsum1
      rw [this]; exact hasDerivAt_const θ (1 : ℝ)
    have hp'_sum : ∑ x, p' x = 0 := hsum_deriv.unique hconst
    have hm_deriv : HasDerivAt (fun t => m47Mean (p t) T) m' θ := by
      unfold m47Mean
      exact HasDerivAt.fun_sum fun x _ => (hderiv x).mul_const (T x)
    have hI_nn : 0 ≤ I := Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x).le (sq_nonneg _)
    have hcov : ∑ x, p θ x * (T x - m47Mean (p θ) T) * score x = m' := by
      have hterm : ∀ x, p θ x * (T x - m47Mean (p θ) T) * score x =
          p' x * T x - m47Mean (p θ) T * p' x := fun x => by
        dsimp only [score]; field_simp [(hp.1 x).ne']
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hp'_sum, mul_zero, sub_zero]
      rfl
    have hcs : m' ^ 2 ≤ m47Var (p θ) T * I := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun x : ι => Real.sqrt (p θ x) * (T x - m47Mean (p θ) T))
        (fun x : ι => Real.sqrt (p θ x) * score x)
      have hL : ∑ x, Real.sqrt (p θ x) * (T x - m47Mean (p θ) T) *
          (Real.sqrt (p θ x) * score x) = m' := by
        rw [← hcov]
        refine Finset.sum_congr rfl fun x _ => ?_
        calc Real.sqrt (p θ x) * (T x - m47Mean (p θ) T) * (Real.sqrt (p θ x) * score x)
            = (Real.sqrt (p θ x) * Real.sqrt (p θ x)) * (T x - m47Mean (p θ) T) * score x := by ring
          _ = p θ x * (T x - m47Mean (p θ) T) * score x := by rw [Real.mul_self_sqrt (hp.1 x).le]
      have hR1 : ∑ x, (Real.sqrt (p θ x) * (T x - m47Mean (p θ) T)) ^ 2 = m47Var (p θ) T := by
        unfold m47Var
        exact Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x).le]
      have hR2 : ∑ x, (Real.sqrt (p θ x) * score x) ^ 2 = I :=
        Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hp.1 x).le]
      rw [hL, hR1, hR2] at h; exact h
    have hunb : m' = 1 → 0 < I ∧ I⁻¹ ≤ m47Var (p θ) T := by
      intro hm1
      rw [hm1, one_pow] at hcs
      have hIpos : 0 < I := lt_of_le_of_ne hI_nn (fun hz => by rw [← hz, mul_zero] at hcs; linarith)
      exact ⟨hIpos, (inv_le_iff_one_le_mul₀' hIpos).mpr (by linarith)⟩
    have heq_iff : 0 < I → (m' ^ 2 = m47Var (p θ) T * I ↔
        ∀ x, T x - m47Mean (p θ) T = (m' / I) * score x) := by
      intro hIpos
      have hresid : ∑ x, p θ x * (T x - m47Mean (p θ) T - (m' / I) * score x) ^ 2 =
          m47Var (p θ) T - m' ^ 2 / I := by
        have hterm : ∀ x, p θ x * (T x - m47Mean (p θ) T - (m' / I) * score x) ^ 2 =
            p θ x * (T x - m47Mean (p θ) T) ^ 2 -
            2 * (m' / I) * (p θ x * (T x - m47Mean (p θ) T) * score x) +
            (m' / I) ^ 2 * (p θ x * (score x) ^ 2) := fun _ => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hcov]; change m47Var (p θ) T - 2 * (m' / I) * m' + (m' / I) ^ 2 * I = _
        field_simp [hIpos.ne']; ring
      constructor
      · intro heq x
        have h0 : ∑ y, p θ y * (T y - m47Mean (p θ) T - (m' / I) * score y) ^ 2 = 0 := by
          rw [hresid, heq]; field_simp [hIpos.ne']; ring
        have hpt := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
          mul_nonneg (hp.1 y).le (sq_nonneg _))).mp h0 x (Finset.mem_univ x)
        have hsq0 := (mul_eq_zero.mp hpt).resolve_left (hp.1 x).ne'
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      · intro hall
        have h0 : ∑ y, p θ y * (T y - m47Mean (p θ) T - (m' / I) * score y) ^ 2 = 0 :=
          Finset.sum_eq_zero fun y _ => by rw [hall y, sub_self, sq, mul_zero, mul_zero]
        rw [hresid] at h0
        have := sub_eq_zero.mp h0
        field_simp [hIpos.ne'] at this
        linarith
    exact ⟨hm_deriv, hp'_sum, hI_nn, hcs, hunb, heq_iff⟩

/-! ### 3. James–Stein (`d ≥ 3`) Inadmissibility, Stein's Lemma & Positive-Part Dominance -/

/-- Closed-form James–Stein risk `R(θ̂_JS, θ) = d σ² - (2 c (d - 2) - c²) σ⁴ 𝔼[1/‖X‖²]`. -/
def jsRisk (d : ℕ) (σ c E_invNormSq : ℝ) : ℝ :=
  (d : ℝ) * σ ^ 2 - (2 * c * ((d : ℝ) - 2) - c ^ 2) * σ ^ 4 * E_invNormSq

/-- Exact `d`-D divergence of `x ↦ x / ‖x‖²` (`(d - 2) / ‖x‖²`), 1D Gaussian Stein's lemma on
`[a, b]`, exact SURE / James–Stein risk formula, optimal `c* = d - 2` strict dominance over MLE
for ALL `d ≥ 3`, sharp failure at `d = 1, 2`, and Baranchik positive-part strict dominance on
every over-shrunk antipodal pair `{x, -x}`. -/
theorem james_stein_inadmissibility_and_positive_part :
    -- (1) Exact d-D divergence identity div(x / ‖x‖²) = (d - 2) / ‖x‖²
    (∀ (d : ℕ) (x : Fin d → ℝ),
      let r2 : ℝ := ∑ j : Fin d, (x j) ^ 2
      0 < r2 →
      ∃ divCoord : Fin d → ℝ,
        (∀ i : Fin d, HasDerivAt
          (fun t => t / ∑ j : Fin d, (Function.update x i t j) ^ 2) (divCoord i) (x i)) ∧
        ∑ i : Fin d, divCoord i = ((d : ℝ) - 2) / r2) ∧
    -- (2) Exact 1D Gaussian Stein's lemma via FTC integration by parts on [a, b]
    (∀ (μ σ a b : ℝ) (g g' : ℝ → ℝ),
      0 < σ →
      (∀ x, HasDerivAt g (g' x) x) →
      ContinuousOn g' (Set.Icc a b) →
      ContinuousOn g (Set.Icc a b) →
      a ≤ b →
        (∫ x in a..b, (x - μ) * g x * m47Gauss1d μ σ x) =
          σ ^ 2 * (∫ x in a..b, g' x * m47Gauss1d μ σ x) -
          σ ^ 2 * (g b * m47Gauss1d μ σ b - g a * m47Gauss1d μ σ a)) ∧
    -- (3) Exact SURE / James–Stein risk identity, d ≥ 3 strict dominance & d = 1, 2 failure
    (∀ (d : ℕ) (σ c E_invNormSq E_cross : ℝ),
      0 < σ → 0 < E_invNormSq →
      E_cross = ((d : ℝ) - 2) * σ ^ 2 * E_invNormSq →
        ((d : ℝ) * σ ^ 2 - 2 * c * σ ^ 2 * E_cross + c ^ 2 * σ ^ 4 * E_invNormSq =
          jsRisk d σ c E_invNormSq) ∧
        (jsRisk d σ ((d : ℝ) - 2) E_invNormSq ≤ jsRisk d σ c E_invNormSq) ∧
        (3 ≤ d → 0 < c → c < 2 * ((d : ℝ) - 2) →
          jsRisk d σ c E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (3 ≤ d →
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq =
            (d : ℝ) * σ ^ 2 - ((d : ℝ) - 2) ^ 2 * σ ^ 4 * E_invNormSq ∧
          jsRisk d σ ((d : ℝ) - 2) E_invNormSq < (d : ℝ) * σ ^ 2) ∧
        (d = 2 → c ≠ 0 → 2 * σ ^ 2 < jsRisk d σ c E_invNormSq) ∧
        (d = 1 → 0 < c → σ ^ 2 < jsRisk d σ c E_invNormSq)) ∧
    -- (4) Baranchik positive-part strict dominance on every over-shrunk antipodal pair {x, -x}
    (∀ (d : ℕ) (x θ : EuclideanSpace ℝ (Fin d)) (σ α : ℝ),
      0 < σ → 1 < α → x ≠ 0 →
        let w : EuclideanSpace ℝ (Fin d) → ℝ :=
          fun y => Real.exp (-(‖y - θ‖ ^ 2) / (2 * σ ^ 2))
        w x * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 +
          w (-x) * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 <
        w x * ‖(1 - α) • x - θ‖ ^ 2 +
          w (-x) * ‖(1 - α) • (-x) - θ‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) d-D divergence
    intro d x r2 hr2
    let divCoord : Fin d → ℝ := fun i => (r2 - 2 * (x i) ^ 2) / r2 ^ 2
    refine ⟨divCoord, fun i => ?_, ?_⟩
    · have hdenom_eq : (fun t : ℝ => ∑ j : Fin d, (Function.update x i t j) ^ 2) =
          fun t => t ^ 2 + (r2 - (x i) ^ 2) := by
        funext t
        have hsplit1 : ∑ j : Fin d, (Function.update x i t j) ^ 2 =
            t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          congr 1
          · simp
          · exact Finset.sum_congr rfl fun j hj => by
              simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have hsplit2 : r2 = (x i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 :=
          (Finset.add_sum_erase Finset.univ (fun j => (x j) ^ 2) (Finset.mem_univ i)).symm
        linarith
      have hfun_eq : (fun t : ℝ => t / ∑ j : Fin d, (Function.update x i t j) ^ 2) =
          fun t => t / (t ^ 2 + (r2 - (x i) ^ 2)) := by
        funext t; rw [congrFun hdenom_eq t]
      rw [hfun_eq]
      have hden_deriv : HasDerivAt (fun t : ℝ => t ^ 2 + (r2 - (x i) ^ 2)) (2 * x i) (x i) := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x i) (x i) := by
          simpa using hasDerivAt_pow 2 (x i)
        simpa using hsq.add_const (r2 - (x i) ^ 2)
      have hden_val : (x i) ^ 2 + (r2 - (x i) ^ 2) = r2 := by ring
      have hq := (hasDerivAt_id (x i)).div hden_deriv (by rw [hden_val]; exact hr2.ne')
      convert hq using 1
      dsimp only [divCoord, id_eq]; rw [hden_val]; ring
    · dsimp only [divCoord]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      change ((d : ℝ) * r2 - 2 * r2) / r2 ^ 2 = ((d : ℝ) - 2) / r2
      field_simp [hr2.ne']
  · -- (2) 1D Gaussian Stein's lemma on [a, b]
    intro μ σ a b g g' hσ hg hg'_cont hg_cont hab
    have hphi_deriv : ∀ x : ℝ, HasDerivAt (m47Gauss1d μ σ)
        (-((x - μ) / σ ^ 2) * m47Gauss1d μ σ x) x := by
      intro x
      unfold m47Gauss1d
      have hlin : HasDerivAt (fun y : ℝ => y - μ) 1 x := (hasDerivAt_id x).sub_const μ
      have hsq : HasDerivAt (fun y : ℝ => (y - μ) ^ 2) (2 * (x - μ)) x := by
        simpa using hlin.pow 2
      have harg : HasDerivAt (fun y : ℝ => -(y - μ) ^ 2 / (2 * σ ^ 2))
          (-((x - μ) / σ ^ 2)) x := by
        convert (hsq.neg).div_const (2 * σ ^ 2) using 1
        field_simp [hσ.ne']
      convert harg.exp.const_mul (σ * Real.sqrt (2 * Real.pi))⁻¹ using 1
      ring
    have hphi_cont : Continuous (m47Gauss1d μ σ) :=
      continuous_iff_continuousAt.mpr fun x => (hphi_deriv x).continuousAt
    have hF_deriv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun y => g y * m47Gauss1d μ σ y)
          (g' x * m47Gauss1d μ σ x - (σ ^ 2)⁻¹ * ((x - μ) * g x * m47Gauss1d μ σ x)) x := by
      intro x _
      convert (hg x).mul (hphi_deriv x) using 1
      field_simp [hσ.ne']; ring
    have hi1 : IntervalIntegrable (fun x => g' x * m47Gauss1d μ σ x) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact hg'_cont.mul hphi_cont.continuousOn
    have hi2 : IntervalIntegrable
        (fun x => (σ ^ 2)⁻¹ * ((x - μ) * g x * m47Gauss1d μ σ x)) MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.mul
        (((continuous_id.sub continuous_const).continuousOn.mul hg_cont).mul hphi_cont.continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hi1.sub hi2)
    have hsub := intervalIntegral.integral_sub hi1 hi2
    rw [intervalIntegral.integral_const_mul] at hsub
    have hcomb : (∫ x in a..b, g' x * m47Gauss1d μ σ x) -
        (σ ^ 2)⁻¹ * ∫ x in a..b, (x - μ) * g x * m47Gauss1d μ σ x =
        g b * m47Gauss1d μ σ b - g a * m47Gauss1d μ σ a := by
      rw [← hsub]; exact hftc
    have hmul := congrArg (fun t => σ ^ 2 * t) hcomb
    dsimp only at hmul
    rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_mul] at hmul
    linear_combination -hmul
  · -- (3) SURE / James–Stein risk identity
    intro d σ c E_invNormSq E_cross hσ hEpos hStein
    have hσ4 : 0 < σ ^ 4 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold jsRisk; rw [hStein]; ring
    · unfold jsRisk
      have hsq : 0 ≤ (c - ((d : ℝ) - 2)) ^ 2 * σ ^ 4 * E_invNormSq := by positivity
      linarith
    · intro hd hc0 hc_hi
      unfold jsRisk
      have hpos : 0 < (2 * c * ((d : ℝ) - 2) - c ^ 2) * σ ^ 4 * E_invNormSq := by
        have hq : 0 < 2 * c * ((d : ℝ) - 2) - c ^ 2 := by nlinarith
        positivity
      linarith
    · intro hd
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hpos : 0 < ((d : ℝ) - 2) ^ 2 * σ ^ 4 * E_invNormSq := by
        have : 0 < (d : ℝ) - 2 := by linarith
        positivity
      refine ⟨by unfold jsRisk; ring, ?_⟩
      unfold jsRisk; linarith
    · rintro rfl hc
      have hpos : 0 < c ^ 2 * σ ^ 4 * E_invNormSq := mul_pos (mul_pos (sq_pos_of_ne_zero hc) hσ4) hEpos
      unfold jsRisk; push_cast; linarith
    · rintro rfl hc
      have hpos : 0 < c * (c + 2) * σ ^ 4 * E_invNormSq := by positivity
      unfold jsRisk; push_cast; linarith
  · -- (4) Baranchik positive-part strict dominance on antipodal pair {x, -x}
    intro d x θ σ α hσ hα hx w
    set β : ℝ := α - 1
    have hβ : 0 < β := by linarith
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    set t : ℝ := inner ℝ x θ
    set s : ℝ := t / σ ^ 2
    set C : ℝ := Real.exp (-(‖x‖ ^ 2 + ‖θ‖ ^ 2) / (2 * σ ^ 2))
    have hC_pos : 0 < C := Real.exp_pos _
    have hwx : w x = C * Real.exp s := by
      dsimp only [w, C, s, t]
      rw [← Real.exp_add, norm_sub_sq_real]; congr 1; field_simp [hσ.ne']; ring
    have hwmx : w (-x) = C * Real.exp (-s) := by
      dsimp only [w, C, s, t]
      rw [← Real.exp_add, norm_sub_sq_real, norm_neg, inner_neg_left]
      congr 1; field_simp [hσ.ne']; ring
    have hd1 : ‖(1 - α) • x - θ‖ ^ 2 - ‖θ‖ ^ 2 = β ^ 2 * ‖x‖ ^ 2 + 2 * β * t := by
      have h1a : 1 - α = -β := by dsimp only [β]; ring
      rw [h1a, neg_smul, norm_sub_sq_real, norm_neg, norm_smul, Real.norm_of_nonneg hβ.le,
        mul_pow, inner_neg_left, real_inner_smul_left]
      ring
    have hd2 : ‖(1 - α) • (-x) - θ‖ ^ 2 - ‖θ‖ ^ 2 = β ^ 2 * ‖x‖ ^ 2 - 2 * β * t := by
      have h1a : (1 - α) • (-x) = β • x := by dsimp only [β]; module
      rw [h1a, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ.le,
        mul_pow, real_inner_smul_left]
      ring
    have hsym_nn : 0 ≤ t * (Real.exp s - Real.exp (-s)) := by
      rcases lt_trichotomy t 0 with ht | ht0 | ht
      · have hs : s < 0 := div_neg_of_neg_of_pos ht (sq_pos_of_pos hσ)
        have hlt : Real.exp s < Real.exp (-s) := Real.exp_lt_exp.mpr (by linarith)
        nlinarith
      · simp [ht0]
      · have hs : 0 < s := div_pos ht (sq_pos_of_pos hσ)
        have hlt : Real.exp (-s) < Real.exp s := Real.exp_lt_exp.mpr (by linarith)
        nlinarith
    have hterm1 : 0 < β ^ 2 * ‖x‖ ^ 2 * (Real.exp s + Real.exp (-s)) := by
      have : 0 < Real.exp s + Real.exp (-s) := add_pos (Real.exp_pos _) (Real.exp_pos _)
      positivity
    have hdiff : (w x * ‖(1 - α) • x - θ‖ ^ 2 + w (-x) * ‖(1 - α) • (-x) - θ‖ ^ 2) -
        (w x * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2 +
         w (-x) * ‖(0 : EuclideanSpace ℝ (Fin d)) - θ‖ ^ 2) =
        C * (β ^ 2 * ‖x‖ ^ 2 * (Real.exp s + Real.exp (-s)) +
             2 * β * (t * (Real.exp s - Real.exp (-s)))) := by
      rw [zero_sub, norm_neg, hwx, hwmx]
      linear_combination C * Real.exp s * hd1 + C * Real.exp (-s) * hd2
    have hpos : 0 < C * (β ^ 2 * ‖x‖ ^ 2 * (Real.exp s + Real.exp (-s)) +
        2 * β * (t * (Real.exp s - Real.exp (-s)))) :=
      mul_pos hC_pos (by nlinarith [hterm1, hβ, hsym_nn])
    linarith

/-! ### 4. Concrete Witnesses -/

/-- Concrete witnesses exercising every pillar of `M47`:
1. Bernoulli(`1/4`) vs. Bernoulli(`3/4`): `TV = 1/2`, exact Hellinger Le Cam equality
   `TV² = H² (2 - H²) = 1/4`, Bretagnolle–Huber, and Fano `M = 2, 4` checks;
2. Exact Cramér–Rao & HCR attainment on Bernoulli(`θ`) at `θ = 1/4` (`Var = 3/16`, `I = 16/3`);
3. James–Stein `d = 3` (`5/2 < 3`) vs. `d = 2` (`5/2 > 2`) vs. `d = 1` (`5/2 > 1`), exact `d = 3`
   divergence `= 1` at `(1, 0, 0)`, and strict Baranchik antipodal pair drop at `α = 2`. -/
theorem estimation_lower_bounds_m47_witness :
    -- (1) Bernoulli(1/4) vs Bernoulli(3/4): TV = 1/2, sharp Hellinger equality
    (let p : Bool → ℝ := fun b => if b then 1 / 4 else 3 / 4
     let q : Bool → ℝ := fun b => if b then 3 / 4 else 1 / 4
     m47TV p q = 1 / 2 ∧
     m47HellSq p q = 1 - Real.sqrt 3 / 2 ∧
     (m47TV p q) ^ 2 = m47HellSq p q * (2 - m47HellSq p q) ∧
     (1 / 2 : ℝ) * Real.exp (-m47KL p q) ≤ 1 - m47TV p q ∧
     (1 / 2 : ℝ) ≤ (4 : ℝ)⁻¹ * ∑ i : Fin 4, (1 - ∑ b : Bool, p b * (if i = 0 then (1 : ℝ) else 0))) ∧
    -- (2) Exact Cramér–Rao & HCR attainment on Bernoulli(θ) at θ = 1/4
    (let pFam : ℝ → Bool → ℝ := fun θ b => if b then θ else 1 - θ
     let T : Bool → ℝ := fun b => if b then 1 else 0
     let I : ℝ := 16 / 3
     m47Var (pFam (1 / 4)) T = 3 / 16 ∧
     m47Var (pFam (1 / 4)) T * I = 1 ∧
     m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = 1 / 3 ∧
     (m47Mean (pFam (1 / 2)) T - m47Mean (pFam (1 / 4)) T) ^ 2 /
       m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = m47Var (pFam (1 / 4)) T) ∧
    -- (3) James–Stein d = 3 strict dominance vs d = 1, 2 failure + d = 3 divergence = 1
    (jsRisk 3 1 1 (1 / 2) = 5 / 2 ∧ jsRisk 3 1 1 (1 / 2) < 3 ∧
     jsRisk 3 1 2 (1 / 2) = 3 ∧
     jsRisk 2 1 1 (1 / 2) = 5 / 2 ∧ 2 < jsRisk 2 1 1 (1 / 2) ∧
     jsRisk 1 1 1 (1 / 2) = 5 / 2 ∧ 1 < jsRisk 1 1 1 (1 / 2) ∧
     (let x : Fin 3 → ℝ := ![1, 0, 0]
      let r2 : ℝ := ∑ j : Fin 3, (x j) ^ 2
      ((3 : ℝ) - 2) / r2 = 1)) ∧
    -- (4) Baranchik antipodal pair strict drop at d = 3, x = θ = e₀, σ = 1, α = 2
    (let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
     let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => Real.exp (-(‖y - x‖ ^ 2) / 2)
     w x * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 +
       w (-x) * ‖(0 : EuclideanSpace ℝ (Fin 3)) - x‖ ^ 2 <
     w x * ‖(1 - (2 : ℝ)) • x - x‖ ^ 2 +
       w (-x) * ‖(1 - (2 : ℝ)) • (-x) - x‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q
    have hp : m47IsPosSimplex p := ⟨fun b => by cases b <;> norm_num [p],
      by simp only [Fintype.sum_bool, p]; norm_num⟩
    have hq : m47IsPosSimplex q := ⟨fun b => by cases b <;> norm_num [q],
      by simp only [Fintype.sum_bool, q]; norm_num⟩
    have htv : m47TV p q = 1 / 2 := by simp only [m47TV, Fintype.sum_bool, p, q]; norm_num
    have hhell : m47HellSq p q = 1 - Real.sqrt 3 / 2 := by
      simp only [m47HellSq, Fintype.sum_bool, p, q, ↓reduceIte, Bool.false_eq_true]
      have h1 : Real.sqrt ((1 / 4 : ℝ) * (3 / 4)) = Real.sqrt 3 / 4 := by
        rw [show (1 / 4 : ℝ) * (3 / 4) = 3 * (1 / 4) ^ 2 by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
      have h2 : Real.sqrt ((3 / 4 : ℝ) * (1 / 4)) = Real.sqrt 3 / 4 := by
        rw [mul_comm]; exact h1
      rw [h1, h2]; ring
    have hsharp : (m47TV p q) ^ 2 = m47HellSq p q * (2 - m47HellSq p q) := by
      rw [htv, hhell]
      have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hbh := (le_cam_fano_and_assouad_lower_bounds.2.2.1 p q hp hq).2.1
    have hfano : (1 / 2 : ℝ) ≤
        (4 : ℝ)⁻¹ * ∑ i : Fin 4, (1 - ∑ b : Bool, p b * (if i = 0 then (1 : ℝ) else 0)) := by
      have h := le_cam_fano_and_assouad_lower_bounds.2.2.2.1 4
        (fun _ => p) p (fun _ i => if i = 0 then 1 else 0) (by norm_num)
        (fun _ => hp) hp (fun _ => ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩)
      have hkl0 : m47KL p p = 0 := by simp [m47KL]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      simp only [hkl0, Finset.sum_const_zero, mul_zero, zero_add, Nat.cast_ofNat, hlog4] at h
      have hsimp : Real.log 2 / (2 * Real.log 2) = 1 / 2 := by field_simp [hlog2.ne']
      rw [hsimp] at h
      linarith
    exact ⟨htv, hhell, hsharp, hbh, hfano⟩
  · intro pFam T I
    have hmean : m47Mean (pFam (1 / 4)) T = 1 / 4 := by
      simp [m47Mean, pFam, T]
    have hmean2 : m47Mean (pFam (1 / 2)) T = 1 / 2 := by
      simp [m47Mean, pFam, T]
    have hvar : m47Var (pFam (1 / 4)) T = 3 / 16 := by
      simp only [m47Var, Fintype.sum_bool]; rw [hmean]; simp [pFam, T]; norm_num
    have hchi : m47ChiSq (pFam (1 / 2)) (pFam (1 / 4)) = 1 / 3 := by
      simp [m47ChiSq, pFam]; norm_num
    refine ⟨hvar, by rw [hvar]; dsimp only [I]; norm_num, hchi, ?_⟩
    rw [hmean, hmean2, hvar, hchi]; norm_num
  · refine ⟨by unfold jsRisk; norm_num, by unfold jsRisk; norm_num,
      by unfold jsRisk; norm_num, by unfold jsRisk; norm_num,
      by unfold jsRisk; norm_num, by unfold jsRisk; norm_num,
      by unfold jsRisk; norm_num, ?_⟩
    simp [Fin.sum_univ_three]; norm_num
  · intro x w
    have hxne : x ≠ 0 := by
      intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h; simp [x] at this
    have hbar := james_stein_inadmissibility_and_positive_part.2.2.2 3 x x 1 2
      one_pos (by norm_num) hxne
    simpa [w] using hbar

end TheoryLab.NNSubRiemannian
