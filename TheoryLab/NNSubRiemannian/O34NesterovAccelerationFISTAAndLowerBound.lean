import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# O46 (`O-11` | NEW Level-2 Frontier: Acceleration, Composite FISTA & Black-Box Complexity Lower Bounds)

Formalizes Nesterov's optimal first-order acceleration framework, composite proximal-gradient
FISTA, exact Polyak step-size convergence, and exact finite-dimensional tridiagonal black-box
complexity lower bounds (bridging `O02`/`O03`/`O15`/`O45`):

1. **Beck–Teboulle / Nesterov `O(1 / (T + 2)²)` Composite FISTA (`nesterov_agd_o_inv_t2_and_fista`)**:
   - Proves the composite 3-point proximal-gradient inequality (Beck–Teboulle Lemma 2.3) directly
     from convexity of `f`, `L`-smoothness of `f`, convexity of `g`, and optimality of the
     proximal step `x_+ = argmin_z {⟪∇f y, z - y⟫ + (L / 2) ‖z - y‖² + g z}` (with no smoothness
     assumed on `g`, and instantiating `x_+ = y - (1 / L) • ∇f y` for smooth AGD when `g = 0`).
   - Proves both the exact Beck–Teboulle recurrence (`t_0 = 1`, `t_{k+1} = (1 + √(1 + 4 t_k²)) / 2`,
     `t_{k+1}² - t_{k+1} = t_k²`) and the simple recurrence (`t_k = (k + 2) / 2`,
     `t_{k+1}² - t_{k+1} ≤ t_k²`) satisfy `t_k ≥ (k + 2) / 2` and `t_k ≥ 1`.
   - Proves the exact Tseng–FISTA Lyapunov descent and global rate in ANY real inner product space
     `E`: `F (x (T + 1)) - F x* ≤ 2 L ‖x₀ - x*‖² / (T + 2)²` for all `T : ℕ` (and `≤ 2 L ‖x₀ - x*‖² / (T + 1)²`).

2. **Strongly Convex Nesterov AGD `(1 - √(μ / L))^T` & Exact Polyak Step (`nesterov_sc_agd_and_polyak_step`)**:
   - Constant-momentum Nesterov SC-AGD (`β = (1 - √(μ / L)) / (1 + √(μ / L))`) satisfies the exact
     1-step estimate-sequence Lyapunov contraction `Φ_{k+1} ≤ (1 - √(μ / L)) Φ_k`, yielding
     `f (x T) - f x* ≤ (1 - √(μ / L))^T * ((L + μ) / 2) * ‖x₀ - x*‖²` in ANY real inner product space `E`.
   - Exact Polyak step size `η_k = (f x_k - f*) / ‖g_k‖²` (when `g_k ≠ 0`): exact Fejér contraction
     `‖x_{k+1} - x*‖² ≤ ‖x_k - x*‖² - (f x_k - f*)² / ‖g_k‖²`, `G`-Lipschitz `O(1 / √T)` minimum-gap
     bound `∃ k < T, f x_k - f* ≤ G ‖x₀ - x*‖ / √T`, and `μ`-SC `L`-smooth linear contraction
     `‖x_{k+1} - x*‖² ≤ (1 - μ / (2 L)) ‖x_k - x*‖²`.

3. **Exact Finite-Dimensional Tridiagonal Black-Box Lower Bounds (`nesterov_tridiagonal_lower_bounds`)**:
   - Smooth convex Nesterov chain `f_k` on `Fin d → ℝ` (`k < d`, `L > 0`): exact `L`-smoothness &
     convexity, exact gradient, exact global minimizer `x*_k` (`x*_k i = 1 - (i + 1)/(k + 2)` for
     `i ≤ k`), exact optimal value `f_k x*_k = -(L / 8) (k + 1) / (k + 2)`, norm bound
     `‖x*_k‖² ≤ (k + 1) / 3`, Krylov support-expansion step (`supp ⊆ [0, t) ⇒ supp(∇f_k) ⊆ [0, t]`),
     and universal lower bound `f_{2T} x - f_{2T} x*_{2T} ≥ (3 L / 32) ‖0 - x*_{2T}‖² / (T + 1)²`
     for every vector `x` in the `T`-step Krylov subspace (`2 T < d`)!
   - Strongly convex transparent-boundary tridiagonal chain `h` on `Fin d → ℝ` (`0 < μ < L`,
     `q = (√(L/μ) - 1) / (√(L/μ) + 1)`): exact `μ`-SC & `L`-smoothness, exact minimizer `x* i = q^(i+1)`,
     Krylov support expansion, and exact finite-`d` tail-ratio lower bound
     `‖x - x*‖² ≥ q^(2T) * ((1 - q^(2(d - T))) / (1 - q^(2d))) * ‖0 - x*‖²` (and `h x - h x* ≥ (μ / 2) ‖x - x*‖²`).

4. **Concrete Quantitative Witnesses (`nesterov_fista_lower_o46_witness`)**.
-/

open scoped BigOperators RealInnerProductSpace

namespace TheoryLab.NNSubRiemannian

/-! ### 1. Composite FISTA / Beck–Teboulle Nesterov Acceleration -/

/-- Exact Beck–Teboulle parameter sequence: `t₀ = 1`, `t_{k+1} = (1 + √(1 + 4 t_k²)) / 2`. -/
noncomputable def beckTeboulleT : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 + Real.sqrt (1 + 4 * (beckTeboulleT k) ^ 2)) / 2

/-- Simple Nesterov parameter sequence: `t_k = (k + 2) / 2`. -/
noncomputable def simpleNesterovT (k : ℕ) : ℝ := ((k : ℝ) + 2) / 2

lemma beckTeboulleT_spec :
    beckTeboulleT 0 = 1 ∧
    (∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ beckTeboulleT k) ∧
    (∀ k : ℕ, 1 ≤ beckTeboulleT k) ∧
    (∀ k : ℕ, (beckTeboulleT (k + 1)) ^ 2 - beckTeboulleT (k + 1) = (beckTeboulleT k) ^ 2) := by
  have hge : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ beckTeboulleT k := by
    intro k
    induction k with
    | zero => simp [beckTeboulleT]
    | succ k ih =>
      simp only [beckTeboulleT, Nat.cast_add, Nat.cast_one]
      have hk_nn : (0 : ℝ) ≤ ((k : ℝ) + 2) / 2 := by positivity
      have hsq_le : ((k : ℝ) + 2) ^ 2 ≤ 1 + 4 * (beckTeboulleT k) ^ 2 := by nlinarith
      have hrt : (k : ℝ) + 2 ≤ Real.sqrt (1 + 4 * (beckTeboulleT k) ^ 2) := by
        calc (k : ℝ) + 2 = Real.sqrt (((k : ℝ) + 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (1 + 4 * (beckTeboulleT k) ^ 2) := Real.sqrt_le_sqrt hsq_le
      linarith
  have h1 : ∀ k : ℕ, 1 ≤ beckTeboulleT k := fun k =>
    le_trans (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) (hge k)
  have hrec : ∀ k : ℕ,
      (beckTeboulleT (k + 1)) ^ 2 - beckTeboulleT (k + 1) = (beckTeboulleT k) ^ 2 := by
    intro k
    simp only [beckTeboulleT]
    have hsq : Real.sqrt (1 + 4 * (beckTeboulleT k) ^ 2) ^ 2 = 1 + 4 * (beckTeboulleT k) ^ 2 :=
      Real.sq_sqrt (by positivity)
    nlinarith [hsq]
  exact ⟨rfl, hge, h1, hrec⟩

lemma simpleNesterovT_spec :
    simpleNesterovT 0 = 1 ∧
    (∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ simpleNesterovT k) ∧
    (∀ k : ℕ, 1 ≤ simpleNesterovT k) ∧
    (∀ k : ℕ, (simpleNesterovT (k + 1)) ^ 2 - simpleNesterovT (k + 1) ≤ (simpleNesterovT k) ^ 2) := by
  refine ⟨by unfold simpleNesterovT; norm_num, fun _ => le_rfl, ?_, ?_⟩
  · intro k; unfold simpleNesterovT
    have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith
  · intro k; unfold simpleNesterovT; push_cast; nlinarith

/-- **Composite 3-Point Proximal-Gradient Inequality (Beck–Teboulle Lemma 2.3)**:
For convex `L`-smooth `f`, convex `g`, and any minimizer `x_next` of
`z ↦ ⟪grad_y, z - y⟫ + (L / 2) ‖z - y‖² + g z` in any real inner product space `E`,
every `z : E` satisfies `(f x_next + g x_next) - (f z + g z) ≤ (L / 2) (‖z - y‖² - ‖z - x_next‖²)`. -/
lemma prox_grad_three_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → ℝ} {L : ℝ} (hL : 0 < L) {y x_next grad_y : E}
    (hf_conv : ∀ z : E, f y + ⟪grad_y, z - y⟫ ≤ f z)
    (hf_smooth : f x_next ≤ f y + ⟪grad_y, x_next - y⟫ + (L / 2) * ‖x_next - y‖ ^ 2)
    (hg_conv : ∀ (a b : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      g ((1 - s) • a + s • b) ≤ (1 - s) * g a + s * g b)
    (hmin : ∀ z : E,
      ⟪grad_y, x_next - y⟫ + (L / 2) * ‖x_next - y‖ ^ 2 + g x_next ≤
      ⟪grad_y, z - y⟫ + (L / 2) * ‖z - y‖ ^ 2 + g z)
    (z : E) :
    (f x_next + g x_next) - (f z + g z) ≤ (L / 2) * (‖z - y‖ ^ 2 - ‖z - x_next‖ ^ 2) := by
  let d : E := z - x_next
  let A : ℝ := ⟪grad_y + L • (x_next - y), d⟫ + (g z - g x_next)
  let B : ℝ := (L / 2) * ‖d‖ ^ 2
  have hlin : ∀ s : ℝ, 0 < s → s ≤ 1 → 0 ≤ A + s * B := by
    intro s hs0 hs1
    let z_s : E := (1 - s) • x_next + s • z
    have hzs_sub : z_s - y = (x_next - y) + s • d := by
      dsimp only [z_s, d]; module
    have hopt := hmin z_s
    have hgc := hg_conv x_next z s hs0.le hs1
    have hnorm_exp : ‖(x_next - y) + s • d‖ ^ 2 =
        ‖x_next - y‖ ^ 2 + 2 * s * ⟪x_next - y, d⟫ + s ^ 2 * ‖d‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hs0.le]
      ring
    have hinner_exp : ⟪grad_y, (x_next - y) + s • d⟫ = ⟪grad_y, x_next - y⟫ + s * ⟪grad_y, d⟫ := by
      rw [inner_add_right, real_inner_smul_right]
    have hinner_A : ⟪grad_y + L • (x_next - y), d⟫ = ⟪grad_y, d⟫ + L * ⟪x_next - y, d⟫ := by
      rw [inner_add_left, real_inner_smul_left]
    rw [hzs_sub, hnorm_exp, hinner_exp] at hopt
    have hmul : 0 ≤ s * (A + s * B) := by dsimp only [A, B]; rw [hinner_A]; linarith
    exact nonneg_of_mul_nonneg_right hmul hs0
  have hA_nn : 0 ≤ A := by
    by_contra hneg
    push_neg at hneg
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    let s : ℝ := min 1 ((-A) / (2 * (B + 1)))
    have hs0 : 0 < s := lt_min one_pos (div_pos (by linarith) (by linarith))
    have hs1 : s ≤ 1 := min_le_left _ _
    have hsB : s * B ≤ -A / 2 := by
      have h1 : s ≤ (-A) / (2 * (B + 1)) := min_le_right _ _
      have h2 : s * (2 * (B + 1)) ≤ -A := (le_div_iff₀ (by linarith)).mp h1
      nlinarith
    linarith [hlin s hs0 hs1]
  have hinner_A : ⟪grad_y + L • (x_next - y), d⟫ = ⟪grad_y, d⟫ + L * ⟪x_next - y, d⟫ := by
    rw [inner_add_left, real_inner_smul_left]
  have hfc := hf_conv z
  have hgrad_split : ⟪grad_y, x_next - y⟫ - ⟪grad_y, z - y⟫ = -⟪grad_y, d⟫ := by
    have : (x_next - y) - (z - y) = -d := by dsimp only [d]; module
    rw [← inner_sub_right, this, inner_neg_right]
  have hpol : ‖z - y‖ ^ 2 - ‖z - x_next‖ ^ 2 =
      ‖x_next - y‖ ^ 2 + 2 * ⟪x_next - y, d⟫ := by
    have : z - y = (x_next - y) + d := by dsimp only [d]; module
    rw [this, norm_add_sq_real]
    dsimp only [d]; ring
  dsimp only [A] at hA_nn
  rw [hinner_A] at hA_nn
  rw [hpol]
  linarith

/-- Smooth gradient-descent step `x_next = y - (1 / L) • grad_y` satisfies the `g = 0` proximal
optimality condition in any real inner product space `E`. -/
lemma smooth_grad_step_minimizes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} (hL : 0 < L) (y grad_y z : E) :
    let x_next : E := y - (1 / L) • grad_y
    ⟪grad_y, x_next - y⟫ + (L / 2) * ‖x_next - y‖ ^ 2 ≤
    ⟪grad_y, z - y⟫ + (L / 2) * ‖z - y‖ ^ 2 := by
  intro x_next
  have hx : x_next - y = -(1 / L) • grad_y := by dsimp only [x_next]; module
  have hdiff : z - y = (z - x_next) - (1 / L) • grad_y := by dsimp only [x_next]; module
  have hnorm_pos : ‖(1 / L) • grad_y‖ ^ 2 = (1 / L) ^ 2 * ‖grad_y‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L), mul_pow]
  have hnorm_neg : ‖-(1 / L) • grad_y‖ ^ 2 = (1 / L) ^ 2 * ‖grad_y‖ ^ 2 := by
    rw [neg_smul, norm_neg, hnorm_pos]
  rw [hx, hdiff, norm_sub_sq_real, hnorm_neg, hnorm_pos]
  rw [inner_sub_right, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_smul_right]
  have hcancel : L * (1 / L) = 1 := mul_one_div_cancel hL.ne'
  have hsq : 0 ≤ (L / 2) * ‖z - x_next‖ ^ 2 := by positivity
  rw [real_inner_comm grad_y (z - x_next)]
  have hsimp : L / 2 * (2 * (1 / L * ⟪grad_y, z - x_next⟫)) = ⟪grad_y, z - x_next⟫ := by
    field_simp [hL.ne']
  have hsimp2 : 1 / L * ⟪grad_y, grad_y⟫ = (1 / L) * ‖grad_y‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have hsimp3 : L / 2 * ((1 / L) ^ 2 * ‖grad_y‖ ^ 2) = (1 / (2 * L)) * ‖grad_y‖ ^ 2 := by
    field_simp [hL.ne']
  linarith

/-- **O46 Theorem 1 (Beck–Teboulle / Nesterov `O(1 / (T + 2)²)` Composite FISTA)**:
In ANY real inner product space `E`, for any convex objective `F` (`F x* ≤ F x`), `L > 0`, any
parameter sequence `t : ℕ → ℝ` with `t 0 = 1`, `∀ k, (k + 2) / 2 ≤ t k`, and
`∀ k, t (k + 1)² - t (k + 1) ≤ t k²` (satisfied by both `beckTeboulleT` and `simpleNesterovT`),
and any sequence `(x, y)` obeying `y 0 = x 0`,
`y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k)`, and the composite 3-point
inequality `F (x (k + 1)) - F z ≤ (L / 2) (‖z - y k‖² - ‖z - x (k + 1)‖²)`:
1. Exact Lyapunov monotonicity for `u_{k+1} = t_k x_{k+1} - (t_k - 1) x_k`:
   `t_{k+1}² (F x_{k+2} - F x*) + (L / 2) ‖u_{k+2} - x*‖² ≤ t_k² (F x_{k+1} - F x*) + (L / 2) ‖u_{k+1} - x*‖²`;
2. Global invariant `t_T² (F x_{T+1} - F x*) + (L / 2) ‖u_{T+1} - x*‖² ≤ (L / 2) ‖x 0 - x*‖²`;
3. Sharp **`O(1 / (T + 2)²)`** convergence rate (and `≤ 2 L ‖x 0 - x*‖² / (T + 1)²`):
   `F (x (T + 1)) - F x* ≤ 2 * L * ‖x 0 - x*‖² / (T + 2)²` for ALL `T : ℕ`! -/
theorem nesterov_agd_o_inv_t2_and_fista {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {L : ℝ} (hL : 0 < L) {x_star : E} (hmin : ∀ x : E, F x_star ≤ F x)
    (hF_conv : ∀ (a b : E) (s : ℝ), 0 ≤ s → s ≤ 1 →
      F ((1 - s) • a + s • b) ≤ (1 - s) * F a + s * F b)
    (t : ℕ → ℝ) (ht0 : t 0 = 1) (ht_ge : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k)
    (ht_rec : ∀ k : ℕ, (t (k + 1)) ^ 2 - t (k + 1) ≤ (t k) ^ 2)
    (x y : ℕ → E) (hy0 : y 0 = x 0)
    (hy_rec : ∀ k : ℕ,
      y (k + 1) = x (k + 1) + ((t k - 1) / t (k + 1)) • (x (k + 1) - x k))
    (h3pt : ∀ (k : ℕ) (z : E),
      F (x (k + 1)) - F z ≤ (L / 2) * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2)) :
    let u : ℕ → E := fun k => t k • x (k + 1) - (t k - 1) • x k
    (∀ k : ℕ,
      (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) + (L / 2) * ‖u (k + 1) - x_star‖ ^ 2 ≤
      (t k) ^ 2 * (F (x (k + 1)) - F x_star) + (L / 2) * ‖u k - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      (t T) ^ 2 * (F (x (T + 1)) - F x_star) + (L / 2) * ‖u T - x_star‖ ^ 2 ≤
      (L / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ T : ℕ,
      F (x (T + 1)) - F x_star ≤ 2 * L * ‖x 0 - x_star‖ ^ 2 / ((T : ℝ) + 2) ^ 2) := by
  intro u
  have ht1 : ∀ k : ℕ, 1 ≤ t k := fun k =>
    le_trans (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; linarith) (ht_ge k)
  have hstep : ∀ k : ℕ,
      (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) + (L / 2) * ‖u (k + 1) - x_star‖ ^ 2 ≤
      (t k) ^ 2 * (F (x (k + 1)) - F x_star) + (L / 2) * ‖u k - x_star‖ ^ 2 := by
    intro k
    have htk1_pos : 0 < t (k + 1) := lt_of_lt_of_le one_pos (ht1 (k + 1))
    let s : ℝ := 1 / t (k + 1)
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by dsimp only [s]; exact (div_le_one htk1_pos).mpr (ht1 (k + 1))
    let z : E := (1 - s) • x (k + 1) + s • x_star
    have hFz : F z ≤ (1 - s) * F (x (k + 1)) + s * F x_star := hF_conv (x (k + 1)) x_star s hs0 hs1
    have h3 := h3pt (k + 1) z
    have hcomb : F (x (k + 2)) - F x_star - (1 - s) * (F (x (k + 1)) - F x_star) ≤
        (L / 2) * (‖z - y (k + 1)‖ ^ 2 - ‖z - x (k + 2)‖ ^ 2) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (t (k + 1)))
    have h1ms_t : (t (k + 1)) ^ 2 * (1 - s) = (t (k + 1)) ^ 2 - t (k + 1) := by
      dsimp only [s]; field_simp [htk1_pos.ne']
    have hlhs : (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) -
        ((t (k + 1)) ^ 2 - t (k + 1)) * (F (x (k + 1)) - F x_star) ≤
        (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star - (1 - s) * (F (x (k + 1)) - F x_star)) := by
      have hring : (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star - (1 - s) * (F (x (k + 1)) - F x_star)) =
          (t (k + 1)) ^ 2 * (F (x (k + 2)) - F x_star) -
          ((t (k + 1)) ^ 2 * (1 - s)) * (F (x (k + 1)) - F x_star) := by ring
      rw [hring, h1ms_t]
    have hv1 : t (k + 1) • (z - y (k + 1)) = x_star - u k := by
      have htz : t (k + 1) • z = (t (k + 1) - 1) • x (k + 1) + x_star := by
        dsimp only [z, s]
        rw [smul_add, smul_smul, smul_smul]
        have hc1 : t (k + 1) * (1 - 1 / t (k + 1)) = t (k + 1) - 1 := by field_simp [htk1_pos.ne']
        have hc2 : t (k + 1) * (1 / t (k + 1)) = 1 := mul_one_div_cancel htk1_pos.ne'
        rw [hc1, hc2, one_smul]
      have hty : t (k + 1) • y (k + 1) = (t (k + 1) - 1) • x (k + 1) + u k := by
        rw [hy_rec k, smul_add, smul_smul]
        have hc : t (k + 1) * ((t k - 1) / t (k + 1)) = t k - 1 := by field_simp [htk1_pos.ne']
        rw [hc]; dsimp only [u]; module
      rw [smul_sub, htz, hty]; module
    have hv2 : t (k + 1) • (x (k + 2) - z) = u (k + 1) - x_star := by
      have htz : t (k + 1) • z = (t (k + 1) - 1) • x (k + 1) + x_star := by
        dsimp only [z, s]
        rw [smul_add, smul_smul, smul_smul]
        have hc1 : t (k + 1) * (1 - 1 / t (k + 1)) = t (k + 1) - 1 := by field_simp [htk1_pos.ne']
        have hc2 : t (k + 1) * (1 / t (k + 1)) = 1 := mul_one_div_cancel htk1_pos.ne'
        rw [hc1, hc2, one_smul]
      rw [smul_sub, htz]; dsimp only [u]; module
    have hnorm1 : (t (k + 1)) ^ 2 * ‖z - y (k + 1)‖ ^ 2 = ‖u k - x_star‖ ^ 2 := by
      rw [← mul_pow, ← Real.norm_of_nonneg htk1_pos.le, ← norm_smul, hv1, norm_sub_rev]
    have hnorm2 : (t (k + 1)) ^ 2 * ‖z - x (k + 2)‖ ^ 2 = ‖u (k + 1) - x_star‖ ^ 2 := by
      rw [norm_sub_rev z (x (k + 2)), ← mul_pow, ← Real.norm_of_nonneg htk1_pos.le, ← norm_smul, hv2]
    have hrhs : (t (k + 1)) ^ 2 * ((L / 2) * (‖z - y (k + 1)‖ ^ 2 - ‖z - x (k + 2)‖ ^ 2)) =
        (L / 2) * (‖u k - x_star‖ ^ 2 - ‖u (k + 1) - x_star‖ ^ 2) := by
      calc (t (k + 1)) ^ 2 * ((L / 2) * (‖z - y (k + 1)‖ ^ 2 - ‖z - x (k + 2)‖ ^ 2))
          = (L / 2) * ((t (k + 1)) ^ 2 * ‖z - y (k + 1)‖ ^ 2 -
              (t (k + 1)) ^ 2 * ‖z - x (k + 2)‖ ^ 2) := by ring
        _ = (L / 2) * (‖u k - x_star‖ ^ 2 - ‖u (k + 1) - x_star‖ ^ 2) := by rw [hnorm1, hnorm2]
    have hdrop : ((t (k + 1)) ^ 2 - t (k + 1)) * (F (x (k + 1)) - F x_star) ≤
        (t k) ^ 2 * (F (x (k + 1)) - F x_star) :=
      mul_le_mul_of_nonneg_right (ht_rec k) (sub_nonneg.mpr (hmin (x (k + 1))))
    linarith
  have hinv : ∀ T : ℕ,
      (t T) ^ 2 * (F (x (T + 1)) - F x_star) + (L / 2) * ‖u T - x_star‖ ^ 2 ≤
      (L / 2) * ‖x 0 - x_star‖ ^ 2 := by
    intro T
    induction T with
    | zero =>
      have hu0 : u 0 = x 1 := by dsimp only [u]; rw [ht0]; simp
      have h0 := h3pt 0 x_star
      rw [hy0, norm_sub_rev x_star (x 0), norm_sub_rev x_star (x 1)] at h0
      rw [ht0, hu0]; linarith
    | succ k ih => exact le_trans (hstep k) ih
  have hrate : ∀ T : ℕ,
      F (x (T + 1)) - F x_star ≤ 2 * L * ‖x 0 - x_star‖ ^ 2 / ((T : ℝ) + 2) ^ 2 := by
    intro T
    have hT := hinv T
    have hnn : 0 ≤ (L / 2) * ‖u T - x_star‖ ^ 2 := by positivity
    have hf_le : (t T) ^ 2 * (F (x (T + 1)) - F x_star) ≤ (L / 2) * ‖x 0 - x_star‖ ^ 2 := by linarith
    have ht_sq : ((T : ℝ) + 2) ^ 2 / 4 ≤ (t T) ^ 2 := by
      have h := ht_ge T
      have hnn' : (0 : ℝ) ≤ ((T : ℝ) + 2) / 2 := by positivity
      nlinarith
    have hprod_le : (((T : ℝ) + 2) ^ 2 / 4) * (F (x (T + 1)) - F x_star) ≤
        (L / 2) * ‖x 0 - x_star‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right ht_sq (sub_nonneg.mpr (hmin (x (T + 1))))) hf_le
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((T : ℝ) + 2) ^ 2)]
    linarith
  exact ⟨hstep, hinv, hrate⟩

/-! ### 2. Strongly Convex Nesterov AGD & Exact Polyak Step Size -/

/-- **O46 Theorem 2 (Strongly Convex Nesterov AGD `(1 - √(μ/L))^T` & Exact Polyak Step Size)**:
In ANY real inner product space `E`:
1. **SC-AGD**: For `0 < μ ≤ L`, `s = √(μ / L)`, `β = (1 - s) / (1 + s)`, constant-momentum Nesterov
   AGD (`x_{k+1} = y_k - (1 / L) • g(y_k)`, `y_{k+1} = x_{k+1} + β • (x_{k+1} - x_k)`) achieves the
   exact estimate-sequence contraction `Φ_{k+1} ≤ (1 - s) Φ_k` and global rate
   `f (x T) - f x* ≤ (1 - √(μ / L))^T * ((L + μ) / 2) * ‖x₀ - x*‖²`!
2. **Polyak Step**: For `x_{k+1} = x_k - ((f x_k - f*) / ‖g_k‖²) • g_k` (or `x_k` if `g_k = 0`):
   - Exact Fejér contraction `‖x_{k+1} - x*‖² ≤ ‖x_k - x*‖² - (f x_k - f*)² / ‖g_k‖²`;
   - `G`-Lipschitz `O(1 / √T)` rate `∃ k < T, f x_k - f* ≤ G ‖x₀ - x*‖ / √T` (for `T ≥ 1`);
   - `μ`-SC `L`-smooth linear rate `‖x_{k+1} - x*‖² ≤ (1 - μ / (2 L)) ‖x_k - x*‖²`. -/
theorem nesterov_sc_agd_and_polyak_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (∀ (f : E → ℝ) (grad : E → E) (μ L : ℝ) (x_star : E) (x y : ℕ → E),
      0 < μ → μ ≤ L →
      (∀ z : E, f x_star ≤ f z) →
      (∀ a b : E, f b + ⟪grad b, a - b⟫ + (μ / 2) * ‖a - b‖ ^ 2 ≤ f a) →
      (∀ a b : E, f a ≤ f b + ⟪grad b, a - b⟫ + (L / 2) * ‖a - b‖ ^ 2) →
      grad x_star = 0 →
      y 0 = x 0 →
      (∀ k : ℕ, x (k + 1) = y k - (1 / L) • grad (y k)) →
      (∀ k : ℕ,
        let s : ℝ := Real.sqrt (μ / L)
        y (k + 1) = x (k + 1) + ((1 - s) / (1 + s)) • (x (k + 1) - x k)) →
      let s : ℝ := Real.sqrt (μ / L)
      ∀ T : ℕ,
        f (x T) - f x_star ≤ (1 - s) ^ T * ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2) ∧
    (∀ (f : E → ℝ) (grad : E → E) (x_star : E) (x : ℕ → E),
      (∀ z : E, f x_star ≤ f z) →
      (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ ≤ f x_star) →
      (∀ k : ℕ,
        (grad (x k) = 0 → x (k + 1) = x k) ∧
        (grad (x k) ≠ 0 → x (k + 1) = x k - ((f (x k) - f x_star) / ‖grad (x k)‖ ^ 2) • grad (x k))) →
      (∀ k : ℕ, grad (x k) ≠ 0 →
        ‖x (k + 1) - x_star‖ ^ 2 ≤
        ‖x k - x_star‖ ^ 2 - (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2) ∧
      (∀ (G : ℝ) (T : ℕ), 0 < G → 0 < T → (∀ k : ℕ, ‖grad (x k)‖ ≤ G) →
        ∃ k : ℕ, k < T ∧ f (x k) - f x_star ≤ G * ‖x 0 - x_star‖ / Real.sqrt T) ∧
      (∀ (μ L : ℝ), 0 < μ → μ ≤ L →
        (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ + (μ / 2) * ‖x_star - x k‖ ^ 2 ≤ f x_star) →
        (∀ k : ℕ, ‖grad (x k)‖ ^ 2 ≤ 2 * L * (f (x k) - f x_star)) →
        ∀ k : ℕ, ‖x (k + 1) - x_star‖ ^ 2 ≤ (1 - μ / (2 * L)) * ‖x k - x_star‖ ^ 2)) := by
  constructor
  · intro f grad μ L x_star x y hμ hμL hmin hsc hsm hgx0 hy0 hx_rec hy_rec s T
    have hL : 0 < L := lt_of_lt_of_le hμ hμL
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hμ hL)
    have hs_sq : s ^ 2 = μ / L := Real.sq_sqrt (div_pos hμ hL).le
    have hs_le1 : s ≤ 1 := by
      have : μ / L ≤ 1 := (div_le_one hL).mpr hμL
      calc s = Real.sqrt (μ / L) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt this
        _ = 1 := Real.sqrt_one
    have h1ps_pos : 0 < 1 + s := by linarith
    let v : ℕ → E := fun k => (1 / s) • ((1 + s) • y k - x k)
    have hv0 : v 0 = x 0 := by
      dsimp only [v]; rw [hy0]
      have : (1 + s) • x 0 - x 0 = s • x 0 := by module
      rw [this, smul_smul, one_div_mul_cancel hs_pos.ne', one_smul]
    have hv_rec : ∀ k : ℕ, v (k + 1) = (1 - s) • v k + s • y k - (s / μ) • grad (y k) := by
      intro k
      have hg_eq : (s / μ) • grad (y k) = (1 / s) • (y k - x (k + 1)) := by
        have h1 : y k - x (k + 1) = (1 / L) • grad (y k) := by rw [hx_rec k]; module
        rw [h1, smul_smul]
        congr 1
        have hsL : s ^ 2 * L = μ := by rw [hs_sq]; field_simp [hL.ne']
        field_simp [hs_pos.ne', hμ.ne', hL.ne']; linarith
      have hlhs : v (k + 1) = (1 / s) • (s • x (k + 1) + (1 - s) • (x (k + 1) - x k)) := by
        dsimp only [v]; rw [hy_rec k]
        congr 1
        rw [smul_add, smul_smul]
        have hc : (1 + s) * ((1 - s) / (1 + s)) = 1 - s := mul_div_cancel₀ _ h1ps_pos.ne'
        rw [hc]; module
      rw [hlhs, hg_eq]; dsimp only [v]
      have hc1 : (1 - s) * (1 / s) * (1 + s) + s - 1 / s = 0 := by
        field_simp [hs_pos.ne']; ring
      have hc2 : (1 - s) * (1 / s) = (1 / s) * (1 - s) := by ring
      have hx_term : ((1 - s) • ((1 / s) • ((1 + s) • y k - x k)) + s • y k -
          (1 / s) • (y k - x (k + 1))) -
          (1 / s) • (s • x (k + 1) + (1 - s) • (x (k + 1) - x k)) = 0 := by
        calc _ = ((1 - s) * (1 / s) * (1 + s) + s - 1 / s) • y k := by module
          _ = 0 := by rw [hc1, zero_smul]
      exact (sub_eq_zero.mp hx_term).symm
    let Φ : ℕ → ℝ := fun k => (f (x k) - f x_star) + (μ / 2) * ‖v k - x_star‖ ^ 2
    have hstep : ∀ k : ℕ, Φ (k + 1) ≤ (1 - s) * Φ k := by
      intro k
      let g : E := grad (y k)
      let w : E := (1 - s) • v k + s • y k
      have hdesc : f (x (k + 1)) ≤ f (y k) - (1 / (2 * L)) * ‖g‖ ^ 2 := by
        have h1 := hsm (x (k + 1)) (y k)
        have hdx : x (k + 1) - y k = -(1 / L) • g := by rw [hx_rec k]; module
        rw [hdx, neg_smul, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_neg, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / L),
          mul_pow] at h1
        have h2 : -(1 / L * ‖g‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖g‖ ^ 2) =
            -(1 / (2 * L)) * ‖g‖ ^ 2 := by field_simp [hL.ne']; ring
        linarith
      have hsc_star := hsc x_star (y k)
      have hsc_xk := hsc (x k) (y k)
      have hsc_xk' : f (y k) + ⟪g, x k - y k⟫ ≤ f (x k) := by
        have : 0 ≤ (μ / 2) * ‖x k - y k‖ ^ 2 := by positivity
        linarith
      have hcomb_vec : s • (x_star - y k) + (1 - s) • (x k - y k) = s • (x_star - w) := by
        have hxk_eq : x k = (1 + s) • y k - s • v k := by
          dsimp only [v]; rw [smul_smul, mul_one_div_cancel hs_pos.ne', one_smul]; module
        rw [hxk_eq]; dsimp only [w]; module
      have hsc_comb : f (y k) + s * ⟪g, x_star - w⟫ + (s * μ / 2) * ‖x_star - y k‖ ^ 2 ≤
          s * f x_star + (1 - s) * f (x k) := by
        have h1 := mul_le_mul_of_nonneg_left hsc_star hs_pos.le
        have h2 := mul_le_mul_of_nonneg_left hsc_xk' (by linarith : 0 ≤ 1 - s)
        have hin : s * ⟪g, x_star - y k⟫ + (1 - s) * ⟪g, x k - y k⟫ = s * ⟪g, x_star - w⟫ := by
          rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb_vec,
            real_inner_smul_right]
        linarith
      have hvk1 : (μ / 2) * ‖v (k + 1) - x_star‖ ^ 2 =
          (μ / 2) * ‖w - x_star‖ ^ 2 - s * ⟪g, w - x_star⟫ + (1 / (2 * L)) * ‖g‖ ^ 2 := by
        have heq : v (k + 1) - x_star = (w - x_star) - (s / μ) • g := by
          rw [hv_rec k]; dsimp only [w]; module
        rw [heq, norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ s / μ), mul_pow,
          real_inner_comm g (w - x_star)]
        have hc1 : (μ / 2) * (2 * (s / μ)) = s := by field_simp [hμ.ne']
        have hc2 : (μ / 2) * (s / μ) ^ 2 = 1 / (2 * L) := by
          have hsL : s ^ 2 * L = μ := by rw [hs_sq]; field_simp [hL.ne']
          field_simp [hμ.ne', hL.ne']; linarith [hsL]
        calc (μ / 2) * (‖w - x_star‖ ^ 2 - 2 * (s / μ * ⟪g, w - x_star⟫) +
                (s / μ) ^ 2 * ‖g‖ ^ 2)
            = (μ / 2) * ‖w - x_star‖ ^ 2 - ((μ / 2) * (2 * (s / μ))) * ⟪g, w - x_star⟫ +
                ((μ / 2) * (s / μ) ^ 2) * ‖g‖ ^ 2 := by ring
          _ = (μ / 2) * ‖w - x_star‖ ^ 2 - s * ⟪g, w - x_star⟫ + (1 / (2 * L)) * ‖g‖ ^ 2 := by
              rw [hc1, hc2]
      have hnorm_conv : ‖w - x_star‖ ^ 2 ≤
          (1 - s) * ‖v k - x_star‖ ^ 2 + s * ‖y k - x_star‖ ^ 2 := by
        have hw_eq : w - x_star = (1 - s) • (v k - x_star) + s • (y k - x_star) := by
          dsimp only [w]; module
        have htri : ‖w - x_star‖ ≤ (1 - s) * ‖v k - x_star‖ + s * ‖y k - x_star‖ := by
          rw [hw_eq]
          refine le_trans (norm_add_le _ _) ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - s),
            Real.norm_of_nonneg hs_pos.le]
        have hsq1 : ‖w - x_star‖ ^ 2 ≤ ((1 - s) * ‖v k - x_star‖ + s * ‖y k - x_star‖) ^ 2 := by
          nlinarith [norm_nonneg (w - x_star)]
        have hjensen : ((1 - s) * ‖v k - x_star‖ + s * ‖y k - x_star‖) ^ 2 ≤
            (1 - s) * ‖v k - x_star‖ ^ 2 + s * ‖y k - x_star‖ ^ 2 := by
          have hnn' : 0 ≤ s * (1 - s) * (‖v k - x_star‖ - ‖y k - x_star‖) ^ 2 :=
            mul_nonneg (mul_nonneg hs_pos.le (by linarith)) (sq_nonneg _)
          linarith
        linarith
      have hneg_in : ⟪g, x_star - w⟫ = -⟪g, w - x_star⟫ := by
        rw [← neg_sub w x_star, inner_neg_right]
      have hμ_conv := mul_le_mul_of_nonneg_left hnorm_conv (by positivity : 0 ≤ μ / 2)
      rw [hneg_in] at hsc_comb
      rw [norm_sub_rev x_star (y k)] at hsc_comb
      dsimp only [Φ]
      linarith
    have hind : ∀ k : ℕ, Φ k ≤ (1 - s) ^ k * Φ 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc Φ (k + 1) ≤ (1 - s) * Φ k := hstep k
          _ ≤ (1 - s) * ((1 - s) ^ k * Φ 0) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - s) ^ (k + 1) * Φ 0 := by ring
    have hΦ0 : Φ 0 ≤ ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2 := by
      dsimp only [Φ]; rw [hv0]
      have hsm0 := hsm (x 0) x_star
      rw [hgx0, inner_zero_left] at hsm0
      linarith
    have hnn : 0 ≤ (μ / 2) * ‖v T - x_star‖ ^ 2 := by positivity
    have h1 := hind T
    have h2 := mul_le_mul_of_nonneg_left hΦ0 (pow_nonneg (by linarith : 0 ≤ 1 - s) T)
    have h12 : Φ T ≤ (1 - s) ^ T * ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2 := by
      calc Φ T ≤ (1 - s) ^ T * Φ 0 := h1
        _ ≤ (1 - s) ^ T * (((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2) := h2
        _ = (1 - s) ^ T * ((L + μ) / 2) * ‖x 0 - x_star‖ ^ 2 := by ring
    dsimp only [Φ] at h12
    linarith
  · intro f grad x_star x hmin hconv hx_rec
    have hfejer : ∀ k : ℕ, grad (x k) ≠ 0 →
        ‖x (k + 1) - x_star‖ ^ 2 ≤
        ‖x k - x_star‖ ^ 2 - (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2 := by
      intro k hne
      have hgn : 0 < ‖grad (x k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      let η : ℝ := (f (x k) - f x_star) / ‖grad (x k)‖ ^ 2
      have hη_nn : 0 ≤ η := div_nonneg (sub_nonneg.mpr (hmin (x k))) hgn.le
      have hx1 : x (k + 1) - x_star = (x k - x_star) - η • grad (x k) := by
        rw [(hx_rec k).2 hne]; dsimp only [η]; module
      have hin : f (x k) - f x_star ≤ ⟪grad (x k), x k - x_star⟫ := by
        have hc := hconv k
        have hneg : ⟪grad (x k), x_star - x k⟫ = -⟪grad (x k), x k - x_star⟫ := by
          rw [← neg_sub (x k) x_star, inner_neg_right]
        linarith
      rw [hx1, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη_nn,
        mul_pow, real_inner_comm (grad (x k)) (x k - x_star)]
      have hterm : η ^ 2 * ‖grad (x k)‖ ^ 2 = (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2 := by
        dsimp only [η]; field_simp [hgn.ne']
      have hterm2 : 2 * η * (f (x k) - f x_star) =
          2 * ((f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2) := by
        dsimp only [η]; field_simp [hgn.ne']
      nlinarith [hterm, hterm2, hη_nn, hin]
    have hlip : ∀ (G : ℝ) (T : ℕ), 0 < G → 0 < T → (∀ k : ℕ, ‖grad (x k)‖ ≤ G) →
        ∃ k : ℕ, k < T ∧ f (x k) - f x_star ≤ G * ‖x 0 - x_star‖ / Real.sqrt T := by
      intro G T hG hT hGb
      have hstep_sq : ∀ k : ℕ,
          (f (x k) - f x_star) ^ 2 / G ^ 2 ≤ ‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2 := by
        intro k
        by_cases h0 : grad (x k) = 0
        · have hf0 : f (x k) - f x_star = 0 := by
            have hc := hconv k; rw [h0, inner_zero_left] at hc; linarith [hmin (x k)]
          rw [(hx_rec k).1 h0, hf0]; simp
        · have hfj := hfejer k h0
          have hsq_le : ‖grad (x k)‖ ^ 2 ≤ G ^ 2 := by nlinarith [norm_nonneg (grad (x k)), hGb k]
          have hdiv_le : (f (x k) - f x_star) ^ 2 / G ^ 2 ≤
              (f (x k) - f x_star) ^ 2 / ‖grad (x k)‖ ^ 2 :=
            div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h0)) hsq_le
          linarith
      have htele : ∑ k ∈ Finset.range T, (f (x k) - f x_star) ^ 2 / G ^ 2 ≤
          ‖x 0 - x_star‖ ^ 2 := by
        have hsum_le : ∑ k ∈ Finset.range T, (f (x k) - f x_star) ^ 2 / G ^ 2 ≤
            ∑ k ∈ Finset.range T, (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hstep_sq k
        have hts : ∑ k ∈ Finset.range T, (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) =
            ‖x 0 - x_star‖ ^ 2 - ‖x T - x_star‖ ^ 2 := by
          have hall : ∀ M : ℕ, ∑ k ∈ Finset.range M, (‖x k - x_star‖ ^ 2 - ‖x (k + 1) - x_star‖ ^ 2) =
              ‖x 0 - x_star‖ ^ 2 - ‖x M - x_star‖ ^ 2 := by
            intro M; induction M with
            | zero => simp
            | succ n ih => rw [Finset.sum_range_succ, ih]; ring
          exact hall T
        rw [hts] at hsum_le
        linarith [sq_nonneg ‖x T - x_star‖]
      by_contra hno
      push_neg at hno
      have hterm_gt : ∀ k ∈ Finset.range T,
          ‖x 0 - x_star‖ ^ 2 / (T : ℝ) < (f (x k) - f x_star) ^ 2 / G ^ 2 := by
        intro k hk
        have hgt := hno k (Finset.mem_range.mp hk)
        have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
        have hsq_gt : (G * ‖x 0 - x_star‖ / Real.sqrt T) ^ 2 < (f (x k) - f x_star) ^ 2 := by
          nlinarith [div_nonneg (mul_nonneg hG.le (norm_nonneg (x 0 - x_star)))
            (Real.sqrt_nonneg T)]
        rw [div_pow, Real.sq_sqrt hT_pos.le, mul_pow] at hsq_gt
        have := div_lt_div_of_pos_right hsq_gt (sq_pos_of_pos hG)
        have hsimp : G ^ 2 * ‖x 0 - x_star‖ ^ 2 / (T : ℝ) / G ^ 2 = ‖x 0 - x_star‖ ^ 2 / (T : ℝ) := by
          field_simp [hG.ne', hT_pos.ne']
        rwa [hsimp] at this
      have hsum_gt : ∑ _k ∈ Finset.range T, ‖x 0 - x_star‖ ^ 2 / (T : ℝ) <
          ∑ k ∈ Finset.range T, (f (x k) - f x_star) ^ 2 / G ^ 2 :=
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hT⟩ hterm_gt
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_pos.mpr hT).ne'] at hsum_gt
      linarith
    have hsc_lin : ∀ (μ L : ℝ), 0 < μ → μ ≤ L →
        (∀ k : ℕ, f (x k) + ⟪grad (x k), x_star - x k⟫ + (μ / 2) * ‖x_star - x k‖ ^ 2 ≤ f x_star) →
        (∀ k : ℕ, ‖grad (x k)‖ ^ 2 ≤ 2 * L * (f (x k) - f x_star)) →
        ∀ k : ℕ, ‖x (k + 1) - x_star‖ ^ 2 ≤ (1 - μ / (2 * L)) * ‖x k - x_star‖ ^ 2 := by
      intro μ L hμ hμL hsc_k hsm_k k
      have hL : 0 < L := lt_of_lt_of_le hμ hμL
      by_cases h0 : grad (x k) = 0
      · have hdist0 : ‖x_star - x k‖ ^ 2 = 0 := by
          have := hsc_k k; rw [h0, inner_zero_left] at this
          have hnn : 0 ≤ (μ / 2) * ‖x_star - x k‖ ^ 2 := by positivity
          nlinarith [hmin (x k)]
        rw [(hx_rec k).1 h0, norm_sub_rev (x k) x_star, hdist0]; simp
      · have hgn : 0 < ‖grad (x k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h0)
        let η : ℝ := (f (x k) - f x_star) / ‖grad (x k)‖ ^ 2
        have hη_ge : 1 / (2 * L) ≤ η := by
          dsimp only [η]
          rw [div_le_div_iff₀ (by linarith) hgn]
          linarith [hsm_k k]
        have hx1 : x (k + 1) - x_star = (x k - x_star) - η • grad (x k) := by
          rw [(hx_rec k).2 h0]; dsimp only [η]; module
        have hin : f (x k) - f x_star + (μ / 2) * ‖x k - x_star‖ ^ 2 ≤
            ⟪grad (x k), x k - x_star⟫ := by
          have hc := hsc_k k
          have hneg : ⟪grad (x k), x_star - x k⟫ = -⟪grad (x k), x k - x_star⟫ := by
            rw [← neg_sub (x k) x_star, inner_neg_right]
          rw [norm_sub_rev x_star (x k)] at hc
          linarith
        have hη_nn : 0 ≤ η := le_trans (by positivity) hη_ge
        rw [hx1, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη_nn,
          mul_pow, real_inner_comm (grad (x k)) (x k - x_star)]
        have hterm : η ^ 2 * ‖grad (x k)‖ ^ 2 = η * (f (x k) - f x_star) := by
          dsimp only [η]; field_simp [hgn.ne']
        have hfg_nn : 0 ≤ η * (f (x k) - f x_star) := mul_nonneg hη_nn (sub_nonneg.mpr (hmin (x k)))
        have hdrop : (1 - μ * η) * ‖x k - x_star‖ ^ 2 ≤ (1 - μ / (2 * L)) * ‖x k - x_star‖ ^ 2 := by
          have : μ / (2 * L) ≤ μ * η := by
            have := mul_le_mul_of_nonneg_left hη_ge hμ.le
            rwa [mul_one_div] at this
          nlinarith [sq_nonneg ‖x k - x_star‖]
        nlinarith [hterm, hfg_nn, hη_nn, hin, hdrop]
    exact ⟨hfejer, hlip, hsc_lin⟩

/-! ### 3. Exact Tridiagonal Black-Box Complexity Lower Bounds -/

/-- Nesterov tridiagonal quadratic `Q_k(x) = x₀² + ∑_{j=0}^{k-1} (x_j - x_{j+1})² + x_k²` on `Fin d → ℝ`. -/
def tridiagQ {d : ℕ} (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  (if hk : 0 < d then (x ⟨0, hk⟩) ^ 2 else 0) +
  (∑ j ∈ Finset.range k,
    if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) +
  (if hk : k < d then (x ⟨k, hk⟩) ^ 2 else 0)

/-- Nesterov smooth convex worst-case function `f_k(x) = (L / 8) Q_k(x) - (L / 4) x₀`. -/
noncomputable def nesterovChain {d : ℕ} (L : ℝ) (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  (L / 8) * tridiagQ k x - (L / 4) * (if hk : 0 < d then x ⟨0, hk⟩ else 0)

/-- Explicit gradient of `nesterovChain L k` on `Fin d → ℝ`. -/
noncomputable def nesterovChainGrad {d : ℕ} (L : ℝ) (k : ℕ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i =>
    if i.val ≤ k then
      (L / 4) * (2 * x i -
        (if hi : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) -
        (if hi : i.val + 1 < d ∧ i.val < k then x ⟨i.val + 1, hi.1⟩ else 0) -
        (if i.val = 0 then 1 else 0))
    else 0

/-- Exact global minimizer `x*_k(i) = 1 - (i + 1) / (k + 2)` for `i ≤ k`, else `0`. -/
noncomputable def nesterovChainOpt {d : ℕ} (k : ℕ) : Fin d → ℝ :=
  fun i => if i.val ≤ k then 1 - ((i.val : ℝ) + 1) / ((k : ℝ) + 2) else 0

/-- Strongly convex transparent-boundary Nesterov chain on `Fin d → ℝ`. -/
noncomputable def scNesterovChain {d : ℕ} (μ L q : ℝ) (x : Fin d → ℝ) : ℝ :=
  ((L - μ) / 8) *
    ((if hd : 0 < d then (x ⟨0, hd⟩) ^ 2 else 0) +
     (∑ j ∈ Finset.range (d - 1),
       if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) +
     (if hd : 0 < d then (1 - q) * (x ⟨d - 1, by omega⟩) ^ 2 else 0) -
     2 * (if hd : 0 < d then x ⟨0, hd⟩ else 0)) +
  (μ / 2) * ∑ i : Fin d, (x i) ^ 2

/-- Explicit gradient of `scNesterovChain μ L q`. -/
noncomputable def scNesterovChainGrad {d : ℕ} (μ L q : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i =>
    ((L - μ) / 4) *
      (2 * x i -
       (if hi : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) -
       (if hi : i.val + 1 < d then x ⟨i.val + 1, hi⟩ else 0) -
       (if i.val = d - 1 then q * x i else 0) -
       (if i.val = 0 then 1 else 0)) +
    μ * x i

lemma tridiagQ_bounds {d k : ℕ} (hk : k < d) (v : Fin d → ℝ) :
    0 ≤ tridiagQ k v ∧ tridiagQ k v ≤ 4 * ∑ i : Fin d, (v i) ^ 2 := by
  have hd : 0 < d := by omega
  have hnn : 0 ≤ tridiagQ k v := by
    unfold tridiagQ
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · rw [dif_pos hd]; exact sq_nonneg _
    · exact Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    · rw [dif_pos hk]; exact sq_nonneg _
  have hub_sum : ∑ j ∈ Finset.range k,
      (if hj : j + 1 < d then (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) ^ 2 else 0) ≤
      2 * ∑ j ∈ Finset.range k,
        (if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0) +
      2 * ∑ j ∈ Finset.range k,
        (if hj : j + 1 < d then (v ⟨j + 1, hj⟩) ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj1 : j + 1 < d := by have := Finset.mem_range.mp hj; omega
    have hj0 : j < d := by omega
    rw [dif_pos hj1, dif_pos hj0, dif_pos hj1]
    nlinarith [sq_nonneg (v ⟨j, hj0⟩ + v ⟨j + 1, hj1⟩)]
  have hsum_le1 : ∑ j ∈ Finset.range k, (if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0) ≤
      ∑ i : Fin d, (v i) ^ 2 := by
    calc ∑ j ∈ Finset.range k, (if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0)
        ≤ ∑ j ∈ Finset.range d, (if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le) fun _ _ _ => by
            split_ifs <;> positivity
      _ = ∑ i : Fin d, (v i) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0)]
          refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have hsum_le2 : ∑ j ∈ Finset.range k, (if hj : j + 1 < d then (v ⟨j + 1, hj⟩) ^ 2 else 0) ≤
      ∑ i : Fin d, (v i) ^ 2 := by
    have hshift : ∑ j ∈ Finset.range k, (if hj : j + 1 < d then (v ⟨j + 1, hj⟩) ^ 2 else 0) =
        ∑ m ∈ (Finset.range k).image (· + 1), (if hm : m < d then (v ⟨m, hm⟩) ^ 2 else 0) := by
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hshift]
    calc ∑ m ∈ (Finset.range k).image (· + 1), (if hm : m < d then (v ⟨m, hm⟩) ^ 2 else 0)
        ≤ ∑ m ∈ Finset.range d, (if hm : m < d then (v ⟨m, hm⟩) ^ 2 else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by split_ifs <;> positivity
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
      _ = ∑ i : Fin d, (v i) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range (fun m => if hm : m < d then (v ⟨m, hm⟩) ^ 2 else 0)]
          refine Finset.sum_congr rfl fun i _ => by rw [dif_pos i.isLt]
  have h0_le : (v ⟨0, hd⟩) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
  have hk_le : (v ⟨k, hk⟩) ^ 2 ≤ ∑ i : Fin d, (v i) ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨k, hk⟩ : Fin d))
  have hsum_nn : 0 ≤ ∑ i : Fin d, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h0k_le : (v ⟨0, hd⟩) ^ 2 + (v ⟨k, hk⟩) ^ 2 ≤ 2 * ∑ i : Fin d, (v i) ^ 2 := by linarith
  -- Tighter bound: v₀² + 2 ∑_{j<k} v_j² + 2 ∑_{j<k} v_{j+1}² + v_k² ≤ 4 ∑_{j≤k} v_j²
  have htight : (v ⟨0, hd⟩) ^ 2 +
      2 * ∑ j ∈ Finset.range k, (if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0) +
      2 * ∑ j ∈ Finset.range k, (if hj : j + 1 < d then (v ⟨j + 1, hj⟩) ^ 2 else 0) +
      (v ⟨k, hk⟩) ^ 2 ≤ 4 * ∑ i : Fin d, (v i) ^ 2 := by
    let g : ℕ → ℝ := fun j => if hj : j < d then (v ⟨j, hj⟩) ^ 2 else 0
    have hs1 : ∑ j ∈ Finset.range k, g j + g k = ∑ j ∈ Finset.range (k + 1), g j :=
      (Finset.sum_range_succ g k).symm
    have hs2 : g 0 + ∑ j ∈ Finset.range k, g (j + 1) = ∑ j ∈ Finset.range (k + 1), g j := by
      have := Finset.sum_range_succ' g k; linarith
    have hs_le : ∑ j ∈ Finset.range (k + 1), g j ≤ ∑ i : Fin d, (v i) ^ 2 := by
      calc ∑ j ∈ Finset.range (k + 1), g j
          ≤ ∑ j ∈ Finset.range d, g j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun _ _ _ => by dsimp [g]; split_ifs <;> positivity
        _ = ∑ i : Fin d, (v i) ^ 2 := by
            rw [← Fin.sum_univ_eq_sum_range g]
            refine Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
    have hg0 : g 0 = (v ⟨0, hd⟩) ^ 2 := dif_pos hd
    have hgk : g k = (v ⟨k, hk⟩) ^ 2 := dif_pos hk
    have hg0_nn : 0 ≤ g 0 := by rw [hg0]; exact sq_nonneg _
    have hgk_nn : 0 ≤ g k := by rw [hgk]; exact sq_nonneg _
    rw [← hg0, ← hgk]
    linarith
  refine ⟨hnn, ?_⟩
  unfold tridiagQ
  rw [dif_pos hd, dif_pos hk]
  linarith

lemma tridiagQ_sub_quad {d k : ℕ} (hk : k < d) (x y : Fin d → ℝ) :
    tridiagQ k x - tridiagQ k y =
      tridiagQ k (x - y) +
      2 * ∑ i : Fin d,
        (if i.val ≤ k then
          (2 * y i -
            (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
            (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * (x i - y i)
         else 0) := by
  have hd : 0 < d := by omega
  let v : Fin d → ℝ := x - y
  have hx_eq : ∀ i : Fin d, x i = y i + v i := fun i => by dsimp [v]; ring
  have hdiff_q : tridiagQ k x - tridiagQ k y - tridiagQ k v =
      2 * ((y ⟨0, hd⟩ * v ⟨0, hd⟩) +
           (∑ j ∈ Finset.range k,
             if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) *
               (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) else 0) +
           (y ⟨k, hk⟩ * v ⟨k, hk⟩)) := by
    unfold tridiagQ
    rw [dif_pos hd, dif_pos hd, dif_pos hd, dif_pos hk, dif_pos hk, dif_pos hk]
    have hmid :
        (∑ j ∈ Finset.range k,
          if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) -
        (∑ j ∈ Finset.range k,
          if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) ^ 2 else 0) -
        (∑ j ∈ Finset.range k,
          if hj : j + 1 < d then (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) ^ 2 else 0) =
        2 * ∑ j ∈ Finset.range k,
          if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) *
            (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) else 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [hx_eq ⟨j, by omega⟩, hx_eq ⟨j + 1, hj⟩]; ring
      · ring
    rw [hx_eq ⟨0, hd⟩, hx_eq ⟨k, hk⟩]
    linarith
  have hreidx :
      (y ⟨0, hd⟩ * v ⟨0, hd⟩) +
      (∑ j ∈ Finset.range k,
        if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) *
          (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) else 0) +
      (y ⟨k, hk⟩ * v ⟨k, hk⟩) =
      ∑ i : Fin d,
        if i.val ≤ k then
          (2 * y i -
            (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
            (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * v i
        else 0 := by
    let g : ℕ → ℝ := fun m => if hm : m < d then y ⟨m, hm⟩ else 0
    let w : ℕ → ℝ := fun m => if hm : m < d then v ⟨m, hm⟩ else 0
    have hlhs :
        (y ⟨0, hd⟩ * v ⟨0, hd⟩) +
        (∑ j ∈ Finset.range k,
          if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) *
            (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) else 0) +
        (y ⟨k, hk⟩ * v ⟨k, hk⟩) =
        ∑ m ∈ Finset.range (k + 1),
          (2 * g m - (if 0 < m then g (m - 1) else 0) - (if m < k then g (m + 1) else 0)) * w m := by
      have hmid_eq :
          ∑ j ∈ Finset.range k,
            (if hj : j + 1 < d then (y ⟨j, by omega⟩ - y ⟨j + 1, hj⟩) *
              (v ⟨j, by omega⟩ - v ⟨j + 1, hj⟩) else 0) =
          ∑ j ∈ Finset.range k, (g j - g (j + 1)) * (w j - w (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 : j + 1 < d := by have := Finset.mem_range.mp hj; omega
        have hj0 : j < d := by omega
        rw [dif_pos hj1]; dsimp only [g, w]; rw [dif_pos hj0, dif_pos hj1, dif_pos hj0, dif_pos hj1]
      rw [hmid_eq]
      have hgw0 : y ⟨0, hd⟩ * v ⟨0, hd⟩ = g 0 * w 0 := by dsimp only [g, w]; rw [dif_pos hd, dif_pos hd]
      have hgwk : y ⟨k, hk⟩ * v ⟨k, hk⟩ = g k * w k := by dsimp only [g, w]; rw [dif_pos hk, dif_pos hk]
      rw [hgw0, hgwk]
      have hsum_id : ∀ (a b : ℕ → ℝ) (n : ℕ),
          a 0 * b 0 + ∑ j ∈ Finset.range n, (a j - a (j + 1)) * (b j - b (j + 1)) + a n * b n =
          ∑ m ∈ Finset.range (n + 1),
            (2 * a m - (if 0 < m then a (m - 1) else 0) - (if m < n then a (m + 1) else 0)) * b m := by
        intro a b n
        induction n with
        | zero => simp; ring
        | succ n ih =>
          have hstep : ∑ m ∈ Finset.range (n + 2),
              (2 * a m - (if 0 < m then a (m - 1) else 0) - (if m < n + 1 then a (m + 1) else 0)) * b m =
              (∑ m ∈ Finset.range (n + 1),
                (2 * a m - (if 0 < m then a (m - 1) else 0) - (if m < n then a (m + 1) else 0)) * b m) -
              a (n + 1) * b n +
              (2 * a (n + 1) - a n) * b (n + 1) := by
            rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
            have hrest : ∑ m ∈ Finset.range n,
                (2 * a m - (if 0 < m then a (m - 1) else 0) - (if m < n + 1 then a (m + 1) else 0)) * b m =
                ∑ m ∈ Finset.range n,
                  (2 * a m - (if 0 < m then a (m - 1) else 0) - (if m < n then a (m + 1) else 0)) * b m := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hmn : m < n := Finset.mem_range.mp hm
              rw [if_pos (Nat.lt_succ_of_lt hmn), if_pos hmn]
            rw [hrest]
            simp only [lt_irrefl, ↓reduceIte, Nat.lt_add_one, Nat.succ_pos', Nat.add_sub_cancel]
            ring
          rw [hstep, ← ih, Finset.sum_range_succ]
          ring
      exact hsum_id g w k
    have hrhs :
        ∑ m ∈ Finset.range (k + 1),
          (2 * g m - (if 0 < m then g (m - 1) else 0) - (if m < k then g (m + 1) else 0)) * w m =
        ∑ i : Fin d,
          if i.val ≤ k then
            (2 * y i -
              (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
              (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * v i
          else 0 := by
      let term : ℕ → ℝ := fun m =>
        if hm : m < d ∧ m ≤ k then
          (2 * y ⟨m, hm.1⟩ -
            (if hi : 0 < m then y ⟨m - 1, by omega⟩ else 0) -
            (if hi : m + 1 < d ∧ m < k then y ⟨m + 1, hi.1⟩ else 0)) * v ⟨m, hm.1⟩
        else 0
      calc ∑ m ∈ Finset.range (k + 1),
              (2 * g m - (if 0 < m then g (m - 1) else 0) - (if m < k then g (m + 1) else 0)) * w m
          = ∑ m ∈ Finset.range (k + 1), term m := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
            have hmd : m < d := by omega
            dsimp only [term, g, w]
            rw [dif_pos (show m < d ∧ m ≤ k from ⟨hmd, hmk⟩), dif_pos hmd, dif_pos hmd]
            have hprev : (if 0 < m then (if hm' : m - 1 < d then y ⟨m - 1, hm'⟩ else 0) else 0) =
                (if hi : 0 < m then y ⟨m - 1, by omega⟩ else 0) := by
              by_cases h1 : 0 < m
              · rw [if_pos h1, dif_pos h1, dif_pos (by omega)]
              · rw [if_neg h1, dif_neg h1]
            have hnext : (if m < k then (if hm' : m + 1 < d then y ⟨m + 1, hm'⟩ else 0) else 0) =
                (if hi : m + 1 < d ∧ m < k then y ⟨m + 1, hi.1⟩ else 0) := by
              by_cases h1 : m < k
              · rw [if_pos h1, dif_pos (by omega), dif_pos ⟨by omega, h1⟩]
              · rw [if_neg h1, dif_neg (by intro h; exact h1 h.2)]
            rw [hprev, hnext]
        _ = ∑ m ∈ Finset.range d, term m := by
            refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hnot => ?_
            dsimp only [term]
            rw [dif_neg]
            intro ⟨_, hle⟩; exact hnot (Finset.mem_range.mpr (by omega))
        _ = ∑ i : Fin d, term i.val := (Fin.sum_univ_eq_sum_range term d).symm
        _ = ∑ i : Fin d,
              if i.val ≤ k then
                (2 * y i -
                  (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
                  (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * v i
              else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [term]
            by_cases h1 : i.val ≤ k
            · rw [dif_pos ⟨i.isLt, h1⟩, if_pos h1]
            · rw [dif_neg (by intro h; exact h1 h.2), if_neg h1]
    exact hlhs.trans hrhs
  rw [hreidx] at hdiff_q
  have hv_eq : tridiagQ k v = tridiagQ k (x - y) := rfl
  have hsum_v : (∑ i : Fin d, if i.val ≤ k then
      (2 * y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
        (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * v i else 0) =
      (∑ i : Fin d, if i.val ≤ k then
      (2 * y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
        (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * (x i - y i) else 0) := rfl
  rw [hv_eq, hsum_v] at hdiff_q
  linarith

lemma nesterovChain_exact_taylor {d k : ℕ} {L : ℝ} (hk : k < d) (x y : Fin d → ℝ) :
    nesterovChain L k x =
      nesterovChain L k y +
      dotProduct (nesterovChainGrad L k y) (x - y) +
      (L / 8) * tridiagQ k (x - y) := by
  have hd : 0 < d := by omega
  have hq := tridiagQ_sub_quad hk x y
  have hlin : dotProduct (nesterovChainGrad L k y) (x - y) =
      (L / 4) * (∑ i : Fin d,
        if i.val ≤ k then
          (2 * y i -
            (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
            (if hi : i.val + 1 < d ∧ i.val < k then y ⟨i.val + 1, hi.1⟩ else 0)) * (x i - y i)
        else 0) -
      (L / 4) * (x ⟨0, hd⟩ - y ⟨0, hd⟩) := by
    unfold dotProduct nesterovChainGrad
    rw [Finset.mul_sum]
    have h0_sum : ∑ i : Fin d, (if i.val ≤ k then (if i.val = 0 then (1 : ℝ) else 0) * (x i - y i) else 0) =
        x ⟨0, hd⟩ - y ⟨0, hd⟩ := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro i _ hne
        have : i.val ≠ 0 := fun h => hne (Fin.ext h)
        split_ifs <;> simp
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [← h0_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp <;> ring
  unfold nesterovChain
  rw [dif_pos hd, dif_pos hd, hlin]
  linarith [congrArg (fun r => (L / 8) * r) hq]

lemma nesterovChainOpt_grad_zero {d k : ℕ} {L : ℝ} (hk : k < d) :
    nesterovChainGrad L k (nesterovChainOpt (d := d) k) = 0 := by
  ext i
  unfold nesterovChainGrad nesterovChainOpt
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  by_cases hik : i.val ≤ k
  · rw [if_pos hik]
    have hval :
        2 * (1 - ((i.val : ℝ) + 1) / ((k : ℝ) + 2)) -
        (if hi : 0 < i.val then (if i.val - 1 ≤ k then 1 - (((i.val - 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) else 0) else 0) -
        (if hi : i.val + 1 < d ∧ i.val < k then (if i.val + 1 ≤ k then 1 - (((i.val + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) else 0) else 0) -
        (if i.val = 0 then 1 else 0) = 0 := by
      by_cases hi0 : i.val = 0
      · rw [hi0]; simp only [Nat.cast_zero, lt_irrefl, ↓reduceDIte, ↓reduceIte, zero_add]
        by_cases hk0 : k = 0
        · rw [hk0]; simp; norm_num
        · have hcond : 0 + 1 < d ∧ 0 < k := ⟨by omega, by omega⟩
          rw [dif_pos hcond, if_pos (by omega)]; push_cast; field_simp [hk2.ne']; ring
      · rw [dif_pos (by omega : 0 < i.val), if_pos (by omega), if_neg hi0]
        have hcast : ((i.val - 1 : ℕ) : ℝ) = (i.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        by_cases hilt : i.val < k
        · rw [dif_pos ⟨by omega, hilt⟩, if_pos (by omega), hcast]; push_cast; field_simp [hk2.ne']; ring
        · rw [dif_neg (by intro h; exact hilt h.2), hcast]
          have heq : (i.val : ℝ) = (k : ℝ) := by exact_mod_cast (by omega : i.val = k)
          rw [heq]; field_simp [hk2.ne']; ring
    simp only [Pi.zero_apply]
    change (L / 4) * _ = 0
    convert mul_zero (L / 4) using 2
    simpa [if_pos hik] using hval
  · simp [hik]

lemma nesterovChainOpt_value_and_norm {d k : ℕ} {L : ℝ} (hk : k < d) :
    nesterovChain L k (nesterovChainOpt (d := d) k) =
      -(L / 8) * ((k : ℝ) + 1) / ((k : ℝ) + 2) ∧
    ∑ i : Fin d, (nesterovChainOpt (d := d) k i) ^ 2 ≤ ((k : ℝ) + 1) / 3 := by
  have hd : 0 < d := by omega
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hQ : tridiagQ k (nesterovChainOpt (d := d) k) = ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    unfold tridiagQ nesterovChainOpt
    rw [dif_pos hd, dif_pos hk]
    have hsum : ∑ j ∈ Finset.range k,
        (if hj : j + 1 < d then
          ((if j ≤ k then 1 - ((j : ℝ) + 1) / ((k : ℝ) + 2) else 0) -
           (if j + 1 ≤ k then 1 - (((j + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) else 0)) ^ 2
        else 0) = (k : ℝ) / ((k : ℝ) + 2) ^ 2 := by
      have : ∑ j ∈ Finset.range k,
          (if hj : j + 1 < d then
            ((if j ≤ k then 1 - ((j : ℝ) + 1) / ((k : ℝ) + 2) else 0) -
             (if j + 1 ≤ k then 1 - (((j + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 2) else 0)) ^ 2
          else 0) = ∑ _j ∈ Finset.range k, (1 / ((k : ℝ) + 2)) ^ 2 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [dif_pos (by omega), if_pos hjk.le, if_pos (by omega)]; push_cast; field_simp [hk2.ne']; ring
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hk2.ne']
    rw [hsum, if_pos (Nat.zero_le k), if_pos le_rfl]; push_cast; field_simp [hk2.ne']; ring
  have hval : nesterovChain L k (nesterovChainOpt (d := d) k) =
      -(L / 8) * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
    unfold nesterovChain
    rw [hQ, dif_pos hd]; simp only [nesterovChainOpt, Nat.zero_le, ↓reduceIte, Nat.cast_zero, zero_add]
    field_simp [hk2.ne']; ring
  have hsum_sq : ∀ n : ℕ, 6 * ∑ m ∈ Finset.range n, ((m : ℝ) + 1) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hnorm : ∑ i : Fin d, (nesterovChainOpt (d := d) k i) ^ 2 ≤ ((k : ℝ) + 1) / 3 := by
    let term : ℕ → ℝ := fun m => if m ≤ k then (1 - ((m : ℝ) + 1) / ((k : ℝ) + 2)) ^ 2 else 0
    have heq1 : ∑ i : Fin d, (nesterovChainOpt (d := d) k i) ^ 2 = ∑ m ∈ Finset.range d, term m := by
      rw [← Fin.sum_univ_eq_sum_range term]
      refine Finset.sum_congr rfl fun i _ => by dsimp [nesterovChainOpt, term]; split_ifs <;> simp
    have heq2 : ∑ m ∈ Finset.range d, term m = ∑ m ∈ Finset.range (k + 1),
        (((k : ℝ) + 1 - (m : ℝ)) / ((k : ℝ) + 2)) ^ 2 := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d))]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
        dsimp [term]; rw [if_pos hmk]; field_simp [hk2.ne']; ring
      · intro m _ hnot; dsimp [term]; rw [if_neg (by intro h; exact hnot (Finset.mem_range.mpr (by omega)))]
    have hrev : ∑ m ∈ Finset.range (k + 1), ((k : ℝ) + 1 - (m : ℝ)) ^ 2 =
        ∑ m ∈ Finset.range (k + 1), ((m : ℝ) + 1) ^ 2 := by
      rw [← Finset.sum_range_reflect (fun m => ((m : ℝ) + 1) ^ 2) (k + 1)]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
      have hcast : ((k + 1 - 1 - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
        have : k + 1 - 1 - m = k - m := by omega
        rw [this, Nat.cast_sub hmk]
      rw [hcast]; ring
    have hsq_eq : ∑ i : Fin d, (nesterovChainOpt (d := d) k i) ^ 2 =
        ((k : ℝ) + 1) * (2 * (k : ℝ) + 3) / (6 * ((k : ℝ) + 2)) := by
      rw [heq1, heq2]
      simp_rw [div_pow, ← Finset.sum_div, hrev]
      have hs := hsum_sq (k + 1)
      push_cast at hs
      field_simp [hk2.ne']
      linarith
    rw [hsq_eq, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  exact ⟨hval, hnorm⟩

set_option maxHeartbeats 800000 in
/-- **O46 Theorem 3 (Exact Tridiagonal Black-Box Complexity Lower Bounds)**:
1. **Smooth Convex `Ω(L ‖x₀ - x*‖² / (T + 1)²)` Lower Bound**:
   For ANY `d, k` with `k < d` and `L > 0`:
   - `nesterovChain L k` is convex and `L`-smooth everywhere on `Fin d → ℝ`, with exact minimizer
     `x*_k = nesterovChainOpt k`, value `-(L / 8)(k + 1)/(k + 2)`, and `‖x*_k‖² ≤ (k + 1) / 3`;
   - Exact Krylov support step: `supp(x) ⊆ [0, t) ⇒ supp(∇f_k(x)) ⊆ [0, t]`;
   - For ANY `T : ℕ` with `2 * T < d` and ANY `x` with `∀ i, T ≤ i.val → x i = 0`:
     **`(3 * L / 32) * (∑ i, (x*_{2T} i)²) / ((T : ℝ) + 1)² ≤ f_{2T}(x) - f_{2T}(x*_{2T})`**!
2. **Strongly Convex `q_κ^{2T}` Lower Bound**:
   For ANY `d ≥ 1`, `0 < μ < L`, `κ = L / μ`, `q = (√κ - 1) / (√κ + 1)`:
   - `scNesterovChain μ L q` is `μ`-strongly convex and `L`-smooth everywhere on `Fin d → ℝ`, with
     exact unique global minimizer `x*(i) = q^(i + 1)`;
   - Exact Krylov support step: `supp(x) ⊆ [0, t) ⇒ supp(∇h(x)) ⊆ [0, t]`;
   - For ANY `T < d` and ANY `x` with `∀ i, T ≤ i.val → x i = 0`:
     **`∑ (x i - x* i)² ≥ q^(2T) * ((1 - q^(2(d - T))) / (1 - q^(2d))) * ∑ (x* i)²`**, and
     `h x - h x* ≥ (μ / 2) * ∑ (x i - x* i)²`! -/
theorem nesterov_tridiagonal_lower_bounds :
    (∀ {d k : ℕ} {L : ℝ}, k < d → 0 < L →
      (∀ x y : Fin d → ℝ,
        nesterovChain L k y + dotProduct (nesterovChainGrad L k y) (x - y) ≤ nesterovChain L k x ∧
        nesterovChain L k x ≤ nesterovChain L k y +
          dotProduct (nesterovChainGrad L k y) (x - y) + (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2) ∧
      nesterovChainGrad L k (nesterovChainOpt (d := d) k) = 0 ∧
      nesterovChain L k (nesterovChainOpt (d := d) k) = -(L / 8) * ((k : ℝ) + 1) / ((k : ℝ) + 2) ∧
      ∑ i : Fin d, (nesterovChainOpt (d := d) k i) ^ 2 ≤ ((k : ℝ) + 1) / 3 ∧
      (∀ (t : ℕ) (x : Fin d → ℝ), (∀ i : Fin d, t ≤ i.val → x i = 0) →
        ∀ i : Fin d, t + 1 ≤ i.val → nesterovChainGrad L k x i = 0)) ∧
    (∀ {d T : ℕ} {L : ℝ}, 2 * T < d → 0 < L →
      ∀ x : Fin d → ℝ, (∀ i : Fin d, T ≤ i.val → x i = 0) →
      (3 * L / 32) * (∑ i : Fin d, (nesterovChainOpt (d := d) (2 * T) i) ^ 2) /
        ((T : ℝ) + 1) ^ 2 ≤
      nesterovChain L (2 * T) x - nesterovChain L (2 * T) (nesterovChainOpt (d := d) (2 * T))) ∧
    (∀ {d : ℕ} {μ L : ℝ}, 0 < d → 0 < μ → μ < L →
      let q : ℝ := (Real.sqrt (L / μ) - 1) / (Real.sqrt (L / μ) + 1)
      let x_star : Fin d → ℝ := fun i => q ^ (i.val + 1)
      0 < q ∧ q < 1 ∧
      (∀ x y : Fin d → ℝ,
        scNesterovChain μ L q y + dotProduct (scNesterovChainGrad μ L q y) (x - y) +
          (μ / 2) * ∑ i : Fin d, (x i - y i) ^ 2 ≤ scNesterovChain μ L q x ∧
        scNesterovChain μ L q x ≤
          scNesterovChain μ L q y + dotProduct (scNesterovChainGrad μ L q y) (x - y) +
          (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2) ∧
      scNesterovChainGrad μ L q x_star = 0 ∧
      (∀ (t : ℕ) (x : Fin d → ℝ), (∀ i : Fin d, t ≤ i.val → x i = 0) →
        ∀ i : Fin d, t + 1 ≤ i.val → scNesterovChainGrad μ L q x i = 0) ∧
      (∀ (T : ℕ), T < d → ∀ x : Fin d → ℝ, (∀ i : Fin d, T ≤ i.val → x i = 0) →
        q ^ (2 * T) * ((1 - q ^ (2 * (d - T))) / (1 - q ^ (2 * d))) *
          (∑ i : Fin d, (x_star i) ^ 2) ≤ ∑ i : Fin d, (x i - x_star i) ^ 2 ∧
        (μ / 2) * ∑ i : Fin d, (x i - x_star i) ^ 2 ≤
          scNesterovChain μ L q x - scNesterovChain μ L q x_star)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k L hk hL
    have hsm : ∀ x y : Fin d → ℝ,
        nesterovChain L k y + dotProduct (nesterovChainGrad L k y) (x - y) ≤ nesterovChain L k x ∧
        nesterovChain L k x ≤ nesterovChain L k y +
          dotProduct (nesterovChainGrad L k y) (x - y) + (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2 := by
      intro x y
      have hty := nesterovChain_exact_taylor (L := L) hk x y
      have hb := tridiagQ_bounds hk (x - y)
      have hsub_eq : ∑ i : Fin d, ((x - y) i) ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := rfl
      rw [hsub_eq] at hb
      constructor <;> nlinarith [hty, hb.1, hb.2, hL]
    have ⟨hval, hnorm⟩ := nesterovChainOpt_value_and_norm (d := d) (L := L) hk
    have hkry : ∀ (t : ℕ) (x : Fin d → ℝ), (∀ i : Fin d, t ≤ i.val → x i = 0) →
        ∀ i : Fin d, t + 1 ≤ i.val → nesterovChainGrad L k x i = 0 := by
      intro t x hx i hi
      unfold nesterovChainGrad
      by_cases hik : i.val ≤ k
      · rw [if_pos hik]
        have hxi : x i = 0 := hx i (by omega)
        have hprev : (if hi0 : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) = 0 := by
          by_cases hi0 : 0 < i.val
          · rw [dif_pos hi0]; exact hx ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
          · rw [dif_neg hi0]
        have hnext : (if hi1 : i.val + 1 < d ∧ i.val < k then x ⟨i.val + 1, hi1.1⟩ else 0) = 0 := by
          by_cases hi1 : i.val + 1 < d ∧ i.val < k
          · rw [dif_pos hi1]; exact hx ⟨i.val + 1, hi1.1⟩ (by dsimp only; omega)
          · rw [dif_neg hi1]
        have hi_ne0 : i.val ≠ 0 := by omega
        rw [hxi, hprev, hnext, if_neg hi_ne0]; ring
      · rw [if_neg hik]
    exact ⟨hsm, nesterovChainOpt_grad_zero hk, hval, hnorm, hkry⟩
  · intro d T L h2T hL x hx
    have hd : 0 < d := by omega
    have ⟨hval_2T, hnorm_2T⟩ := nesterovChainOpt_value_and_norm (d := d) (L := L) h2T
    have hfx_ge : -(L / 8) * (T : ℝ) / ((T : ℝ) + 1) ≤ nesterovChain L (2 * T) x := by
      cases T with
      | zero =>
        have hx0 : x ⟨0, hd⟩ = 0 := hx ⟨0, hd⟩ (le_refl 0)
        unfold nesterovChain tridiagQ
        rw [dif_pos hd, dif_pos hd, hx0]; simp
      | succ m =>
        have hTm : m < d := by omega
        have hQ_eq : tridiagQ m x = tridiagQ (2 * (m + 1)) x := by
          have hdef : ∀ r (hr : r < d), tridiagQ r x = (x ⟨0, hd⟩) ^ 2 +
              (∑ j ∈ Finset.range r, if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) +
              (x ⟨r, hr⟩) ^ 2 := fun r hr => by unfold tridiagQ; rw [dif_pos hd, dif_pos hr]
          rw [hdef m hTm, hdef (2 * (m + 1)) h2T]
          have hxm : x ⟨2 * (m + 1), h2T⟩ = 0 := hx ⟨2 * (m + 1), h2T⟩ (by dsimp only; omega)
          rw [hxm, zero_pow two_ne_zero, add_zero]
          have hsub : Finset.range m ⊆ Finset.range (2 * (m + 1)) := Finset.range_mono (by omega)
          have hsum_split : ∑ j ∈ Finset.range (2 * (m + 1)),
              (if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) =
              (∑ j ∈ Finset.range m,
                if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) +
              (x ⟨m, hTm⟩) ^ 2 := by
            have hm1 : m + 1 < 2 * (m + 1) := by omega
            have h1 : ∑ j ∈ Finset.range (2 * (m + 1)),
                (if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) =
                ∑ j ∈ Finset.range (m + 1),
                  (if hj : j + 1 < d then (x ⟨j, by omega⟩ - x ⟨j + 1, hj⟩) ^ 2 else 0) := by
              refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_).symm
              split_ifs with hj
              · have hge : m + 1 ≤ j := by
                  by_contra hlt; exact hnot (Finset.mem_range.mpr (by omega))
                rw [hx ⟨j, by omega⟩ (by dsimp only; omega), hx ⟨j + 1, hj⟩ (by dsimp only; omega)]; ring
              · rfl
            rw [h1, Finset.sum_range_succ, dif_pos (by omega : m + 1 < d),
              hx ⟨m + 1, by omega⟩ (by dsimp only; omega)]; ring
          linarith
        have hf_eq : nesterovChain L (2 * (m + 1)) x = nesterovChain L m x := by
          unfold nesterovChain; rw [hQ_eq]
        have hopt_m : nesterovChain L m (nesterovChainOpt (d := d) m) ≤ nesterovChain L m x := by
          have ht := nesterovChain_exact_taylor (L := L) hTm x (nesterovChainOpt (d := d) m)
          rw [nesterovChainOpt_grad_zero hTm, zero_dotProduct] at ht
          have hb := (tridiagQ_bounds hTm (x - nesterovChainOpt (d := d) m)).1
          nlinarith [ht, hb, hL]
        have hval_m := (nesterovChainOpt_value_and_norm (d := d) (L := L) hTm).1
        rw [hf_eq]
        push_cast at hval_m ⊢
        rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
        linarith
    have hgap : L / (16 * ((T : ℝ) + 1)) ≤
        nesterovChain L (2 * T) x - nesterovChain L (2 * T) (nesterovChainOpt (d := d) (2 * T)) := by
      have hdiff : -(L / 8) * (T : ℝ) / ((T : ℝ) + 1) -
          (-(L / 8) * (((2 * T : ℕ) : ℝ) + 1) / (((2 * T : ℕ) : ℝ) + 2)) =
          L / (16 * ((T : ℝ) + 1)) := by
        push_cast
        have h1 : (T : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h1]; ring
      linarith
    have hnorm_bound : (3 * L / 32) * (∑ i : Fin d, (nesterovChainOpt (d := d) (2 * T) i) ^ 2) /
        ((T : ℝ) + 1) ^ 2 ≤ L / (16 * ((T : ℝ) + 1)) := by
      have hle : ∑ i : Fin d, (nesterovChainOpt (d := d) (2 * T) i) ^ 2 ≤
          2 * ((T : ℝ) + 1) / 3 := by push_cast at hnorm_2T; linarith
      have h1 : (3 * L / 32) * (∑ i : Fin d, (nesterovChainOpt (d := d) (2 * T) i) ^ 2) ≤
          (3 * L / 32) * (2 * ((T : ℝ) + 1) / 3) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ ((T : ℝ) + 1) ^ 2)
      have heq : (3 * L / 32) * (2 * ((T : ℝ) + 1) / 3) / ((T : ℝ) + 1) ^ 2 =
          L / (16 * ((T : ℝ) + 1)) := by
        field_simp [show ((T : ℝ) + 1) ≠ 0 by positivity]; ring
      linarith
    exact le_trans hnorm_bound hgap
  · intro d μ L hd hμ hμL q x_star
    have hκ_gt1 : 1 < L / μ := (one_lt_div hμ).mpr hμL
    have hs_gt1 : 1 < Real.sqrt (L / μ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (L / μ) := Real.sqrt_lt_sqrt (by norm_num) hκ_gt1
    have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
    have hq_lt1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hq_char : q + 1 / q = 2 * (L + μ) / (L - μ) := by
      set s : ℝ := Real.sqrt (L / μ)
      have hsq : s ^ 2 = L / μ := Real.sq_sqrt (div_pos (by linarith) hμ).le
      have hnum : (s - 1) ^ 2 + (s + 1) ^ 2 = 2 * (L / μ + 1) := by linarith [hsq]
      have hden : (s - 1) * (s + 1) = L / μ - 1 := by linarith [hsq]
      have hq_eq : q = (s - 1) / (s + 1) := rfl
      rw [hq_eq, one_div_div]
      rw [div_add_div _ _ (by linarith) (by linarith), ← sq, ← sq, mul_comm (s + 1) (s - 1), hnum, hden]
      field_simp [hμ.ne', show L - μ ≠ 0 by linarith]
    have hq_quad : 2 * q + 4 * μ / (L - μ) * q - q ^ 2 = 1 := by
      have h1 : q * (q + 1 / q) = q ^ 2 + 1 := by field_simp [hq_pos.ne']
      have h2 : q * (2 * (L + μ) / (L - μ)) = 2 * q + 4 * μ / (L - μ) * q := by
        field_simp [show L - μ ≠ 0 by linarith]; ring
      rw [hq_char] at h1; linarith
    have hQsc_taylor : ∀ x y : Fin d → ℝ,
        scNesterovChain μ L q x =
          scNesterovChain μ L q y +
          dotProduct (scNesterovChainGrad μ L q y) (x - y) +
          ((L - μ) / 8) * (tridiagQ (d - 1) (x - y) - q * ((x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2)) +
          (μ / 2) * ∑ i : Fin d, (x i - y i) ^ 2 := by
      intro x y
      have hq_t := tridiagQ_sub_quad (by omega : d - 1 < d) x y
      have hbd_sq : (x ⟨d - 1, by omega⟩) ^ 2 - (y ⟨d - 1, by omega⟩) ^ 2 -
          (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2 =
          2 * y ⟨d - 1, by omega⟩ * (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) := by ring
      have hnorm_sq : (∑ i : Fin d, (x i) ^ 2) - (∑ i : Fin d, (y i) ^ 2) -
          (∑ i : Fin d, (x i - y i) ^ 2) =
          2 * ∑ i : Fin d, y i * (x i - y i) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hdot : dotProduct (scNesterovChainGrad μ L q y) (x - y) =
          ((L - μ) / 4) * (∑ i : Fin d,
            (2 * y i -
              (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
              (if hi : i.val + 1 < d then y ⟨i.val + 1, hi⟩ else 0)) * (x i - y i)) -
          ((L - μ) / 4) * q * y ⟨d - 1, by omega⟩ * (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) -
          ((L - μ) / 4) * (x ⟨0, hd⟩ - y ⟨0, hd⟩) +
          μ * ∑ i : Fin d, y i * (x i - y i) := by
        unfold dotProduct scNesterovChainGrad
        have hsum_d : ∑ i : Fin d,
            (if i.val = d - 1 then q * y i * (x i - y i) else 0) =
            q * y ⟨d - 1, by omega⟩ * (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) := by
          rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]; · simp
          · intro i _ hne; exact if_neg (fun h => hne (Fin.ext h))
          · intro h; exact (h (Finset.mem_univ _)).elim
        have hsum_0 : ∑ i : Fin d,
            (if i.val = 0 then (x i - y i) else 0) = x ⟨0, hd⟩ - y ⟨0, hd⟩ := by
          rw [Finset.sum_eq_single ⟨0, hd⟩]; · simp
          · intro i _ hne; exact if_neg (fun h => hne (Fin.ext h))
          · intro h; exact (h (Finset.mem_univ _)).elim
        calc ∑ i : Fin d,
                (((L - μ) / 4) * (2 * y i -
                  (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
                  (if hi : i.val + 1 < d then y ⟨i.val + 1, hi⟩ else 0) -
                  (if i.val = d - 1 then q * y i else 0) -
                  (if i.val = 0 then 1 else 0)) + μ * y i) * (x i - y i)
            = ((L - μ) / 4) * ∑ i : Fin d,
                (2 * y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
                  (if hi : i.val + 1 < d then y ⟨i.val + 1, hi⟩ else 0)) * (x i - y i) -
              ((L - μ) / 4) * ∑ i : Fin d, (if i.val = d - 1 then q * y i * (x i - y i) else 0) -
              ((L - μ) / 4) * ∑ i : Fin d, (if i.val = 0 then (x i - y i) else 0) +
              μ * ∑ i : Fin d, y i * (x i - y i) := by
                simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
          _ = _ := by rw [hsum_d, hsum_0]; ring
      have hsc_eq : ∀ z : Fin d → ℝ,
          scNesterovChain μ L q z =
            ((L - μ) / 8) * (tridiagQ (d - 1) z - q * (z ⟨d - 1, by omega⟩) ^ 2 - 2 * z ⟨0, hd⟩) +
            (μ / 2) * ∑ i : Fin d, (z i) ^ 2 := by
        intro z; unfold scNesterovChain tridiagQ
        rw [dif_pos hd, dif_pos hd, dif_pos hd, dif_pos (by omega : d - 1 < d)]; ring
      have hq_simp : ∑ i : Fin d,
          (if i.val ≤ d - 1 then
            (2 * y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
              (if hi : i.val + 1 < d ∧ i.val < d - 1 then y ⟨i.val + 1, hi.1⟩ else 0)) * (x i - y i)
           else 0) =
          ∑ i : Fin d,
            (2 * y i - (if hi : 0 < i.val then y ⟨i.val - 1, by omega⟩ else 0) -
              (if hi : i.val + 1 < d then y ⟨i.val + 1, hi⟩ else 0)) * (x i - y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_pos (by omega)]
        congr 1; congr 1
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
      rw [hsc_eq x, hsc_eq y, hdot, ← hq_simp]
      have hq_t' := congrArg (fun r => ((L - μ) / 8) * r) hq_t
      have hnorm' := congrArg (fun r => (μ / 2) * r) hnorm_sq
      have hterm_bd : ((L - μ) / 8) * (q * (x ⟨d - 1, by omega⟩) ^ 2 - q * (y ⟨d - 1, by omega⟩) ^ 2 -
          q * (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2) =
          ((L - μ) / 4) * q * y ⟨d - 1, by omega⟩ * (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) := by ring
      linarith [hq_t', hnorm', hterm_bd]
    have hsc_sm : ∀ x y : Fin d → ℝ,
        scNesterovChain μ L q y + dotProduct (scNesterovChainGrad μ L q y) (x - y) +
          (μ / 2) * ∑ i : Fin d, (x i - y i) ^ 2 ≤ scNesterovChain μ L q x ∧
        scNesterovChain μ L q x ≤
          scNesterovChain μ L q y + dotProduct (scNesterovChainGrad μ L q y) (x - y) +
          (L / 2) * ∑ i : Fin d, (x i - y i) ^ 2 := by
      intro x y
      have ht := hQsc_taylor x y
      have hb := tridiagQ_bounds (by omega : d - 1 < d) (x - y)
      have hQ_nn : 0 ≤ tridiagQ (d - 1) (x - y) -
          q * ((x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2) := by
        have : q * ((x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2) ≤
            (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2 := by nlinarith [sq_nonneg (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩)]
        have hsingle : (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2 ≤ tridiagQ (d - 1) (x - y) := by
          unfold tridiagQ
          rw [dif_pos hd, dif_pos (by omega : d - 1 < d)]
          have h1 : 0 ≤ (x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ ∑ j ∈ Finset.range (d - 1),
              if hj : j + 1 < d then ((x - y) ⟨j, by omega⟩ - (x - y) ⟨j + 1, hj⟩) ^ 2 else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
          change _ ≤ (x ⟨0, hd⟩ - y ⟨0, hd⟩) ^ 2 + _ + (x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2
          linarith
        linarith
      have hQ_ub : tridiagQ (d - 1) (x - y) -
          q * ((x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2) ≤
          4 * ∑ i : Fin d, (x i - y i) ^ 2 := by
        have hnn : 0 ≤ q * ((x ⟨d - 1, by omega⟩ - y ⟨d - 1, by omega⟩) ^ 2) := by positivity
        have hsum_eq : ∑ i : Fin d, ((x - y) i) ^ 2 = ∑ i : Fin d, (x i - y i) ^ 2 := rfl
        linarith [hb.2, hsum_eq]
      constructor <;> nlinarith [ht, hQ_nn, hQ_ub, hμL]
    have hgrad_aux : ∀ (r : ℝ), 2 * r + 4 * μ / (L - μ) * r - r ^ 2 = 1 →
        scNesterovChainGrad μ L r (fun i : Fin d => r ^ (i.val + 1)) = 0 := by
      intro r hr
      ext i
      unfold scNesterovChainGrad
      simp only [Pi.zero_apply]
      have hLmμ : (L - μ) ≠ 0 := by linarith
      have hμ_r : ∀ a : ℝ, μ * a = ((L - μ) / 4) * (4 * μ / (L - μ)) * a := fun a => by
        have h : μ = ((L - μ) / 4) * (4 * μ / (L - μ)) := by field_simp [hLmμ]
        rw [← h]
      by_cases hi0 : i.val = 0
      · by_cases hd1 : d = 1
        · rw [hi0, show d - 1 = 0 by omega, dif_neg (by omega), dif_neg (by omega),
            if_pos rfl, if_pos rfl]
          simp only [zero_add, pow_one, sub_zero]
          rw [hμ_r r]
          have : ((L - μ) / 4) * (2 * r - r * r - 1) + ((L - μ) / 4) * (4 * μ / (L - μ)) * r =
              ((L - μ) / 4) * ((2 * r + 4 * μ / (L - μ) * r - r ^ 2) - 1) := by ring
          rw [this, hr]; ring
        · rw [hi0, dif_neg (by omega), dif_pos (by omega : 0 + 1 < d),
            if_neg (by omega : 0 ≠ d - 1), if_pos rfl]
          simp only [zero_add, pow_one, sub_zero]
          rw [show r ^ (1 + 1) = r ^ 2 by ring, hμ_r r]
          have : ((L - μ) / 4) * (2 * r - r ^ 2 - 1) + ((L - μ) / 4) * (4 * μ / (L - μ)) * r =
              ((L - μ) / 4) * ((2 * r + 4 * μ / (L - μ) * r - r ^ 2) - 1) := by ring
          rw [this, hr]; ring
      · have hpos : 0 < i.val := by omega
        have hp1 : r ^ (i.val + 1) = r * r ^ (i.val - 1 + 1) := by
          rw [show i.val - 1 + 1 = i.val by omega, pow_succ']
        by_cases hid : i.val = d - 1
        · rw [dif_pos hpos, dif_neg (by omega : ¬ i.val + 1 < d), if_pos hid, if_neg hi0]
          rw [hp1, sub_zero, sub_zero, hμ_r (r * r ^ (i.val - 1 + 1))]
          have : ((L - μ) / 4) * (2 * (r * r ^ (i.val - 1 + 1)) - r ^ (i.val - 1 + 1) -
                r * (r * r ^ (i.val - 1 + 1))) +
              ((L - μ) / 4) * (4 * μ / (L - μ)) * (r * r ^ (i.val - 1 + 1)) =
              ((L - μ) / 4) * r ^ (i.val - 1 + 1) * ((2 * r + 4 * μ / (L - μ) * r - r ^ 2) - 1) := by ring
          rw [this, hr]; ring
        · rw [dif_pos hpos, dif_pos (by omega : i.val + 1 < d), if_neg hid, if_neg hi0]
          have hp2 : r ^ (i.val + 1 + 1) = r ^ 2 * r ^ (i.val - 1 + 1) := by
            rw [show i.val - 1 + 1 = i.val by omega]; ring
          rw [hp2, hp1, sub_zero, sub_zero, hμ_r (r * r ^ (i.val - 1 + 1))]
          have : ((L - μ) / 4) * (2 * (r * r ^ (i.val - 1 + 1)) - r ^ (i.val - 1 + 1) -
                r ^ 2 * r ^ (i.val - 1 + 1)) +
              ((L - μ) / 4) * (4 * μ / (L - μ)) * (r * r ^ (i.val - 1 + 1)) =
              ((L - μ) / 4) * r ^ (i.val - 1 + 1) * ((2 * r + 4 * μ / (L - μ) * r - r ^ 2) - 1) := by ring
          rw [this, hr]; ring
    have hgrad0 : scNesterovChainGrad μ L q x_star = 0 := hgrad_aux q hq_quad
    have hkry : ∀ (t : ℕ) (x : Fin d → ℝ), (∀ i : Fin d, t ≤ i.val → x i = 0) →
        ∀ i : Fin d, t + 1 ≤ i.val → scNesterovChainGrad μ L q x i = 0 := by
      intro t x hx i hi
      unfold scNesterovChainGrad
      have hxi : x i = 0 := hx i (by omega)
      have hprev : (if hi0 : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0) = 0 := by
        by_cases hi0 : 0 < i.val
        · rw [dif_pos hi0]; exact hx ⟨i.val - 1, by omega⟩ (by dsimp only; omega)
        · rw [dif_neg hi0]
      have hnext : (if hi1 : i.val + 1 < d then x ⟨i.val + 1, hi1⟩ else 0) = 0 := by
        by_cases hi1 : i.val + 1 < d
        · rw [dif_pos hi1]; exact hx ⟨i.val + 1, hi1⟩ (by dsimp only; omega)
        · rw [dif_neg hi1]
      rw [hxi, hprev, hnext, if_neg (by omega : i.val ≠ 0)]; split_ifs <;> ring
    have htail_aux : ∀ (r : ℝ) (T : ℕ), 0 < r → r < 1 → T < d →
        ∀ x : Fin d → ℝ, (∀ i : Fin d, T ≤ i.val → x i = 0) →
        r ^ (2 * T) * ((1 - r ^ (2 * (d - T))) / (1 - r ^ (2 * d))) *
          (∑ i : Fin d, (r ^ (i.val + 1)) ^ 2) ≤ ∑ i : Fin d, (x i - r ^ (i.val + 1)) ^ 2 := by
      intro r T hr0 hr1 hT x hx
      have hgeom : ∀ m : ℕ, (1 - r ^ 2) * ∑ j ∈ Finset.range m, r ^ (2 * (j + 1)) =
          r ^ 2 * (1 - r ^ (2 * m)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
      have h1mr2d : 0 < 1 - r ^ (2 * d) := by
        have : r ^ (2 * d) < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
        linarith
      have htot : ∑ i : Fin d, (r ^ (i.val + 1)) ^ 2 = r ^ 2 * (1 - r ^ (2 * d)) / (1 - r ^ 2) := by
        have heq : ∑ i : Fin d, (r ^ (i.val + 1)) ^ 2 = ∑ j ∈ Finset.range d, r ^ (2 * (j + 1)) := by
          rw [← Fin.sum_univ_eq_sum_range (fun j => r ^ (2 * (j + 1)))]
          refine Finset.sum_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
        rw [heq, eq_div_iff h1mr2.ne', mul_comm, hgeom d]
      have hsum_tail : ∑ i : Fin d, (if T ≤ i.val then r ^ (2 * (i.val + 1)) else 0) ≤
          ∑ i : Fin d, (x i - r ^ (i.val + 1)) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : T ≤ i.val
        · rw [if_pos hi, hx i hi, zero_sub, neg_sq, ← pow_mul, mul_comm]
        · rw [if_neg hi]; exact sq_nonneg _
      have htail_eq : ∑ i : Fin d, (if T ≤ i.val then r ^ (2 * (i.val + 1)) else 0) =
          r ^ (2 * T) * (r ^ 2 * (1 - r ^ (2 * (d - T))) / (1 - r ^ 2)) := by
        have hsplit : ∑ i : Fin d, (r ^ (i.val + 1)) ^ 2 =
            (∑ i : Fin d, if i.val < T then r ^ (2 * (i.val + 1)) else 0) +
            (∑ i : Fin d, if T ≤ i.val then r ^ (2 * (i.val + 1)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            by_cases hi : i.val < T
            · rw [if_pos hi, if_neg (by omega), add_zero, ← pow_mul, mul_comm]
            · rw [if_neg hi, if_pos (by omega), zero_add, ← pow_mul, mul_comm]
        have hhead : ∑ i : Fin d, (if i.val < T then r ^ (2 * (i.val + 1)) else 0) =
            r ^ 2 * (1 - r ^ (2 * T)) / (1 - r ^ 2) := by
          have heq : ∑ i : Fin d, (if i.val < T then r ^ (2 * (i.val + 1)) else 0) =
              ∑ j ∈ Finset.range T, r ^ (2 * (j + 1)) := by
            rw [Fin.sum_univ_eq_sum_range (fun j => if j < T then r ^ (2 * (j + 1)) else 0) d]
            rw [← Finset.sum_subset (Finset.range_mono hT.le)]
            · refine Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
            · intro j _ hnot; exact if_neg (by intro h; exact hnot (Finset.mem_range.mpr h))
          rw [heq, eq_div_iff h1mr2.ne', mul_comm, hgeom T]
        have hpow : r ^ (2 * T) * r ^ (2 * (d - T)) = r ^ (2 * d) := by
          rw [← pow_add]; congr 1; omega
        have hdiff_id : r ^ 2 * (1 - r ^ (2 * d)) / (1 - r ^ 2) -
            r ^ 2 * (1 - r ^ (2 * T)) / (1 - r ^ 2) =
            r ^ (2 * T) * (r ^ 2 * (1 - r ^ (2 * (d - T))) / (1 - r ^ 2)) := by
          field_simp [h1mr2.ne']; rw [← hpow]; ring
        linarith [htot, hsplit, hhead, hdiff_id]
      have hrat_eq : r ^ (2 * T) * ((1 - r ^ (2 * (d - T))) / (1 - r ^ (2 * d))) *
          (∑ i : Fin d, (r ^ (i.val + 1)) ^ 2) =
          r ^ (2 * T) * (r ^ 2 * (1 - r ^ (2 * (d - T))) / (1 - r ^ 2)) := by
        rw [htot]; field_simp [h1mr2.ne', h1mr2d.ne']
      linarith
    have htail : ∀ (T : ℕ), T < d → ∀ x : Fin d → ℝ, (∀ i : Fin d, T ≤ i.val → x i = 0) →
        q ^ (2 * T) * ((1 - q ^ (2 * (d - T))) / (1 - q ^ (2 * d))) *
          (∑ i : Fin d, (x_star i) ^ 2) ≤ ∑ i : Fin d, (x i - x_star i) ^ 2 ∧
        (μ / 2) * ∑ i : Fin d, (x i - x_star i) ^ 2 ≤
          scNesterovChain μ L q x - scNesterovChain μ L q x_star := by
      intro T hT x hx
      refine ⟨htail_aux q T hq_pos hq_lt1 hT x hx, ?_⟩
      have h1 := (hsc_sm x x_star).1
      rw [hgrad0, zero_dotProduct] at h1
      linarith
    exact ⟨hq_pos, hq_lt1, hsc_sm, hgrad0, hkry, htail⟩

/-! ### 4. Concrete Quantitative Witnesses -/

/-- **O46 Concrete Quantitative Witnesses**:
1. Beck–Teboulle `t₁ = (1 + √5) / 2`, exact `t₁² - t₁ = 1 = t₀²`, and `t₁ ≥ 3 / 2`;
2. Smooth convex `L = 4, T = 3`: `2 L / (T + 1)² = 1/2` (and FISTA `2 L / (T + 2)² = 8/25 ≤ 1/2`)
   vs. lower-bound coefficient `3 L / (32 (T + 1)²) = 3 / 128`;
3. `κ = 100` (`L = 100, μ = 1`): SC-AGD factor `9/10` vs. GD `99/100` and lower-bound `q = 9/11`;
4. `d = 3, k = 2, L = 8`: exact `f₂(x*₂) = -3/4`, `‖x*₂‖² = 7/8 ≤ 1`, and for any `x` with
   `x₁ = x₂ = 0` (`T = 1`), `f₂(x) - f₂(x*₂) ≥ 1/4 ≥ 3/16`! -/
theorem nesterov_fista_lower_o46_witness :
    (beckTeboulleT 1 = (1 + Real.sqrt 5) / 2 ∧
      (beckTeboulleT 1) ^ 2 - beckTeboulleT 1 = 1 ∧
      (3 / 2 : ℝ) ≤ beckTeboulleT 1) ∧
    (2 * (4 : ℝ) / ((3 : ℝ) + 1) ^ 2 = 1 / 2 ∧
      2 * (4 : ℝ) / ((3 : ℝ) + 2) ^ 2 = 8 / 25 ∧
      3 * (4 : ℝ) / (32 * ((3 : ℝ) + 1) ^ 2) = 3 / 128) ∧
    (1 - Real.sqrt ((1 : ℝ) / 100) = 9 / 10 ∧
      1 - (1 : ℝ) / 100 = 99 / 100 ∧
      (Real.sqrt ((100 : ℝ) / 1) - 1) / (Real.sqrt ((100 : ℝ) / 1) + 1) = 9 / 11) ∧
    (nesterovChain (d := 3) 8 2 (nesterovChainOpt (d := 3) 2) = -3 / 4 ∧
      ∑ i : Fin 3, (nesterovChainOpt (d := 3) 2 i) ^ 2 = 7 / 8 ∧
      ∀ x : Fin 3 → ℝ, (∀ i : Fin 3, 1 ≤ i.val → x i = 0) →
        (1 / 4 : ℝ) ≤ nesterovChain (d := 3) 8 2 x -
          nesterovChain (d := 3) 8 2 (nesterovChainOpt (d := 3) 2)) := by
  have hbt := beckTeboulleT_spec
  have hsq100 : Real.sqrt (100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq1_100 : Real.sqrt ((1 : ℝ) / 100) = 1 / 10 := by
    rw [show ((1 : ℝ) / 100) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hopt := nesterovChainOpt_value_and_norm (d := 3) (k := 2) (L := 8) (by decide)
  refine ⟨⟨by simp [beckTeboulleT]; norm_num, by rw [hbt.2.2.2 0, hbt.1]; norm_num,
      by have h := hbt.2.1 1; norm_num at h; exact h⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by rw [hsq1_100]; norm_num, by norm_num, by rw [div_one, hsq100]; norm_num⟩,
    ⟨by linarith [hopt.1], ?_, ?_⟩⟩
  · simp [Fin.sum_univ_three, nesterovChainOpt]; norm_num
  · intro x hx
    have hx1 : x 1 = 0 := hx 1 (by decide)
    have hx2 : x 2 = 0 := hx 2 (by decide)
    have hfx : nesterovChain (d := 3) 8 2 x = 2 * (x 0) ^ 2 - 2 * x 0 := by
      unfold nesterovChain tridiagQ
      simp [Finset.sum_range_succ, hx1, hx2]; ring
    rw [hfx, show nesterovChain (d := 3) 8 2 (nesterovChainOpt (d := 3) 2) = -3 / 4 by linarith [hopt.1]]
    nlinarith [sq_nonneg (x 0 - 1 / 2)]

end TheoryLab.NNSubRiemannian
