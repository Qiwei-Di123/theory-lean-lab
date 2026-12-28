import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# O48 (`O-13` | NEW Level-2 Frontier: Constrained Optimization, KKT, Self-Concordant Barriers & Frank–Wolfe)

Opens brand-new Level-2 frontier **`O-13`** (constrained optimization geometry, exact penalty
phase transitions, Nesterov–Nemirovski self-concordant interior-point methods, and projection-free
Frank–Wolfe conditional gradient — **222nd Lean file**):

1. **KKT Saddle-Point Equivalence & Exact `ℓ₁` vs. Quadratic `ℓ₂` Penalty Dichotomy
   (`kkt_saddle_and_penalty_dichotomy`)**:
   - Exact zero-convexity KKT saddle-point equivalence (`IsKKTSaddle f g x* λ* ↔ primal/dual
     feasibility + min-max Lagrangian saddle`), global constrained optimality, and strong duality.
   - First-order convex KKT sufficiency in ANY real inner product space `E`.
   - **Exact `ℓ₁` Penalty Theorem (Han–Mangasarian)**:
     - For ALL `ρ ≥ max_i λ_i*`, `x*` globally minimizes `f(x) + ρ ∑_i max(0, g_i(x))` over ALL `x`.
     - For ALL strict `ρ > max_i λ_i*`, **every** global minimizer is strictly feasible and solves
       the original constrained problem!
   - **Universal Quadratic `ℓ₂` Penalty Inexactness & `O(1/ρ)` Rate**:
     - For ANY finite `ρ > 0` and ANY `m` constraints, if `x*` is a KKT point with a feasible-side
       descent direction `D_v f(x*) < 0` (e.g. `∇f(x*) ≠ 0`), then `x*` can **NEVER** minimize
       `Q_ρ(x) = f(x) + (ρ/2) ∑_i max(0, g_i(x))²`!
     - Universal `O(1/ρ)` feasibility violation bound `∑_i max(0, g_i(x_ρ))² ≤ 4 (∑_i λ_i*²) / ρ²`.
     - Exact 1D separation: `f(x) = -a x, g(x) = x` (`ρ < a` unbounded for `ℓ₁` vs. exact violation
       `a / (μ + ρ) > 0` for `ℓ₂` on `f(x) = (μ/2) x² - a x`).

2. **Nesterov–Nemirovski Self-Concordant Barriers, Dikin Ellipsoid, Central Path & Newton Transition
   (`self_concordant_barriers_and_newton`)**:
   - Exact 1D self-concordance `|f'''(x)| ≤ 2 f''(x) √(f''(x))` (equiv. `2 f''(x)^{3/2}`):
     log-barrier `-log x` exact equality, affine invariance, sum closure, and polyhedral barrier
     `Φ(x) = -∑_i log(b_i - ⟪a_i, x⟫)` ray self-concordance in ANY real inner product space `E`.
   - Exact **Dikin ellipsoid** `‖y - x‖_x < 1 ⇒ ∀ i, b_i - ⟪a_i, y⟫ > 0`.
   - Exact **Hessian sandwich** `f''(0) / (1 + r)² ≤ f''(t) ≤ f''(0) / (1 - r)²` (`r = |t| √(f''(0)) < 1`).
   - Exact **damped-Newton decrease** `f(x - (1/(1+λ)) f'(x)/f''(x)) ≤ f(x) - ω(λ)` with
     `ω(λ) = λ - log(1 + λ) ≥ λ² / (2 (1 + λ))`!
   - Exact **full-Newton quadratic phase transition** for `λ < 1`:
     `λ(x⁺) ≤ λ² (1 + λ) / (1 - λ) ≤ (λ / (1 - λ))²`, strictly contracting for `λ < (3 - √5) / 2`!
   - Exact **central-path duality gap** `0 ≤ f(x_μ) - f(x) ≤ m μ` & monotonicity in `μ`!

3. **Frank–Wolfe (Conditional Gradient) `O(1/T)` Rate, Sparsity & Jaggi Universal `Ω(1/T)` Lower Bound
   (`frank_wolfe_rate_sparsity_and_lower_bound`)**:
   - In ANY real inner product space `E`, observable duality-gap certificate
     `f(x) - f(x*) ≤ ⟪∇f(x), x - s⟫`.
   - Exact open-loop `γ_t = 2 / (t + 2)` convergence `f(x_T) - f(x*) ≤ 2 L D² / (T + 2)` (`T ≥ 1`).
   - Exact vertex-support sparsity `|supp_T| ≤ T + 1` with explicit convex-combination weights.
   - **Jaggi (2013) universal `Ω(1/T)` lower bound** on the `d`-simplex for `f(x) = ½ ∑ (x_i - 1/d)²`:
     ANY `k`-sparse point on `Δ_d` (`1 ≤ k ≤ d`) satisfies `f(x) ≥ (d - k) / (2 d k)`, hence ANY
     `T`-step vertex-started trajectory with `d ≥ 2 (T + 1)` obeys `f(x_T) ≥ 1 / (4 (T + 1))`
     (matching `2 L D² / (T + 2) = 4 / (T + 2)` within a constant factor `16` for ALL step sizes!).

4. **Concrete Witnesses (`kkt_sc_fw_o48_witness`)**:
   - `f(x) = -2x, g(x) = x`: `ℓ₁` exact at `ρ = 3`, unbounded at `ρ = 1`, `ℓ₂` infeasible `2/ρ > 0` ∀ `ρ > 0`.
   - `-log x` exact equality at `x = 1/2` (`|f'''| = 16 = 2 · 4^{3/2}`), exact damped Newton drop
     `ω(1) = 1 - log 2` on `-log x + 2 x` at `x = 1`, and strict quadratic contraction at `λ = 1/4`.
   - Simplex `d = 8, T = 3`: `1/16 ≤ f(x_3) - f*` vs. upper bound `4/5`.
-/

open scoped BigOperators
open Filter Topology

namespace TheoryLab.NNSubRiemannian.O48

/-! ### 1. KKT Saddle-Point Equivalence & Exact `ℓ₁` vs. Quadratic `ℓ₂` Penalty Dichotomy -/

/-- Lagrangian `L(x, λ) = f(x) + ∑_i λ_i g_i(x)`. -/
def lagrangian {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ)
    (x : X) (lam : Fin m → ℝ) : ℝ :=
  f x + ∑ i : Fin m, lam i * g i x

/-- Global KKT saddle-point condition for `min f(x)` s.t. `g_i(x) ≤ 0`. -/
def IsKKTSaddle {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ)
    (xStar : X) (lamStar : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, g i xStar ≤ 0) ∧
  (∀ i : Fin m, 0 ≤ lamStar i) ∧
  (∀ i : Fin m, lamStar i * g i xStar = 0) ∧
  (∀ x : X, lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar)

/-- Exact `ℓ₁` penalty `P_ρ(x) = f(x) + ρ ∑_i max(0, g_i(x))`. -/
def exactL1Penalty {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ)
    (rho : ℝ) (x : X) : ℝ :=
  f x + rho * ∑ i : Fin m, max 0 (g i x)

/-- Quadratic `ℓ₂` penalty `Q_ρ(x) = f(x) + (ρ / 2) ∑_i (max(0, g_i(x)))²`. -/
noncomputable def quadL2Penalty {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ)
    (rho : ℝ) (x : X) : ℝ :=
  f x + (rho / 2) * ∑ i : Fin m, (max 0 (g i x)) ^ 2

/-- For `h(0) ≤ 0` and `HasDerivAt h d 0`, `(max 0 (h t))²` has zero derivative at `t = 0`. -/
lemma hasDerivAt_max_zero_sq_of_nonpos {h : ℝ → ℝ} {d : ℝ}
    (hh : HasDerivAt h d 0) (h0 : h 0 ≤ 0) :
    HasDerivAt (fun t : ℝ => (max 0 (h t)) ^ 2) 0 0 := by
  by_cases hlt : h 0 < 0
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (max 0 (h t)) ^ 2 = 0 := by
      have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), h t < 0 :=
        hh.continuousAt.eventually (Iio_mem_nhds hlt)
      filter_upwards [hneg] with t ht
      rw [max_eq_left (le_of_lt ht)]
      ring
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  · have heq0 : h 0 = 0 := le_antisymm h0 (not_lt.mp hlt)
    have hsq : HasDerivAt (fun t : ℝ => (h t) ^ 2) 0 0 := by
      have := hh.pow 2
      simpa [heq0] using this
    rw [hasDerivAt_iff_tendsto_slope_zero] at hsq ⊢
    refine squeeze_zero_norm (fun t => ?_) (by simpa using hsq.norm)
    simp only [zero_add, heq0, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (max 0 (h t))), abs_of_nonneg (sq_nonneg (h t))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (abs_nonneg t))
    have h1 : 0 ≤ max 0 (h t) := le_max_left 0 (h t)
    have h2 : max 0 (h t) ≤ |h t| := max_le (abs_nonneg _) (le_abs_self _)
    nlinarith [sq_abs (h t)]

/-- First-order convex KKT sufficiency in any real inner product space `E`. -/
lemma kkt_saddle_of_convex_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (f : E → ℝ) (g : Fin m → E → ℝ)
    (gradF : E → E) (gradG : Fin m → E → E)
    (xStar : E) (lamStar : Fin m → ℝ)
    (hf_conv : ∀ x, f xStar + inner ℝ (gradF xStar) (x - xStar) ≤ f x)
    (hg_conv : ∀ i x, g i xStar + inner ℝ (gradG i xStar) (x - xStar) ≤ g i x)
    (hfeas : ∀ i, g i xStar ≤ 0)
    (hdual : ∀ i, 0 ≤ lamStar i)
    (hcomp : ∀ i, lamStar i * g i xStar = 0)
    (hstat : gradF xStar + ∑ i : Fin m, lamStar i • gradG i xStar = 0) :
    IsKKTSaddle f g xStar lamStar := by
  refine ⟨hfeas, hdual, hcomp, fun x => ?_⟩
  unfold lagrangian
  have hsum : ∑ i : Fin m, lamStar i * (g i xStar + inner ℝ (gradG i xStar) (x - xStar)) ≤
      ∑ i : Fin m, lamStar i * g i x :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_conv i x) (hdual i)
  have hinner : inner ℝ (gradF xStar) (x - xStar) +
      ∑ i : Fin m, lamStar i * inner ℝ (gradG i xStar) (x - xStar) = 0 := by
    have h0 : inner ℝ (gradF xStar + ∑ i : Fin m, lamStar i • gradG i xStar) (x - xStar) = 0 := by
      rw [hstat, inner_zero_left]
    rw [inner_add_left, sum_inner] at h0
    simpa [real_inner_smul_left] using h0
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  linarith [hf_conv x]

/-- **Theorem 1 (`kkt_saddle_and_penalty_dichotomy`)**:
1. Exact zero-convexity KKT saddle-point equivalence and global primal optimality.
2. Exact `ℓ₁` penalty theorem: `ρ ≥ max λ*` makes `x*` a global minimizer; strict `ρ > max λ*`
   forces every global minimizer to be feasible and optimal for the constrained problem.
3. Universal quadratic `ℓ₂` penalty non-exactness (for any `ρ`, any `x*` with a directional
   descent `D_v f(x*) < 0` cannot minimize `Q_ρ`) + universal `O(1/ρ)` violation bound
   `∑ max(0, g_i(x_ρ))² ≤ 4 (∑ λ_i*²) / ρ²`.
4. Exact 1D `ℓ₁` threshold failure (`ρ < a` unbounded below) vs. `ℓ₂` exact violation `a / (μ + ρ) > 0`. -/
theorem kkt_saddle_and_penalty_dichotomy :
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar ↔
        (∀ i, g i xStar ≤ 0) ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ x lam, (∀ i, 0 ≤ lam i) →
          lagrangian f g xStar lam ≤ lagrangian f g xStar lamStar ∧
          lagrangian f g xStar lamStar ≤ lagrangian f g x lamStar)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x) ∧
      (∀ x lam, (∀ i, g i x ≤ 0) → (∀ i, 0 ≤ lam i) →
        lagrangian f g xStar lam ≤ f xStar ∧ f xStar ≤ f x)) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar : X) (lamStar : Fin m → ℝ)
      (rho : ℝ),
      IsKKTSaddle f g xStar lamStar →
      (∀ i, lamStar i ≤ rho) →
      (∀ x, exactL1Penalty f g rho xStar ≤ exactL1Penalty f g rho x) ∧
      ((∀ i, lamStar i < rho) →
        ∀ x, (∀ y, exactL1Penalty f g rho x ≤ exactL1Penalty f g rho y) →
          (∀ i, g i x ≤ 0) ∧ f x = f xStar)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (g : Fin m → E → ℝ) (xStar v : E) (df : ℝ) (dg : Fin m → ℝ),
      (∀ i, g i xStar ≤ 0) →
      HasDerivAt (fun t : ℝ => f (xStar + t • v)) df 0 →
      (∀ i, HasDerivAt (fun t : ℝ => g i (xStar + t • v)) (dg i) 0) →
      df < 0 →
      ∀ rho : ℝ, ¬ ∀ x : E, quadL2Penalty f g rho xStar ≤ quadL2Penalty f g rho x) ∧
    (∀ {X : Type*} {m : ℕ} (f : X → ℝ) (g : Fin m → X → ℝ) (xStar xRho : X)
      (lamStar : Fin m → ℝ) (rho : ℝ),
      0 < rho →
      IsKKTSaddle f g xStar lamStar →
      quadL2Penalty f g rho xRho ≤ quadL2Penalty f g rho xStar →
      ∑ i : Fin m, (max 0 (g i xRho)) ^ 2 ≤ 4 * (∑ i : Fin m, (lamStar i) ^ 2) / rho ^ 2) ∧
    (∀ a μ rho : ℝ, 0 < a → 0 ≤ μ → 0 < rho →
      (∀ r : ℝ, r < a → ∀ M : ℝ, ∃ x : ℝ, 0 ≤ x ∧
        exactL1Penalty (fun t => -a * t) (fun _ : Fin 1 => fun t => t) r x < M) ∧
      (let xRho := a / (μ + rho)
       0 < xRho ∧
       (∀ x : ℝ,
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho xRho ≤
         quadL2Penalty (fun t => (μ / 2) * t ^ 2 - a * t) (fun _ : Fin 1 => fun t => t) rho x))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. Zero-convexity KKT saddle-point equivalence
  · intro X m f g xStar lamStar
    constructor
    · rintro ⟨hfeas, hdual, hcomp, hmin⟩
      refine ⟨hfeas, hdual, fun x lam hlam => ⟨?_, hmin x⟩⟩
      unfold lagrangian
      have h1 : ∑ i : Fin m, lam i * g i xStar ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i)
      have h2 : ∑ i : Fin m, lamStar i * g i xStar = 0 :=
        Finset.sum_eq_zero fun i _ => hcomp i
      linarith
    · rintro ⟨hfeas, hdual, hsad⟩
      refine ⟨hfeas, hdual, ?_, fun x => (hsad x lamStar hdual).2⟩
      have h0 : lagrangian f g xStar (fun _ => 0) ≤ lagrangian f g xStar lamStar :=
        (hsad xStar (fun _ => 0) (fun _ => le_refl 0)).1
      unfold lagrangian at h0
      simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
      have hsum_nonpos : ∑ i : Fin m, lamStar i * g i xStar ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hdual i) (hfeas i)
      have hsum_zero : ∑ i : Fin m, lamStar i * g i xStar = 0 := le_antisymm hsum_nonpos (by linarith)
      intro i
      have hnonpos : ∀ j ∈ (Finset.univ : Finset (Fin m)), lamStar j * g j xStar ≤ 0 :=
        fun j _ => mul_nonpos_of_nonneg_of_nonpos (hdual j) (hfeas j)
      exact (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hsum_zero i (Finset.mem_univ i)
  -- 2. Global primal optimality & strong duality
  · intro X m f g xStar lamStar ⟨hfeas, hdual, hcomp, hmin⟩
    have hcomp_sum : ∑ i : Fin m, lamStar i * g i xStar = 0 :=
      Finset.sum_eq_zero fun i _ => hcomp i
    have hopt : ∀ x, (∀ i, g i x ≤ 0) → f xStar ≤ f x := by
      intro x hx
      have h := hmin x
      unfold lagrangian at h
      have hsum : ∑ i : Fin m, lamStar i * g i x ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hdual i) (hx i)
      linarith
    refine ⟨hopt, fun x lam hx hlam => ⟨?_, hopt x hx⟩⟩
    unfold lagrangian
    have hsum : ∑ i : Fin m, lam i * g i xStar ≤ 0 :=
      Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hlam i) (hfeas i)
    linarith
  -- 3. Exact ℓ₁ penalty (Han–Mangasarian)
  · intro X m f g xStar lamStar rho ⟨hfeas, hdual, hcomp, hmin⟩ hrho
    have hcomp_sum : ∑ i : Fin m, lamStar i * g i xStar = 0 :=
      Finset.sum_eq_zero fun i _ => hcomp i
    have hPxStar : exactL1Penalty f g rho xStar = f xStar := by
      unfold exactL1Penalty
      simp [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => max_eq_left (hfeas i)]
    have hglob : ∀ x, exactL1Penalty f g rho xStar ≤ exactL1Penalty f g rho x := by
      intro x
      rw [hPxStar]
      unfold exactL1Penalty
      have hm := hmin x
      unfold lagrangian at hm
      have h1 : ∑ i : Fin m, lamStar i * g i x ≤ ∑ i : Fin m, lamStar i * max 0 (g i x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right 0 (g i x)) (hdual i)
      have h2 : ∑ i : Fin m, lamStar i * max 0 (g i x) ≤ rho * ∑ i : Fin m, max 0 (g i x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrho i) (le_max_left 0 _)
      linarith
    refine ⟨hglob, fun hstrict x hxmin => ?_⟩
    have hle : exactL1Penalty f g rho x ≤ exactL1Penalty f g rho xStar := hxmin xStar
    have hfeas_x : ∀ i, g i x ≤ 0 := by
      by_contra hnot
      push_neg at hnot
      obtain ⟨i₀, hi₀⟩ := hnot
      have hm := hmin x
      unfold lagrangian at hm
      have h1 : ∑ i : Fin m, lamStar i * g i x ≤ ∑ i : Fin m, lamStar i * max 0 (g i x) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right 0 (g i x)) (hdual i)
      have h2 : ∑ i : Fin m, lamStar i * max 0 (g i x) < ∑ i : Fin m, rho * max 0 (g i x) :=
        Finset.sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_right (le_of_lt (hstrict i)) (le_max_left 0 _))
          ⟨i₀, Finset.mem_univ i₀,
            mul_lt_mul_of_pos_right (hstrict i₀) (lt_of_lt_of_le hi₀ (le_max_right 0 _))⟩
      rw [← Finset.mul_sum] at h2
      rw [hPxStar] at hle
      unfold exactL1Penalty at hle
      linarith
    have hPx : exactL1Penalty f g rho x = f x := by
      unfold exactL1Penalty
      simp [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => max_eq_left (hfeas_x i)]
    refine ⟨hfeas_x, le_antisymm ?_ ?_⟩
    · linarith [hPx, hPxStar, hle]
    · linarith [hPx, hPxStar, hglob x]
  -- 4. Universal quadratic ℓ₂ penalty non-exactness
  · intro E _ _ m f g xStar v df dg hfeas hf hg hdf rho hmin
    have hpen_d : HasDerivAt (fun t : ℝ => ∑ i : Fin m, (max 0 (g i (xStar + t • v))) ^ 2) 0 0 := by
      have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
        hasDerivAt_max_zero_sq_of_nonpos (hg i) (by simpa using hfeas i)
      simpa using h
    have hQ_d : HasDerivAt (fun t : ℝ => quadL2Penalty f g rho (xStar + t • v)) df 0 := by
      have h := hf.add (hpen_d.const_mul (rho / 2))
      simpa [quadL2Penalty] using h
    have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hQ_d).mono_left
      (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ * (quadL2Penalty f g rho (xStar + (0 + t) • v) -
          quadL2Penalty f g rho (xStar + (0 : ℝ) • v)) < 0 := by
      simpa [smul_eq_mul] using hslope.eventually (Iio_mem_nhds hdf)
    obtain ⟨t, ht_neg, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    rw [zero_add] at ht_neg
    have hlt : quadL2Penalty f g rho (xStar + t • v) -
        quadL2Penalty f g rho (xStar + (0 : ℝ) • v) < 0 := by
      have := mul_neg_of_neg_of_pos ht_neg ht_pos
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul] at this
      exact this
    simp only [zero_smul, add_zero] at hlt
    linarith [hmin (xStar + t • v)]
  -- 5. Universal O(1/ρ) feasibility violation bound for quadratic ℓ₂ penalty
  · intro X m f g xStar xRho lamStar rho hrho ⟨hfeas, hdual, hcomp, hmin⟩ hQle
    have hcomp_sum : ∑ i : Fin m, lamStar i * g i xStar = 0 :=
      Finset.sum_eq_zero fun i _ => hcomp i
    have hQxStar : quadL2Penalty f g rho xStar = f xStar := by
      unfold quadL2Penalty
      have hs0 : ∑ i : Fin m, (max 0 (g i xStar)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [max_eq_left (hfeas i)]; ring
      rw [hs0]; ring
    rw [hQxStar] at hQle
    unfold quadL2Penalty at hQle
    have hm := hmin xRho
    unfold lagrangian at hm
    have h1 : ∑ i : Fin m, lamStar i * g i xRho ≤ ∑ i : Fin m, lamStar i * max 0 (g i xRho) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_right 0 (g i xRho)) (hdual i)
    set S := ∑ i : Fin m, (max 0 (g i xRho)) ^ 2
    set L := ∑ i : Fin m, (lamStar i) ^ 2
    have hcs : (∑ i : Fin m, lamStar i * max 0 (g i xRho)) ^ 2 ≤ L * S :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ lamStar (fun i => max 0 (g i xRho))
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hbound : (rho / 2) * S ≤ ∑ i : Fin m, lamStar i * max 0 (g i xRho) := by linarith
    have hsq : ((rho / 2) * S) ^ 2 ≤ L * S :=
      le_trans (pow_le_pow_left₀ (by positivity) hbound 2) hcs
    rw [le_div_iff₀ (pow_pos hrho 2)]
    nlinarith
  -- 6. Exact 1D ℓ₁ threshold failure vs. ℓ₂ violation
  · intro a μ rho ha hμ hrho
    constructor
    · intro r hr M
      refine ⟨max 0 ((M - 1) / (r - a)), le_max_left 0 _, ?_⟩
      set x := max 0 ((M - 1) / (r - a))
      have hx_nn : 0 ≤ x := le_max_left 0 _
      have hx_ge : (M - 1) / (r - a) ≤ x := le_max_right 0 _
      have hra : r - a < 0 := by linarith
      have hmul : (r - a) * x ≤ M - 1 := by
        have := mul_le_mul_of_nonpos_left hx_ge (le_of_lt hra)
        rwa [mul_div_cancel₀ _ (ne_of_lt hra)] at this
      unfold exactL1Penalty
      simp only [Fin.sum_univ_one, max_eq_right hx_nn]
      linarith
    · dsimp only
      refine ⟨div_pos ha (by linarith), fun x => ?_⟩
      unfold quadL2Penalty
      simp only [Fin.sum_univ_one]
      have hden : 0 < μ + rho := by linarith
      by_cases hx : 0 ≤ x
      · rw [max_eq_right (le_of_lt (div_pos ha hden)), max_eq_right hx]
        have hdiff : (μ / 2 * x ^ 2 - a * x + rho / 2 * x ^ 2) -
            (μ / 2 * (a / (μ + rho)) ^ 2 - a * (a / (μ + rho)) + rho / 2 * (a / (μ + rho)) ^ 2) =
            ((μ + rho) / 2) * (x - a / (μ + rho)) ^ 2 := by
          field_simp [ne_of_gt hden]; ring
        nlinarith [sq_nonneg (x - a / (μ + rho))]
      · push_neg at hx
        rw [max_eq_right (le_of_lt (div_pos ha hden)), max_eq_left (le_of_lt hx)]
        have hval : μ / 2 * (a / (μ + rho)) ^ 2 - a * (a / (μ + rho)) +
            rho / 2 * (a / (μ + rho)) ^ 2 = -(a ^ 2 / (2 * (μ + rho))) := by
          field_simp [ne_of_gt hden]; ring
        rw [hval]
        nlinarith [sq_nonneg x, sq_nonneg a, div_pos (pow_pos ha 2) (by linarith : 0 < 2 * (μ + rho))]

/-! ### 2. Self-Concordant Barriers, Dikin Ellipsoid, Central Path & Newton Transition -/

/-- 1D self-concordance on `I`: `f''(x) > 0` and `|f'''(x)| ≤ 2 f''(x) √(f''(x))`
(equivalently `|f'''(x)| ≤ 2 (f''(x))^{3/2}`). -/
def IsSelfConcordant1D (f f' f'' f''' : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ x ∈ I,
    HasDerivAt f (f' x) x ∧
    HasDerivAt f' (f'' x) x ∧
    HasDerivAt f'' (f''' x) x ∧
    0 < f'' x ∧
    |f''' x| ≤ 2 * f'' x * Real.sqrt (f'' x)

/-- Nesterov–Nemirovski self-concordant decrease function `ω(λ) = λ - log(1 + λ)`. -/
noncomputable def scOmega (lam : ℝ) : ℝ := lam - Real.log (1 + lam)

/-- Quadratic lower bound `ω(λ) ≥ λ² / (2 (1 + λ))` for all `λ ≥ 0`. -/
lemma scOmega_ge_quad {lam : ℝ} (hlam : 0 ≤ lam) :
    lam ^ 2 / (2 * (1 + lam)) ≤ scOmega lam := by
  let q : ℝ → ℝ := fun s => scOmega s - s ^ 2 / (2 * (1 + s))
  have hqd : ∀ s : ℝ, 0 ≤ s → HasDerivAt q (s ^ 2 / (2 * (1 + s) ^ 2)) s := by
    intro s hs
    have h1p : 0 < 1 + s := by linarith
    have hlog : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + s)) s := by
      have := (Real.hasDerivAt_log (ne_of_gt h1p)).comp s ((hasDerivAt_id s).const_add 1)
      simpa using this
    have homega : HasDerivAt scOmega (1 - 1 / (1 + s)) s := (hasDerivAt_id s).sub hlog
    have hrat : HasDerivAt (fun u => u ^ 2 / (2 * (1 + u)))
        (((2 * s) * (2 * (1 + s)) - s ^ 2 * 2) / (2 * (1 + s)) ^ 2) s := by
      have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * s) s := by simpa using (hasDerivAt_id s).pow 2
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 s := by
        simpa using ((hasDerivAt_id s).const_add 1).const_mul 2
      exact hnum.div hden (by linarith)
    convert homega.sub hrat using 1
    field_simp [ne_of_gt h1p]; ring
  have hmono : MonotoneOn q (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs => (hqd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hqd s (le_of_lt (by simpa using hs))).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs0 : 0 ≤ s := le_of_lt (by simpa using hs)
        rw [(hqd s hs0).deriv]; positivity)
  have hle := hmono Set.left_mem_Ici hlam hlam
  simp only [q, scOmega, add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_one, zero_div] at hle
  unfold scOmega; linarith

/-- Self-concordance sum closure helper: `u √u + v √v ≤ (u + v) √(u + v)` for `u, v ≥ 0`. -/
lemma mul_sqrt_add_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * Real.sqrt u + v * Real.sqrt v ≤ (u + v) * Real.sqrt (u + v) := by
  have h1 : Real.sqrt u ≤ Real.sqrt (u + v) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt v ≤ Real.sqrt (u + v) := Real.sqrt_le_sqrt (by linarith)
  nlinarith

/-- Fundamental Nesterov–Nemirovski Hessian sandwich on `[0, r / √(f'' 0)]` (`r < 1`). -/
lemma sc_hessian_sandwich_pos {f f' f'' f''' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t)
    (hself : IsSelfConcordant1D f f' f'' f''' (Set.Icc 0 t))
    (hr : t * Real.sqrt (f'' 0) < 1) :
    let H := f'' 0
    let r := t * Real.sqrt H
    H / (1 + r) ^ 2 ≤ f'' t ∧ f'' t ≤ H / (1 - r) ^ 2 := by
  have hH_pos : 0 < f'' 0 := (hself 0 ⟨le_refl 0, ht⟩).2.2.2.1
  have hsqH_pos : 0 < Real.sqrt (f'' 0) := Real.sqrt_pos.mpr hH_pos
  let s : ℝ → ℝ := fun u => (Real.sqrt (f'' u))⁻¹
  have hsd : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt s (-(f''' u) / (2 * f'' u * Real.sqrt (f'' u))) u ∧
      -1 ≤ -(f''' u) / (2 * f'' u * Real.sqrt (f'' u)) ∧
      -(f''' u) / (2 * f'' u * Real.sqrt (f'' u)) ≤ 1 := by
    intro u hu
    obtain ⟨_, _, hf''d, hpos, hsc⟩ := hself u hu
    have hsq_pos : 0 < Real.sqrt (f'' u) := Real.sqrt_pos.mpr hpos
    have hsq_sq : Real.sqrt (f'' u) ^ 2 = f'' u := Real.sq_sqrt (le_of_lt hpos)
    have hinv_d : HasDerivAt s (-(f''' u) / (2 * f'' u * Real.sqrt (f'' u))) u := by
      have hsq_self : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (f'' u))) (f'' u) := by
        rw [hasDerivAt_iff_tendsto_slope]
        have htend : Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt (f'' u))⁻¹)
            (𝓝[≠] (f'' u)) (𝓝 ((Real.sqrt (f'' u) + Real.sqrt (f'' u))⁻¹)) := by
          have hc : Continuous (fun y : ℝ => Real.sqrt y + Real.sqrt (f'' u)) := by fun_prop
          exact (hc.continuousAt.inv₀ (by linarith)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := {f'' u}ᶜ))
        have hlim : Tendsto (fun y : ℝ => (Real.sqrt y + Real.sqrt (f'' u))⁻¹)
            (𝓝[≠] (f'' u)) (𝓝 (1 / (2 * Real.sqrt (f'' u)))) := by
          convert htend using 1; rw [one_div, two_mul]
        refine hlim.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with y hy hyne
        have hy_nn : 0 ≤ y := le_of_lt hy
        have hsum_pos : 0 < Real.sqrt y + Real.sqrt (f'' u) := by
          linarith [Real.sqrt_pos.mpr hy]
        have hdiff_sq : (Real.sqrt y - Real.sqrt (f'' u)) * (Real.sqrt y + Real.sqrt (f'' u)) =
            y - f'' u := by
          have h1 := Real.sq_sqrt hy_nn
          nlinarith [hsq_sq]
        have hne : y - f'' u ≠ 0 := sub_ne_zero.mpr hyne
        rw [slope_def_field]
        field_simp [ne_of_gt hsum_pos, hne]
        linarith
      have hsq_d : HasDerivAt (fun z => Real.sqrt (f'' z)) (1 / (2 * Real.sqrt (f'' u)) * f''' u) u :=
        hsq_self.comp u hf''d
      have h1 := hsq_d.inv (ne_of_gt hsq_pos)
      convert h1 using 1
      field_simp [ne_of_gt hsq_pos, ne_of_gt hpos]
      rw [hsq_sq]
    have hden_pos : 0 < 2 * f'' u * Real.sqrt (f'' u) := by positivity
    have habs := abs_le.mp hsc
    refine ⟨hinv_d, (le_div_iff₀ hden_pos).mpr (by linarith), (div_le_iff₀ hden_pos).mpr (by linarith)⟩
  have hsub_d : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt (fun z => s z - z) (-(f''' u) / (2 * f'' u * Real.sqrt (f'' u)) - 1) u :=
    fun u hu => (hsd u hu).1.sub (hasDerivAt_id u)
  have hadd_d : ∀ u ∈ Set.Icc 0 t,
      HasDerivAt (fun z => s z + z) (-(f''' u) / (2 * f'' u * Real.sqrt (f'' u)) + 1) u :=
    fun u hu => (hsd u hu).1.add (hasDerivAt_id u)
  have hanti : AntitoneOn (fun u => s u - u) (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun u hu => (hsub_d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hsub_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hsub_d u (interior_subset hu)).deriv]
        linarith [(hsd u (interior_subset hu)).2.2])
  have hmono : MonotoneOn (fun u => s u + u) (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun u hu => (hadd_d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hadd_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hadd_d u (interior_subset hu)).deriv]
        linarith [(hsd u (interior_subset hu)).2.1])
  have hupper_s : s t ≤ s 0 + t := by
    have := hanti ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht; linarith
  have hlower_s : s 0 - t ≤ s t := by
    have := hmono ⟨le_refl 0, ht⟩ ⟨ht, le_refl t⟩ ht; linarith
  have hft_pos : 0 < f'' t := (hself t ⟨ht, le_refl t⟩).2.2.2.1
  have h1mr_pos : 0 < 1 - t * Real.sqrt (f'' 0) := by linarith
  have h1pr_pos : 0 < 1 + t * Real.sqrt (f'' 0) := by positivity
  have hst_sq : (s t) ^ 2 = (f'' t)⁻¹ := by
    simp only [s, inv_pow, Real.sq_sqrt (le_of_lt hft_pos)]
  have hs0_eq : s 0 + t = (1 + t * Real.sqrt (f'' 0)) / Real.sqrt (f'' 0) := by
    simp only [s]; field_simp [ne_of_gt hsqH_pos]
  have hs0_sub : s 0 - t = (1 - t * Real.sqrt (f'' 0)) / Real.sqrt (f'' 0) := by
    simp only [s]; field_simp [ne_of_gt hsqH_pos]
  constructor
  · have hsq_le : (f'' t)⁻¹ ≤ (1 + t * Real.sqrt (f'' 0)) ^ 2 / f'' 0 := by
      rw [← hst_sq]
      calc (s t) ^ 2 ≤ (s 0 + t) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hupper_s 2
        _ = (1 + t * Real.sqrt (f'' 0)) ^ 2 / f'' 0 := by
            rw [hs0_eq, div_pow, Real.sq_sqrt (le_of_lt hH_pos)]
    rw [div_le_iff₀ (pow_pos h1pr_pos 2)]
    have := mul_le_mul_of_nonneg_right hsq_le (le_of_lt (mul_pos hft_pos hH_pos))
    field_simp [ne_of_gt hft_pos, ne_of_gt hH_pos] at this
    linarith
  · have hsq_ge : (1 - t * Real.sqrt (f'' 0)) ^ 2 / f'' 0 ≤ (f'' t)⁻¹ := by
      rw [← hst_sq]
      have h0nn : 0 ≤ s 0 - t := by rw [hs0_sub]; exact div_nonneg (le_of_lt h1mr_pos) (le_of_lt hsqH_pos)
      calc (1 - t * Real.sqrt (f'' 0)) ^ 2 / f'' 0
          = (s 0 - t) ^ 2 := by rw [hs0_sub, div_pow, Real.sq_sqrt (le_of_lt hH_pos)]
        _ ≤ (s t) ^ 2 := pow_le_pow_left₀ h0nn hlower_s 2
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have := mul_le_mul_of_nonneg_right hsq_ge (le_of_lt (mul_pos hft_pos hH_pos))
    field_simp [ne_of_gt hft_pos, ne_of_gt hH_pos] at this
    linarith

/-- Self-concordance reflection symmetry `x ↦ f(-x)`. -/
private lemma selfConcordant_comp_neg {f f' f'' f''' : ℝ → ℝ} {a : ℝ}
    (hself : IsSelfConcordant1D f f' f'' f''' (Set.Icc (-a) 0)) :
    IsSelfConcordant1D (fun x => f (-x)) (fun x => -f' (-x)) (fun x => f'' (-x))
      (fun x => -f''' (-x)) (Set.Icc 0 a) := by
  intro x hx
  have hmem : -x ∈ Set.Icc (-a) 0 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨h1, h2, h3, hpos, hsc⟩ := hself (-x) hmem
  refine ⟨?_, ?_, ?_, hpos, by rwa [abs_neg]⟩
  · simpa using h1.comp x (hasDerivAt_id x).neg
  · have := (h2.comp x (hasDerivAt_id x).neg).neg
    simpa using this
  · simpa using h3.comp x (hasDerivAt_id x).neg

/-- One-sided damped-Newton decrease (`f'(0) < 0` case). -/
private lemma sc_damped_newton_neg {f f' f'' f''' : ℝ → ℝ}
    (hpos0 : f' 0 < 0) (hH0 : 0 < f'' 0)
    (hself : IsSelfConcordant1D f f' f'' f'''
      (Set.Icc 0 ((1 / (1 + (-f' 0) / Real.sqrt (f'' 0))) * (-f' 0 / f'' 0)))) :
    let lam := (-f' 0) / Real.sqrt (f'' 0)
    let xPlus := (1 / (1 + lam)) * (-f' 0 / f'' 0)
    f xPlus ≤ f 0 - scOmega lam := by
  have hsqH : 0 < Real.sqrt (f'' 0) := Real.sqrt_pos.mpr hH0
  have hsqH2 : Real.sqrt (f'' 0) ^ 2 = f'' 0 := Real.sq_sqrt (le_of_lt hH0)
  set lam := (-f' 0) / Real.sqrt (f'' 0)
  have hlam_pos : 0 < lam := div_pos (by linarith) hsqH
  set xPlus := (1 / (1 + lam)) * (-f' 0 / f'' 0)
  have hxPlus_eq : xPlus * Real.sqrt (f'' 0) = lam / (1 + lam) := by
    simp only [xPlus, lam]; field_simp [ne_of_gt hsqH, ne_of_gt hH0]
    rw [hsqH2]
  have hxPlus_nn : 0 ≤ xPlus := by
    have h1 : 0 < -f' 0 := by linarith
    positivity
  have hupper_f' : ∀ u ∈ Set.Icc 0 xPlus,
      f' u ≤ f' 0 + Real.sqrt (f'' 0) * (u * Real.sqrt (f'' 0) / (1 - u * Real.sqrt (f'' 0))) := by
    intro u hu
    let g : ℝ → ℝ := fun w =>
      f' w - Real.sqrt (f'' 0) * (w * Real.sqrt (f'' 0) / (1 - w * Real.sqrt (f'' 0)))
    have hgd : ∀ w ∈ Set.Icc 0 u,
        HasDerivAt g (f'' w - f'' 0 / (1 - w * Real.sqrt (f'' 0)) ^ 2) w := by
      intro w hw
      have hw_mem : w ∈ Set.Icc 0 xPlus := ⟨hw.1, le_trans hw.2 hu.2⟩
      have hwr : w * Real.sqrt (f'' 0) < 1 := by
        have : w * Real.sqrt (f'' 0) ≤ xPlus * Real.sqrt (f'' 0) :=
          mul_le_mul_of_nonneg_right hw_mem.2 (le_of_lt hsqH)
        rw [hxPlus_eq] at this
        have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hden : 1 - w * Real.sqrt (f'' 0) ≠ 0 := by linarith
      have hnum_d : HasDerivAt (fun z : ℝ => z * Real.sqrt (f'' 0)) (Real.sqrt (f'' 0)) w := by
        simpa using (hasDerivAt_id w).mul_const (Real.sqrt (f'' 0))
      have hden_d : HasDerivAt (fun z : ℝ => 1 - z * Real.sqrt (f'' 0)) (-Real.sqrt (f'' 0)) w := by
        simpa using (hasDerivAt_const w (1 : ℝ)).sub hnum_d
      have hq_d := (hnum_d.div hden_d hden).const_mul (Real.sqrt (f'' 0))
      convert (hself w hw_mem).2.1.sub hq_d using 1
      field_simp [hden]; nlinarith [hsqH2]
    have hanti : AntitoneOn g (Set.Icc 0 u) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
        (fun w hw => (hgd w hw).continuousAt.continuousWithinAt)
        (fun w hw => (hgd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          have hw' := interior_subset hw
          rw [(hgd w hw').deriv]
          have hsub : IsSelfConcordant1D f f' f'' f''' (Set.Icc 0 w) :=
            fun z hz => hself z ⟨hz.1, le_trans hz.2 (le_trans hw'.2 hu.2)⟩
          have hwr : w * Real.sqrt (f'' 0) < 1 := by
            have : w * Real.sqrt (f'' 0) ≤ xPlus * Real.sqrt (f'' 0) :=
              mul_le_mul_of_nonneg_right (le_trans hw'.2 hu.2) (le_of_lt hsqH)
            rw [hxPlus_eq] at this
            have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            linarith
          linarith [(sc_hessian_sandwich_pos hw'.1 hsub hwr).2])
    have hle := hanti ⟨le_refl 0, hu.1⟩ ⟨hu.1, le_refl u⟩ hu.1
    simp only [g, zero_mul, sub_zero, zero_div, mul_zero] at hle
    linarith
  let h : ℝ → ℝ := fun u =>
    f u - (f 0 + f' 0 * u - u * Real.sqrt (f'' 0) - Real.log (1 - u * Real.sqrt (f'' 0)))
  have hhd : ∀ u ∈ Set.Icc 0 xPlus,
      HasDerivAt h
        (f' u - (f' 0 + Real.sqrt (f'' 0) * (u * Real.sqrt (f'' 0) / (1 - u * Real.sqrt (f'' 0))))) u := by
    intro u hu
    have hur : u * Real.sqrt (f'' 0) < 1 := by
      have : u * Real.sqrt (f'' 0) ≤ xPlus * Real.sqrt (f'' 0) :=
        mul_le_mul_of_nonneg_right hu.2 (le_of_lt hsqH)
      rw [hxPlus_eq] at this
      have : lam / (1 + lam) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      linarith
    have hden : 1 - u * Real.sqrt (f'' 0) ≠ 0 := by linarith
    have hd_lin1 : HasDerivAt (fun z : ℝ => f 0 + f' 0 * z) (f' 0) u := by
      have h1 := (hasDerivAt_const u (f 0)).add ((hasDerivAt_id u).const_mul (f' 0))
      convert h1 using 1; ring
    have hd_lin2 : HasDerivAt (fun z : ℝ => z * Real.sqrt (f'' 0)) (Real.sqrt (f'' 0)) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.sqrt (f'' 0))
    have hd_log : HasDerivAt (fun z : ℝ => Real.log (1 - z * Real.sqrt (f'' 0)))
        ((-Real.sqrt (f'' 0)) / (1 - u * Real.sqrt (f'' 0))) u := by
      have := (Real.hasDerivAt_log hden).comp u ((hasDerivAt_const u (1 : ℝ)).sub hd_lin2)
      convert this using 1; field_simp [hden]; ring
    convert (hself u hu).1.sub ((hd_lin1.sub hd_lin2).sub hd_log) using 1
    have hden' : 1 - Real.sqrt (f'' 0) * u ≠ 0 := by linarith
    field_simp [hden, hden']; ring
  have hanti_h : AntitoneOn h (Set.Icc 0 xPlus) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 xPlus)
      (fun u hu => (hhd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hhd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by
        rw [(hhd u (interior_subset hu)).deriv]
        linarith [hupper_f' u (interior_subset hu)])
  have hle := hanti_h ⟨le_refl 0, hxPlus_nn⟩ ⟨hxPlus_nn, le_refl xPlus⟩ hxPlus_nn
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hle
  have hval : f' 0 * xPlus - xPlus * Real.sqrt (f'' 0) - Real.log (1 - xPlus * Real.sqrt (f'' 0)) =
      -scOmega lam := by
    have h1 : f' 0 * xPlus = -lam * (xPlus * Real.sqrt (f'' 0)) := by
      simp only [lam]; field_simp [ne_of_gt hsqH]
    rw [h1, hxPlus_eq, show 1 - lam / (1 + lam) = (1 + lam)⁻¹ by field_simp [ne_of_gt (by linarith : 0 < 1 + lam)]; ring,
      Real.log_inv]
    unfold scOmega
    field_simp [ne_of_gt (by linarith : 0 < 1 + lam)]
    ring
  dsimp only [h] at hle
  linarith

/-- Central-path monotonicity: if `x₁` minimizes `f + μ₁ Φ` and `x₂` minimizes `f + μ₂ Φ`
with `0 ≤ μ₁ < μ₂`, then `f(x₁) ≤ f(x₂)` and `Φ(x₂) ≤ Φ(x₁)`. -/
lemma central_path_monotonicity {X : Type*} (f Φ : X → ℝ) (x₁ x₂ : X) (μ₁ μ₂ : ℝ)
    (hμ0 : 0 ≤ μ₁) (hμ : μ₁ < μ₂)
    (h1 : f x₁ + μ₁ * Φ x₁ ≤ f x₂ + μ₁ * Φ x₂)
    (h2 : f x₂ + μ₂ * Φ x₂ ≤ f x₁ + μ₂ * Φ x₁) :
    f x₁ ≤ f x₂ ∧ Φ x₂ ≤ Φ x₁ := by
  have hΦ : Φ x₂ ≤ Φ x₁ := by nlinarith
  have hf : f x₁ ≤ f x₂ := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hμ0 (sub_nonpos.mpr hΦ)]
  refine ⟨hf, hΦ⟩

/-- **Theorem 2 (`self_concordant_barriers_and_newton`)**:
1. `-log x` exact self-concordance, sum closure, and polyhedral barrier
   `Φ(x) = -∑_i log(b_i - ⟪a_i, x⟫)` ray self-concordance in any real inner product space `E`.
2. Exact Dikin ellipsoid inclusion `‖y - x‖_x < 1 ⇒ ∀ i, b_i - ⟪a_i, y⟫ > 0`.
3. Exact damped-Newton decrease `f(x⁺) ≤ f(x) - ω(λ)` (for ALL `f'(0) ∈ ℝ`, with `ω(λ) ≥ λ²/(2(1+λ))`).
4. Exact full-Newton quadratic contraction for `λ < 1`:
   `λ(x⁺) ≤ λ² (1 + λ) / (1 - λ) ≤ (λ / (1 - λ))²` (strict `< λ` for `0 < λ < (3 - √5)/2`).
5. Exact central-path duality gap `f(x_μ) - f(x) ≤ m μ` (see `central_path_monotonicity` for `μ₁ < μ₂`). -/
set_option maxHeartbeats 600000 in
theorem self_concordant_barriers_and_newton :
    IsSelfConcordant1D (fun x => -Real.log x) (fun x => -(x⁻¹)) (fun x => (x ^ 2)⁻¹)
      (fun x => -2 * (x ^ 3)⁻¹) (Set.Ioi 0) ∧
    (∀ {f f' f'' f''' g g' g'' g''' : ℝ → ℝ} {I : Set ℝ},
      IsSelfConcordant1D f f' f'' f''' I →
      IsSelfConcordant1D g g' g'' g''' I →
      IsSelfConcordant1D (fun x => f x + g x) (fun x => f' x + g' x)
        (fun x => f'' x + g'' x) (fun x => f''' x + g''' x) I) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x y : E),
      (∀ i, 0 < b i - inner ℝ (a i) x) →
      (∑ i : Fin m, (inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x)) ^ 2) < 1 →
      ∀ i, 0 < b i - inner ℝ (a i) y) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (a : Fin m → E) (b : Fin m → ℝ) (x v : E) (I : Set ℝ),
      (∀ t ∈ I, ∀ i, 0 < b i - inner ℝ (a i) (x + t • v)) →
      (∃ i, inner ℝ (a i) v ≠ 0) →
      IsSelfConcordant1D
        (fun t => -∑ i : Fin m, Real.log (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v)))
        (fun t => ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 2)
        (fun t => 2 * ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 3) I) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let xPlus := -(1 / (1 + lam)) * (f' 0 / f'' 0)
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 xPlus) →
      f xPlus ≤ f 0 - scOmega lam) ∧
    (∀ (f f' f'' f''' : ℝ → ℝ),
      0 < f'' 0 →
      let lam := |f' 0| / Real.sqrt (f'' 0)
      let d := -f' 0 / f'' 0
      lam < 1 →
      IsSelfConcordant1D f f' f'' f''' (Set.uIcc 0 d) →
      let lamPlus := |f' d| / Real.sqrt (f'' d)
      lamPlus ≤ lam ^ 2 * (1 + lam) / (1 - lam) ∧
      lam ^ 2 * (1 + lam) / (1 - lam) ≤ (lam / (1 - lam)) ^ 2 ∧
      (0 < lam → lam < (3 - Real.sqrt 5) / 2 → lamPlus < lam)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
      (f : E → ℝ) (gradF : E → E) (a : Fin m → E) (b : Fin m → ℝ)
      (xMu x : E) (μ : ℝ),
      0 < μ →
      (∀ i, 0 < b i - inner ℝ (a i) xMu) →
      (∀ i, inner ℝ (a i) x ≤ b i) →
      f xMu + inner ℝ (gradF xMu) (x - xMu) ≤ f x →
      gradF xMu + μ • ∑ i : Fin m, (1 / (b i - inner ℝ (a i) xMu)) • a i = 0 →
      f xMu - f x ≤ (m : ℝ) * μ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. -log x self-concordance
  · intro x hx
    have hpos : 0 < x := hx
    have hx_ne : x ≠ 0 := ne_of_gt hpos
    refine ⟨(Real.hasDerivAt_log hx_ne).neg, ?_, ?_, by positivity, ?_⟩
    · convert (hasDerivAt_inv hx_ne).neg using 1; field_simp [hx_ne]
    · have h := (hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx_ne)
      convert h using 1; field_simp [hx_ne]; ring
    · rw [show Real.sqrt (x ^ 2)⁻¹ = x⁻¹ by
        rw [Real.sqrt_inv, Real.sqrt_sq (le_of_lt hpos)]]
      rw [show |-2 * (x ^ 3)⁻¹| = 2 * (x ^ 3)⁻¹ by
        rw [abs_of_nonpos (by
          have : 0 < (x ^ 3)⁻¹ := by positivity
          linarith)]; ring]
      field_simp [hx_ne]
      linarith
  -- 2. Sum closure
  · intro f f' f'' f''' g g' g'' g''' I hf hg x hx
    obtain ⟨hf1, hf2, hf3, hfpos, hfsc⟩ := hf x hx
    obtain ⟨hg1, hg2, hg3, hgpos, hgsc⟩ := hg x hx
    refine ⟨hf1.add hg1, hf2.add hg2, hf3.add hg3, by linarith, ?_⟩
    have htri : |f''' x + g''' x| ≤ |f''' x| + |g''' x| := abs_add_le _ _
    have hm := mul_sqrt_add_le (le_of_lt hfpos) (le_of_lt hgpos)
    linarith
  -- 3. Dikin ellipsoid inclusion
  · intro E _ _ m a b x y hfeas hball i
    have hsq_le : (inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x)) ^ 2 ≤
        ∑ j : Fin m, (inner ℝ (a j) (y - x) / (b j - inner ℝ (a j) x)) ^ 2 :=
      Finset.single_le_sum (f := fun j => (inner ℝ (a j) (y - x) / (b j - inner ℝ (a j) x)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq_lt : (inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x)) ^ 2 < 1 :=
      lt_of_le_of_lt hsq_le hball
    have hlt1 : inner ℝ (a i) (y - x) / (b i - inner ℝ (a i) x) < 1 := by
      nlinarith
    have hdiv := (div_lt_one (hfeas i)).mp hlt1
    rw [inner_sub_right] at hdiv
    linarith
  -- 4. Polyhedral log-barrier ray self-concordance
  · intro E _ _ m a b x v I hfeas ⟨i₀, hi₀⟩ t ht
    have h1 : ∀ i : Fin m,
        HasDerivAt (fun s : ℝ => -Real.log (b i - inner ℝ (a i) (x + s • v)))
          (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) t := by
      intro i
      have hlin : HasDerivAt (fun s : ℝ => b i - inner ℝ (a i) (x + s • v))
          (-inner ℝ (a i) v) t := by
        have hfn : (fun s : ℝ => b i - inner ℝ (a i) (x + s • v)) =
            fun s => (b i - inner ℝ (a i) x) - s * inner ℝ (a i) v := by
          ext s; rw [inner_add_right, real_inner_smul_right]; ring
        rw [hfn]
        simpa using (hasDerivAt_const t (b i - inner ℝ (a i) x)).sub
          ((hasDerivAt_id t).mul_const (inner ℝ (a i) v))
      have := ((Real.hasDerivAt_log (ne_of_gt (hfeas t ht i))).comp t hlin).neg
      convert this using 1; field_simp [ne_of_gt (hfeas t ht i)]
    have h2 : ∀ i : Fin m,
        HasDerivAt (fun s : ℝ => inner ℝ (a i) v / (b i - inner ℝ (a i) (x + s • v)))
          ((inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 2) t := by
      intro i
      have hlin : HasDerivAt (fun s : ℝ => b i - inner ℝ (a i) (x + s • v))
          (-inner ℝ (a i) v) t := by
        have hfn : (fun s : ℝ => b i - inner ℝ (a i) (x + s • v)) =
            fun s => (b i - inner ℝ (a i) x) - s * inner ℝ (a i) v := by
          ext s; rw [inner_add_right, real_inner_smul_right]; ring
        rw [hfn]
        simpa using (hasDerivAt_const t (b i - inner ℝ (a i) x)).sub
          ((hasDerivAt_id t).mul_const (inner ℝ (a i) v))
      convert (hasDerivAt_const t (inner ℝ (a i) v)).div hlin (ne_of_gt (hfeas t ht i)) using 1
      field_simp [ne_of_gt (hfeas t ht i)]; ring
    have h3 : ∀ i : Fin m,
        HasDerivAt (fun s : ℝ => (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + s • v))) ^ 2)
          (2 * (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 3) t := by
      intro i
      convert (h2 i).pow 2 using 1; ring
    have hsum_pos : 0 < ∑ i : Fin m, (inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))) ^ 2 := by
      have hi : 0 < (inner ℝ (a i₀) v / (b i₀ - inner ℝ (a i₀) (x + t • v))) ^ 2 := by
        have : inner ℝ (a i₀) v / (b i₀ - inner ℝ (a i₀) (x + t • v)) ≠ 0 :=
          div_ne_zero hi₀ (ne_of_gt (hfeas t ht i₀))
        positivity
      exact lt_of_lt_of_le hi
        (Finset.single_le_sum (f := fun j => (inner ℝ (a j) v / (b j - inner ℝ (a j) (x + t • v))) ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i₀))
    refine ⟨?_, ?_, ?_, hsum_pos, ?_⟩
    · have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1 i
      have hfn : (fun s : ℝ => -∑ i : Fin m, Real.log (b i - inner ℝ (a i) (x + s • v))) =
          fun s : ℝ => ∑ i : Fin m, -Real.log (b i - inner ℝ (a i) (x + s • v)) := by
        funext s; rw [Finset.sum_neg_distrib]
      rw [hfn]; exact hsum
    · exact HasDerivAt.fun_sum fun i _ => h2 i
    · have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h3 i
      convert hsum using 1; dsimp only; rw [Finset.mul_sum]
    · set c : Fin m → ℝ := fun i => inner ℝ (a i) v / (b i - inner ℝ (a i) (x + t • v))
      have hterm : ∀ i : Fin m, |(c i) ^ 3| = (c i) ^ 2 * |c i| := by
        intro i; rw [abs_pow, show |c i| ^ 3 = |c i| ^ 2 * |c i| by ring, sq_abs]
      have hbound : |∑ i : Fin m, (c i) ^ 3| ≤ (∑ i : Fin m, (c i) ^ 2) * Real.sqrt (∑ i : Fin m, (c i) ^ 2) := by
        calc |∑ i : Fin m, (c i) ^ 3|
            ≤ ∑ i : Fin m, |(c i) ^ 3| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, (c i) ^ 2 * |c i| := Finset.sum_congr rfl fun i _ => hterm i
          _ ≤ ∑ i : Fin m, (c i) ^ 2 * Real.sqrt (∑ j : Fin m, (c j) ^ 2) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (by
                  have h1 : (c i) ^ 2 ≤ ∑ j : Fin m, (c j) ^ 2 :=
                    Finset.single_le_sum (f := fun j => (c j) ^ 2)
                      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1) (sq_nonneg _)
          _ = (∑ i : Fin m, (c i) ^ 2) * Real.sqrt (∑ i : Fin m, (c i) ^ 2) :=
              (Finset.sum_mul _ _ _).symm
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
  -- 5. Exact damped-Newton decrease for all f'(0) ∈ ℝ
  · intro f f' f'' f''' hH0
    dsimp only
    intro hself
    by_cases h0 : f' 0 = 0
    · simp [h0, scOmega]
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have habs : |f' 0| = -f' 0 := abs_of_neg hlt
        have hx_eq : -(1 / (1 + |f' 0| / Real.sqrt (f'' 0))) * (f' 0 / f'' 0) =
            (1 / (1 + (-f' 0) / Real.sqrt (f'' 0))) * (-f' 0 / f'' 0) := by
          rw [habs]; ring
        have hx_nn : 0 ≤ (1 / (1 + (-f' 0) / Real.sqrt (f'' 0))) * (-f' 0 / f'' 0) := by
          have : 0 < -f' 0 := by linarith
          positivity
        rw [hx_eq] at hself ⊢
        rw [Set.uIcc_of_le hx_nn] at hself
        simpa [habs] using sc_damped_newton_neg hlt hH0 hself
      · have habs : |f' 0| = f' 0 := abs_of_pos hgt
        have hx_eq : -(1 / (1 + |f' 0| / Real.sqrt (f'' 0))) * (f' 0 / f'' 0) =
            -((1 / (1 + f' 0 / Real.sqrt (f'' 0))) * (f' 0 / f'' 0)) := by
          rw [habs]; ring
        have hx_nn : 0 ≤ (1 / (1 + f' 0 / Real.sqrt (f'' 0))) * (f' 0 / f'' 0) := by positivity
        rw [hx_eq] at hself ⊢
        rw [Set.uIcc_of_ge (by linarith)] at hself
        have hrev := selfConcordant_comp_neg hself
        have hres := sc_damped_newton_neg (f := fun x => f (-x)) (f' := fun x => -f' (-x))
          (f'' := fun x => f'' (-x)) (f''' := fun x => -f''' (-x))
          (by simpa using hgt) (by simpa using hH0) (by simpa using hrev)
        simpa [habs] using hres
  -- 6. Exact full-Newton quadratic contraction (`λ < 1`)
  · intro f f' f'' f''' hH0
    dsimp only
    intro hlam_lt hself
    set lam := |f' 0| / Real.sqrt (f'' 0)
    set d := -f' 0 / f'' 0
    have hsqH : 0 < Real.sqrt (f'' 0) := Real.sqrt_pos.mpr hH0
    have hlam_nn : 0 ≤ lam := div_nonneg (abs_nonneg _) (le_of_lt hsqH)
    have h1ml : 0 < 1 - lam := by linarith
    have hstep_core : ∀ (g g' g'' g''' : ℝ → ℝ),
        g' 0 < 0 → 0 < g'' 0 →
        let l := (-g' 0) / Real.sqrt (g'' 0)
        let s := -g' 0 / g'' 0
        l < 1 →
        IsSelfConcordant1D g g' g'' g''' (Set.Icc 0 s) →
        |g' s| / Real.sqrt (g'' s) ≤ l ^ 2 * (1 + l) / (1 - l) := by
      intro g g' g'' g''' hg_neg hg_H
      dsimp only
      intro hl_lt hg_sc
      set l := (-g' 0) / Real.sqrt (g'' 0)
      set s := -g' 0 / g'' 0
      have hsgH : 0 < Real.sqrt (g'' 0) := Real.sqrt_pos.mpr hg_H
      have hsgH2 : Real.sqrt (g'' 0) ^ 2 = g'' 0 := Real.sq_sqrt (le_of_lt hg_H)
      have hs_nn : 0 ≤ s := div_nonneg (by linarith) (le_of_lt hg_H)
      have hsr : s * Real.sqrt (g'' 0) = l := by
        simp only [s, l]; field_simp [ne_of_gt hsgH, ne_of_gt hg_H]; rw [hsgH2]
      have hsand_s := sc_hessian_sandwich_pos hs_nn hg_sc (by rwa [hsr])
      dsimp only at hsand_s
      rw [hsr] at hsand_s
      have hupper_g' : g' s ≤ g' 0 + Real.sqrt (g'' 0) * (l / (1 - l)) := by
        let φ : ℝ → ℝ := fun w =>
          g' w - Real.sqrt (g'' 0) * (w * Real.sqrt (g'' 0) / (1 - w * Real.sqrt (g'' 0)))
        have hφd : ∀ w ∈ Set.Icc 0 s,
            HasDerivAt φ (g'' w - g'' 0 / (1 - w * Real.sqrt (g'' 0)) ^ 2) w := by
          intro w hw
          have hwr : w * Real.sqrt (g'' 0) < 1 := by
            have := mul_le_mul_of_nonneg_right hw.2 (le_of_lt hsgH); linarith
          have hden : 1 - w * Real.sqrt (g'' 0) ≠ 0 := by linarith
          have hnum_d : HasDerivAt (fun z : ℝ => z * Real.sqrt (g'' 0)) (Real.sqrt (g'' 0)) w := by
            simpa using (hasDerivAt_id w).mul_const (Real.sqrt (g'' 0))
          have hden_d : HasDerivAt (fun z : ℝ => 1 - z * Real.sqrt (g'' 0)) (-Real.sqrt (g'' 0)) w := by
            simpa using (hasDerivAt_const w (1 : ℝ)).sub hnum_d
          convert (hg_sc w hw).2.1.sub ((hnum_d.div hden_d hden).const_mul (Real.sqrt (g'' 0))) using 1
          field_simp [hden]; nlinarith [hsgH2]
        have hanti : AntitoneOn φ (Set.Icc 0 s) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
            (fun w hw => (hφd w hw).continuousAt.continuousWithinAt)
            (fun w hw => (hφd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              have hw' := interior_subset hw
              rw [(hφd w hw').deriv]
              have hwr : w * Real.sqrt (g'' 0) < 1 := by
                have := mul_le_mul_of_nonneg_right hw'.2 (le_of_lt hsgH); linarith
              linarith [(sc_hessian_sandwich_pos hw'.1 (fun z hz => hg_sc z ⟨hz.1, le_trans hz.2 hw'.2⟩) hwr).2])
        have hle := hanti ⟨le_refl 0, hs_nn⟩ ⟨hs_nn, le_refl s⟩ hs_nn
        simp only [φ, zero_mul, sub_zero, zero_div, mul_zero, hsr] at hle; linarith
      have hlower_g' : g' 0 + Real.sqrt (g'' 0) * (l / (1 + l)) ≤ g' s := by
        let ψ : ℝ → ℝ := fun w =>
          g' w - Real.sqrt (g'' 0) * (w * Real.sqrt (g'' 0) / (1 + w * Real.sqrt (g'' 0)))
        have hψd : ∀ w ∈ Set.Icc 0 s,
            HasDerivAt ψ (g'' w - g'' 0 / (1 + w * Real.sqrt (g'' 0)) ^ 2) w := by
          intro w hw
          have hden : 1 + w * Real.sqrt (g'' 0) ≠ 0 := by have := hw.1; positivity
          have hnum_d : HasDerivAt (fun z : ℝ => z * Real.sqrt (g'' 0)) (Real.sqrt (g'' 0)) w := by
            simpa using (hasDerivAt_id w).mul_const (Real.sqrt (g'' 0))
          have hden_d : HasDerivAt (fun z : ℝ => 1 + z * Real.sqrt (g'' 0)) (Real.sqrt (g'' 0)) w := by
            convert (hasDerivAt_const w (1 : ℝ)).add hnum_d using 1; ring
          convert (hg_sc w hw).2.1.sub ((hnum_d.div hden_d hden).const_mul (Real.sqrt (g'' 0))) using 1
          field_simp [hden]; nlinarith [hsgH2]
        have hmono : MonotoneOn ψ (Set.Icc 0 s) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            (fun w hw => (hψd w hw).continuousAt.continuousWithinAt)
            (fun w hw => (hψd w (interior_subset hw)).differentiableAt.differentiableWithinAt)
            (fun w hw => by
              have hw' := interior_subset hw
              rw [(hψd w hw').deriv]
              have hwr : w * Real.sqrt (g'' 0) < 1 := by
                have := mul_le_mul_of_nonneg_right hw'.2 (le_of_lt hsgH); linarith
              linarith [(sc_hessian_sandwich_pos hw'.1 (fun z hz => hg_sc z ⟨hz.1, le_trans hz.2 hw'.2⟩) hwr).1])
        have hle := hmono ⟨le_refl 0, hs_nn⟩ ⟨hs_nn, le_refl s⟩ hs_nn
        simp only [ψ, zero_mul, add_zero, zero_div, mul_zero, hsr] at hle; linarith
      have hg0_eq : g' 0 = -l * Real.sqrt (g'' 0) := by
        simp only [l]; field_simp [ne_of_gt hsgH]
      have hl_pos : 0 < l := div_pos (by linarith) hsgH
      have habs_g' : |g' s| ≤ Real.sqrt (g'' 0) * (l ^ 2 / (1 - l)) := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · have : l ^ 2 / (1 + l) ≤ l ^ 2 / (1 - l) :=
            div_le_div_of_nonneg_left (sq_nonneg l) (by linarith) (by linarith)
          have h1 : g' 0 + Real.sqrt (g'' 0) * (l / (1 + l)) = -Real.sqrt (g'' 0) * (l ^ 2 / (1 + l)) := by
            rw [hg0_eq]; field_simp [ne_of_gt (by linarith : 0 < 1 + l)]; ring
          nlinarith [hlower_g', hsgH]
        · have h1 : g' 0 + Real.sqrt (g'' 0) * (l / (1 - l)) = Real.sqrt (g'' 0) * (l ^ 2 / (1 - l)) := by
            rw [hg0_eq]; field_simp [ne_of_gt (by linarith : 0 < 1 - l)]; ring
          linarith [hupper_g']
      have hsq_gs : Real.sqrt (g'' 0) / (1 + l) ≤ Real.sqrt (g'' s) := by
        have h := Real.sqrt_le_sqrt hsand_s.1
        rwa [Real.sqrt_div (le_of_lt hg_H), Real.sqrt_sq (by linarith : 0 ≤ 1 + l)] at h
      have hnum_nn : 0 ≤ Real.sqrt (g'' 0) * (l ^ 2 / (1 - l)) :=
        mul_nonneg (le_of_lt hsgH) (div_nonneg (sq_nonneg l) (by linarith))
      calc |g' s| / Real.sqrt (g'' s)
          ≤ (Real.sqrt (g'' 0) * (l ^ 2 / (1 - l))) / (Real.sqrt (g'' 0) / (1 + l)) :=
            div_le_div₀ hnum_nn habs_g' (div_pos hsgH (by linarith)) hsq_gs
        _ = l ^ 2 * (1 + l) / (1 - l) := by
            field_simp [ne_of_gt hsgH, ne_of_gt (by linarith : 0 < 1 - l), ne_of_gt (by linarith : 0 < 1 + l)]
    have hmain : |f' d| / Real.sqrt (f'' d) ≤ lam ^ 2 * (1 + lam) / (1 - lam) := by
      by_cases h0 : f' 0 = 0
      · have hd0 : d = 0 := by simp [d, h0]
        simp [hd0, h0, lam]
      · rcases lt_or_gt_of_ne h0 with hlt | hgt
        · have habs : |f' 0| = -f' 0 := abs_of_neg hlt
          have hd_nn : 0 ≤ d := div_nonneg (by linarith) (le_of_lt hH0)
          rw [Set.uIcc_of_le hd_nn] at hself
          have := hstep_core f f' f'' f''' hlt hH0 (by simpa [lam, habs] using hlam_lt) hself
          simpa [lam, habs, d] using this
        · have habs : |f' 0| = f' 0 := abs_of_pos hgt
          have hd_np : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hH0)
          rw [Set.uIcc_of_ge hd_np] at hself
          have hrev : IsSelfConcordant1D (fun x => f (-x)) (fun x => -f' (-x)) (fun x => f'' (-x))
              (fun x => -f''' (-x)) (Set.Icc 0 (-d)) := by
            refine selfConcordant_comp_neg ?_
            simpa [neg_neg] using hself
          have hstep := hstep_core (fun x => f (-x)) (fun x => -f' (-x)) (fun x => f'' (-x))
            (fun x => -f''' (-x)) (by simpa using hgt) (by simpa using hH0)
            (by simpa [lam, habs] using hlam_lt) (by simpa [d, neg_div] using hrev)
          simpa [lam, habs, d, neg_div, abs_neg] using hstep
    have hmid : lam ^ 2 * (1 + lam) / (1 - lam) ≤ (lam / (1 - lam)) ^ 2 := by
      rw [div_pow lam (1 - lam) 2, div_le_div_iff₀ h1ml (pow_pos h1ml 2)]
      have hprod : (1 + lam) * (1 - lam) ≤ 1 := by
        rw [show (1 + lam) * (1 - lam) = 1 - lam ^ 2 by ring]; linarith [sq_nonneg lam]
      have hfact : lam ^ 2 * (1 + lam) * (1 - lam) ^ 2 =
          (lam ^ 2 * (1 - lam)) * ((1 + lam) * (1 - lam)) := by ring
      rw [hfact]
      have hstep := mul_le_mul_of_nonneg_left hprod (mul_nonneg (sq_nonneg lam) (le_of_lt h1ml))
      linarith
    refine ⟨hmain, hmid, ?_⟩
    · intro hlam_pos hthresh
      have hsq5 : 2 < Real.sqrt 5 := by
        have : (2 : ℝ) ^ 2 < (Real.sqrt 5) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5]
      have hquad : lam ^ 2 - 3 * lam + 1 > 0 := by
        have hlt_s : Real.sqrt 5 < 3 - 2 * lam := by linarith
        have hsq : 5 < (3 - 2 * lam) ^ 2 := by
          have := mul_self_lt_mul_self (Real.sqrt_nonneg 5) hlt_s
          rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at this
          linarith
        linarith [show (3 - 2 * lam) ^ 2 - 5 = 4 * (lam ^ 2 - 3 * lam + 1) by ring]
      have hlt_lam : (lam / (1 - lam)) ^ 2 < lam := by
        rw [div_pow lam (1 - lam) 2, div_lt_iff₀ (pow_pos h1ml 2)]
        have hstep : lam * (1 - lam) ^ 2 - lam ^ 2 = lam * (lam ^ 2 - 3 * lam + 1) := by ring
        have hpos_rhs : 0 < lam * (lam ^ 2 - 3 * lam + 1) := mul_pos hlam_pos hquad
        linarith
      linarith
  -- 7. Central-path duality gap `f(x_μ) - f(x) ≤ m μ`
  · intro E _ _ m f gradF a b xMu x μ hμ hfeas_mu hfeas_x hconv hstat
    have hgrad_eq : -inner ℝ (gradF xMu) (x - xMu) =
        μ * ∑ i : Fin m, inner ℝ (a i) (x - xMu) / (b i - inner ℝ (a i) xMu) := by
      have h0 : inner ℝ (gradF xMu + μ • ∑ i : Fin m, (1 / (b i - inner ℝ (a i) xMu)) • a i)
          (x - xMu) = 0 := by rw [hstat, inner_zero_left]
      rw [inner_add_left, real_inner_smul_left, sum_inner] at h0
      simp_rw [real_inner_smul_left, one_div, ← div_eq_inv_mul] at h0
      linarith
    have hterm_le : ∀ i : Fin m,
        inner ℝ (a i) (x - xMu) / (b i - inner ℝ (a i) xMu) ≤ 1 := by
      intro i
      rw [inner_sub_right]
      exact (div_le_one (hfeas_mu i)).mpr (by linarith [hfeas_x i])
    have hsum_le : ∑ i : Fin m, inner ℝ (a i) (x - xMu) / (b i - inner ℝ (a i) xMu) ≤ (m : ℝ) := by
      calc ∑ i : Fin m, inner ℝ (a i) (x - xMu) / (b i - inner ℝ (a i) xMu)
          ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => hterm_le i
        _ = (m : ℝ) := by simp
    nlinarith [hconv, hgrad_eq, hμ, hsum_le]

/-! ### 3. Frank–Wolfe `O(1/T)` Rate, Vertex Sparsity & Jaggi `Ω(1/T)` Lower Bound -/

/-- Jaggi (2013) universal `Ω(1/T)` simplex lower bound for `f(x) = ½ ∑ (x_i - 1/d)²`. -/
lemma fw_simplex_l2_lower_bound (d k : ℕ) (S : Finset (Fin d)) (x : Fin d → ℝ)
    (hcard : S.card = k) (hk1 : 1 ≤ k) (hkd : k ≤ d)
    (_hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : Fin d, x i = 1)
    (hsupp : ∀ i, i ∉ S → x i = 0) :
    ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 ∧
    (∀ T : ℕ, k ≤ T + 1 → 2 * (T + 1) ≤ d →
      1 / (4 * ((T : ℝ) + 1)) ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk1 hkd)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsplit : ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 =
      (∑ i ∈ S, (x i - 1 / (d : ℝ)) ^ 2) + ∑ i ∈ Sᶜ, (x i - 1 / (d : ℝ)) ^ 2 := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hcompl_card : Sᶜ.card = d - k := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hcompl_sum : ∑ i ∈ Sᶜ, (x i - 1 / (d : ℝ)) ^ 2 = ((d : ℝ) - (k : ℝ)) / (d : ℝ) ^ 2 := by
    have : ∑ i ∈ Sᶜ, (x i - 1 / (d : ℝ)) ^ 2 = ∑ _i ∈ Sᶜ, (1 / (d : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun i hi => by
        rw [hsupp i (Finset.mem_compl.mp hi)]; ring
    rw [this, Finset.sum_const, hcompl_card, nsmul_eq_mul, Nat.cast_sub hkd]
    field_simp [ne_of_gt hd_pos]
  have hS_sum : ∑ i ∈ S, x i = 1 := by
    have hc0 : ∑ i ∈ Sᶜ, x i = 0 :=
      Finset.sum_eq_zero fun i hi => hsupp i (Finset.mem_compl.mp hi)
    rw [← hx_sum, ← Finset.union_compl S, Finset.sum_union disjoint_compl_right, hc0, add_zero]
  have hS_shift : ∑ i ∈ S, (x i - 1 / (d : ℝ)) = ((d : ℝ) - (k : ℝ)) / (d : ℝ) := by
    rw [Finset.sum_sub_distrib, hS_sum, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [ne_of_gt hd_pos]
  have hcs : (∑ i ∈ S, (x i - 1 / (d : ℝ))) ^ 2 ≤
      (k : ℝ) * ∑ i ∈ S, (x i - 1 / (d : ℝ)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => x i - 1 / (d : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, hcard, nsmul_eq_mul, mul_one] at h
    exact h
  have hS_lb : ((d : ℝ) - (k : ℝ)) ^ 2 / ((k : ℝ) * (d : ℝ) ^ 2) ≤
      ∑ i ∈ S, (x i - 1 / (d : ℝ)) ^ 2 := by
    rw [hS_shift] at hcs
    rw [div_le_iff₀ (mul_pos hk_pos (pow_pos hd_pos 2))]
    rw [div_pow] at hcs
    have := mul_le_mul_of_nonneg_right hcs (le_of_lt (pow_pos hd_pos 2))
    field_simp [ne_of_gt hd_pos] at this ⊢
    linarith
  have hmain : ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 := by
    rw [hsplit, hcompl_sum]
    have halg : ((d : ℝ) - (k : ℝ)) ^ 2 / ((k : ℝ) * (d : ℝ) ^ 2) +
        ((d : ℝ) - (k : ℝ)) / (d : ℝ) ^ 2 = ((d : ℝ) - (k : ℝ)) / ((d : ℝ) * (k : ℝ)) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hk_pos]; ring
    have h12 : (1 / 2 : ℝ) * (((d : ℝ) - (k : ℝ)) / ((d : ℝ) * (k : ℝ))) =
        ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) := by ring
    linarith [hS_lb, halg, h12]
  refine ⟨hmain, fun T hkT h2Td => ?_⟩
  have hkr : (k : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast hkT
  have h2Tr : 2 * ((T : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h2Td
  have hstep1 : 1 / (4 * ((T : ℝ) + 1)) ≤ ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (k : ℝ) * (2 * (d : ℝ) + 4 * ((T : ℝ) + 1)) ≤
        ((T : ℝ) + 1) * (2 * (d : ℝ) + 4 * ((T : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hkr (by positivity)
    nlinarith
  linarith

/-- **Theorem 3 (`frank_wolfe_rate_sparsity_and_lower_bound`)**:
1. Observable Frank–Wolfe duality-gap certificate `f(x) - f(x*) ≤ ⟪∇f(x), x - s⟫`.
2. Open-loop `γ_t = 2 / (t + 2)` smooth convex rate `f(x_T) - f(x*) ≤ 2 L D² / (T + 2)` (`T ≥ 1`).
3. Exact vertex-support sparsity `|supp_T| ≤ T + 1` with explicit convex-combination weights.
4. **Jaggi (2013) universal `Ω(1/T)` lower bound** on `Δ_d`: ANY `k`-sparse point (`1 ≤ k ≤ d`)
   satisfies `½ ∑ (x_i - 1/d)² ≥ (d - k) / (2 d k)`, and hence `≥ 1 / (4 (T + 1))` for all
   `k ≤ T + 1` and `d ≥ 2 (T + 1)`. -/
theorem frank_wolfe_rate_sparsity_and_lower_bound :
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s xStar : E),
      xStar ∈ C →
      f x + inner ℝ (gradF x) (xStar - x) ≤ f xStar →
      (∀ y ∈ C, inner ℝ (gradF x) (x - y) ≤ inner ℝ (gradF x) (x - s)) →
      f x - f xStar ≤ inner ℝ (gradF x) (x - s)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (gradF : E → E) (C : Set E) (x s : ℕ → E) (xStar : E) (L D : ℝ),
      0 ≤ L → 0 ≤ D → xStar ∈ C →
      (∀ t, x t ∈ C ∧ s t ∈ C) →
      (∀ u ∈ C, ∀ v ∈ C, ‖u - v‖ ≤ D) →
      (∀ u v, f v ≤ f u + inner ℝ (gradF u) (v - u) + (L / 2) * ‖v - u‖ ^ 2) →
      (∀ u, f u + inner ℝ (gradF u) (xStar - u) ≤ f xStar) →
      (∀ t, ∀ y ∈ C, inner ℝ (gradF (x t)) (x t - y) ≤ inner ℝ (gradF (x t)) (x t - s t)) →
      (∀ t, x (t + 1) = (1 - 2 / ((t : ℝ) + 2)) • x t + (2 / ((t : ℝ) + 2)) • s t) →
      ∀ T : ℕ, 1 ≤ T → f (x T) - f xStar ≤ 2 * L * D ^ 2 / ((T : ℝ) + 2)) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (x s : ℕ → E) (γ : ℕ → ℝ),
      (∀ t, 0 ≤ γ t ∧ γ t ≤ 1) →
      (∀ t, x (t + 1) = (1 - γ t) • x t + γ t • s t) →
      ∀ T : ℕ, ∃ (supp : Finset E) (w : E → ℝ),
        supp.card ≤ T + 1 ∧
        (∀ v ∈ supp, 0 ≤ w v) ∧
        (∑ v ∈ supp, w v = 1) ∧
        (∑ v ∈ supp, w v • v = x T)) ∧
    (∀ (d k : ℕ) (S : Finset (Fin d)) (x : Fin d → ℝ),
      S.card = k → 1 ≤ k → k ≤ d →
      (∀ i, 0 ≤ x i) → (∑ i : Fin d, x i = 1) →
      (∀ i, i ∉ S → x i = 0) →
      ((d : ℝ) - (k : ℝ)) / (2 * (d : ℝ) * (k : ℝ)) ≤
        (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2 ∧
      (∀ T : ℕ, k ≤ T + 1 → 2 * (T + 1) ≤ d →
        1 / (4 * ((T : ℝ) + 1)) ≤ (1 / 2 : ℝ) * ∑ i : Fin d, (x i - 1 / (d : ℝ)) ^ 2)) := by
  refine ⟨?_, ?_, ?_, fw_simplex_l2_lower_bound⟩
  -- 1. Observable duality-gap certificate
  · intro E _ _ f gradF C x s xStar hxStar hconv hlmo
    have h1 := hlmo xStar hxStar
    have h2 : inner ℝ (gradF x) (xStar - x) = -inner ℝ (gradF x) (x - xStar) := by
      rw [show xStar - x = -(x - xStar) by abel, inner_neg_right]
    linarith
  -- 2. Open-loop O(1/(T+2)) rate
  · intro E _ _ f gradF C x s xStar L D hL hD hxStar hmem hdiam hsmooth hconv hlmo hupd T hT
    have hstep : ∀ t : ℕ,
        let γ := 2 / ((t : ℝ) + 2)
        f (x (t + 1)) - f xStar ≤ (1 - γ) * (f (x t) - f xStar) + (L * D ^ 2 / 2) * γ ^ 2 := by
      intro t
      set γ := 2 / ((t : ℝ) + 2)
      have hγ_pos : 0 < γ := by positivity
      have hdiff : x (t + 1) - x t = γ • (s t - x t) := by
        rw [hupd t]; module
      have hs := hsmooth (x t) (x (t + 1))
      rw [hdiff, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos), mul_pow] at hs
      have hnorm_sq : ‖s t - x t‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdiam (s t) (hmem t).2 (x t) (hmem t).1) 2
      have hgap : f (x t) - f xStar ≤ inner ℝ (gradF (x t)) (x t - s t) := by
        have h1 := hlmo t xStar hxStar
        have h2 := hconv (x t)
        have h3 : inner ℝ (gradF (x t)) (xStar - x t) = -inner ℝ (gradF (x t)) (x t - xStar) := by
          rw [show xStar - x t = -(x t - xStar) by abel, inner_neg_right]
        linarith
      have hneg : inner ℝ (gradF (x t)) (s t - x t) = -inner ℝ (gradF (x t)) (x t - s t) := by
        rw [show s t - x t = -(x t - s t) by abel, inner_neg_right]
      have hquad : L / 2 * (γ ^ 2 * ‖s t - x t‖ ^ 2) ≤ L * D ^ 2 / 2 * γ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hnorm_sq (show 0 ≤ L * γ ^ 2 / 2 by positivity)
        linarith
      have hlin : γ * inner ℝ (gradF (x t)) (s t - x t) ≤ -γ * (f (x t) - f xStar) := by
        rw [hneg]; nlinarith
      linarith
    induction T with
    | zero => omega
    | succ t ih =>
      by_cases ht : t = 0
      · subst ht
        have h0 := hstep 0
        simp only [Nat.cast_zero, zero_add, div_self (by norm_num : (2 : ℝ) ≠ 0), sub_self,
          zero_mul, one_pow, mul_one, Nat.cast_one] at h0 ⊢
        nlinarith [sq_nonneg D]
      · have hprev := ih (Nat.pos_of_ne_zero ht)
        have hst := hstep t
        set γ := 2 / ((t : ℝ) + 2)
        have h1mγ_nn : 0 ≤ 1 - γ := by
          have : γ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])
          linarith
        have halg : (1 - γ) * (2 * L * D ^ 2 / ((t : ℝ) + 2)) + (L * D ^ 2 / 2) * γ ^ 2 ≤
            2 * L * D ^ 2 / (((t + 1 : ℕ) : ℝ) + 2) := by
          push_cast
          have hpos1 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
          have hpos2 : (0 : ℝ) < (t : ℝ) + 1 + 2 := by positivity
          simp only [γ]
          field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
          nlinarith [mul_nonneg hL (sq_nonneg D), Nat.cast_nonneg (α := ℝ) t]
        have hcomb := mul_le_mul_of_nonneg_left hprev h1mγ_nn
        linarith
  -- 3. Exact vertex-support sparsity `|supp_T| ≤ T + 1`
  · intro E _ _ x s γ hγ hupd T
    classical
    induction T with
    | zero =>
      refine ⟨{x 0}, fun v => if v = x 0 then 1 else 0, by simp,
        fun v _ => by dsimp only; split_ifs <;> norm_num, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨supp, w, hcard, hw_nn, hw_sum, hw_eq⟩ := ih
      let supp' : Finset E := insert (s t) supp
      let w' : E → ℝ := fun v =>
        (if v ∈ supp then (1 - γ t) * w v else 0) + (if v = s t then γ t else 0)
      have hcard' : supp'.card ≤ t + 2 :=
        le_trans (Finset.card_insert_le _ _) (by omega)
      have hw'_nn : ∀ v ∈ supp', 0 ≤ w' v := fun v _ => by
        dsimp only [w']
        have h1 : 0 ≤ if v ∈ supp then (1 - γ t) * w v else 0 := by
          split_ifs with hv
          · exact mul_nonneg (by linarith [(hγ t).2]) (hw_nn v hv)
          · exact le_refl 0
        have h2 : 0 ≤ if v = s t then γ t else 0 := by
          split_ifs
          · exact (hγ t).1
          · exact le_refl 0
        linarith
      have hfilt_eq : supp'.filter (· ∈ supp) = supp := by
        ext v; simp only [Finset.mem_filter, supp', Finset.mem_insert]
        exact ⟨fun h => h.2, fun hv => ⟨Or.inr hv, hv⟩⟩
      have hw'_sum : ∑ v ∈ supp', w' v = 1 := by
        dsimp only [w']
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ v ∈ supp', (if v ∈ supp then (1 - γ t) * w v else 0) =
            (1 - γ t) * ∑ v ∈ supp, w v := by
          rw [← Finset.sum_filter, hfilt_eq]
          exact (Finset.mul_sum _ _ _).symm
        have hs2 : ∑ v ∈ supp', (if v = s t then γ t else 0) = γ t := by
          simp [supp']
        rw [hs1, hs2, hw_sum]; ring
      have hw'_eq : ∑ v ∈ supp', w' v • v = x (t + 1) := by
        dsimp only [w']
        simp_rw [add_smul, Finset.sum_add_distrib]
        have hs1 : ∑ v ∈ supp', (if v ∈ supp then (1 - γ t) * w v else 0) • v =
            (1 - γ t) • ∑ v ∈ supp, w v • v := by
          have : ∀ v, (if v ∈ supp then (1 - γ t) * w v else 0) • v =
              if v ∈ supp then ((1 - γ t) * w v) • v else 0 := by
            intro v; split_ifs <;> simp
          simp_rw [this, ← Finset.sum_filter, hfilt_eq, mul_smul]
          exact (Finset.smul_sum).symm
        have hs2 : ∑ v ∈ supp', (if v = s t then γ t else 0) • v = γ t • s t := by
          have : ∀ v, (if v = s t then γ t else 0) • v =
              if v = s t then γ t • v else 0 := by
            intro v; split_ifs <;> simp
          simp_rw [this]
          simp [supp']
        rw [hs1, hs2, hw_eq, hupd t]
      exact ⟨supp', w', hcard', hw'_nn, hw'_sum, hw'_eq⟩

/-! ### 4. Concrete Witnesses (`kkt_sc_fw_o48_witness`) -/

/-- **Theorem 4 (`kkt_sc_fw_o48_witness`)**:
1. KKT & `ℓ₁` vs `ℓ₂` separation (`f(x) = -2x, g(x) = x`, `λ* = 2`):
   `ρ = 3` exact global optimum `0`, `ρ = 1` unbounded (`P_1(10) = -10 < 0`),
   and `ℓ₂` strictly violates at `x_ρ = 2/ρ > 0` for ALL `ρ > 0`.
2. Self-concordance: `-log x` exact equality at `x = 1/2` (`16 = 2 · 4 · 2`), exact damped Newton
   drop `ω(1) = 1 - log 2` on `-log x + 2 x` at `x = 1`, and strict full-Newton contraction at `λ = 1/4`.
3. Simplex Frank–Wolfe witness at `d = 8, T = 3`: `1/16 ≤ f(x_3)` vs. upper bound `4/5`. -/
theorem kkt_sc_fw_o48_witness :
    ((∀ x : ℝ, exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 0 ≤
        exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 3 x) ∧
     exactL1Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) 1 10 = -10 ∧
     (∀ rho : ℝ, 0 < rho →
       quadL2Penalty (fun t => -2 * t) (fun _ : Fin 1 => fun t => t) rho (2 / rho) = -2 / rho ∧
       -2 / rho < 0)) ∧
    (|-2 * ((1 / 2 : ℝ) ^ 3)⁻¹| = 2 * ((1 / 2 : ℝ) ^ 2)⁻¹ * Real.sqrt ((1 / 2 : ℝ) ^ 2)⁻¹ ∧
     ((-Real.log 1 + 2 * 1) - (-Real.log (1 / 2) + 2 * (1 / 2)) = scOmega 1) ∧
     ((1 / 4 : ℝ) ^ 2 * (1 + 1 / 4) / (1 - 1 / 4) < 1 / 4)) ∧
    (∀ (S : Finset (Fin 8)) (x : Fin 8 → ℝ),
      S.card ≤ 4 → 1 ≤ S.card →
      (∀ i, 0 ≤ x i) → (∑ i : Fin 8, x i = 1) → (∀ i, i ∉ S → x i = 0) →
      (1 / 16 : ℝ) ≤ (1 / 2 : ℝ) * ∑ i : Fin 8, (x i - 1 / 8) ^ 2 ∧
      (2 * (1 : ℝ) * 2 / ((3 : ℝ) + 2) = 4 / 5)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    unfold exactL1Penalty
    simp only [Fin.sum_univ_one, max_self, mul_zero, add_zero]
    by_cases hx : 0 ≤ x
    · rw [max_eq_right hx]; linarith
    · rw [max_eq_left (le_of_lt (not_le.mp hx))]; linarith
  · unfold exactL1Penalty; simp; norm_num
  · intro rho hrho
    refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) hrho⟩
    unfold quadL2Penalty
    simp only [Fin.sum_univ_one, max_eq_right (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) hrho))]
    field_simp [ne_of_gt hrho]; ring
  · norm_num [show Real.sqrt (4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  · simp only [scOmega, show (1 : ℝ) + 1 = 2 by norm_num, Real.log_one, one_div, Real.log_inv]
    ring
  · norm_num
  · intro S x hle hge hx_nn hx_sum hsupp
    have hkd : S.card ≤ 8 := le_trans hle (by norm_num)
    have h := (fw_simplex_l2_lower_bound 8 S.card S x rfl hge hkd hx_nn hx_sum hsupp).2 3 hle (by norm_num)
    norm_num at h ⊢
    exact h

end TheoryLab.NNSubRiemannian.O48
